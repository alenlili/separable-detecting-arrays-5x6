#include "levels.h"
#include "output.h"
// Pure C4 or regular V4 on the four columns of a 180-row slice.
namespace Regular {
using P=array<int,6>;
using L=array<P,6>;
using Triple=array<int,3>;
using W=array<int,4>;
using Mask=array<Byte,216>;
constexpr P X{0,1,2,3,4,5};
constexpr Triple J{0,1,2};
P perm[720];
int lookup[46656],inverse[720],mul[720][720];
int key(P p){
    int h=0;for(int i:p)h=6*h+i;return h;
}
int id(P p){return lookup[key(p)];}
void prep(){
    P p=X;
    int count=0;
    do{perm[count]=p;lookup[key(p)]=count++;}while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<720;i++){
        for(int j=0;j<720;j++){
            for(int k:X)p[k]=perm[i][perm[j][k]];
            int l=mul[i][j]=id(p);
            if(!l)inverse[i]=j;
        }
    }
}
struct Map {Triple axis,s;};
struct Class {L m;vector<Map> aut;};
vector<Class> classes;
set<L> done;
L reduce;
LL reduced=0;
int used[6];
void record(){
    reduced++;
    if(done.count(reduce))return;
    classes.push_back({reduce,{}});
    auto &c=classes.back();
    Triple q=J;
    do{
        L b;
        for(int i:X)for(int j:X){
            Triple x{i,j,reduce[i][j]};b[x[q[0]]][x[q[1]]]=x[q[2]];
        }
        for(int r:X)for(int s:X)for(int k=0;k<720;k++)if(perm[k][b[r][s]]==0){
            P g,h;
            for(int i:X){g[i]=perm[k][b[i][s]];h[i]=perm[k][b[r][i]];}
            L a;
            for(int i:X)for(int j:X)a[g[i]][h[j]]=perm[k][b[i][j]];
            done.insert(a);
            if(a==reduce)c.aut.push_back({q,{id(g),id(h),k}});
        }
    }while(next_permutation(q.begin(),q.end()));
}
void generate(int r){
    if(r==6){record();return;}
    P p=X;swap(p[0],p[r]);sort(p.begin()+1,p.end());
    do{
        bool ok=true;
        for(int i:X)if((used[i]>>p[i])&1){ok=false;break;}
        if(!ok)continue;
        reduce[r]=p;
        for(int i:X)used[i]|=1<<p[i];
        generate(r+1);
        for(int i:X)used[i]^=1<<p[i];
    }while(next_permutation(p.begin()+1,p.end()));
}

struct Tile {
    int n=0;
    int cols[4],bits[4];
    W words[4];
};
Tile tiles[1296];
int by[216][6],ntiles;
Mask base;
bool c4;
LL nodes,full,reps,total,checked,limit;
ofstream out;
void init(){
    set<W> seen;
    for(int u=0;u<1296;u++){
        W x{u/216,u/36%6,u/6%6,u%6};
        if(seen.count(x))continue;
        set<W> orbit;
        for(int j=0;j<4;j++){
            W y;for(int k=0;k<4;k++)y[k]=x[c4?(k+j)%4:(k^j)];
            orbit.insert(y);
        }
        auto &t=tiles[ntiles];
        for(auto w:orbit){
            assert(seen.insert(w).second);
            int h=36*w[1]+6*w[2]+w[3],bit=1<<w[0];
            assert(!(base[h]&bit));
            by[h][w[0]]=ntiles;base[h]|=bit;
            t.cols[t.n]=h;t.bits[t.n]=bit;t.words[t.n++]=w;
        }
        for(int i=0;i<t.n;i++)for(int j=0;j<i;j++)assert(t.cols[i]!=t.cols[j]);
        ntiles++;
    }
    for(auto &m:base)assert(m==63);
}
int forced[2048],path[180];
void emit(int depth){
    full++;
    int n=0;
    for(int j=0;j<depth;j++){
        auto &t=tiles[path[j]];
        for(int i=0;i<t.n;i++){
            auto &w=t.words[i];n++;
            for(int x:w)out.put('0'+x);
        }
    }
    assert(n==180);out.put('\n');
}
void search(const Mask &m,int depth,int left,int lo=0,int top=0,int near=-1){
    nodes++;
    if(!left){emit(depth);return;}
    while(lo<216&&!m[lo])lo++;
    while(top&&!m[forced[top-1]])top--;
    int h=top?forced[--top]:near;
    if(h<0){
        int best=7;
        for(int j=lo;j<216;j++)if(m[j]){
            int k=__builtin_popcount(m[j]);
            if(k<best){best=k;h=j;if(k<=2)break;}
        }
    }
    assert(h>=0&&m[h]);
    for(unsigned a=m[h];a;a&=a-1){
        int id=by[h][__builtin_ctz(a)];
        auto &t=tiles[id];
        Mask b=m;
        bool ok=true;int high=top,pair=-1;
        for(int i=0;i<t.n;i++)b[t.cols[i]]=0;
        for(int i=0;i<t.n&&ok;i++){
            int g=t.cols[i];
            // A conflicting orbit may share more than one selected site.
            // It is enough to clear each remaining incidence once.
            for(unsigned r=m[g]^t.bits[i];r;r&=r-1){
                auto &w=tiles[by[g][__builtin_ctz(r)]];
                for(int j=0;j<w.n;j++){
                    int k=w.cols[j];
                    if(!(b[k]&w.bits[j]))continue;
                    unsigned val=b[k]^=w.bits[j];
                    if(!val){ok=false;break;}
                    if(!(val&(val-1)))forced[high++]=k;
                    else if(__builtin_popcount(val)==2)pair=k;
                }
                if(!ok)break;
            }
        }
        if(ok){path[depth]=id;search(b,depth+1,left-t.n,lo,high,pair);}
    }
}
void test(const L&v,Triple p,int j,int k){
    Mask a=base;
    for(int r:X)for(int s:X){
        Triple u{r,s,v[r][s]};
        int h=36*u[p[0]]+6*perm[j][u[p[1]]]+perm[k][u[p[2]]];
        for(unsigned m=a[h];m;m&=m-1){
            auto &t=tiles[by[h][__builtin_ctz(m)]];
            for(int i=0;i<t.n;i++)a[t.cols[i]]^=t.bits[i];
        }
    }
    int count=0,top=0;
    for(int i=0;i<216;i++)if(a[i]){
        count++;
        if(__builtin_popcount(a[i])==1)forced[top++]=i;
    }
    if(count!=180)return;
    search(a,0,180,0,top);
}
vector<Triple> axes;
void run(const Class&c){
    vector<Byte> marked(axes.size()*720*720);
    LL group=0,prior=reps;
    for(int z=0;z<(int)axes.size();z++){
        auto p=axes[z];
        // For every automorphism of c, precompute the following
        // normalization of the order of the three output axes.
        struct Step {int a,b,d,to;Triple right;};
        vector<Step> steps;
        for(auto &g:c.aut){
            Triple u{g.axis[p[0]],g.axis[p[1]],g.axis[p[2]]};
            int to=0;
            if(c4)while(axes[to][1]!=u[1])to++;
            Triple h;
            for(int i:J)h[i]=find(u.begin(),u.end(),axes[to][i])-u.begin();
            steps.push_back({h[0],h[1],h[2],to,{g.s[p[0]],g.s[p[1]],g.s[p[2]]}});
        }
        for(int j=0;j<720;j++)for(int k=0;k<720;k++){
            int index=(z*720+j)*720+k;
            if(marked[index])continue;
            reps++;
            int orbit=0;
            for(auto &g:steps){
                int s[3]={g.right[0],mul[j][g.right[1]],mul[k][g.right[2]]};
                auto norm=mul[inverse[s[g.a]]];
                int h=(g.to*720+norm[s[g.b]])*720+norm[s[g.d]];
                assert(h>=index);
                if(!marked[h]){marked[h]=1;orbit++;}
            }
            assert(marked[index]);
            LL weight=LL(orbit)*720*(c4?2:6);
            assert(weight%c.aut.size()==0);
            group+=weight/c.aut.size();
            if(limit==0||(limit>0&&reps%limit==0)){checked++;test(c.m,p,j,k);}
        }
    }
    assert(group*c.aut.size()==6LL*720*720*720);
    total+=group;
    cout<<"aut "<<c.aut.size()<<" reps "<<reps-prior<<" covered "<<group<<" nodes "<<nodes<<" full "<<full<<endl;
}
void execute(int mode,int sample,string file){
    c4=mode==4;limit=sample;
    fresh_file(out,file);
    init();prep();reduce[0]=X;
    for(int i:X)used[i]=1<<i;
    generate(1);assert(reduced==9408&&done.size()==9408&&classes.size()==12);
    axes={J};
    if(c4){axes.push_back({1,0,2});axes.push_back({0,2,1});}
    for(auto &c:classes)run(c);
    assert(total==812851200&&out);out.close();
    cout<<"group "<<mode<<" reps "<<reps<<" checked "<<checked<<" total "<<total<<" nodes "<<nodes<<" full "<<full<<endl;
}
}
int main(int argc,char**argv){
    assert(argc==4);
    Regular::execute(atoi(argv[1]),atoi(argv[2]),argv[3]);
}
