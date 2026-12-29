#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error enable asserts
#endif
using namespace std;
using M=uint64_t;
using L=array<M,7>;
constexpr M bit(int k){return 1ULL<<k;}
int idx(M m){assert(m); return __builtin_ctzll(m);}
int pull(M &m){int j=idx(m); m&=m-1; return j;}
int pop(M m){return __builtin_popcountll(m);}
M edge(int y,int z){return bit(7*y+z);}
int ord;
vector<M> perms[2]; // ordinary row (including both star ends); star row
M all,small;
L residual,base,used[7];
mt19937_64 gen;
void init(int n){
    ord=n;
    for(int y=0;y<=n;y++) for(int z=0;z<=n;z++){
        if(y||z)all|=edge(y,z);
        if(y&&z)small|=edge(y,z);
    }
    vector<int> p(n+1);
    iota(p.begin(),p.end(),0);
    do{
        M m=0;
        for(int j=0;j<=n;j++)m|=edge(j,p[j]);
        perms[p[0]==0].push_back(m&all);
    }while(next_permutation(p.begin(),p.end()));
}
string code(L l){
    string s;
    for(int x=0;x<=ord;x++)for(int y=0;y<=ord;y++){
        M m=(l[x]>>(7*y))&127;
        s+=m?char('0'+idx(m)):'-';
    }
    return s;
}
void regular(int d){
    int count[49]={};
    for(int x=0;x<=ord;x++){
        int cy[7]={},cz[7]={};
        for(M m=residual[x];m;){
            int i=pull(m);
            ++cy[i/7];++cz[i%7];++count[i];
        }
        for(int j=0;j<=ord;j++)assert(cy[j]==cz[j]&&cy[j]==(x||j?d:0));
    }
    for(M m=all;m;)assert(count[pull(m)]==d);
}
void start(L k){
    base=k;
    residual[0]=small;
    M covered=0;
    for(int x=1;x<=ord;x++){
        assert(find(perms[1].begin(),perms[1].end(),k[x])!=perms[1].end());
        assert(!(covered&k[x]));
        covered|=k[x];
        residual[x]=all^k[x];
    }
    assert(covered==small);
    regular(ord);
}
void takeLayer(int t,L lay){
    M covered=0;
    for(int x=0;x<=ord;x++){
        auto &p=perms[x==0];
        assert(find(p.begin(),p.end(),lay[x])!=p.end());
        assert(!(lay[x]&(covered|~residual[x])));
        covered|=lay[x];residual[x]^=lay[x];
    }
    assert(covered==all);
    used[t]=lay;
    regular(ord-t-1);
}
// Random greedy prefixes for cost diagnostics only. No uniformity assumed.
void draw(int t){
    vector<M> v[7],choices;
    for(int x=0;x<=ord;x++)for(M r:perms[x==0]) if(!(r&~residual[x]))v[x].push_back(r);
    for(int tries=1;tries<100000;tries++){
        L a{};
        M u=0;
        for(int x=0;x<=ord;x++){
            choices.clear();
            for(M r:v[x])if(!(u&r))choices.push_back(r);
            if(choices.empty())break;
            a[x]=choices[gen()%choices.size()];
            u|=a[x];
        }
        if(u==all){takeLayer(t,a);return;}
    }
    assert(false);
}
constexpr int cap=160;
struct Mask{
    M w[3]={};
    void set(int i){assert(i<cap);w[i/64]|=bit(i%64);}
    int size()const{return pop(w[0])+pop(w[1])+pop(w[2]);}
    Mask operator&(Mask b)const{return {w[0]&b.w[0],w[1]&b.w[1],w[2]&b.w[2]};}
};
struct Line{
    int n;
    M vals[cap];
    Mask compatible[cap][7];



} row[7];
Mask slotMaskD;
int ci[7],orderC[7],orderD[7],degreeLeft;
M nodes[3],leaves[3],hits;
int slotC,slotD;
bool dump,oneHit;
void emit(L e,L f){
    cout<<"U ";
    for(int t=0;t<ord;t++){
        L a=t==ord-1?f:t==ord-2?e:used[t];
        for(int x=1;x<=ord;x++)for(M m=a[x]&small;m;){
            int j=pull(m);
            cout<<t<<x-1<<j/7-1<<j%7-1;
        }
    }
    cout<<'\n';
}
void (*acceptColors)()=nullptr;
void testEF(){
    L ef{},colors[2]{};
    int adj[49]={};
    for(int x=0;x<=ord;x++){
        ef[x]=residual[x]; for(int t=ord-degreeLeft;t<=ord-3;t++)ef[x]^=used[t][x];
        for(M a=ef[x];a;)adj[pull(a)]|=1<<x;
    }
    int comps=0; L component[49]{};
    struct Step{int x,j,c;};
    Step q[100];
    for(int r=0;r<=ord;r++)while(M left=ef[r]&~(colors[0][r]|colors[1][r])){
        int head=0,tail=0;
        comps++;
        auto paint=[&](int x,int j,int c)->bool{
            if(colors[1-c][x]&bit(j))return false;
            if(!(colors[c][x]&bit(j))){
                colors[c][x]|=bit(j); if(acceptColors)component[comps-1][x]|=bit(j);
                assert(tail<100);
                q[tail++]={x,j,c};
            }
            return true;
        };
        paint(r,idx(left),0);
        while(head<tail){
            auto st=q[head++]; int x=st.x,j=st.j,c=st.c;
            const M others=ef[x]^bit(j);
            if(!paint(idx(adj[j]^(1<<x)),j,1-c))return;
            if(!paint(x,idx(others&(127ULL<<(j/7*7))),1-c))return;
            if(!paint(x,idx(others&(0x40810204081ULL<<(j%7))),1-c))return;
        }
    }
    leaves[2]++;
    hits+=bit(comps-1);
    if(dump&&!oneHit){emit(colors[0],colors[1]);oneHit=true;}
    if(acceptColors){
        for(M a=0;a<bit(comps-1);a++){
            used[ord-2]=colors[0];used[ord-1]=colors[1];
            for(M z=a;z;){
                const L &flip=component[1+pull(z)];
                for(int x=0;x<=ord;x++){
                    used[ord-2][x]^=flip[x];
                    used[ord-1][x]^=flip[x];
                }
            }
            acceptColors();
        }
    }
}
void dfsD(int dep,const Mask *opts){
    ++nodes[1];
    int x=orderD[dep];
    for(int k=0;k<3;k++)for(M a=opts[x].w[k];a;){
        int j=64*k+pull(a);
        used[ord-3][x]=row[x].vals[j];
        if(dep==ord){++leaves[1];testEF();return;}
        Mask next[7];
        bool ok=true;
        for(int t=dep+1;t<=ord;t++){
            int y=orderD[t];
            next[y]=opts[y]&row[x].compatible[j][y];
            if(!next[y].size()){ok=false;break;}
        }
        if(ok)dfsD(dep+1,next);
    }
}
void chooseD(){
    Mask ar[7];
    for(int x=0;x<=ord;x++){
        ar[x]=row[x].compatible[ci[x]][x];
        orderD[x]=x;
    }
    ar[0]=ar[0]&slotMaskD;
    sort(orderD+1,orderD+ord+1,[&](int a,int b){return ar[a].size()<ar[b].size();});
    dfsD(0,ar);
}
void dfsC(int dep,Mask *opts){
    ++nodes[0];
    int x=orderC[dep];
    for(int k=0;k<3;k++)for(M a=opts[x].w[k];a;){
        int j=ci[x]=64*k+pull(a);
        used[ord-4][x]=row[x].vals[j];
        if(dep==ord){++leaves[0];chooseD();return;}
        Mask nopts[7];
        bool ok=true;
        for(int t=dep+1;t<=ord;t++){
            int y=orderC[t];
            nopts[y]=opts[y]&row[x].compatible[j][y];
            if(!nopts[y].size()){ok=false;break;}
        }
        if(ok)dfsC(dep+1,nopts);
    }
}
void run(int d=4){
    degreeLeft=d;
    assert(2<=d&&d<=4);
    regular(d);
    if(d==2){testEF();return;}
    M m=residual[0]&(127ULL<<7);
    assert(pop(m)==d);
    slotC=pull(m);slotD=pull(m);
    slotMaskD={};
    Mask opts[7];
    for(int x=0;x<=ord;x++){
        auto &r=row[x];
        r.n=0;
        for(M v:perms[x==0])if(!(v&~residual[x])){
            int j=r.n++;
            assert(j<cap);
            r.vals[j]=v;
            if(x||v&bit(slotC))opts[x].set(j);
            if(!x&&(v&bit(slotD)))slotMaskD.set(j);
        }
        orderC[x]=orderD[x]=x;
    }
    for(int x=0;x<=ord;x++)for(int y=0;y<=ord;y++){
        auto &r=row[x],&s=row[y];
        for(int j=0;j<r.n;j++){
            Mask &b=r.compatible[j][y];b={};
            for(int k=0;k<s.n;k++)if(!(r.vals[j]&s.vals[k]))b.set(k);
        }
    }
    auto cmp=[](int a,int b){return row[a].n<row[b].n;};
    if(d==4){
        sort(orderC+1,orderC+ord+1,cmp);dfsC(0,opts);
    }else{
        sort(orderD+1,orderD+ord+1,cmp);dfsD(0,opts);
    }
}
L parse(const string &s){
    assert(s.size()==size_t((ord+1)*(ord+1)));
    L a{};
    for(int x=0;x<=ord;x++)for(int y=0;y<=ord;y++){
        char v=s[(ord+1)*x+y];
        if(v!='-'){assert('0'<=v&&v<='0'+ord);a[x]|=edge(y,v-'0');}
    }
    return a;
}
#ifndef SUFFIX_LIBRARY
int main(int argc,char **argv){
    if(argc<4){cerr<<"suffix n seed trials [prefix_file]\n";return 2;}
    init(atoi(argv[1]));gen.seed(stoull(argv[2]));
    assert(4<=ord&&ord<=6);
    dump=true;
    ifstream in;
    if(argc>4){in.open(argv[4]);assert(in);}
    for(int trial=0;trial<atoi(argv[3]);trial++){
        clock_t begin=clock();
        if(argc>4){
            string s;
            if(!(in>>s))break;
            start(parse(s));
            for(int j=0;j<ord-4;j++){in>>s;takeLayer(j,parse(s));}
        }else{
            L k{};
            for(int x=1;x<=ord;x++)for(int y=1;y<=ord;y++)
                k[x]|=edge(y,1+(x+y-2)%ord);
            start(k);
            for(int j=0;j<ord-4;j++)draw(j);
        }
        cout<<"P "<<code(base);
        for(int j=0;j<ord-4;j++)cout<<" "<<code(used[j]);
        cout<<endl;
        hits=0;oneHit=false;
        for(int i=0;i<3;i++)nodes[i]=leaves[i]=0;
        run();
        cout<<"C,D,EF,hits "<<leaves[0]<<" "<<leaves[1]<<" "<<leaves[2]<<" "<<hits
            <<" nodes "<<nodes[0]<<" "<<nodes[1]<<" s "<<(double)(clock()-begin)/CLOCKS_PER_SEC<<endl;
    }
}
#endif


