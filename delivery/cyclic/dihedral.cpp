#include "levels.h"
#include "output.h"
// D8 on four positions. Number the alphabet 0..5, the star 6.
namespace Square {
using P=array<int,6>;
using W=array<int,4>;
using L=array<P,6>;
constexpr P symbols{0,1,2,3,4,5};
constexpr W cols{0,1,2,3};
P sigma;
vector<P> group;
L f;
int used[6];
int fixed;
struct Tile {
    int size;
    int sites[8];
    W words[8];
};
vector<Tile> options;
int by[216][6],path[181];
array<Byte,216> active;
LL latin=0,canonical=0,weight=0,full=0,nodes=0;
ofstream out;
int trip(W x){
    return (x[1]*6+x[2])*6+x[3];
}
void prepare(){
    set<W> seen;
    for(int k=0;k<1296;k++){
        W w{k/216,k/36%6,k/6%6,k%6};
        if(seen.count(w))continue;
        W r{sigma[w[0]],sigma[w[3]],sigma[w[2]],sigma[w[1]]};
        set<W> orbit;
        for(int i=0;i<4;i++){
            orbit.insert(w);orbit.insert(r);
            rotate(w.begin(),w.begin()+1,w.end());
            rotate(r.begin(),r.begin()+1,r.end());
        }
        seen.insert(orbit.begin(),orbit.end());
        set<int> sites;
        for(auto x:orbit)sites.insert(trip(x));
        if(sites.size()!=orbit.size())continue;
        Tile t{};
        for(auto x:orbit){
            int h=trip(x);
            assert(!(active[h]>>x[0]&1));
            by[h][x[0]]=int(options.size());active[h]|=1<<x[0];
            t.sites[t.size]=h;t.words[t.size]=x;t.size++;
        }
        options.push_back(t);
    }
    assert(seen.size()==1296);
}
void kill(array<Byte,216>&m,int h){
    for(unsigned z=m[h];z;z&=z-1){
        auto &t=options[by[h][__builtin_ctz(z)]];
        for(int i=0;i<t.size;i++)m[t.sites[i]]^=1<<t.words[i][0];
    }
}
void verify(int depth){
    set<W> points;
    for(int i=0;i<depth;i++){
        auto &t=options[path[i]];
        for(int j=0;j<t.size;j++)assert(points.insert(t.words[j]).second);
    }
    assert(points.size()==180);
    for(int i:cols)for(int j:cols)if(i<j){
        int n[6][6]={};
        for(auto x:points)n[x[i]][x[j]]++;
        for(int a:symbols)for(int b:symbols)assert(n[a][b]==5);
    }
    for(int i:cols){
        set<W> seen;
        for(auto x:points){x[i]=6;assert(seen.insert(x).second);}
    }
    for(auto x:points){
        assert(points.count({x[1],x[2],x[3],x[0]}));
        assert(points.count({sigma[x[0]],sigma[x[3]],sigma[x[2]],sigma[x[1]]}));
        assert(x[2]!=f[x[1]][sigma[x[3]]]);
        for(int j:x)out<<j;
    }
    out<<'\n';assert(out);full++;
}
void dfs(const array<Byte,216>&m,int depth,int left){
    nodes++;
    if(!left){verify(depth);return;}
    int h=-1,best=7,n=0;
    for(int j=0;j<216;j++)if(m[j]){
        n++;
        int score=__builtin_popcount(m[j]);
        if(score<best){best=score;h=j;}
    }
    if(n!=left)return;
    for(unsigned z=m[h];z;z&=z-1){
        int id=by[h][__builtin_ctz(z)];auto &t=options[id];
        auto next=m;
        for(int i=0;i<t.size;i++)kill(next,t.sites[i]);
        path[depth]=id;dfs(next,depth+1,left-t.size);
    }
}
void test(){
    latin++;
    int stabilizer=0;
    for(auto &p:group){
        L t;
        for(int x:symbols)for(int y:symbols)t[p[x]][p[y]]=p[f[x][y]];
        if(t<f)return;
        if(t==f)stabilizer++;
    }
    assert(stabilizer&&group.size()%stabilizer==0);
    canonical++;weight+=group.size()/stabilizer;
    auto m=active;
    for(int x:symbols)for(int y:symbols){
        assert(f[y][x]==sigma[f[x][y]]);
        kill(m,trip({0,x,f[x][y],sigma[y]}));
    }
    dfs(m,0,180);
}
void fill(int i,int j){
    if(i==6){test();return;}
    int m=(i==j?(1<<fixed)-1:63)&~used[i];
    for(;m;m&=m-1){
        int a=__builtin_ctz(m),b=sigma[a];
        if(used[j]>>b&1)continue;
        f[i][j]=a;f[j][i]=b;
        used[i]|=1<<a;used[j]|=1<<b;
        if(j==5)fill(i+1,i+1);else fill(i,j+1);
        used[i]&=~(1<<a);used[j]&=~(1<<b);
    }
}
void run(int m){
    fixed=m;
    sigma=symbols;
    for(int i=m;i<6;i+=2)swap(sigma[i],sigma[i+1]);
    group.clear();
    P p=symbols;
    do{
        bool ok=true;
        for(int i:symbols)if(p[sigma[i]]!=sigma[p[i]])ok=false;
        if(ok)group.push_back(p);
    }while(next_permutation(p.begin(),p.end()));
    options.clear();active.fill(0);latin=canonical=weight=full=nodes=0;
    prepare();fill(0,0);assert(weight==latin);
    cout<<"fixed "<<fixed<<" central "<<group.size()<<" tiles "<<options.size()<<" latin "<<latin
        <<" canonical "<<canonical<<" nodes "<<nodes<<" slices "<<full<<endl;
}
}
int main(int argc,char**argv){
    assert(argc==2);
    fresh_file(Square::out,argv[1]);
    Square::run(2);Square::run(4);
    Square::out.close();
}
