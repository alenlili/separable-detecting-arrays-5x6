// Triplexes on the 24 Latin square sections of a cube.
#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <cassert>
#include <array>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
using W=uint64_t;using R=array<unsigned char,36>;using V=vector<W>;
struct PL{
    int z[6][20],c[20],b[20];
    int key[8000],head[1<<16],nx[8000];
    int hashkey(int q){return (unsigned(q)*2654435761u)>>16;}
    W mask[8000];
    void init(){
        int n=0;
        for(int i=0;i<64;i++)if(__builtin_popcount(i)==3){
            b[n]=i;c[n]=0;
            for(int j=0;j<6;j++)if(i>>j&1)c[n]|=1<<(2*j);
            n++;
        }
        assert(n==20);
    }
    void calc(const R&s,V&v){
        for(int i=0;i<6;i++)for(int j=0;j<20;j++){
            z[i][j]=c[j];
            for(int u=b[j];u;u&=u-1)z[i][j]|=1<<(12+2*s[6*i+__builtin_ctz(u)]);
        }
        int u=0;
        for(int i=0;i<20;i++)for(int j=0;j<20;j++)for(int k=0;k<20;k++){
            int q=z[0][i]+z[1][j]+z[2][k];
            key[u]=q;nx[u]=head[hashkey(q)];head[hashkey(q)]=u+1;mask[u]=b[i]|(b[j]<<6)|(b[k]<<12);u++;
        }
        v.clear();
        for(int i=0;i<20;i++)for(int j=0;j<20;j++)for(int k=0;k<20;k++){
            int q=0xffffff-(z[3][i]+z[4][j]+z[5][k]);
            for(int j0=head[hashkey(q)];j0;j0=nx[j0-1])if(key[j0-1]==q)v.push_back(mask[j0-1]|(W(b[i]|(b[j]<<6)|(b[k]<<12))<<18));
        }
        for(int i:key)head[hashkey(i)]=0;
    }
} pl;
struct Face {
    int loc[36],row[6],id;
    R tab;
    R norm() {
        int p[6];
        for(int j=0;j<6;j++)p[tab[j]]=j;
        R t;
        for(int i=0;i<6;i++){
            row[p[tab[6*i]]]=i;
            for(int j=0;j<6;j++)t[6*p[tab[6*i]]+j]=p[tab[6*i+j]];
        }
        return t;
    }
};
struct Data{
    int v[216][4];
    Face F[24];
    void read(const char *w){
        for(int i=0;i<216;i++){
            auto &p=v[i];p[0]=i/36;p[1]=i/6%6;p[2]=i%6;p[3]=w[i]-'0';
            assert(p[3]>=0&&p[3]<6);
            for(int j=0;j<4;j++){
                int a=0;
                for(int l=0;l<4;l++)if(l!=j)a=a*6+p[l];
                auto &r=F[6*j+p[j]];r.tab[a/6]=a%6;r.loc[a/6]=i;
            }
        }
    }
} D;
#ifndef SOLVE18
int main(int argc,char**argv){
    assert(argc==2);
    auto f=fopen(argv[1],"rb");assert(f);pl.init();V v;
    char w[216];map<R,int> memo;map<int,int> hist,mult;
    int count=0,total=0;
    while(fread(w,1,216,f)==216){
        D.read(w);int mi=3000,zero=0;
        for(auto &r:D.F){
            R t=r.norm();auto it=memo.find(t);
            if(it==memo.end()){
                pl.calc(t,v);it=memo.emplace(t,int(v.size())).first;
            }
            mi=min(mi,it->second);zero+=(it->second==0);
        }
        hist[mi]++;mult[zero]++;
        if(!zero){printf("%d %d\n",total,mi);count++;}
        total++;
    }
    fprintf(stderr,"read %d kept %d reduced %d\n",total,count,int(memo.size()));
    for(auto x:hist)fprintf(stderr,"min %d %d\n",x.first,x.second);
    for(auto x:mult)fprintf(stderr,"zero %d %d\n",x.first,x.second);
    fprintf(stderr,"sec %.3f\n",double(clock())/CLOCKS_PER_SEC);
}
#endif

