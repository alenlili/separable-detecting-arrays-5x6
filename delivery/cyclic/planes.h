#pragma once
#include "levels.h"
namespace planes {
using L=Boundary<6>;
using Perm=L::Perm;
using Pair=L::Pair;
struct Plane {
    Pair gh,pq;
    L::Triangle a;
};
constexpr int f(int x){return (x+1)%7;}
constexpr int minus7(int x,int y){return (14-x-y)%7;}
int invert(int x){for(int i=1;i<7;i++)if(x*i%7==1)return i;abort();}
Pair reflect(Pair gh){
    Perm g=gh[0],h=gh[1];
    int m=invert(h[0]);
    Pair out;
    for(int i=0;i<=6;i++){
        int j=(m*h[i]+6)%7;
        out[0][j]=m*g[i]%7;out[1][j]=m*f(i)%7;
    }
    return out;
}
vector<Plane> all(bool fold=true){
    vector<Plane> planes;
    Perm p=L::identity();
    do{
        if(p[p[0]]!=0||p[6]==6)continue;
        auto back=L::inverse(p);
        int d=f(back[6]);
        Perm g,h,r;
        for(int i=0;i<=6;i++)g[p[i]]=(7+d-f(i))%7;
        for(int i=0;i<=6;i++)h[p[i]]=minus7(1,g[i]);
        if(h[6])continue;
        assert(!g[6]&&h[0]==7-d);
        auto hi=L::inverse(h);
        for(int i=0;i<=6;i++){
            r[i]=hi[minus7(f(i),g[0])];
            assert((f(i)+g[p[i]]+h[0])%7==0);
            assert((1+g[i]+h[p[i]])%7==0);
        }
        assert(r[0]==p[0]&&r[r[0]]==0&&r[6]!=6);
        Pair gh{g,h};
        auto t=reflect(gh);
        assert(reflect(t)==gh);
        if(fold&&t<gh)continue;
        L::Triangle a{};
        int n=0;
        for(int x=1;x<=6;x++)for(int y=1;y<=6;y++){
            int z=hi[minus7(f(x),g[y])];
            if(z&&(x!=6||y!=6))a[n++]=36*(x-1)+6*(y-1)+z-1;
        }
        assert(n==L::count3(p[0]));
        planes.push_back({gh,{p,r},a});
    }while(next_permutation(p.begin(),p.end()));
    return planes;
}
}
