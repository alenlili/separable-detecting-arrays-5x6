#pragma once
#include "contract.h"
namespace Batch {
// Known T_{i0}, H_i, all T_{0j}, and H'_a,H'_b are in the SAME labels.
// Indices a,b are in 0..4.
// A false result eliminates all choices of the other 7 ordinary order-6
// square faces of the two gap cubes.
inline bool feasiblePrefix(const Problem &pr,const Plane &Ti0,const Plane &Hi,
                           const Five &T0j,int a,int b,
                           const Plane &Ha,const Plane &Hb,Count *stats=nullptr){
    Gate::require(pr.n==6,"six ordinary symbols required");Gate::prefix(pr,Ti0,Hi,T0j,a,Ha,b,&Hb);
    Five forb=T0j;
    forb[a]=join(forb[a],Ha);forb[b]=join(forb[b],Hb);
    Strip s(pr,join(Ti0,Hi),forb);
    s.order[0]=a;s.order[1]=b;int at=2;
    for(int j=0;j<5;j++)if(j!=a&&j!=b)s.order[at++]=j;
    bool result=s.forced([](const Five&){return true;});
    if(stats)*stats=s.cnt;
    return result;
}
// Relax one more gap face. Generate the second cell only after fixing the first.
inline bool feasibleTwo(const Problem &pr,const Plane &Ti0,const Plane &Hi,
                        const Five&T0j,int a,const Plane&Ha,Count*stats=nullptr){
    Gate::require(pr.n==6,"six ordinary symbols required");Gate::prefix(pr,Ti0,Hi,T0j,a,Ha);
    Five forb=T0j;forb[a]=join(forb[a],Ha);
    Strip s(pr,join(Ti0,Hi),forb);
    for(int k=0;k<5;k++)if(s.order[k]==a)swap(s.order[k],s.order[0]);
    bool result=generate(pr,s.c[a],s.cnt,[&](const Plane &first){
        s.chosen[a]=first;
        int h=1,score=1000000;
        for(int t=1;t<5;t++){
            int j=s.order[t];
            int size=sizeOf(minusSet(minusSet(s.freeSet,first),forb[j]));
            if(size<score){h=t;score=size;}
        }
        swap(s.order[1],s.order[h]);
        int j=s.order[1];
        Candidates second;
        for(int i=0;i<7;i++){
            second.order[i]=i;
            for(U p:s.c[j].p[i])if(!(p&first[i]))second.p[i].push_back(p);
            second.maxperm=max(second.maxperm,int(second.p[i].size()));
        }
        sort(second.order,second.order+7,[&](int x,int y){return second.p[x].size()<second.p[y].size();});
        assert(second.maxperm<=148);
        bool ok=Generate<3>(second,s.cnt,6).run([&](const Plane&z){
            s.cnt.pairs++;s.chosen[j]=z;
            auto accept=[](const Five&){return true;};
            return s.forceThird(minusSet(s.freeSet,join(first,z)),accept);
        });
        swap(s.order[1],s.order[h]);
        return ok;
    });
    if(stats)*stats=s.cnt;
    return result;
}
}

