#pragma once
#include "orbit.h"
#include <iostream>
#include <fstream>
namespace Gate {
inline void report(std::ostream& out,const Stats&s){
    out<<" groups "<<s.groupChanges<<" calls "<<s.calls<<" hits "<<s.cache;
    for(int k=0;k<5;k++)out<<' '<<name(Status(k))<<' '<<s.verdicts[k];
    out<<" pool_queries "<<s.poolQueries<<" pool_hits "<<s.poolCached<<" abort "<<s.discarded
       <<" stored_peak "<<s.livePeak<<" maxpool "<<s.peak<<" built "<<s.built<<" nodes "<<s.nodes
       <<" stream "<<s.streamed<<" relaxed "<<s.relaxed<<" products "<<s.cross<<" pairs "<<s.pairs<<" supported "<<s.supported<<" third "<<s.third;
}
inline Pick pick(const string&mode,const Engine&e,const Base&g,const Faces&f,int n){
    if(mode=="route")return e.route(f);
    if(mode=="fixed")return {0,0,n-2,2};
    return Gate::select(g,f,n,mode=="same"||mode=="plain");
}
inline void modeCheck(const string&mode,Engine&e){
    require(mode=="orbit"||mode=="route"||mode=="same"||mode=="fixed"||mode=="auto"||mode=="plain","unknown mode");
    if(mode=="plain"){e.opt.cacheVerdicts=false;e.opt.cachePools=false;}
}
struct Stream {
    const Problem&pr;
    Engine engine;
    string mode;
    Base g{};
    string u,v;
    Orbit orbit;
    U transforms=0;
    explicit Stream(const Problem&p,const string&m):pr(p),engine(p),mode(m){modeCheck(mode,engine);}
    Status one(const Record&r,Pick& p){
        if(r.u!=u||r.v!=v||u.empty()){
            g=align(r,pr);engine.start(g);u=r.u;v=r.v;
            if(mode=="orbit"){orbit.build(g,pr.n);transforms+=orbit.moves.size();}
        }
        const auto f=faces(r,g,pr.n);
        if(mode=="orbit"){
            int idx=0;auto w=orbit.canonical(f,idx);
            auto a=Gate::select(g,w,pr.n,false);
            p=orbit.moves[idx].undo(a,pr.n);
            return orbit.test(engine,p,f);
        }
        p=pick(mode,engine,g,f,pr.n);
        return engine.solve(p,f);
    }
};
}
