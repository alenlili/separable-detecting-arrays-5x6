#pragma once
#include "orbit.h"
#include <set>
namespace Gate {
// Cover a small block by projections. The incidence relation uses the entire
// labelled face triples and exact frame automorphisms, with no digest keys.
struct PlanStats {
    U groups=0,moves=0,whole=0,keys=0,patterns=0,exact=0,minimum=0;
    U tested=0,unresolved=0,retained=0,states=0;
};
struct Probe {
    U cover=0,weight=0;
    int origin=0;
    Pick p{};
};
struct Answer {
    int count=0,first=-1;
    U weight=0;
    int lower=0;
};
class Cover {
    vector<Probe> options;
    vector<int> member[64];
    map<U,Answer> cache;
    bool exact,cheap;
    static U weight(int s){return (10+s%10)*bit(s/10);}
    Answer best(U m){
        if(!m)return {};
        auto it=cache.find(m);
        if(it!=cache.end())return it->second;
        int first=low(m);
        Answer ret{65,-1,0};
        if(exact){
            int minimum=65;
            for(int i:member[first]){
                auto&a=options[i];Answer q=best(m&~a.cover);
                minimum=min(minimum,q.lower+1);
                q.count++;q.weight+=a.weight;q.first=i;
                if(ret.first<0||(cheap?tie(q.weight,q.count)<tie(ret.weight,ret.count)
                      :tie(q.count,q.weight)<tie(ret.count,ret.weight)))ret=q;
            }
            ret.lower=minimum;
        }else{
            // Select the cheapest marginal cost per covered class. Even
            // the approximation discards only by an actual failed test.
            int count=0;
            for(int i=0;i<(int)options.size();i++){
                int n=pop(m&options[i].cover);
                if(n&&(ret.first<0||options[i].weight*count<ret.weight*n)){
                    count=n;ret={1,i,options[i].weight};
                }
            }
        }
        require(ret.first>=0,"incomplete coverage graph");cache.emplace(m,ret);return ret;
    }
public:
    // Input is at most 64 *whole orbits*, each represented by its first record.
    Cover(const Orbit&orb,const Base&g,const vector<Faces>&v,PlanStats&stats,bool preferCost)
        :exact(v.size()<=18),cheap(preferCost){
        require(!v.empty()&&v.size()<=64,"invalid projection block");
        map<Key,Probe> byKey;
        int q=orb.n;
        for(int j=0;j<(int)v.size();j++){
          vector<Faces> images;
          for(auto&t:orb.moves)images.push_back(t.apply(v[j],q));
          for(int d=0;d<2;d++){
            const auto &u=d?g.col.cells:g.row.cells,&w=d?g.row.cells:g.col.cells;
            const auto &x=d?v[j].c:v[j].r,&y=d?v[j].r:v[j].c;
            for(int i=0;i<q-1;i++){
                auto left=join(u[i],x[i]);U cost[5];
                for(int a=0;a<q-1;a++)cost[a]=weight(score(left,join(w[a],y[a])));
                for(int a=0;a<q-1;a++)for(int b=a+1;b<q-1;b++){
                    Key k{d,i,a,b,x[i],y[a],y[b]};
                    for(size_t m=1;m<images.size();m++){
                        auto&t=orb.moves[m];int dir=d^t.flip;
                        int l=t.slot[d][i],r=t.slot[1-d][a],s=t.slot[1-d][b];
                        if(r>s)swap(r,s);
                        auto&R=dir?images[m].c:images[m].r;auto&C=dir?images[m].r:images[m].c;
                        Key candidate{dir,l,r,s,R[l],C[r],C[s]};
                        if(candidate<k)k=candidate;
                    }
                    auto&z=byKey[k];
                    U wgt=cost[a]+cost[b];
                    if(!z.cover||wgt<z.weight){z.origin=j;z.p={d,i,a,b};z.weight=wgt;}
                    z.cover|=bit(j);
                }
            }
          }
        }
        stats.keys+=byKey.size();
        map<U,Probe> patterns;
        for(auto&item:byKey){
            Probe &z=item.second;auto it=patterns.find(z.cover);
            if(it==patterns.end()||z.weight<it->second.weight)patterns[z.cover]=z;
        }
        stats.patterns+=patterns.size();
        for(auto&item:patterns){
            for(U m=item.first;m;)member[take(m)].push_back(options.size());
            options.push_back(item.second);
        }
    }
    // If the selected probe passes or is cut off, retain its covered input.
    // A full certificate consists only of failed probes and their transports.
    template<class Report>U solve(Engine&engine,const vector<Faces>&v,PlanStats&stats,Report report){
        U left=v.size()==64?~U(0):bit(v.size())-1,keep=0;
        if(exact){stats.exact++;stats.minimum+=best(left).lower;}
        while(left){
            auto&p=options[best(left).first];auto status=engine.solve(p.p,v.at(p.origin));
            stats.tested++;report(p,status,p.cover&left);
            if(!excluded(status)){keep|=p.cover&left;stats.unresolved++;}
            left&=~p.cover;
        }
        stats.states+=cache.size();
        return keep;
    }
};
struct Blocks {
    const Problem &pr;
    Engine engine;
    PlanStats stats;
    Base g{};
    string u,v;
    Orbit orb;
    map<Faces,int,decltype(&lessFaces)> seen{&lessFaces};
    vector<Faces> first;
    vector<int> ids,origin;
    vector<Record> data;
    int read=0,base=0;
    bool cheap;
    explicit Blocks(const Problem&p,bool preferCost=false):pr(p),engine(p),cheap(preferCost){engine.opt.streamSecond=true;}
    template<class Emit,class Trace>void flush(Emit&emit,Trace&trace){
        if(first.empty())return;
        Cover c(orb,g,first,stats,cheap);stats.whole+=first.size();
        auto accepted=c.solve(engine,first,stats,[&](const Probe&p,Status s,U mask){
            trace(base+origin[p.origin]+1,p.p,s,mask,base,ids);
        });
        for(size_t i=0;i<ids.size();i++)if(accepted&bit(ids[i])){
            emit(data[i]);stats.retained++;
        }
        base=read;seen.clear();first.clear();origin.clear();ids.clear();data.clear();
    }
    template<class Emit,class Trace>void feed(const Record&r,Emit&emit,Trace&trace){
        if(r.u!=u||r.v!=v||u.empty()){
            flush(emit,trace);g=align(r,pr);engine.start(g);orb.build(g,pr.n);
            stats.groups++;stats.moves+=orb.moves.size();u=r.u;v=r.v;
        }
        auto f=faces(r,g,pr.n);int k;auto rep=orb.canonical(f,k);
        if(data.size()>=256||(seen.size()>=64&&!seen.count(rep)))flush(emit,trace);
        auto a=seen.emplace(rep,(int)first.size());
        if(a.second){first.push_back(f);origin.push_back(data.size());}
        ids.push_back(a.first->second);data.push_back(r);read++;
    }
};
}
