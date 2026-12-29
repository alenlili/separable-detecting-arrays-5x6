#pragma once
#include "contract.h"
#include <map>
#include <memory>
#include <tuple>
#include <utility>

namespace Gate {
using namespace Batch;
enum class Status { NoPair, NoThird, NoTail, Possible, Deferred };
inline bool excluded(Status s){return s==Status::NoPair||s==Status::NoThird||s==Status::NoTail;}
inline const char* name(Status s){
    static const char *title[]={"no_pair","no_third","no_tail","possible","deferred"};
    return title[static_cast<int>(s)];
}
struct Stats {
    U calls=0,cache=0,poolQueries=0,poolCached=0,built=0,discarded=0,peak=0,livePeak=0;
    U cross=0,pairs=0,supported=0,third=0,nodes=0,groupChanges=0,streamed=0,relaxed=0;
    U verdicts[5]={},misses[5]={};
};
struct Options {
    unsigned maxRows=256, maxPool=8192, maxNodes=262144, maxPairs=2048;
    U maxProduct=1500000;
    size_t poolStorage=49152, poolKeys=4096, verdictKeys=4096;
    bool cachePools=true,cacheVerdicts=true,streamSecond=false;
};
// Index for projecting a yz domain onto its supported row permutations.
struct RowIndex {
    const Problem &pr;
    U has[2][49][68]{};
    explicit RowIndex(const Problem&p):pr(p){
        for(int t=0;t<2;t++)for(int i=0;i<(int)p.perm[t].size();i++)
            for(U z=p.perm[t][i];z;)has[t][take(z)][i/64]|=bit(i%64);
    }
    bool build(const Plane&domain,Candidates &c,const Options&opt,const Plane&must={})const{
        for(int x=0;x<=pr.n;x++){
            const int t=!x;
            const int cnt=pr.perm[t].size(),words=width(cnt);
            U banned[68]={};
            if(must[x]&~domain[x])return false;
            for(U m=pr.universe[x]&~domain[x];m;){
                auto &z=has[t][take(m)];
                for(int j=0;j<words;j++)banned[j]|=z[j];
            }
            for(U m=must[x];m;){
                auto &z=has[t][take(m)];
                for(int j=0;j<words;j++)banned[j]|=~z[j];
            }
            if(cnt%64)banned[words-1]|=~(bit(cnt%64)-1);
            auto &row=c.p[x];row.reserve(32);
            for(int j=0;j<words;j++)for(U m=~banned[j];m;){
                if(row.size()>=opt.maxRows)throw LimitReached{};
                row.push_back(pr.perm[t][64*j+take(m)]);
            }
            if(row.empty())return false;
            c.order[x]=x;
            c.maxperm=max(c.maxperm,int(row.size()));
        }
        sort(c.order,c.order+pr.n+1,[&](int a,int b){return c.p[a].size()<c.p[b].size();});
        return true;
    }
};
struct Key {
    int axis,i,a,b;
    Plane h,ha,hb;
    bool operator<(const Key&k)const{
        return tie(axis,i,a,b,h,ha,hb)<tie(k.axis,k.i,k.a,k.b,k.h,k.ha,k.hb);
    }
};
struct Pick { int axis,i,a,b; };
inline int score(const Plane&u,const Plane&v){
    int s=0;
    for(int x=0;x<7;x++)s+=(x?5:3)*pop(u[x]&v[x]);
    return s;
}
// first two slots of x7q's quick() if legacy=true; otherwise compare both axes.
inline Pick select(const Base&g,const Faces&f,int n,bool legacy){
    Pick best{};int cost=numeric_limits<int>::max();
    for(int d=0;d<(legacy?1:2);d++){
        auto &u=d?g.col.cells:g.row.cells;auto &x=d?f.c:f.r;
        auto &v=d?g.row.cells:g.col.cells;auto &y=d?f.r:f.c;
        for(int i=0;i<n-1;i++){
            Plane t=join(u[i],x[i]);int m[5],ord[5];
            for(int j=0;j<n-1;j++){m[j]=score(t,join(v[j],y[j]));ord[j]=j;}
            sort(ord,ord+n-1,[&](int a,int b){return m[a]<m[b];});
            int c=m[ord[0]]+2*m[ord[1]]+(legacy?m[ord[2]]:0);
            if(c<cost){cost=c;best={d,i,ord[0],ord[1]};}
        }
    }
    return best;
}
class Engine {
    using List=vector<Plane>;
    using Ref=shared_ptr<List>;
    const Problem &pr;
    RowIndex rows;
    Base group{};
    bool active=false,local=false;
    map<Plane,Ref> pools;
    size_t storage=0;
    map<Key,Status> outcomes;
    Ref pool(const Plane&domain){
        ++stats.poolQueries;
        auto it=pools.find(domain);
        if(it!=pools.end()){stats.poolCached++;return it->second;}
        auto out=make_shared<List>();
        Candidates c;
        Count cnt;cnt.nodeLimit=opt.maxNodes;
        try{
            if(rows.build(domain,c,opt)){
                auto collect=[&](const Plane&p){
                    if(out->size()>=opt.maxPool)throw LimitReached{};
                    out->push_back(p);return false;
                };
                if(c.maxperm<=64)Generate<1>(c,cnt,pr.n).run(collect);
                else if(c.maxperm<=128)Generate<2>(c,cnt,pr.n).run(collect);
                else if(c.maxperm<=192)Generate<3>(c,cnt,pr.n).run(collect);
                else if(c.maxperm<=256)Generate<4>(c,cnt,pr.n).run(collect);
                else throw LimitReached{};
            }
        }catch(const LimitReached&){++stats.discarded;stats.nodes+=cnt.nodes;throw;}
        stats.nodes+=cnt.nodes;stats.built+=out->size();stats.peak=max(stats.peak,U(out->size()));
        if(opt.cachePools&&out->size()<=opt.poolStorage){
            if(storage+out->size()>opt.poolStorage||pools.size()>=opt.poolKeys){pools.clear();storage=0;}
            storage+=out->size();stats.livePeak=max(stats.livePeak,U(storage));
            pools.emplace(domain,out);
        }
        return out;
    }
    Status inspect(const Key&k,bool two=false){
        const auto &u=k.axis?group.col.cells:group.row.cells;
        const auto &v=k.axis?group.row.cells:group.col.cells;
        Plane r=minusSet(pr.universe,join(u[k.i],k.h));
        Plane d1=minusSet(r,join(v[k.a],k.ha)),d2=two?Plane{}:minusSet(r,join(v[k.b],k.hb));
        int firstSlot=k.a,secondSlot=k.b;
        if(!two&&sizeOf(d1)>sizeOf(d2)){swap(d1,d2);swap(firstSlot,secondSlot);}
        Ref left=pool(d1);if(left->empty())return Status::NoPair;
        Ref right;
        if(!two&&(!opt.streamSecond||sizeOf(d2)<=182)){
            try{right=pool(d2);}catch(const LimitReached&){if(!opt.streamSecond)throw;}
            if(right&&right->empty())return Status::NoPair;
            if(right&&U(left->size())*right->size()>opt.maxProduct){
                if(!opt.streamSecond)throw LimitReached{};
                right.reset();
            }
        }
        bool foundPair=false,foundThird=false;
        U pairs=0;Count third;third.nodeLimit=opt.maxNodes;
        auto inspectPair=[&](const Plane&a,const Plane&b,int other){
            int t[3]={},nt=0;
            for(int j=0;j<pr.n-1;j++)if(j!=firstSlot&&j!=other)t[nt++]=j;
            if(++pairs>opt.maxPairs)throw LimitReached{};
            foundPair=true;stats.pairs++;
            Plane rest=minusSet(r,join(a,b));
            PairTail tail;
            if(pr.n==5){
                return tail.solve(rest,v[t[0]],v[t[1]]);
            }
            // Remaining bans are ordinary faces of the same boundary and disjoint.
            // The most restricted of them is selected only after the first two.
            int best=0,m=1000;
            for(int j=0;j<3;j++){
                int s=sizeOf(minusSet(rest,v[t[j]]));
                if(s<m){best=j;m=s;}
            }
            Candidates c;
            if(!rows.build(minusSet(rest,v[t[best]]),c,opt))return false;
            ++stats.supported;require(c.maxperm<=54,"third cell degree bound");
            auto check=[&](const Plane&p){
                foundThird=true;stats.third++;
                return tail.solve(minusSet(rest,p),v[t[(best+1)%3]],v[t[(best+2)%3]]);
            };
            U before=third.nodes;
            bool ok;
            try{ok=Generate<1>(c,third,6).run(check);}
            catch(const LimitReached&){stats.nodes+=third.nodes-before;throw;}
            stats.nodes+=third.nodes-before;
            return ok;
        };
        if(right){
            for(const Plane&a:*left)for(const Plane&b:*right){
                ++stats.cross;
                if(apart(a,b)&&inspectPair(a,b,secondSlot))return Status::Possible;
            }
        }else{
            // Regenerate only the supported second choices for each first.
            // The residual line degree is at most four.
            stats.streamed++;Count second;second.nodeLimit=opt.maxNodes;
            bool relax=two||(pr.n==6&&sizeOf(d2)>186);
            if(relax)stats.relaxed++;
            for(const Plane&a:*left){
                Candidates c;
                int other=secondSlot;
                Plane allowed=minusSet(d2,a);
                if(relax){
                    // Drop the second gap, choose its replacement separately
                    // for each first placement. A success is inconclusive.
                    Plane rem=minusSet(r,a);int best=1000;
                    for(int j=0;j<pr.n-1;j++)if(j!=firstSlot){
                        Plane q=minusSet(rem,v[j]);int score=sizeOf(q);
                        if(score<best){best=score;other=j;allowed=q;}
                    }
                }
                if(!rows.build(allowed,c,opt))continue;
                require(c.maxperm<=148,"second cell degree bound");
                auto visit=[&](const Plane&b){return inspectPair(a,b,other);};
                U before=second.nodes;bool ok;
                try{ok=Generate<3>(c,second,pr.n).run(visit);}
                catch(const LimitReached&){stats.nodes+=second.nodes-before;throw;}
                stats.nodes+=second.nodes-before;
                if(ok)return relax&&!two?Status::Deferred:Status::Possible;
            }
        }
        if(!foundPair)return Status::NoPair;
        return (pr.n==6&&!foundThird)?Status::NoThird:Status::NoTail;
    }
public:
    Stats stats;
    Options opt;
    explicit Engine(const Problem&p):pr(p),rows(p){}
    void start(const Base&g){
        if(!active||local||!(g==group)){
            require(g.row.center==g.col.center,"misaligned slices");
            for(auto d:{&g.row,&g.col}){
                Gate::pair(d->center,d->gap,pr.n);Plane used=join(d->center,d->gap);
                for(int j=0;j<pr.n-1;j++){
                    plane(d->cells[j],pr.n,false);require(apart(used,d->cells[j]),"non-disjoint boundary");
                    used=join(used,d->cells[j]);
                }
                require(used==pr.universe,"incomplete boundary");
            }
            group=g;active=true;local=false;stats.groupChanges++;clear();
        }
    }
    // Single relaxed row (for tests or callers without a second entire slice).
    void startLine(const Plane&ti,const Five&top){
        plane(ti,pr.n,false);Plane used{};
        for(int j=0;j<pr.n-1;j++){
            plane(top[j],pr.n,false);
            require(apart(used,top[j]),"overlapping top faces");
            used=join(used,top[j]);
        }
        group={};group.row.cells[0]=ti;group.col.cells=top;
        active=true;local=true;stats.groupChanges++;clear();
    }
    void clear(){pools.clear();outcomes.clear();storage=0;}
    void reset(){clear();stats={};active=false;local=false;}
    Status solveTwo(int axis,int i,int a,const Plane&h,const Plane&ha){
        require(active&&(axis==0||axis==1)&&(!local||(!axis&&!i)),"invalid two-face context");
        require(pr.n==6&&i>=0&&i<5&&a>=0&&a<5,"invalid two-face slots");
        const auto&u=axis?group.col.cells:group.row.cells;
        const auto&v=axis?group.row.cells:group.col.cells;
        Gate::pair(u[i],h,pr.n);Gate::pair(v[a],ha,pr.n);
        stats.calls++;Status status;
        try{status=inspect({axis,i,a,-1,h,ha,{}},true);}catch(const LimitReached&){status=Status::Deferred;}
        stats.verdicts[int(status)]++;stats.misses[int(status)]++;
        return status;
    }
    // Use an already proved obstruction anywhere in the same labelled cross.
    // If none is available, choose a cheap pair on either axis.
    Pick route(const Faces&f)const{
        require(active&&!local,"a complete group is required");
        int best=numeric_limits<int>::max();Pick p{};
        for(int axis=0;axis<2;axis++){
            const auto &u=axis?group.col.cells:group.row.cells;
            const auto &v=axis?group.row.cells:group.col.cells;
            const auto &h=axis?f.c:f.r;const auto &y=axis?f.r:f.c;
            for(int i=0;i<pr.n-1;i++){
                Plane t=join(u[i],h[i]);int cost[5];
                for(int j=0;j<pr.n-1;j++){
                    Plane w=join(v[j],y[j]);
                    cost[j]=score(t,w);
                    if(!pools.empty()){
                        auto it=pools.find(minusSet(pr.universe,join(t,w)));
                        if(it!=pools.end()&&it->second->size()<=256)cost[j]-=17;
                    }
                }
                for(int a=0;a<pr.n-1;a++)for(int b=a+1;b<pr.n-1;b++){
                    if(!outcomes.empty()){
                        auto it=outcomes.find({axis,i,a,b,h[i],y[a],y[b]});
                        if(it!=outcomes.end()&&excluded(it->second))return {axis,i,a,b};
                    }
                    int c=cost[a]+cost[b]+max(cost[a],cost[b]);
                    if(c<best){best=c;p={axis,i,a,b};}
                }
            }
        }
        return p;
    }
    Status solve(int axis,int i,int a,int b,Plane h,Plane ha,Plane hb){
        require(active&&(axis==0||axis==1),"start a valid group first");
        require(!local||(!axis&&!i),"wrong row in single-line mode");
        int m=pr.n-1;
        require(i>=0&&i<m&&a>=0&&b>=0&&a<m&&b<m&&a!=b,"invalid gate slots");
        if(a>b){swap(a,b);swap(ha,hb);}
        Key k{axis,i,a,b,h,ha,hb};
        stats.calls++;
        if(opt.cacheVerdicts){
            auto it=outcomes.find(k);
            if(it!=outcomes.end()){
                stats.cache++;stats.verdicts[int(it->second)]++;return it->second;
            }
        }
        const auto&u=axis?group.col.cells:group.row.cells;
        const auto&v=axis?group.row.cells:group.col.cells;
        Gate::pair(u[i],h,pr.n);Gate::pair(v[a],ha,pr.n);Gate::pair(v[b],hb,pr.n);
        Status status;
        try{status=inspect(k);}catch(const LimitReached&){status=Status::Deferred;}
        if(opt.cacheVerdicts&&status!=Status::Deferred){
            if(outcomes.size()>=opt.verdictKeys)outcomes.clear();
            outcomes.emplace(k,status);
        }
        stats.verdicts[int(status)]++;stats.misses[int(status)]++;
        return status;
    }
    Status solve(Pick p,const Faces&f){
        auto &x=p.axis?f.c:f.r;auto &y=p.axis?f.r:f.c;
        return solve(p.axis,p.i,p.a,p.b,x.at(p.i),y.at(p.a),y.at(p.b));
    }
};
}
