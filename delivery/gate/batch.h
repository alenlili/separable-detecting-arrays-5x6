#pragma once
// For a row with two forbidden blocks, test its 5 remaining positions.
// Plane[x] stores bits (7*y+z) of triples in x,y,z order. Symbol 0 is star.
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <functional>
#include <numeric>
#include <limits>
namespace Batch {
using U=std::uint64_t;
using Plane=std::array<U,7>;
using Five=std::array<Plane,5>;
using namespace std;
inline U bit(int k){return U(1)<<k;}
inline int pop(U v){return __builtin_popcountll(v);}
inline int low(U a){assert(a);return __builtin_ctzll(a);}
inline int take(U&a){int j=low(a);a&=a-1;return j;}
inline bool apart(const Plane&a,const Plane&b){
    U w=0;for(int x=0;x<7;x++)w|=a[x]&b[x];
    return !w;
}
inline Plane join(Plane a,const Plane&b){
    for(int x=0;x<7;x++)a[x]|=b[x];
    return a;
}
inline Plane minusSet(Plane a,const Plane&b){
    for(int x=0;x<7;x++)a[x]&=~b[x];
    return a;
}
inline int sizeOf(const Plane&a){int n=0;for(auto u:a)n+=pop(u);return n;}
inline int width(int n){return (n+63)/64;}
struct LimitReached {};
struct Count{
    U generated=0,nodes=0,pairs=0,hall=0,third=0,final=0,valid=0;
    U nodeLimit=~U(0);
};
struct Candidates {
    std::vector<U> p[7];
    int order[7],maxperm=0;
    long double load=1;
};
struct Problem {
    int n;
    vector<U> perm[2];
    Plane universe{};
    explicit Problem(int q=6):n(q){
        assert(n==5||n==6);
        for(int x=0;x<=q;x++)for(int y=0;y<=q;y++)for(int z=0;z<=q;z++)
            if((x==0)+(y==0)+(z==0)<=1)universe[x]|=bit(7*y+z);
        int p[7];
        iota(p,p+q+1,0);
        do {
            U m=0;
            for(int i=0;i<=q;i++)if(i||p[i])m|=bit(i*7+p[i]);
            perm[p[0]==0].push_back(m);
        }while(next_permutation(p,p+q+1));
    }
    int choices(Candidates&c,const Plane&domain,const Plane&forced={})const{
        c.load=1;c.maxperm=0;
        for(int i=0;i<=n;i++){
            c.order[i]=i;c.p[i].clear();
            for(U u:perm[i==0])if(!(u&~domain[i])&&!(forced[i]&~u))c.p[i].push_back(u);
            c.maxperm=max(c.maxperm,int(c.p[i].size()));
            c.load*=c.p[i].size();
        }
        sort(c.order,c.order+n+1,[&](int x,int y){return c.p[x].size()<c.p[y].size();});
        return width(c.maxperm);
    }
};
template<int W> struct Bits{
    U value[W]={};
    void set(int i){value[i/64]|=bit(i%64);}
    bool meet(const Bits&a,const Bits&b){
        U t=0;for(int k=0;k<W;k++)t|=value[k]=a.value[k]&b.value[k];
        return t!=0;
    }
};
template<int W> class Generate{
    using Mask=Bits<W>;
    using Stack=array<Mask,7>;
    using Matrix=array<vector<Mask>,7>;
    Matrix ban[7]; // [row][other row][perm of row] gives allowed other permutations
    Plane cur{};
    const Candidates &cand;
    Count &cnt;
    int n;
    template<class Callback>
    bool dfs(int dep,const Stack& avail,Callback& send){
        if(++cnt.nodes>cnt.nodeLimit)throw LimitReached{};
        int x=cand.order[dep];
        for(int k=0;k<W;k++)for(U m=avail[x].value[k];m;){
            int j=k*64+take(m);
            cur[x]=cand.p[x][j];
            if(dep==n){cnt.generated++;return send(cur);}
            Stack next;
            int t=dep+1;
            for(;t<=n;t++){
                int y=cand.order[t];
                if(!next[y].meet(avail[y],ban[x][y][j]))break;
            }
            if(t>n&&dfs(dep+1,next,send))return true;
        }
        return false;
    }
public:
    Generate(const Candidates&c,Count&measures,int q):cand(c),cnt(measures),n(q){}
    template<class Callback>bool run(Callback send){
        assert(width(cand.maxperm)<=W);
        Stack root;
        for(int d=0;d<=n;d++){
            int x=cand.order[d];
            for(int j=0;j<(int)cand.p[x].size();j++)root[x].set(j);
            for(int e=d+1;e<=n;e++){
                int y=cand.order[e];
                auto &m=ban[x][y];m.resize(cand.p[x].size());
                // A candidate in row x forbids at most seven point-buckets in row y.
                Mask forbidden[49];
                for(int k=0;k<(int)cand.p[y].size();k++){
                    for(U v=cand.p[y][k];v;)forbidden[take(v)].set(k);
                }
                Mask all{};
                for(int k=0;k<(int)cand.p[y].size();k++)all.set(k);
                for(int j=0;j<(int)cand.p[x].size();j++){
                    auto&b=m[j];b=all;
                    for(U v=cand.p[x][j];v;){
                        auto &f=forbidden[take(v)];
                        for(int t=0;t<W;t++)b.value[t]&=~f.value[t];
                    }
                }
            }
        }
        return dfs(0,root,send);
    }
};
template<class Callback>
bool generate(const Problem &pr,const Candidates&c,Count&cnt,Callback send){
    if(c.load==0)return false;
    int w=width(c.maxperm);
    if(w==1)return Generate<1>(c,cnt,pr.n).run(send);
    if(w==2)return Generate<2>(c,cnt,pr.n).run(send);
    if(w<=4)return Generate<4>(c,cnt,pr.n).run(send);
    if(w<=8)return Generate<8>(c,cnt,pr.n).run(send);
    return Generate<68>(c,cnt,pr.n).run(send); // 4320 permutations at most
}
struct PairTail {
    // Colors c=0,1. In every connected component either orientation may be forbidden.
    Plane a[2]{},comp[49]{};
    int freeCount=0;
    bool solve(const Plane&rest,const Plane&ban0,const Plane&ban1){
        int by[49]={};a[0]={};a[1]={};freeCount=0;
        for(int x=0;x<7;x++)for(U t=rest[x];t;)by[take(t)]|=1<<x;
        struct Point {int x,j,c;} q[96];
        for(int i=0;i<7;i++)while(U left=rest[i]&~(a[0][i]|a[1][i])){
            Plane cc{};
            int head=0,tail=0,allow=3;
            auto paint=[&](int x,int j,int c){
                if(a[1-c][x]&bit(j))return false;
                if(!(a[c][x]&bit(j))){
                    const U b=bit(j);
                    if(ban0[x]&b)allow&=~(1<<c);
                    if(ban1[x]&b)allow&=~(1<<(1-c));
                    if(!allow)return false;
                    cc[x]|=b;a[c][x]|=b;assert(tail<96);
                    q[tail++]={x,j,c};
                }
                return true;
            };
            if(!paint(i,low(left),0))return false;
            while(head<tail){
                auto v=q[head++];int x=v.x,j=v.j,c=1-v.c;
                U m=rest[x]^bit(j);
                if(!paint(low(by[j]^(1<<x)),j,c))return false;
                if(!paint(x,low(m&(127ULL<<(j/7*7))),c))return false;
                if(!paint(x,low(m&(0x40810204081ULL<<(j%7))),c))return false;
            }
            if(allow==3)comp[freeCount++]=cc;
            if(allow==2)for(int x=0;x<7;x++){a[0][x]^=cc[x];a[1][x]^=cc[x];}
        }
        return true;
    }
};
struct Strip {
    const Problem &pr;
    Plane freeSet;
    Five no;
    Candidates c[5];
    int order[5]={};
    vector<Plane> pool[5];
    Five chosen{};
    Count cnt;
    Strip(const Problem&p,const Plane&ban,const Five&b):pr(p),freeSet(minusSet(p.universe,ban)),no(b){
        for(int i=0;i<p.n-1;i++){
            order[i]=i;
            pr.choices(c[i],minusSet(freeSet,no[i]));
        }
        sort(order,order+p.n-1,[&](int i,int j){return c[i].load<c[j].load;});
    }
    void build(int i){
        generate(pr,c[i],cnt,[&](const Plane&a){pool[i].push_back(a);return false;});
    }
    template<class Callback>
    bool last(const Plane&rest,Callback&send){
        cnt.final++;
        PairTail tail;
        int i=order[pr.n-3],j=order[pr.n-2];
        if(!tail.solve(rest,no[i],no[j]))return false;
        chosen[i]=tail.a[0];chosen[j]=tail.a[1];
        for(U v=0;v<bit(tail.freeCount);v++){
            if(v){
                int t=low(v);
                for(int x=0;x<7;x++){
                    chosen[i][x]^=tail.comp[t][x];chosen[j][x]^=tail.comp[t][x];
                }
            }
            cnt.valid++;
            if(send(chosen))return true;
        }
        return false;
    }
    // Two precomputed cells. With three left, points prohibited in the last
    // two must all belong to the third. Try the smallest allowed third domain.
    template<class Callback>
    bool forceThird(const Plane& left,Callback &send){
        int best=2;
        int costBest=1000000;
        Plane forced[5]{};
        for(int t=2;t<5;t++){
            int j=order[2+(t-1)%3],k=order[2+t%3];
            int score=0;
            for(int x=0;x<7;x++){
                forced[t][x]=left[x]&no[j][x]&no[k][x];
                if(forced[t][x]&no[order[t]][x])return false;
                score+=pop(left[x]&~no[order[t]][x])-2*pop(forced[t][x]);
            }
            if(score<costBest){best=t;costBest=score;}
        }
        int col=order[best];Candidates filtered;
        for(int x=0;x<7;x++){
            filtered.order[x]=x;
            for(U p:c[col].p[x])if(!(p&~left[x])&&!(forced[best][x]&~p))filtered.p[x].push_back(p);
            if(filtered.p[x].empty())return false;
            filtered.maxperm=max(filtered.maxperm,int(filtered.p[x].size()));
        }
        cnt.hall++;
        sort(filtered.order,filtered.order+7,[&](int i,int j){
            return filtered.p[i].size()<filtered.p[j].size();});
        // 3-regular bipartite subgraph, permanent at most 54 (see bounds.cpp).
        assert(filtered.maxperm<=54);
        swap(order[2],order[best]);
        bool found=Generate<1>(filtered,cnt,6).run([&](const Plane&d){
            cnt.third++;chosen[col]=d;
            return last(minusSet(left,d),send);
        });
        swap(order[2],order[best]);
        return found;
    }
    // Return true only when the callback asks to stop.
    template<class Callback>bool forced(Callback send){
        for(int t=0;t<2;t++){
            int j=order[t];
            if(pool[j].empty())build(j);
            if(pool[j].empty())return false;
        }
        int i=order[0],j=order[1];
        for(const Plane&a:pool[i])for(const Plane&b:pool[j])if(apart(a,b)){
            cnt.pairs++;chosen[i]=a;chosen[j]=b;
            Plane left=minusSet(freeSet,join(a,b));
            if(pr.n==5?last(left,send):forceThird(left,send))return true;
        }
        return false;
    }
    template<class Callback>bool visit(Callback send){
        for(int t=0;t<pr.n-3;t++){
            int j=order[t];
            if(pool[j].empty())build(j);
            if(pool[j].empty())return false;
        }
        sort(order,order+pr.n-3,[&](int i,int j){return pool[i].size()<pool[j].size();});
        int i=order[0],j=order[1],k=order[2];
        // Index third choices by the 324 point positions of the first and second.
        int w=pr.n==6?width(pool[k].size()):0;
        if((343+pool[j].size())*w>250000)return forced(send);
        vector<U> forbidden(343*w),cache(w);
        if(w)for(int t=0;t<int(pool[k].size());t++)for(int x=0;x<7;x++)for(U m=pool[k][t][x];m;){
            int r=49*x+take(m);
            forbidden[w*r+t/64]|=bit(t%64);
        }
        auto mark=[&](const Plane&p,U*v){
            for(int x=0;x<7;x++)for(U m=p[x];m;){
                int r=49*x+take(m);
                for(int t=0;t<w;t++)v[t]|=forbidden[w*r+t];
            }
        };
        vector<U> bcache(pool[j].size()*w);
        if(w)for(int t=0;t<int(pool[j].size());t++)mark(pool[j][t],bcache.data()+t*w);
        for(auto &a:pool[i]){
            chosen[i]=a;
            if(w){
                fill(cache.begin(),cache.end(),0);
                if(pool[k].size()%64)cache.back()=~(bit(pool[k].size()%64)-1);
                mark(a,cache.data());
            }
            for(int z=0;z<int(pool[j].size());z++){
                auto &b=pool[j][z];
                if(!apart(a,b))continue;
                cnt.pairs++;
                chosen[j]=b;
                auto left=minusSet(freeSet,join(a,b));
                if(!w){if(last(left,send))return true;continue;}
                for(int t=0;t<w;t++)for(U m=~(cache[t]|bcache[z*w+t]);m;){
                    chosen[k]=pool[k][64*t+take(m)];
                    cnt.third++;
                    if(last(minusSet(left,chosen[k]),send))return true;
                }
            }
        }
        return false;
    }
};
}


