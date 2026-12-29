#pragma once
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using LL=long long;
using Byte=unsigned char;
constexpr int pw(int x,int n){return n==0?1:x*pw(x,n-1);}

// An array over 1,...,q, with q denoting a star. Each nonempty line
// of the residual problem is to be hit exactly once.
template<int q,int d> struct Lines {
    static constexpr int per=pw(q,d-1), size=per*d, volume=per*q;
    using Word=array<int,d>;
    using Entry=uint16_t;
    using Mask=array<Byte,size>;
    struct Row {Entry id[d]; Byte bit[d];};
    Row rows[volume];
    Entry inv[size][q];
    Mask base, now;
    Entry removed[volume];
    int top;
    Entry path[per];
    LL nodes=0,stop=0;
    int maxDepth=0;
    Entry forced[volume*d+1];
    static Word decode(int x){
        Word a;for(int i=d-1;i>=0;i--){a[i]=1+x%q;x/=q;}return a;
    }
    static int col(int i,Word a){
        int k=i;
        for(int j=0;j<d;j++)if(i!=j)k=k*q+a[j]-1;
        return k;
    }
    Lines(){
        base.fill(0);
        for(int u=0;u<volume;u++){
            auto a=decode(u);
            if(count(a.begin(),a.end(),q)>1)continue;
            for(int j=0;j<d;j++){
                int t=col(j,a),h=a[j]-1;
                rows[u].id[j]=t;rows[u].bit[j]=1<<h;
                inv[t][h]=u;base[t]|=1<<h;
            }
        }
    }
    void init(){now=base;top=0;}
    void forbid(int k){
        for(unsigned m=now[k];m;m&=m-1){
            int u=inv[k][__builtin_ctz(m)];
            auto &r=rows[u];
            for(int j=0;j<d;j++)now[r.id[j]]^=r.bit[j];
        }
        assert(!now[k]);
    }
    // Select a point and delete all conflicting points.
    bool select(int u,int &high,int &next){
        auto &r=rows[u];
        next=-1;
        removed[top++]=u;
        for(int j=0;j<d;j++)now[r.id[j]]^=r.bit[j];
        for(int j=0;j<d;j++){
            int h=r.id[j];
            for(unsigned m=now[h];m;m&=m-1){
                int v=inv[h][__builtin_ctz(m)];
                removed[top++]=v;
                auto &s=rows[v];
                for(int i=0;i<d;i++){
                    int k=s.id[i];now[k]^=s.bit[i];
                    if(i==j)continue;
                    unsigned b=now[k];
                    if(!b)return false;
                    if(!(b&(b-1)))forced[high++]=k;
                    else if(__builtin_popcount(b)==2)next=k;
                }
            }
        }
        for(int j=0;j<d;j++)assert(!now[r.id[j]]);
        return true;
    }
    void undo(int start){
        while(top>start){
            auto &s=rows[removed[--top]];
            for(int i=0;i<d;i++)now[s.id[i]]|=s.bit[i];
        }
    }
    template<class F> bool dfs(int depth,int left,F &emit,int lo=0,int high=0,int near=-1){
        nodes++;
        maxDepth=max(depth,maxDepth);
        if(stop&&nodes>=stop)return true;
        if(!left)return emit(path,depth);
        if(!depth){
            int n=0;
            for(int i=0;i<size;i++)if(now[i]){
                n++;
                if(__builtin_popcount(now[i])==1)forced[high++]=i;
            }
            if(n!=d*left)return false;
        }
        while(lo<size&&!now[lo])lo++;
        while(high&&!now[forced[high-1]])high--;
        int h=high?forced[--high]:near,best=q+1;
        if(h<0)for(int k=lo;k<size;k++)if(now[k]){
            int n=__builtin_popcount(now[k]);
            if(n<best){best=n;h=k;if(n<=2)break;}
        }
        assert(h>=0&&now[h]);
        for(unsigned m=now[h];m;m&=m-1){
            int u=inv[h][__builtin_ctz(m)],mark=top,next,nh=high;
            path[depth]=u;
            bool done=select(u,nh,next)&&dfs(depth+1,left-1,emit,lo,nh,next);
            undo(mark);
            if(done)return true;
        }
        return false;
    }
};

template<int q> struct Boundary {
    // P[x]=y for 000xy, Q[x]=y for 00x0y
    using Perm=array<int,q+1>;
    using Pair=array<Perm,2>;
    static Perm inverse(const Perm&p){
        Perm b;for(int i=0;i<=q;i++)b[p[i]]=i;return b;
    }
    static Pair turn(Pair u){return {inverse(u[1]),u[0]};}
    static Perm identity(){Perm p;iota(p.begin(),p.end(),0);return p;}
    static Pair relabel(Pair u,const Perm&s){
        Pair v;
        for(int i=0;i<2;i++)for(int j=0;j<=q;j++)v[i][s[j]]=s[u[i][j]];
        return v;
    }
    static vector<Perm> permutations(int b){
        vector<Perm> all;
        Perm p=identity();
        do{
            if(p[0]==b&&p[b]==0&&p[q]!=q)all.push_back(p);
        }while(next_permutation(p.begin(),p.end()));
        return all;
    }
    static map<Pair,int> representatives(int b){
        assert(b==0||b==1||b==q);
        auto all=permutations(b);
        map<Pair,int> result;
        set<Pair> seen;
        for(auto &p:all)for(auto &r:all){
            Pair v{p,r};
            if(seen.count(v))continue;
            int n=0;
            Pair y=v;
            for(int k=0;k<4;k++){
                Perm s=identity();
                do{ n+=seen.insert(relabel(y,s)).second; }
                while(next_permutation(s.begin()+(b==1?2:1),s.end()-1));
                y=turn(y);
            }
            result[v]=n;
        }
        assert(seen.size()==all.size()*all.size());
        return result;
    }
    using L=Lines<q,3>;
    using Triangle=array<uint16_t,q*q>;
    static int count3(int b){return q*q-q-(b==0);}
    static int count4(int b){return pw(q-1,3)+3*pw(q-1,2)-count3(b);}
    L grid;
    static Perm map2(const Pair&u,int i,bool split){
        // 00xyz or 0x0yz, setting coordinate i of xyz to zero
        if(i==0)return u[0];
        if(i==1)return split?inverse(u[1]):u[1];
        return u[split?1:0];
    }
    void start(const Pair&u,bool split){
        grid.init();
        for(int i=0;i<3;i++){
            auto f=map2(u,i,split);
            for(int x=1;x<=q;x++)if(f[x])grid.forbid(q*q*i+(x-1)*q+f[x]-1);
        }
    }
    template<class Emit> void visit(const Pair&u,bool split,Emit &emit){
        start(u,split);
        grid.dfs(0,count3(u[0][0]),emit);
    }
    using Four=Lines<q,4>;
    Four single;
    vector<Triangle> squares(const Pair&u,bool split){
        vector<Triangle> v;
        auto emit=[&](uint16_t*p,int n){
            v.emplace_back();auto &t=v.back();t.fill(0);
            copy_n(p,n,t.begin());
            return false;
        };
        visit(u,split,emit);return v;
    }
    void startSingle(int b,const Triangle&a,const Triangle&r){
        single.init();
        for(int i=0;i<count3(b);i++){
            int s=a[i],t=r[i];
            single.forbid(s);
            single.forbid(3*Four::per+s);
            single.forbid(Four::per+t);
            single.forbid(2*Four::per+(t%(q*q))*q+t/(q*q));
        }
    }
    static string fmt(const Perm&p){
        string s;
        for(int i:p)s+=char('0'+i);
        return s;
    }
};
