#pragma once
#include "levels.h"
template<int q> struct Windows {
    using U=Boundary<q>;
    using W=array<int,5>;
    using Table=set<W>;
    static constexpr int size=pw(q,4),volume=size*q;
    static constexpr int allowed=pw(q-1,4)+4*pw(q-1,3);
    struct Option { W word;int n;array<int,5> col,bit; };
    vector<Option> options;
    int by[size][q];
    array<Byte,size> base,now;
    int stack[volume],path[size],top;
    LL visits=0;
    static int encode(const W&w){
        int h=0;
        for(int i=0;i<4;i++)h=q*h+w[i]-1;
        return h;
    }
    Windows(){
        base.fill(0);
        for(int k=0;k<volume;k++){
            W w=Lines<q,5>::decode(k);
            if(count(w.begin(),w.end(),q)>1)continue;
            W t=w;
            bool least=true;
            for(int i=0;i<5;i++){
                rotate(t.begin(),t.begin()+1,t.end());
                if(t<w)least=false;
            }
            if(!least)continue;
            int id=options.size();
            options.emplace_back();
            auto &r=options.back();
            r.word=w;r.n=0;
            do{
                int h=encode(t),j=t[4]-1;
                assert(!(base[h]&(1<<j)));
                by[h][j]=id;base[h]|=1<<j;
                r.col[r.n]=h;r.bit[r.n]=1<<j;r.n++;
                rotate(t.begin(),t.begin()+1,t.end());
            }while(t!=w);
            assert(r.n==5||r.n==1);
            for(int i=0;i<r.n;i++)for(int j=0;j<i;j++)assert(r.col[i]!=r.col[j]);
        }
        int valid=0;for(auto m:base)valid+=bool(m);assert(valid==allowed);
    }
    void kill(int h){
        for(unsigned m=now[h];m;m&=m-1){
            int id=by[h][__builtin_ctz(m)];
            stack[top++]=id;
            const auto &s=options[id];
            for(int j=0;j<s.n;j++){
                int k=s.col[j];
                assert(now[k]&s.bit[j]);now[k]^=s.bit[j];
            }
        }
    }
    void undo(int old){
        while(top>old){
            const auto &s=options[stack[--top]];
            for(int j=0;j<s.n;j++)now[s.col[j]]|=s.bit[j];
        }
    }
    template<class F> bool dfs(int depth,int left,F &emit){
        visits++;
        if(!left)return emit(path,depth);
        int h=-1,n=0,score=q+1;
        for(int j=0;j<size;j++)if(now[j]){
            n++;
            if(__builtin_popcount(now[j])<score){
                score=__builtin_popcount(now[j]);h=j;
            }
        }
        if(n!=left)return false;
        for(unsigned m=now[h];m;m&=m-1){
            int id=by[h][__builtin_ctz(m)],old=top;
            auto &o=options[id];
            path[depth]=id;
            for(int j=0;j<o.n;j++)kill(o.col[j]);
            bool done=dfs(depth+1,left-o.n,emit);
            undo(old);
            if(done)return true;
        }
        return false;
    }
    template<class F> bool solve(const uint16_t*p,int n,F &emit){
        now=base;top=0;
        for(int j=0;j<n;j++)kill(p[j]);
        return dfs(0,allowed-n,emit);
    }
    static void add(Table &s,W w){
        assert(count(w.begin(),w.end(),q)<=1);
        for(int i=0;i<5;i++){
            s.insert(w);rotate(w.begin(),w.begin()+1,w.end());
        }
    }
    static void save(const Table &s,ostream &out){
        int n=0;
        for(auto &w:s)if(w[0]==0&&find(w.begin(),w.end(),q)==w.end()){
            for(int j=1;j<=4;j++)out<<w[j];
            n++;
        }
        assert(n==(q-1)*q*q);
        out<<'\n';
        assert(out);
    }
    static Table repeat(const typename U::Pair&v,const typename U::Triangle&a,
                        const typename U::Triangle&b,const uint16_t*p,int n){
        Table s;
        for(int x=0;x<=q;x++){
            add(s,{0,0,0,x,v[0][x]});
            add(s,{0,0,x,0,v[1][x]});
        }
        for(int i=0;i<U::count3(v[0][0]);i++){
            auto t=U::L::decode(a[i]),u=U::L::decode(b[i]);
            add(s,{0,0,t[0],t[1],t[2]});
            add(s,{0,u[0],0,u[1],u[2]});
        }
        for(int i=0;i<n;i++){
            auto t=U::Four::decode(p[i]);add(s,{0,t[0],t[1],t[2],t[3]});
        }
        set<array<int,4>> used;
        for(auto w:s){
            assert(find(w.begin(),w.end(),0)!=w.end());
            assert(used.insert({w[0],w[1],w[2],w[3]}).second);
        }
        assert((int)used.size()==(q+4)*q*q*q-allowed+n);
        return s;
    }
    Table check(Table s,const int*p,int n){
        for(int i=0;i<n;i++)add(s,options[p[i]].word);
        assert((int)s.size()==(q+4)*q*q*q);
        Table rows;
        for(auto w:s)if(!count(w.begin(),w.end(),q))rows.insert(w);
        assert(int(rows.size())==(q-1)*q*q*q);
        for(int i=0;i<5;i++){
            Table used;
            for(auto w:s){w[i]=-1;assert(used.insert(w).second);}
            for(int j=0;j<i;j++){
                map<W,int> counts;
                for(auto w:rows){w[i]=w[j]=-1;counts[w]++;}
                assert(int(counts.size())==q*q*q);
                for(auto &v:counts)assert(v.second==q-1);
            }
        }
        return rows;
    }
};
