#pragma once
#include "gate.h"
namespace Gate {
struct Move {
    int p[3]{},f[3][7]{},slot[2][5]{};
    int flip=0;
    Plane operator()(const Plane&w)const{
        Plane t{};
        for(int x=0;x<7;x++)for(U m=w[x];m;){
            int j=take(m),a[]={x,j/7,j%7};
            t[f[0][a[p[0]]]]|=bit(7*f[1][a[p[1]]]+f[2][a[p[2]]]);
        }
        return t;
    }
    bool fits(const Base&g,int n){
        for(int axis=0;axis<2;axis++){
            const Boundary &s=axis?g.col:g.row,&t=(axis^flip)?g.col:g.row;
            if((*this)(s.gap)!=t.gap)return false;
            for(int i=0;i<n-1;i++){
                auto h=(*this)(s.cells[i]);
                auto pos=find(t.cells.begin(),t.cells.begin()+n-1,h);
                if(pos==t.cells.begin()+n-1)return false;
                slot[axis][i]=pos-t.cells.begin();
            }
        }
        return true;
    }
    Faces apply(const Faces&w,int n)const{
        Faces t{};
        for(int d=0;d<2;d++)for(int i=0;i<n-1;i++)
            ((d^flip)?t.c:t.r)[slot[d][i]]=(*this)((d?w.c:w.r)[i]);
        return t;
    }
    Key apply(const Key&w)const{
        int d=w.axis;
        Key a{d^flip,slot[d][w.i],slot[1-d][w.a],slot[1-d][w.b],(*this)(w.h),(*this)(w.ha),(*this)(w.hb)};
        if(a.a>a.b){swap(a.a,a.b);swap(a.ha,a.hb);}
        return a;
    }
    Pick undo(Pick a,int n)const{
        int d=a.axis^flip;
        auto inv=[&](int dir,int x){
            for(int i=0;i<n-1;i++)if(slot[dir][i]==x)return i;
            throw std::logic_error("nonbijective slot map");
        };
        return {d,inv(d,a.i),inv(1-d,a.a),inv(1-d,a.b)};
    }
};
inline bool lessFaces(const Faces&a,const Faces&b){return tie(a.r,a.c)<tie(b.r,b.c);}
struct Orbit {
    vector<Move> moves;
    int n=0;
    void build(const Base&g,int q){
        n=q;moves.clear();const Plane&s=g.row.center;
        // At z=*, y is a function of x. At y=*, z is a function of x.
        // Hence choosing the image of x determines both other permutations.
        int target[2][7]={};
        for(int x=1;x<=n;x++)for(U m=s[x];m;){
            int j=take(m);
            if(j%7==0)target[0][x]=j/7;
            if(j/7==0)target[1][x]=j%7;
        }
        Move t;std::iota(t.p,t.p+3,0);
        do{
            int source[2][7]={};
            for(int x=0;x<=n;x++)for(U m=s[x];m;){
                int j=take(m),v[]={x,j/7,j%7},a=v[t.p[0]],b=v[t.p[1]],c=v[t.p[2]];
                if(!c)source[0][a]=b;
                if(!b)source[1][a]=c;
            }
            std::iota(t.f[0],t.f[0]+n+1,0);
            do{
                for(int i=0;i<2;i++)for(int x=1;x<=n;x++)
                    t.f[i+1][source[i][x]]=target[i][t.f[0][x]];
                if(t(s)!=s)continue;
                for(t.flip=0;t.flip<2;t.flip++)if(t.fits(g,n))moves.push_back(t);
            }while(next_permutation(t.f[0]+1,t.f[0]+n+1));
        }while(next_permutation(t.p,t.p+3));
        require(!moves.empty(),"identity missing");
    }
    Faces canonical(const Faces&f,int&idx)const{
        Faces best=f;idx=0; // identity is always first
        for(int k=1;k<(int)moves.size();k++){
            auto h=moves[k].apply(f,n);
            if(lessFaces(h,best)){idx=k;best=h;}
        }
        return best;
    }
    Key canonical(const Key&w)const{
        require((w.axis==0||w.axis==1)&&w.i>=0&&w.i<n-1&&w.a>=0&&w.a<n-1&&w.b>=0&&w.b<n-1&&w.a!=w.b,
                "invalid orbit key");
        plane(w.h,n,true);plane(w.ha,n,true);plane(w.hb,n,true);
        Key best=w;
        if(best.a>best.b){swap(best.a,best.b);swap(best.ha,best.hb);}
        for(int k=1;k<(int)moves.size();k++){
            auto h=moves[k].apply(w);if(h<best)best=h;
        }
        return best;
    }
    Status test(Engine&e,const Key&k)const{
        const auto w=canonical(k);
        return e.solve(w.axis,w.i,w.a,w.b,w.h,w.ha,w.hb);
    }
    Status test(Engine&e,Pick p,const Faces&f)const{
        auto&x=p.axis?f.c:f.r;auto&y=p.axis?f.r:f.c;
        return test(e,{p.axis,p.i,p.a,p.b,x.at(p.i),y.at(p.a),y.at(p.b)});
    }
};
}
