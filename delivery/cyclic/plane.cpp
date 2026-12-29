#include "planes.h"
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
double seconds(){
    FILETIME c,e,k,u;
    if(!GetProcessTimes(GetCurrentProcess(),&c,&e,&k,&u))abort();
    return 1e-7*(k.dwLowDateTime+u.dwLowDateTime+4294967296.*(k.dwHighDateTime+u.dwHighDateTime));
}
#else
double seconds(){return clock()/double(CLOCKS_PER_SEC);}
#endif
using namespace planes;

// Check the whole centred slice, expanding two-zero and higher levels
// without relying on the line solver's internal representation.
template<int q> void verify(const typename Boundary<q>::Pair&v,
                           const typename Boundary<q>::Triangle&a,
                           const typename Boundary<q>::Triangle&b,
                           const uint16_t *path,int n){
    using U=Boundary<q>;
    using S=array<int,5>;
    set<S> s;
    auto insert=[&](S w){
        assert(count(w.begin(),w.end(),q)<=1);
        for(int i=0;i<5;i++){
            if(w[0]==0)s.insert(w);
            rotate(w.begin(),w.begin()+1,w.end());
        }
    };
    for(int x=0;x<=q;x++){
        insert({0,0,0,x,v[0][x]});
        insert({0,0,x,0,v[1][x]});
    }
    for(int i=0;i<U::count3(v[0][0]);i++){
        auto t=U::L::decode(a[i]),u=U::L::decode(b[i]);
        insert({0,0,t[0],t[1],t[2]});
        insert({0,u[0],0,u[1],u[2]});
    }
    for(int i=0;i<n;i++){
        auto t=U::Four::decode(path[i]);
        insert({0,t[0],t[1],t[2],t[3]});
    }
    assert(int(s.size())==q*q*(q+3));
    for(int j=1;j<5;j++){
        set<S> t;
        for(auto w:s){w[j]=-1;assert(t.insert(w).second);}
    }
}

int main(int argc,char**argv){
    assert(argc>=2);
    auto v=all();
    assert(all(false).size()==216&&v.size()==121);
    cout<<"all 216 reps "<<v.size()<<endl;
    L solver;
    int lo=atoi(argv[1]),hi=argc>2?atoi(argv[2]):int(v.size()),lim=argc>3?atoi(argv[3]):0;
    assert(lo>=0&&lo<hi&&hi<=(int)v.size());
    LL work=0,ys=0,tasks=0;
    for(int i=lo;i<hi;i++){
        auto &o=v[i];
        string key=L::fmt(o.gh[0])+" "+L::fmt(o.gh[1])+" "+L::fmt(o.pq[0])+" "+L::fmt(o.pq[1]);
        int b=o.pq[0][0];
        LL hits=0,n=0,prev=solver.single.nodes;
        auto emitA=[&](uint16_t*x,int d){
            assert(d==L::count3(b));n++;
            if(lim<0||(lim>0&&n>lim))return false;
            L::Triangle r{};
            copy_n(x,d,r.begin());
            solver.startSingle(b,o.a,r);
            auto emitY=[&](uint16_t*p,int z){
                verify<6>(o.pq,o.a,r,p,z);
                hits++;
                cout<<"slice "<<i<<" "<<n<<" ";
                for(int j=0;j<d;j++)cout<<r[j]<<",";
                cout<<" ";
                for(int j=0;j<z;j++)cout<<p[j]<<",";
                cout<<endl;
                return false;
            };
            solver.single.dfs(0,L::count4(b),emitY);
            work++;
            return false;
        };
        solver.visit(o.pq,true,emitA);
        ys+=hits;tasks+=n;
        cout<<(lim?"plan ":"case ")<<i<<" "<<key<<" "<<n<<" "<<hits<<" "<<solver.single.nodes-prev<<" cpu "<<seconds()<<endl;
    }
    cout<<"total "<<tasks<<" tested "<<work<<" hit "<<ys<<" nodes "<<solver.single.nodes
        <<" squares "<<solver.grid.nodes<<" depth "<<solver.single.maxDepth<<" cpu "<<seconds()<<endl;
}
