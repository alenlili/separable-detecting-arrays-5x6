#include "prefix_filter.h"
#include "gate.h"
#ifdef NDEBUG
#error This verification needs assertions.
#endif
#include <iostream>
#include <fstream>
#include <set>
#include <string>
using namespace Batch;
int main(int argc,char **argv)try{
    Gate::require(argc==2,"usage: positive witness.dat");
    Problem pr(6);
    ifstream f(argv[1]);Gate::require(bool(f),"cannot open witness");
    string s;
    while(getline(f,s)&&s.substr(0,2)!="U "){}
    Gate::require(s.size()==722&&s.substr(0,2)=="U ","missing witness");
    const auto boundary=Gate::boundary(s.substr(2),pr);
    Plane u[6]{},k=boundary.gap;u[0]=boundary.center;
    for(int j=1;j<=5;j++)u[j]=boundary.cells[j-1];
    assert(sizeOf(k)==36);
    Plane xban=join(k,u[0]);
    Five no{},known{},tops{},holes{};
    for(int j=0;j<5;j++){
        known[j]=u[j+1];
        // Supply a distinct ban consisting of another plane and a compatible
        // ordinary Latin square. No common 5-column extension is assumed.
        Plane other=u[1+(j+1)%5],sq{};
        function<bool(int,U)> search=[&](int x,U used){
            if(x==7)return true;
            for(auto p:pr.perm[1]){
                if(p&(used|known[j][x]|other[x]|k[x]))continue;
                sq[x]=p;
                if(search(x+1,used|p))return true;
            }
            return false;
        };
        assert(search(1,0));
        tops[j]=other;holes[j]=sq;no[j]=join(other,sq);assert(sizeOf(no[j])==84);
    }
    Strip v(pr,xban,no);
    for(int i=0;i<5;i++){v.build(i);cout<<"pool "<<i<<" "<<v.pool[i].size()<<endl;}
    set<Five> expected,viaForced,viaThird;
    Five ans{};
    function<void(int,Plane)> search=[&](int t,Plane busy){
        if(t==5){assert(busy==pr.universe);expected.insert(ans);return;}
        int i=v.order[t];
        for(auto &p:v.pool[i])if(apart(p,busy)){
            ans[i]=p;search(t+1,join(busy,p));
        }
    };
    search(0,xban);
    v.forced([&](const Five&t){assert(viaForced.insert(t).second);return false;});
    cout<<"pairs "<<v.cnt.pairs<<" supported "<<v.cnt.hall<<" third "<<v.cnt.third<<endl;
    v.visit([&](const Five&t){assert(viaThird.insert(t).second);return false;});
    cout<<"known "<<expected.count(known)<<" direct "<<expected.size()<<" forced "<<viaForced.size()<<" indexed "<<viaThird.size()<<endl;
    assert(expected.count(known)&&expected==viaForced&&expected==viaThird);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)
        assert(feasiblePrefix(pr,u[0],k,tops,i,j,holes[i],holes[j]));
    assert(feasibleTwo(pr,u[0],k,tops,0,holes[0]));
    cout<<"relaxations 10 + 1 accepted\n";
    Gate::Engine fast(pr);fast.startLine(u[0],tops);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
        assert(fast.solve(0,0,i,j,k,holes[i],holes[j])==Gate::Status::Possible);
        assert(fast.solve(0,0,j,i,k,holes[j],holes[i])==Gate::Status::Possible);
    }
    assert(fast.stats.cache==10&&fast.stats.calls==20);
    std::cout<<"cached positive 10 + 10 pool_hits "<<fast.stats.poolCached<<"\n";
    assert(fast.solveTwo(0,0,0,k,holes[0])==Gate::Status::Possible);
    fast.startLine(u[0],tops);
    fast.opt.maxPool=1;
    for(int t=0;t<2;t++)
        assert(fast.solve(0,0,0,1,k,holes[0],holes[1])==Gate::Status::Deferred);
    assert(fast.stats.cache==10);
    fast.opt.maxPool=8192;
    assert(fast.solve(0,0,0,1,k,holes[0],holes[1])==Gate::Status::Possible);
    fast.startLine(tops[0],tops);
    assert(fast.solve(0,0,0,1,k,k,k)==Gate::Status::Deferred);
    std::cout<<"forced deferrals 2 retried successfully, overlapping bans deferred\n";
    bool rejected=false;
    try{fast.solve(0,0,0,1,k,Plane{},k);}catch(const invalid_argument&){rejected=true;}
    assert(rejected);
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}

