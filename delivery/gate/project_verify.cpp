// Recheck the supplied small certificates with the original single-line solver.
// The independent support computation is in project_check.py.
#include "prefix_filter.h"
#include <iostream>
#include <fstream>
int main(int argc,char**argv)try{
    Gate::require(argc==3,"usage: project_verify CROSS_FILE PROBES");
    std::ifstream in(argv[1]),proof(argv[2]);Gate::require(in&&proof,"missing input");
    Batch::Problem pr(6);std::vector<Gate::Record> rows;Gate::Record r;
    while(Gate::read(in,r)){auto g=Gate::align(r,pr);Gate::faces(r,g,6);rows.push_back(r);}
    int done=0;std::string arg;
    while(proof>>arg){
        int idx=Gate::number(arg,1,int(rows.size()))-1;
        std::string ax,ri,rj,rk;Gate::require(bool(proof>>ax>>ri>>rj>>rk),"short probe");
        int d=Gate::number(ax,0,1),i=Gate::number(ri,1,5)-1,a=Gate::number(rj,1,5)-1,b=Gate::number(rk,0,5)-1;
        auto g=Gate::align(rows[idx],pr);auto f=Gate::faces(rows[idx],g,6);
        auto&u=d?g.col.cells:g.row.cells;auto&v=d?g.row.cells:g.col.cells;
        auto&x=d?f.c:f.r;auto&y=d?f.r:f.c;
        auto ban=Batch::join(u[i],x[i]);
        for(int j:{a,b})if(j>=0){
            auto t=Batch::join(v[j],y[j]);int overlap=168-Batch::sizeOf(Batch::join(ban,t));
            Gate::require(overlap<=30,"certificate exceeds the tested overlap range");
        }
        Batch::Count stats;
        bool ok=b<0?Batch::feasibleTwo(pr,u[i],x[i],v,a,y[a],&stats)
                   :Batch::feasiblePrefix(pr,u[i],x[i],v,a,b,y[a],y[b],&stats);
        Gate::require(!ok,"probe is not an obstruction");
        std::cout<<"row "<<idx+1<<" axis "<<d<<" i "<<i+1<<" a "<<a+1<<" b "<<b+1<<" pairs "<<stats.pairs
                 <<" supported "<<stats.hall<<" third "<<stats.third<<" solutions "<<stats.valid<<"\n";
        done++;
    }
    Gate::require(proof.eof()&&done>0,"missing certificate");
    std::cout<<"verified "<<done<<" negative probes\n";return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
