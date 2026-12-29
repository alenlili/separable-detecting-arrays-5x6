#include "prefix_filter.h"
#include <fstream>
#include <iostream>
int main(int argc,char **argv)try{
    Gate::require(argc==2||argc==3,"usage: prefix_probe INPUT [number-of-rows: 1..5]");
    int limit=argc==3?Gate::number(argv[2],1,5):5;
    std::ifstream in(argv[1]);Gate::require(bool(in),"cannot open input");
    Gate::Record r;Gate::require(Gate::read(in,r),"no input records");
    Batch::Problem pr(6);
    auto frame=Gate::align(r,pr);auto holes=Gate::faces(r,frame,6);
    const int selected[5][2]={{5,3},{3,4},{5,2},{5,4},{4,3}};
    for(int i=0;i<limit;i++){
        int j=selected[i][0]-1,k=selected[i][1]-1;
        Batch::Count c;
        bool ok=argc==3?Batch::feasibleTwo(pr,frame.row.cells[i],holes.r[i],frame.col.cells,j,holes.c[j],&c)
                       :Batch::feasiblePrefix(pr,frame.row.cells[i],holes.r[i],frame.col.cells,j,k,holes.c[j],holes.c[k],&c);
        std::cout<<"row "<<i+1<<" K "<<j+1<<" "<<(argc==3?0:k+1)<<" pairs "<<c.pairs
            <<" supported "<<c.hall<<" third "<<c.third<<" accept "<<ok<<"\n";
    }
    return 0;
}catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 2;}
