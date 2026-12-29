#define main crossrow_original_main
#include "../../tools/cohere/crossrow.cpp"
#undef main
#include "batch_link.h"
#include "contract.h"
int main(int argc,char **argv)try{
    Gate::require(argc==4,"usage: batch_link INPUT COUNT OUTPUT");
    ifstream in(argv[1]);Gate::require(bool(in),"cannot open input");
    int limit=Gate::number(argv[2]);
    BatchLink::Search batch;
    Link::test.setup();
    Gate::Record r;
    for(int t=0;t<limit;t++){
        Gate::require(Gate::read(in,r),"not enough input records");auto frame=Gate::align(r,batch.pr);Gate::faces(r,frame,ORDER);
        Link::test.side(r.u,r.x,false);
        Link::test.side(r.v,r.y,true);
        batch.solve(Link::test,[&](const BatchLink::Search &s){
            s.store(Link::test);Link::emit(argv[3],Link::test.whole);
            return true;
        });
    }
    cout<<"prefix";
    for(int i=0;i<=Link::F;i++)cout<<" "<<batch.complete[i];
    auto stats=batch.totals;
    cout<<" nodes "<<stats.nodes<<" generated "<<stats.generated<<" pairs "<<stats.pairs
        <<" supported "<<stats.hall<<" third "<<stats.third<<" valid "<<stats.valid<<endl;
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
