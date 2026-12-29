#include "stream_gate.h"
#include <chrono>
#include <set>
// Stdout is directly consumable as crossrow input. Partial or failed runs
// must be discarded. The statistics and optional trace go only to stderr.
int main(int argc,char **argv)try{
    Gate::require(argc==4||argc==5,"usage: gate_run 5|6 INPUT representatives|orbit|route|auto|same|plain|fixed [trace]");
    int n=Gate::number(argv[1],5,6);bool trace=argc==5;
    if(trace)Gate::require(std::string(argv[4])=="trace","expected trace");
    std::ifstream in(argv[2]);Gate::require(bool(in),"cannot open input");
    bool reduce=std::string(argv[3])=="representatives";
    Batch::Problem pr(n);Gate::Stream s(pr,reduce?"same":argv[3]);
    std::set<Gate::Faces,decltype(&Gate::lessFaces)> covered(&Gate::lessFaces);
    int representatives=0;
    Gate::Record r;int number=0;Gate::Pick p{};
    auto start=std::chrono::steady_clock::now();
    while(Gate::read(in,r)){
        if(reduce){
            if(s.u!=r.u||s.v!=r.v){
                s.g=Gate::align(r,pr);s.orbit.build(s.g,n);s.u=r.u;s.v=r.v;
                covered.clear();s.transforms+=s.orbit.moves.size();
            }
            auto f=Gate::faces(r,s.g,n);int move;auto k=s.orbit.canonical(f,move);
            if(covered.size()>=4096)covered.clear();
            bool take=covered.insert(k).second;++number;
            if(trace)std::cerr<<"record "<<number<<(take?" representative":" same_orbit")<<"\n";
            if(take){++representatives;std::cout<<r.u<<' '<<r.v<<' '<<r.x<<' '<<r.y<<'\n';}
            continue;
        }
        auto status=s.one(r,p);
        number++;
        if(trace)std::cerr<<"record "<<number<<" axis "<<p.axis<<" line "<<p.i+1<<" slots "<<p.a+1
                          <<" "<<p.b+1<<" "<<Gate::name(status)<<"\n";
        if(!Gate::excluded(status))std::cout<<r.u<<' '<<r.v<<' '<<r.x<<' '<<r.y<<'\n';
    }
    Gate::require(number>0,"no input records");
    std::cout.flush();Gate::require(bool(std::cout),"cannot write output");
    std::cerr<<"mode "<<argv[3]<<" transforms "<<s.transforms;
    if(reduce)std::cerr<<" input "<<number<<" representatives "<<representatives;
    else Gate::report(std::cerr,s.engine.stats);
    std::cerr<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
