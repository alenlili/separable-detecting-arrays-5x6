#include "stream_gate.h"
#include "plan.h"
#include <chrono>
int main(int argc,char**argv)try{
    Gate::require(argc>=3&&argc<=5,"usage: plan_run 5|6 INPUT [cheap] [trace]");
    int n=Gate::number(argv[1],5,6);bool verbose=false,cheap=false;
    for(int i=3;i<argc;i++){
        std::string opt=argv[i];
        if(opt=="cheap"&&!cheap)cheap=true;
        else if(opt=="trace"&&!verbose)verbose=true;
        else throw std::invalid_argument("expected cheap or trace");
    }
    std::ifstream in(argv[2]);Gate::require(bool(in),"cannot open input");
    Batch::Problem pr(n);Gate::Blocks block(pr,cheap);Gate::Record r;
    auto emit=[](const Gate::Record&s){std::cout<<s.u<<' '<<s.v<<' '<<s.x<<' '<<s.y<<'\n';};
    auto trace=[&](int origin,Gate::Pick p,Gate::Status status,Batch::U mask,int base,const std::vector<int>&ids){
        if(!verbose)return;
        std::cerr<<"probe "<<origin<<" "<<p.axis<<" "<<p.i+1<<" "<<p.a+1<<" "<<p.b+1<<" "<<Gate::name(status)<<" records";
        for(size_t i=0;i<ids.size();i++)if(mask&Batch::bit(ids[i]))std::cerr<<" "<<base+i+1;
        std::cerr<<"\n";
    };
    auto start=std::chrono::steady_clock::now();
    while(Gate::read(in,r))block.feed(r,emit,trace);
    block.flush(emit,trace);Gate::require(block.read>0,"no input records");
    std::cout.flush();Gate::require(bool(std::cout),"cannot write output");
    auto&s=block.stats;
    std::cerr<<"input "<<block.read<<" groups "<<s.groups<<" moves "<<s.moves<<" whole "<<s.whole
        <<" keys "<<s.keys<<" patterns "<<s.patterns<<" exact_blocks "<<s.exact<<" min_exact "<<s.minimum
        <<" probes "<<s.tested<<" not_excluded "<<s.unresolved<<" retained "<<s.retained<<" dp_states "<<s.states;
    Gate::report(std::cerr,block.engine.stats);
    std::cerr<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
