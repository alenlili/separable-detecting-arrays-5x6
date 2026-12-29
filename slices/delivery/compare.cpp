// Compare the actual x7q first-line solver and the gate on bounded fixtures.
// This program does not search later lines. The original executable does.
#define main x7q_unused_main
#include "../../tools/cohere/x7q.cpp"
#undef main
#include "stream_gate.h"
#include "plan.h"
#include <chrono>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
static double cpu(){
    FILETIME created,ended,kernel,user;
    Gate::require(GetProcessTimes(GetCurrentProcess(),&created,&ended,&kernel,&user)!=0,"GetProcessTimes failed");
    auto value=[](const FILETIME&f){return (uint64_t(f.dwHighDateTime)<<32)+f.dwLowDateTime;};
    return (value(kernel)+value(user))*1e-7;
}
#else
static double cpu(){return clock()/double(CLOCKS_PER_SEC);}
#endif
// Glyph::quick up to but excluding its fallback to row(1).
static int reference(const Gate::Record&r, Gate::Pick& pick){
    auto&t=Link::test;
    t.side(r.u,r.x,false);t.side(r.v,r.y,true);
    for(auto&p:t.ready)fill_n(p,Link::Q,false);
    int a=0,best=1000000;
    for(int i=1;i<Link::Q;i++){
        for(int j=1;j<Link::Q;j++){
            auto b=t.xban[i];Link::plusbit(b,t.yban[j]);t.score[i][j]=Link::perm7.estimate(b);
        }
        auto p=t.priority[i];iota(p,p+Link::F,1);
        sort(p,p+Link::F,[&](int x,int y){return t.score[i][x]<t.score[i][y];});
        int e=t.score[i][p[0]]+2*t.score[i][p[1]]+t.score[i][p[2]];
        if(e<best)a=i,best=e;
    }
    pick={0,a-1,t.priority[a][0]-1,t.priority[a][1]-1};
    t.calls++;
    for(int n=2;n<=Link::F;n++)if(!t.fastrow(a,n))return n-1;
    return Link::F;
}
int main(int argc,char**argv)try{
    Gate::require(argc==3||argc==4,"usage: compare cross6|xcheck20|cross5 REPEATS [all]");
    if(argc==4)Gate::require(string(argv[3])=="all","expected all");
    int times=Gate::number(argv[2],1,50);string file=argv[1];
    Gate::require(ORDER==6?(file=="cross6"||file=="xcheck20"):file=="cross5","unknown fixture for this order");
    ifstream in("../delivery/gate/"+file+".in");Gate::require(bool(in),"missing input");
    Batch::Problem pr(ORDER);vector<Gate::Record> data;Gate::Record r;
    while(Gate::read(in,r)){
        Gate::faces(r,Gate::align(r,pr),ORDER);data.push_back(r);
    }
    Gate::require(data.size()==(file=="cross6"?121:file=="cross5"?1:20),"unexpected fixture size");
    Link::test.setup();Link::factor.init();
    vector<Gate::Pick> pivots(data.size());vector<int> depth(data.size());
    cout<<"data "<<file<<" N "<<data.size()<<" repeats "<<times<<endl;
    vector<string> order={"x7q","same","x7q_orbit","orbit","plan","cheap"};
    if(argc==4)for(auto m:{"plain","auto","route","fixed"})order.push_back(m);
    for(auto &mode:order){
        bool baseline=mode=="x7q"||mode=="x7q_orbit";
        bool planning=mode=="plan"||mode=="cheap";
        Gate::Stream s(pr,baseline||planning?"same":mode);
        Gate::Blocks b(pr,mode=="cheap");
        auto trace=[](int,Gate::Pick,Gate::Status,Batch::U,int,const vector<int>&){};
        auto send=[](const Gate::Record&){};
        auto &test=Link::test;
        fill_n(test.wins,Link::Q,0);test.queries=test.found=test.effort=0;test.calls=0;
        set<Gate::Faces,decltype(&Gate::lessFaces)> covered(&Gate::lessFaces);
        auto start=std::chrono::steady_clock::now();double before=cpu();
        int both=0,pass2=0,pass3=0,passLine=0;
        for(int t=0;t<times;t++){
            s.engine.reset();s.u.clear();s.v.clear();s.transforms=0;
            both=pass2=pass3=passLine=0;
            if(planning){
                b.engine.reset();b.stats={};b.read=b.base=0;b.u.clear();b.v.clear();
                for(auto&r:data)b.feed(r,send,trace);
                b.flush(send,trace);continue;
            }
            for(size_t j=0;j<data.size();j++){
                if(mode=="x7q"){depth[j]=reference(data[j],pivots[j]);continue;}
                if(mode=="x7q_orbit"){
                    const auto&r=data[j];
                    if(s.u!=r.u||s.v!=r.v){
                        s.u=r.u;s.v=r.v;s.g=Gate::align(r,pr);s.orbit.build(s.g,ORDER);covered.clear();
                        s.transforms+=s.orbit.moves.size();
                    }
                    auto f=Gate::faces(r,s.g,ORDER);int idx;auto k=s.orbit.canonical(f,idx);
                    if(covered.insert(k).second){Gate::Pick q{};reference(r,q);}
                    continue;
                }
                Gate::Pick p{};auto status=s.one(data[j],p);
                if(mode=="same"||mode=="plain"){
                    auto q=pivots[j];
                    Gate::require(p.axis==q.axis&&p.i==q.i&&p.a==q.a&&p.b==q.b,"different pivot");
                    if(status!=Gate::Status::Deferred){
                        Gate::require((status==Gate::Status::NoPair)==(depth[j]<2),"different pair verdict");
                        Gate::require(depth[j]!=Link::F||!Gate::excluded(status),"rejected actual row");
                    }
                }
                if(!Gate::excluded(status)){
                    both++;pass2+=depth[j]>=2;pass3+=depth[j]>=3;passLine+=depth[j]==Link::F;
                }
            }
        }
        double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        double used=max(0.0,cpu()-before);
        cout<<"mode "<<mode<<" wall_ms "<<1000*elapsed/times<<" cpu_ms "<<1000*used/times;
        if(baseline){
            cout<<" calls "<<test.calls/times<<" transforms "<<s.transforms;
            cout<<" wins";for(int i=2;i<=Link::F;i++)cout<<" "<<Link::test.wins[i]/times;
            cout<<" lists "<<Link::test.queries/times<<" count "<<Link::test.found/times<<" nodes "<<Link::test.effort/times;
        }else if(planning){
            cout<<" classes "<<b.stats.whole<<" patterns "<<b.stats.patterns<<" minimum "<<b.stats.minimum
                <<" tested "<<b.stats.tested<<" retained "<<b.stats.retained;Gate::report(cout,b.engine.stats);
        }else{
            cout<<" transforms "<<s.transforms;Gate::report(cout,s.engine.stats);
            cout<<" retained "<<both<<" shared_pass2 "<<pass2<<" shared_pass3 "<<pass3<<" shared_passLine "<<passLine;
        }
        cout<<endl;
    }
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
