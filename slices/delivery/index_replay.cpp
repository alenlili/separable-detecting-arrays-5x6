#include "stream_gate.h"
#define main upstream_batchK_unused
#include "../../tools/cohere/batchK.cpp"
#undef main
#include "index_gate.h"
#include <chrono>
namespace Replay {
using Gate::require;
// A restricted collection of whole stabilizer orbits. Only hash lookup is
// sparse. Use Index::group, stack, action, access and solve without changes.
struct Sample {
    Index k;
    map<CatalogK::U,int> label;
    int add(const Sq&t){
        auto b=packKey(t);auto it=label.find(b);
        if(it!=label.end())return it->second;
        int c=k.bags.size();k.bags.emplace_back();
        auto&bucket=k.bags.back();bucket.start=k.project.size();
        for(int g=0;g<k.ng;g++){
            auto h=packKey(k.G[g].act(t));int id=k.key.size();
            auto m=label.emplace(h,id);
            if(m.second){k.key.push_back(h);k.data.push_back({c,g});}
            else require(k.data[m.first->second].orbit==c,"broken orbit");
            k.project.push_back(m.first->second);
            if(h==b)bucket.stabilizer.push_back(g);
        }
        require(!bucket.stabilizer.empty(),"empty stabilizer");return label.at(b);
    }
    void init(const set<string>&xs,const Query&q){
        k.group(q.type);
        for(auto&x:xs){
            CatalogK::Five ids;
            for(int i=0;i<5;i++){
                Sq t;for(int j:J)for(int z:J)t[j][z]=x[36*(i+1)+6*j+z]-48;
                ids[i]=add(q.to.act(t));
            }
            k.stack(ids);
        }
        for(auto&b:k.bags){
            auto&f=b.fill;sort(f.begin(),f.end());f.erase(unique(f.begin(),f.end()),f.end());
        }
        k.words=(k.key.size()+63)/64;k.kill.assign(216,vector<CatalogK::U>(k.words));k.choice.assign(k.key.size(),0);
        for(size_t a=0;a<k.key.size();a++){
            auto s=expandKey(k.key[a]);
            for(int i:J)for(int j:J)k.kill[i*36+j*6+s[i][j]][a>>6]|=CatalogK::U(1)<<(a&63);
        }
    }
};
using Pair=std::pair<string,string>;
struct Seed {int d,i,a;Batch::Plane h,ha;};
struct Block {
    string u,v;
    set<string> xs,ys;
    set<Pair> expected;
    vector<Seed> rules;
    void add(const Gate::Record&r){
        require(expected.size()<256,"replay block too large");
        require(expected.emplace(r.x,r.y).second,"duplicate fixture");
        xs.insert(r.x);ys.insert(r.y);u=r.u;v=r.v;
    }
    void check(int number,const Batch::Problem&pr){
        using namespace IndexGate;
        require(expected.size()==xs.size()*ys.size(),"need a Cartesian fixture block");
        vector<string> ylist(ys.begin(),ys.end());
        auto g=Gate::align({u,v,*xs.begin(),*ys.begin()},pr);
        for(auto&s:xs)Gate::cube(s,g.col,g.row.gap,6);
        for(auto&s:ys)Gate::cube(s,g.row,g.col.gap,6);
        Query q{};q.u=u;q.l=xs.begin()->substr(0,36);
        Sq root;for(int i:J)for(int j:J)root[i][j]=q.l[6*i+j]-48;
        Par h;q.type=norm(root,h).orbit;q.prepare();
        Sample data;data.init(xs,q);auto&k=data.k;
        set<string> actual;
        k.solve(q.no,[&](const Tables&t){require(actual.insert(q.print(t)).second,"duplicate solution");});
        require(actual==xs,"restricted index and labelled input differ");
        int pv=min_element(k.burden,k.burden+5)-k.burden;
        cout<<"group "<<number<<" type "<<q.type<<" aut "<<k.ng<<" squares "<<k.key.size()
            <<" X "<<xs.size()<<" Y "<<ys.size()<<" pivot "<<pv+1<<" scans "<<k.scans<<" matches "<<k.matches<<endl;
        auto run=[&](Policy mode,int force,const string&title){
            Scan s(pr,k,inverse(q.to),g,ylist);
            if(title=="cap")s.engine.opt.maxRows=0;
            set<Pair> output;
            auto start=chrono::steady_clock::now();
            s.solve(q.no,mode,[&](int y,const Tables&t){
                auto p=make_pair(q.print(t),ylist.at(y));
                require(expected.count(p)&&output.insert(p).second,"unexpected output record");
            },force);
            double ms=1000*chrono::duration<double>(chrono::steady_clock::now()-start).count();
            auto&n=s.nums;
            if(mode==Policy::Replay||title=="cap")require(output==expected,"lost assignment");
            if(mode==Policy::Replay)return;
            require(n.scans+n.skipped==CatalogK::U(k.scans),"inconsistent entry count");
            cout<<title<<" scans "<<n.scans<<" skip "<<n.skipped<<" entries "<<n.entries
                <<" match "<<n.matchings<<" read "<<n.reads<<" probes "<<n.probes<<" expensive "<<n.expensive
                <<" killed "<<n.killed<<" prop "<<n.propagated<<" masked "<<n.masked<<" output "<<n.emitted
                <<" deferred "<<n.deferred<<" calls "<<s.engine.stats.calls<<" hit "<<s.engine.stats.cache
                <<" poolrec "<<s.engine.stats.built<<" ms "<<ms<<endl;
        };
        for(int v=0;v<5;v++)run(Policy::Replay,v,"control");
        if(!rules.empty()){
            Scan s(pr,k,inverse(q.to),g,ylist);
            s.engine.opt.maxPairs=8192;s.engine.opt.maxNodes=1u<<20;
            int cnt=0;
            auto step=[&](int v){
                s.nums={};set<Pair> out;
                s.solve(q.no,Policy::Replay,[&](int y,const Tables&t){
                    auto p=make_pair(q.print(t),ylist.at(y));
                    require(expected.count(p)&&out.insert(p).second,"unexpected surviving record");
                },v);
                return out.size();
            };
            for(auto&r:rules){
                auto status=s.learn(r.d,r.i,r.a,r.h,r.ha);
                auto left=step(-1);
                cout<<"learn "<<++cnt<<" "<<Gate::name(status)<<" remaining "<<left<<" packed "<<s.projectedSquares()
                    <<" early "<<s.nums.before<<" after "<<s.nums.filtered<<" scans "<<s.nums.scans
                    <<" skip "<<s.nums.skipped<<endl;
            }
            for(int v=0;v<5;v++)require(!step(v),"fixture not covered by two-face rules");
            cout<<"all five pivots excluded";
            Gate::report(cout,s.engine.stats);cout<<endl;
            return;
        }
        run(Policy::Both,-1,"cap");
        run(Policy::Pivot,-1,"pivot");
        run(Policy::Both,-1,"both");
        run(Policy::Hybrid,-1,"hybrid");
    }
};
void verifyMatch(){
    for(int v=0;v<5;v++){
        IndexGate::Match m(v);
        int slot[4];for(int j=0,c=0;j<5;j++)if(j!=v)slot[c++]=j;
        for(int bits=0;bits<65536;bits++){
            unsigned predicted=(1u<<24)-1;
            for(int z=0;z<4;z++){
                int mask=0;
                for(int j=0;j<4;j++)if((bits>>(4*z+j))&1)mask|=1<<slot[j];
                predicted&=m.fit[z][mask];
            }
            unsigned truth=0;int p[]={0,1,2,3},t=0;
            do{
                bool good=true;
                for(int j=0;j<4;j++)if(!(bits&(1<<(4*p[j]+j))))good=false;
                if(good)truth|=1u<<t;
                t++;
            }while(next_permutation(p,p+4));
            require(predicted==truth,"invalid matching bitset");
        }
    }
    cout<<"matching matrices 327680 verified"<<endl;
}
}
int main(int argc,char**argv)try{
    Gate::require(argc>=2,"usage: index_replay CROSS_FILE ... | --learn INPUT TWO_FACE_PROBES");
    bool learn=string(argv[1])=="--learn";
    Gate::require(!learn||argc==4,"usage: index_replay --learn INPUT TWO_FACE_PROBES");
    prep();classes();Replay::verifyMatch();Batch::Problem pr(6);int number=0;
    std::multimap<int,std::array<int,3>> rules;
    if(learn){
        ifstream f(argv[3]);string r,d,i,a,b;Gate::require(bool(f),"missing rules");
        while(f>>r){
            Gate::require(bool(f>>d>>i>>a>>b)&&b=="0","expected a two-face rule");
            rules.emplace(Gate::number(r),std::array<int,3>{Gate::number(d,0,1),Gate::number(i,1,5)-1,Gate::number(a,1,5)-1});
        }
        Gate::require(!rules.empty(),"empty rules");
    }
    for(int i=learn?2:1;i<(learn?3:argc);i++){
        ifstream in(argv[i]);Gate::require(bool(in),"cannot read input");
        Gate::Record r;Replay::Block b;int line=0;
        while(Gate::read(in,r)){
            if(!b.expected.empty()&&(r.u!=b.u||r.v!=b.v)){
                Gate::require(!learn||!b.rules.empty(),"no probes for group");b.check(++number,pr);b={};
            }
            b.add(r);
            auto range=rules.equal_range(++line);
            for(auto it=range.first;it!=range.second;it++){
                int d=it->second[0],j=it->second[1],a=it->second[2];
                auto f=Gate::faces(r,Gate::align(r,pr),6);
                b.rules.push_back({d,j,a,(d?f.c:f.r)[j],(d?f.r:f.c)[a]});
            }
        }
        Gate::require(!learn||(!b.rules.empty()&&line>=rules.rbegin()->first),"unmatched rules");
        Gate::require(!b.expected.empty(),"empty input");b.check(++number,pr);
    }
    cout<<"verified groups "<<number<<endl;
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
