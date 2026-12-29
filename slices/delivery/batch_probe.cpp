// Read main-project crossrow input unchanged. Compile with -DORDER=5 or -DORDER=6.
#define main crossrow_original_main
#include "../../tools/cohere/crossrow.cpp"
#undef main
#include "contract.h"
using namespace std;
Batch::Plane convert(const Link::Bit &b){
    Batch::Plane p{};
    for(int i=0;i<Link::R;i++)for(int j=0;j<Link::R;j++)for(int k=0;k<Link::R;k++)
        if(Link::contains(b,(i*Link::R+j)*Link::R+k))
            p[(i+1)%Link::R]|=Batch::bit(7*((j+1)%Link::R)+(k+1)%Link::R);
    return p;
}
int main(int argc,char **argv)try{
    Gate::require(argc==4||argc==5,"usage: batch_probe INPUT COUNT ROWS [check|force|pools|sizes]");
    ifstream in(argv[1]);Gate::require(bool(in),"cannot open input");
    int limit=Gate::number(argv[2]),nr=Gate::number(argv[3],1,ORDER-1);
    bool force=argc>4&&string(argv[4])=="force";
    bool check=argc>4&&string(argv[4])=="check";
    bool all=check||(argc>4&&string(argv[4])=="pools");
    bool onlySizes=argc>4&&string(argv[4])=="sizes";
    Gate::require(argc==4||all||force||onlySizes,"unknown mode");
    Batch::Problem pr(ORDER);
    Link::test.setup();
    for(int id=0;id<limit;id++){
        Gate::Record r;
        Gate::require(Gate::read(in,r),"not enough input records");auto frame=Gate::align(r,pr);Gate::faces(r,frame,ORDER);
        Link::test.side(r.u,r.x,false);Link::test.side(r.v,r.y,true);
        for(int i=1;i<=nr;i++){
            const auto start=clock();
            auto x=convert(Link::test.xban[i]);
            Batch::Five yz{};
            for(int j=1;j<ORDER;j++)yz[j-1]=convert(Link::test.yban[j]);
            Batch::Strip s(pr,x,yz);
            assert(Batch::sizeOf(x)==2*ORDER*(ORDER+1));
            cout<<id<<" r "<<i<<" pools";
            for(int t=0;t<(all?ORDER-1:force?2:ORDER-3);t++){
                int j=s.order[t];
                s.build(j);
                cout<<" "<<j+1<<"/"<<s.pool[j].size()<<"/"<<s.c[j].maxperm<<flush;
                if(check){
                    vector<Link::Bit> ref;
                    auto ban=Link::test.xban[i];
                    Link::plusbit(ban,Link::test.yban[j+1]);
                    Link::test.compute(ban,ref);
                    vector<Batch::Plane> truth;
                    for(auto &b:ref)truth.push_back(convert(b));
                    sort(truth.begin(),truth.end());
                    auto observed=s.pool[j];sort(observed.begin(),observed.end());
                    assert(truth==observed);
                }
            }
            auto verify=[&](const Batch::Five&f){
                Batch::Plane seen=x;
                for(int j=0;j<ORDER-1;j++){
                    assert(Batch::apart(seen,f[j])&&Batch::apart(yz[j],f[j]));
                    assert(Batch::sizeOf(f[j])==(ORDER+1)*(ORDER+1)-1);
                    seen=Batch::join(seen,f[j]);
                }
                assert(seen==pr.universe);
                return false;
            };
            if(!onlySizes){if(force)s.forced(verify);else s.visit(verify);}
            cout<<" nodes "<<s.cnt.nodes<<" pairs "<<s.cnt.pairs<<" supported "<<s.cnt.hall<<" third "<<s.cnt.third
                <<" valid "<<s.cnt.valid<<" s "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
        }
    }
    return 0;
}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
