#include "windows.h"
#include "output.h"
int main(int argc,char**argv){
    using U=Boundary<5>;
    U u;
    Windows<5> w;
    ofstream report;
    if(argc>1)fresh_file(report,string(argv[1])+".summary");
    int index=0,solutions=0;
    for(int b:{0,1,5}){
        auto list=u.representatives(b);
        LL pairs=0,ys=0,full=0;
        u.single.nodes=u.grid.nodes=w.visits=0;
        for(auto &e:list){
            auto &v=e.first;
            auto aa=u.squares(v,false),bb=u.squares(v,true);
            for(auto &a:aa)for(auto &r:bb){
                pairs++;
                u.startSingle(b,a,r);
                auto emitY=[&](uint16_t*p,int n){
                    auto partial=w.repeat(v,a,r,p,n);
                    ys++;
                    auto emit=[&](int*t,int d){
                        auto rows=w.check(partial,t,d);
                        full++;solutions++;
                        auto s=U::identity();
                        bool model=false;
                        do{
                            model=true;
                            for(auto &x:rows){
                                int tot=0,z=0;
                                for(int i=0;i<5;i++){tot+=s[x[i]];z+=i*s[x[i]];}
                                if(tot%5||!(z%5)){model=false;break;}
                            }
                            if(model)break;
                        }while(next_permutation(s.begin()+1,s.end()-1));
                        cout<<"hit "<<index<<" "<<U::fmt(v[0])<<" "<<U::fmt(v[1])
                            <<" model "<<model<<" perm "<<U::fmt(s)<<endl;
                        if(argc>1)save_table(string(argv[1])+"_"+to_string(solutions)+".csv",rows);
                        return false;
                    };
                    w.solve(p,n,emit);
                    return false;
                };
                u.single.dfs(0,U::count4(b),emitY);
            }
            index++;
        }
        cout<<"b "<<b<<" reps "<<list.size()<<" pairs "<<pairs<<" slices "<<ys<<" full "<<full
            <<" square_nodes "<<u.grid.nodes<<" slice_nodes "<<u.single.nodes
            <<" final_nodes "<<w.visits<<endl;
        if(report.is_open())report<<b<<" "<<list.size()<<" "<<pairs<<" "<<ys<<" "<<full<<endl;
    }
    cout<<"total "<<solutions<<endl;
    if(report.is_open()){report<<"total "<<solutions<<endl;report.close();}
}
