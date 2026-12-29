#define SUFFIX_LIBRARY
#include "suffix.cpp"
struct Choices{
    ifstream in;
    explicit Choices(const char *name):in(name,ios::binary){assert(in);}
    int pick(int n){
        assert(n>0);
        for(;;){
            uint32_t t=0;
            for(int j=0;j<4;j++){
                int b=in.get();assert(b!=EOF);
                t|=uint32_t(b)<<(8*j);
            }
            if(t<((1ULL<<32)/n)*n)return t%n;
        }
    }
};
vector<L> reduced;
void genK(L a,int i,M b){
    if(i>6){reduced.push_back(a);return;}
    for(M p:perms[1])if((p&edge(1,i))&&!(p&b)){
        a[i]=p;genK(a,i+1,b|p);
    }
}
// Draw rows 0 through 3 uniformly among locally feasible permutations.
// The following three rows are drawn jointly and uniformly among completions.
bool sample(int t,Choices &rng,vector<int>&weights){
    L a{};
    M u=0;
    vector<M> v[2];
    for(int x=0;x<=3;x++){
        auto &w=v[0];w.clear();
        for(M p:perms[x==0])if(!(p&(u|~residual[x])))w.push_back(p);
        weights.push_back((int)w.size());
        if(w.empty())return false;
        a[x]=w[rng.pick((int)w.size())];
        u|=a[x];
    }
    for(int x=4;x<=5;x++){
        auto &w=v[x-4];w.clear();
        for(M p:perms[0])if(!(p&(u|~residual[x])))w.push_back(p);
    }
    vector<pair<M,M>> endings;
    for(M p:v[0])for(M q:v[1])if(!(p&q)&&!((all^u^p^q)&~residual[6]))endings.push_back({p,q});
    weights.push_back((int)endings.size());
    if(endings.empty())return false;
    auto e=endings[rng.pick((int)endings.size())];
    a[4]=e.first;a[5]=e.second;a[6]=all^u^a[4]^a[5];
    takeLayer(t,a);
    return true;
}
int main(int argc,char **argv){
    assert(argc==3);
    init(6);Choices rng(argv[1]);
    L a{};a[1]=perms[1][0];
    genK(a,2,a[1]);assert(reduced.size()==9408);
    dump=true;
    for(int j=0;j<atoi(argv[2]);j++){
        int k=rng.pick(9408);start(reduced[k]);
        vector<int> w;
        bool got=sample(0,rng,w)&&sample(1,rng,w);
        cout<<"W "<<j<<' '<<k;
        for(int v:w)cout<<' '<<v;
        cout<<'\n';
        hits=0;oneHit=false;
        for(int i=0;i<3;i++)nodes[i]=leaves[i]=0;
        if(got){
            cout<<"P "<<code(base)<<" "<<code(used[0])<<" "<<code(used[1])<<"\n";
            run();
        }
        cout<<"C,D,EF,hits "<<leaves[0]<<" "<<leaves[1]<<" "<<leaves[2]<<" "<<hits
            <<" nodes "<<nodes[0]<<" "<<nodes[1]<<endl;
    }
}

