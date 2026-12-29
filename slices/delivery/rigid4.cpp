#define SUFFIX_LIBRARY
#include "suffix.cpp"
#include <functional>
L t[7];
M ks;
bool capAtSecond=true;
void tryK(L k,int i,int j,int r){
    ++ks;
    start(k);takeLayer(0,t[i]);takeLayer(1,t[j]);
    if(r)takeLayer(2,t[r]);
    run(r?3:4);
}
void missing(int i,int j,int r,bool onlyCount){
    int order[7]={};
    vector<M> opt[7];
    for(int x=1;x<=6;x++){
        M no=t[i][x]|t[j][x]|t[r][x];
        order[x]=x;
        for(auto p:perms[1])if(!(p&no))opt[x].push_back(p);
    }
    sort(order+1,order+7,[&](int x,int y){return opt[x].size()<opt[y].size();});
    L k{};
    function<void(int,M)> choose=[&](int depth,M u){
        if(depth==7){
            if(onlyCount)++ks;
            else tryK(k,i,j,r);
            return;
        }
        int x=order[depth];
        for(M p:opt[x])if(!(u&p)){
            k[x]=p;choose(depth+1,u|p);
            if(hits>=2&&capAtSecond)return;
        }
    };
    choose(1,0);
}
int main(int argc,char **argv){
    if(argc!=5){cerr<<"rigid4 input start end mode (K, A, or count)\n";return 2;}
    init(6);ifstream in(argv[1]);assert(in);
    string mode=argv[4];
    assert(mode=="K"||mode=="A"||mode=="count");
    M calls=0,scanned=0,extra=0;
    for(int axis=0;axis<4;axis++){
        string s;
        for(auto &p:t){assert(in>>s);p=parse(s);}
        start(t[0]);for(int i=1;i<=6;i++)takeLayer(i-1,t[i]);
        for(int x=0;x<7;x++)assert(!residual[x]);
        if(axis<atoi(argv[2])||axis>=atoi(argv[3]))continue;
        for(int i=1;i<=6;i++)for(int j=i+1;j<=6;j++)
            for(int r=(mode=="K"?0:j+1);r<=(mode=="K"?0:6);r++){
                hits=ks=0;
                if(!r)tryK(t[0],i,j,r);
                else missing(i,j,r,mode=="count");
                if(mode!="count")assert(hits);
                if(hits>=2)++extra;
                scanned+=ks;++calls;
                cout<<axis<<" "<<i<<" "<<j<<" "<<r<<" K "<<ks<<" hits "<<hits<<endl;
            }
    }
    cout<<"calls "<<calls<<" gap choices "<<scanned<<" nonunique "<<extra<<endl;
}
