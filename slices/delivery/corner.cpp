#define SUFFIX_LIBRARY
#include "suffix.cpp"
#include <functional>
// An ordinary line is a list indexed by the OTHER coordinate.
// Entry 0 is the order-n square on all ordinary symbols.
using Strip=array<L,7>;
using Grid=array<Strip,7>;
struct Pair { Strip a,b; };
M kcounts[16],scounts[16],steps,answers;
Grid fixedCorner,g;
bool onlyK=false,firstOnly=false;
int cur;
vector<Strip> *dest;
bool apart(const L&a,const L&b){
    for(int x=0;x<=ord;x++)if(a[x]&b[x])return false;
    return true;
}
bool isPlane(L a){
    M u=0;
    for(int i=0;i<=ord;i++){
        if(u&a[i])return false;
        u|=a[i];
        auto &v=perms[i==0];
        if(find(v.begin(),v.end(),a[i])==v.end())return false;
    }
    return u==all;
}
void save(){
    Strip t{};
    t[0]=base;
    for(int j=1;j<=ord;j++)t[j]=used[j-1];
    dest->push_back(t);
    ++scounts[cur];
}
void solveK(const L&k,const L&a,const L&b){
    ++kcounts[cur];
    if(onlyK)return;
    start(k);takeLayer(0,a);takeLayer(1,b);
    run(ord-2);
}
void squares(const L&a,const L&b,const L&ban1,const L&ban2){
    vector<M> opts[7];
    int order[7]={};
    for(int x=1;x<=ord;x++){
        M ban=a[x]|b[x]|ban1[x]|ban2[x];
        for(M p:perms[1])if(!(p&ban))opts[x].push_back(p);
        order[x]=x;
    }
    sort(order+1,order+ord+1,[&](int x,int y){return opts[x].size()<opts[y].size();});
    L square{};
    function<void(int,M)> dfs=[&](int t,M taken){
        if(t>ord){solveK(square,a,b);return;}
        int x=order[t];
        for(M p:opts[x])if(!(p&taken)){
            square[x]=p;
            dfs(t+1,taken|p);
        }
    };
    dfs(1,0);
}
vector<Strip> suffixes(int i,const L&k,const L&a,const L&b,L ban1={},L ban2={}){
    cur=i;
    vector<Strip> result;dest=&result;
    assert(isPlane(a)&&isPlane(b));
    if(!apart(a,b))return result;
    if(k==L{})squares(a,b,ban1,ban2);
    else if(apart(k,a)&&apart(k,b)&&apart(k,ban1)&&apart(k,ban2))solveK(k,a,b);
    return result;
}
// All bijections of the tail, respecting a compatibility matrix.
template<class F> void align(const Strip&s,const Strip&u,const Strip&v,const Strip&w,F send){
    int mask[7]={};
    for(int i=3;i<=ord;i++){
        for(int j=3;j<=ord;j++)
            if(apart(s[j],u[i])&&apart(s[j],v[i])&&apart(s[j],w[i]))mask[i]|=1<<j;
        if(!mask[i])return;
    }
    Strip z=s;
    function<void(int,int)> visit=[&](int i,int usedMask){
        if(i>ord){send(z);return;}
        for(M m=mask[i]&~usedMask;m;){
            int j=pull(m);z[i]=s[j];
            visit(i+1,usedMask|(1<<j));
        }
    };
    visit(3,0);
}
vector<Pair> boundary(int t){
    vector<Strip> a[2];
    for(int i=1;i<=2;i++){
        Strip p{};
        for(int j=0;j<=2;j++)p[j]=t?fixedCorner[j][i]:fixedCorner[i][j];
        a[i-1]=suffixes(2*t+i,p[0],p[1],p[2]);
    }
    vector<Pair> out;
    for(const Strip&u:a[0])for(const Strip&v:a[1])if(apart(u[0],v[0]))
        align(v,u,Strip{},Strip{},[&](const Strip&z){out.push_back({u,z});});
    return out;
}
bool valid(){
    for(int t=0;t<2;t++)for(int i=0;i<=ord;i++){
        L covered{};
        for(int j=0;j<=ord;j++){
            L w=t?g[j][i]:g[i][j];
            if(!apart(w,covered))return false;
            if(i*j&&!isPlane(w))return false;
            for(int x=0;x<=ord;x++)covered[x]|=w[x];
        }
        if(covered[0]!=(i?small:0))return false;
        for(int x=1;x<=ord;x++)if(covered[x]!=(i?all:small))return false;
    }
    return true;
}
void report(){
    assert(valid());
    if(++answers>1)return;
    cout<<"D ";
    for(int i=1;i<=ord;i++)for(int j=1;j<=ord;j++)
        for(int x=1;x<=ord;x++)for(M m=g[i][j][x]&small;m;){
            int yz=pull(m);
            cout<<i-1<<j-1<<x-1<<yz/7-1<<yz%7-1;
        }
    cout<<"\n";
}
void finish(const Pair &rows,const Pair &cols){
    g[1]=rows.a;g[2]=rows.b;
    for(int i=0;i<=ord;i++){
        g[i][1]=cols.a[i];g[i][2]=cols.b[i];
    }
    // The row through (*,1),(*,2) is the other star square cube.
    // Its tail is forced once all ordinary column entries have been chosen.
    vector<Strip> candidates[7];
    for(int i=3;i<=ord;i++){
        auto options=suffixes(i+2,L{},g[i][1],g[i][2],g[1][0],g[2][0]);
        for(const Strip&s:options)
            align(s,rows.a,rows.b,Strip{},[&](const Strip&z){candidates[i].push_back(z);});
        if(candidates[i].empty())return;
    }
    int order[7]={};
    for(int i=3;i<=ord;i++)order[i]=i;
    sort(order+3,order+ord+1,[&](int x,int y){return candidates[x].size()<candidates[y].size();});
    function<void(int)> dfs=[&](int pos){
        ++steps;
        if(pos>ord){
            for(int j=3;j<=ord;j++){
                L hole{};
                for(int x=0;x<=ord;x++){
                    M m=x?all:small;
                    for(int i=1;i<=ord;i++)m^=g[i][j][x];
                    if(m&~small)return;
                    hole[x]=m;
                }
                if(hole[0])return;
                for(int k=1;k<j;k++)if(!apart(hole,g[0][k]))return;
                g[0][j]=hole;
            }
            report();return;
        }
        int i=order[pos];
        for(const Strip&s:candidates[i]){
            bool ok=true;
            for(int l=3;l<pos&&ok;l++){
                const Strip &z=g[order[l]];
                for(int j=0;j<=ord;j++)if(!apart(s[j],z[j])){ok=false;break;}
            }
            if(ok){
                g[i]=s;dfs(pos+1);
                if(firstOnly&&answers)return;
            }
        }
    };
    dfs(3);
}
int main(int argc,char **argv){
    if(argc<3){cerr<<"corner n input [countK|first]\n";return 2;}
    int n=atoi(argv[1]);assert(n>=4&&n<=6);init(n);
    ifstream in(argv[2]);assert(in);
    if(argc>=4){string op=argv[3];onlyK=op=="countK";firstOnly=op=="first";assert(onlyK||firstOnly);}
    string f;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i||j){
        assert(in>>f);
        if(f!="?")fixedCorner[i][j]=parse(f);
        else assert(i*j==0);
    }
    acceptColors=save;
    auto rows=boundary(0);
    auto cols=boundary(1);
    cout<<"pairs "<<rows.size()<<" "<<cols.size()<<endl;
    if(!onlyK){
        for(const Pair&r:rows)for(const Pair&c:cols)if(!answers||!firstOnly)finish(r,c);
    }
    for(int i=1;i<=ord+2;i++)cout<<"prefix "<<i<<" K "<<kcounts[i]<<" U "<<scounts[i]<<"\n";
    cout<<"steps "<<steps<<" answers "<<answers<<endl;
}
