// Separate checker. Determine all subsets directly from a list of marked
// transversals. Use base 7 for triples, scan Latin-square transversals as
// permutations and branch on the available colors of a single point.
#define SOLVE18
#include "profile18.cpp"
#include <iostream>
#include <fstream>
#include <cstdlib>
using namespace std;
namespace audit{
using V6=array<int,6>;
using Hist=long long;
struct T{V6 a;W m[3];};
struct Test{
    int pos[147][3],ln[343][3],n[147],c[343],rem[147],used[147],d,point[144],len;
    bool put(int u,int b){
        if(c[u])return false;
        for(int a:ln[u])if(used[a]&b)return false;
        c[u]=b;for(int a:ln[u]){used[a]|=b;rem[a]--;}
        return true;
    }
    void clear(int u){
        for(int a:ln[u]){used[a]^=c[u];rem[a]++;}
        c[u]=0;
    }
    bool find(){
        int p=-1,few=4,choices=0;
        for(int j=0;j<len;j++){
            int q=point[j];
            if(c[q])continue;
            auto &l=ln[q];
            int v=((1<<d)-1)^(used[l[0]]|used[l[1]]|used[l[2]]);
            int sz=__builtin_popcount(v);
            if(sz<few){
                choices=v;p=q;few=sz;
                if(sz<2)break;
            }
        }
        if(p<0)return true;
        for(;choices;choices&=choices-1)if(put(p,choices&-choices)){
            if(find())return true;
            clear(p);
        }
        return false;
    }
    void add(int i,int j,int k){
        int p=(i*7+j)*7+k;assert(len<144);point[len++]=p;
        int x[3]={i,j,k};
        for(int h=0;h<3;h++){
            int b=49*h+7*x[(h+1)%3]+x[(h+2)%3];
            assert(n[b]<d);pos[b][n[b]++]=p;ln[p][h]=b;
        }
    }
    bool test(const bool *base,int degree){
        d=degree;len=0;fill(n,n+147,0);fill(used,used+147,0);fill(c,c+343,0);
        for(int p=0;p<216;p++)if(base[p])add(p/36,p/6%6,p%6);
        for(int h=0;h<3;h++)for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            int x[3];x[h]=6;x[(h+1)%3]=i;x[(h+2)%3]=j;
            if(n[49*h+7*i+j]<d)add(x[0],x[1],x[2]);
        }
        for(int i=0;i<147;i++){assert(n[i]==(i%49==48?0:d));rem[i]=n[i];}
        for(int i=0;i<d;i++){bool ok=put(pos[0][i],1<<i);assert(ok);}
        return find();
    }
} test;
unsigned long long calls=0;
map<R,vector<V6>> perm;
vector<T> mark[6];
int lab[216],seq[6],hi[6],k;
Hist visits[2],pass[2][3];
T sel[6];
void recurse(int t,int first,W a,W b,W c){
    if(t==k){
        int j=0;for(int i=0;i<6;i++)if(!count(seq,seq+k,i))hi[j++]=i;
        assert(j==6-k);visits[k-3]++;
        // Base is the other levels (15), or the two low levels (16).
        bool all[216]={};
        for(int u=0;u<216;u++)all[u]=count(hi,hi+j,lab[u])!=0;
        for(int i=0;i<k;i++)for(int p:sel[i].a)all[p]=true;
        // test low r first for 16 by removing s first
        for(int z=0;z<j;z++){
            bool sub[216];int omit=hi[k==3?z:1-z];
            for(int p=0;p<216;p++)sub[p]=all[p]&&lab[p]!=omit;
            if(!test.test(sub,6-k))return;
            pass[k-3][z]++;
        }
        return;
    }
    for(int i=first;i<=6-k+t;i++)for(auto&v:mark[i]){
        if((a&v.m[0])|(b&v.m[1])|(c&v.m[2]))continue;
        sel[t]=v;seq[t]=i;recurse(t+1,i+1,a|v.m[0],b|v.m[1],c|v.m[2]);
    }
}
void process(int axis){
    for(int l=0;l<6;l++){
        Face &s=D.F[axis*6+l];auto r=s.norm();
        auto it=perm.find(r);
        if(it==perm.end()){
            vector<V6> vec;
            V6 p={0,1,2,3,4,5};
            do{
                int m=0;
                for(int i=0;i<6;i++)m|=1<<r[6*i+p[i]];
                if(m==63)vec.push_back(p);
            }while(next_permutation(p.begin(),p.end()));
            it=perm.emplace(r,vec).first;
        }
        mark[l].clear();
        for(auto &p:it->second){
            T t{};
            for(int i=0;i<6;i++){
                int x=s.row[i],y=p[i],z=s.tab[6*x+y];
                t.a[i]=36*x+6*y+z;
                t.m[0]|=W(1)<<(6*x+y);t.m[1]|=W(1)<<(6*x+z);t.m[2]|=W(1)<<(6*y+z);
            }
            mark[l].push_back(t);
        }
        for(int i=0;i<36;i++)lab[6*i+s.tab[i]]=l;
    }
    for(k=3;k<=4;k++)recurse(0,0,0,0,0);
}
void ctrl(string name){
    ifstream f(name);assert(f);string v;int a,b,c,d,t=0;
    while(f>>a>>b>>c>>d>>v){
        assert(v.size()==720);
        for(int m=1;m<64;m++){
            int s=__builtin_popcount(m);if(s!=2&&s!=3)continue;
            bool x[216]={};
            for(int j=0;j<720;j+=4)if(m>>(v[j]-'0')&1)x[36*(v[j+1]-'0')+6*(v[j+2]-'0')+v[j+3]-'0']=true;
            bool ok=test.test(x,s);assert(ok);t++;
        }
    }
    cerr<<"positive controls "<<t<<"\n";assert(t>0);
}
void run(int argc,char**argv){
    assert(argc>=3);ctrl(argv[2]);
    ifstream f(argv[1],ios::binary);char buf[216];int t=0;
    while(f.read(buf,216)){
        D.read(buf);
        for(int j=0;j<4;j++)process(j);
        t++;if(t%25000==0||t==264248){
            cerr<<"at "<<t<<" reduced "<<perm.size()<<" m15 "<<visits[0]<<" "<<pass[0][0]<<" "<<pass[0][1]<<" "<<pass[0][2]<<" m16 "<<visits[1]<<" "<<pass[1][0]<<" "<<pass[1][1]<<" time "<<double(clock())/CLOCKS_PER_SEC<<"\n";
        }
    }
    assert(t==264248&&visits[0]==594851&&pass[0][0]==136&&!pass[0][1]&&visits[1]==5349&&!pass[1][0]);
}
}
int main(int argc,char**argv){audit::run(argc,argv);}

