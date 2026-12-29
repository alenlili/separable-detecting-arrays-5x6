#ifdef NDEBUG
#error Do not disable assertions
#endif
#include <cassert>
#include <iostream>
#include <algorithm>
#include <string>
#include <vector>
#include <array>
#include <fstream>
#include <ctime>
using namespace std;
using M=unsigned long long;
M b(int i){return 1ull<<i;}
int take(M &m){int i=__builtin_ctzll(m);m&=m-1;return i;}
int count(M m){return __builtin_popcountll(m);}
int f[49],e[49],rs[7][7],cs[7][7];
M target=(1ull<<49)-2,I[49][7],J[49][7];
vector<M> rect;
struct Tally{M nodes=0,checks=0,done=0;}; Tally tally[8],*out;
string source;
int avail[49];
void prepare(){
    rect.clear();
    assert(source.size()==49&&source[0]=='0');
    for(int i=0;i<7;i++){
        int u=0,v=0;
        for(int j=0;j<7;j++){
            int a=source[7*i+j]-48,b=source[7*j+i]-48;
            assert(0<=a&&a<7&&0<=b&&b<7);
            u|=1<<a;v|=1<<b;
        }
        assert(u==127&&v==127);
    }
    for(int i=0;i<49;i++){
        int x=i/7,y=i%7,z=e[i]=source[i]-48;
        rs[x][z]=i;cs[y][z]=i;
    }
    for(int i=1;i<49;i++){
        int x=i/7,y=i%7;
        avail[i]=0;
        for(int z=0;z<7;z++){
            int j=rs[x][z],k=cs[y][z];
            if(!j||!k||i==j)continue;
            avail[i]|=1<<z;I[i][z]=b(j);J[i][z]=b(k);
            int l=k/7*7+j%7;
            if(j>i&&k>i&&e[l]==e[i])rect.push_back(b(i)|b(j)|b(k)|b(l));
        }
    }
}
bool print(){
    cout<<source<<" 0";
    for(int i=1;i<49;i++)cout<<f[i];
    cout<<"\n";return true;
}
// P,X,Y are still-unoccupied E positions in the three projections.
// The new F cell (i,z) consumes i and the two E positions indexed by I,J.
// A component is complete when the three residual masks coincide with untouched.
bool rec(M P,M X,M Y,M untouched,int need,int s){
    ++out->nodes;
    if(!P)return need<=1?print():false;
    M active=P&~untouched;
    if(!active){
        if(s>0){
            assert(P==untouched&&X==P&&Y==P);
            if(s<6)return false;
            --need;s=0;
        }
        if(count(P)<6*need)return false;
        active=P;
    }
    int best=10,pos=-1,choices=0;
    for(;active;){
        int i=take(active),n=0;
        for(int m=avail[i];m;m&=m-1){
            int z=__builtin_ctz(m);
            if((I[i][z]&X)&&(J[i][z]&Y))n|=1<<z;
        }
        int d=__builtin_popcount(n);
        if(!d)return false;
        if(d<best){best=d;pos=i;choices=n;if(d==1)break;}
    }
    for(;choices;choices&=choices-1){
        int z=f[pos]=__builtin_ctz(choices);
        M t=untouched&~(b(pos)|I[pos][z]|J[pos][z]);
        if(count(t)<6*(need-1))continue;
        if(rec(P^b(pos),X^I[pos][z],Y^J[pos][z],t,need,s+1))return true;
    }
    return false;
}
struct S{M m;array<unsigned char,49> v;};
vector<S> tiny;
M miniNodes;
// List every connected 6- or 7-component, anchored at its minimum E cell.
void small(M X,M Y,M open,M touched){
    ++miniNodes;
    if(!open){
        if(count(touched)>=6){
            S t{};t.m=touched;
            for(M a=touched;a;){int i=take(a);t.v[i]=f[i];}
            tiny.push_back(t);
        }
        return;
    }
    int i=take(open);
    for(int m=avail[i];m;m&=m-1){
        int z=__builtin_ctz(m);
        M h=I[i][z],j=J[i][z];
        if(!(X&h)||!(Y&j))continue;
        M fresh=(h|j)&~touched;
        if(count(fresh|touched)>7)continue;
        f[i]=z;
        small(X^h,Y^j,open|fresh,touched|fresh);
    }
}
int nrect,want,kmin;
bool enumerate(M rest,int a,int left){
    if(!left){
        ++out->checks;
        // Every row, column, symbol used by remaining cells must have multiplicity >=2.
        M X=0,Y=0;
        for(M m=rest;m;){
            int i=take(m);
            M u=b(i/7)|b(7+i%7)|b(14+e[i]);
            Y|=X&u;X|=u;
        }
        if(X!=Y)return false;
        ++out->done;
        return rec(rest,rest,rest,rest,want-nrect-kmin,0);
    }
    for(int j=a;j+left<=(int)rect.size();j++){
        M q=rect[j];
        if((q&rest)!=q)continue;
        for(M m=q;m;){
            int i=take(m),t=__builtin_ctzll((q^b(i))&(127ull<<(i/7*7)));
            f[i]=e[t];
        }
        if(enumerate(rest^q,j+1,left-1))return true;
    }
    return false;
}
bool choose(M rest,int start,int left){
    if(!left)return enumerate(rest,0,nrect);
    for(int t=start;t+left<=(int)tiny.size();t++){
        auto &v=tiny[t];
        if((rest&v.m)!=v.m)continue;
        for(M w=v.m;w;){int i=take(w);f[i]=v.v[i];}
        if(choose(rest^v.m,t+1,left-1))return true;
    }
    return false;
}
int main(int argc,char **argv){
    if(argc!=3&&argc!=5){
        cerr<<"components catalogue.dat threshold [lo hi]\n";return 2;
    }
    ifstream in(argv[1]);assert(in);
    want=atoi(argv[2]);assert(want==7||want==8);
    int lo=argc==5?atoi(argv[3]):0,hi=argc==5?atoi(argv[4]):4260;
    assert(0<=lo&&lo<hi&&hi<=4260);
    int n=0;M smallTotal=0,rectTotal=0;
    while(in>>source){
        if(n++<lo||n>hi)continue;
        prepare();rectTotal+=rect.size();tiny.clear();
        if(want==8)for(M w=target;w;){
            M first=w&-w;small(w,w,first,first);w^=first;
        }
        smallTotal+=tiny.size();
        // Threshold 7 serves only as a positive fixture; restrict to six intercalates.
        for(nrect=want-1;nrect>=(want==8?2:6);--nrect){
            kmin=want==8?max(0,9-2*nrect):0;
            out=&tally[nrect];
            if(choose(target,0,kmin)){
                cout<<"witness "<<n-1<<" rectangles "<<nrect<<endl;return 0;
            }
        }
    }
    assert(n==4260&&in.eof());
    cout<<"range "<<lo<<" "<<hi<<" rectangles "<<rectTotal<<" small "<<smallTotal<<" grow "<<miniNodes<<"\n";
    for(int j=7;j>=2;j--){
        auto &a=tally[j];
        cout<<"t "<<j<<" choices "<<a.checks<<" passed "<<a.done<<" nodes "<<a.nodes<<"\n";
    }
    cout<<"no witness for this range and search mode\n";
    return want==8?0:1;
}
