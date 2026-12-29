#ifdef NDEBUG
#error Keep assertions
#endif
#include <algorithm>
#include <vector>
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <unordered_map>
using namespace std;
using Bits=uint64_t;
using P=array<Bits,4>;
using L=long long;
int wt(Bits x){return __builtin_popcountll(x);}
int lo(Bits x){return __builtin_ctzll(x);}
bool ok(const P&a,const P&b){
 return !((a[0]&b[0]) | (a[1]&b[1]) | (a[2]&b[2]) | (a[3]&b[3]));
}
P add(P a,const P&b){for(int i=0;i<4;i++)a[i]|=b[i];return a;}
// Each 4-regular ordinary layer is partitioned into four matchings.
// The first row orders the four colours. expand() releases this order.
struct Plane{
 int pos[7][4],n;
 int open[7]={};
 P cur;
 vector<P> list;
 void gen(int i,int j){
    if(j==4){j=0;++i;}
    if(i==n){list.push_back(cur);return;}
    int y=pos[i][j];
    Bits b=1ULL<<(7*i+y);
    int mask=open[y];
    for(int h=0;h<j;h++)mask&=~(1<<chosen[h]);
    for(;mask;mask&=mask-1){
       int k=lo(mask);
       int was=chosen[j];
       chosen[j]=k;
       open[y]^=1<<k;cur[k]^=b;
       gen(i,j+1);
       open[y]^=1<<k;cur[k]^=b;
       chosen[j]=was;
    }
 }
 int chosen[4]={};
 void build(Bits cells,int d){
    list.clear();n=d==6?6:7;
    cur=P{};
    int count[7]={};
    for(int i=0;i<n;i++){
       int k=0;
       for(int j=0;j<n;j++)if(cells>>(7*i+j)&1){
          assert(k<4);pos[i][k++]=j;++count[j];
       }
       assert(k==4);
    }
    for(int i=0;i<n;i++){
       assert(count[i]==4);
       open[i]=15;
    }
    for(int i=0;i<4;i++){int y=pos[0][i];open[y]^=1<<i;cur[i]^=1ULL<<y;}
    gen(1,0);
    assert(!list.empty());
 }
 void expand(){
   int m=list.size();
   list.reserve(24*m);
   array<int,4> a={0,1,2,3};
   while(next_permutation(a.begin(),a.end()))
      for(int i=0;i<m;i++)list.push_back(P{list[i][a[0]],list[i][a[1]],list[i][a[2]],list[i][a[3]]});
 }
};
// One support bit represents a possible completion of the excluded positions.

using Cube=array<Bits,7>;
const Bits full=(1ULL<<48)-1;
Bits square(){
  Bits q=0;
  for(int i=0;i<6;++i)q|=63ULL<<(7*i);
  return q;
}
const Bits panel=square();
Bits row[7],col[7];
Bits union4(P x){return x[0]|x[1]|x[2]|x[3];}

struct Solver {
 int d,n;
 Bits all,live[7][49];
 Cube active[64];
 // legal[direction][line][incident columns][chosen column]
 // Degree 4 designates the * edge, degree 3 designates the index 3 edge.
 Bits legal[2][7][128][8]={};
 void tables(){
    for(int way=0;way<2;way++)for(int v=0;v<7;v++){
       auto &tab=legal[way][v];
       auto entry=[&](int i,int j){return live[i][way?7*j+v:7*v+j];};
       for(int q=0;q<128;q++)if(wt(q)==3){
          for(int z=q;z;z&=z-1){
             int x=lo(z),p=q^(1<<x),u=lo(p),w=lo(p&(p-1));
             Bits t=entry(3,x)&((entry(4,u)&entry(5,w))|(entry(4,w)&entry(5,u)));
             tab[q][x]=t;tab[q][7]|=t;
          }
       }
       for(int q=0;q<128;q++)if(wt(q)==4){
          for(int z=q;z;z&=z-1){
             int x=lo(z),p=q^(1<<x);
             tab[q][x]=entry(6,x)&tab[p][7];
             tab[q][7]|=tab[q][x];
          }
       }
    }
 }
 // Compress bits at offsets j, j+7, ..., j+42 into a seven-bit word.
 static int column(Bits r,int j){
    return ((((r>>j)&0x40810204081ULL)*0x1041041041ULL)>>36)&127;
 }
 bool prefilter=true;
 Plane layer[4];
 // Along the first d ordinary layers require a colouring by 4 named colours.
 vector<P> avail[4][4];
 P chosen[7];
 unordered_map<Bits,Bits> memo;
 L nodes[5]={},seen[4]={},probes=0,cycles=0,hits[64]={};
 bool load(istream&f){
    if(!(f>>d)){assert(f.eof());return false;}
    f>>n;assert(f);
    assert((d==3||d==4)&&0<n&&n<=64);
    all=n==64?~0ULL:((1ULL<<n)-1);
    for(auto &v:live)fill(v,v+49,0);
    for(int b=0;b<n;b++){
       int sums[48]={};
       for(int i=0;i<7;i++){
          Bits m; f>>m; assert(f);
          Bits w=i==6?panel:full;
          assert((w&m)==m);
          w^=m;active[b][i]=w;
          if(i<d)assert(w==active[0][i]);
          for(int j=0;j<7;j++){
             int need=i==6&&j==6?0:4;
             assert(wt(w&row[j])==need&&wt(w&col[j])==need);
          }
          for(;w;w&=w-1){
             ++sums[lo(w)];
             live[i][lo(w)]|=1ULL<<b;
          }
       }
       for(int k:sums)assert(k==4);
    }
    for(int i=0;i<d;i++){
       layer[i].build(active[0][i],i);
       if(i)layer[i].expand();
       avail[0][i]=layer[i].list;
    }
    if(d==3 && prefilter)tables();
    memo.reserve(150000);
    return true;
 }
 // For a single residual colour, assign its matching at * and, for d=3,
 // at ordinary index 3. Split the final degree-two graph by its even cycles.
 // The optional witness mode enumerates all orientations for one given bit.
 struct Split {Bits a,b,ab,ba;};
 using Tail=array<Bits,4>;
 static void orient(const Split* s,int k,Tail t,vector<Tail>&out){
    if(k==0){out.push_back(t);return;}
    auto &q=s[k-1];
    if(q.ab){Tail u=t;u[1]|=q.a;u[2]|=q.b;orient(s,k-1,u,out);}
    if(q.ba){Tail u=t;u[1]|=q.b;u[2]|=q.a;orient(s,k-1,u,out);}
 }
 template<bool emit>
 Bits last_two(Bits r,Bits ids,Tail t,vector<Tail>*out){
    ++cycles;
    Split s[3];int k=0;
    while(r){
       Bits ab=ids,ba=ids,A=0,B=0;
       int u=lo(r);
       do {
          Bits x=1ULL<<u;
          A|=x;r^=x;
          Bits v=r&row[u/7]; // the other edge at that row
          assert(v&&!(v&(v-1)));
          int j=lo(v);
          B|=v;r^=v;
          ab&=live[4][u]&live[5][j];
          ba&=live[5][u]&live[4][j];
          if(!(ab|ba))return 0;
          Bits next=r&col[j%7];
          if(!next)break;
          u=lo(next);
       }while(true);
       if(emit){assert(k<3);s[k++]={A,B,ab,ba};}
       ids=ab|ba;
    }
    if(emit)orient(s,k,t,*out);
    return ids;
 }
 template<bool emit>
 Bits match(int layer,int i,Bits r,Bits cols,Bits ids,Tail t,vector<Tail>*out){
    if(i==(layer==6?6:7)){
       if(layer==6&&d==3)return match<emit>(3,0,r,127,ids,t,out);
       return last_two<emit>(r,ids,t,out);
    }
    Bits tot=0;
    for(Bits q=(r>>(7*i))&cols;q;q&=q-1){
       int j=lo(q),x=7*i+j;
       Bits bit=1ULL<<x,id=ids;
       if(d==3 && prefilter){
          id&=legal[0][i][(r>>(7*i))&127][j];
          id&=legal[1][j][column(r,j)][i];
       }else id&=live[layer][x];
       if(!id)continue;
       Tail copy=t;
       if(emit)copy[layer-3]|=bit;
       tot|=match<emit>(layer,i+1,r^bit,cols^(1ULL<<j),id,copy,out);
       // For a feasibility union one witness per bit suffices.
       // During reconstruction enumerate every witness.
       if(!emit){ids&=~tot;if(!ids)break;}
    }
    return tot;
 }
 Bits possible(Bits r){
    auto t=memo.emplace(r,0);
    if(t.second){
       Bits sel=all;
       if(d==3 && prefilter)for(int i=0;i<7;i++){
          sel&=legal[0][i][(r>>(7*i))&127][7]&legal[1][i][column(r,i)][7];
       }
       if(sel)t.first->second=match<false>(6,0,r,63,sel,{},nullptr);
    }
    return t.first->second;
 }
 // Join the four single-colour lists with the same completion id.
 void report(int b){
    ++hits[b];
    P cum{};
    for(int i=0;i<7;i++){
       assert(union4(chosen[i])==active[b][i]);
       assert(ok(cum,chosen[i]));
       cum=add(cum,chosen[i]);
       for(Bits w:chosen[i])for(int j=0;j<7;j++){
          int need=(i==6&&j==6)?0:1;
          assert(wt(row[j]&w)==need&&wt(col[j]&w)==need);
       }
    }
    for(auto x:cum)assert(x==full);
    if(hits[b]==1){
       cout<<"witness "<<b;
       for(auto &w:chosen)for(auto x:w)cout<<" "<<x;
       cout<<'\n';
    }
 }
 void join(int k,int b,vector<Tail>*a,Tail occupied){
    if(k==4){report(b);return;}
    for(auto& t:a[k]){
       if(!ok(t,occupied))continue;
       for(int i=d;i<7;i++)chosen[i][k]=t[i-3];
       join(k+1,b,a,add(t,occupied));
    }
 }
 void leaf(P used){
    Bits ids=all;
    for(int c=0;c<4;c++){
       ids&=possible(full^used[c]);
       if(!ids)return;
       ++seen[c];
    }
    probes+=wt(ids);
    for(;ids;ids&=ids-1){
       vector<Tail> a[4];int b=lo(ids);
       for(int c=0;c<4;c++){
          Bits z=match<true>(6,0,full^used[c],63,1ULL<<b,{},a+c);
          assert(z&&a[c].size());
       }
       join(0,b,a,{});
    }
 }
 void rec(int k,P used){
    nodes[k]++;
    if(k==d){leaf(used);return;}
    for(auto&x:avail[k][k]){
       bool go=true;
       for(int i=k+1;i<d;i++){
          auto &v=avail[k+1][i];v.clear();
          for(auto &y:avail[k][i])if(ok(x,y))v.push_back(y);
          if(v.empty()){go=false;break;}
       }
       chosen[k]=x;
       if(go)rec(k+1,add(used,x));
    }
 }
 void run(){
    rec(0,{});
    cout<<"batch "<<d<<" "<<n<<" nodes";
    for(int i=0;i<=d;i++)cout<<" "<<nodes[i];
    cout<<" types "<<memo.size()<<" cycles "<<cycles<<" stages";
    for(L x:seen)cout<<" "<<x;
    cout<<" probes "<<probes<<" hits";
    for(int i=0;i<n;i++)cout<<" "<<hits[i];
    cout<<endl;
 }
};
int main(int argc,char**argv){
 assert(argc==2||argc==3);
 for(int i=0;i<7;i++)for(int j=0;j<7;j++){
   row[i]|=1ULL<<(7*i+j);col[j]|=1ULL<<(7*i+j);
 }
 // Check the packed column indexing independently on the 49 basis cells.
 for(int p=0;p<49;p++)for(int j=0;j<7;j++)
    assert(Solver::column(1ULL<<p,j)==(p%7==j ? (1<<(p/7)):0));
 ifstream f(argv[1]);assert(f);
 while(true){
    Solver s;
    s.prefilter=(argc==2);
    if(!s.load(f))break;
    s.run();
 }
}
