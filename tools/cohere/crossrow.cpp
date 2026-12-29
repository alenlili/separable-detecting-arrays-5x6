// Compatibility of intersecting four-column slices. Symbols 0..Q-1 and *=Q.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
#ifndef ORDER
#define ORDER 6
#endif
namespace Link {
constexpr int Q=ORDER,R=Q+1,M=Q==6?720:120,N=4*Q;
using Word=array<int,4>;
using T=array<int,3>;
using Perm=array<int,R>;
using S=array<unsigned char,Q*Q>;
using U=uint64_t;
constexpr T I={0,1,2};
constexpr Word J={0,1,2,3};
struct Slice{
   vector<Word> rows;
   // Complete every missing triple by one star. No other combinations.
   void read(string s){
      int m=Q*Q*(Q-1);
      assert((int)s.size()==4*m);
      for(int j=0;j<m;j++){
          Word w;
          for(int i:J){w[i]=s[4*j+i]-'0';assert(0<=w[i]&&w[i]<Q);}
          rows.push_back(w);
      }
      for(int d:J){
         bool taken[Q*Q*Q]={};
         for(int i=0;i<m;i++){
            int key=0;for(int k:J)if(k!=d)key=Q*key+rows[i][k];
            assert(!taken[key]);taken[key]=true;
         }
         for(int h=0;h<Q*Q*Q;h++)if(!taken[h]){
             int z=h;Word w;w[d]=Q;
             for(int k=3;k>=0;k--)if(k!=d){w[k]=z%Q;z/=Q;}
             rows.push_back(w);
         }
      }
      assert((int)rows.size()==Q*Q*(Q+3));
      for(int d:J){
         bool taken[R*R*R]={};
         for(auto &w:rows){
            int key=0;for(int k:J)if(k!=d)key=R*key+w[k];
            assert(!taken[key]);taken[key]=true;
         }
      }
   }
};
constexpr int DIM=(R*R*R+63)/64,F=Q-1;
using Bit=array<U,DIM>;
using Bundle=array<Bit,Q>;
inline bool disjoint(const Bit&a,const Bit&b){
   U v=0;for(int i=0;i<DIM;i++)v|=a[i]&b[i];return !v;
}
int low(U w){return __builtin_ctzll(w);}
struct Pose {int j;array<int,F> p;};

constexpr int R3=R*R*R, R4=R3*R;
inline void plusbit(Bit&x,const Bit&y){
 for(int j=0;j<DIM;j++)x[j]|=y[j];
}
inline bool contains(const Bit&x,int i){return (x[i/64]>>(i%64))&1;}
inline void include(Bit&x,int i){x[i/64]|=U(1)<<(i%64);}
struct DLX {
  static const int MAX = 7000;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[1100], stack[320], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 1100);
    for (int i = 0; i <= m; i++) {
      up[i] = down[i] = i;
      size[i] = 0;
      left[i] = i - 1;
      right[i] = i + 1;
    }
    left[0] = m;
    right[m] = 0;
  }
  void add(int w, const int *c, int n) {
    int first = top + 1;
    for (int j = 0; j < n; j++) {
      int t = ++top, a = c[j];
      assert(t < MAX && a > 0);
      col[t] = a;
      code[t] = w;
      size[a]++;
      up[t] = up[a];
      down[t] = a;
      down[up[a]] = t;
      up[a] = t;
      left[t] = t - 1;
      right[t] = t + 1;
    }
    right[top] = first;
    left[first] = top;
  }
  void cover(int c) {
    right[left[c]] = right[c];
    left[right[c]] = left[c];
    for (int r = down[c]; r != c; r = down[r])
      for (int t = right[r]; t != r; t = right[t]) {
        down[up[t]] = down[t];
        up[down[t]] = up[t];
        size[col[t]]--;
      }
  }
  void restore(int c) {
    for (int r = up[c]; r != c; r = up[r])
      for (int t = left[r]; t != r; t = left[t]) {
        down[up[t]] = up[down[t]] = t;
        size[col[t]]++;
      }
    right[left[c]] = left[right[c]] = c;
  }
  template <class End> bool dfs(int n, End &emit) {
    ++nodes;
    int c = right[0];
    if (!c)
      return emit(stack, n);
    for (int t = right[c]; t; t = right[t])
      if (size[t] < size[c]) {
        c = t;
        if (size[c] <= 1)
          break;
      }
    if (!size[c])
      return false;
    cover(c);
    for (int r = down[c]; r != c; r = down[r]) {
      assert(n < 320);
      stack[n] = code[r];
      for (int j = right[r]; j != r; j = right[j])
        cover(col[j]);
      if (dfs(n + 1, emit))
        return true;
      for (int j = left[r]; j != r; j = left[j])
        restore(col[j]);
    }
    restore(c);
    return false;
  }
} dlx;


void emit(const string& filename,Bit (&all)[R][R]){
   vector<array<int,5>> rows;
   for(int a=0;a<Q;a++)for(int b=0;b<Q;b++)for(int x=0;x<Q;x++)
      for(int y=0;y<Q;y++)for(int z=0;z<Q;z++)
        if(contains(all[a][b],x*R*R+y*R+z))rows.push_back({a,b,x,y,z});
   assert(rows.size()==Q*Q*Q*(Q-1));
   for(int mask=0;mask<32;mask++)if(__builtin_popcount(mask)==3||__builtin_popcount(mask)==4){
       int cnt[Q*Q*Q*Q]={};
       for(auto a:rows){
          int h=0;for(int j=0;j<5;j++)if(mask>>j&1)h=h*Q+a[j];
          cnt[h]++;
       }
       if(__builtin_popcount(mask)==3){for(int j=0;j<Q*Q*Q;j++)assert(cnt[j]==Q-1);}
       else {for(int x:cnt)assert(x<=1);}
   }
   ofstream f(filename);assert(f);
   for(auto a:rows)f<<a[0]<<","<<a[1]<<","<<a[2]<<","<<a[3]<<","<<a[4]<<"\n";
   f.close();assert(f);cout<<"FOUND "<<rows.size()<<" "<<filename<<endl;exit(0);
}


static constexpr int sizeT=R*R-1, sizeV=Q*Q*(Q+3);
struct Glyph{
   Bit whole[R][R],xban[Q],yban[Q],universe;
   int valid[sizeV],dots[R3][3];
   string path;
   void setup(){
      universe.fill(0);int n=0;
      for(int a=0;a<R;a++)for(int b=0;b<R;b++)for(int c=0;c<R;c++){
         if((a==Q)+(b==Q)+(c==Q)>1)continue;
         int x=(a*R+b)*R+c;
         dots[x][0]=b*R+c+1;dots[x][1]=sizeT+a*R+c+1;dots[x][2]=2*sizeT+a*R+b+1;
         valid[n++]=x;include(universe,x);
      }
      assert(n==sizeV);
   }
   void side(const string&us,const string&ks,bool flip){
       Slice U;U.read(us);assert(ks.size()==Q*Q*Q);
       Bit s[R]={},v[Q]={},a={},b={};
       for(auto &w:U.rows){
           int x=(w[1]*R+w[2])*R+w[3];include(s[w[0]],x);include(a,x);
       }
       for(int i=0;i<Q;i++)for(int j=0;j<Q;j++)for(int k=0;k<Q;k++){
           int c=ks[(i*Q+j)*Q+k]-48;assert(c>=0&&c<Q);
           int x=(j*R+k)*R+c;
           assert(!contains(s[i],x)&&!contains(b,x));include(v[i],x);include(b,x);
           for(int l=0;l<j;l++)assert(!contains(v[i],(l*R+k)*R+c));
           for(int l=0;l<k;l++)assert(!contains(v[i],(j*R+l)*R+c));
       }
       assert(a==universe);
       if(flip){
          assert(whole[0][0]==s[0]&&whole[Q][0]==s[Q]&&whole[0][Q]==v[0]);
          for(int i=0;i<R;i++)whole[i][0]=s[i];
          for(int i=0;i<Q;i++){
             whole[i][Q]=v[i];xban[i]=s[i];plusbit(xban[i],v[i]);
          }
       }else{
          for(int i=0;i<R;i++)whole[0][i]=s[i];
          for(int i=0;i<Q;i++){
             whole[Q][i]=v[i];yban[i]=s[i];plusbit(yban[i],v[i]);
          }
       }
   }
   U queries=0,found=0,effort=0,peak=0,visited=0;
   void compute(Bit ban,vector<Bit>&out){
      dlx.init(3*sizeT);
      for(int x:valid)if(!contains(ban,x))dlx.add(x,dots[x],3);
      auto solve=[&](int*p,int n){
          assert(n==sizeT);
          Bit t={};
          for(int j=0;j<n;j++)include(t,p[j]);
          out.push_back(t);found++;
          return false;
      };
      dlx.nodes=0;dlx.dfs(0,solve);queries++;effort+=dlx.nodes;peak=max(peak,U(dlx.nodes));
   }
   vector<Bit> list[Q][Q];
   U table[Q],hits[Q];
   bool ready[Q][Q];
   vector<Bit>& pool(int i,int j){
       if(!ready[i][j]){
          Bit a=xban[i];plusbit(a,yban[j]);
          list[i][j].clear();compute(a,list[i][j]);ready[i][j]=true;
       }
       return list[i][j];
   }
   int priority[Q][Q];
   void scan(int r,int h,Bit used){
       if(h==F){hits[r]++;if(r==F)emit(path,whole);row(r+1);return;}
       int c=priority[r][h];
       for(auto &t:pool(r,c)){
          visited++;if(!disjoint(used,t))continue;
          bool ok=true;
          for(int l=1;l<r;l++)if(!disjoint(whole[l][c],t)){ok=false;break;}
          if(!ok)continue;
          whole[r][c]=t;Bit z=used;plusbit(z,t);table[h]++;
          scan(r,h+1,z);
       }
   }
   void row(int r){
       for(int i=1;i<Q;i++)if(pool(r,i).empty())return;
       int *p=priority[r];iota(p,p+F,1);
       sort(p,p+F,[&](int x,int y){return pool(r,x).size()<pool(r,y).size();});
       scan(r,0,xban[r]);
   }
   void one(string a,string b,string u,string v,int mode){
       side(a,u,false);side(b,v,true);
       for(auto &p:ready)fill_n(p,Q,false);
       if(mode){
          for(int i=1;i<=mode;i++){
             cout<<"lists "<<i;
             for(int j=1;j<Q;j++)cout<<" "<<pool(i,j).size()<<"/"<<dlx.nodes<<flush;
             cout<<endl;
          }
       }else row(1);
   }
   void report(){
       cout<<" lists "<<queries<<" count "<<found<<" nodes "<<effort<<" peak "<<peak<<" checks "<<visited<<" align";
       for(int j=0;j<F;j++)cout<<" "<<table[j];cout<<" complete";
       for(int j=1;j<Q;j++)cout<<" "<<hits[j];cout<<" time "<<clock()/double(CLOCKS_PER_SEC)<<endl;
   }
} test;
}
int main(int argc,char**argv){
  assert(argc==5);using namespace Link;test.setup();
  ifstream f(argv[1]);assert(f);int mode=atoi(argv[2]),limit=atoi(argv[3]),i=0;test.path=argv[4];string a,b,x,y;
  while((!limit||i<limit)&&f>>a>>b>>x>>y){
      test.one(a,b,x,y,mode);i++;if(i<8||!(i%100)){cout<<"term "<<i;test.report();}
  }
  cout<<"done "<<i;test.report();
}
