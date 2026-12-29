#define main old_sixteen_main
#include "check_sixteen.cpp"
#undef main
using namespace Omega;
LL histogram[7],triples,halves,balanced;
void extra(const F&f, int mask, const Pair*t[4]){
 ++triples;
 for(int h:J)if(!(mask>>h&1)){
  auto &D=f.s[h];
  int x[6][6],y[6][6];
  for(int i:J)for(int j:J)x[j][D[i][j]]=i,y[i][D[i][j]]=j;
  for(int k:I){
   auto &q=*t[k];
   U occupied[3];
   for(int l:I)occupied[l]=t[(k+1)%3]->m[l]|t[(k+2)%3]->m[l];
   auto conflict=[&](int i,int j){
    int z=D[i][j];
    return ((occupied[0]>>(6*i+j))|(occupied[1]>>(6*i+z))|(occupied[2]>>(6*j+z)))&1;
   };
   int ok=0;
   for(int i:J){
    int j=q.y[i],z=q.z[i];
    if(!conflict(i,j)&&!conflict(i,y[i][z])&&!conflict(x[j][z],j))ok|=1<<i;
   }
   ++histogram[__builtin_popcount(ok)];
   if(__builtin_popcount(ok)<3)continue;
   for(int w=0;w<64;w++)if((w&ok)==w&&__builtin_popcount(w)==3){
    ++halves;
    int left[3][6]={};
    for(int i:J)if(w>>i&1){
     left[0][i]++;left[1][q.y[i]]++;left[2][q.z[i]]++;
    }
    int n=0;
    for(int i:J)for(int j:J){
     int z=D[i][j];bool removed=false;
     for(int a:J)if((w>>a&1)&&((a==i)+(q.y[a]==j)+(q.z[a]==z)>=2))removed=true;
     if(removed){++n;--left[0][i];--left[1][j];--left[2][z];}
    }
    assert(n==9);
    bool good=true;for(auto&r:left)for(int v:r)good&=v==-1;
    balanced+=good;
   }
  }
 }
}
void walk(const F&f,int start,int n,int mask,const Pair*t[4]){
 if(n==3){
  extra(f,mask,t);
  for(int h=start;h<6;h++)for(auto &v:f.transv[h]){
    if(!v.avoids(*t[0])||!v.avoids(*t[1])||!v.avoids(*t[2]))continue;
    t[3]=&v;++seen[4];visit(f,4,0,mask|(1<<h),t);
  }
  return;
 }
 for(int h=start;h<=3+n;h++)for(auto &v:f.transv[h]){
   bool ok=true;for(int j=0;j<n;j++)ok&=v.avoids(*t[j]);
   if(ok){t[n]=&v;walk(f,h+1,n+1,mask|(1<<h),t);}
 }
}
int main(int argc,char**argv){
 ifstream in(argv[1],ios::binary);char buf[216];int n=0;
 F f;const Pair*t[4];
 while(in.read(buf,216)){
  ++n;validate(buf);
  for(int d=0;d<4;d++){
   f.read(buf,d);
   int nz=0;for(auto &a:f.transv)nz+=!a.empty();
   if(nz>=3)walk(f,0,0,0,t);
  }
  if(n%50000==0)cout<<n<<" triples "<<triples<<" four "<<seen[4]<<endl;
 }
 cout<<n<<" triples "<<triples<<" eligible";for(auto v:histogram)cout<<" "<<v;
 cout<<" halves "<<halves<<" balanced "<<balanced<<endl;
 cout<<"four "<<seen[4]<<" single "<<single<<" both "<<both<<endl;
 assert(n==264248&&triples==594851&&halves==596&&!balanced&&seen[4]==5349&&!single);
}
