#define CENSUS6_LIBRARY
#include "../../delivery/census6.cpp"
#undef CENSUS6_LIBRARY
namespace CatalogK {
using namespace Census;
using Sides=array<Sq,6>;
double seconds(){return clock()/double(CLOCKS_PER_SEC);}
template<class Found>void stream(const char*path,Found emit,int stop=264248){
    ifstream in(path,ios::binary);assert(in);
    char v[216];int n=0;
    while(n<stop&&in.read(v,216)){
       Sides w[4];
       for(int i=0;i<216;i++){
           int a=i/36,b=i/6%6,c=i%6,d=v[i]-'0';
           assert(d>=0&&d<6);
           w[0][a][b][c]=w[1][b][a][c]=w[2][c][a][b]=d;
           w[3][d][a][b]=c;
       }
       for(int r=0;r<4;r++)for(int t:J){
          Par h;
          auto &k=norm(w[r][t],h);
          emit(n,r,t,k.orbit,w[r],h,k.rev);
       }
       n++;
    }
    assert(n==stop);
}
using Four=array<int,4>;
using Five=array<int,5>;
using Faces=array<Sq,5>;
U packKey(const Sq& u){
    U k=0;for(int i:J)k=(k<<10)|look(u[i]);return k;
}
Sq expandKey(U k){
    Sq u;
    for(int i=5;i>=0;i--){u[i]=perm[k&1023];k>>=10;}
    return u;
}
}
