// Exact semijoin of all 24 six-by-six faces. AVX2 accelerates set operations.
#ifdef NDEBUG
#error Assertions are required
#endif
#define SOLVE18
#include "profile18.cpp"
#define main oldmain
#include "cut15.cpp"
#undef main
#include <immintrin.h>
#include <cmath>
#include <iomanip>
namespace half18{
using Z=__m256i;
inline Z bor(Z x,Z y){return _mm256_or_si256(x,y);}
inline Z band(Z x,Z y){return _mm256_and_si256(x,y);}
inline int h(Z s){
    __m128i t=_mm_xor_si128(_mm256_castsi256_si128(s),_mm256_extracti128_si256(s,1));
    t=_mm_xor_si128(t,_mm_srli_si128(t,8));t=_mm_xor_si128(t,_mm_srli_si128(t,4));
    return ((unsigned)_mm_cvtsi128_si32(t)*2654435761u)>>19;
}
inline Z loadbits(unsigned *q){return _mm256_loadu_si256((const Z*)q);}
inline int getbit(const unsigned *p,int i){return p[i/32]>>(i%32)&1u;}
inline void setbit(unsigned *q,int i){q[i/32]|=1u<<(i%32);}
map<R,V> mem;
struct alignas(32) Level {
    int f;
    Z mask,over;
    Z vals[1800];
    int head[8192],next[1800],size;
    void prepare(int d,const V &v){
        fill(head,head+8192,-1);
        size=0;
        const Face &s=D.F[f];
        Z row[6][64];
        for(int i=0;i<6;i++){
            unsigned t[6][8]={};
            for(int j=0;j<6;j++)setbit(t[j],s.loc[6*s.row[i]+j]);
            row[i][0]=_mm256_setzero_si256();
            for(int a=1;a<64;a++)row[i][a]=bor(row[i][a&(a-1)],loadbits(t[__builtin_ctz(a)]));
        }
        for(W x:v){
            // The two colors of the binary partition can be interchanged.
            if(!d&&!(x&1))continue;
            Z p=bor(bor(row[0][x&63],row[1][(x>>6)&63]),bor(row[2][(x>>12)&63],row[3][(x>>18)&63]));
            p=bor(p,bor(row[4][(x>>24)&63],row[5][(x>>30)&63]));
            int b=h(band(p,over));assert(size<1800);
            vals[size]=p;next[size]=head[b];head[b]=size++;
        }
    }
};
Level L[24];
long long visited[25],valid[13],hits;int idx,keep;
bool check(int axis,int label,int side,const unsigned *x){
    auto &p=paint;memset(p.count,0,sizeof p.count);p.length=0;
    for(int i=0;i<216;i++)if(D.v[i][axis]!=label&&getbit(x,i)==side){
        int a=0;for(int j=0;j<4;j++)if(j!=axis)a=6*a+D.v[i][j];p.add(a);
    }
    assert(p.length==90);
    for(int j=0;j<108;j++)if(p.count[j]==2)p.add(216+j);
    assert(p.length==144);
    for(int j=0;j<144;j++)assert(p.count[j]==3);
    memset(p.count,0,sizeof p.count);
    for(auto &line:p.pts)for(int j=0;j<3;j++){
        int t=line[j];p.nxt[t][p.count[t]++]=line[(j+1)%3];p.nxt[t][p.count[t]++]=line[(j+2)%3];
    }
    p.k=0;memset(p.mask,7,sizeof p.mask);
    for(int i=0;i<3;i++)if(!p.force(p.pts[0][i],1<<i))return false;
    return p.color();
}
void result(Z s){
    unsigned x[8];_mm256_storeu_si256((Z*)x,s);
    printf("half %d ",idx);
    for(int j=0;j<216;j++)putchar(48+(getbit(x,j)^getbit(x,0)));
    puts("");
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        int c[6][6]={};
        for(int p=0;p<216;p++)c[D.v[p][i]][D.v[p][j]]+=getbit(x,p);
        for(auto &r:c)for(int y:r)assert(y==3);
    }
    for(int axis=0;axis<4;axis++){
        valid[0]++;
        int i=0;
        for(;i<12;i++){
            if(!check(axis,i/2,i%2,x))break;
            valid[i+1]++;
        }
        if(i==12){
            hits++;printf("live %d %d ",idx,axis);
            for(int j=0;j<216;j++)putchar(48+getbit(x,j));
            puts("");
        }
    }
}
void walk(int d,Z s){
    visited[d]++;
    if(d==24){result(s);return;}
    auto &l=L[d];Z p=band(s,l.over);
    for(int i=l.head[h(p)];i>=0;i=l.next[i]){
        Z w=l.vals[i];
        if(_mm256_testz_si256(_mm256_xor_si256(p,w),l.over))walk(d+1,bor(s,w));
    }
}
void run(const char* word){
    D.read(word);
    const V *dom[24];Z masks[24];
    for(int i=0;i<24;i++){
        Face &s=D.F[i];auto t=s.norm();auto it=mem.find(t);
        if(it==mem.end()){
            V v;pl.calc(t,v);it=mem.emplace(t,move(v)).first;
        }
        if(it->second.empty())return;
        dom[i]=&it->second;
        unsigned bits[8]={};for(int j:s.loc)setbit(bits,j);
        masks[i]=loadbits(bits);
    }
    keep++;
    bool used[24]={};Z unionmask=_mm256_setzero_si256();
    for(int d=0;d<24;d++){
        int pick=-1;double best=1e9;
        for(int f=0;f<24;f++)if(!used[f]){
            unsigned val[8];_mm256_storeu_si256((Z*)val,band(masks[f],unionmask));
            int k=0;for(unsigned a:val)k+=__builtin_popcount(a);
            double score=log2(dom[f]->size())-.735*k;
            if(score<best){pick=f;best=score;}
        }
        used[pick]=true;L[d].f=pick;L[d].mask=masks[pick];
        L[d].over=band(masks[pick],unionmask);unionmask=bor(unionmask,masks[pick]);
        L[d].prepare(d,*dom[pick]);
    }
    walk(0,_mm256_setzero_si256());
}
void stats(int stop){
    cerr<<"end "<<stop<<" kept "<<keep<<" nodes";
    for(int j=0;j<=8;j++)cerr<<" "<<visited[j];
    cerr<<" ... "<<visited[24]<<" color";for(auto y:valid)cerr<<" "<<y;
    cerr<<" hits "<<hits<<" sec "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
void scanall(int start,int end,const char *name,int step){
    init();pl.init();ifstream f(name,ios::binary);assert(f);char w[216];
    int old=0;
    for(idx=start;idx<end;idx+=step){
        if(idx==start||step>1)f.seekg(216LL*idx);
        f.read(w,216);assert(f);
        run(w);
        if((keep>=old+1000)||(!old&&keep==100)){
            stats(idx+1);old=keep;
        }
    }
    stats(end);
}
}
int main(int argc,char **argv){
    assert(argc>=2);
    half18::scanall(argc>=3?atoi(argv[2]):0,argc>=4?atoi(argv[3]):264248,argv[1],argc>=5?atoi(argv[4]):1);
}

