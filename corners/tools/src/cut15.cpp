// Scan six-order Latin cubes. Raw ASCII, 216 bytes/record.
// A transversal per low level, followed by the three necessary partitions.
#ifdef NDEBUG
#error Keep checks on
#endif
#include <cassert>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <ctime>
#include <cstring>
using namespace std;
using U=unsigned char;
using B=uint64_t;
using LL=long long;
struct Trans {B a,b,c; int p[6];};
struct LS {
    int cell[36];Trans t[720],w;int n;
    void walk(int i,int x,int y){
        if(i==6){assert(n<720);t[n++]=w;return;}
        for(int bits=x;bits;bits&=bits-1){
            int j=__builtin_ctz(bits),p=cell[6*i+j],z=p%6;
            if(y>>z&1){
                w.p[i]=p;
                B a=B(1)<<(6*i+j),b=B(1)<<(6*j+z),c=B(1)<<(6*z+i);
                w.a^=a;w.b^=b;w.c^=c;
                walk(i+1,x^(1<<j),y^(1<<z));
                w.a^=a;w.b^=b;w.c^=c;
            }
        }
    }
    void prepare(){n=0;w=Trans{};walk(0,63,63);}
};
LL num,oriented,groups,pairs,triples,passed[3],nodes;
int at[324][3]; // lines 0..107 for ordinary pairs and 108..143 for pairs with a star.
void init(){
    for(int i=0;i<216;i++){
        int x=i/36,y=i/6%6,z=i%6;
        at[i][0]=x*6+y;at[i][1]=36+y*6+z;at[i][2]=72+z*6+x;
    }
    for(int i=0;i<108;i++){
        at[216+i][0]=i;
        at[216+i][1]=108+i/36*12+(i/6)%6;
        at[216+i][2]=114+i/36*12+i%6;
    }
}
struct Paint {
    int pts[144][3],nxt[144][6],count[144];
    U mask[144];int logp[400],logm[400],k;
    int length;
    void add(int p){
        int j=length++;
        for(int a:at[p]){assert(count[a]<3);pts[a][count[a]++]=j;}
    }
    bool force(int p,int b){
        assert(mask[p]&b);
        if(mask[p]==b)return true;
        logp[k]=p;logm[k++]=mask[p];mask[p]=b;
        for(int t:nxt[p])if(mask[t]&b){
            int r=mask[t]^b;
            if(!r)return false;
            if(r&(r-1)){
                logp[k]=t;logm[k++]=mask[t];mask[t]=r;
            }else if(!force(t,r))return false;
        }
        return true;
    }
    bool color(){
        nodes++;
        int v=-1;
        for(int i=0;i<144;i++)if(mask[i]&(mask[i]-1)){
            if(v<0)v=i;
            if(mask[i]!=7){v=i;break;}
        }
        if(v==-1)return true;
        int prev=k;
        for(int u=mask[v];u;u&=u-1){
            if(force(v,u&-u)&&color())return true;
            while(k>prev){--k;mask[logp[k]]=logm[k];}
        }
        return false;
    }
    bool test(LS& x,LS& y,const Trans& u,const Trans& v,const Trans& w){
        memset(count,0,sizeof count);length=0;
        for(int p:x.cell)add(p);
        for(int p:y.cell)add(p);
        for(auto t:{&u,&v,&w})for(int p:t->p)add(p);
        for(int i=0;i<108;i++)if(count[i]==2)add(216+i);
        assert(length==144);
        for(int i=0;i<144;i++)assert(count[i]==3);
        memset(count,0,sizeof count);
        for(auto &l:pts)for(int j=0;j<3;j++){
            int p=l[j];
            nxt[p][count[p]++]=l[(j+1)%3];
            nxt[p][count[p]++]=l[(j+2)%3];
        }
        k=0;memset(mask,7,sizeof mask);
        for(int i=0;i<3;i++)if(!force(pts[0][i],1<<i))return false;
        return color();
    }
} paint;
LS a[6];int limit;
void scan(int id,int role,const char *word){
    oriented++;
    for(auto& h:a)fill(h.cell,h.cell+36,-1);
    for(int p=0;p<216;p++){
        int v[4]={p/36,p/6%6,p%6,word[p]-'0'};
        int s=v[role],t=0;
        for(int i=0;i<4;i++)if(i!=role)t=6*t+v[i];
        assert(0<=s&&s<6&&a[s].cell[t/6]<0);
        a[s].cell[t/6]=t;
    }
    for(auto& h:a)h.prepare();
    for(int r=0;r<4;r++)for(int s=r+1;s<5;s++)for(int t=s+1;t<6;t++){
        if(!a[r].n||!a[s].n||!a[t].n)continue;
        groups++;
        int hi[3],n=0;
        for(int i=0;i<6;i++)if(i!=r&&i!=s&&i!=t)hi[n++]=i;
        for(int e=0;e<a[r].n;e++)for(int f=0;f<a[s].n;f++){
            auto &u=a[r].t[e],&v=a[s].t[f];
            if((u.a&v.a)|(u.b&v.b)|(u.c&v.c))continue;
            pairs++;
            B x=u.a|v.a,y=u.b|v.b,z=u.c|v.c;
            for(int g=0;g<a[t].n;g++){
                auto &w=a[t].t[g];
                if((w.a&x)|(w.b&y)|(w.c&z))continue;
                triples++;
                if(!limit)continue;
                int j=0;
                for(;j<3;j++){
                    if(!paint.test(a[hi[(j+1)%3]],a[hi[(j+2)%3]],u,v,w))break;
                    passed[j]++;
                }
                if(j==3){
                    cout<<id<<" "<<role<<" "<<r<<" "<<s<<" "<<t;
                    for(auto k:{&u,&v,&w})for(int p:k->p)cout<<" "<<p;
                    cout<<"\n";
                }
            }
        }
    }
}
void report(int i){
    cerr<<"end "<<i<<" cubes "<<num<<" roles "<<oriented<<" groups "<<groups<<" pairs "<<pairs<<" triples "<<triples
        <<" passed "<<passed[0]<<" "<<passed[1]<<" "<<passed[2]<<" nodes "<<nodes<<" sec "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
int main(int argc,char**argv){
    assert(argc>=2);
    int start=argc>=3?atoi(argv[2]):0,end=argc>=4?atoi(argv[3]):264248;
    limit=argc>=5?atoi(argv[4]):1;
    ifstream f(argv[1],ios::binary);assert(f);
    init();char buf[216];f.seekg(LL(start)*216);
    for(int i=start;i<end;i++){
        f.read(buf,216);assert(f);
        for(int j=0;j<4;j++)scan(i,j,buf);
        num++;
        if(num%10000==0)report(i+1);
    }
    report(end);
    return 0;
}

