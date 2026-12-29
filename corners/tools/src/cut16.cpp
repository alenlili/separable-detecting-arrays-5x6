// Use the same raw catalog, point numbers and transversal recursion as cut15.cpp.
#define main cut15_entry
#include "cut15.cpp"
#undef main
// Each lower level needs a partition into two 48-point sets.  Reconstruct
// single stars, and check the three incidence directions by parity union-find.
struct Parity{
    int first[144],dad[96],par[96],n;
    int root(int p){
        if(dad[p]==p)return p;
        int q=dad[p];dad[p]=root(q);par[p]^=par[q];return dad[p];
    }
    bool put(int p){
        int j=n++;dad[j]=j;par[j]=0;
        for(int a:at[p]){
            int h=first[a];if(h==-1){first[a]=j;continue;}
            assert(h>=0);
            first[a]=-2;
            int u=root(j),v=root(h),b=par[h]^par[j]^1;
            if(u==v){if(b)return false;}
            else {dad[u]=v;par[u]=b;}
        }
        return true;
    }
    bool check(LS& h,const Trans**w){
        n=0;fill(first,first+144,-1);
        for(int p:h.cell)if(!put(p))return false;
        for(int i=0;i<4;i++)for(int p:w[i]->p)if(!put(p))return false;
        for(int i=0;i<108;i++)if(first[i]>=0&&!put(216+i))return false;
        assert(n==96);
        for(int v:first)assert(v==-2);
        return true;
    }
}parity;
bool part3(LS& x,LS& y,const Trans**v,int skip){
    const Trans *t[3];int z=0;for(int i=0;i<4;i++)if(i!=skip)t[z++]=v[i];
    return paint.test(x,y,*t[0],*t[1],*t[2]);
}
LL four,ok[10];
void compute(int id,int role,const char *word){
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
    for(int r=0;r<5;r++)for(int s=r+1;s<6;s++){
        int hi[4],n=0;
        for(int i=0;i<6;i++)if(i!=r&&i!=s)hi[n++]=i;
        LS &d=a[hi[0]],&e=a[hi[1]],&f=a[hi[2]],&g=a[hi[3]];
        if(!d.n||!e.n||!f.n||!g.n)continue;
        groups++;
        for(int i=0;i<d.n;i++)for(int j=0;j<e.n;j++){
            auto &u=d.t[i],&v=e.t[j];
            if((u.a&v.a)|(u.b&v.b)|(u.c&v.c))continue;
            pairs++;
            B x=u.a|v.a,y=u.b|v.b,z=u.c|v.c;
            for(int k=0;k<f.n;k++){
                auto &w=f.t[k];
                if((w.a&x)|(w.b&y)|(w.c&z))continue;
                triples++;
                for(int l=0;l<g.n;l++){
                    auto &b=g.t[l];
                    if((b.a&(w.a|x))|(b.b&(w.b|y))|(b.c&(w.c|z)))continue;
                    const Trans *tt[4]={&u,&v,&w,&b};
                    four++;
                    if(!parity.check(a[r],tt))continue;ok[0]++;
                    if(!parity.check(a[s],tt))continue;ok[1]++;
                    int m=0;
                    for(;m<4;m++){
                        if(!part3(a[r],a[s],tt,m))break;
                        ok[2+m]++;
                    }
                    if(m!=4)continue;
                    cout<<id<<" "<<role<<" "<<r<<" "<<s;
                    for(auto k:tt)for(int p:k->p)cout<<" "<<p;
                    cout<<"\n";
                }
            }
        }
    }
}
int main(int argc,char**argv){
    assert(argc>=2);
    int start=argc>=3?atoi(argv[2]):0,end=argc>=4?atoi(argv[3]):264248;
    ifstream f(argv[1],ios::binary);assert(f);init();
    char buf[216];f.seekg(LL(start)*216);
    for(int i=start;i<end;i++){
        f.read(buf,216);assert(f);
        for(int j=0;j<4;j++)compute(i,j,buf);
        num++;
        if(num%25000==0||i==end-1){
            cerr<<"end "<<i+1<<" cubes "<<num<<" roles "<<oriented<<" groups "<<groups
                <<" pairs "<<pairs<<" triples "<<triples<<" four "<<four<<" survived";
            for(int z=0;z<6;z++)cerr<<" "<<ok[z];
            cerr<<" nodes "<<nodes<<" sec "<<double(clock())/CLOCKS_PER_SEC<<"\n";
        }
    }
}

