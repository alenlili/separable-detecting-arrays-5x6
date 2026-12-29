// All completions of n-3 punctured Latin squares in a single face.
// Protocol: n, mode (0 counts, 1 lists), then n-3 strings of ordinary triples.
// Strings are concatenated xyz in any order. The star is n and is reconstructed.
// Compile with assertions. n=5 serves as a positive control.
#ifdef NDEBUG
#error Keep assertions on
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=unsigned char;
using LL=long long;
static int one(int x){return __builtin_ctz(unsigned(x));}
static int size_of(int x){return __builtin_popcount(unsigned(x));}
struct Face {
    int n,q,m,d,mode;
    int line[343][3],pos[147][7],digit[343][3],star[343];
    U blocked[343],hole[343],avail[147];
    int path[36],lk[343][6],left[144],seed;
    int trail[1300],tt;
    U dom[343],before[1300];
    LL hn,cn,nh,nch,ns;
    vector<array<string,4>> sols;
    int code(int x,int y,int z){return (x*q+y)*q+z;}
    int place(int i,int x,int y){return (i*q+x)*q+y;}
    bool get(istream &in){
        if(!(in>>n>>mode))return false;
        assert(n==5||n==6); q=n+1;m=q*q*q;d=q*q;
        memset(blocked,0,sizeof blocked);
        memset(hole,0,sizeof hole);memset(avail,0,sizeof avail);
        for(int p=0;p<m;p++){
            auto &v=digit[p];v[0]=p/d;v[1]=p/q%q;v[2]=p%q;
            star[p]=(v[0]==n)+(v[1]==n)+(v[2]==n);
            for(int i=0;i<3;i++){
                int a=line[p][i]=place(i,v[(i+1)%3],v[(i+2)%3]);
                pos[a][v[i]]=p;
            }
        }
        auto insert=[&](int p){assert(!blocked[p]);blocked[p]=1;};
        for(int h=0;h<n-3;h++){
            string s;in>>s;assert(int(s.size())==3*n*(n-1));
            int cnt[147]={};
            auto put=[&](int p){
                insert(p);for(int a:line[p]){++cnt[a];assert(cnt[a]==1);}
            };
            for(int j=0;j<int(s.size());j+=3){
                for(int k=0;k<3;k++)assert(s[j+k]>='0'&&s[j+k]<'0'+n);
                put(code(s[j]-'0',s[j+1]-'0',s[j+2]-'0'));
            }
            for(int i=0;i<3;i++)for(int x=0;x<n;x++)for(int y=0;y<n;y++){
                int a=place(i,x,y);if(!cnt[a])put(pos[a][n]);
            }
            for(int a=0;a<3*d;a++)assert(cnt[a]==(a%d!=d-1));
        }
        for(int p=0;p<m;p++)if(star[p]==0&&!blocked[p])
            for(int i=0;i<3;i++)avail[line[p][i]]|=1<<digit[p][i];
        for(int i=0;i<3;i++)for(int x=0;x<n;x++)for(int y=0;y<n;y++){
            int a=place(i,x,y);assert(size_of(avail[a])==3+int(blocked[pos[a][n]]));
        }
        hn=cn=nh=nch=ns=0;sols.clear();return true;
    }
    string word(int p)const{
        string r;for(int x:digit[p])r+=char('0'+x);return r;
    }
    // Singleton propagation. One branch per possible value of a non-singleton.
    bool force(int p,int b){
        if(!(dom[p]&b))return false;
        if(dom[p]==b)return true;
        trail[tt]=p;before[tt++]=dom[p];dom[p]=b;
        for(int z:lk[p])if(dom[z]&b){
            int h=dom[z]^b;
            if(!h)return false;
            if(h&(h-1)){trail[tt]=z;before[tt++]=dom[z];dom[z]=h;}
            else if(!force(z,h))return false;
        }
        return true;
    }
    void colors(int start){
        cn++;
        int j=-1;
        for(int i=start;i<3*(d-1);i++){
            int v=dom[left[i]];
            if(v&(v-1)){
                if(j<0)j=i;
                if(v!=7){j=i;break;}
            }
        }
        if(j<0){
            ns++;
            if(mode){
                array<string,4> t{};
                for(int p=0;p<m;p++)if(!star[p]&&!blocked[p]){
                    if(hole[p])t[0]+=word(p);
                    else {assert(size_of(dom[p])==1);t[1+one(dom[p])]+=word(p);}
                }
                for(int i=0;i<4;i++)assert(int(t[i].size())==3*n*(n-(i!=0)));
                sols.push_back(t);
            }
            return;
        }
        int p=left[j],keep=tt;
        for(int x=dom[p];x;x&=x-1){
            if(force(p,x&-x))colors(0);
            while(tt>keep){--tt;dom[trail[tt]]=before[tt];}
        }
    }
    void at_hole(){
        nh++;
        for(int k=0;k<n*n;k++)hole[path[k]]=1;
        int l=0,base[3];
        for(int a=0;a<3*d;a++)if(a%d!=d-1){
            int t[3],s=0;
            for(int i=0;i<=n;i++){
                int p=pos[a][i];if(star[p]>1||hole[p]||blocked[p])continue;
                assert(s<3);t[s++]=p;
            }
            assert(s==3);
            for(int i=0;i<3;i++){
                int p=t[i];
                if(a==0)base[i]=p;
                if(a<d){dom[p]=7;left[l++]=p;}
                lk[p][2*(a/d)]=t[(i+1)%3];lk[p][2*(a/d)+1]=t[(i+2)%3];
            }
        }
        assert(l==3*(d-1));tt=0;
        LL old=ns;
        for(int i=0;i<3;i++)if(!force(base[i],1<<i))goto done;
        colors(0);
        done: if(ns!=old)nch++;
        for(int k=0;k<n*n;k++)hole[path[k]]=0;
    }
    // Remaining Latin square uses only ordinary points. Active pair demands
    // store their available third symbols. A chosen point removes three demands.
    void holes(int depth){
        hn++;
        if(depth==n*n){at_hole();return;}
        int a=-1,low=8;
        for(int i=0;i<3*d;i++)if(avail[i]){
            int t=size_of(avail[i]);if(t<low){a=i;low=t;if(t==1)break;}
        }
        assert(a>=0);
        for(int s=avail[a];s;s&=s-1){
            int p=path[depth]=pos[a][one(s)];
            int what[32],old[32],z=0;
            bool ok=true;
            for(int i=0;i<3;i++){
                int b=line[p][i];
                int rest=avail[b]^(1<<digit[p][i]);
                for(;rest;rest&=rest-1){
                    int w=pos[b][one(rest)];
                    for(int j=0;j<3;j++)if(j!=i){
                        int c=line[w][j],bit=1<<digit[w][j];
                        assert(avail[c]&bit);
                        what[z]=c;old[z++]=avail[c];avail[c]^=bit;
                        if(!avail[c])ok=false;
                    }
                }
                what[z]=b;old[z++]=avail[b];avail[b]=0;
            }
            if(ok)holes(depth+1);
            while(z){--z;avail[what[z]]=old[z];}
        }
    }
    void run(){
        holes(0);cout<<nh<<" "<<nch<<" "<<ns<<" "<<hn<<" "<<cn<<"\n";
        for(auto &s:sols)cout<<s[0]<<" "<<s[1]<<" "<<s[2]<<" "<<s[3]<<"\n";
    }
};
static Face f;
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(f.get(cin)){f.run();if(f.mode)cout.flush();}
}

