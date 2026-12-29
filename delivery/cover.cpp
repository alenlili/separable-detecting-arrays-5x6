#ifdef NDEBUG
#error Keep assertions on
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
namespace VerifyHoles {
using B=uint64_t;
using LL=long long;
using Word=array<int,5>;
using Data=array<string,5>;
using Four=array<int,4>;
int powi(int x,int d){int a=1;while(d--)a*=x;return a;}
struct Family{
    int q,n,all,face,shorter;
    int drop[7776][5];
    Word word[7776];
    bool hole[6480];
    int banned[7776];
    void init(int k,int v){
        n=k;q=v;
        assert(n>=4&&n<=5&&q>=4&&q<=6);
        all=powi(v,k);face=all/q;shorter=face/q;
        for(int t=0;t<all;t++){
            int a=t;for(int i=n-1;i>=0;i--){word[t][i]=a%q;a/=q;}
            for(int i=0;i<n;i++){
               int val=i;
               for(int j=0;j<n;j++)if(j!=i)val=q*val+word[t][j];
               drop[t][i]=val;
            }
        }
    }
    void load(const Data&f){
        fill(hole,hole+face*n,false);
        for(int i=0;i<n;i++){
            assert((int)f[i].size()==shorter);
            int count[4][216]={};
            for(int b=0;b<shorter;b++){
                int color=f[i][b]-'0';assert(color>=0&&color<q);
                int label=b*q+color;
                hole[face*i+label]=true;
                Four y;for(int j=n-2;j>=0;j--)y[j]=label%q,label/=q;
                for(int j=0;j<n-1;j++){
                    int p=0;for(int k=0;k<n-1;k++)if(k!=j)p=p*q+y[k];
                    assert(++count[j][p]==1);
                }
            }
        }
        for(int w=0;w<all;w++){
           int k=0;for(int i=0;i<n;i++)k+=hole[drop[w][i]];
           banned[w]=k;
        }
    }
    Data rotate(string s)const{
        Data ans;
        assert((int)s.size()==shorter);
        for(int i=0;i<n;i++)ans[i]=string(shorter,'?');
        for(int a=0;a<shorter;a++){
            int x=a*q+s[a]-'0';assert(s[a]>='0'&&s[a]<'0'+q);
            Word y;for(int j=n-2;j>=0;j--)y[j]=x%q,x/=q;
            for(int i=0;i<n;i++){
               Word z;for(int j=1;j<n;j++)z[(i+j)%n]=y[j-1];
               x=0;for(int j=0;j<n;j++)if(j!=i)x=q*x+z[j];
               assert(ans[i][x/q]=='?');ans[i][x/q]='0'+x%q;
            }
        }
        assert(ans[0]==s);return ans;
    }
    Data holesOf(const vector<int>&sel)const{
        int occur[6480]={};Data f;
        assert((int)sel.size()==(q-1)*shorter);
        for(int w:sel){
           assert(w>=0&&w<all);
           for(int i=0;i<n;i++)assert(++occur[drop[w][i]]==1);
        }
        for(int i=0;i<n;i++)for(int b=0;b<shorter;b++){
           int misses=0;
           for(int j=0;j<q;j++)if(!occur[face*i+q*b+j]){
              f[i]+='0'+j;misses++;
           }
           assert(misses==1);
        }
        return f;
    }
} fam;

struct Cover{
    int order[6480],pos[6480],n;
    int alt[6480][6],h[7776][5],cnt[7776],mark[7776][5],list[7776],total;
    unsigned choices[6480];
    LL nodes;
    vector<int> chosen;
    void add(int w){
        cnt[w]=0;list[total++]=w;
    }
    void attach(int w,int i){
        int a=cnt[w]++;
        int k=__builtin_popcount(choices[i]);
        assert(k<6);
        h[w][a]=i;
        alt[i][k]=w;mark[w][a]=1<<k;
        choices[i]|=mark[w][a];
    }
    void setup(const Family&f,int fixed=-1,int value=0){
        n=total=0;nodes=0;chosen.clear();
        fill(choices,choices+f.face*f.n,0);
        fill(pos,pos+f.face*f.n,-1);
        for(int w=0;w<f.all;w++){
            if(fixed>=0&&f.word[w][fixed]!=value)continue;
            bool ok=f.banned[w]==0;
            if(ok)add(w);
            for(int i=0;i<f.n;i++)if(i!=fixed){
                int c=f.drop[w][i];
                if(f.hole[c])continue;
                if(pos[c]<0)order[n]=c,pos[c]=n++;
                if(ok)attach(w,c);
            }
        }
        int expected=(f.n-(fixed>=0))*(f.face-f.shorter);
        if(fixed>=0)expected/=f.q;
        assert(n==expected);
        for(int k=0;k<n;k++)assert(__builtin_popcount(choices[order[k]])>=f.q-f.n+1);
    }
    bool dfs(){
        nodes++;
        if(!n)return true;
        int l=-1,best=7;
        for(int i=0;i<n;i++){
           int j=order[i],s=__builtin_popcount(choices[j]);
           if(s<best){
              if(!s)return false;
              best=s;l=j;if(s==1)break;
           }
        }
        assert(l>=0);
        for(unsigned opt=choices[l];opt;opt&=opt-1){
            int w=alt[l][__builtin_ctz(opt)];
            chosen.push_back(w);
            int a[30],p[5];int m=0;
            for(int i=0;i<cnt[w];i++){
               int c=h[w][i],j=pos[c];p[i]=j;assert(j<n);
               n--;int x=order[n];swap(order[j],order[n]);
               pos[c]=n;pos[x]=j;
            }
            for(int i=0;i<cnt[w];i++){
               int c=h[w][i];
               for(unsigned r=choices[c];r;r&=r-1){
                  int t=alt[c][__builtin_ctz(r)];
                  a[m++]=t;
                  for(int j=0;j<cnt[t];j++)choices[h[t][j]]^=mark[t][j];
               }
            }
            if(dfs())return true;
            while(m){
                int t=a[--m];for(int j=0;j<cnt[t];j++)choices[h[t][j]]^=mark[t][j];
            }
            for(int i=cnt[w]-1;i>=0;i--){
               int j=p[i],c=order[n],x=order[j];swap(order[j],order[n]);
               pos[c]=j;pos[x]=n;n++;
            }
            chosen.pop_back();
        }
        return false;
    }
} matrix;
struct Stats{
    LL started=0,tests=0,local=0,full=0,solutions=0;
    LL passed[6]={};
    void show(int type){
        cout<<"type "<<type<<" input "<<started<<" cuts "<<tests
            <<" pass";for(int i=0;i<fam.q;i++)cout<<" "<<passed[i];
        cout<<" visits "<<local<<" full "<<full<<" hits "<<solutions
            <<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
} stats[8];
void save(string path){
   ofstream f(path);assert(f);
   sort(matrix.chosen.begin(),matrix.chosen.end());
   for(int w:matrix.chosen){
       for(int i=0;i<fam.n;i++){
           if(i)f<<",";
           f<<fam.word[w][i];
       }
       f<<"\n";
   }
}
bool solve(const Data&f,int type,const string&out,int skip=0){
    Stats&s=stats[type];s.started++;
    fam.load(f);
    for(int j=0;j<fam.q;j++){
        int a=(j+skip)%fam.q;
        matrix.setup(fam,0,a);
        s.tests++;
        bool ok=matrix.dfs();
        s.local+=matrix.nodes;
        if(!ok)return false;
        s.passed[j]++;
    }
    matrix.setup(fam);bool ok=matrix.dfs();s.full+=matrix.nodes;
    if(!ok)return false;
    assert(fam.holesOf(matrix.chosen)==f);
    s.solutions++;if(!out.empty())save(out);
    return true;
}
void run(string input,string output,bool cyc,int n,int q,int skip){
   fam.init(n,q);
   ifstream f(input);assert(f);
   Data data;int last=-1;
   int used=0;
   while(true){
       int type=0;
       if(cyc){
          if(!(f>>type))break;string v;assert(bool(f>>v));
          assert(type>=0&&type<8);
          data=fam.rotate(v);
       }else{
          if(!(f>>data[0]))break;
          for(int i=1;i<fam.n;i++)assert(bool(f>>data[i]));
       }
       if(type!=last&&last>=0)stats[last].show(last);last=type;
       used++;
       if(solve(data,type,output,skip)){
          cout<<"Solution for record "<<used<<endl;
          stats[type].show(type);return;
       }
       if(used%10000==0)stats[type].show(type);
   }
   if(last>=0)stats[last].show(last);
}
void control(){
   fam.init(5,5);
   vector<int> v;
   for(int a=0;a<fam.all;a++){
       int x=0,y=0;
       for(int i=0;i<5;i++)x+=fam.word[a][i],y+=i*fam.word[a][i];
       if(x%5==0&&y%5!=0)v.push_back(a);
   }
   auto f=fam.holesOf(v);bool ok=solve(f,0,"");assert(ok);
   stats[0].show(0);
}
}
int main(int argc,char**argv){
    using namespace VerifyHoles;
    if(argc==1){control();return 0;}
    assert(argc>=3);
    run(argv[1],argv[2],argc>3&&string(argv[3])=="rotate",argc>4?atoi(argv[4]):5,argc>5?atoi(argv[5]):6,argc>6?atoi(argv[6]):0);
    return 0;
}
