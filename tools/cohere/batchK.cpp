#include "kindex.h"
using namespace CatalogK;
struct Query{
    int n,type;
    string l,u;
    Par to;
    Sq first;
    Bans no;
    void prepare(){
       assert(l.size()==36&&u.size()==720);
       for(int i:J)for(int j:J)first[i][j]=l[6*i+j]-48;
       Par h;auto &r=norm(first,h);assert(r.orbit==type);
       to=compose(r.rev,h);no={};
       for(int i=0;i<720;i+=4){
          int b=u[i]-48;T t={u[i+1]-48,u[i+2]-48,u[i+3]-48};
          if(!b){assert(first[t[0]][t[1]]!=t[2]);continue;}
          int x=0;for(int k:I)x=6*x+to.f[k][t[to.p[k]]];
          no[b-1].set(x);
       }
    }
    string print(const Tables&v){
       Par h=inverse(to);
       string s=l;
       for(auto &x:v){
          auto q=h.act(x);for(auto &p:q)for(auto t:p)s+=char(48+t);
       }
       for(int i=0;i<720;i+=4){
           int k=0;for(int j=0;j<3;j++)k=k*6+u[i+j]-48;assert(s[k]!=u[i+3]);
       }
       for(int dir:{1,6,36})for(int i=0;i<216;i++)if(!(i/dir%6)){
           int m=0;for(int j:J)m|=1<<(s[i+j*dir]-48);assert(m==63);
       }
       return s;
    }
};
int main(int argc,char**argv){
   assert(argc==7);prep();classes();
   int a=atoi(argv[3]),lo=atoi(argv[4]),hi=atoi(argv[5]);Index c;c.init(argv[1],a);
   Query q;
   ifstream input(argv[2]);ofstream out(argv[6]);assert(input&&out);
   int split=0,peak=0,success=0;
   while(input>>q.n>>q.type>>q.l>>q.u)if(q.type==a){
      if(hi>0&&split>=hi)break;
      if(split++<lo)continue;
      q.prepare();int k=0;
      c.solve(q.no,[&](const Tables&v){out<<q.n<<" "<<q.print(v)<<"\n";k++;});
      out<<q.n<<" # "<<k<<"\n";
      peak=max(k,peak);success+=k>0;
      if(split<=lo+3||split%50==0){
         out.flush();assert(out);
         cout<<"prefix "<<split<<" tasks "<<c.requests<<" hit "<<success<<" K "<<c.matches<<" peak "<<peak<<" scans "<<c.scans<<" time "<<seconds()<<endl;
      }
   }
   out.close();assert(out);
   cout<<"done "<<a<<" "<<split<<" tasks "<<c.requests<<" hit "<<success<<" K "<<c.matches<<" peak "<<peak<<" scans "<<c.scans<<" time "<<seconds()<<endl;
}
