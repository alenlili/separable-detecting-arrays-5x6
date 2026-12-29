#include "kheader.h"
#include <numeric>
#include <sstream>
namespace CatalogK {
int findgroup(const vector<Par>&G,const Par&p){
    for(int i=0;i<int(G.size());i++)if(G[i].p==p.p&&G[i].f[0]==p.f[0]&&G[i].f[1]==p.f[1]&&G[i].f[2]==p.f[2])return i;
    assert(false);return -1;
}
U pcode(const Par&p){
    U h=0;
    for(int i:I)h=(h*3+p.p[i])*720+look(p.f[i]);
    return h;
}
struct Bucket{
    int start;
    vector<int> stabilizer;
    vector<Four> fill;
};
struct Element{int orbit;int g;};
struct Mask216{U w[4];
  void set(int v){assert(0<=v&&v<216);w[v>>6]|=U(1)<<(v%64);}
  bool has(int v)const{return w[v>>6]>>(v%64)&1;}
  bool free(const Mask216&o)const{return !(w[0]&o.w[0]||w[1]&o.w[1]||w[2]&o.w[2]||w[3]&o.w[3]);}
};
using Bans=array<Mask216,5>;
using Tables=array<Sq,5>;
struct Index{
    int type,ng,identity;
    vector<Par> G;
    vector<int> inv;
    vector<vector<int>> mul;
    void group(int a){
       type=a;G=aut.at(a);ng=G.size();inv.resize(ng);mul.assign(ng,vector<int>(ng));
       unordered_map<U,int> names;
       for(int g=0;g<ng;g++){
          assert(names.emplace(pcode(G[g]),g).second);
          assert(G[g].act(reps[a])==reps[a]);
       }
       Par p;p.p=I;p.f[0]=p.f[1]=p.f[2]=J;
       identity=names.at(pcode(p));
       for(int i=0;i<ng;i++){
          inv[i]=names.at(pcode(inverse(G[i])));
          for(int j=0;j<ng;j++)mul[i][j]=names.at(pcode(compose(G[i],G[j])));
       }
    }
    static constexpr int HSize=1<<22;
    vector<int> hash;
    vector<U> key;
    vector<Element> data;
    vector<Bucket> bags;
    vector<int> project;
    int& slot(U k){
       U u=(k*0xd6e8feb86659fd93ULL)>>(64-22);
       while(hash[u]!=-1&&key[hash[u]]!=k)u=(u+1)&(HSize-1);
       return hash[u];
    }
    int add(const Sq&w){
       U k=packKey(w);
       int place=slot(k);
       if(place!=-1)return place;
       int c=bags.size();bags.emplace_back();auto &b=bags.back();
       b.start=project.size();
       for(int g=0;g<ng;g++){
          auto t=packKey(G[g].act(w));
          int &s=slot(t);
          if(s==-1){
             s=key.size();assert(s<HSize*8/10);key.push_back(t);data.push_back({c,g});
          }else assert(data[s].orbit==c);
          project.push_back(s);
          if(t==k)b.stabilizer.push_back(g);
       }
       assert(!b.stabilizer.empty());return slot(k);
    }
    inline int action(int g,int id)const{
       auto e=data[id];
       return project[bags[e.orbit].start+mul[g][e.g]];
    }
    void stack(Five x){
       for(int j=0;j<5;j++){
          auto &e=data[x[j]];
          auto &b=bags[e.orbit];
          for(int s:b.stabilizer){
             int g=mul[s][inv[e.g]];Four a;
             assert(action(g,x[j])==project[b.start+identity]);
             for(int k=0;k<4;k++)a[k]=action(g,x[k+(k>=j)]);
             sort(a.begin(),a.end());b.fill.push_back(a);
          }
       }
    }
    vector<vector<U>> kill;
    vector<unsigned char> choice;
    int words;
    void init(const char*path,int a){
       group(a);hash.assign(HSize,-1);data.reserve(1520000);key.reserve(1520000);
       bags.reserve(1+2400000/ng);project.reserve(1800000);
       LL used=0;
       stream(path,[&](int n,int r,int t,int kind,const Sides&w,const Par&h,const Par&to){
          if(a!=kind)return;
          auto d=compose(to,h);
          Five ix;
          int l=0;
          for(int j:J)if(j!=t)ix[l++]=add(d.act(w[j]));
          stack(ix);
          used++;
       });
       vector<int>().swap(hash);
       int peak=0;LL tot=0,labels=0;
       for(auto &b:bags){
          auto &v=b.fill;
          sort(v.begin(),v.end());
          v.erase(unique(v.begin(),v.end()),v.end());
          v.shrink_to_fit();tot+=v.size();peak=max(peak,int(v.size()));
          labels+=LL(v.size())*(ng/b.stabilizer.size());
       }
       LL common[]={23747748,19995124,10459044,3383866,118160694,47609724,24874261,12001114,9046312,4283186,2717625,7008174};
       assert(labels==common[a]*5);
       cout<<"type "<<a<<" classes "<<used<<" bags "<<bags.size()<<" squares "<<key.size()<<" maps "<<project.size()<<" records "<<tot<<" peak "<<peak<<" completions "<<labels/5<<" time "<<seconds()<<endl;
       words=(key.size()+63)/64;
       kill.assign(216,vector<U>(words));
       choice.assign(key.size(),0);
       for(size_t k=0;k<key.size();k++){
          auto s=expandKey(key[k]);
          for(int i:J)for(int j:J)kill[i*36+j*6+s[i][j]][k>>6]|=U(1)<<(k&63);
       }
    }
    vector<int> ids[5];LL burden[5];
    vector<U> mask;
    void access(const Bans&no){
       mask.resize(words);
       for(int v=0;v<5;v++){
          int bit=1<<v;
          for(auto id:ids[v])choice[id]^=bit;
          ids[v].clear();burden[v]=0;
          fill(mask.begin(),mask.end(),0);
          for(int x=0;x<216;x++)if(no[v].has(x)){
              const auto &z=kill[x];
              for(int t=0;t<words;t++)mask[t]|=z[t];
          }
          if(key.size()%64)mask[words-1]|=~U(0)<<(key.size()%64);
          for(int t=0;t<words;t++)for(U w=~mask[t];w;w&=w-1){
             int id=t*64+__builtin_ctzll(w);
             choice[id]|=bit;ids[v].push_back(id);
             burden[v]+=bags[data[id].orbit].fill.size();
          }
       }
    }
    int allowed[4],current[5],fids[4];
    LL requests=0,scans=0,matches=0;
    template<class Emit>void follow(int i,int free,Emit&emit){
       if(i==4){
          Tables ans;
          for(int v=0;v<5;v++)ans[v]=expandKey(key[current[v]]);
          matches++;
          emit(ans);
          return;
       }
       for(int s=allowed[i]&free;s;s&=s-1){
          int j=__builtin_ctz(s);current[j]=fids[i];
          follow(i+1,free^(1<<j),emit);
       }
    }
    template<class Emit>void solve(const Bans&no,Emit emit,int force=-1){
       access(no);int v=force<0?min_element(burden,burden+5)-burden:force;
       requests++;
       for(int id:ids[v]){
          auto e=data[id];current[v]=id;
          auto &list=bags[e.orbit].fill;
          scans+=list.size();int unused=31^(1<<v);
          for(auto &entry:list){
             int u=0,n=0;
             for(;n<4;n++){
                int y=fids[n]=action(e.g,entry[n]);
                int a=allowed[n]=choice[y]&unused;
                if(!a)break;u|=a;
             }
             if(n==4&&u==unused)follow(0,unused,emit);
          }
       }
    }
};
}
