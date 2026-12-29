#include "windows.h"
#include "output.h"
#include <random>
#include <sstream>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
double seconds(){
    FILETIME c,e,k,u;
    if(!GetProcessTimes(GetCurrentProcess(),&c,&e,&k,&u))abort();
    return 1e-7*(double(k.dwLowDateTime)+u.dwLowDateTime+4294967296.*(k.dwHighDateTime+u.dwHighDateTime));
}
#else
double seconds(){return clock()/double(CLOCKS_PER_SEC);}
#endif

// A is fixed. Cover a line missing the second or third coordinate
// either with a Y point or with the same B point in both projections.
template<int q> struct Joint {
    using U=Boundary<q>;
    using G=typename U::L;
    using R=typename U::Four;
    using Pair=typename U::Pair;
    using Tri=typename U::Triangle;
    using E=uint16_t;
    static constexpr int cols=R::size+G::size,points=R::volume+G::volume;
    struct Row{E id[5];Byte bit[5],n=0;};
    Row rows[points];
    E index[cols][q+1],gone[points],single[cols];
    Byte cur[cols];
    int top;
    E y[R::per];
    Tri bset;
    LL nodes=0,limit=0;
    int binfirst=0;
    void add(int id,int c,int j){
        auto &r=rows[id];int i=r.n++;
        r.id[i]=c;r.bit[i]=1<<j;index[c][j]=id;
    }
    Joint(){
        for(int id=0;id<R::volume;id++){
            auto x=R::decode(id);
            if(count(x.begin(),x.end(),q)>1)continue;
            for(int i=0;i<4;i++)add(id,R::col(i,x),x[i]-1);
        }
        for(int h=0;h<G::volume;h++){
            auto x=G::decode(h);
            if(count(x.begin(),x.end(),q)>1)continue;
            int id=h+R::volume;
            add(id,R::per+h,q);
            add(id,2*R::per+(h%(q*q))*q+h/(q*q),q);
            for(int i=0;i<3;i++)add(id,R::size+G::col(i,x),x[i]-1);
        }
    }
    bool select(int id,int &h,int &next){
        auto &r=rows[id];next=-1;
        gone[top++]=id;
        for(int i=0;i<r.n;i++)cur[r.id[i]]^=r.bit[i];
        for(int j=0;j<r.n;j++){
            int c=r.id[j];
            for(unsigned m=cur[c];m;m&=m-1){
                int v=index[c][__builtin_ctz(m)];
                auto &s=rows[v];
                gone[top++]=v;
                for(int i=0;i<s.n;i++){
                    int k=s.id[i];unsigned a=cur[k]^=s.bit[i];
                    // Y(x,x,x,x) and B(x,x,x) share BOTH middle lines.
                    // A newly empty line covered by r is not a conflict.
                    if(k==c||(r.n!=s.n&&(k==r.id[1]||k==r.id[r.n==5?0:2])))continue;
                    if(!a)return false;
                    if(!(a&(a-1)))single[h++]=k;
                    else if(__builtin_popcount(a)==2)next=k;
                }
            }
        }
        return true;
    }
    void undo(int mark){
        while(top>mark){
            auto &r=rows[gone[--top]];
            for(int i=0;i<r.n;i++)cur[r.id[i]]|=r.bit[i];
        }
    }
    template<class F> bool dfs(int left,int ny,int nb,int lo,int high,int recent,F &emit){
        if(limit&&nodes>=limit)return true;
        nodes++;
        if(!left)return emit(bset,y,ny,nb);
        while(lo<cols&&!cur[lo])lo++;
        while(high&&!cur[single[high-1]])high--;
        if(recent>=0&&!cur[recent])recent=-1;
        int k=high?single[--high]:recent;
        if(k<0){
            int best=q+2;
            if(binfirst)for(int i=R::size;i<cols;i++)if(cur[i]){
                int s=__builtin_popcount(cur[i]);
                if(s<best){k=i;best=s;if(best<=2)break;}
            }
            for(int i=lo;i<cols&&best>2;i++)if(cur[i]){
                int s=__builtin_popcount(cur[i]);
                if(s<best){k=i;best=s;}
            }
        }
        assert(k>=0&&cur[k]);
        for(unsigned m=cur[k];m;m&=m-1){
            int id=index[k][__builtin_ctz(m)],next,mark=top,h=high;
            bool isB=id>=R::volume;
            if(isB)bset[nb]=id-R::volume;
            else y[ny]=id;
            bool stop=select(id,h,next)&&dfs(left-1,ny+!isB,nb+isB,lo,h,next,emit);
            undo(mark);
            if(stop)return true;
        }
        return false;
    }
    template<class F> bool run(U &u,const Pair&v,const Tri&a,F &emit){
        int b=v[0][0],n=U::count3(b),t=U::count4(b);
        auto &s=u.single;
        s.init();
        for(int j=0;j<n;j++){
            s.forbid(a[j]);s.forbid(3*R::per+a[j]);
        }
        u.start(v,true);
        copy(s.now.begin(),s.now.end(),cur);
        copy(u.grid.now.begin(),u.grid.now.end(),cur+R::size);
        for(int h=0;h<G::volume;h++){
            auto &r=rows[h+R::volume];
            if(r.n&&(cur[r.id[2]]&r.bit[2])){
                for(int j=0;j<2;j++)cur[r.id[j]]|=r.bit[j];
            }
        }
        top=0;
        int m=0,high=0;
        for(int k=0;k<cols;k++)if(cur[k]){
            m++;if(__builtin_popcount(cur[k])==1)single[high++]=k;
        }
        if(m!=4*t+5*n)return false;
        return dfs(n+t,0,0,0,high,-1,emit);
    }
};

template<int q> struct Test {
    using U=Boundary<q>;
    using Pair=typename U::Pair;
    using Tri=typename U::Triangle;
    U u;Windows<q> w;Joint<q> j;
    LL slices=0,full=0;
    void check(const Pair&v,const Tri&a,const Tri&r,uint16_t*p,int n,int z){
        int b=v[0][0];
        assert(z==U::count3(b)&&n==U::count4(b));
        auto partial=w.repeat(v,a,r,p,n);
        slices++;
        auto emit=[&](int*t,int d){
            auto rows=w.check(partial,t,d);
            full++;
            if(q==6)save_table("",rows);
            return false;
        };
        w.solve(p,n,emit);
    }
    void control(int b){
        auto list=u.representatives(b);
        slices=full=w.visits=j.nodes=0;
        int count=0;
        for(auto &e:list){
            auto &v=e.first;
            for(auto &a:u.squares(v,false)){
                count++;
                auto emit=[&](Tri &r,uint16_t*p,int n,int z){
                    check(v,a,r,p,n,z);return false;
                };
                bool cutoff=j.run(u,v,a,emit);assert(!cutoff);
            }
        }
        cout<<"b "<<b<<" reps "<<list.size()<<" first "<<count<<" slices "<<slices<<" full "<<full
            <<" nodes "<<j.nodes<<" last "<<w.visits<<" cpu "<<seconds()<<endl;
    }
    // Stratify by b. Within a stratum select representatives with
    // weight |A|*|B|, then fix one uniformly drawn A per batch.
    void sample(const char *name,int b,int batches,int each,LL cap){
        struct Info{int id;Pair v;int na,nr;LL end;};
        ifstream file(name);assert(file);
        vector<Info> vlist;
        string line;LL sum=0;
        while(getline(file,line)){
            istringstream in(line);
            string tag,x,z;int k;
            in>>tag>>k;
            if(tag!="boundary"||k!=b)continue;
            Info e;
            in>>e.id>>x>>z>>e.na>>e.nr;
            assert(in&&e.id==int(vlist.size())&&x.size()==q+1&&z.size()==q+1);
            for(int i=0;i<=q;i++){e.v[0][i]=x[i]-'0';e.v[1][i]=z[i]-'0';}
            e.end=sum+=LL(e.na)*e.nr;
            vlist.push_back(e);
        }
        assert(sum==(b==0?28809853744LL:b==1?155448094720LL:32274888704LL));
        mt19937_64 rng(51809+b);
        auto draw=[&](uint64_t m){
            uint64_t r;
            do{r=rng();}while(r<(-m)%m);
            return r%m;
        };
        double pair_time=0,joint_time=0;
        LL total=0;int stops=0;
        slices=full=w.visits=u.single.nodes=0;
        for(int i=0;i<batches;i++){
            LL x=draw(sum);int k=0;while(x>=vlist[k].end)k++;
            auto &e=vlist[k];auto &v=e.v;
            auto aa=u.squares(v,false),rr=u.squares(v,true);
            assert(int(aa.size())==e.na&&int(rr.size())==e.nr);
            int ia=draw(e.na);auto &a=aa[ia];
            double t=seconds();LL n0=u.single.nodes;
            for(int l=0;l<each;l++){
                auto &r=rr[draw(e.nr)];
                u.startSingle(b,a,r);
                auto emit=[&](uint16_t*p,int n){
                    check(v,a,r,p,n,U::count3(b));return false;
                };
                u.single.dfs(0,U::count4(b),emit);
            }
            pair_time+=seconds()-t;
            j.nodes=0;j.limit=cap;
            auto emit=[&](Tri &r,uint16_t*p,int n,int z){
                check(v,a,r,p,n,z);return false;
            };
            t=seconds();
            bool stop=cap&&j.run(u,v,a,emit);
            joint_time+=seconds()-t;total+=j.nodes;stops+=stop;
            cout<<"trial "<<b<<" "<<k<<" "<<ia<<" "<<e.nr<<" "<<u.single.nodes-n0<<" "<<j.nodes<<" "<<stop<<endl;
        }
        cout<<"b "<<b<<" batches "<<batches<<" each "<<each<<" pairs "<<LL(batches)*each
            <<" nodes "<<u.single.nodes<<" joint "<<total<<" stops "<<stops<<" slices "<<slices<<" full "<<full
            <<" pair_cpu "<<pair_time<<" joint_cpu "<<joint_time<<" cpu "<<seconds()<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==2||argc==6||argc==7);
    if(atoi(argv[1])==5){
        assert(argc==2);Test<5> t;for(int b:{0,1,5})t.control(b);
    }else{
        assert(atoi(argv[1])==6&&argc>=6);
        int n=atoi(argv[3]),m=atoi(argv[4]);LL cap=atoll(argv[5]);
        assert(n>=1&&m>=1&&cap>=0);
        Test<6> t;t.j.binfirst=argc==7?atoi(argv[6]):0;
        for(int b:{0,1,6})t.sample(argv[2],b,n,m,cap);
    }
}
