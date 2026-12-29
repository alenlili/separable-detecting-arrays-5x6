#include "windows.h"
#include "output.h"

template<int q,int d> struct Twin {
    using G=Lines<q,d>;
    int image[G::volume];
    void init(array<int,d> pi,const typename Boundary<q>::Perm &s){
        for(int u=0;u<G::volume;u++){
            auto w=G::decode(u);int h=0;
            for(int i:pi)h=h*q+s[w[i]]-1;
            image[u]=h;
        }
        for(int u=0;u<G::volume;u++)assert(image[image[u]]==u);
    }
    template<class F>bool dfs(G&g,int k,int left,F&emit,int lo=0,int hi=0,int near=-1){
        g.nodes++;
        if(!left)return emit(g.path,k);
        if(!k){
            int n=0;
            for(int i=0;i<G::size;i++)if(g.now[i]){
                n++;
                if(__builtin_popcount(g.now[i])==1)g.forced[hi++]=i;
            }
            if(n!=left*d)return false;
        }
        while(lo<G::size&&!g.now[lo])lo++;
        while(hi&&!g.now[g.forced[hi-1]])hi--;
        int h=hi?g.forced[--hi]:near,best=q+1;
        if(h<0)for(int j=lo;j<G::size;j++)if(g.now[j]){
            int n=__builtin_popcount(g.now[j]);
            if(n<best){best=n;h=j;if(n<=2)break;}
        }
        assert(h>=0&&g.now[h]);
        for(unsigned m=g.now[h];m;m&=m-1){
            int u=g.inv[h][__builtin_ctz(m)],v=image[u],old=g.top,n=k,nh=hi,pair;
            g.path[n++]=u;
            bool ok=g.select(u,nh,pair);
            if(ok&&u!=v){
                auto &s=g.rows[v];
                ok=bool(g.now[s.id[0]]&s.bit[0]);
                if(ok){g.path[n++]=v;ok=g.select(v,nh,pair);}
            }
            bool done=ok&&dfs(g,n,left-(n-k),emit,lo,nh,pair);
            g.undo(old);
            if(done)return true;
        }
        return false;
    }
};

template<int q> struct Mirror {
    using U=Boundary<q>;
    using T=typename U::Triangle;
    using Pair=typename U::Pair;
    using Perm=typename U::Perm;
    U u;
    Windows<q> cycles;
    Perm sigma;
    vector<Perm> central;
    vector<pair<Perm,int>> stab;
    Twin<q,3> ga,gb;
    Twin<q,4> gy;
    int mode,begin,end,idx=0;
    ofstream slices;
    string output;
    LL total=0,scanned=0,ys=0,full=0,reps=0;
    static Perm mul(const Perm&x,const Perm&y){
        Perm out;
        for(int i=0;i<=q;i++)out[i]=x[y[i]];
        return out;
    }
    bool canonical(Pair a){
        Pair b=a;
        stab.clear();
        for(int c=0;c<4;c++){
            for(const auto&s:central){
                Pair t=U::relabel(b,s);
                if(t<a)return false;
                if(t==a)stab.emplace_back(s,c);
            }
            b=U::turn(b);
        }
        return true;
    }
    using State=array<T,2>;
    int weight(const State&k,int n){
        int equal=0;
        for(auto &g:stab){
            auto h=k;
            for(int j=0;j<2;j++){
                T t{};
                for(int i=0;i<n;i++){
                    int side=j^(g.second&1);
                    auto p=U::L::decode(h[side][i]);
                    for(int w=0;w<g.second;w++){
                        if(side)p={p[1],p[0],p[2]};
                        else p={p[1],p[2],p[0]};
                        side^=1;
                    }
                    int z=0;
                    for(int x:p)z=z*q+g.first[x]-1;
                    t[i]=z;
                }
                sort(t.begin(),t.begin()+n);
                if(t<k[j])return 0;
                if(t>k[j])break;
                if(j==1)equal++;
            }
        }
        assert(equal&&!(stab.size()%equal));
        return stab.size()/equal;
    }
    template<class D> vector<T> list(Pair a,bool second,D &g){
        int n=U::count3(a[0][0]);
        u.start(a,second);
        vector<T> v;
        auto emit=[&](uint16_t*p,int d){
            assert(d==n);
            T w{};copy_n(p,n,w.begin());sort(w.begin(),w.begin()+n);v.push_back(w);
            return false;
        };
        g.dfs(u.grid,0,n,emit);
        return v;
    }
    void test(const Pair&v,const T&a,const T&r){
        int b=v[0][0];
        u.startSingle(b,a,r);
        auto emitY=[&](uint16_t*p,int n){
            ys++;
            auto partial=cycles.repeat(v,a,r,p,n);
            if(slices.is_open())cycles.save(partial,slices);
            if(mode==1)for(auto w:partial){
                typename Windows<q>::W z;
                for(int i=0;i<5;i++)z[i]=sigma[w[(5-i)%5]];
                assert(partial.count(z));
            }
            auto emit=[&](int*t,int d){
                auto rows=cycles.check(partial,t,d);
                full++;
                cout<<"solution "<<idx<<" "<<full<<endl;
                if(q==6||!output.empty())save_table(output.empty()?"":output+"_"+to_string(idx)+"_"+to_string(full)+".csv",rows);
                return false;
            };
            cycles.solve(p,n,emit);return false;
        };
        if(mode==1)gy.dfs(u.single,0,U::count4(b),emitY);
        else u.single.dfs(0,U::count4(b),emitY);
    }
    void process(Pair v){
        auto a=list(v,false,ga),r=list(v,true,gb);
        LL prod=LL(a.size())*r.size();
        total+=prod;
        if(begin<=idx&&idx<end){
            LL old=ys,vis=u.single.nodes;
            LL weights=0,before=reps;
            if(mode)for(auto &x:a)for(auto &y:r){
                int t=weight({x,y},U::count3(v[0][0]));
                weights+=t;
                if(!t)continue;
                reps++;
                if(mode>0){test(v,x,y);scanned++;}
            }
            assert(!mode||weights==prod);
            cout<<"case "<<idx<<" "<<U::fmt(sigma)<<" "<<U::fmt(v[0])<<" "<<U::fmt(v[1])
                <<" "<<stab.size()<<" "<<a.size()<<" "<<r.size()<<" "<<prod<<" "<<ys-old<<" "<<u.single.nodes-vis<<" reps "<<reps-before<<endl;
        }
        idx++;
    }
    void run(int m){
        assert(m>=0&&m<=(q-1)/2);
        sigma=U::identity();
        for(int i=0;i<m;i++)swap(sigma[q-1-2*i],sigma[q-2-2*i]);
        central.clear();
        auto s=U::identity();
        do{if(mul(s,sigma)==mul(sigma,s))central.push_back(s);}
        while(next_permutation(s.begin()+1,s.end()-1));
        ga.init({2,1,0},sigma);gb.init({0,2,1},sigma);gy.init({3,2,1,0},sigma);
        for(int c:{0,1,q}){
            if(sigma[c]!=c)continue;
            auto all=U::permutations(c);vector<Perm> ps;
            for(auto &p:all)if(mul(sigma,p)==mul(U::inverse(p),sigma))ps.push_back(p);
            LL start=total;
            for(auto p:ps)for(auto r:ps)if(canonical({p,r}))process({p,r});
            cout<<"sub "<<m<<" b "<<c<<" end "<<idx<<" pairs "<<total-start<<" nodes "<<u.grid.nodes<<endl;
        }
        cout<<"all "<<m<<" "<<idx<<" "<<total<<" checked "<<scanned<<" slices "<<ys
            <<" full "<<full<<" nodes "<<u.single.nodes<<" last "<<cycles.visits<<" reps "<<reps<<endl;
    }
};
template<int q> void mainq(int argc,char**argv){
    static Mirror<q> t;
    t.mode=atoi(argv[3]);t.begin=atoi(argv[4]);t.end=atoi(argv[5]);
    if(argc>=7&&string(argv[6])!="-")fresh_file(t.slices,argv[6]);
    if(argc==9){assert(string(argv[7])=="--out"&&argv[8][0]);t.output=argv[8];}
    t.run(atoi(argv[2]));
    if(t.slices.is_open())t.slices.close();
}
int main(int argc,char**argv){
    assert(argc==6||argc==7||argc==9);
    if(atoi(argv[1])==5)mainq<5>(argc,argv);else mainq<6>(argc,argv);
}
