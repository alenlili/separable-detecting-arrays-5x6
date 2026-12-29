#include "windows.h"
#include "output.h"
template<int q> struct Test {
    using U=Boundary<q>;
    using T=typename U::Triangle;
    using Pair=typename U::Pair;
    using Perm=typename U::Perm;
    using W=Windows<q>;
    using A=array<int,3>;
    using State=array<T,2>;
    const A first{0,1,2};
    W cycles;
    U u,verifier;
    int b,num;
    Pair v;
    vector<Perm> group;
    T permute(const T&a,A pi,const Perm&s=U::identity()){
        T z{};
        for(int i=0;i<num;i++){
            auto x=U::L::decode(a[i]);
            int h=0;
            for(int j:pi)h=q*h+s[x[j]]-1;
            z[i]=h;
        }
        sort(z.begin(),z.begin()+num);return z;
    }
    State turn(const State&k){
        // Multiplication of positions by 2 on Z/5Z.
        return {permute(k[1],{1,0,2}),permute(k[0],{1,2,0})};
    }
    LL canon(const State&k){
        State h=k;
        int stabilizer=0;
        for(int j=0;j<4;j++){
            for(auto &s:group){
                T a=permute(h[0],first,s);
                if(a<k[0])return 0;
                if(a!=k[0])continue;
                T t=permute(h[1],first,s);
                if(t<k[1])return 0;
                if(t==k[1])stabilizer++;
            }
            h=turn(h);
        }
        assert(h==k&&stabilizer&&!(4*group.size()%stabilizer));
        return 4*group.size()/stabilizer;
    }
    void check(const State&k){
        for(int j=0;j<2;j++){
            verifier.start(v,j);
            for(int i=0;i<num;i++){
                auto &r=verifier.grid.rows[k[j][i]];
                for(int t=0;t<3;t++)assert(verifier.grid.now[r.id[t]]&r.bit[t]);
                for(int t=0;t<3;t++)verifier.grid.now[r.id[t]]=0;
            }
            for(auto m:verifier.grid.now)assert(!m);
        }
    }
    LL countA=0,raw=0,trials=0,ys=0,all=0,weight=0;
    int mode=0,match=0,serial=0;
    string prefix;
    ofstream slices;
    void stage(const State&k){
        trials++;check(k);
        if(!mode)return;
        u.startSingle(b,k[0],k[1]);
        auto emitY=[&](uint16_t*p,int n){
            ys++;
            auto partial=cycles.repeat(v,k[0],k[1],p,n);
            if(slices.is_open())cycles.save(partial,slices);
            auto emit=[&](int*t,int d){
                auto rows=cycles.check(partial,t,d);
                auto s=U::identity();
                if(q==5)do{
                    bool model=true;
                    for(auto &w:rows){
                        int tot=0,m=0;
                        for(int i=0;i<5;i++){tot+=s[w[i]];m+=i*s[w[i]];}
                        if(tot%q||!(m%q)){model=false;break;}
                    }
                    if(model){match++;break;}
                }while(next_permutation(s.begin()+1,s.end()-1));
                all++;
                if(q==6||!prefix.empty()){
                    string dest=prefix.empty()?"":prefix+"_"+to_string(q)+"_"+to_string(++serial)+".csv";
                    save_table(dest,rows);
                    cout<<"solution "<<dest<<endl;
                }
                return false;
            };
            cycles.solve(p,n,emit);
            return false;
        };
        u.single.dfs(0,U::count4(b),emitY);
    }
    void process(const Perm &p){
        b=p[0];num=U::count3(b);v={p,p};
        group.clear();
        auto s=U::identity();
        do{
            auto y=U::relabel(v,s);
            if(y<v)return;
            if(y==v)group.push_back(s);
        }while(next_permutation(s.begin()+1,s.end()-1));
        countA=raw=weight=trials=ys=all=match=0;
        u.single.nodes=0;cycles.visits=0;
        auto emitA=[&](uint16_t*x,int d){
            assert(d==num);countA++;
            T a{};
            copy_n(x,d,a.begin());sort(a.begin(),a.begin()+d);
            A pi=first;set<T> options;
            do{options.insert(permute(a,pi));}while(next_permutation(pi.begin(),pi.end()));
            raw+=options.size();
            for(auto &s:group)if(permute(a,first,s)<a)return false;
            for(auto &r:options){
                State k{a,r};
                LL mult=canon(k);
                if(mult){weight+=mult;stage(k);}
            }
            return false;
        };
        u.visit(v,false,emitA);
        assert(weight==raw);
        cout<<q<<" P "<<U::fmt(p)<<" group "<<group.size()<<" A "<<countA<<" pairs "<<raw<<" reps "<<trials
            <<" nodes "<<u.single.nodes<<" slices "<<ys<<" last "<<cycles.visits<<" full "<<all<<" model "<<match<<endl;
    }
    void run(int selected){
        if(!prefix.empty())fresh_file(slices,prefix+".dat");
        assert(prefix.empty()||slices.is_open());
        for(int c:{0,1,q})if(selected==-1||selected==c){
            for(auto &p:U::permutations(c))if(U::inverse(p)==p)process(p);
        }
        if(slices.is_open())slices.close();
    }
};
int main(int argc,char**argv){
    assert(argc>=4);int q=atoi(argv[1]),b=atoi(argv[2]),mode=atoi(argv[3]);
    string prefix=argc>4?argv[4]:"";
    if(q==5){static Test<5> t;t.mode=mode;t.prefix=prefix;t.run(b);}
    else{assert(q==6);static Test<6> t;t.mode=mode;t.prefix=prefix;t.run(b);}
}
