#include "windows.h"
#include "output.h"
// Test all identifications between four independently labelled columns
// of a known slice and the four nonzero positions of the cyclic group.
template<int q> struct Reframe {
    using Win=Windows<q>;
    using W=typename Win::W;
    using S=array<int,4>;
    using P=array<int,q>;
    using T=array<int,3>;
    using Grid=array<Byte,pw(q+1,4)>;
    static P id(){P s;iota(s.begin(),s.end(),0);return s;}
    static int index(S x){
        int t=0;for(int a:x)t=t*(q+1)+a;
        return t;
    }
    struct Plane {
        bool has[q][q][q]{};
        P miss[2],back[2];
        P colors,signature;
        vector<T> rows;
        void add(T x){
            int i=x[0],j=x[1],k=x[2];
            if(i<q&&j<q&&k<q){
                assert(!has[i][j][k]);
                has[i][j][k]=1;rows.push_back(x);
            }else if(i<q){
                int h=(j==q);
                miss[h][i]=x[h+1];back[h][x[h+1]]=i;
            }
        }
        void check(){
            assert(int(rows.size())==q*(q-1));
            for(int h=0;h<2;h++)for(int i=0;i<q;i++){
                assert(back[h][miss[h][i]]==i);
                for(auto x:rows)if(x[0]==i)assert(x[h+1]!=miss[h][i]);
            }
            // Identify the other two alphabets with the first by the
            // missing matchings. Each row, completed on the diagonal,
            // becomes a permutation, conjugated by a relabelling.
            for(int i=0;i<q;i++){
                P v=id();
                for(auto x:rows)if(x[0]==i)v[back[0][x[1]]]=back[1][x[2]];
                int code=0;
                for(int j=0;j<q;j++){
                    int t=j,len=0;
                    do{t=v[t];len++;assert(len<=q);}while(t!=j);
                    code+=len*len;
                }
                colors[i]=code;
            }
            signature=colors;
            sort(signature.begin(),signature.end());
        }
    };
    Win win;
    string output;
    LL files=0,tests=0,iso=0,ends=0,good=0,al=0,rf=0,more=0,full=0,passed=0;
    vector<S> data,slice;
    static S reorder(S x,S order){
        S t;for(int i=0;i<4;i++)t[i]=x[order[i]];return t;
    }
    void load(string record){
        assert(int(record.size())==4*q*q*(q-1));
        data.clear();
        for(int i=0;i<(int)record.size();i+=4){
            S x;
            for(int j=0;j<4;j++){x[j]=record[i+j]-'0';assert(x[j]>=0&&x[j]<q);}
            data.push_back(x);
        }
        for(int j=0;j<4;j++){
            array<int,pw(q,3)> seen{};
            for(auto x:data)if(!count(x.begin(),x.end(),q)){
                int k=0;for(int i=0;i<4;i++)if(i!=j)k=k*q+x[i];
                assert(!seen[k]++);
            }
            for(int k=0;k<pw(q,3);k++)if(!seen[k]){
                S x;int t=k;
                for(int i=3;i>=0;i--)if(i==j)x[i]=q;else{x[i]=t%q;t/=q;}
                data.push_back(x);
            }
        }
        assert(int(data.size())==q*q*(q+3));
        for(int j=0;j<4;j++){
            Grid projected{};
            for(auto x:data){x[j]=0;assert(!projected[index(x)]++);}
        }
    }
    void complete(const array<P,4>&labels){
        Grid seen{};
        vector<W> words;
        for(auto x:slice){
            for(int i=0;i<4;i++)if(x[i]!=q)x[i]=labels[i][x[i]];
            seen[index(x)]=1;words.push_back({0,x[0],x[1],x[2],x[3]});
        }
        for(auto w:words){
            for(int i=1;i<=4;i++){
                rotate(w.begin(),w.begin()+1,w.end());
                if(!w[0]&&!seen[index({w[1],w[2],w[3],w[4]})])return;
            }
        }
        good++;
        typename Win::Table partial;
        uint16_t y[pw(q,3)];int n=0;
        set<T> a,b;
        bool mirror=true;
        for(auto w:words){
            Win::add(partial,w);
            if(count(w.begin(),w.end(),0)==1){
                W t{w[1],w[2],w[3],w[4],0};y[n++]=Win::encode(t);
            }else{
                if(!seen[index({w[4],w[3],w[2],w[1]})])mirror=false;
                if(!w[1])a.insert({w[2],w[3],w[4]});
                if(!w[2])b.insert({w[1],w[3],w[4]});
            }
        }
        set<S> used;
        for(auto w:partial)assert(used.insert({w[0],w[1],w[2],w[3]}).second);
        assert(int(used.size())==(q+4)*q*q*q-Win::allowed+n);
        assert(a.size()==b.size()&&int(a.size())==q*q+2*q);
        T order{0,1,2};
        bool aligns=false;
        do{
            bool same=true;
            for(auto x:a)if(!b.count({x[order[0]],x[order[1]],x[order[2]]})){same=false;break;}
            if(same){aligns=true;break;}
        }while(next_permutation(order.begin(),order.end()));
        rf+=mirror;al+=aligns;more+=!mirror&&!aligns;
        auto emit=[&](int*p,int d){
            auto rows=win.check(partial,p,d);
            full++;
            if(q==6||!output.empty())save_table(output.empty()?"":output+"_"+to_string(full)+".csv",rows);
            return false;
        };
        win.solve(y,n,emit);
    }
    void transport(const Plane&l,const Plane&r,int first,int last){
        if(l.signature!=r.signature)return;
        P p=id(),s=id();
        swap(s[0],s[first]);
        do{
            tests++;
            bool ok=true;
            for(int i=0;i<q;i++)if(l.colors[i]!=r.colors[p[i]]){ok=false;break;}
            if(!ok)continue;
            P t,z;
            for(int i=0;i<q;i++){
                t[i]=r.miss[0][p[l.back[0][i]]];
                z[i]=r.miss[1][p[l.back[1][i]]];
            }
            for(auto x:l.rows)if(!r.has[p[x[0]]][t[x[1]]][z[x[2]]]){ok=false;break;}
            if(!ok)continue;
            iso++;
            if(p[t[z[last]]]!=first)continue;
            ends++;
            array<P,4> f;f[0]=s;
            for(int i=0;i<q;i++)f[1][i]=f[0][p[i]];
            for(int i=0;i<q;i++)f[2][i]=f[1][t[i]];
            for(int i=0;i<q;i++)f[3][i]=f[2][z[i]];
            complete(f);
        }while(next_permutation(p.begin(),p.end()));
    }
    // The twisted catalogue stores the missing Latin square and the
    // first four layers. The final two layers follow by rotating ABC.
    void twist(const array<string,5>&parts){
        assert(q==6);
        string record;record.reserve(720);
        Grid present{};
        for(int j=0;j<5;j++){
            assert(parts[j].size()==36);
            for(int k=0;k<36;k++){
                int z=parts[j][k]-'0';assert(z>=0&&z<=6);
                if(z==6){assert(j);continue;}
                S w{j-1,k/6,k%6,z};
                if(j)for(int t=0;t<(j==4?3:1);t++){
                    assert(!present[index(w)]++);
                    for(int x:w)record+=char('0'+x);
                    w={w[0]+1,w[2],w[3],w[1]};
                }
            }
        }
        run(record,true);
        // These checks use the row set after rebuilding all gaps.
        for(auto w:data){
            if(w[0]==6)assert(parts[0][6*w[1]+w[2]]==char('0'+w[3]));
            if(count(w.begin(),w.end(),6))continue;
            int j=w[0];
            S t{j<3?j:3+(j+1)%3,w[2],w[3],w[1]};
            assert(present[index(t)]);
        }
    }
    void run(string record,bool three=false){
        files++;
        load(record);
        S order{0,1,2,3};
        LL old=good;
        do{
            if(three&&order[1]!=1)continue;
            Plane l[q]{},r[q]{};
            slice.clear();
            for(auto z:data){
                auto x=reorder(z,order);slice.push_back(x);
                if(x[0]<q)l[x[0]].add({x[1],x[2],x[3]});
                if(x[3]<q)r[x[3]].add({x[0],x[1],x[2]});
            }
            for(int i=0;i<q;i++){l[i].check();r[i].check();}
            for(int i=0;i<q;i++)for(int j=0;j<q;j++)transport(l[i],r[j],i,j);
        }while(next_permutation(order.begin()+1,order.end()));
        passed+=(good>old);
    }
    void report(){
        cout<<"records "<<files<<" tests "<<tests<<" iso "<<iso<<" ends "<<ends
            <<" pass "<<good<<" aligned "<<al<<" reversed "<<rf<<" other "<<more
            <<" last "<<win.visits<<" full "<<full<<" active_records "<<passed<<endl;
    }
};
template<int q>void run(int argc,char**argv){
    static Reframe<q> r;
    bool twist=false;
    int start=2;
    if(string(argv[2])=="--out"){
        assert(argc>=5&&argv[3][0]);r.output=argv[3];start=4;
    }
    for(int i=start;i<argc;i++){
        if(string(argv[i])=="--twist"){twist=true;continue;}
        ifstream f(argv[i]);assert(f);
        if(twist){
            array<string,5> parts;LL before=r.files;
            while(f>>parts[0]){
                for(int j=1;j<5;j++)assert(f>>parts[j]);
                r.twist(parts);
            }
            assert(r.files-before==166197);
        }else{
            string s;while(f>>s)r.run(s);
        }
        assert(f.eof());r.report();
    }
}
int main(int argc,char**argv){
    assert(argc>=3&&(atoi(argv[1])==5||atoi(argv[1])==6));
    if(atoi(argv[1])==5)run<5>(argc,argv);else run<6>(argc,argv);
}
