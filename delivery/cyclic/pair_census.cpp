#include "levels.h"
// Exact size of the unrestricted prefix through the two zero-pair planes.
template<int q> struct Census {
    using B=Boundary<q>;
    using Grid=typename B::L;
    using Perm=typename B::Perm;
    using Pair=typename B::Pair;
    using X=array<int,3>;
    B u,check;
    vector<Perm> names;
    map<int,LL> table;
    int b,image[Grid::volume];
    LL audit=0;
    static Perm mul(Perm p,Perm r){
        Perm z;
        for(int i=0;i<=q;i++)z[i]=p[r[i]];
        return z;
    }
    int signature(const Pair&v,bool split){
        Perm edge[3][3];
        for(int i=0;i<3;i++){
            auto z=B::map2(v,i,split);
            z[0]=0;z[b]=b;
            int x=i==0?1:0,y=i==2?1:2;
            edge[x][y]=z;edge[y][x]=B::inverse(z);
        }
        X axes{0,1,2};
        int best=1000000000;
        do{
            int x=axes[0],y=axes[1],z=axes[2];
            Perm h=mul(edge[z][x],mul(edge[y][z],edge[x][y]));
            int a=edge[y][x][q],c=edge[z][x][q];
            for(auto &s:names){
                Perm r;
                for(int i=1;i<=q;i++)r[s[i]]=s[h[i]];
                int k=s[a]*(q+1)+s[c];
                for(int i=1;i<=q;i++)k=k*(q+1)+r[i];
                best=min(best,k);
            }
        }while(next_permutation(axes.begin(),axes.end()));
        return best;
    }
    LL count(const Pair&v,bool split){
        int k=signature(v,split);
        auto it=table.find(k);
        if(it!=table.end())return it->second;
        LL n=0;
        auto add=[&](uint16_t*,int){n++;return false;};
        u.visit(v,split,add);
        table[k]=n;
        return n;
    }
    LL fixedDfs(int remaining,int lo=0,int hi=0,int nn=-1){
        auto &g=u.grid;
        g.nodes++;
        if(!remaining)return 1;
        while(lo<Grid::size&&!g.now[lo])lo++;
        while(hi&&!g.now[g.forced[hi-1]])hi--;
        int best=q+1,k=hi?g.forced[--hi]:nn;
        if(k<0)for(int i=lo;i<Grid::size;i++)if(g.now[i]){
            int n=__builtin_popcount(g.now[i]);
            if(n<best){k=i;best=n;if(n<=2)break;}
        }
        assert(k>=0);
        LL total=0;
        for(unsigned m=g.now[k];m;m&=m-1){
            int tag=g.top,high=hi,first=g.inv[k][__builtin_ctz(m)],w=first,n=remaining,next=-1;
            bool ok=true;
            do{
                auto &r=g.rows[w];
                if(!(g.now[r.id[0]]&r.bit[0])||!g.select(w,high,next)){ok=false;break;}
                n--;w=image[w];
            }while(w!=first);
            if(ok)total+=fixedDfs(n,lo,high,next);
            g.undo(tag);
        }
        return total;
    }
    LL fixed(const Pair&v,bool split,const Perm&s,bool flip,bool compare){
        bool plain=!flip&&s==B::identity();
        LL result=0;
        if(!plain||compare)for(int id=0;id<Grid::volume;id++){
            auto x=Grid::decode(id);
            if(flip)swap(x[2],x[split?1:0]);
            int h=0;for(int j:x)h=q*h+s[j]-1;
            image[id]=h;
        }
        if(plain)result=count(v,split);
        else{
            u.start(v,split);
            int n=0;for(auto m:u.grid.now)n+=!!m;
            assert(n==3*B::count3(b));
            result=fixedDfs(B::count3(b));
        }
        if(compare){
            LL direct=0;
            auto add=[&](uint16_t*p,int n){
                bool selected[Grid::volume]={};
                for(int i=0;i<n;i++)selected[p[i]]=true;
                for(int i=0;i<n;i++)if(!selected[image[p[i]]])return false;
                direct++;return false;
            };
            check.visit(v,split,add);
            assert(direct==result);audit++;
        }
        return result;
    }
    void run(int choice){
        b=choice;
        names.clear();table.clear();
        auto s=B::identity();
        do{if(s[b]==b)names.push_back(s);}while(next_permutation(s.begin()+1,s.end()-1));
        auto reps=B::representatives(b);
        LL minimal=0,weighted=0,unfold=0,single=0,peak=0;
        int id=0;
        for(auto &item:reps){
            auto &v=item.first;
            auto t=v;
            LL a=count(v,false),c=count(v,true);
            single+=a+c;
            unfold+=a*c;weighted+=a*c*item.second;
            LL f=0,n=0;
            for(int k=0;k<4;k++){
                for(auto &p:names)if(B::relabel(t,p)==v){
                    bool compare=q==5||(k==0&&p==B::identity()&&id%113==0);
                    if(k%2)f+=fixed(v,false,mul(p,p),true,compare);
                    else f+=fixed(v,false,p,k==2,compare)*fixed(v,true,p,k==2,compare);
                    n++;
                }
                t=B::turn(t);
            }
            assert(item.second*n==4*int(names.size())&&f%n==0);
            minimal+=f/n;peak=max(peak,f/n);
            cout<<"boundary "<<b<<" "<<id++<<" "<<B::fmt(v[0])<<" "<<B::fmt(v[1])
                <<" "<<a<<" "<<c<<" "<<n<<" "<<f/n<<'\n';
        }
        cout<<"q "<<q<<" b "<<b<<" boundaries "<<id<<" keys "<<table.size()<<" squares "<<single
            <<" pairs "<<unfold<<" labelled "<<weighted*(b==1?q-1:1)
            <<" orbits "<<minimal<<" max "<<peak<<" cumulative_nodes "<<u.grid.nodes<<" controls "<<audit<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    if(atoi(argv[1])==5){Census<5> c;for(int b:{0,1,5})c.run(b);}
    else{assert(atoi(argv[1])==6);Census<6> c;for(int b:{0,1,6})c.run(b);}
}
