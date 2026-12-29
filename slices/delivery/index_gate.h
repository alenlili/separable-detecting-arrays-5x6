// Include orbit.h and the main project's kindex.h (exactly once) before this file.
// This is the x-side scan for one fixed, fully aligned pair of slice boundaries.
// It consumes CatalogK::Index directly. No persistent index is changed.
#pragma once
namespace IndexGate {
using CatalogK::Index;
using CatalogK::Tables;
using CatalogK::Bans;
using CatalogK::Par;
using CatalogK::Sq;
using Batch::Plane;
using Batch::U;
using Gate::require;
using Gate::Status;
using Gate::Pick;
using Gate::Faces;
inline Plane fromSquare(const Sq&q){
    Plane p{};
    for(int x=0;x<6;x++)for(int y=0;y<6;y++){
        require(q[x][y]>=0&&q[x][y]<6,"invalid square");
        p[x+1]|=Batch::bit(7*(y+1)+1+q[x][y]);
    }
    Gate::plane(p,6,true);
    return p;
}
// One 24-bit word describes all bijections of the other four entries.
// source[t][j] is the entry assigned to slot j by matching t, with 4 the pivot.
struct Match {
    unsigned fit[4][32]{},at[5][5]{};
    int source[24][5]{};
    explicit Match(int v){
        require(0<=v&&v<5,"invalid pivot");int t=0;
        int a[]={0,1,2,3};
        do{
            for(int j=0,k=0;j<5;j++){
                int z=j==v?4:a[k++];
                source[t][j]=z;at[j][z]|=1u<<t;
                if(j!=v)for(int m=0;m<32;m++)if((m>>j)&1)fit[z][m]|=1u<<t;
            }
            t++;
        }while(std::next_permutation(a,a+4));
        require(t==24,"incomplete permutation table");
    }
};
enum class Policy { Replay, Pivot, Both, Hybrid };
struct Numbers {
    U ids=0,scans=0,skipped=0,entries=0,matchings=0,reads=0,probes=0,expensive=0;
    U killed=0,propagated=0,masked=0,emitted=0,retained=0,deferred=0;
    U before=0,filtered=0;
};
class Scan {
    Index &index;
    Par back;
    Gate::Base base;
    std::vector<Batch::Five> opposite;
    Gate::Orbit orbit;
    std::map<int,Plane> memo;
    std::map<U,std::array<U,5>> projected;
    U forbidden(int id,int slot)const{
        auto z=projected.find(index.key[id]);
        return z==projected.end()?0:z->second[slot];
    }
    Plane decode(int id){
        auto it=memo.find(id);if(it!=memo.end())return it->second;
        Plane p=fromSquare(back.act(CatalogK::expandKey(index.key.at(id))));
        if(memo.size()>=4096)memo.clear();
        memo.emplace(id,p);nums.reads++;return p;
    }
    // With only the pivot on the indexed side, a negative test discards
    // every not-yet-visited entry of this bucket for the given opposite cube.
    bool pivot(int v,const Plane&h,const Batch::Five&y){
        int costs[5],j[]={0,1,2,3,4};auto ban=Batch::join(base.col.cells[v],h);
        for(int k=0;k<5;k++)costs[k]=Gate::score(ban,Batch::join(base.row.cells[k],y[k]));
        std::sort(j,j+5,[&](int a,int b){return costs[a]<costs[b];});
        if(costs[j[1]]>pivotLimit){nums.expensive++;return false;}
        nums.probes++;
        Status s=orbit.test(engine,{1,v,j[0],j[1],h,y[j[0]],y[j[1]]});
        if(s==Status::Deferred)nums.deferred++;
        return Gate::excluded(s);
    }
public:
    Gate::Engine engine;
    Numbers nums;
    int pivotLimit=100;
    Scan(const Batch::Problem&pr,Index&k,const Par&inverseTo,const Gate::Base&g,
         const std::vector<std::string>&ys):index(k),back(inverseTo),base(g),engine(pr){
        require(pr.n==6&&ys.size()>=1&&ys.size()<=64,"use a block of 1..64 opposite cubes");
        engine.start(g);orbit.build(g,6);
        for(auto&s:ys)opposite.push_back(Gate::cube(s,g.row,g.col.gap,6));
    }
    // Before Index::access, turn a proved two-face failure into unary masks
    // in normalized X coordinates, one bit per opposite Y. Never trust an
    // unverified clause or import a failure from another group.
    Status learn(int axis,int i,int a,const Plane&h,const Plane&ha){
        auto s=engine.solveTwo(axis,i,a,h,ha);
        if(!Gate::excluded(s))return s;
        auto to=CatalogK::inverse(back);
        for(auto&t:orbit.moves){
            int d=axis^t.flip;
            int u=t.slot[axis][i],v=t.slot[1-axis][a];
            auto y=t(h),x=t(ha);
            if(d){std::swap(u,v);std::swap(y,x);}
            U reject=0;
            for(int z=0;z<int(opposite.size());z++)if(opposite[z][u]==y)reject|=Batch::bit(z);
            if(!reject)continue;
            Sq q;
            for(int j=0;j<6;j++)for(int l=0;l<6;l++)
                q[j][l]=Batch::low((x[j+1]>>(7*(l+1)))&127)-1;
            require(fromSquare(q)==x,"invalid square encoding");
            projected[CatalogK::packKey(to.act(q))][v]|=reject;
        }
        return s;
    }
    size_t projectedSquares()const{return projected.size();}
    // 'no' must use this index's normalized coordinates, as in Query::prepare.
    // 'emit' receives the opposite cube number and the normalized indexed tables.
    template<class Emit>void solve(const Bans&no,Policy policy,Emit emit,int force=-1){
        require(force>=-1&&force<5,"invalid index pivot");
        index.access(no);
        int v=force<0?std::min_element(index.burden,index.burden+5)-index.burden:force;
        Match match(v);
        const int m=int(opposite.size()),unused=31^(1<<v);
        for(int id:index.ids[v]){
            nums.ids++;
            auto e=index.data[id];
            auto&list=index.bags[e.orbit].fill;
            bool dead[64]={};int survivors=m;
            if(!projected.empty())for(U ban=forbidden(id,v);ban;){
                dead[Batch::take(ban)]=true;--survivors;nums.before++;
            }
            bool first=true;
            for(size_t pos=0;pos<list.size();pos++){
                if(!survivors){nums.skipped+=list.size()-pos;break;}
                nums.scans++;
                auto&entry=list[pos];int ids[5],u=0,n=0;ids[4]=id;
                unsigned possible=(1u<<24)-1;
                for(;n<4;n++){
                    int y=ids[n]=index.action(e.g,entry[n]);
                    int a=index.choice[y]&unused;
                    if(!a)break;
                    u|=a;possible&=match.fit[n][a];
                }
                if(n!=4||u!=unused||!possible)continue;
                nums.entries++;nums.matchings+=Batch::pop(possible);
                if(first&&(policy==Policy::Pivot||policy==Policy::Hybrid)){
                    // Query only after a real matching exists. A live ID with
                    // no compatible completion incurs no gate computation.
                    auto h=decode(id);
                    for(int r=0;r<m;r++)if(!dead[r]&&pivot(v,h,opposite[r])){
                        dead[r]=true;--survivors;nums.killed++;
                    }
                }
                first=false;if(!survivors)continue;
                unsigned pending[64];
                for(int r=0;r<m;r++)pending[r]=dead[r]?0:possible;
                if(!projected.empty())for(int z=0;z<4;z++){
                    for(int j=0;j<5;j++)if(j!=v)for(U b=forbidden(ids[z],j);b;){
                        int r=Batch::take(b);unsigned mask=match.at[j][z];
                        nums.filtered+=Batch::pop(pending[r]&mask);
                        pending[r]&=~mask;
                    }
                }
                for(int r=0;r<m;r++)while(pending[r]){
                    int t=Batch::low(pending[r]);auto src=match.source[t];
                    if(policy==Policy::Both||policy==Policy::Hybrid){
                        Faces f{};f.r=opposite[r];for(int j=0;j<5;j++)f.c[j]=decode(ids[src[j]]);
                        int k;auto rep=orbit.canonical(f,k);
                        Pick p=orbit.moves[k].undo(Gate::select(base,rep,6,false),6);
                        Status s=orbit.test(engine,p,f);
                        if(s==Status::Deferred)nums.deferred++;
                        if(Gate::excluded(s)){
                            // In axis 1 the indexed side supplies one face.
                            // In axis 0 it supplies two. Fix only those slots.
                            auto same=[&](int j){return match.at[j][src[j]];};
                            unsigned block=p.axis?same(p.i):(same(p.a)&same(p.b));
                            for(int z=0;z<m;z++)if(!dead[z]){
                                auto eq=[&](int j){return opposite[z][j]==opposite[r][j];};
                                if(!(p.axis?(eq(p.a)&&eq(p.b)):eq(p.i)))continue;
                                nums.masked+=Batch::pop(pending[z]&block);
                                pending[z]&=~block;
                                if(p.axis&&p.i==v){dead[z]=true;--survivors;nums.propagated++;}
                            }
                            continue;
                        }
                        nums.retained++;
                    }
                    // No negative certificate. Preserve the assignment even
                    // on budget exhaustion and let the caller finish the board.
                    pending[r]&=pending[r]-1;
                    Tables out;
                    for(int j=0;j<5;j++)out[j]=CatalogK::expandKey(index.key[ids[src[j]]]);
                    emit(r,out);nums.emitted++;
                }
            }
        }
    }
};
}
