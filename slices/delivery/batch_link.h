// Define after crossrow.cpp (or an equivalent Link::Glyph).
#pragma once
#include "batch.h"
namespace BatchLink {
inline Batch::Plane decode(const Link::Bit &b){
    Batch::Plane p{};
    for(int x=0;x<Link::R;x++)for(int y=0;y<Link::R;y++)for(int z=0;z<Link::R;z++)
        if(Link::contains(b,(x*Link::R+y)*Link::R+z))
            p[(x+1)%Link::R]|=Batch::bit(7*((y+1)%Link::R)+(z+1)%Link::R);
    return p;
}
inline Link::Bit encode(const Batch::Plane &p){
    Link::Bit b{};
    for(int x=0;x<Link::R;x++)for(int y=0;y<Link::R;y++)for(int z=0;z<Link::R;z++)
        if(p[(x+1)%Link::R]&Batch::bit(7*((y+1)%Link::R)+(z+1)%Link::R))
            Link::include(b,(x*Link::R+y)*Link::R+z);
    return b;
}
struct Search{
    static constexpr int F=Link::Q-1;
    Batch::Problem pr{Link::Q};
    Batch::Five rows{},cols{},filled[5]{};
    Batch::Count totals{};
    int order[5]={};
    bool transposed=false;
    long long complete[6]={};
    void setup(const Link::Glyph&g){
        for(int i=0;i<F;i++){
            rows[i]=decode(g.xban[i+1]);cols[i]=decode(g.yban[i+1]);
        }
        transposed=false;
        int cost[2][5]={};
        for(int d=0;d<2;d++)for(int i=0;i<F;i++){
            int w[5]={};
            for(int k=0;k<F;k++){
                auto overlap=Batch::minusSet(rows[d?k:i],Batch::minusSet(rows[d?k:i],cols[d?i:k]));
                w[k]=Batch::sizeOf(overlap);
            }
            std::sort(w,w+F);
            cost[d][i]=w[0]+w[1];
        }
        if(*std::min_element(cost[0],cost[0]+F)>*std::min_element(cost[1],cost[1]+F)){
            transposed=true;std::swap(rows,cols);
        }
        std::iota(order,order+F,0);
        std::sort(order,order+F,[&](int x,int y){
            return cost[transposed][x]<cost[transposed][y];});
    }
    template<class Emit>
    bool walk(int r,const Batch::Five&b,Emit&send){
        complete[r]++;
        if(r==F)return send(*this);
        int i=order[r];
        Batch::Strip sol(pr,rows[i],b);
        bool stop=sol.forced([&](const Batch::Five&v){
            filled[i]=v;
            Batch::Five next=b;
            for(int j=0;j<F;j++)next[j]=Batch::join(b[j],v[j]);
            return walk(r+1,next,send);
        });
        totals.generated+=sol.cnt.generated;totals.nodes+=sol.cnt.nodes;
        totals.pairs+=sol.cnt.pairs;totals.hall+=sol.cnt.hall;
        totals.third+=sol.cnt.third;totals.valid+=sol.cnt.valid;
        return stop;
    }
    void store(Link::Glyph&g)const{
        for(int i=0;i<F;i++)for(int j=0;j<F;j++)
            g.whole[i+1][j+1]=encode(transposed?filled[j][i]:filled[i][j]);
    }
    template<class Emit>bool solve(const Link::Glyph&g,Emit send){
        setup(g);
        return walk(0,cols,send);
    }
};
}
