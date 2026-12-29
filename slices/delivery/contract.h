#pragma once
#include "batch.h"
#include <limits>
#include <string>
#include <stdexcept>
#include <istream>
#include <sstream>
namespace Gate {
using Batch::Plane;using Batch::Five;using Batch::U;
using std::string;
inline void require(bool ok,const char* message){ if(!ok)throw std::invalid_argument(message); }
inline int number(const string&s,int lo=1,int hi=std::numeric_limits<int>::max()){
    require(!s.empty(),"empty numeric option");
    int v=0;
    for(char c:s){
        require(c>='0'&&c<='9',"option must be a decimal integer");
        int d=c-'0';require(v<hi/10||(v==hi/10&&d<=hi%10),"numeric option out of range");
        v=v*10+d;
    }
    require(v>=lo,"numeric option out of range");return v;
}
inline int digit(char c,int n){
    require('0'<=c&&c<'0'+n,"coordinate outside alphabet");return c-'0'+1;
}
inline void plane(const Plane&p,int n,bool hole){
    require(n==5||n==6,"unsupported order");
    U occupied=0;
    for(int x=0;x<7;x++){
        U m=p[x];
        require(!(occupied&m),"duplicate yz pair");
        occupied|=m;
        if((hole&&x==0)||x>n){require(!m,"bad row in plane");continue;}
        unsigned y=0,z=0;
        for(;m;){
            int e=Batch::take(m),a=e/7,b=e%7;
            require(a<=n&&b<=n&&(a||b),"invalid plane symbol");
            require(!(y&(1u<<a))&&!(z&(1u<<b)),"row is not a permutation");
            y|=1u<<a;z|=1u<<b;
        }
        unsigned all=(2u<<n)-1-unsigned(hole||x==0);
        require(y==all&&z==all,"incomplete permutation");
    }
}
inline void pair(const Plane&t,const Plane&h,int n){
    plane(t,n,false);plane(h,n,true);require(Batch::apart(t,h),"face meets its gap");
}
inline void prefix(const Batch::Problem&pr,const Plane&ti,const Plane&h,const Five&top,int a,const Plane&ha,int b=-1,const Plane*hb=nullptr){
    int n=pr.n,f=n-1;
    require(a>=0&&a<f&&((!hb&&b==-1)||(hb&&b>=0&&b<f&&b!=a)),"invalid prefix slots");
    pair(ti,h,n);
    Plane done{};
    for(int j=0;j<f;j++){
        plane(top[j],n,false);require(Batch::apart(top[j],done),"overlapping top faces");
        done=Batch::join(done,top[j]);
    }
    pair(top[a],ha,n);if(hb)pair(top[b],*hb,n);
}
struct Boundary {
    Plane center{},gap{};
    Five cells{};
    bool operator==(const Boundary &b)const{return center==b.center&&gap==b.gap&&cells==b.cells;}
};
struct Base {
    Boundary row,col;
    bool operator==(const Base &b)const{return row==b.row&&col==b.col;}
};
struct Faces{ Five r{},c{}; };
inline Boundary boundary(const string&s,const Batch::Problem&pr){
    const int n=pr.n;require(s.size()==size_t(4*n*n*(n-1)),"bad slice length");
    Boundary o;
    for(size_t off=0;off<s.size();off+=4){
        int i=digit(s[off],n)-1,x=digit(s[off+1],n),y=digit(s[off+2],n),z=digit(s[off+3],n);
        Plane &a=i?o.cells[i-1]:o.center;
        require(!(a[x]&Batch::bit(7*y+z)),"repeated point");
        a[x]|=Batch::bit(7*y+z);
    }
    Plane united{};
    for(int i=0;i<n;i++){
        Plane &v=i?o.cells[i-1]:o.center;
        for(int x=1;x<=n;x++){
            U a=v[x];
            for(int k=1;k<=n;k++){
                if(!(a&(127ULL<<(7*k))))v[x]|=Batch::bit(7*k);
                if(!(a&(0x40810204081ULL<<k)))v[x]|=Batch::bit(k);
            }
        }
        U used=0;
        for(int x=1;x<=n;x++)used|=v[x];
        v[0]=pr.universe[0]&~used;
        plane(v,n,false);require(Batch::apart(united,v),"slice has colliding layers");
        united=Batch::join(united,v);
    }
    o.gap=Batch::minusSet(pr.universe,united);plane(o.gap,n,true);return o;
}
inline Plane square(const string&s,int n=6){
    require(n==5||n==6,"unsupported order");
    require(s.size()==size_t(n*n),"bad gap length");Plane h{};
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)h[x+1]|=Batch::bit(7*(y+1)+digit(s[x*n+y],n));
    plane(h,n,true);return h;
}
inline Five cube(const string&s,const Boundary&line,const Plane&root,int n){
    require(n==5||n==6,"unsupported order");
    require(s.size()==size_t(n*n*n),"bad cube length");Five a{};Plane taken{};
    for(int i=0;i<n;i++){
        Plane h=square(s.substr(i*n*n,n*n),n);
        require(Batch::apart(taken,h),"overlapping cube faces");taken=Batch::join(taken,h);
        require(Batch::apart(i?line.cells[i-1]:line.center,h),"cube meets slice");
        if(i)a[i-1]=h;else require(root==h,"wrong cube root");
    }
    return a;
}
struct Record{string u,v,x,y;};
inline bool read(std::istream &in,Record &r){
    if(!(in>>r.u)){require(in.eof(),"failed to read input");return false;}
    require(bool(in>>r.v>>r.x>>r.y),"short cross record");return true;
}
inline Base align(const Record&r,const Batch::Problem&pr){
    Base g{boundary(r.v,pr),boundary(r.u,pr)};
    require(g.row.center==g.col.center,"the two slices have different centers");return g;
}
inline Faces faces(const Record&r,const Base&g,int n){
    return {cube(r.y,g.row,g.col.gap,n),cube(r.x,g.col,g.row.gap,n)};
}
}
