#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
// Up to column relabeling and sorting rows. The first row is fixed.
int n,d,degree[7],row[7],count_,best;
vector<int> choices;
int computePermanent(){
    int ways[128]={1};
    for(int s=0;s<(1<<n)-1;s++){
        int i=__builtin_popcount(s);
        for(int z=row[i]&~s;z;z&=z-1)ways[s|(z&-z)]+=ways[s];
    }
    return ways[(1<<n)-1];
}
void visit(int i,int minimum){
    if(i==n){
        ++count_;
        best=max(best,computePermanent());
        return;
    }
    int need=0,ban=0;
    for(int x=0;x<n;x++){
        need|=(degree[x]==d-(n-i))<<x;
        ban|=(degree[x]==d)<<x;
    }
    for(int j=minimum;j<(int)choices.size();j++){
        if((choices[j]&need)!=need||(choices[j]&ban))continue;
        row[i]=choices[j];
        for(int x=0;x<n;x++)degree[x]+=row[i]>>x&1;
        visit(i+1,j);
        for(int x=0;x<n;x++)degree[x]-=row[i]>>x&1;
    }
}
int main(){
    for(n=4;n<=7;n++)for(d=3;d<=4;d++){
        choices.clear();count_=0;best=0;
        for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==d)choices.push_back(m);
        row[0]=choices[0];
        for(int x=0;x<n;x++)degree[x]=row[0]>>x&1;
        visit(1,0);
        cout<<n<<' '<<d<<' '<<count_<<' '<<best<<endl;
        assert(best<(d==3?64:160));
    }
}
