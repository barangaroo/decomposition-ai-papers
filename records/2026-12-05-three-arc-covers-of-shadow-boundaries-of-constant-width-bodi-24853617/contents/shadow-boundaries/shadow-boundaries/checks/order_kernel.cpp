// Cyclic starts A_i and ends B_i satisfy A_{i+k-1} < B_i <= A_{i+k}.
// Enumerate all placements relative to antipodes, including endpoint equalities.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Point { int i; bool end; };
struct Counts { long long orders{}, short_orders{}, signed_orders{}, geometric_orders{}; };
using Pair = std::array<int,2>;
struct Search {
    int n,k,mask;
    std::vector<std::vector<Point>> cells;
    std::vector<Pair> merged;
    Counts &count;
    int emitted=0;
    int a[12],b[12],size;
    Pair chord[12][2];
    bool crossed(Pair p, Pair q) const {
        int x=p[0],y=p[1],z=q[0],w=q[1];
        if(x==y || z==w || x==z || x==w || y==z || y==w)return false;
        auto inside=[&](int u){return (u-x+size)%size < (y-x+size)%size;};
        return inside(z)!=inside(w);
    }
    bool horizontal_compatibility(int bits) const {
        // Non-strict height orders allow actual horizontal diameters at corners.
        // A directed cycle forces equal heights. The edges with equal heights
        // project to planar diameter segments and must cross or share an end.
        int h=size/2;
        std::array<unsigned,24> reach{};
        for(int j=0;j<h;j++) reach[j]=1u<<j;
        for(int i=0;i<n;i++) {
            int x=a[i]%h,y=b[i]%h;
            if(bits>>i&1)std::swap(x,y);
            reach[x]|=1u<<y;
        }
        for(int k=0;k<h;k++)for(int i=0;i<h;i++)
            if(reach[i]&(1u<<k))reach[i]|=reach[k];
        std::vector<Pair> level;
        for(int i=0;i<n;i++) {
            int x=a[i]%h,y=b[i]%h;
            if(!(reach[x]&(1u<<y)) || !(reach[y]&(1u<<x)))continue;
            Pair edge{a[i],b[i]};
            for(Pair old:level) {
                if(edge[0]==old[0] || edge[1]==old[1] ||
                   edge[0]==old[1] || edge[1]==old[0])continue;
                if(!crossed(old,edge))return false;
            }
            level.push_back(edge);
        }
        return true;
    }
    void assign(int i,int bits,bool &sign,bool &alt) const {
        if(alt)return;
        if(i==n){sign=true; alt=horizontal_compatibility(bits); return;}
        for(int e=0;e<2;e++) {
            bool ok=true;
            for(int j=0;j<i;j++)if(crossed(chord[i][e],chord[j][(bits>>j)&1])){ok=false;break;}
            if(ok)assign(i+1,bits|(e<<i),sign,alt);
        }
    }
    void test() {
        ++count.orders;
        int h=merged.size(); size=2*h;
        for(int i=0;i<h;i++)for(int e=0;e<2;e++)if(merged[i][e]>=0)
            for(auto v:cells[merged[i][e]])(v.end?b:a)[v.i]=i+e*h;
        bool all_short=true;
        for(int i=0;i<n;i++)if((b[i]-a[i]+size)%size>h)all_short=false;
        count.short_orders+=all_short;
        for(int i=0;i<n;i++) {
            chord[i][0]={(b[i]+h)%size,a[i]};
            chord[i][1]={b[i],(a[i]+h)%size};
        }
        bool sign=false,alt=false; assign(0,0,sign,alt);
        count.signed_orders+=sign;
        count.geometric_orders+=alt;
        if(alt && emitted++ <2) {
            std::cout<<"survivor n="<<n<<" tie mask="<<mask<<" half="<<h<<" A B";
            for(int i=0;i<n;i++)std::cout<<" "<<a[i]<<","<<b[i];
            std::cout<<"\n";
        }
    }
    void interleave(int i,int m,int j) {
        int N=cells.size();
        if(i==m && j==N) {test();return;}
        if(i<m) {merged.push_back({i,-1});interleave(i+1,m,j);merged.pop_back();}
        if(j<N) {merged.push_back({-1,j});interleave(i,m,j+1);merged.pop_back();}
        if(i<m && j<N) {merged.push_back({i,j});interleave(i+1,m,j+1);merged.pop_back();}
    }
    void run() {
        for(int j=0;j<n;j++) {
            int touch=(j-k+n)%n, after=(j-k+1+n)%n;
            cells.push_back({{j,false}});
            if(mask>>touch&1)cells.back().push_back({touch,true});
            if(!(mask>>after&1))cells.push_back({{after,true}});
        }
        int N=cells.size();
        for(int m=1;m<=N;m++) {
            merged={{0,-1}}; interleave(1,m,m);
            if(m<N) {merged={{0,m}};interleave(1,m,m+1);}
        }
    }
};
int main(int argc,char**argv) {
    int n=7,k=2;
    if(argc>1)n=std::atoi(argv[1]); if(argc>2)k=std::atoi(argv[2]);
    if(!((n==7 && k==2 && argc<=3) || (n==10 && k==3 && argc==4)))return 2;
    Counts count;
    for(int mask=(argc>3?(1<<n)-1:0);mask<(1<<n);mask++) {
        bool canonical=true;
        for(int j=1;j<n;j++)
            if((((mask<<j)|(mask>>(n-j)))&((1<<n)-1))<mask){canonical=false;break;}
        if(canonical) {Search s{n,k,mask,{},{},count}; s.run();}
    }
    std::cout<<"n k orders short laminations geometrically_possible\n"<<n<<" "<<k<<" "<<count.orders
             <<" "<<count.short_orders<<" "<<count.signed_orders<<" "<<count.geometric_orders<<"\n";
    if(n==7)return (count.orders==282772 && count.short_orders==268612 &&
                    count.signed_orders==0 && count.geometric_orders==0) ? 0 : 1;
    return (count.orders==3363 && count.short_orders==2403 &&
            count.signed_orders==1 && count.geometric_orders==0) ? 0 : 1;
}
