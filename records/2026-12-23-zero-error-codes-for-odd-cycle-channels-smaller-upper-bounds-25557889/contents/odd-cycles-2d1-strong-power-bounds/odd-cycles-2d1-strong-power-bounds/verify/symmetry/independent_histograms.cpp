#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Point=array<int,4>;
using Cut=array<int,5>;
size_t count_all=0;
set<Point> profiles;
array<int,9> h;
void enumerate(int i, int left) {
    if(i!=8) {
        for(int a=0;a<=left;a++){h[i]=a;enumerate(i+1,left-a);}
        return;
    }
    h[i]=left;
    ++count_all;
    Point p{};
    for(int j=0;j<9;j++)for(int k=j+1;k<9;k++) {
        int distance=min(k-j,9-k+j);
        p[distance-1]+=h[k]*h[j];
    }
    profiles.insert(p);
}
int main() {
    enumerate(0,19);
    assert(count_all==2220075);
    vector<Cut> cuts; Cut a;
    while(cin>>a[0]>>a[1]>>a[2]>>a[3]>>a[4]) cuts.push_back(a);
    assert(cuts.size()==968 && profiles.size()==103854);
    int tight=0;
    for(auto c:cuts){
        long long best=-(1ll<<60);
        for(auto p:profiles){
            long long s=0;
            for(int d=0;d<4;d++) s+=1ll*p[d]*c[d];
            best=max(best,s);
        }
        assert(best<=c[4]);
        tight+=(best==c[4]);
    }
    cout<<count_all<<" histograms "<<profiles.size()<<" pair profiles "<<cuts.size()<<" valid inequalities "<<tight<<" sharp\n";
}
