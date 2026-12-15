// Independently enumerate spans of triples of projective six-dimensional normals.
// Input rows carry the physical primal and dual coefficient vector of each check.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using Row = std::array<int,6>;
using Basis = std::array<Row,3>;
const int inv[5] = {0,1,3,2,4};
int key(Row a) {
    int lead = 0;
    for (int x:a) if (x) {lead=x;break;}
    int e=0;
    for (int x:a) e=5*e+(x*inv[lead])%5;
    return e;
}
bool canon(Basis &b) {
    int i=0;
    for(int j=0;j<6 && i<3;j++) {
        int s=i;
        while(s<3 && !b[s][j]) s++;
        if(s==3) continue;
        std::swap(b[s],b[i]);
        int m=inv[b[i][j]];
        for(int &x:b[i]) x=x*m%5;
        for(int t=0;t<3;t++) if(t!=i && b[t][j]){
            m=b[t][j];
            for(int x=0;x<6;x++) b[t][x]=(b[t][x]+20-m*b[i][x])%5;
        }
        i++;
    }
    return i==3;
}
int dot(Row a,Row b) {
    int r=0; for(int i=0;i<6;i++)r+=a[i]*b[i];return r%5;
}
int main() {
    std::vector<Row> all;
    for(int i=1;i<15625;i++) {
        int k=i;Row r{};for(int j=5;j>=0;j--){r[j]=k%5;k/=5;}
        if(key(r)==i)all.push_back(r);
    }
    int c,n;
    while(std::cin>>c>>n) {
        std::vector<Row> X(n),Y(n);
        std::vector<unsigned> masks(n);
        std::vector<int> lookup(15625,-1);
        for(int i=0;i<n;i++) {
            for(int &v:X[i])std::cin>>v;
            for(int &v:Y[i])std::cin>>v;
            std::cin>>masks[i];lookup[key(X[i])]=i;
        }
        int cover=0, low_coordinate=0, fail_rank=0, max_mindist=0;
        std::unordered_set<uint64_t> seen;
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int k=b+1;k<n;k++){
            Basis P{X[a],X[b],X[k]};
            if(!canon(P))continue;
            uint64_t pkey=(uint64_t(key(P[0]))<<28)+(uint64_t(key(P[1]))<<14)+key(P[2]);
            if(!seen.insert(pkey).second)continue;
            std::vector<int> pts;
            std::vector<unsigned> hits;
            for(int i=0;i<125;i++){
                int u=i/25,v=(i/5)%5,w=i%5;
                if((u?u:v?v:w)!=1)continue;
                Row text{};
                for(int s=0;s<6;s++)text[s]=(u*P[0][s]+v*P[1][s]+w*P[2][s])%5;
                int idx=lookup[key(text)];
                if(idx>=0){
                    pts.push_back(idx);
                    unsigned pattern=0; int pos=0;
                    for(int t=1;t<125;t++){
                        int e=t/25,f=(t/5)%5,g=t%5;
                        if((e?e:f?f:g)!=1)continue;
                        if((e*u+f*v+g*w)%5==0)pattern|=1U<<pos;
                        pos++;
                    }
                    hits.push_back(pattern);
                }
            }
            if(pts.size()<9)continue;
            unsigned int choice=(1<<9)-1,limit=1<<pts.size();
            while(choice<limit) {
                unsigned smallest=choice&(-choice), larger=choice+smallest;
                unsigned next=larger|(((choice^larger)/smallest)>>2);
                unsigned hit=0;
                for(unsigned j=0;j<pts.size();j++)if(choice>>j&1)hit|=hits[j];
                if(hit==0x7fffffff) {
                    cover++;
                    int least=9;
                    for(int j=0;j<12;j++){
                        int count=0;
                        for(unsigned t=0;t<pts.size();t++)if(choice>>t&1)count+=(masks[pts[t]]>>j)&1;
                        least=std::min(least,count);
                    }
                    if(least<3)low_coordinate++;
                    for(auto r:all){
                        int d=0;for(unsigned t=0;t<pts.size();t++)if(choice>>t&1)d+=dot(Y[pts[t]],r)!=0;
                        least=std::min(least,d);
                    }
                    max_mindist=std::max(least,max_mindist);
                    if(least<3)fail_rank++;
                }
                choice=next;
            }
        }
        std::cout<<c<<','<<cover<<','<<low_coordinate<<','<<fail_rank<<','<<max_mindist<<'\n';
    }
}
