// Independent exact clipper for y = 2^20 x. Integer planes a.y <= b.
// For EACH discarded vertex, choose every incident triple of old planes.
// Intersect that triple with the incoming plane by minors, and retain the
// solution if all old inequalities hold. No adjacency test, edge division,
// floating filtering, or code from the double-description clipper.
#include <array>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <limits>

namespace {
using I = __int128_t;
using L = int64_t;
using Row = std::array<L,5>;
constexpr int scale = 1<<20;
constexpr int guard = 256;
using Mask = std::array<uint64_t,4>;
struct Point {
    I p[4]; I d; Mask active;
    void mark(int i) {active[i>>6] |= uint64_t(1)<<(i&63);}
    I slack(const Row &f) const {
        return I(f[4])*d - f[0]*p[0] - f[1]*p[1] - f[2]*p[2] - f[3]*p[3];
    }
};
// |a| <= 2^19, |b| <= 2^39; each 2x2 minor <= 2^59, each normal 2x2
// minor <= 2^39. A 4x4 minor uses b at most once, hence |num| <=
// 24*2^(39+57) < 2^101, |den| <= 24*2^76 < 2^81. Slacks < 2^123.
inline I determinant(const Row &a,const Row &b,const Row &c,const Row &d,int i,int j,int k,int l) {
    return I(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
          -I(a[i]*b[k]-a[k]*b[i])*(c[j]*d[l]-c[l]*d[j])
          +I(a[i]*b[l]-a[l]*b[i])*(c[j]*d[k]-c[k]*d[j])
          +I(a[j]*b[k]-a[k]*b[j])*(c[i]*d[l]-c[l]*d[i])
          -I(a[j]*b[l]-a[l]*b[j])*(c[i]*d[k]-c[k]*d[i])
          +I(a[k]*b[l]-a[l]*b[k])*(c[i]*d[j]-c[j]*d[i]);
}
inline bool meet(const Row &a,const Row &b,const Row &c,const Row &d,Point &v) {
    I den=determinant(a,b,c,d,0,1,2,3);
    if(!den) return false;
    int s=den<0?-1:1;
    v.d=s*den;
    v.p[0]=s*determinant(a,b,c,d,4,1,2,3);
    v.p[1]=s*determinant(a,b,c,d,0,4,2,3);
    v.p[2]=s*determinant(a,b,c,d,0,1,4,3);
    v.p[3]=s*determinant(a,b,c,d,0,1,2,4);
    return true;
}

struct Box { int32_t lo[4],hi[4]; };
inline L down(I a,I b) {
    return L(a/b)-(a<0 && (a%b)!=0);
}

int clip(int m, const L *input, std::vector<Point> &v) {
    if (m<0 || m+8>guard) return -1;
    Row rows[guard]{};
    for(int i=0;i<8;i++){
        rows[i][i/2]=i%2?1:-1;
        rows[i][4]=scale;
    }
    for(int i=0;i<m;i++)for(int j=0;j<5;j++){
        L x=input[5*i+j];
        L bound=j==4?1LL<<39:1LL<<19;
        if(x < -bound || x > bound)return -2;
        rows[i+8][j]=x;
    }
    std::vector<Point> remaining,boundary;
    std::vector<int> removed;
    v.reserve(512);remaining.reserve(512);boundary.reserve(512);removed.reserve(512);
    for(int q=0;q<16;q++){
        Point t{};
        t.d=1;
        for(int j=0;j<4;j++){
            int s=(q>>j)&1;
            t.mark(2*j+s);
            t.p[j]=s?scale:-scale;
        }
        v.push_back(t);
    }
    for(int h=8;h<m+8&&!v.empty();h++){
        remaining.clear(); boundary.clear(); removed.clear();
        for(int i=0;i<int(v.size());i++){
            I z=v[i].slack(rows[h]);
            if (z>0) remaining.push_back(v[i]);
            else if(z==0){
                v[i].mark(h);
                boundary.push_back(v[i]);
            }else removed.push_back(i);
        }
        if(removed.empty()) continue;
        if(!remaining.empty())for(int index:removed){
            int active[guard],k=0;
            for(int w=0;w<=(h-1)/64;w++){
                for(uint64_t mask=v[index].active[w];mask;mask&=mask-1)
                    active[k++]=64*w+__builtin_ctzll(mask);
            }
            if(k<4)return -3;
            for(int a=0;a<k;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
                Point p{};
                if(!meet(rows[active[a]],rows[active[b]],rows[active[c]],rows[h],p)) continue;
                // Reject early if this intersection goes the wrong way along the line.
                bool feasible=true;
                for(int l=0;l<k;l++)if(l!=a&&l!=b&&l!=c && p.slack(rows[active[l]])<0){
                    feasible=false; break;
                }
                if(!feasible)continue;
                for(int l=h-1;l>=0;l--){
                    I z=p.slack(rows[l]);
                    if(z<0){feasible=false;break;}
                    if(!z)p.mark(l);
                }
                if(!feasible)continue;
                if(p.slack(rows[h]))return -4;
                p.mark(h);
                boundary.push_back(p);
            }
        }
        // A vertex has four linearly independent active normals. Equal
        // incidence masks therefore imply equality, even after dimension loss.
        std::sort(boundary.begin(),boundary.end(),[](const Point&a,const Point&b){return a.active<b.active;});
        for(int i=0;i<int(boundary.size());i++)
            if(!i || boundary[i].active!=boundary[i-1].active) remaining.push_back(boundary[i]);
        v.swap(remaining);
    }

    for(const Point &p:v){
        if(p.d<=0)return -5;
        for(int i=0;i<m+8;i++){
            I z=p.slack(rows[i]);
            if(z<0 || (z==0)!=bool((p.active[i/64]>>(i%64))&1))return -6;
        }
    }
    return int(v.size());
}

int check(int m,const L *input,uint64_t *distance) {
    std::vector<Point> v;
    int count=clip(m,input,v);
    if(count<0)return count;
    std::vector<Box> grid;
    grid.reserve(v.size());
    for(const Point &p:v){
        Box g;
        for(int j=0;j<4;j++){
            // y=2^20 x, hence 2^29 x = 512 y.
            L lo=down(512*p.p[j],p.d),hi=-down(-512*p.p[j],p.d);
            if(lo<-(1LL<<29) || hi>(1LL<<29) || lo>hi || hi-lo>1)return -7;
            g.lo[j]=int32_t(lo); g.hi[j]=int32_t(hi);
        }
        grid.push_back(g);
    }
    L worst=0;
    for(int i=1;i<int(grid.size());i++)for(int j=0;j<i;j++){
        L sum=0; // <= 4*(2^30)^2
        for(int k=0;k<4;k++){
            L d=std::max(grid[i].hi[k]-grid[j].lo[k],grid[j].hi[k]-grid[i].lo[k]);
            sum+=d*d;
        }
        worst=std::max(worst,sum);
    }
    *distance=uint64_t(worst);
    return int(v.size());
}
}
extern "C" int ridges(int m,const int64_t* input,uint64_t *distance) {return check(m,input,distance);}
