// Order-statistic chamber. Double-description clipper and outward grid.
// Inputs sum a_i*y_i <= b/2^20, y=(three sorted gaps, height), all |y_i|<=1.
#include "../lib/fast_poly_dd.cpp"
#include <array>
#include <cassert>
using R=std::array<int64_t,4>;
using W=std::array<int64_t,5>;

extern "C" int central_a(int part,int count,const int64_t *rows,int64_t *data) {
    if(part<0||part>1||count<=0||count>500)return -1;
    const int64_t lo[4]={-1,-1,-1,-1},hi[4]={1,1,1,1};
    std::vector<int64_t> input(10*count);
    std::vector<Halfspace> planes(count);
    for(int i=0;i<count;i++){
        for(int j=0;j<5;j++){
            int64_t x=rows[5*i+j], bound=1LL<<(j==4?39:19);
            if(x < -bound||x>bound)return -2;
            if(j<4){planes[i].a[j]=i128(x)*(1<<20); store_i128_pair(planes[i].a[j], &input[10*i+2*j]);}
            else {planes[i].b=x;store_i128_pair(x,&input[i*10+8]);}
        }
    }
    static thread_local std::vector<int64_t> out(10*32768);
    int n=0;
    if(int error=dd_polytope_4d_i128(lo,hi,hi,hi,count,input.data(),32768,out.data(),&n,0,nullptr))return error-10;
    if(!n)return -14; // empty labels are deliberately not used
    std::vector<R> y(n);
    std::vector<W> image(n);
    for(int i=0;i<n;i++){
        Vertex v;
        v.d=load_i128_pair(&out[i*10+8]); if(v.d<=0)return -15;
        for(int j=0;j<4;j++){
            v.x[j]=load_i128_pair(&out[i*10+2*j]);
            if(v.x[j]<-v.d||v.x[j]>v.d)return -16;
            if(!floor_scaled_i128(v.x[j],v.d,26,y[i][j]))return -17;
        }
        for(auto &h:planes){
            i256 diff;
            if(!eval_res(h,v,diff)||diff.sign()>0)return -18;
        }
        // Work in units 2^-28. The initial error of each 2^26*y is [0,1).
        auto [a,b,c,t]=y[i];
        image[i]={3*a+2*b+c,-a+2*b+c,-a-2*b+c,-a-2*b-3*c,4*t};
    }
    constexpr int rev[2][5]={{3,2,1,0,4},{0,3,2,1,4}};
    constexpr int low[5]={0,-1,-3,-6,0},high[5]={6,3,1,0,4};
    int u=0,w=0;
    int64_t dmax=0; // <5*(3*2^28+12)^2 <2^62
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        int64_t d=0;
        for(int k=0;k<5;k++){
            const int s=rev[part][k];
            int64_t base=image[i][k]-image[j][s];
            int64_t ub=std::max(base+high[k]-low[s],-base+high[s]-low[k]);
            d+=ub*ub;
        }
        if(d>dmax){dmax=d;u=i;w=j;}
    }
    data[0]=dmax;
    for(int k=0;k<4;k++){data[1+k]=y[u][k]; data[5+k]=y[w][k];}
    return n;
}
