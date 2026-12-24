// Chamber comparison A. Independently check the DD images in dyadic boxes.
// One rank per region, chosen from the descending order of x.
#include "../lib/fast_poly_dd.cpp"
#include <array>
using R=std::array<int64_t,4>;
using W=std::array<int64_t,5>;
struct Bag{
    std::vector<R> gap;
    std::vector<W> image;
};

static int fill(Bag& bag,int count,const int64_t *rows) {
    if(count<=0||count>248)return -1;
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
    if(!n)return -14;
    bag.gap.resize(n);
    bag.image.resize(n);
    for(int i=0;i<n;i++){
        Vertex v;
        v.d=load_i128_pair(&out[i*10+8]); if(v.d<=0)return -15;
        for(int j=0;j<4;j++){
            v.x[j]=load_i128_pair(&out[i*10+2*j]);
            if(v.x[j]<-v.d||v.x[j]>v.d)return -16;
            if(!floor_scaled_i128(v.x[j],v.d,26,bag.gap[i][j]))return -17;
        }
        for(auto &h:planes){
            i256 diff;
            if(!eval_res(h,v,diff)||diff.sign()>0)return -18;
        }
        auto [a,b,c,t]=bag.gap[i];
        bag.image[i]={3*a+2*b+c,-a+2*b+c,-a-2*b+c,-a-2*b-3*c,4*t};
    }
    return n;
}

extern "C" int cross_a(int mode,const int64_t *counts,const int64_t *rows,int64_t *data) {
    // mode=0 central, mode=1 peripheral with J on top, mode=2 peripheral with J below top.
    if(mode<0||mode>2)return -20;
    const int offset=mode==2, blocks=mode==1?1:4-offset;
    Bag bags[4];
    int total=0;
    for(int i=0;i<blocks;i++){
        if(counts[i]<1||counts[i]>248)return -21;
        int n=fill(bags[i],int(counts[i]),rows);
        if(n<=0)return n;
        rows+=5*counts[i];
        total+=n;
    }
    constexpr int low[5]={0,-1,-3,-6,0},high[5]={6,3,1,0,4};
    int64_t dmax=-1;
    for(int i=0;i<blocks;i++)for(int j=0;j<=i;j++){
        int r=i+offset,s=j+offset;
        // The largest possible distance fixes the exceptional label and,
        // in mode 2, the common leading label. Reverse the remaining order.
        int perm[5]={0,0,0,0,4},last=3;
        perm[r]=s;
        for(int k=offset;k<4;k++)if(k!=r){
            if(last==s)last--;
            if(last<offset)return -22;
            perm[k]=last--;
        }
        auto &x=bags[i], &y=bags[j];
        for(size_t u=0;u<x.image.size();u++)for(size_t w=0;w<y.image.size();w++){
            int64_t d=0; // <5*(3*2^28+12)^2 <2^62
            for(int k=0;k<5;k++){
                const int h=perm[k];
                int64_t base=x.image[u][k]-y.image[w][h];
                int64_t ub=std::max(base+high[k]-low[h],-base+high[h]-low[k]);
                d+=ub*ub;
            }
            if(d>dmax){
                dmax=d;
                data[0]=d;data[1]=i;data[6]=j;
                for(int k=0;k<4;k++){data[2+k]=x.gap[u][k];data[7+k]=y.gap[w][k];}
            }
        }
    }
    return total;
}
