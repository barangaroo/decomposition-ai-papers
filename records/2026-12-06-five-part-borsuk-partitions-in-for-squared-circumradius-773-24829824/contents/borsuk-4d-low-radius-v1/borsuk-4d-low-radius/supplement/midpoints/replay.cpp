// An integer radial bound on cubical patches. Compile with a C++17 compiler.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <memory>
#include <utility>
#include <string>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
using V = std::array<I,5>;
constexpr I L=32768, U=10000, SCALE=100000, DEN=69710;
I bound=97500, constant_num=7, constant_den=10;
std::vector<V> centers;

I sq(I x) { return x*x; }
I dist2(const V& a, const V& b) {
    I result=0;
    for (int j=0;j<5;++j) result+=sq(a[j]-b[j]);
    return result;
}

struct Node {
    V lo, hi;
    int level, fixed;
    std::array<V,9> vertices{};
    std::unique_ptr<Node> left, right;
    Node(V l, V h, int depth, int f) : lo(l),hi(h),level(depth),fixed(f) {
        // v_j=5 lambda_j - sum(lambda), integers lambda in [lo,hi].
        // Norm squared is 5 times the sum of squared pair differences.
        I lower=0;
        for (int i=0;i<5;++i) for (int j=0;j<i;++j)
            lower+=5*sq(std::max({I(0),lo[i]-hi[j],lo[j]-hi[i]}));
        // lambda_0=0, lambda_fixed=L. The other three pair differences
        // to those two contribute >= L^2/2 each in addition to the fixed L^2.
        lower=std::max(lower,25*L*L/2);
        I upper=INT64_MAX;
        for (const V& h:centers) {
            I prod=0;
            for (int j=0;j<5;++j) prod+=5*h[j]*(h[j]<0?lo[j]:hi[j]);
            upper=std::min(upper,prod);
        }
        // For x = k*v/(L*U) inside all balls, the following expression
        // must be nonpositive. Its positive root bounds k above.
        auto outside=[&](I k) {
            Wide value=Wide(DEN)*lower*k*k-2*Wide(upper)*k*L*U;
            return constant_den*value>=constant_num*Wide(DEN)*L*L*U*U;
        };
        I low=0, high=4*U;
        assert(outside(high));
        while (high-low>1) {
            I mid=(low+high)/2;
            if (outside(mid)) high=mid; else low=mid;
        }
        for (int mask=0;mask<8;++mask) {
            V lam=lo; int bit=0;
            for (int j=1;j<5;++j) if (j!=fixed) {
                if ((mask>>bit)&1) lam[j]=hi[j];
                ++bit;
            }
            I sum=0;
            for (I x:lam) sum+=x;
            for (int j=0;j<5;++j)
                vertices[mask+1][j]=(5*lam[j]-sum)*high*SCALE/(L*U);
        }
    }
    void split() {
        if (left) return;
        int j=1;
        for (int d=2;d<5;++d) if (hi[d]-lo[d]>hi[j]-lo[j]) j=d;
        assert(hi[j]-lo[j]>=2);
        I mid=(hi[j]+lo[j])/2;
        V l=lo,h=hi; l[j]=mid; h[j]=mid;
        left=std::make_unique<Node>(lo,h,level+1,fixed);
        right=std::make_unique<Node>(l,hi,level+1,fixed);
    }
};

int main(int argc,char** argv) {
    assert(argc==1 || (argc==2 && std::string(argv[1])=="--enlarged"));
    if (argc==2) {
        bound=100000; constant_num=114415; constant_den=156250;
        assert(10*127LL*127*156250-3*125LL*125*156250==10*125LL*125*114415);
    }
    const V row{6639,146,-1492,1496,182};
    for(int i=0;i<5;++i) for(int j=0;j<i;++j) {
        V h{};
        for(int d=0;d<5;++d) h[d]=13942-5*(row[(d-i+5)%5]+row[(d-j+5)%5]);
        centers.push_back(h);
    }
    std::vector<std::unique_ptr<Node>> roots;
    for (int i=1;i<5;++i) {
        V lo{},hi{0,L,L,L,L}; lo[i]=L;
        roots.push_back(std::make_unique<Node>(lo,hi,0,i));
    }
    std::vector<std::pair<Node*,Node*>> pairs;
    for(int i=0;i<4;++i) for(int j=0;j<=i;++j)
        pairs.emplace_back(roots[i].get(),roots[j].get());
    I count=0,largest=0; int depth=0;
    while(!pairs.empty()) {
        auto [a,b]=pairs.back(); pairs.pop_back();
        I worst=0;
        for(const V& x:a->vertices) for(const V& y:b->vertices)
            worst=std::max(worst,dist2(x,y));
        if (worst<sq(bound-5)) {
            ++count; largest=std::max(largest,worst); depth=std::max({depth,a->level,b->level});
        } else if (a==b) {
            a->split();
            pairs.emplace_back(a->left.get(),a->left.get());
            pairs.emplace_back(a->left.get(),a->right.get());
            pairs.emplace_back(a->right.get(),a->right.get());
        } else {
            if (a->level>b->level) std::swap(a,b);
            a->split();
            pairs.emplace_back(a->left.get(),b);
            pairs.emplace_back(a->right.get(),b);
        }
    }
    assert(count>0 && largest<sq(bound-5));
    std::cout<<count<<" radial patch pairs, max level "<<depth<<", squared mesh diameter "<<largest<<"/"<<SCALE*SCALE<<"\n";
}
