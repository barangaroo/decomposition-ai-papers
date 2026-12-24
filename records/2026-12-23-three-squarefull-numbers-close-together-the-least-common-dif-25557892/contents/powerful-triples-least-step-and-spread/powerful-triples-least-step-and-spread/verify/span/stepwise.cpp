// Direct replay in the six position classes, using one residue for both neighbors.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cassert>
#include <algorithm>
#include <cstdlib>
#include <cstdio>
#include <numeric>
#include <vector>
using Z=long long;
using I=__int128_t;
struct Prime{Z p,power;I fifth;};
std::vector<Prime> all;
void primes(){
    // Use an independent linear sieve.
    const Z cap=155000;
    std::vector<Z> first(cap+1);
    for(Z j=2;j<=cap;j++){
        if(first[j]==0){
            first[j]=j;
            all.push_back({j,(Z(1)<<44)%j,I(j)*j*j*j*j});
        }
        for(const auto& r:all){
            if(r.p>first[j]||j*r.p>cap)break;
            first[j*r.p]=r.p;
        }
    }
    assert(all.back().fifth>(I(1)<<85));
}
bool power(I n){
    for(int k:{2,3}){
        I r=0;
        for(I z=I(1)<<(k==2?42:28);z;z>>=1){
            I p=r+z;
            if(p*p*(k==3?p:1)<=n)r=p;
        }
        if(r*r*(k==3?r:1)==n)return true;
    }
    return false;
}
bool consume(I& x,Z p){
    assert(x>0&&x%p==0);
    if(x%(p*p))return false;
    do{x/=p;}while(x%p==0);
    return true;
}
Z checks=0,tail=0,solutions=0;
void test(Z d,Z b,Z j,I n,Z a,Z c){
    assert(n+a>0&&n+c<(I(1)<<85)&&n+a<(I(1)<<85)&&n+c>0);
    ++checks;
    Z upper=Z(n>>44),lower=Z(n%(I(1)<<44));
    I x=n+a,y=n+c;
    for(const auto& q:all){
        if(q.fifth>x&&q.fifth>y)break;
        Z z=(upper*q.power+lower)%q.p;
        if((z+a)%q.p==0&&!consume(x,q.p))return;
        if((z+c)%q.p==0&&!consume(y,q.p))return;
    }
    ++tail;
    if(power(x)&&power(y)){
        std::printf("H %lld %lld %lld\n",d,b,j);
        ++solutions;
    }
}
bool squarefree(Z n){
    for(Z j=2;j*j<=n;j++)if(n%(j*j)==0)return false;
    return true;
}
int main(int argc,char**argv){
    assert(argc==5);
    Z L=std::atoll(argv[1]),H=std::atoll(argv[2]),gap=std::atoi(argv[3]),bits=std::atoi(argv[4]);
    assert(L>=1&&L<=H&&H<=8388608&&gap>=2&&gap<=5);
    assert(bits==35||(bits==(gap<=3?135:121)&&L>=131072));
    primes();
    // d, residue of N modulo four, neighbor offsets
    Z cases[6][4]={{4,1,-1,4},{5,3,1,5},{3,1,-2,3},{2,3,-3,2},{5,0,4,5},{4,3,4,5}};
    for(Z b=L;b<=H;b++){
        I base=I(b)*b*b;
        I maxN;
        if(bits==135){
            // Compute floor(2^135 / b^3) by an exact base-two recurrence.
            maxN=(I(1)<<118)/base;
            I r=(I(1)<<118)%base;
            for(int i=0;i<17;i++){
                r*=2;maxN*=2;
                if(r>=base){r-=base;++maxN;}
            }
        }else maxN=(I(1)<<bits)/base;
        if(base>maxN||!squarefree(b))continue;
        for(Z j=1;I(j)*j*base<=maxN;j++){
            I n=base*j*j;
            if(n<=gap||std::gcd(Z(n%gap),gap)!=1)continue;
            if(gap<=3&&n%3==0)continue;
            for(auto &row:cases)if(gap==row[0]&&n%4==row[1])
                test(gap,b,j,n,row[2],row[3]);
        }
    }
    std::printf("%lld %lld %lld %lld %lld %lld %lld\n",L,H,gap,bits,checks,tail,solutions);
}
