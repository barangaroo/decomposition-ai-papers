// Large squarefree parts. Test the two actual neighbors by trial division
// through the fifth root, then check for residual squares and cubes.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using U=__uint128_t;
using Z=uint64_t;
constexpr Z END=1<<23;
struct Divisor{U inv,limit,p;};
std::vector<Divisor> primes;
void init(){
    const Z last=140000;
    assert(U(last)*last*last*last*last>(U(1)<<85));
    std::vector<bool> comp(last+1);
    primes.push_back({0,0,2});
    for(Z p=3;p<=last;p+=2)if(!comp[p]){
        for(Z a=p*p;a<=last;a+=2*p)comp[a]=true;
        U inv=1;
        for(int i=0;i<7;i++)inv*=2-U(p)*inv;
        assert(U(p)*inv==1);
        primes.push_back({inv,U(-1)/p,p});
    }
}
inline bool simple(U x,const Divisor&d){
    if(d.p==2)return x%4==2;
    U r=x*d.inv;
    return r<=d.limit&&r*d.inv>d.limit;
}
bool shape(U n){
    assert(n>0&&n<(U(1)<<85));
    U a=U(sqrt(double(n))),b=U(cbrt(double(n)));
    assert(a<(U(1)<<44)&&b<(U(1)<<30));
    while(a*a>n)--a;
    while((a+1)*(a+1)<=n)++a;
    if(a*a==n)return true;
    while(b*b*b>n)--b;
    while((b+1)*(b+1)*(b+1)<=n)++b;
    return b*b*b==n;
}
bool full(U n){
    if(n%4==2)return false;
    while((n&1)==0)n>>=1;
    for(size_t i=1;i<primes.size();i++){
        const auto &t=primes[i];
        U p=t.p;
        if(p*p*p*p*p>n)break;
        U v=n*t.inv;
        if(v>t.limit)continue;
        v*=t.inv;
        if(v>t.limit)return false;
        n=v;
        while(n*t.inv<=t.limit)n*=t.inv;
    }
    return shape(n);
}
Z total=0,hard=0,hits=0;
void screen(U x,U y,Z b,Z j,Z d){
    assert(x>0&&y>0&&x<(U(1)<<85)&&y<(U(1)<<85));
    total++;
    for(size_t i=0;i<120;i++)
        if(simple(x,primes[i])||simple(y,primes[i]))return;
    hard++;
    if(full(x)&&full(y)){
        hits++;
        std::printf("H %llu %llu %llu\n",(unsigned long long)d,(unsigned long long)b,(unsigned long long)j);
    }
}
int main(int argc,char**argv){
    assert(argc==5);
    Z lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10);
    Z d=std::atoi(argv[3]),k=std::atoi(argv[4]);
    assert(1<=lo&&lo<=hi&&hi<=END&&2<=d&&d<=5);
    assert((k==121&&d>=4)||(k==135&&d<4)||k==35);
    if(k!=35)assert(lo>=(1<<17));
    U cap=k==135?(U(11)<<64)+5786900394519447621ULL:(k==121?U(1630477228166597776ULL):U(185363));
    init();
    std::vector<bool> omit(hi-lo+1);
    for(Z p=2;p*p<=hi;p++){
        Z q=p*p;
        for(Z c=(lo+q-1)/q*q;c<=hi;c+=q)omit[c-lo]=true;
    }
    for(Z b=lo;b<=hi;b++){
        if(omit[b-lo]||std::gcd(b,d)!=1)continue;
        if(d==2&&(b%3==0||b%4!=3))continue;
        if(d==3&&b%4!=1)continue;
        U t=U(b)*b*b;
        Z maxj=Z(cap/t);
        assert(maxj<200000&&U(maxj)*t<=cap&&U(maxj+1)*t>cap);
        for(Z j=1;j<=maxj;j+=(d==5?1:2)){
            if(j%d==0||((d==2||d==3)&&j%3==0))continue;
            const U n=t*j*j;
            if(n<=d)continue;
            if(d==2)screen(n-3,n+2,b,j,d);
            if(d==3)screen(n-2,n+3,b,j,d);
            if(d==4)screen(n%4==1?n-1:n+5,n+4,b,j,d);
            if(d==5&&(n%4==0||n%4==3))screen(n%4==0?n+4:n+1,n+5,b,j,d);
        }
    }
    for(Z v:{lo,hi,d,k,total,hard,hits})std::printf("%llu ",(unsigned long long)v);
    std::puts("");
}
