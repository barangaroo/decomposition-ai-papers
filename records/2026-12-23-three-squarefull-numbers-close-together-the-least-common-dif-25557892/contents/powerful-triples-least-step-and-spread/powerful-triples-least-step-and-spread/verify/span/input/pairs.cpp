// Exact two-lattice test, including both orders above 2 and the simple-prime ideal.
// Adapted from the mathematics of OpenAI EMW §16. See ideal.md and search.md.
#ifdef NDEBUG
#error Assertions must stay on
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z=long long;
using H=__int128;
static_assert(sizeof(Z)==8 && sizeof(H)==16);
int l,D,bits,delta,tau,eps,rad;
Z b,B,V,lambda,base,smallLimit;
H limit,den,cap;
Z n_forms,n_short,n_visit,n_rays,n_pair,n_direct,n_hard;
Z narrow(H n){Z y=Z(n);assert(H(y)==n);return y;}
string digits(H n){
    assert(n>=0);
    if(n<10)return string(1,'0'+int(n));
    return digits(n/10)+char('0'+int(n%10));
}
template<int k> H pw(H x){
    if constexpr(k==2)return x*x;
    if constexpr(k==3)return x*x*x;
    if constexpr(k==5)return (x*x)*(x*x)*x;
}
template<int k> Z root(H x) {
    assert(x>=0&&x<(H(1)<<106));
    double t=double(x);
    double g=(k==2?sqrt(t):(k==3?cbrt(t):pow(t,.2)));
    assert(g>=0 && g<(k==2?0x1p54:(k==3?0x1p37:0x1p22)));
    Z r=Z(g);
    while(pw<k>(r)>x) --r;
    while(pw<k>(r+1)<=x) ++r;
    assert(r>=0 && pw<k>(r)<=x && x<pw<k>(r+1));
    return r;
}
struct Vec {H x,y;};
Vec operator+(Vec a,Vec c){return {a.x+c.x,a.y+c.y};}
Vec operator-(Vec z){return {-z.x,-z.y};}
Vec operator*(Vec a,H k){return {k*a.x,k*a.y};}
Vec operator*(Vec a,Vec c){
    return {a.x*c.x-V*a.y*c.y,a.x*c.y+a.y*c.x+delta*a.y*c.y};
}
Vec conjv(Vec z){return {z.x+delta*z.y,-z.y};}
H normv(Vec a){return a.x*a.x+delta*a.x*a.y+V*a.y*a.y;}
H doubled(Vec a,Vec c){return 2*(a.x*c.x+V*a.y*c.y)+delta*(a.y*c.x+a.x*c.y);}
struct Ideal{
    Z index;
    Vec h,v;
    Ideal bar()const {return {index,conjv(h),conjv(v)};}
};
Ideal simple(Z m,Z y){
    assert(m>0 && (y*y+delta*y+V)%m==0);
    return {m,{m,0},{y,1}};
}
Ideal operator*(const Ideal&i,const Ideal&j){
    Z ix=narrow(H(i.index)*j.index);
    array<Vec,4> gen={i.h*j.h,i.h*j.v,i.v*j.h,i.v*j.v};
    Vec v{0,0};
    for(auto z:gen){
        while(z.y!=0){
            Vec next=v+z*(-(v.y/z.y));
            v=z;
            z=next;
            z.x%=ix;
        }
        v.x%=ix;
        if(v.y==1||v.y==-1)break;
    }
    if(v.y<0)v=-v;
    assert(v.y>0&&ix%v.y==0);
    H a=ix/v.y;
    v.x%=a;
    for(auto z:gen){
        assert(z.y%v.y==0 && (z.x-(z.y/v.y)*v.x)%a==0);
    }
    return {ix,{a,0},v};
}
struct Rays{
    Vec vec[4];
    Z q[4],cross[3],index;
    explicit Rays(const Ideal&i){
        index=i.index;
        Vec a=i.h,c=i.v;
        while(true){
            H n=normv(a),m=normv(c);
            if(n>m){swap(a,c);swap(n,m);}
            assert(n>0);
            H p=doubled(a,c);
            if(p>0){c=-c;p=-p;}
            if(-p<=n)break;
            H k=(n-p)/(2*n);
            assert(k>0);
            c=c+a*k;
            assert(normv(c)<m);
        }
        vec[0]=a;vec[1]=a+c;vec[2]=c;vec[3]=-a;
        for(int j=0;j<=3;j++){
            H e=normv(vec[j]);assert(e>0&&e%index==0);
            q[j]=narrow(e/index);
            if(j<3){
                H v=doubled(vec[j],vec[j+1]);assert(v>=0&&v%index==0);
                cross[j]=narrow(v/index);
                H det=vec[j].x*vec[j+1].y-vec[j].y*vec[j+1].x;
                assert(det==index||det==-index);
            }
        }
    }
};
bool possible(H n){
    if(n<=D||n>limit||gcd(Z(n%D),Z(D))!=1||n%base!=0)return false;
    if((D&1)&&l!=2&&n%4!=0)return false;
    return true;
}
void hit(H n){
    if(!possible(n))return;
    assert(n%b==0 && pw<2>(root<2>(n/b))==n/b);
    ++n_pair;
    cout<<"P "<<b<<" "<<digits(n)<<"\n";
}
template<int k> struct Polynomial {
    Z u,v,c;
    array<Z,k+1> f;
    bool changes()const{
        bool a=false,d=false;
        for(Z x:f){a|=x>0;d|=x<0;}
        return a&&d;
    }
    bool worth(Z stop)const{return u+c+v<=stop&&changes();}
};
// Only recurse on a fork, continue iteratively along a single surviving branch.
template<int k> void cones(Polynomial<k> q,Z stop,H factor){
    while(q.worth(stop)){
        ++n_visit;
        Z m=q.u+q.v+q.c;
        Polynomial<k> left{q.u,m,2*q.u+q.c,{}},right{m,q.v,2*q.v+q.c,{}};
        auto r=q.f;
        for(int i=0;i<=k;i++){
            left.f[i]=r[0];
            right.f[k-i]=r[k-i];
            for(int j=0;j<k-i;j++)r[j]+=r[j+1];
        }
        if(r[0]==1||r[0]==-1)hit(factor*pw<k>(m)-D);
        if(left.worth(stop)){
            if(right.worth(stop))cones<k>(right,stop,factor);
            q=left;
        }else q=right;
    }
}
Z coefficient(Vec z){
    H a=tau*z.x+delta*z.y;
    assert(a%den==0);
    return narrow(a/den);
}
template<int k> void long_side(Vec y,Z m,const Rays& T){
    static_assert(k==2||k==3);
    ++n_short;
    H mfac=pw<5-k>(m);
    H factor=H(eps)*tau*tau*rad*mfac;
    Z stop=root<k>(cap/mfac);
    if(T.q[0]>stop)return;
    Vec wp=y*y;
    if(k==2)wp=wp*y;
    Z z[4]={};
    for(int j=0;j<3;j++)if(T.q[j]<=stop){
        ++n_rays;
        Vec v=T.vec[j],t=wp*v*v;
        if(k==3)t=t*v;
        z[j]=coefficient(t);
        if(z[j]==1||z[j]==-1)hit(factor*pw<k>(T.q[j])-D);
    }
    z[3]=k==2?z[0]:-z[0];
    for(int j=0;j<3;j++)if(T.q[j]+T.q[j+1]+T.cross[j]<=stop){
        Vec u=T.vec[j],v=T.vec[j+1],t=wp*u*v;
        Polynomial<k> q{T.q[j],T.q[j+1],T.cross[j],{}};
        q.f[0]=z[j];q.f[k]=z[j+1];
        if(k==2)q.f[1]=coefficient(t);
        else{q.f[1]=coefficient(t*u);q.f[2]=coefficient(t*v);}
        cones<k>(q,stop,factor);
    }
}
template<int k> void short_side(const Rays& X,const Rays& Y){
    if(X.q[0]>smallLimit)return;
    for(int j=0;j<3;j++){
        Z a=X.q[j],v=X.q[j+1],w=X.cross[j];
        for(Z u=1;u*u*a<=smallLimit;u++){
            Z t=u*u*a;
            Vec p=X.vec[j]*u;
            for(Z r=0;;r++){
                Z m=t+r*(r*v+u*w);
                if(m>smallLimit)break;
                if((tau==1&&!(m&1)) || gcd(m,B)!=1 || gcd(u,r)!=1)continue;
                long_side<k>(p+X.vec[j+1]*r,m,Y);
            }
        }
    }
}
void both(const Ideal& J,const Ideal& I,const Ideal& K) {
    ++n_forms;
    Ideal square=J*J;
    Rays T(K.bar()*square*J);
    Rays S(I*K*square.bar());
    den=H(D)*lambda*rad*rad*pw<3>(J.index)*pw<3>(J.index);
    short_side<3>(T,S);
    short_side<2>(S,T);
}
void lattice(int shift,int mult) {
    tau=shift;delta=tau-1;eps=mult;
    lambda=eps*D;
    assert((B+delta)%(tau*tau)==0);
    V=(B+delta)/(tau*tau);
    Ideal I=simple(D,delta*(D-1)/2);
    if(eps==2)I=I*simple(2,1);
    for(int pass=0;pass<=1;pass++){
        if(pass&&(l==1||B%l==0||(l==2&&tau==1)))continue;
        rad=pass?l:1;
        cap=(limit+D)/(eps*tau*tau*rad);
        smallLimit=root<5>(cap);
        for(Z y=0;y<rad;y++){
            Z nn=y*y+y*delta+V;
            if(nn%rad!=0||gcd(gcd(Z(rad),2*y+delta),nn/rad)!=1)continue;
            Ideal K=simple(rad,y);
            for(Z a=1;3*a*a*tau*tau<=4*B;a++)
                for(Z x=0;2*x+delta<=a;x++){
                    Z n=x*x+x*delta+V;
                    if(n%a||n/a<a||gcd(gcd(a,2*x+delta),n/a)!=1)continue;
                    both(simple(a,x),I,K);
                }
        }
    }
}

bool squarefree(Z n){
    for(Z i=2;i*i<=n;i++)if(n%(i*i)==0)return false;
    return true;
}
vector<Z> primes;
void sieve(Z n){
    vector<bool> comp(n+1);
    for(Z i=2;i<=n;i++)if(!comp[i]){
        primes.push_back(i);
        if(i*i<=n)for(Z j=i*i;j<=n;j+=i)comp[j]=true;
    }
}
bool full(Z y){
    assert(y>0);
    Z x=y;
    for(Z p:primes){
        if(p*p*p>x)break;
        if(x%p==0){
            x/=p;
            if(x%p&&p!=l)return false;
            while(x%p==0)x/=p;
        }
    }
    if(l>1)while(x%l==0)x/=l;
    return pw<2>(root<2>(x))==x;
}
void direct(){
    Z hi=narrow(limit);
    assert(hi+D<=pw<3>(Z(2200000)) && hi<=(Z(1)<<62));
    for(Z j=1;H(j)*j*base<=hi;j++){
        Z n=narrow(j*j*base);
        if(!possible(n))continue;
        ++n_direct;
        // Simultaneously reject simple divisors on either side.
        bool ok=true;
        for(Z p:primes){
            if(p>2000)break;
            if(p==l)continue;
            if(((n+D)%p==0&&(n+D)%(p*p)!=0)||((n-D)%p==0&&(n-D)%(p*p)!=0)){
                ok=false;break;
            }
        }
        if(ok){
            ++n_hard;
            if(full(n+D)&&full(n-D))hit(n);
        }
    }
}
int main(int argc,char** argv){
    assert(argc==7);
    l=atoi(argv[1]);D=atoi(argv[2]);bits=atoi(argv[3]);
    int lo=atoi(argv[4]),hi=atoi(argv[5]),split=atoi(argv[6]);
    assert(1<=l&&l<=3&&D>=1&&l*l*D<=24&&bits>=1&&bits<=104);
    assert(1<=lo&&lo<=hi&&hi<=500000&&split>=1);
    if(hi>=split)sieve(2200000);
    for(b=lo;b<=hi;b++){
        if(gcd(b,Z(D))!=1||!squarefree(b))continue;
        Z b0=b/gcd(b,Z(l));
        base=b*b0*b0;
        limit=(H(1)<<bits)/pw<3>(b0);
        if(limit<base)continue;
        B=b*D;
        if(b>=split)direct();
        else {
            lattice(1,1);
            if(l==2&&B%2==1){
                if(B%4==1)lattice(1,2);
                else lattice(2,1);
            }
        }
    }
    cout<<"C "<<l<<" "<<D<<" "<<bits<<" "<<lo<<" "<<hi<<" "<<split<<" "<<n_forms<<" "<<n_short<<" "<<n_rays<<" "<<n_visit<<" "<<n_direct<<" "<<n_hard<<" "<<n_pair<<"\n";
}
