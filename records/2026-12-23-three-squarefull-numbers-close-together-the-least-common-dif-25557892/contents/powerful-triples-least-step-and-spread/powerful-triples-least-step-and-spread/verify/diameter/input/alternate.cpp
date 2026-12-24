// Second implementation of the reduction in ideal.md. Integer roots, lattice
// saturation, two rectangular quadrants and ordinary polynomial coefficients.
#ifdef NDEBUG
#error Need assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>
namespace check {
using number=__int128_t;
using word=int64_t;
using W=uint64_t;
word small(number t) {word a=t; assert(number(a)==t); return a;}
number sq(number x){return x*x;}
number cube(number x){return x*x*x;}
number ab(number x){return x<0?-x:x;}
number divexact(number x,number y){
    assert(y>0);
    number z=x/y;
    assert(z*y==x);return z;
}
template<int power> word root(number v){
    assert(0<=v&&v<(number(1)<<106));
    word x=0;
    for(word j=word(1)<<(power==2?53:(power==3?36:22));j>0;j/=2){
        number y=x+j,t=y*y;
        if constexpr(power==3)t*=y;
        if constexpr(power==5)t*=t*y;
        if(t<=v)x+=j;
    }
    return x;
}
std::string integer(number x){
    assert(x>=0);
    return (x<10?std::string():integer(x/10))+char('0'+x%10);
}
word l,d,H,b,B,tau,even,r;
word lattices=0,shorts=0,edges=0,mid=0,centers=0,passed=0,emitted=0;
number L,maxN,base,normfactor,normalizer;
struct Point{number a,b;};
Point neg(Point x){return {-x.a,-x.b};}
Point bar(Point x){return {x.a,-x.b};}
Point add(Point x,Point y){return {x.a+y.a,x.b+y.b};}
Point scale(Point x,number a){return {x.a*a,x.b*a};}
Point product(Point x,Point y){
    return {divexact(x.a*y.a-B*x.b*y.b,tau),divexact(x.b*y.a+x.a*y.b,tau)};
}
number area(Point x,Point y){return x.a*y.b-x.b*y.a;}
number dot(Point x,Point y){return x.a*y.a+B*x.b*y.b;}
number nearest(number n,number m){
    if(m<0){m=-m;n=-n;}
    assert(m>0);
    return n<0?-((-n+m/2)/m):(n+m/2)/m;
}
struct Generators{
    Point x[32]; int count=1;
    Generators(){x[0]={tau,0};}
    void times(Point a,Point c){
        assert(count<=16);
        for(int j=0;j<count;j++){
            x[j+count]=product(x[j],c);
            x[j]=product(x[j],a);
        }
        count*=2;
    }
};
struct Form{
    Point u,v;
    word A,B2,C;
    Form(const Generators&g, number index){
        u=g.x[0];v=g.x[1];
        // Include generators until the determinant is the required lattice index.
        number want=tau*index;
        while(ab(area(u,v))!=want){
            number det=area(u,v);assert(ab(det)>want&&det%want==0);
            bool moved=false;
            for(int j=0;j<g.count;j++){
                Point p=g.x[j];
                number a=area(p,v),c=area(u,p);
                if(a%det==0&&c%det==0)continue;
                p=add(p,add(scale(u,-nearest(a,det)),scale(v,-nearest(c,det))));
                if(area(u,p))v=p;else u=p;
                assert(area(u,v)!=0&&ab(area(u,v))*2<=ab(det));
                moved=true;break;
            }
            assert(moved);
        }
        for(int j=0;j<g.count;j++){
            assert(area(g.x[j],v)%want==0&&area(u,g.x[j])%want==0);
        }
        for(;;){
            if(dot(u,u)>dot(v,v))std::swap(u,v);
            if(2*ab(dot(u,v))<=dot(u,u))break;
            v=add(v,scale(u,-nearest(dot(u,v),dot(u,u))));
        }
        index*=tau*tau;
        A=small(divexact(dot(u,u),index));
        B2=small(divexact(2*dot(u,v),index));
        C=small(divexact(dot(v,v),index));
        assert(0<A&&A<=C&&ab(B2)<=A);
        assert((4*number(A)*C-sq(B2))*tau*tau==4*B);
    }
};
void emit(number n){
    if(n<=d||n>maxN||n%base||std::gcd(small(n%d),d)!=1)return;
    if(l!=2&&d%2&&n%4)return;
    assert(n%b==0&&sq(root<2>(n/b))==n/b);
    emitted++;
    std::printf("P %lld %s\n",(long long)b,integer(n).c_str());
}
// F(u*x+v*y)=a*x^r+b*x^(r-1)y+c*x^(r-2)y^2+e*y^3 (e=0 in degree two).
struct Coeff{
    word a,b,c,e;
    bool signed_change()const{
        return (a<0||b<0||c<0||e<0)&&(a>0||b>0||c>0||e>0);
    }
};
struct Ray{word x,y;};
struct Cell{Coeff f;Ray u,v;};
template<int k> void sector(const Form&Q,word stop,number factor,Coeff f,word sign){
    if(sign<0){f.b=-f.b;f.e=-f.e;}
    if(!f.signed_change()||Q.A+Q.C>2*stop)return;
    // Coordinates are positive in a half-plane. For a primitive interior
    // solution follow mediants. The diagonal lower form is monotone.
    Cell box{{f},{1,0},{0,1}};
    Cell stack[128];int size=0;
    for(;;){
        Ray u=box.u,v=box.v;
        Ray m{u.x+v.x,u.y+v.y};
        if(Q.A*sq(m.x)+Q.C*sq(m.y)<=2*stop){
            mid++;
            auto [a,b1,c,e]=box.f;
            word z=a+b1+c+e;
            if(z==1||z==-1){
                word t=small(Q.A*sq(m.x)+Q.C*sq(m.y)+sign*number(Q.B2)*m.x*m.y);
                assert(t>0);
                if(t<=stop)emit(factor*(k==2?sq(t):cube(t))-d);
            }
            Coeff left,right;
            if constexpr(k==2){
                left={a,2*a+b1,z,0};
                right={z,b1+2*c,c,0};
            }else{
                left={a,3*a+b1,3*a+2*b1+c,z};
                right={z,b1+2*c+3*e,c+3*e,e};
            }
            bool rgt=right.signed_change();
            if(left.signed_change()){
                if(rgt){assert(size<128);stack[size++]={right,m,v};}
                box={left,u,m};continue;
            }
            if(rgt){box={right,m,v};continue;}
        }
        if(!size)break;
        box=stack[--size];
    }
}
word projection(Point z){return small(divexact(z.a,normalizer));}
template<int k> void solve(Point fixed,word m,const Form&Q){
    shorts++;
    number mult=k==2?cube(m):sq(m);
    word stop=root<k>(L/mult);
    if(Q.A>2*stop)return;
    number factor=normfactor*mult;
    // Evaluate F at endpoints and at their sum (and difference for the cubic).
    auto eval=[fixed](Point p){
        Point z=product(product(fixed,p),p);
        if constexpr(k==3)z=product(z,p);
        return projection(z);
    };
    word a=eval(Q.u);
    ++edges;
    if(Q.A<=stop&&(a==1||a==-1))emit(factor*(k==2?sq(Q.A):cube(Q.A))-d);
    if(Q.C>2*stop)return;
    word e=eval(Q.v);
    ++edges;
    if(Q.C<=stop&&(e==1||e==-1))emit(factor*(k==2?sq(Q.C):cube(Q.C))-d);
    if(Q.A+Q.C>2*stop)return;
    word m1=eval(add(Q.u,Q.v));
    Coeff poly;
    if constexpr(k==2)poly={a,m1-a-e,e,0};
    else{
        word m2=eval(add(Q.u,neg(Q.v)));
        assert((m1-m2)%2==0);
        poly={a,(m1-m2)/2-e,(m1+m2)/2-a,e};
    }
    for(word sign:{1,-1})sector<k>(Q,stop,factor,poly,sign);
}
template<int k> void list(const Form&q,const Form&dual,word cut){
    // y>=1 with either sign of x plus the positive x-axis.
    for(word y=0;y*y*q.C<=2*cut;y++){
        for(word j=(y==0?1:0);q.A*j*j+q.C*y*y<=2*cut;j++){
            if(std::gcd(j,y)!=1)continue;
            for(int s:{1,-1}){
                if(s<0&&(j==0||y==0))continue;
                word x=s*j;
                word m=q.A*x*x+q.B2*x*y+q.C*y*y;
                assert(m>0);
                if(m>cut||std::gcd(m,B)>1)continue;
                Point p=add(scale(q.u,x),scale(q.v,y));
                Point f=product(p,p);
                if(k==2)f=product(f,p);
                solve<k>(f,m,dual);
            }
        }
    }
}
void ideals(word a,word x,word y,word cut){
    lattices++;
    Point h{tau*a,0},j{x,1},t{tau*r,0},z{y,1};
    Generators g,s;
    for(int i=0;i<3;i++)g.times(h,j);
    for(int i=0;i<2;i++)s.times(h,bar(j));
    if(r>1){g.times(t,bar(z));s.times(t,z);}
    if(even==2)s.times({2*d,0},{d,1});
    else if(tau==2)s.times({2*d,0},{d,1});
    else if(d!=1)s.times({d,0},{0,1});
    Form P(g,r*cube(a)),Q(s,d*even*r*sq(a));
    normalizer=d*d*even*sq(r)*sq(cube(a));
    list<2>(Q,P,cut);
    list<3>(P,Q,cut);
}
void cover(){
    normfactor=even*tau*tau*r;
    L=(maxN+d)/normfactor;
    word cut=root<5>(L);
    // x/tau is the real part of the second reduced generator.
    word bound=root<2>(4*B/(3*tau*tau));
    for(word x=tau-1;x<=bound;x+=tau){
        word J=(x*x+B)/(tau*tau);
        assert(J*tau*tau==x*x+B);
        for(word a=std::max(word(1),x);a*a<=J&&a<=bound;a++){
            if(J%a||std::gcd(std::gcd(a,2*x/tau),J/a)!=1)continue;
            for(word y=tau-1;y<tau*r;y+=tau){
                if((y*y+B)%(r*tau*tau))continue;
                if(std::gcd(std::gcd(r,2*y/tau),(y*y+B)/(r*tau*tau))!=1)continue;
                ideals(a,x,y,cut);
            }
        }
    }
}
struct Test{W p,inverse,threshold;};
std::vector<Test> tests;
void build(){
    const W z=2200000;
    std::vector<bool> prime(z,true);
    for(W p=3;p<z;p+=2)if(prime[p]){
        if(p*p<z)for(W q=p*p;q<z;q+=2*p)prime[q]=false;
        W v=1;
        for(int i=0;i<6;i++)v*=2-v*p;
        assert(v*p==1);
        tests.push_back({p,v,W(-1)/p});
    }
}
bool check_upper(W n){
    if(l>1)while(n%W(l)==0)n/=W(l);
    if(n%4==2)return false;
    while(!(n&1))n>>=1;
    for(auto t:tests){
        if(t.p*t.p*t.p>n)break;
        W q=n*t.inverse;
        if(q>t.threshold)continue;
        if(q%t.p)return false;
        n=q/t.p;
        while(n%t.p==0)n/=t.p;
    }
    ++passed;
    return sq(root<2>(n))==n;
}
void scan(){
    assert(maxN+d<=(number(1)<<63));
    word maxj=root<2>(maxN/base);
    for(word j=1;j<=maxj;j++){
        number n=base*sq(j);
        ++centers;
        if(check_upper(W(n+d)))emit(n);
    }
}
void main_part(char**arg){
    l=std::atoi(arg[1]);d=std::atoi(arg[2]);H=std::atoi(arg[3]);
    word lo=std::atoi(arg[4]),hi=std::atoi(arg[5]),limit=std::atoi(arg[6]);
    assert(l>=1&&l<=3&&d>0&&d*l*l<=24&&H>0&&H<=104&&limit>0);
    assert(1<=lo&&lo<=hi&&hi<=500000);
    if(hi>=limit)build();
    std::vector<bool> sf(hi+1,true);
    for(word a=2;a*a<=hi;a++)for(word v=a*a;v<=hi;v+=a*a)sf[v]=false;
    for(b=lo;b<=hi;b++)if(sf[b]&&std::gcd(b,d)==1){
        word b0=b/(b%l==0?l:1);
        base=b*sq(b0);
        maxN=(number(1)<<H)/cube(b0);
        if(maxN<base)continue;
        B=b*d;
        if(b>=limit){scan();continue;}
        tau=even=r=1;cover();
        if(l==3&&B%3){r=3;cover();}
        if(l==2&&B%2){
            if(B%4==1){even=2;cover();}
            else{tau=2;cover();r=2;cover();}
        }
    }
    std::printf("C");
    for(word a:{l,d,H,lo,hi,limit,lattices,shorts,edges,mid,centers,passed,emitted})
        std::printf(" %lld",(long long)a);
    std::puts("");
}
} // namespace check
int main(int argc,char**argv){assert(argc==7);check::main_part(argv);}
