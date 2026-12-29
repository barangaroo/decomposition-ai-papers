// Independent proof replay from flat/PROOF.md, sections 3-11, 2026-12-29 correction.
// clang++ -std=c++20 -O3 independent.cpp -o independent && ./independent
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
#ifdef NDEBUG
#error "Checks are mandatory"
#endif
using I = int64_t;
using W = __int128_t;
constexpr int prec = 35;
constexpr I ONE = I(1)<<prec, LIM = I(1)<<61;

// Closed dyadic intervals. Endpoint sums fit in 63 bits, products in 123.
// Multiplication uses the C++20 signed shift, division rounds by a remainder.
I narrow(W v) { assert(-LIM<v && v<LIM); return I(v); }
I down(W v) {return narrow(v>>prec);}
I up(W v) {return -down(-v);}
I quo(W n, I d) {assert(d>0); W q=n/d; return narrow(q-(n<q*d));}
struct B {
    I a,b;
    B(int n=0): a(narrow(W(n)*ONE)),b(a) {}
    B(I l,I u):a(l),b(u) {assert(-LIM<=a && a<=b && b<=LIM);}
};
B exact(I v){return {v,v};}
B lo(B x){return exact(x.a);}
B hi(B x){return exact(x.b);}
B rat(int n,int d){return {quo(W(n)*ONE,d),-quo(-W(n)*ONE,d)};}
B span(B x,B y){return {x.a,y.b};}
B operator+(B x,B y){return {x.a+y.a,x.b+y.b};}
B operator-(B x,B y){return {x.a-y.b,x.b-y.a};}
B operator*(B x,B y){
    if(x.a>=0 && y.a>=0) return {down(W(x.a)*y.a),up(W(x.b)*y.b)};
    W p=W(x.a)*y.a,q=W(x.a)*y.b,r=W(x.b)*y.a,s=W(x.b)*y.b;
    return {down(min({p,q,r,s})),up(max({p,q,r,s}))};
}
B operator/(B x,B y){
    assert(y.a>0);
    return {quo(W(x.a)*ONE,x.a>=0?y.b:y.a),-quo(-W(x.b)*ONE,x.b>=0?y.a:y.b)};
}
bool operator<(B x,B y){return x.b<y.a;}
bool operator>(B x,B y){return y<x;}
bool operator<=(B x,B y){return x.b<=y.a;}
bool operator>=(B x,B y){return y<=x;}
B small(B x,B y){return {min(x.a,y.a),min(x.b,y.b)};}
B big(B x,B y){return {max(x.a,y.a),max(x.b,y.b)};}
B pos(B x){return big(0,x);}
B sq(B x){
    if(x.a>=0 || x.b<=0) return x*x;
    return {0,up(max(W(x.a)*x.a,W(x.b)*x.b))};
}
B cube(B x){return sq(x)*x;}
B fourth(B x){return sq(sq(x));}
B eighth(B x){return sq(fourth(x));}
B sixth(B x){return sq(cube(x));}

// Integer Newton iteration from a power of two above the answer.
template<int k> I radical(I v,bool upper) {
    assert(v>=0 && (k==2 || v<(I(1)<<45)));
    if(!v)return 0;
    W n=W(v)<<((k-1)*prec);
    int bits=64-__builtin_clzll(static_cast<unsigned long long>(v))+(k-1)*prec;
    W a=W(1)<<((bits+k-1)/k);
    while(true){
        W y=(a*(k-1)+n/(k==2?a:a*a))/k;
        if(y>=a) break;
        a=y;
    }
    W p=k==2?a*a:a*a*a, b=a+1;
    assert(p<=n && n<(k==2?b*b:b*b*b));
    return narrow(a+(upper && p<n));
}
B root(B x){return {radical<2>(x.a,false),radical<2>(x.b,true)};}
B root3(B x){return {radical<3>(x.a,false),radical<3>(x.b,true)};}
B root8(B x){return root(root(root(x)));}

// Compute the two integer counts by inserting the next set bit ABOVE all
// previously inserted ones. No profile table. The largest input is 2^30.
struct Pair{W f,g;};
Pair counts(I n){
    assert(0<=n && n<=(I(1)<<30));
    W f=0,g=0,r=0;
    while(n){
        W k=n&-n; n&=n-1;
        f+=k*k*k*k+14*k*g;
        g+=k*k*k+6*k*r*r;
        r+=k;
    }
    return {f,g};
}
template<bool F> B profile(B x){
    constexpr int p=29, bits=(F?4:3)*p-prec;
    constexpr I unit=I(1)<<(prec-p);
    assert(x.a>=0 && x.b<=2*ONE);
    auto get=[](I n){auto z=counts(n);return F?z.f:z.g;};
    return {narrow(get(x.a/unit)>>bits),
            narrow((get((x.b+unit-1)/unit)+(W(1)<<bits)-1)>>bits)};
}
B f(B x){return profile<true>(x);}
B g(B x){return profile<false>(x);}
B chord(B y,int mesh){
    // Increasing profile, so interpolate at the upper evaluation point.
    I u=ONE/mesh, k=y.b/u;
    if(k*u==y.b)return f(hi(y));
    B q=exact((y.b-k*u)*mesh);
    return (1-q)*f(exact(k*u))+q*f(exact((k+1)*u));
}

// Bounds monotone in the caps and total masses, evaluated at upper endpoints.
B sat(B mass,B cap){
    I a=mass.b,d=cap.b;
    assert(a>=0 && d>=0);
    if(!d)return 0;
    W ex=W(d)*d*(a/d)+W(a%d)*(a%d);
    return exact(up(ex));
}
B paired(B xb,B yb,B ab){
    B a=hi(ab), x=small(hi(xb),a), y=small(hi(yb),a);
    assert(a>=0 && x>=0 && y>=0);
    if(x+x>=a && y+y>=a)return sq(a);
    auto val=[](B v,B w){
        B r=sq(v)+sq(w);
        if(!r.a)return 2*r; // 4v²w² <= r²
        return r+4*sq(v)*sq(w)/r;
    };
    return big(val(x,small(a-x,y)),val(small(a-y,x),y));
}
const B invbase=rat(854,1000);
B inverse(B J){
    J=hi(small(1,big(invbase,J)));
    return 1-4*J*(1-J)*sq(2*J-1);
}

// Rows of (19). Instead of differentiating a polynomial on a box, expand
// it in t. All eight quartics have globally positive second derivative.
struct Row {int n,a,b,c,d,k,l,j;};
const Row rows[]={
    {3,19,-49,63,-33,7,10,0}, {9,58,-154,210,-119,28,42,0},
    {5,33,-91,133,-84,21,35,0}, {2,16,-56,105,-84,21,42,0},
    {1,8,-28,56,-56,14,35,0}, {5,34,-98,154,-112,28,70,15},
    {1,8,-28,54,-48,12,36,9}, {1,8,-28,56,-56,14,50,15}
};
B quartic(Row R,B t){
    auto [n,a,b,c,d,k,l,j]=R;
    int p0=16*n-8*a-4*b-2*c-d,p1=8*a+8*b+6*c+4*d;
    int p2=-4*b-6*c-6*d,p3=2*c+4*d,p4=-d;
    assert(p4>0 && 36*p3*p3<96*p2*p4);
    return p0+t*(p1+t*(p2+t*(p3+t*p4)));
}
bool detect(B t,B u,B p,B H,B s){
    B T6; bool six=false;
    for(auto R: rows){
        if(R.j && !six){
            B h=hi(2/u-1), m=hi(sq(pos(1-2*s/u)));
            if(h>=7*m)break;
            int i=int(h.b/m.b);
            const int L[]={0,0,0,1,1,2,4,7}; assert(0<=i && i<7);
            B w=h-i*m;
            B triples=m*L[i]+w*(L[i+1]-L[i]);
            T6=16*sixth(hi(u)/2)*(1+3*sat(h,m)+6*sq(m)*triples);
            six=true;
        }
        B poly=big(quartic(R,lo(t)),quartic(R,hi(t)));
        if(R.n*p>poly+pos(2*R.k-R.l*u)*H+R.j*T6)return true;
    }
    return false;
}

// Mode 2. Use endpoints of the union as two unrelated closed cells.
bool least(B t,B s,B j,bool left){
    B u=1-t;
    if(2*s>u || j>1-s/u)return true;
    B a=pos(u-2*s), c=s*j, p=f(1+t);
    B H=(fourth(u)+sq(a)*u*(2-u))/2;
    if(hi(s)>rat(1,4))return detect(t,u,p,H,s);
    B v=t+s*(1-j), x=1-s-c,y=t+s;
    B beta=pos(y*(1-y)-c), l=pos(s*(1-j-s));
    B m=small(a,y), top;
    B z=rat(1,2)-t;
    if(left){
        B ell=pos(s*(1-j-s/u));
        B dev=root(2*z*ell/u);
        m=small(m,t*(1-s/u)+dev);
        top=t+z*s/u+dev/2;
    }
    B gb=small(g(hi(y)),small(sq(y)*v,fourth(y)+sat(beta,sq(m))));
    B ac=sat(4*c,small(sq(a),4*u*c))/2;
    B h1=(fourth(u)+fourth(a))/2+ac;
    H=small(H,(fourth(u)+sat(pos(u*(2-u)-4*c),sq(a)))/2+ac);
    H=small(H,h1+paired(m,s,a)*(beta+l));
    H=small(H,h1+gb-fourth(y)+(6*sq(m)+sq(s))*l);
    if(detect(t,u,p,H,s))return true;

    B DA=-8+s*(28+s*(-42+21*s));
    B df,dg;
    bool use_difference=!left || s<=z;
    if(use_difference){
        if(left){
            df=1;
            if(12*z<=1)df=1+z*(-7+z*(28+56*z));
            dg=small(4*sq(y),1-6*z+3*s+4*(3*z*(z-s)+sq(s)));
        }else{
            B k=y-rat(3,8);
            df=sq(k)*(28+8*k);
            dg=-6*z+3*s+4*sq(y-rat(1,2));
        }
        B err=28*sq(j)*(sq(x)+6*x*v+sq(v))+16*fourth(j)*sq(s);
        if(DA+df+14*((1-4*s)*dg-4*g(lo(t))+6*s*sq(v))+s*err<0)return true;
    }
    B A=small(1+s*DA,fourth(x)*inverse(big(sq(1-s),rat(1,2))/x));
    B B8=fourth(v);
    if(left)B8=B8*inverse(big(rat(1,4),big(sq(y),2*sq(top)))/v);
    if(use_difference)B8=small(B8,f(hi(t))+s*df);
    B M=small(root(pos(A*B8)),small((1-s)*gb,(1-4*s)*gb+6*sq(s*v)));
    return A+B8+14*M+16*fourth(c)+28*sq(c)*(root(pos(A))+6*root(pos(M))+root(pos(B8)))<p;
}

bool mutate=false;
bool narrow_band(B z,B lam,B j){
    B t=rat(1,2)-z,u=1-t,s=z*lam,v=t+s*(1-j);
    if(j>1-s/u)return true;
    B b=1-lam,d=-6+3*lam+4*z*(3*b+sq(lam)),g1=-1+z*(3-4*z);
    B R=lam*(28+s*(-42+21*s))+(mutate?93:-7)+z*(28+56*z)
        +14*(d*(1-4*s)-4*lam-4*g1+6*lam*sq(v))
        +lam*(28*sq(j)*(rat(5,4)+6/root(8))+16*fourth(j)*sq(s));
    if(R<0)return true;
    B k=1+t*lam/u-root(pos(2*lam*(1-j-s/u)/u));
    B d2=k*(1-z*k);
    B K=-1*g1-b/2+z*sq(b)*(rat(3,2)-2*z*b+sq(z*b))
        -d2/2+z*(sq(d2)+sq(d2-j*lam-z*sq(b)));
    return s*R-14*(1-4*s)*(lam*(1+z*d)-K)<0;
}

// Modes 3 and 4. All updates are necessary conditions on the same box.
bool complement(B z,B lam,B j,bool quarter){
    B b=quarter?rat(1,4):rat(1,8);
    B x=1+z,w=z*lam;
    if(j>1-w/x)return true;
    B d=1+z*(1-lam),h=d-w*j,a=pos(x-2*w);
    B D=21*(1+(1-z)*(2*z-cube(z)));
    if(z.a)D=small(D,(1-z)/z*(1+z*(14+z*(84+z*(-14+35*z)))));
    B H=b*D/(28-35*b*x);
    B J=-3+z*(3-z*(1-z));
    B U=hi(x*j);
    for(int n=0;n<14;++n){
        B C=w*(1-j)+6*h+8*j*U;
        B R=28*(sq(w)+3*sq(d)+11*d*w)+14*d*w+16*fourth(j)*sq(w)+336*x*j*U;
        B T=quarter?R/(56*(2-x)):big(C,R/112+(1-x/2)*C);
        H=small(H,T*w*lam);
        if(J+(4-2*x*b)*x*lam*d+2*j*lam*pos(sq(a)-4*w*U)>H)return true;
        if(J+lam*(4*x*d+sq(a)*(1+j)-b*sq(d)*(2*x-3*w)-w*C)>H)return true;
        B gap=(12-6*w)*(1-lam)+6*j*w*lam-8*j*lam*U;
        if(gap>lam*T || w*gap>H)return true;
        B E=w*(T+C)/(3*cube(1-3*w/4));
        if(quarter && w.a){
            B beta=pos(4*h-sq(d));
            B V=4*(1+6*sq(z)+fourth(z)-z*H-sq(w)*C)-fourth(d);
            if(V>fourth(a)){
                B denom=hi(beta-sq(a));
                if(denom<=0)return true;
                B M=small(root(V/hi(beta)),
                    (a+root((V-fourth(a))/denom))/2);
                if(M>d/root(2))E=small(E,(1-M)/w);
            }
        }
        if(E<0)return true;
        // At fixed E the bound increases with z and decreases with w.
        // Over 0 <= E <= E_hi it peaks at min(E_hi,1/(1+z_hi)).
        B e=small(hi(E),1/hi(x));
        B newU=hi(sq(root(pos(e*(1-lo(w)*e)))+
                     root(pos((1-e)*(hi(z)-lo(w)+lo(w)*e)))));
        if(newU>=U)break;
        U=newU;
    }
    return false;
}

bool large(B t,B s,B j,int mesh);
struct Domain {
    int mode,mesh=128;
    bool left=false;
    I leaves=0;
    int depth=0;
    bool exclude(B x,B y,B j)const{
        switch(mode){
            case 1:return large(x,y,j,mesh);
            case 2:return least(x,y,j,left);
            case 3:case 4:return complement(x,y,j,mode==4);
            case 5:return narrow_band(x,y,j);
            default:abort();
        }
    }
    void cover(array<B,3> box,int dep=0){
        if(exclude(box[0],box[1],box[2])){++leaves;depth=max(dep,depth);return;}
        array<int,3> weights;
        if(mode==1)weights={3,10,1};
        else if(mode==2)weights={5,16,1};
        else if(mode==5)weights={4,10,1};
        else weights={3,3,1};
        size_t axis=3;I longest=0;
        for(size_t i=0;i<3;++i){
            I w=box[i].b-box[i].a;
            if(w>1 && w*weights[i]>longest){axis=i;longest=w*weights[i];}
        }
        if(axis==3 || dep>=75){
            cerr<<"unresolved in mode "<<mode<<" denominator "<<ONE<<" mesh "<<mesh;
            for(B x:box)cerr<<" ["<<x.a<<","<<x.b<<"]";
            cerr<<endl;exit(1);
        }
        B r=box[axis];
        I m=(r.a+r.b)/2;
        assert(r.a<m && m<r.b);
        box[axis]={r.a,m};cover(box,dep+1);
        box[axis]={m,r.b};cover(box,dep+1);
    }
    void run(){
        B unit=span(0,1),half=span(0,rat(1,2));
        if(mode==1){
            for(mesh=2;mesh<=64;mesh*=2){
                for(int k=1;k<mesh;++k){
                    if(16*k<mesh || (mesh>16 && k%2==0))continue;
                    cover({rat(k,mesh),half,unit});
                }
            }
            mesh=128;
            for(int k=1;k<=15;++k)cover({span(rat(k,16),rat(k+1,16)),half,unit});
        }else if(mode==2){
            left=true;cover({span(rat(1,16),rat(31,64)),half,unit});
            left=false;cover({span(rat(1,2),rat(5,8)),half,unit});
        }else if(mode==3)cover({unit,unit,unit});
        else if(mode==4)cover({half,unit,unit});
        else if(mode==5)cover({span(0,rat(1,64)),span(0,rat(9,10)),unit});
        assert(leaves>0);
        cout<<"mode "<<mode<<" leaves "<<leaves<<" deepest "<<depth<<endl;
    }
};
// For nonnegative v <= P, maximize h v + sqrt(l (A-B v-v^2/r)).
// The ellipse's rightmost supporting point is bounded by Cauchy. At a
// feasible cap before that point, the derivative certifies an endpoint max.
B support(B r,B h,B l,B P,B A,B slope){
    assert(r>0 && h>0 && l>=0 && slope>=0 && P>0);
    A=hi(A);slope=lo(slope);
    B D=A-slope*P-sq(P)/r;
    if(D>=0 && 4*sq(h)*D>=l*sq(slope+2*P/r))return h*P+root(l*D);
    return root((r*sq(h)+l)*(A+r*sq(slope)/4))-r*h*slope/2;
}
B supporting_bound(B t,B s,B l,B P,int mesh){
    B r=1+hi(t),h=hi(1-s/r);l=hi(l);P=hi(P);
    B answer=support(r,h,l,P,1,0);
    if(2*t<=1){
        B low=support(r,h,l,1,1,0);
        B c=support(r,h,l,P,rat(94,100),0);
        auto line=[&](B base,B mult,B start){
            B best=support(r,h,l,P,base+mult*(1-start),0);
            for(int i=1;i<=4;++i){
                B w=rat(i,16),den=hi(t)-w;
                if((i*mesh)%16 || 128*den<1)continue;
                B A=base+mult*(hi(t)*root8(f(1+w))/den-start);
                best=small(best,support(r,h,l,P,A,mult*w/den));
            }
            return best;
        };
        B d=line(rat(94,100),rat(32,55),rat(925,1000));
        B e=line(rat(972,1000),rat(7,5),rat(98,100));
        answer=small(answer,big(big(low,c),big(d,e)));
    }
    return eighth(pos(answer));
}
// Prefix line counts on the nonzero binary labels, for (9b).
// Add the last label: each earlier label whose xor-mate is also
// earlier contributes half a line. Avoid floating-point logs.
constexpr auto lines=[](){
    array<int,33> a{};
    for(int n=1;n<=32;++n){
        a[n]=a[n-1];
        for(int x=1;x<n;++x)if(x<(x^n) && (x^n)<n)++a[n];
    }
    return a;
}();
static_assert(lines[7]==7 && lines[31]==155 && lines[32]==155);

// D=4 is the final test. D=8 can also succeed on nonterminal boxes.
// Separate counters ensure the new inequalities are actually exercised.
struct Detection { I fourth=0,six=0,pairs=0; };
Detection in4,in8;
I all_large=0;
bool bounded_register(int D,B r,B s,B c,B alpha,B mu,B m,B e,B G1,B p){
    assert(D==4 || D==8);
    Detection& used=(D==4?in4:in8);
    B X=pos(2-2*e-r+s);
    B v0=pos(D*(r-2*c)-sq(r)-sq(alpha));
    B C=sat(v0,sq(alpha));
    if(D==4)C=small(C,paired(X,s,alpha)*v0);
    B GD=small(G1,(fourth(r)+fourth(alpha)+C+sat(2*D*c,m))/D);
    if(fourth(GD)<cube(p)){++used.fourth;return true;}

    B q=r/D,W0=p/fourth(r);
    B mass=hi(1/q-1),limit=hi(mu);
    assert(limit<=1 && mass>=0);
    if(limit>0 && mass<32*limit){
        int n=int(mass.a/limit.a);
        assert(0<=n && n<32);
        B rest=mass-n*limit;
        B S=sat(mass,limit);
        B V=small(S,pos(GD/(cube(r)*q)-1));
        B T=sq(limit)*(limit*lines[n]+rest*(lines[n+1]-lines[n]));
        B rhs=sq(q)*(1+3*(limit*S+(1-limit)*V+2*T));
        if(W0>rhs){++used.six;return true;}
    }
    if(D!=4)return false;

    // In (9c) enclose the actual class cap M, retaining the lower
    // endpoint for v <= 2M and for the residual v-M.
    B b=small(X,alpha),h=small(s,alpha);
    B M0=2*big(sq(b)+sq(small(h,pos(alpha-b))),
               sq(h)+sq(small(b,pos(alpha-h))))/sq(r);
    B M=big(mu,small(2*mu,M0));
    B u=8*c/sq(r),v=pos(v0/sq(r));
    if(v<=2*M){
        auto A0=[&](B l){return sat(l,mu)+2*sq(mu)*pos(l-mu);};
        B G=big(A0(small(v,M))+A0(pos(v-M)),sat(v,mu)+2*sq(mu)*pos(v-2*mu));
        B rhs=sq(q)*(1+3*(sq(mu)+G+mu*sq(u)+(1-mu)*sat(u,m/sq(r))));
        if(W0>rhs){++used.pairs;return true;}
    }
    return false;
}

bool large(B t,B s,B j,int mesh){
    B r=1+t;
    if(4*s>=r || j>1-s/r)return true;
    B p=f(r),a=pos(r-2*s),c=s*j,u=1-j,y=s*u,x=r-s-c;
    B ell=pos(s*(u-s/r)),m=small(sq(a),4*r*c);
    B G1=g(hi(r-s))+sq(s)*(y+6*x)+2*c*m;
    if(fourth(G1)<cube(p))return true;
    B e=lo(big(pos(s-t),s/r-root(t*ell/r)));
    B mu=sq(pos(1-2*s/r)),g0=mu-2*(c/r)*pos(mu-4*c/r);
    B gamma16=g0+(1-mu)*r/16;
    if(fourth(gamma16)<cube(p/fourth(r))
       && bounded_register(8,r,s,c,a,mu,m,e,G1,p)
       && bounded_register(4,r,s,c,a,mu,m,e,G1,p)){
        ++all_large;return true;
    }
    B P=root8(p),eta=P+root(pos(sq(P)-1));
    B A=small(chord(r-s,mesh),eighth(pos(P-eta*e/2)));
    B J0=big(invbase,big(sq(r-s),1)/(2*x));
    A=small(A,fourth(x)*inverse(big(J0,sq(1-e)/x)));
    A=small(A,supporting_bound(t,s,ell,P,mesh));
    B sa=root(pos(A)),M=small(sa*sq(u),(r-s)*s*u),sm=root(pos(M));
    B G=hi(r*sq(j)),T=hi(1/r); // smallest a of the d_i
    if(mesh==4 && s.b){
        if(lo(u)>4*hi(s))return true;
        T=small(T,hi(1-lo(u)/(4*hi(s))));
    }
    B h=rat(1,16);
    while(2*h<=lo(t))h=h*2;
    assert(h<=t && t<=2*h && (h.a*mesh)%ONE==0);
    for(int n=0;n<16;++n){
        B R=sq(s)*(fourth(u)+16*fourth(j))+14*M+
            28*(small(sq(j)*sa,(r-s)*G)+6*s*small(sq(j)*sm,G)+sq(j*y));
        B b=lo(p-sq(s)*R);
        if(A<b)return true;
        if(12*s<=h && (84*h>R || 84*h*(t-h)>s*R))return true;
        if(b>0){
            B z=root8(b),den=4*eta*cube(z)*fourth(z);
            if(s*R<den)T=small(T,hi(s*R/den));
            if(s.a && 2*(P-z)<s*eta)T=small(T,hi(2*(P-z)/(s*eta)));
            B purity_low=lo(b/fourth(hi(x)));
            if(purity_low>rat(3,4)){
                B K=(1+root((1+root(4*purity_low-3))/2))/2;
                if(K>J0){
                    B upper=1-root(x*K);
                    if(upper<e)return true;
                    if(s.a && upper<s)T=small(T,hi(upper/s));
                }
            }
        }
        if(T<0 || e>s*T)return true;
        B first=T;
        if(2*lo(s)*T<=1)first=hi(T*(1-lo(s)*T));
        B w=small(first,hi(j)/hi(r));
        B update=hi(cube(root3(sq(w))+root3(hi(t)*sq(pos(hi(j)-w)))));
        if(update>=G)break;
        G=update;
    }
    return false;
}

int main(int argc,char** argv){
    if(argc==2 && string(argv[1])=="--mutate"){
        mutate=true;
        Domain{5}.run();
        return 0; // reaching here would mean the mutation survived
    }
    assert(argc==1);
    for(int m=1;m<=5;++m)Domain{m}.run();
    assert(in4.fourth+in4.six+in4.pairs==all_large);
    assert(in8.fourth+in8.six>=all_large);
    cout<<"simultaneous D>=16,8,4 exclusions "<<all_large
        <<", D=4 from (9), (9b), (9c): "<<in4.fourth<<", "<<in4.six<<", "<<in4.pairs
        <<", D=8 successful tests including nonterminal boxes: "<<in8.fourth<<", "<<in8.six<<endl;
    cout<<"all five modes exhausted"<<endl;
}
