// Exact dyadic interval comparisons in PROOF.md. Compile with assertions and -ftrapv.
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Z = int64_t;
using W = __int128_t;
constexpr Z L=40, ONE=Z(1)<<L;
static Z fit(W a) {
    assert(a<=(W(1)<<61) && a>=-(W(1)<<61));
    return Z(a);
}
// All endpoints are integer multiples of 1/ONE. Division rounds down (floor).
static Z divlo(W a, Z b) {
    assert(b>0);
    return fit(a>=0 ? a/b : -((-a+b-1)/b));
}
static Z mlo(Z a,Z b) { W v=W(a)*b; return fit(v>=0?v/ONE:-((-v+ONE-1)/ONE)); }
static Z mhi(Z a,Z b) { return -mlo(-a,b); }
static Z sq0(Z n,bool up) {
    assert(n>=0);
    W v=W(n)*ONE;
    Z r=Z(sqrt(double(v)));
    while (W(r)*r>v) --r;
    while (W(r+1)*(r+1)<=v) ++r;
    assert(r>=0 && W(r)*r<=v && W(r+1)*(r+1)>v);
    return r+(up && W(r)*r<v);
}
static W cube0(Z a) {assert(0<=a && a<5*ONE); return W(a)*a*a;}
static Z cb0(Z n,bool up) {
    assert(n>=0 && n<=64*ONE);
    W v=W(n)*ONE*ONE;
    Z r=Z(cbrt(double(v)));
    while (cube0(r)>v) --r;
    while (cube0(r+1)<=v) ++r;
    assert(cube0(r)<=v && cube0(r+1)>v);
    return r+(up && cube0(r)<v);
}
struct I {
    Z l,h;
    I(Z a=0):l(fit(W(a)*ONE)),h(l){}
    I(Z a,Z b):l(a),h(b){assert(a<=b && a>=-(Z(1)<<61) && b<=(Z(1)<<61));}
    static I at(Z a){return I(a,a);}
    I lo()const{return at(l);}
    I hi()const{return at(h);}
    friend I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
    friend I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
    friend I operator-(I a){return {-a.h,-a.l};}
    friend I operator*(I a,I b){
        if (a.l>=0 && b.l>=0) return {mlo(a.l,b.l),mhi(a.h,b.h)};
        W ll=W(a.l)*b.l,lh=W(a.l)*b.h,hl=W(a.h)*b.l,hh=W(a.h)*b.h;
        return {divlo(min(min(ll,lh),min(hl,hh)),ONE),
               -divlo(-max(max(ll,lh),max(hl,hh)),ONE)};
    }
    friend I operator/(I a,I b){
        assert(b.l>0);
        return {divlo(W(a.l)*ONE,a.l<0?b.l:b.h),-divlo(-W(a.h)*ONE,a.h<0?b.h:b.l)};
    }
    friend ostream& operator<<(ostream& o,I a){return o<<"["<<double(a.l)/ONE<<","<<double(a.h)/ONE<<"]";}
};
I rat(Z a,Z b){return I(a)/b;}
I mn(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I mx(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
I pos(I a){return mx(0,a);}
I sq(I a){
    if (a.l>=0) return a*a;
    if (a.h<=0) return a*a;
    return {0,max(mhi(a.l,a.l),mhi(a.h,a.h))};
}
I cb(I a){return sq(a)*a;}
I p4(I a){return sq(sq(a));}
I p8(I a){return sq(p4(a));}
I rt(I a){return {sq0(max(Z(0),a.l),0),sq0(max(Z(0),a.h),1)};}
I rt3(I a){return {cb0(max(Z(0),a.l),0),cb0(max(Z(0),a.h),1)};}
I rt4(I a){return rt(rt(a));}
I rt8(I a){return rt(rt4(a));}
bool gt(I a,I b){return a.l>b.h;}
bool lt(I a,I b){return a.h<b.l;}

struct Box {I t,s,c; Z grid;};
struct Stats {uint64_t leaves=0; int depth=0;};
bool debug_box=false;
bool test(Box box,int mode);
static int limdepth=100;
static uint64_t limcount=30000000;
void prove(Box box,Stats& st,int mode,int level=0){
    if(test(box,mode)) {
        ++st.leaves; st.depth=max(st.depth,level);
        assert(st.leaves<limcount);
        return;
    }
    I *axis=&box.t;
    Z w=(box.t.h-box.t.l);
    auto prefer=[&](I& a,Z m){Z width=(a.h-a.l)*m; if(width>w && a.h-a.l>=2){axis=&a;w=width;}};
    if(mode==3 || mode==4) {
        w*=2;prefer(box.s,2); prefer(box.c,1);
    } else if(mode==1) {
        w*=2;prefer(box.s,8);prefer(box.c,1);
    } else {
        w*=3;prefer(box.s,12);prefer(box.c,1);
    }
    if(level>=limdepth || axis->h-axis->l<2) {
        cerr.precision(15);
        cerr<<"Unresolved "<<mode<<" level "<<level<<" grid "<<box.grid<<" "<<box.t<<" "<<box.s<<" "<<box.c<<endl;
        debug_box=true; test(box,mode);
        exit(2);
    }
    Z m=axis->l+(axis->h-axis->l)/2,h=axis->h,l=axis->l;
    *axis=I(l,m); prove(box,st,mode,level+1);
    *axis=I(m,h); prove(box,st,mode,level+1);
}
const I unit(0,ONE);

// The smaller complementary projection in the high-density range.
bool holes(Box box,bool quarter) {
    I z=box.t,l=box.s,j=box.c,x=1+z,b=quarter?rat(1,4):rat(1,8);
    I w=l*z,d=x-w,a=x-2*w;
    if (gt(w,x/2) || gt(j,1-w/x)) return true;
    j=mn(j,1-w/x);
    I h=d-j*w;
    I G=1+6*sq(z)+p4(z);
    I D=21*(1+2*z*(1-z)-(1-z)*cb(z));
    if (z.l>=ONE/4) D=mn(D,(1-z)*(35*p4(z)-14*cb(z)+84*sq(z)+14*z+1)/z);
    I maxd=(b*D/(28-35*x*b)).hi();
    I init=-3+z*(3-z*(1-z));
    I basic=init+(4-2*x*b)*x*l*d;
    if(gt(basic,maxd)) return true;
    I Acap=init+l*(4*x*d+sq(a)*(1+j)-b*sq(d)*(2*x-3*w));
    I U=(x*j).hi();
    for (int k=0;k<10;++k) {
        I m=mn(sq(a),4*w*U);
        I cap=basic+2*j*l*pos(sq(a)-m);
        if (gt(cap,maxd)) return true;
        I add=(w*(1-j)+6*h+8*j*U).hi();
        I second=Acap-w*l*add;
        if (gt(second,maxd)) return true;
        I loss=28*(sq(w)+3*sq(d)+11*w*d)+14*d*w+16*p4(j)*sq(w)+336*x*j*U;
        I rhs=(quarter ? loss/(56*(2-x)) : mx(add,loss/112+(1-x/2)*add)).hi();
        I test1=(12-6*w)*(1-l)+6*j*w*l-8*j*l*U;
        I high=mn(maxd,w*l*rhs).hi();
        if(gt(test1,l*rhs) || gt(cap,high) || gt(second,high) || gt(w*test1,high)) return true;
        I E=mn(1/x,w*(rhs+add)/(3*cb(1-3*w/4))).hi();
        if (quarter && z.l>=ONE/64) {
            I beta=4*h-sq(d);
            I V=4*(G-z*high-sq(w)*add)-p4(d);
            if (gt(V,p4(a)) && beta.l>0 && gt(a,0)) {
                if(lt(beta,sq(a))) return true;
                I M=rt(pos(V)/beta);
                if(gt(beta,sq(a))) M=mn(M,(a+rt(pos(V-p4(a))/(beta-sq(a))))/2);
                else M=mn(M,(a+rt(pos(V-p4(a))/beta))/2);
                if(gt(M,d/rt(2))) {
                    if(gt(M,1))return true;
                    if(w.l>0) E=mn(E,pos(1-M)/w).hi();
                }
            }
        }
        E=mn(1/x,E);
        I e=w*E;
        // The two-group upper envelope increases up to E=1/x.
        I U2=sq(rt(E*pos(1-e))+rt(pos(1-E)*pos(z-w+e)));
        if(debug_box) cerr<<k<<" z "<<z<<" cap "<<cap<<" ha "<<second<<" high "<<high<<" test1 "<<test1
                          <<" need "<<l*rhs<<" U "<<U<<" E "<<E<<" U2 "<<U2<<endl;
        if (U2.h>=U.h) return false;
        U=U2.hi();
    }
    return false;
}
// The narrow corner t = 1/2-z from below. Divide changes by sz, or by z.
bool corner(Box box) {
    I z=box.t,l=box.s,j=box.c;
    I s=l*z,u=rat(1,2)+z,t=1-u;
    if (gt(j,1-s/u)) return true;
    I y=1-l,v=t+s*(1-j);
    I Dg=-6+3*l+4*z*(3-3*l+sq(l));
    I g1=-1+3*z-4*sq(z);
    I cost=28*sq(j)*(1+6/rt(8)+rat(1,4))+16*p4(j)*sq(s);
    I R=l*(28-42*s+21*sq(s))-7+28*z+56*sq(z)
        +14*(Dg*(1-4*s)-4*l-4*g1+6*l*sq(v))+l*cost;
    if (lt(R,0)) return true;
    I k=1+(t/u)*l-rt(2*l*(1-j-s/u)/u);
    I D=k*(1-z*k);
    I K=-y/2+3*z*sq(y)/2-2*sq(z)*cb(y)+cb(z)*p4(y)-D/2
        +z*sq(D)+z*sq(D-j*l-z*sq(y))+1-3*z+4*sq(z);
    I R2=R*l*z-14*(1-4*s)*(l*(1+z*Dg)-K);
    if (debug_box) cerr<<"R "<<R<<" R2 "<<R2<<endl;
    return lt(R2,0);
}

// Continuous dyadic extensions. Use a cached mesh with directed endpoint rounding.
constexpr int bits=16, width=1<<bits;
constexpr Z step=ONE/width;
struct Profile {I g,f;};
Profile table[2*width+1];
void fill_table(){
    vector<W> g(2*width+1),f(g.size());
    W dg=W(width)*width*width/ONE, df=dg*width;
    for(int i=1,u=1;i<=2*width;++i){
        if(i==2*u) u=i;
        int v=i-u;
        g[i]=W(u)*u*u+6*W(u)*v*v+g[v];
        f[i]=W(u)*u*u*u+14*W(u)*g[v]+f[v];
        table[i]={{fit(g[i]/dg),fit((g[i]+dg-1)/dg)},
                  {fit(f[i]/df),fit((f[i]+df-1)/df)}};
    }
}
Profile at_point(Z a){
    assert(0<=a && a<=2*ONE);
    if(a%step==0) return table[a/step];
    if(a<step) return {{0,1},{0,1}};
    Z b=Z(1)<<(63-__builtin_clzll(a));
    I x=I::at(b),y=I::at(a-b);
    Profile v=at_point(a-b);
    return {cb(x)+6*x*sq(y)+v.g,p4(x)+14*x*v.g+v.f};
}
Profile profile(I a) {
    Profile l=at_point(max(Z(0),a.l)),h=at_point(max(Z(0),a.h));
    return {{l.g.l,h.g.h},{l.f.l,h.f.h}};
}

// Maximum sum of squares at fixed total and upper cap.
I squares(I mass,I cap) {
    I m=pos(cap).hi(),h=pos(mass).hi();
    if (m.l==0 || m.l<=h.l/1024) return (m*h).hi();
    Z n=h.h/m.h;
    return (n*sq(m)+sq(h-n*m)).hi();
}
I pair_ratio(I a,I b) {
    a=a.hi(); b=b.hi();
    I h=sq(a)+sq(b);
    if (h.l==0) return sq(a+b).hi();
    return mn(sq(a+b),h+4*sq(a)*sq(b)/h).hi();
}
I paircap(I x,I y,I alpha) {
    alpha=pos(alpha).hi();
    x=mn(alpha,pos(x)).hi();y=mn(alpha,pos(y)).hi();
    if (2*min(x.h,y.h)>=alpha.h) return sq(alpha).hi();
    return mx(pair_ratio(x,mn(alpha-x,y)),pair_ratio(mn(alpha-y,x),y));
}
I inverse(I j) {
    I x=mn(1,mx(rat(854,1000),j)).hi();
    return mn(1,1-4*x*(1-x)*sq(2*x-1)).hi();
}
// The LP upper estimates of patterns.py. H is a bound for the plane
// moment. Six is a bound on the probability of the six-site test.
bool dual_test(I t,I p,I H,I alpha) {
    constexpr int rows[][8]={{3,19,-49,63,-33,7,10,0},{9,58,-154,210,-119,28,42,0},
                             {5,33,-91,133,-84,21,35,0},{2,16,-56,105,-84,21,42,0},
                             {1,8,-28,56,-56,14,35,0},{5,34,-98,154,-112,28,70,15},
                             {1,8,-28,54,-48,12,36,9},{1,8,-28,56,-56,14,50,15}};
    I u=1-t,q=u/2;
    I q0=I::at((q.l+q.h)/2);
    I six;
    for(auto& r:rows) {
        auto [den,a,b,c,d,k,l,j]=r;
        if(j==15) {
            // Concentrate the complete cubic, including the repeated-index terms.
            I m=mn(1,sq(alpha.hi()/u.lo())).hi(),h=(2/u-1).hi();
            if(m.l==0 || h.h>=7*m.l) return false;
            Z n=h.h/m.l;
            constexpr int lines[]={0,0,0,1,1,2,4,7};
            I rem=h-n*m;
            I tr=1+3*squares(h,m)+6*sq(m)*(m*lines[n]+rem*(lines[n+1]-lines[n]));
            six=(tr*p4(q)*sq(q)).hi();
        }
        I val=den-q0*(a+q0*(b+q0*(c+q0*d)));
        I deriv=-a-q*(2*b+q*(3*c+q*4*d));
        I up=val+deriv*(q-q0)+pos(k-l*q)*H/8+j*six;
        if(lt(up,den*p/16)) return true;
    }
    return false;
}
bool balanced(Box box) {
    I t=box.t,u=1-t,s=box.s,j=box.c;
    if(gt(2*s,u) || gt(j,1-s/u)) return true;
    s=mn(s,u/2);j=mn(j,1-s/u);
    I c=s*j,ell=pos(s*(1-j-s/u));
    I alpha=pos(u-2*s),x=1-s-c,v=t+s*(1-j),y=t+s;
    Profile zt=profile(t);
    I g=zt.g,f=zt.f,p=1+14*g+f;
    I H=(p4(u)+sq(alpha)*(2*u-sq(u)))/2;
    if (dual_test(t,p,H,alpha)) return true;
    if(s.h>ONE/4) return false;
    bool below=t.h<=ONE/2;
    I z=rat(1,2)-t,dA=-8+s*(28-42*s+21*sq(s));
    I A=mn(p4(x),1+s*dA);
    I rootA=mn(1,sq(x)),rootB=sq(v);
    I Z=28*sq(j)*(rootA+6*x*v+rootB)+16*p4(j)*sq(s);
    bool by_diff=!below || s.h<=z.l;
    I df=1,dg=4*sq(y);
    if(below) {
        if(z.h*12<=ONE) df=mn(df,1-7*z+28*sq(z)+56*cb(z));
        if(by_diff) dg=mn(dg,1-6*z+3*s+4*(3*sq(z)-3*z*s+sq(s)));
    } else {
        I k=y-rat(1,2)+rat(1,8);
        df=28*sq(k)+8*cb(k);
        dg=-6*z+3*s+4*sq(y-rat(1,2));
    }
    if(by_diff && lt(dA+df+14*((1-4*s)*dg-4*g+6*s*sq(v))+s*Z,0)) return true;
    I m=mn(y,alpha);
    I top=0;
    if(below) {
        top=t+z*s/u+rt(z*ell/(2*u));
        m=mn(m,pos(t*(1-s/u)+rt((1-2*t)*ell/u)));
    }
    I beta=pos(v-sq(y));
    I gb=mn(profile(y).g,mn(sq(y)*v,p4(y)+squares(beta,sq(m))));
    I anti=squares(4*c,mn(sq(alpha),4*u*c))/2;
    I known=(p4(u)+p4(alpha))/2+anti;
    I L=pos(s*(1-j-s));
    H=mn(H,(p4(u)+squares(2*u-sq(u)-4*c,sq(alpha)))/2+anti);
    H=mn(H,known+paircap(m,s,alpha)*(beta+L));
    H=mn(H,known+pos(gb-p4(y))+(6*sq(m)+sq(s))*L);
    if(dual_test(t,p,H,alpha)) return true;
    if(x.l<=0 || v.l<=0) return false;
    A=mn(A,p4(x)*inverse(mx(sq(1-s)/x,rat(1,2)/x)));
    I B=p4(v);
    if(by_diff) B=mn(B,f+s*df);
    if(below) B=mn(B,p4(v)*inverse(mx(rat(1,4),mx(sq(y),2*sq(top)))/v));
    I M=mn(rt(A*B),mn((1-s)*gb,(1-4*s)*gb+6*sq(s)*sq(v)));
    I cost=28*sq(c)*(rt(A)+6*rt(M)+rt(B))+16*p4(c);
    if(debug_box) cerr<<"p "<<p<<" s "<<s<<" j "<<j<<" x "<<x<<" v "<<v<<" alpha "<<alpha
                      <<" H "<<H<<" A "<<A<<" B "<<B<<" M "<<M<<" cost "<<cost
                      <<" result "<<A+B+14*M+cost<<endl;
    return lt(A+B+14*M+cost,p);
}

// Loss of a Pauli half in dimension >= 4. Sums have units a.
I chord(Z point,Z mesh) {
    assert(point>=0 && point<=2*ONE && mesh>0);
    Z base=point/mesh*mesh;
    I f=at_point(base).f;
    if(point==base) return f.hi();
    I t=I::at(point-base)/I::at(mesh);
    return (f*(1-t)+at_point(base+mesh).f*t).hi();
}
// Count the nonzero triples in an initial interval of N+1 binary labels.
Z lines(Z n) {
    Z h=1;
    while(2*h<=n+1)h*=2;
    return (h-1)*(h-2)/6+(n+1-h)*(n-h)/2;
}
bool six_test(I r,I required,I cap,I gamma,Z D){
    I q=r/D,h=(D/r-1).hi(),m=mn(1,pos(cap)).hi();
    if(m.l<=0 || h.h>=32*m.l)return false;
    Z n=h.h/m.l;
    I rem=h-n*m;
    I triples=sq(m)*(m*lines(n)+rem*(lines(n+1)-lines(n)));
    I V=m*squares(h,m)+(1-m)*mn(squares(h,m),pos(gamma/q-1));
    return gt(required,sq(q)*(1+3*V+6*triples));
}
bool class_test(I r,I s,I c,I e,I required,I alpha,I mu,I anti_cap) {
    I q=r/4, u=8*c/sq(r),v=pos(4/r-1-mu-u);
    I b=mn(alpha,pos(2-2*e-r+s)),d=mn(alpha,s);
    I M=2*mx(sq(b)+sq(mn(d,pos(alpha-b))),sq(d)+sq(mn(b,pos(alpha-d))))/sq(r);
    M=mx(mu,M);
    // Only use this bound when the commuting mass fits in two classes.
    if(v.h>2*M.l)return false;
    I h=mn(v,M),k=pos(v-M);
    auto pair_energy=[&](I p){
        I x=mn(mu,p),y=pos(p-mu);
        return sq(x)+sq(y)+2*mu*x*y;
    };
    I G=pair_energy(h)+pair_energy(k);
    G=mx(G,squares(v,mu)+2*sq(mu)*pos(v-2*mu));
    I V=squares(u,anti_cap);
    I T=sq(q)*(1+3*(sq(mu)+G+mu*sq(u)+pos(1-mu)*V));
    return gt(required,T);
}
bool filter_large(I r,I s,I c,I p,I e,I x,I y) {
    I alpha=pos(r-2*s);
    I m=mn(sq(alpha),4*r*c);
    I gam=profile(r-s).g+sq(s)*(y+6*x)+2*c*m;
    if(lt(p4(gam),cb(p))) return true;
    I req=(p.lo()/p4(r.hi())).lo();
    I mu=sq(alpha/r),g0=mu-2*c/r*pos(mu-4*c/r);
    if(!lt(p4(g0+pos(1-mu)*r/16),cb(req))) return false;
    for(Z D:{8,4}){
        I anti=squares(2*D*c,m);
        I rem=pos(D*(r-2*c)-sq(r)-sq(alpha));
        I com=squares(rem,sq(alpha));
        if(D==4)com=mn(com,paircap(2-2*e-r+s,s,alpha)*rem);
        I capD=(p4(r)+p4(alpha)+com+anti)/D;
        I gD=mn(gam,capD).hi()/cb(r.lo());
        if(lt(p4(gD),cb(req)) || six_test(r,req,mu,gD,D))continue;
        if(D==4 && class_test(r,s,c,e,req,alpha,mu,m/sq(r)))continue;
        return false;
    }
    return true;
}
// Maximize av+sqrt(ell)*sqrt(A-Bv-v^2/r) for v<=p.
I support(I r,I a,I ell,I p,I A,I B) {
    A=A.hi(); B=B.lo();
    I v=mn(p,r*a*rt((A+r*sq(B)/4)/(r*sq(a)+ell))-r*B/2);
    return (a*v+rt(ell*pos(A-v*(B+v/r)))).hi();
}
I dual_value(I t,I s,I ell,I P,Z mesh,bool strong) {
    I r=1+t;
    I a=(1-s/r).hi();
    I sum=support(r,a,ell,P,1,0);
    if(!strong || gt(t,rat(1,2))) return p8(sum).hi();
    I low=mx(support(r,a,ell,1,1,0),support(r,a,ell,P,rat(94,100),0));
    if(!lt(low,sum)) return p8(sum).hi();
    for(int piece=0;piece<2;++piece){
        I slope=piece?rat(7,5):rat(32,55);
        I orig=piece?rat(972,1000):rat(94,100);
        I at=piece?rat(98,100):rat(925,1000);
        I best=sum;
        for(int i:{3,2,4,1}){
            Z k=i*ONE/16;
            if(k%mesh!=0 || k+ONE/128>t.l) continue;
            I w=I::at(k);
            I b=slope*w/(t-w);
            I z=orig+slope*(t*rt8(at_point(ONE+k).f)/(t-w)-at);
            best=mn(best,support(r,a,ell,P,z,b));
        }
        low=mx(low,best);
    }
    return p8(mn(low,sum)).hi();
}
I off_mass(I t,I j,I e) {
    I h=mn(j/(1+t),e);
    I G=cb(sq(rt3(h))+rt3(t)*sq(rt3(pos(j-h))));
    return G.hi();
}
bool unbalanced(Box box){
    I t=box.t,r=1+t,s=box.s,j=box.c;
    Z mesh=box.grid;
    if(gt(4*s,r)||gt(j,1-s/r)) return true;
    s=mn(s,r/4);j=mn(j,1-s/r);
    I c=s*j,x=r-s-c,y=s*(1-j),ell=pos(s*(1-j-s/r));
    if(mesh==ONE/4 && gt(y,4*sq(s))) return true;
    if(x.l<=0) return false;
    I e=mx(pos(s-t),s/r-rt(t*ell/r)).lo();
    I p=profile(r).f;
    if (filter_large(r,s,c,p,e,x,y)) return true;
    I P=rt8(p).hi();
    I eta=(rt8(p.lo())+rt(pos(rt4(p.lo())-1))).lo();
    I j0=mx(rat(854,1000),mx(sq(r-s)/2,rat(1,2))/x).hi();
    I A=mn(chord((r-s).h,mesh),p4(x)*inverse(mx(j0,sq(1-e)/x)));
    A=mn(A,p8(P-eta*e/2)).hi();
    I u=1-j;
    I vsmall=sq(s)*(p4(u)+16*p4(j));
    I G=(r*sq(j)).hi();
    // Positive lower bound on (f(r)-f_hat(r-s))/s^2, uniform to s=0.
    Z hh=Z(1)<<(63-__builtin_clzll(t.l));
    I h=I::at(hh);
    I drift=0;
    if (t.h<=hh*2 && s.h*12<=hh && s.h>0)
        drift=84*h*mx(1,(t-h).lo()/s.hi());
    for(int k=-2;k<16;++k){
        if(k==-1) A=mn(A,dual_value(t.hi(),s.lo(),ell.hi(),P,mesh,false));
        if(k==0 && t.h<=ONE/2) A=mn(A,dual_value(t.hi(),s.lo(),ell.hi(),P,mesh,true));
        I M=mn(rt(A)*sq(u),(r-s)*s*u);
        I R=(vsmall+14*M+28*(mn(sq(j)*rt(A),(r-s)*G)
              +6*s*mn(sq(j)*rt(M),G)+sq(j)*sq(y))).hi();
        I loss=(sq(s)*R).hi();
        if(gt(drift,R)||gt(p,A+loss)) return true;
        if(k<0) continue;
        I need=(p-loss).lo();
        if(need.l<=0) return false;
        I top=(s*R/(4*eta*cb(rt8(need))*p4(rt8(need)))).hi();
        if(s.l>0) top=mn(top,2*(P-rt8(need))/(s.lo()*eta)).hi();
        if(mesh==ONE/4 && s.l>0) top=mn(top,1-u/(4*s)).hi();
        I J=need/p4(x.hi());
        if(gt(J,rat(3,4)) && s.l>0) {
            I K=(1+rt((1+rt(4*J-3))/2))/2;
            if(gt(K,j0)) top=mn(top,(1-rt(x*K))/s.lo()).hi();
        }
        if (lt(s*top,e)||lt(top,0)) return true;
        I mass=top;
        if (s.l>0 && top.h<=ONE && (s*top).h<=ONE/2) mass=top*(1-s.lo()*top);
        I newG=off_mass(t.hi(),j.hi(),mass.hi());
        if(debug_box && (k==0 || k>=14)) cerr<<"k "<<k<<" t "<<t<<" s "<<s<<" j "<<j<<" p "<<p<<" e "<<e
                          <<" A "<<A<<" loss "<<loss<<" drift "<<drift<<" R "<<R
                          <<" G "<<G<<" newG "<<newG<<" top "<<top<<endl;
        if (newG.h>=G.h) return false;
        G=newG;
    }
    return false;
}

bool test(Box box,int mode) {
    if (mode==3 || mode==4) return holes(box,mode==4);
    if (mode==2) return balanced(box);
    if (mode==1) return unbalanced(box);
    if (mode==5) return corner(box);
    assert(false); return false;
}
// These regressions test outward rounding, including negative endpoints.
// The interval proof does not rely on sampling.
void arithmetic_checks(){
    for (Z i=-4;i<=4;++i) for (Z j=i;j<=4;++j) {
        I a(i*ONE/3,j*ONE/3);
        for (Z k=-4;k<=4;++k) for (Z f=k;f<=4;++f) {
            I b(k*ONE/5,f*ONE/5),p=a*b;
            for(Z x:{a.l,a.h}) for(Z y:{b.l,b.h}){
                W xy=W(x)*y;
                assert(W(p.l)*ONE<=xy && xy<=W(p.h)*ONE);
                if(b.l>0){
                    I q=a/b;
                    assert(W(q.l)*y<=W(x)*ONE && W(x)*ONE<=W(q.h)*y);
                }
            }
        }
    }
    for(Z i=0;i<=10;++i)for(Z y:{i*ONE,i*ONE+1,i*ONE+ONE/3}){
        I s=rt(I::at(y)),c=rt3(I::at(y));
        assert(W(s.l)*s.l<=W(y)*ONE && W(y)*ONE<=W(s.h)*s.h);
        assert(cube0(c.l)<=W(y)*ONE*ONE && W(y)*ONE*ONE<=cube0(c.h));
    }
}

int main(int argc,char**argv) {
    assert(argc==2);
    arithmetic_checks();
    int mode=atoi(argv[1]);
    Stats st;
    if(mode==3 || mode==4){
        // l=w/z in [0,1]. The exclusion at l=1 also excludes all w>z.
        prove({I(0,mode==3?ONE:ONE/2),unit,unit,0},st,mode);
    } else if(mode==1) {
        fill_table();
        constexpr int M=128;
        for(int i=2;i<M;i*=2) {
            for (int k=1;k<i;k+=i<=16?1:2){
                if (k*16<i) continue;
                prove({I::at(k*(ONE/i)),I(0,ONE/2),unit,ONE/i},st,mode);
            }
        }
        for (int k=1;k<16;++k){
            prove({I(k*(ONE/16),(k+1)*(ONE/16)),I(0,ONE/2),unit,ONE/M},st,mode);
        }
    } else if(mode==5) {
        prove({I(0,ONE/64),I(0,rat(9,10).h),unit,0},st,mode);
    } else if(mode==2){
        fill_table();
        prove({I(ONE/16,31*ONE/64),I(0,ONE/2),unit,0},st,mode);
        prove({I(ONE/2,5*ONE/8),I(0,ONE/2),unit,0},st,mode);
    } else assert(false);
    assert(st.leaves>0);
    cout<<"mode "<<mode<<" leaves "<<st.leaves<<" max-depth "<<st.depth<<endl;
}
