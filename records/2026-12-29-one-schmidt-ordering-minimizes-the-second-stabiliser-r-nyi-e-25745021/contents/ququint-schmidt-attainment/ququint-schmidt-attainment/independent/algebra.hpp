// Arithmetic for an independent verification. C represents a linear combination
// of all five roots, so equality is tested modulo 1+w+w^2+w^3+w^4.
#pragma once
#ifdef NDEBUG
#error "The checker requires assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

// Give a rejected certificate a deterministic exit code without creating a core file.
[[noreturn]] inline void failed(const char* text, const char* file, int line) {
    std::cerr << "Assertion failed at " << file << " " << line << " (" << text << ")" << std::endl;
    std::exit(42);
}
#undef assert
#define assert(condition) ((condition) ? void(0) : failed(#condition,__FILE__,__LINE__))
using namespace std;
using Big = boost::multiprecision::cpp_int;
using Z = __int128_t;
using Key = __uint128_t;
using Five = array<int,5>;
using Word = array<int,8>;

int mod(int j) { return ((j % 5) + 5) % 5; }
int label(int x, int z) { return 5*mod(x)+mod(z); }
int x(int a) { return a/5; }
int y(int a) { return a%5; }
int negative(int v) { return label(-x(v),-y(v)); }
int plus5(int a,int b) { return label(x(a)+x(b),y(a)+y(b)); }
int symp(int a,int b) { return mod(y(a)*x(b)-x(a)*y(b)); }

struct C {
    array<Z,5> a{};
    C(Z n=0) { a[0]=n; }
    C& operator+=(const C& b) {
        for(int i=0;i<5;i++) a[i]+=b.a[i];
        return *this;
    }
    C& operator-=(const C& b) {
        for(int i=0;i<5;i++) a[i]-=b.a[i];
        return *this;
    }
    C conjugate() const {
        C out;
        for(int i=0;i<5;i++) out.a[mod(-i)]=a[i];
        return out;
    }
    C shifted(int q) const {
        C out;
        for(int i=0;i<5;i++) out.a[(i+q)%5]=a[i];
        return out;
    }
    bool zero() const { return all_of(a.begin(),a.end(),[&](Z v){return v==a[0];}); }
    // Real part times two, represented as u + v*(w+w^-1).
    array<Z,2> twice_real() const {
        return {2*a[0]-a[2]-a[3], a[1]+a[4]-a[2]-a[3]};
    }
};
C operator+(C v,const C& t) { return v+=t; }
C operator-(C v,const C& t) { return v-=t; }
C operator*(const C& r,const C& s) {
    C out;
    for(int i=0;i<5;i++) if(r.a[i])
        for(int j=0;j<5;j++) out.a[(i+j)%5]+=r.a[i]*s.a[j];
    return out;
}
C operator*(Z r,C s) { for(auto& v:s.a) v*=r; return s; }
C root(int n) { C w; w.a[mod(n)]=1; return w; }

template<typename T> struct Pair {
    T a=0, b=0;
    Pair& operator+=(const Pair& v) { a+=v.a; b+=v.b; return *this; }
    Pair operator*(const Pair& v) const {
        // (w+w^-1)^2 = 1-(w+w^-1)
        return {a*v.a+b*v.b, a*v.b+b*v.a-b*v.b};
    }
};

struct CodeHash {
    size_t operator()(Key v) const { return size_t(v) ^ (size_t(v>>64)*73939133u); }
};
array<Key,25> digit;
using Transform = array<int,25>;
struct Orbit {
    Word word;
    int count;
};
vector<Orbit> orbits;
vector<Transform> actions;
unordered_map<Key,int,CodeHash> address;

Key code(const Word& v,const Transform& f) {
    Key k=0;
    for(auto w:v) k+=digit[f[w]];
    return k;
}

void enumerate_words(int i,int start,int total,Word& v) {
    if(i<7) {
        for(int j=start;j<25;j++) {
            v[i]=j;
            enumerate_words(i+1,j,plus5(total,j),v);
        }
        return;
    }
    v[i]=negative(total);
    if(v[i]<start || address.count(code(v,actions[0]))) return;
    size_t prev=address.size();
    for(auto& f:actions) address.emplace(code(v,f),orbits.size());
    orbits.push_back({v,int(address.size()-prev)});
}

void initialize() {
    digit[0]=1;
    for(int i=1;i<25;i++) digit[i]=11*digit[i-1];
    // Use images of a symplectic frame instead of a matrix enumeration.
    for(int u=1;u<25;u++) for(int v=1;v<25;v++)
        if(symp(u,v)==1 || symp(u,v)==4) {
            Transform f{};
            for(int j=0;j<25;j++)
                f[j]=label(x(j)*x(u)+y(j)*x(v),x(j)*y(u)+y(j)*y(v));
            actions.push_back(f);
        }
    assert(actions.size()==240);
    Word w{};
    address.reserve(430000);
    enumerate_words(0,0,0,w);
    assert(address.size()==420732 && orbits.size()==2045);
}

// Same polynomial, evaluated two ways. The scalar polynomial uses p4
// rather than the expanded elementary expression in the Python program.
template<typename T>
T centered(const array<T,6>& e,const T& p4) {
    const T a=e[1], b=e[2], c=e[3], d=e[4], f=e[5];
    return p4*p4+(8*a*a-16*b)*c*c+d*(40*b*b-16*a*a*b-28*a*c+144*d)
         + f*(8*a*a*a+40*a*b-300*c);
}
template<typename T,typename V,typename Prod>
T orient(const array<T,6>& e,const V& U,const V& V12,const V& W,const V& X,
         const V& Y,Prod dot) {
    const T a=e[1], b=e[2], c=e[3], d=e[4];
    T out=(2*b*(a*a-2*b)+8*a*c-2*d)*dot(U,U);
    out-=(4*a*a*a+16*c)*dot(U,V12);
    out+=(10*a*a-6*b)*dot(U,W);
    out-=6*a*dot(U,X);
    out+=4*dot(U,Y);
    out+=(3*a*a+12*b)*dot(V12,V12);
    out-=18*a*dot(V12,W);
    out+=12*dot(V12,X);
    return out+3*dot(W,W);
}
