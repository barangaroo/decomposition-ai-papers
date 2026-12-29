#pragma once
#include "algebra.hpp"
using Matrix = array<array<C,5>,5>;
struct Restriction {
    C a,b,c,d;
};
Matrix input(const vector<int>& w) {
    Matrix m{};
    for(int v:w) for(int j=0;j<5;j++)
        m[mod(j+x(v))][j]+=root(y(v)*(j+3*x(v)));
    return m;
}
Matrix multiply(const Matrix& a,const Matrix& b) {
    Matrix m{};
    for(int i=0;i<5;i++) for(int k=0;k<5;k++) if(!a[i][k].zero())
        for(int j=0;j<5;j++) m[i][j]+=a[i][k]*b[k][j];
    return m;
}
array<C,6> elementary(const Matrix& m) {
    // Subset determinant recursion on rows of principal minors.
    array<C,6> e{};
    e[0]=1;
    for(int sites=1;sites<32;sites++) {
        int count=__builtin_popcount(sites);
        array<C,32> det{};
        det[0]=1;
        int rows[5],pos=0;
        for(int i=0;i<5;i++) if((sites>>i)&1) rows[pos++]=i;
        for(int selected=1;selected<(1<<count);selected++) {
            int r=rows[__builtin_popcount(selected)-1], s=1;
            for(int j=count-1;j>=0;j--) if((selected>>j)&1) {
                det[selected]+=s*(det[selected^(1<<j)]*m[r][rows[j]]);
                s=-s;
            }
        }
        e[count]+=det[(1<<count)-1];
    }
    return e;
}
Restriction odd(const Matrix& a,const Matrix& b) {
    // Partial trace in center-relative coordinates. The minus signs
    // implement antisymmetrization on the left and right.
    auto entry=[&](int i,int j) {
        C z;
        for(int r=0;r<5;r++) for(int u:{-1,1}) for(int v:{-1,1})
            z+=(u*v)*(a[mod(r+i*u)][mod(r+j*v)]*b[mod(r-i*u)][mod(r-j*v)]);
        return z;
    };
    return {entry(1,1),entry(1,2),entry(2,1),entry(2,2)};
}
C dp(const Restriction& u,const Restriction& v) {
    return (u.a-u.d)*(v.a-v.d)+2*(u.b*v.c+u.c*v.b);
}
C evaluate(const vector<int>& w) {
    auto m=input(w);
    auto m2=multiply(m,m),m3=multiply(m2,m),m4=multiply(m2,m2);
    auto e=elementary(m);
    C p4;
    for(int k=0;k<5;k++) p4+=m4[k][k];
    return centered(e,p4)+orient(e,odd(m,m),odd(m,m2),odd(m,m3),odd(m,m4),odd(m2,m4),dp);
}
int factorial(int k) {
    int n=1;
    for(int j=2;j<=k;j++) n*=j;
    return n;
}
template<class T>
int duplicates(const T& w) {
    array<int,25> count{};
    int n=1;
    for(int j:w) n*=++count[j];
    return n;
}
vector<C> geometric() {
    // For a homogeneous polynomial of degree 8, the alternating sum
    // over subsets of eight unit increments is the coefficient times
    // the product of the multiplicity factorials.
    vector<C> result;
    unordered_map<Key,C,CodeHash> memo;
    for(const auto& orbit:orbits) {
        C out;
        for(int mask=0;mask<256;mask++) {
            int sign=1;
            Key key=0;
            vector<int> subset;
            for(int j=0;j<8;j++) if(mask&(1<<j)) {
                int v=orbit.word[j];
                key+=digit[v];
                subset.push_back(v);
                sign=-sign;
            }
            if(!memo.count(key)) memo[key]=evaluate(subset);
            out+=sign*memo.at(key);
        }
        int d=duplicates(orbit.word);
        for(int j=0;j<4;j++) {
            out.a[j]-=out.a[4];
            assert(out.a[j]%d==0);
            out.a[j]/=d;
        }
        out.a[4]=0;
        result.push_back(orbit.count*out);
    }
    cout<<"Geometric bound polarized at "<<memo.size()<<" distinct matrix inputs."<<endl;
    return result;
}
struct TraceTerm { Key mon; int ph; };
vector<C> original_moment() {
    // Direct fourth power of Tr(M W_s M W_t^*) and its conjugate,
    // grouped by orbits of the two Weyl indices.
    vector<C> result(orbits.size());
    set<pair<int,int>> done;
    int families=0;
    for(int s=0;s<25;s++) for(int t=0;t<25;t++) {
        if(done.count({s,t})) continue;
        int weight=0;
        for(auto& a:actions) if(symp(a[1],a[5])==1 && done.insert({a[s],a[t]}).second) weight++;
        families++;
        vector<TraceTerm> tr,bar;
        for(int u=0;u<25;u++) {
            int v=plus5(t,negative(plus5(u,s)));
            // Follow the basis state |0> through the four operators.
            int j=0,ph=0;
            for(int z:{negative(t),v,s,u}) {
                ph+=y(z)*(j+3*x(z));
                j=mod(j+x(z));
            }
            assert(j==0);
            tr.push_back({digit[u]+digit[v],mod(ph)});
            bar.push_back({digit[negative(u)]+digit[negative(v)],mod(-ph)});
        }
        for(auto a:tr) for(auto b:tr) for(auto c:bar) for(auto d:bar) {
            auto i=address.at(a.mon+b.mon+c.mon+d.mon);
            result[i].a[mod(a.ph+b.ph+c.ph+d.ph)]+=25*weight;
        }
    }
    assert(done.size()==625 && families==11);
    cout<<"All 625 paired Weyl traces, grouped in eleven families, checked."<<endl;
    return result;
}
