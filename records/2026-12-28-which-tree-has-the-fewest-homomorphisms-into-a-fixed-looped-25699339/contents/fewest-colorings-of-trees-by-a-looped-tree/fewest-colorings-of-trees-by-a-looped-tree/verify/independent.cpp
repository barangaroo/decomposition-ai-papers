// Independent replay. C++17 and GMP. No Python imports or generated tables.
// Fixed-point interval arithmetic, polynomial projections and unrooted trees.
#ifdef NDEBUG
#error This verifier must run with assertions enabled.
#endif

#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Z = mpz_class;
using Q = mpq_class;
using Vec = array<Z, 4>;
using Matrix = array<Vec, 4>;
using Graph = vector<vector<int>>;

Z power(Z x, unsigned n) {
    Z out;
    mpz_pow_ui(out.get_mpz_t(), x.get_mpz_t(), n);
    return out;
}

const Z unit = power(10, 18);      // input format only
const Z S = power(10, 55);         // arithmetic scale
const Z R = power(10, 23);         // lower matrix scale
const Vec W = {1, 400, 400*3, 400*3*800};
Matrix M{};

void init() {
    M[0][0] = 1;
    for (int i=1; i<4; ++i) {
        M[i][i-1] = 1;
        M[i-1][i] = W[i]/W[i-1];
    }
    for (int i=0; i<4; ++i) for (int j=0; j<4; ++j)
        assert(W[i]*M[i][j] == W[j]*M[j][i]);
}

// Generate nonisomorphic trees by adding one leaf in all positions.
int grow(Graph &g, int v, int n) {
    while (n-- > 0) {
        int k = (int)g.size();
        g.push_back({v});
        g[v].push_back(k);
        v = k;
    }
    return v;
}

string encode(const Graph &g, int root, int prev) {
    vector<string> ch;
    for (int v : g[root]) if (v != prev) ch.push_back(encode(g, v, root));
    sort(ch.begin(), ch.end());
    string s = "[";
    for (const auto &a : ch) s += a;
    return s + "]";
}

string canonical(const Graph &g) {
    string best = encode(g, 0, -1);
    for (int i=1; i<(int)g.size(); ++i) best = min(best, encode(g, i, -1));
    return best;
}

Vec message(const Graph &g, int root, int prev) {
    Vec f = {1,1,1,1};
    for (int v : g[root]) if (v != prev) {
        Vec h = message(g, v, root);
        for (int i=0; i<4; ++i) {
            Z a = 0;
            for (int j=0; j<4; ++j) a += M[i][j]*h[j];
            f[i] *= a;
        }
    }
    return f;
}

Z total(const Graph &g) {
    Vec a = message(g, (int)g.size()-1, -1);
    Z f = 0;
    for (int i=0; i<4; ++i) f += W[i]*a[i];
    return f;
}

Graph shape(int n, int k) {
    Graph g(1);
    if (k == 3) {
        assert(n == 9);
        for (int i : {2,1,2,1,2}) grow(g, 0, i);
    } else {
        assert(k>=0 && k<=2 && n>=3*k+1);
        int a = grow(g, 0, n-1-3*k);
        if (k>=1) {grow(g, a, 1); grow(g, a, 2);}
        if (k==2) {grow(g, 0, 1); grow(g, 0, 2);}
    }
    assert((int)g.size() == n);
    return g;
}

void tiny() {
    const Z top = total(shape(9, 3)), bottom = total(shape(9, 0));
    assert(top == Z("402065063319533201") && bottom == Z("401900468261728001"));
    assert(top*100000 < 100041*bottom);
    map<string,Graph> trees{{"[]",Graph(1)}};
    int all = 0, ties = 0;
    for (int n=1; n<=14; ++n) {
        if (n>1) {
            map<string,Graph> next;
            for (const auto &entry : trees) for (int i=0; i<n-1; ++i) {
                Graph tree = entry.second;
                grow(tree, i, 1);
                next.emplace(canonical(tree), tree);
            }
            trees.swap(next);
        }
        const Z path = total(shape(n, 0));
        if (n==5 || n==6) assert(total(shape(n, 1)) > path);
        const string p = canonical(shape(n, 0));
        const string e = n>=5 ? canonical(shape(n, 1)) : "";
        const string d = n>=7 ? canonical(shape(n, 2)) : "";
        const string s = n==9 ? canonical(shape(n, 3)) : "";
        for (const auto &[code, graph] : trees) {
            ++all;
            if (code == p || code == e || code == d) continue;
            const Z diff = bottom*total(graph)-top*path;
            assert(diff >= 0 && ((diff==0) == (code==s)));
            if (diff==0) ++ties;
        }
    }
    assert(all == 5447 && ties == 1);
    cout << all << " unrooted trees through 14, one equality outside the three families.\n";
}

Z down(const Z &n, const Z &d) {
    Z q;
    assert(d > 0);
    mpz_fdiv_q(q.get_mpz_t(), n.get_mpz_t(), d.get_mpz_t());
    return q;
}

// Intervals [l/S,h/S] with outward integer rounding.
struct Ball {
    Z l,h;
    Ball() : l(0), h(0) {}
    Ball(long x) : l(S*x), h(S*x) {}
    Ball(const Z &x) : l(S*x), h(S*x) {}
    Ball(Z lo, Z hi) : l(lo), h(hi) {assert(l<=h);}
    Z norm() const {return max<Z>(-l,h);}
    Ball operator-() const {return Ball(-h,-l);}
    Ball operator+(const Ball &b) const {return Ball(l+b.l,h+b.h);}
    Ball operator-(const Ball &b) const {return *this + (-b);}
    Ball operator*(const Ball &b) const {
        array<Z,4> a{l*b.l,l*b.h,h*b.l,h*b.h};
        auto bounds = minmax_element(a.begin(),a.end());
        return Ball(down(*bounds.first,S),-down(-*bounds.second,S));
    }
    Ball operator/(const Ball &b) const {
        if (b.h < 0) return (-*this)/(-b);
        assert(b.l>0);
        return *this * Ball(down(S*S,b.h), -down(-S*S,b.l));
    }
    Ball pow(unsigned k) const {
        Ball x = *this, y(1);
        while (k) {
            if (k%2) y = y*x;
            k /= 2;
            if (k) x = x*x;
        }
        return y;
    }
    Z floor_at_R() const {
        Z v = down(l*R,S);
        assert((v+1)*S >= h*R);
        return v;
    }
};

Z quartic(const Z &z) {
    return (((z-S)*z-1203*S*S)*z+803*S*S*S)*z+320000*power(S,4);
}

Ball isolate(int a) {
    Z l = a*S, h = (a+1)*S;
    const bool increasing = quartic(l)<0;
    assert(quartic(l)*quartic(h)<0);
    while (h-l>1) {
        Z m = down(l+h,2);
        if ((quartic(m)<0) == increasing) l=m;
        else h=m;
    }
    assert(quartic(l)*quartic(h)<0);
    return Ball(l,h);
}

struct Projector {
    // Quotient p(X)/(X-r), divided by p'(r).
    array<Ball,4> f;
    explicit Projector(Ball r) {
        f[3]=Ball(1);
        f[2]=r-1;
        f[1]=r*f[2]-1203;
        f[0]=r*f[1]+803;
        Ball derivative = ((r*4-3)*r-2406)*r+803;
        for (auto &b:f) b=b/derivative;
    }
    Ball apply(const Vec &x) const {
        Ball a;
        for (int i=0; i<4; ++i) a=a+f[i]*Ball(x[i]);
        return a;
    }
};

struct Stem { Matrix a; Z u; };
vector<Stem> segments;
Z upper_A;
const Z beta = 8692994;
const Z decimal = 10000000;

Matrix multiply(const Matrix &a,const Matrix &b) {
    Matrix out{};
    for (int i=0; i<4; ++i) for (int j=0; j<4; ++j)
        for (int k=0; k<4; ++k) out[i][j] += a[i][k]*b[k][j];
    return out;
}

Matrix identity() {
    Matrix e{};
    for (int i=0; i<4; ++i) e[i][i]=1;
    return e;
}

void spectral() {
    const array<Ball,4> roots{isolate(28),isolate(-29),isolate(20),isolate(-20)};
    vector<Projector> projector;
    array<Ball,4> ratios;
    for (int i=0; i<4; ++i) {
        projector.emplace_back(roots[i]);
        ratios[i]=roots[i]/roots[0];
    }
    assert(ratios[1].h<0 && ratios[1].norm()<S);
    for (int i=2;i<4;++i) assert(ratios[i].norm()*100<72*S);
    array<Matrix,7> powers;
    powers[0]=identity();
    for (int i=1;i<=6;++i) powers[i]=multiply(powers[i-1],M);
    for (int i=0;i<4;++i) for (int j=0;j<4;++j)
        assert(powers[4][i][j]-powers[3][i][j]-1203*powers[2][i][j]+803*M[i][j]+320000*powers[0][i][j]==0);

    // Interpolate each count sequence from the first four terms at order 7.
    array<Vec,3> initial{};
    for (int n=7;n<=80;++n) {
        Z p=total(shape(n,0)), e=total(shape(n,1)), d=total(shape(n,2));
        if (n<=10) {
            initial[0][n-7]=p;
            initial[1][n-7]=e;
            initial[2][n-7]=d;
        }
        if (n==7) assert(e<p && p<d);
        else if (n%2) assert(d<e && e<p);
        else assert(p<e && e<d);
    }
    array<array<Ball,4>,3> coef;
    for (int j=0;j<3;++j) for (int i=0;i<4;++i)
        coef[j][i]=projector[i].apply(initial[j])/roots[i].pow(6);
    const Ball norm=coef[0][0];
    assert(norm.l>0);
    upper_A=norm.h;
    for (auto &row:coef) for (Ball &entry:row) entry=entry/norm;
    assert((coef[0][1]-Ball(beta)/Ball(decimal)).norm()*100000000<S);
    assert((coef[0][2].norm()+coef[0][3].norm())*100<2*S);
    assert(((Ball(187)/100+Ball(2)/100*(Ball(72)/100).pow(14))*100041/100000+
            Ball(1)/100000000-Ball(1871)/1000).h<0);

    // Odd n>=81 and even n>=82. For even n the two dominant modes give
    // an increasing expression. Bound the remainder at BOTH sides of each cut.
    for (int i=0;i<3;++i) {
        const int a = i==1 ? 1:0, b = i==0 ? 1:2;
        const int n = i==0 ? 10868:(i==1 ? 10864:10866);
        array<Ball,4> diff;
        for (int j=0;j<4;++j) diff[j]=coef[a][j]-coef[b][j];
        Z error=0;
        for (int j=2;j<4;++j)
            error+=(diff[j]*ratios[j].pow(80)).norm();
        assert(diff[0].l>error && diff[1].l>0);
        assert((diff[0]+diff[1]*ratios[1].pow(n-3)).h < -error);
        assert((diff[0]+diff[1]*ratios[1].pow(n-1)).l > error);
    }
    cout << "Three thresholds by interpolation and parity bounds from order 81.\n";

    // Use the polynomial projections for all 35 segments, including short ones.
    // For short lengths, entries known to be zero are set to zero by positivity.
    for (int k=1;k<=35;++k) {
        Stem seg;
        seg.u=ratios[1].pow(k).floor_at_R();
        assert(abs(seg.u)<R);
        for (int i=0;i<4;++i) for (int j=0;j<4;++j) {
            Vec x{};
            for (int h=0;h<4;++h) x[h]=powers[h][i][j];
            Ball low=projector[0].apply(x)+projector[1].apply(x)*ratios[1].pow(k);
            for (int h=2;h<4;++h) {
                if (k<34) low=low+projector[h].apply(x)*ratios[h].pow(k);
                else {
                    Z err=(projector[h].apply(x)*ratios[h].pow(34)).norm();
                    low=low-Ball(err,err);
                }
            }
            if (k<34 && low.l<0) {
                assert(low.h>=0 && k<=6 && powers[k][i][j]==0);
                seg.a[i][j]=0;
            } else {
                assert(low.l>=0);
                seg.a[i][j]=low.floor_at_R();
            }
        }
        segments.push_back(seg);
    }
    for (int k : {33,34}) for (const auto &row:segments[k].a)
        for (const auto &x:row) assert(x>0);
    assert(segments.size()==35 && segments[33].u>0 && segments[34].u<0);
    cout << "35 stem bounds by polynomial projection.\n";
}

struct Point {
    Vec x{};
    Z c = 0;
};

Point times(const Point &a, const Point &b) {
    Point p;
    p.c=a.c*b.c;
    for (int i=0;i<4;++i) p.x[i]=a.x[i]*b.x[i];
    return p;
}

Point send(const Stem &s,const Point &p) {
    Point t;
    for (int i=0;i<4;++i) for (int j=0;j<4;++j)
        t.x[i]+=s.a[i][j]*p.x[j];
    t.c=s.u*p.c;
    return t;
}

using Set = vector<Point>;
Set P,C,D,B,U;

void read_generators(const string &folder) {
    ifstream stream(folder+"/points.txt");
    assert(stream);
    string line;
    while (getline(stream,line)) {
        istringstream in(line);
        char kind;
        Point p;
        string extra;
        assert(in>>kind>>p.x[0]>>p.x[1]>>p.x[2]>>p.x[3]>>p.c);
        assert(!(in>>extra));
        assert(abs(p.c)<=unit && *min_element(p.x.begin(),p.x.end())>=0);
        assert(kind=='P' || kind=='C' || kind=='D');
        (kind=='P' ? P :(kind=='C' ? C:D)).push_back(p);
    }
    assert(stream.eof() && P.size()==21 && C.size()==78 && D.size()==239);
    B=P;
    B.insert(B.end(),C.begin(),C.end());
    U=D;
    U.insert(U.end(),C.begin(),C.end());
}

Q fraction(const Z &a,const Z &b) {
    assert(b>0);
    Q q(a,b);
    q.canonicalize();
    return q;
}

void inclusions(const string &folder) {
    ifstream stream(folder+"/weights.txt");
    assert(stream);
    int rows=0;
    auto check = [&](const Set &target, const Point &arg, const Z &den, const Z &error,
                     size_t lo, size_t hi) {
        ++rows;
        string line;
        assert(getline(stream,line));
        istringstream in(line);
        vector<Z> data;
        string word;
        while (in>>word) data.emplace_back(word,10);
        if (data.size()==1) data.push_back(1);
        assert(!data.empty() && data.size()%2==0);
        Point sum;
        Z mass=0;
        for (size_t k=0;k<data.size();k+=2) {
            assert(data[k]>=lo && data[k]<hi && hi<=target.size());
            const auto &p=target.at(data[k].get_ui());
            Z m=data[k+1];
            assert(m>0);
            mass+=m;
            sum.c+=m*p.c;
            for (int a=0;a<4;++a) sum.x[a]+=m*p.x[a];
        }
        // Choose one rational multiplier for the whole ray of coefficients.
        Q multiplier=0;
        for (int s : {87,-87}) {
            Q goal=1+fraction(s*arg.c+87*error,100*den);
            Q attained=Q(mass)+fraction(s*sum.c,100*unit);
            assert(goal>0 && attained>0);
            Q need=goal/attained;
            if (need>multiplier) multiplier=need;
        }
        for (int i=0;i<4;++i)
            assert(multiplier*fraction(sum.x[i],unit)<=fraction(arg.x[i],den));
    };
    Point one{{unit,unit,unit,unit},unit};
    for (size_t j=0;j<segments.size();++j)
        check(P,send(segments[j],one),R*unit,unit,min<size_t>(j,2),j<2?j+1:P.size());
    for (const auto &s:segments) for (const auto &d:D)
        check(C,send(s,d),R*unit,unit,0,C.size());
    for (size_t i=0;i<B.size();++i) for (size_t j=i;j<B.size();++j)
        check(D,times(B[i],B[j]),unit*unit,0,0,D.size());
    for (const auto &b:B) for (const auto &d:D)
        check(D,times(b,d),unit*unit,0,0,D.size());
    assert(rows==37011 && stream.peek()==EOF);
    cout << rows << " covers by rational rescaling.\n";
}

// Instead of a rounded z vector, keep the upper enclosure of A and use W.
// In the 4-leaf check, put the stem on the non-fork end mathematically
// by moving the weighted row vector across the stem in the dual pairing.
void lower_bounds() {
    const Z scaled=decimal*S, slope=beta*upper_A;
    const Z target3=upper_A*1001*(decimal/1000)*power(unit,3);
    auto triple = [&](const Point &b,const Point &x,const Point &y) {
        Z z=0;
        for (int i=0;i<4;++i) z+=W[i]*b.x[i]*x.x[i]*y.x[i];
        assert(z*scaled>target3+slope*b.c*x.c*y.c);
    };
    int n3=0,n4=0,n5=0;
    Set all, ordinary;
    for (size_t i=0;i<P.size();++i) for (size_t j=i;j<P.size();++j) {
        auto pair=times(P[i],P[j]);
        all.push_back(pair);
        if (i!=0 || j!=1) ordinary.push_back(pair);
        for (size_t k=j;k<P.size();++k) {
            if (i==0 && (j==1 || k==1)) continue;
            triple(P[i],P[j],P[k]);
            ++n3;
        }
    }
    Matrix empty=identity();
    for (int i=0;i<4;++i) empty[i][i]=R;
    auto joins=segments;
    joins.push_back({empty,R});
    const Z target4=target3*unit*R;
    for (const auto &s:joins) for (const Point &x:ordinary) {
        Vec prices{};
        for (int j=0;j<4;++j) for (int i=0;i<4;++i)
            prices[j]+=W[i]*x.x[i]*s.a[i][j];
        for (const auto &y:all) {
            Z value=0;
            for (int j=0;j<4;++j) value+=prices[j]*y.x[j];
            Z t=x.c*y.c;
            assert(value*scaled > target4+slope*(t*s.u+abs(t)));
            ++n4;
        }
    }
    for (const auto &b:B) for (size_t i=0;i<U.size();++i)
        for (size_t j=0;j<=i;++j) {
            triple(b,U[i],U[j]);
            ++n5;
        }
    assert(n3==1750 && n4==1912680 && n5==4989897);
    cout << n3 << ", " << n4 << ", " << n5 << " strict comparisons.\n";
}

int main(int argc, char **argv) {
    assert(argc==2);
    init();
    tiny();
    spectral();
    read_generators(argv[1]);
    inclusions(argv[1]);
    lower_bounds();
    return 0;
}
