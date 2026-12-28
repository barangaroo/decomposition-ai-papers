#include <algorithm>
#include <array>
#include <cassert>
#include <ctime>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error This checker needs assertions
#endif
using namespace std;
using Z = mpz_class;
static_assert(sizeof(long) >= 8);
const int N = 42;
using K = array<int, 3>;
long bin[45][45];
struct Poly {
    Z a[N];
    void add(const Poly &p) {
        for (int i = 0; i < N; i++)
            if (p.a[i] != 0)
                a[i] += p.a[i];
    }
    void addmul(const Poly &p, long y) {
        for (int i = 0; i < N; i++)
            if (p.a[i] != 0)
                mpz_addmul_ui(a[i].get_mpz_t(), p.a[i].get_mpz_t(), y);
    }
    void shl(int k) {
        if (k)
            for (auto &z : a)
                if (z != 0)
                    z <<= k;
    }
    Z sum() const {
        Z x = 0;
        for (auto &z : a)
            x += z;
        return x;
    }
    Z lower() const {
        Z x = a[0];
        for (int i = 1; i < N; i++)
            x -= abs(a[i]);
        return x;
    }
};
struct Box {
    int nx, ny, nl;
    vector<Poly> p;
    Box(int x, int y, int l) : nx(x), ny(y), nl(l), p(x * y * l) {}
    Poly &get(int x, int y, int l) { return p[(x * ny + y) * nl + l]; }
    int len(int a) const { return a == 0 ? nx : a == 1 ? ny : nl; }
    template <class F> void lines(int ax, F fn) {
        for (int i = 0; i < len((ax + 1) % 3); i++)
            for (int j = 0; j < len((ax + 2) % 3); j++) {
                Poly *row[45];
                for (int u = 0; u < len(ax); u++)
                    row[u] = ax == 0 ? &get(u, i, j) : ax == 1 ? &get(j, u, i) : &get(i, j, u);
                fn(row, len(ax));
            }
    }
    // Multiply power polynomial f by (1+w)^d after x=w/(1+w).
    void homogenize(int ax) {
        lines(ax, [](Poly **q, int n) {
            for (int k = 1; k < n; k++)
                for (int j = k; j >= 1; j--)
                    q[j]->add(*q[j - 1]);
        });
    }
    // Left and right halves in homogeneous coordinates.
    void half(int ax, bool right) {
        lines(ax, [&](Poly **q, int n) {
            if (!right)
                reverse(q, q + n);
            for (int k = n - 2; k >= 0; k--)
                for (int j = k; j < n - 1; j++)
                    q[j]->add(*q[j + 1]);
            for (int k = 1; k < n; k++)
                q[k]->shl(k);
        });
    }
};
struct Term {
    int t, c, r, u, v, w, s, m, x;
};
map<K, int> freq;
vector<Term> source;
using Vec = vector<long>;
Vec product(const Vec &a, const Vec &b) {
    Vec z(a.size() + b.size() - 1);
    for (size_t i = 0; i < a.size(); i++)
        for (size_t j = 0; j < b.size(); j++)
            z[i + j] += a[i] * b[j];
    return z;
}
Vec pluspower(int n, long b = 1) {
    assert(n >= 0 && n <= 32);
    Vec a(n + 1);
    long f = 1;
    for (int i = 0; i <= n; i++, f *= b)
        a[i] = bin[n][i] * f;
    return a;
}
map<array<int, 4>, array<array<long, 25>, 21>> weights;
auto &angleweights(int s, int m, int q, int sw) {
    int n = 12, k = 8;
    auto key = array<int, 4>{s, m, q, sw};
    if (weights.count(key))
        return weights.at(key);
    auto &W = weights[key];
    if (sw) {
        swap(s, m);
        swap(n, k);
    }
    auto a = product(pluspower(s, -1), pluspower(n - q - s));
    auto b = product(pluspower(m, -1), pluspower(k - q - m));
    for (int i = 0; i < (int)a.size(); i++)
        for (int j = 0; j < (int)b.size(); j++) {
            W[i + j + q][2 * j + q] += a[i] * b[j] * (1L << (2 * q));
        }
    for (int i = 1; i <= 20; i++)
        for (int j = i; j >= 1; j--)
            for (int k1 = 0; k1 <= 2 * k; k1++)
                W[j][k1] += W[j - 1][k1];
    for (int i = 0; i <= 20; i++)
        for (int j = 1; j <= 2 * k; j++)
            for (int z = j; z >= 1; z--)
                W[i][z] += W[i][z - 1];
    for (auto &v : W)
        for (auto x : v)
            assert(0 <= x && x < (1L << 47));
    return W;
}
using Small = map<array<int, 6>, Z>;
Small fix_t(int t) {
    Small out;
    Z val[23];
    for (int j = 0; j <= t; j++) {
        mpz_ui_pow_ui(val[j].get_mpz_t(), 5, j);
        Z y;
        mpz_ui_pow_ui(y.get_mpz_t(), 12, 22 - j);
        val[j] *= y * bin[22 - j][t - j];
    }
    for (auto &a : source)
        if (a.t <= t) {
            int f = freq.at({a.u, a.v, a.w});
            out[{a.c, a.r, f, a.w, a.s, a.m}] += val[a.t] * a.x;
        }
    return out;
}
Box fix_X(const Small &S, int sw, int ix) {
    int nl = sw ? 25 : 17;
    Box R(11, 13, nl);
    for (auto &[k, y] : S) {
        auto [c, r, f, q, s, m] = k;
        auto &v = angleweights(s, m, q, sw)[ix];
        for (int l = 0; l < nl; l++)
            if (v[l])
                mpz_addmul_ui(R.get(c, r, l).a[f].get_mpz_t(), y.get_mpz_t(), v[l]);
    }
    return R;
}
// R=r/t. Branch A has R=x²y and c=x. D has R=x(x+(1-x)y) and c=x.
// E has R=y and c=xy. C has R=1+y/2, c=x.
Box patch(Box &R, char g) {
    int nx = g == 'E' || g == 'C' ? 11 : 33;
    int ny = g == 'E' ? 21 : 13;
    Box B(nx, ny, R.nl);
    for (int i = 0; i < R.nx; i++)
        for (int j = 0; j < R.ny; j++)
            for (int k = 0; k < R.nl; k++) {
                if (i + 2 * j > 32 || i + j > 20) {
                    for (auto &a : R.get(i, j, k).a)
                        assert(a == 0);
                    continue;
                }
                auto &p = R.get(i, j, k);
                if (g == 'A')
                    B.get(i + 2 * j, j, k).add(p);
                else if (g == 'E')
                    B.get(i, i + j, k).add(p);
                else if (g == 'C') {
                    for (int z = 0; z <= j; z++)
                        B.get(i, z, k).addmul(p, bin[j][z] << (12 - z));
                } else if (g == 'D') {
                    // x^i x^j times [(x+y')/(1+y')]^j, y'=y/(1-y).
                    for (int z = 0; z <= j; z++)
                        for (int y = z; y <= 12 - j + z; y++)
                            B.get(i + 2 * j - z, y, k).addmul(p, bin[j][z] * bin[12 - j][y - z]);
                } else
                    assert(false);
            }
    B.homogenize(0);
    if (g != 'D')
        B.homogenize(1);
    return B;
}
void readfile(const char *path) {
    for (int i = 0; i <= 44; i++)
        for (int j = 0; j <= i; j++)
            bin[i][j] = j == 0 ? 1 : bin[i - 1][j] + bin[i - 1][j - 1];
    ifstream f(path);
    Term a;
    while (f >> a.t >> a.c >> a.r >> a.u >> a.v >> a.w >> a.s >> a.m >> a.x) {
        assert(a.t >= 0 && a.t <= 22 && a.c >= 0 && a.c <= 10 && a.r >= 0 && a.r <= 12);
        assert(a.u >= 0 && a.u <= 4 && a.v >= -3 && a.v <= 3 && a.w >= 0 && a.w <= 6);
        assert(a.s >= 0 && a.s <= 12 - a.w && a.m >= 0 && a.m <= 8 - a.w);
        assert(a.x >= -300000 && a.x <= 300000);
        source.push_back(a);
        freq[{a.u, a.v, a.w}] = 0;
    }
    int h = 0;
    for (auto &kv : freq) {
        assert(h < N);
        kv.second = h++;
    }
    assert((h == N && freq.at({0, 0, 0}) == 0));
    assert(source.size() == 47438);
}

long trig(int x, int n, int j) {
    long y = 0;
    for (int z = 0; z <= j && z <= 2 * abs(x); z++)
        if (!((j - z) & 1))
            y += bin[2 * abs(x)][z] * bin[n - abs(x)][(j - z) / 2] *
                 (((z / 2 + (z % 2 && x < 0)) & 1) ? -1 : 1);
    return y;
}
struct FreqMatrix {
    int h, w;
    array<array<int, N>, 128> data{};
    FreqMatrix(int n, int m) : h(n + 1), w(m + 1) {
        assert(h * w * 2 <= 128);
        for (auto [k, f] : freq) {
            auto [x, y, e] = k;
            for (int i = 0; i < h; i++)
                for (int j = 0; j < w; j++) {
                    int a = i * w + j;
                    data[a * 2][f] = trig(x, n, 2 * i) * trig(y, m, 2 * j);
                    data[a * 2 + 1][f] = -trig(x, n, 2 * i + 1) * trig(y, m, 2 * j + 1);
                }
        }
    }
};
long count1 = 0, count2 = 0, count3 = 0, count4 = 0, count5 = 0, boxes = 0;
bool tritest(const Poly &P, int ord) {
    // All values below are exact, including the continuants.
    static FreqMatrix M[] = {FreqMatrix(4, 3), FreqMatrix(6, 5), FreqMatrix(7, 7)};
    auto &A = M[ord];
    for (int k : {6, 0, 5, 4, 3, 2, 1}) {
        Z V[N];
        for (auto [s, i] : freq) {
            int d = s[2];
            V[i] = P.a[i] * (k >= d ? bin[6 - d][k - d] : 0);
        }
        for (int l = 0; l <= A.h + A.w - 2; l++) {
            Z a = 1, b = 1, c, d, u, v;
            for (int i = max(0, l - A.w + 1); i <= min(A.h - 1, l); i++) {
                int j = l - i;
                c = 0;
                d = 0;
                auto &E = A.data[2 * (i * A.w + j)];
                for (int f = 0; f < N; f++) {
                    if (E[f] > 0)
                        mpz_addmul_ui(c.get_mpz_t(), V[f].get_mpz_t(), E[f]);
                    if (E[f] < 0)
                        mpz_submul_ui(c.get_mpz_t(), V[f].get_mpz_t(), -E[f]);
                }
                if (c < 0)
                    return false;
                if (i > 0 && j + 1 < A.w) {
                    auto &O = A.data[2 * ((i - 1) * A.w + j) + 1];
                    for (int f = 0; f < N; f++) {
                        if (O[f] > 0)
                            mpz_addmul_ui(d.get_mpz_t(), V[f].get_mpz_t(), O[f]);
                        if (O[f] < 0)
                            mpz_submul_ui(d.get_mpz_t(), V[f].get_mpz_t(), -O[f]);
                    }
                }
                if (d == 0) {
                    a = 1;
                    b = 2 * c;
                } else {
                    if (b == 0)
                        return false;
                    v = 2 * c * b - d * d * a;
                    if (v < 0)
                        return false;
                    swap(a, b);
                    swap(b, v);
                }
            }
        }
    }
    return true;
}
bool phase(const Poly &p) {
    count1++;
    if (p.lower() >= 0)
        return true;
    count2++;
    if (p.sum() < 0 || p.a[0] < 0)
        return false;
    // triangle inequality on the unit disk
    Z cost = 0, x = 0, y = 0;
    for (auto const &[k, i] : freq) {
        auto [a, b, d] = k;
        if (abs(a) + d == 1) {
            if (a)
                x += p.a[i];
            else
                y += p.a[i];
        } else if (p.a[i] > 0) {
            x += p.a[i] * a * (a + d);
            y += p.a[i] * d * (a + d);
        }
    }
    if (p.sum() >= 2 * (max(x, Z(0)) + max(y, Z(0))))
        return true;
    count3++;
    if (tritest(p, 0))
        return true;
    count4++;
    if (tritest(p, 1))
        return true;
    count5++;
    return tritest(p, 2);
}
using Coord = array<int, 3>;
ofstream proof;
string code(const Coord &c) { return to_string(c[0]) + " " + to_string(c[1]) + " " + to_string(c[2]); }
Z capacity(Poly &p, bool tight) {
    Z lo = p.lower(), hi = p.sum();
    if (lo == hi || (!tight && lo > 0 && 2 * lo >= hi))
        return lo;
    Poly q = p;
    q.a[0] -= hi;
    if (phase(q))
        return hi;
    int reps = tight ? 8 : 4;
    while (reps-- > 0) {
        Z m = (lo + hi) >> 1;
        q.a[0] = p.a[0] - m;
        if (phase(q))
            lo = m;
        else
            hi = m;
    }
    return lo;
}
int pairsused = 0, phaseblocks = 0;
bool pairup(Box &B, const vector<Coord> &bad, const vector<int> &live, bool tight = false) {
    if (bad.size() > 670)
        return false;
    ostringstream lines;
    map<Coord, Z> cache;
    auto cap = [&](Coord c) -> Z & {
        if (!cache.count(c))
            cache[c] = capacity(B.get(c[0], c[1], c[2]), tight);
        return cache[c];
    };
    for (auto &c : bad) {
        Z need = -cap(c);
        if (need <= 0)
            return false;
        Z best = 0;
        Coord a0{}, b0{};
        for (auto m : {Coord{-1, 0, 1}, Coord{0, -1, 1}, Coord{-1, 0, 0}, Coord{0, -1, 0},
                       Coord{0, 0, 1}, Coord{-1, 1, 0}, Coord{1, 1, 0}}) {
            Coord a = c, b = c;
            bool ok = true;
            for (int h = 0; h < 3; h++) {
                a[h] += m[h];
                b[h] -= m[h];
                if (min(a[h], b[h]) < 0 || max(a[h], b[h]) >= B.len(h))
                    ok = false;
            }
            if (!ok || !live[a[2]] || !live[b[2]])
                continue;
            auto &u = cap(a);
            auto &v = cap(b);
            if (u <= 0 || v <= 0)
                continue;
            if (u * v > best) {
                best = u * v;
                a0 = a;
                b0 = b;
                if (4 * best >= need * need && !tight)
                    break;
            }
        }
        if (4 * best < need * need)
            return false;
        // Spend just enough of the two lower bounds.
        auto &u = cap(a0);
        auto &v = cap(b0);
        Z ss;
        mpz_sqrt(ss.get_mpz_t(), best.get_mpz_t());
        ss *= 2;
        Z ca = u, cb = v;
        if (ss < need) {
            u = 0;
            v = 0;
        } else {
            u -= ((u * need + ss - 1) / ss);
            v -= ((v * need + ss - 1) / ss);
        }
        ca -= u;
        cb -= v;
        assert(ca >= 0 && cb >= 0 && 4 * ca * cb >= need * need);
        lines << code(a0) << " " << code(b0) << " " << ca << " " << cb << " " << need << "\n";
        cap(c) = 0;
    }
    proof << "M " << bad.size() << "\n" << lines.str();
    pairsused += bad.size();
    return true;
}
// Exploit the common complex phase in a tridiagonal block of monomials.
struct Aff {
    Z c, b, x, y;
    Aff(const Poly &p) {
        static int f = freq.at({1, 0, 0}), g = freq.at({0, 1, 1}), h = freq.at({1, -1, 1});
        b = p.a[f];
        c = p.lower() + abs(b) + abs(p.a[g]) + abs(p.a[h]);
        x = p.a[g] * p.a[g] + p.a[h] * p.a[h];
        y = 2 * p.a[g] * p.a[h];
    }
    Z low(int left, int right) const {
        int j = b > 0 ? left : right, k = y > 0 ? right : left;
        Z a = 4096 * x + k * y, z;
        mpz_sqrt(z.get_mpz_t(), a.get_mpz_t());
        z += int(z * z < a);
        return c * 4096 + b * j - 64 * z;
    }
};
bool pairinterval(const Aff &a, const Aff &b, const Aff &m, int x, int y) {
    Z A = a.low(x, y), B = b.low(x, y), M = m.low(x, y);
    if (A >= 0 && B >= 0 && (M >= 0 || 4 * A * B >= M * M))
        return true;
    if (y - x < 2)
        return false;
    int z = (x + y) / 2;
    return pairinterval(a, b, m, x, z) && pairinterval(a, b, m, z, y);
}
bool phase_pair(const Poly &a, const Poly &b, const Poly &m, int share) {
    assert(share == 1);
    return pairinterval(Aff(a), Aff(b), Aff(m), -4096, 4096);
}
bool simple_pairs(Box &B, const vector<Coord> &bad, const vector<int> &live) {
    set<Coord> used;
    ostringstream lines;
    for (auto &z : bad) {
        auto [x, y, l] = z;
        if (l != 1 || !live[0] || !live[2])
            return false;
        bool success = false;
        for (int d : {0, 1, 2}) {
            Coord a{x - (d == 0), y - (d == 1), 2}, b{x + (d == 0), y + (d == 1), 0};
            if (a[0] < 0 || a[1] < 0 || b[0] >= B.nx || b[1] >= B.ny || used.count(a) || used.count(b))
                continue;
            if (phase_pair(B.get(a[0], a[1], 2), B.get(b[0], b[1], 0), B.get(x, y, 1), 1)) {
                lines << code(a) << " " << code(b) << "\n";
                success = true;
                used.insert(a);
                used.insert(b);
                break;
            }
        }
        if (!success)
            return false;
    }
    proof << "I " << bad.size() << "\n" << lines.str();
    phaseblocks += bad.size();
    return true;
}
int levels = 0;
bool certify(Box &B, vector<int> live, string label, int depth = 0) {
    vector<Coord> bad;
    boxes++;
    levels = max(levels, depth);
    for (int i = 0; i < B.nx; i++)
        for (int j = 0; j < B.ny; j++)
            for (int k = 0; k < B.nl; k++)
                if (live[k] && !phase(B.get(i, j, k)))
                    bad.push_back({i, j, k});
    if (bad.empty()) {
        proof << "P\n";
        return true;
    }
    if (simple_pairs(B, bad, live) || pairup(B, bad, live, depth >= 3))
        return true;
    if (depth >= 11) {
        auto [x, y, l] = bad.front();
        cout << " FAILED " << label << " bad=" << bad.size() << " #" << x << "," << y << "," << l
             << " sum=" << B.get(x, y, l).sum().get_d() << endl;
        return false;
    }
    // Coefficients in l already positive on their own can be set aside.
    vector<int> keep(live.size());
    int low = 0;
    for (auto [x, y, l] : bad) {
        keep[l] = 1;
        if (l <= 2)
            keep[0] = keep[1] = keep[2] = 1;
        if (x < 5)
            low++;
    }
    for (int i = 0; i < B.nl; i++)
        keep[i] = keep[i] && live[i];
    int axis = depth % 2;
    if (low > 0 && depth % 2 == 0)
        axis = 1;
    if (low > 0 && depth % 2 == 1)
        axis = 0;
    int mask = 0;
    for (int i = 0; i < B.nl; i++)
        mask |= keep[i] << i;
    proof << "S " << axis << " " << mask << "\n";
    for (bool right : {false, true}) {
        Box A = B;
        A.half(axis, right);
        if (!certify(A, keep, label + "xyXY"[2 * right + axis], depth + 1))
            return false;
    }
    return true;
}
// At two low t coefficients take one block in the X variable before
// treating individual X coefficients. The center is (19,1) in X and x.
void edge(const Small &S, char g) {
    vector<Box> boxes;
    for (int i = 18; i <= 20; i++) {
        auto R = fix_X(S, 0, i);
        boxes.push_back(patch(R, g));
    }
    int f = freq.at({0, 0, 2});
    for (int j = 0; j < boxes[0].ny; j++)
        for (int k = 0; k < 17; k++) {
            auto &p = boxes[0].get(0, j, k);
            auto &m = boxes[1].get(1, j, k);
            auto &q = boxes[2].get(2, j, k);
            assert(q.a[f] >= 0);
            Z a = p.lower(), b = q.lower() + q.a[f], w = m.lower();
            assert(a >= 0 && b >= 0 && (w >= 0 || a * b >= w * w));
        }
}
int main(int argc, char **argv) {
    assert(argc == 3 || (argc == 4 && string(argv[3]) == "--edge"));
    bool quick = argc == 4;
    readfile(argv[1]);
    proof.open(argv[2]);
    assert(proof);
    int roots = 0;
    for (int t = 0; t <= 22; t++) {
        Small S = fix_t(t);
        if (t <= 1)
            for (char g : string("EC"))
                edge(S, g);
        if (quick && t > 1)
            break;
        for (int sw : {0, 1})
            for (int ix = 1; ix <= 20; ix++) {
                if (quick && (sw || ix < 18))
                    continue;
                Box R = fix_X(S, sw, ix);
                for (char g : string("ADEC")) {
                    if (quick && g != 'E' && g != 'C')
                        continue;
                    auto B = patch(R, g);
                    if (t <= 1 && sw == 0 && ix >= 18 && (g == 'E' || g == 'C')) {
                        // Reserve half of each outer coefficient and all of the middle.
                        for (auto &term : B.p)
                            term.shl(1);
                        for (int j = 0; j < B.ny; j++)
                            for (int k = 0; k < B.nl; k++) {
                                auto &entry = B.get(ix - 18, j, k);
                                if (ix == 19)
                                    entry = Poly{};
                                else
                                    for (auto &value : entry.a)
                                        value >>= 1;
                            }
                    }
                    proof << "R " << t << " " << sw << " " << ix << " " << g << "\n";
                    assert(certify(B, vector<int>(B.nl, 1), string(1, g) + to_string(ix) + "-"));
                    roots++;
                }
            }
        cout << "index " << t << " complete, " << roots << " roots" << endl;
    }
    if (quick) {
        cout << "edge checks complete" << endl;
        return 0;
    }
    assert(roots == 3680);
    proof << "END\n";
    proof.close();
    assert(proof);
    cout << boxes << " boxes, " << pairsused << " scalar pairs, " << phaseblocks
         << " interval pairs, depth " << levels << endl;
}
