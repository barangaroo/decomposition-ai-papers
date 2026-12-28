// Standalone verifier. Rebuild the homogeneous grids from the second derivation.
// The witness specifies how to group coefficients and subdivide, never their values.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using Big = mpz_class;
static_assert(sizeof(long) >= 8);
constexpr int F = 42;
using Index = array<int, 3>;
using Entry = array<Big, F>;
struct Variable {
    int i, j, k, f, w, s, m, n;
};
vector<Variable> terms;
vector<Index> basis;
int id(Index z) {
    auto i = find(basis.begin(), basis.end(), z) - basis.begin();
    assert(i < F);
    return int(i);
}
void parse_terms(string path) {
    ifstream in(path);
    assert(in);
    vector<array<int, 9>> raw;
    set<Index> all;
    int i, j, k, u, v, w, s, m, n;
    while (in >> i >> j >> k >> u >> v >> w >> s >> m >> n) {
        assert(i >= 0 && j >= 0 && k >= 0 && i <= 22 && j <= 10 && k <= 12 && j + k <= 20 &&
               j + 2 * k <= 32);
        assert(u >= 0 && u <= 4 && v >= -3 && v <= 3 && w >= 0 && w <= 6 && abs(v) <= w);
        assert(m >= 0 && s >= 0 && s <= 12 - w && m <= 8 - w && n >= -300000 && n <= 300000);
        all.insert({u, v, w});
        raw.push_back({i, j, k, u, v, w, s, m, n});
    }
    assert(in.eof() && all.size() == F && raw.size() == 47438);
    basis.assign(all.begin(), all.end());
    assert(id({0, 0, 0}) == 0);
    for (auto [i, j, k, u, v, w, s, m, n] : raw)
        terms.push_back({i, j, k, id({u, v, w}), w, s, m, n});
}
long choose(int n, int k) {
    if (k < 0 || n < k)
        return 0;
    assert(n <= 32);
    long y = 1;
    for (int i = 1; i <= k; i++)
        y = (y * (n - i + 1)) / i;
    return y;
}
Big power(int x, int n) {
    Big v = 1;
    while (n-- > 0)
        v *= x;
    return v;
}
void plus_times(Big &z, const Big &x, long a) {
    if (a == 0 || x == 0)
        return;
    if (a < 0)
        mpz_submul_ui(z.get_mpz_t(), x.get_mpz_t(), -a);
    else
        mpz_addmul_ui(z.get_mpz_t(), x.get_mpz_t(), a);
}

// Direct product with nonnegative factors in Z and L (two half-angle variables).
using Angular = array<array<long, 25>, 21>;
map<array<int, 4>, Angular> early;
const Angular &angle(int order, int s, int m, int q) {
    array<int, 4> key{order, s, m, q};
    auto it = early.find(key);
    if (it != early.end())
        return it->second;
    int a = 12, b = 8;
    if (order) {
        swap(a, b);
        swap(s, m);
    }
    Angular D{};
    D[q][q] = 1L << (2 * q);
    auto mul = [&](int count, vector<Index> factor) {
        assert(count >= 0);
        while (count--) {
            Angular E{};
            for (int i = 0; i <= 20; i++)
                for (int j = 0; j <= 24; j++)
                    if (D[i][j]) {
                        for (auto [x, y, p] : factor) {
                            assert(i + x <= 20 && j + y <= 24);
                            E[i + x][j + y] += p * D[i][j];
                        }
                    }
            D = E;
        }
    };
    mul(a - s - q, {{0, 0, 1}, {1, 0, 2}});
    mul(q, {{0, 0, 1}, {1, 0, 1}, {0, 1, 1}, {1, 1, 1}});
    mul(m, {{0, 0, 1}, {0, 1, 2}, {0, 2, 1}, {1, 0, 1}, {1, 1, 2}});
    mul(b - m - q, {{0, 0, 1}, {0, 1, 2}, {0, 2, 1}, {1, 0, 1}, {1, 1, 2}, {1, 2, 2}});
    return early.emplace(key, D).first->second;
}
using Table = map<array<int, 6>, Big>;
Table tcoeff(int a) {
    array<Big, 23> tw;
    for (int j = 0; j <= a; j++)
        tw[j] = choose(22 - j, a - j) * power(12, 22 - j) * power(5, j);
    Table out;
    for (auto x : terms)
        if (x.i <= a)
            plus_times(out[{x.j, x.k, x.f, x.s, x.m, x.w}], tw[x.i], x.n);
    return out;
}
using Line = vector<Entry>;
struct Grid {
    int a, b, c;
    Line data;
    Grid(int n, int m, int d) : a(n), b(m), c(d), data(n * m * d) {}
    Entry &at(int x, int y, int k) {
        assert(x >= 0 && x < a && y >= 0 && y < b && k >= 0 && k < c);
        return data[(x * b + y) * c + k];
    }
    Entry &at(Index i) { return at(i[0], i[1], i[2]); }
};
Grid angles(const Table &T, int order, int z) {
    Grid ans(11, 13, order ? 25 : 17);
    for (const auto &[i, w] : T) {
        auto [a, b, f, s, m, q] = i;
        auto &coeff = angle(order, s, m, q)[z];
        for (int k = 0; k < ans.c; k++)
            plus_times(ans.at(a, b, k)[f], w, coeff[k]);
    }
    return ans;
}

// Homogeneous coefficient of c^j R^k at u^x v^y. Use the four
// rational substitutions directly, without the generator's recurrences.
long weight(char patch, int j, int k, int x, int y) {
    if (patch == 'A')
        return choose(32 - j - 2 * k, x - j - 2 * k) * choose(12 - k, y - k);
    if (patch == 'E')
        return choose(10 - j, x - j) * choose(20 - j - k, y - j - k);
    long t = 0;
    if (patch == 'D') {
        for (int i = 0; i <= k; i++)
            t += choose(k, i) * choose(32 - j - 2 * k, x - j - 2 * k + i) * choose(12 - i, y - i);
    } else {
        assert(patch == 'C');
        for (int i = 0; i <= k; i++)
            t += choose(k, i) * choose(10 - j, x - j) * choose(12 - i, y - i) * (1L << (12 - i));
    }
    return t;
}
struct Contribution {
    int x, y;
    long z;
};
map<Index, vector<Contribution>> weights;
Grid make(char patch, Grid &src) {
    Grid H(patch == 'A' || patch == 'D' ? 33 : 11, patch == 'E' ? 21 : 13, src.c);
    for (int j = 0; j <= 10; j++)
        for (int k = 0; k <= 12; k++)
            if (j + k <= 20 && j + 2 * k <= 32) {
                Index key{patch, j, k};
                if (!weights.count(key)) {
                    vector<Contribution> tmp;
                    for (int x = 0; x < H.a; x++)
                        for (int y = 0; y < H.b; y++) {
                            long w = weight(patch, j, k, x, y);
                            assert(w >= 0);
                            if (w)
                                tmp.push_back({x, y, w});
                        }
                    weights[key] = tmp;
                }
                auto &stencil = weights.at(key);
                for (int n = 0; n < src.c; n++) {
                    auto &row = src.at(j, k, n);
                    vector<int> nz;
                    for (int f = 0; f < F; f++)
                        if (row[f] != 0)
                            nz.push_back(f);
                    if (nz.empty())
                        continue;
                    for (auto [x, y, q] : stencil) {
                        auto &dest = H.at(x, y, n);
                        for (int f : nz)
                            plus_times(dest[f], row[f], q);
                    }
                }
            }
    return H;
}

using Tiny = array<long, 9>;
struct SinCos {
    Tiny real, imag;
};
// Complex multiplication by (1-x²)+2ix, followed by padding with (1+x²).
SinCos tangents(int k, int d) {
    SinCos t{};
    t.real[0] = 1;
    for (int n = 0; n < d; n++) {
        SinCos next{};
        for (int j = 0; j <= n; j++) {
            long a = t.real[j], b = t.imag[j];
            next.real[j] += a;
            next.imag[j] += b;
            if (n < abs(k)) {
                int p = k > 0 ? 2 : -2;
                next.real[j + 1] += -a - p * b;
                next.imag[j] += p * a;
                next.imag[j + 1] -= b;
            } else {
                next.real[j + 1] += a;
                next.imag[j + 1] += b;
            }
        }
        t = next;
    }
    return t;
}
struct Circle {
    int d, h;
    long w[8][8][2][F]{};
    Circle(int u, int v) : d(u), h(v) {
        for (int f = 0; f < F; f++) {
            auto [i, j, q] = basis[f];
            auto a = tangents(i, u), b = tangents(j, v);
            for (int x = 0; x <= d; x++)
                for (int y = 0; y <= h; y++) {
                    w[x][y][0][f] = 2 * a.real[x] * b.real[y];
                    w[x][y][1][f] = -a.imag[x] * b.imag[y];
                }
        }
    }
    bool nonnegative(const Entry &A) const {
        for (int rb = 6; rb >= 0; --rb) {
            Entry coeff;
            for (int f = 0; f < F; f++)
                coeff[f] = A[f] * choose(6 - basis[f][2], 6 - rb);
            for (int l = 0; l <= d + h; l++) {
                // Work backwards through this antidiagonal of monomials.
                // Eliminate each vertex using an exact rational pivot.
                Big num = 0, den = 1, edge = 0;
                for (int i = min(l, d); i >= max(0, l - h); i--) {
                    int j = l - i;
                    Big cur = 0;
                    for (int f = 0; f < F; f++)
                        plus_times(cur, coeff[f], w[i][j][0][f]);
                    if (cur < 0)
                        return false;
                    if (edge == 0) {
                        num = cur;
                        den = 1;
                    } else {
                        if (num <= 0)
                            return false;
                        Big next = cur * num - edge * edge * den;
                        if (next < 0)
                            return false;
                        den = num;
                        num = next;
                    }
                    edge = 0;
                    if (i > 0 && j < h)
                        for (int f = 0; f < F; f++)
                            plus_times(edge, coeff[f], w[i - 1][j][1][f]);
                }
            }
        }
        return true;
    }
};
long tested = 0, full = 0;
void nonnegative(const Entry &B) {
    tested++;
    Big v = B[0], t = B[0];
    for (int f = 1; f < F; f++) {
        v -= abs(B[f]);
        t += B[f];
    }
    if (v >= 0)
        return;
    assert(t >= 0);
    Big du = 0, dv = 0;
    for (int f = 1; f < F; f++) {
        auto [i, j, k] = basis[f];
        if (B[f] > 0 || i + k == 1) {
            du += B[f] * i * (i + k);
            dv += B[f] * k * (i + k);
        }
    }
    if (du > 0)
        t -= 2 * du;
    if (dv > 0)
        t -= 2 * dv;
    if (t >= 0)
        return;
    full++;
    static const Circle small(4, 3), medium(6, 5), large(7, 7);
    assert(small.nonnegative(B) || medium.nonnegative(B) || large.nonnegative(B));
}

Big bound(const Entry &v, int l, int h) {
    auto f = id({1, 0, 0}), g = id({0, 1, 1}), r = id({1, -1, 1});
    Big a = v[0];
    for (int i = 1; i < F; i++)
        if (i != f && i != g && i != r)
            a -= abs(v[i]);
    Big square = 4096 * (v[g] * v[g] + v[r] * v[r]) + 2 * max(l * v[g] * v[r], h * v[g] * v[r]);
    assert(square >= 0);
    // Round up to the next integer in units of 1/4096.
    Big z;
    square *= 4096;
    mpz_sqrt(z.get_mpz_t(), square.get_mpz_t());
    if (z * z < square)
        ++z;
    return 4096 * a + min(l * v[f], h * v[f]) - z;
}
void three(const Entry &left, const Entry &middle, const Entry &right, int l = -4096, int h = 4096) {
    auto a = bound(left, l, h), b = bound(right, l, h), c = bound(middle, l, h);
    if (a >= 0 && b >= 0 && (c >= 0 || 4 * a * b >= c * c))
        return;
    assert(h - l > 1);
    int m = (l + h) / 2;
    three(left, middle, right, l, m);
    three(left, middle, right, m, h);
}

// Read one branch certificate. A split records the unproved L indices.
// Check all omitted indices here. Each retained index must occur on both sides.
int nodes = 0, scalar = 0, inter = 0;
Index read_index(istream &f, Grid &H, int mask) {
    Index z;
    assert(f >> z[0] >> z[1] >> z[2]);
    H.at(z);
    assert((mask >> z[2]) & 1);
    return z;
}
Grid divide(Grid &H, int axis, bool upper, int mask) {
    Grid next(H.a, H.b, H.c);
    int d = (axis ? H.b : H.a) - 1;
    for (int i = 0; i < H.a; i++)
        for (int j = 0; j < H.b; j++)
            for (int k = 0; k < H.c; k++) {
                if (!((mask >> k) & 1))
                    continue;
                int n = axis ? j : i;
                auto &src = H.at(i, j, k);
                for (int p = upper ? 0 : n; p <= (upper ? n : d); p++) {
                    long m = upper ? choose(n, p) : choose(d - n, p - n);
                    m <<= (upper ? p : d - p);
                    auto &dst = next.at(axis ? i : p, axis ? p : j, k);
                    for (int f = 0; f < F; f++)
                        plus_times(dst[f], src[f], m);
                }
            }
    return next;
}
void check(istream &proof, Grid &H, int mask, int depth = 0) {
    nodes++;
    assert(mask > 0 && depth <= 11);
    char code;
    assert(proof >> code);
    int todo = 0, axis = 0;
    set<Index> grouped;
    if (code == 'I' || code == 'M') {
        int n;
        assert(proof >> n);
        assert(n > 0 && n <= int(H.data.size()));
        for (int r = 0; r < n; r++) {
            auto a = read_index(proof, H, mask), b = read_index(proof, H, mask);
            assert(a != b);
            Index m;
            for (int i = 0; i < 3; i++) {
                assert((a[i] + b[i]) % 2 == 0);
                m[i] = (a[i] + b[i]) / 2;
            }
            assert((mask >> m[2]) & 1);
            if (code == 'I') {
                for (auto x : {a, m, b})
                    assert(grouped.insert(x).second);
                three(H.at(a), H.at(m), H.at(b));
                inter++;
            } else {
                Big u, v, w;
                assert(proof >> u >> v >> w);
                assert(u >= 0 && v >= 0 && w > 0 && 4 * u * v >= w * w);
                H.at(a)[0] -= u;
                H.at(b)[0] -= v;
                H.at(m)[0] += w;
                scalar++;
            }
        }
    } else if (code == 'S') {
        assert(proof >> axis >> todo);
        assert((axis == 0 || axis == 1) && todo > 0 && (todo & mask) == todo);
    } else
        assert(code == 'P');
    for (int i = 0; i < H.a; i++)
        for (int j = 0; j < H.b; j++)
            for (int k = 0; k < H.c; k++) {
                if (((mask ^ todo) >> k) & 1) {
                    Index z{i, j, k};
                    if (!grouped.count(z))
                        nonnegative(H.at(z));
                }
            }
    if (todo)
        for (bool upper : {false, true}) {
            auto child = divide(H, axis, upper, todo);
            check(proof, child, todo, depth + 1);
        }
}
void reserve_ends(Grid &H, int z) {
    // H is rescaled by two after removing the adjacent-X triple.
    for (int i = 0; i < H.a; i++)
        for (int j = 0; j < H.b; j++)
            for (int k = 0; k < H.c; k++) {
                auto &e = H.at(i, j, k);
                if (i == z - 18 && z == 19)
                    e = Entry{};
                else if (i != z - 18)
                    for (auto &x : e)
                        x *= 2;
            }
}
void adjacent(const Table &T, char patch) {
    vector<Grid> G;
    for (int z : {18, 19, 20}) {
        auto slice = angles(T, 0, z);
        G.emplace_back(make(patch, slice));
    }
    for (int j = 0; j < G[0].b; j++)
        for (int k = 0; k < G[0].c; k++) {
            auto &A = G[0].at(0, j, k);
            auto &M = G[1].at(1, j, k);
            auto &B = G[2].at(2, j, k);
            Big a = A[0], b = B[0], m = 0;
            for (int f = 0; f < F; f++) {
                if (f) {
                    a -= abs(A[f]);
                    if (basis[f][0] || basis[f][1] || B[f] < 0)
                        b -= abs(B[f]);
                }
                m += abs(M[f]);
            }
            assert(a >= 0 && b >= 0 && a * b >= m * m);
        }
}
int main(int argc, char **argv) {
    assert(argc == 3);
    parse_terms(argv[1]);
    ifstream proof(argv[2]);
    assert(proof);
    int roots = 0;
    for (int i = 0; i <= 22; i++) {
        auto T = tcoeff(i);
        if (i <= 1)
            for (char patch : {'E', 'C'})
                adjacent(T, patch);
        for (int order = 0; order <= 1; order++)
            for (int z = 1; z <= 20; z++) {
                auto data = angles(T, order, z);
                for (char patch : string("ADEC")) {
                    char root, p;
                    int it, s, j;
                    assert(proof >> root >> it >> s >> j >> p);
                    assert(root == 'R' && it == i && s == order && j == z && p == patch);
                    auto H = make(patch, data);
                    if (i <= 1 && !order && z >= 18 && (p == 'C' || p == 'E'))
                        reserve_ends(H, z);
                    check(proof, H, (1 << H.c) - 1);
                    roots++;
                }
            }
        cout << "accepted through " << i << ", roots " << roots << endl;
    }
    string stop;
    assert(roots == 3680 && proof >> stop && stop == "END");
    assert(!(proof >> stop) && proof.eof());
    cout << "checked " << nodes << " nodes, " << scalar << " scalar and " << inter
         << " interval triples. " << tested << " coefficient tests including " << full
         << " circle checks." << endl;
}
