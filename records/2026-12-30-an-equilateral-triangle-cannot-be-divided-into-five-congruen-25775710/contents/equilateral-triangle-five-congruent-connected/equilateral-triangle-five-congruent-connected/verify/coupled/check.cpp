// Check the corner certificates by rational clipping of an eight-dimensional simplex.
// No trigonometric library, floating point arithmetic, or optimization package is used.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <boost/multiprecision/cpp_int.hpp>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using i64 = int64_t;
using I = __int128_t;
using U = __uint128_t;
using Wide = boost::multiprecision::uint256_t;
using Row = array<int, 9>;
using Point = array<U, 9>;
using Grid = array<i64, 9>;
constexpr i64 B = 1000000000000LL, K = 1000000000LL, guard = 200;
long long cuts = 0, checked = 0, leaves = 0, empty_nodes = 0;
int maxdepth = 0;
inline int bits(U t) {
    return popcount(uint64_t(t)) + popcount(uint64_t(t >> 64));
}
i64 ceildiv(I a, I b) {
    assert(a >= 0 && b > 0 && a / b < (I(1) << 60));
    return i64((a + b - 1) / b);
}
i64 unit(U a, U b) {
    assert(a <= b && b > 0 && b < (U(1) << 106));
    U n = a * 1000000;
    return i64(n / b) * 1000000 + i64((n % b) * 1000000 / b);
}
struct Vertex {
    Point v;
    U active;
    Grid u;
    Vertex(const Point &x, U a) : v(x), active(a) {
        U t = 0;
        for (U w : x) {
            assert(w < (U(1) << 101));
            t += w;
        }
        assert(t);
        for (int i = 0; i < 9; i++)
            u[i] = unit(v[i], t);
    }
    I eval(const Row &r) const {
        I a = 0;
        for (int i = 0; i < 9; i++)
            a += I(v[i]) * r[i];
        return a;
    }
};
template <typename T> Point intersect(const Point &p, U a, const Point &q, U b) {
    T g = 0;
    array<T, 9> raw;
    for (int i = 0; i < 9; i++) {
        T u = T(a) * q[i] + T(b) * p[i];
        raw[i] = u;
        if (!g)
            g = u;
        else if (u && g != 1) {
            while (u) {
                T k = g % u;
                g = u;
                u = k;
            }
        }
    }
    assert(g);
    Point v{};
    for (int i = 0; i < 9; i++) {
        T z = raw[i] / g;
        assert(z < (T(1) << 101));
        v[i] = U(z);
    }
    return v;
}
struct Poly {
    vector<Vertex> a;
    int n = 9;
    void start() {
        for (int i = 0; i < 9; ++i) {
            Point v{};
            v[i] = 1;
            a.emplace_back(v, U(511) ^ (U(1) << i));
        }
    }
    void split(const Row &r, Poly *rest = nullptr) {
        i64 sq = 0;
        for (int x : r) {
            assert(-32768 <= x && x <= 32768);
            sq += i64(x) * x;
        }
        assert(sq > 0 && sq <= (1LL << 30));
        assert(n < 128);
        U bit = U(1) << n;
        vector<Vertex> out;
        out.reserve(a.size() + 4);
        vector<pair<const Vertex *, U>> plus, minus;
        for (const Vertex &v : a) {
            I w = v.eval(r);
            if (w > 0) {
                out.push_back(v);
                plus.emplace_back(&v, U(w));
            } else if (w < 0) {
                if (rest)
                    rest->a.push_back(v);
                minus.emplace_back(&v, U(-w));
            } else {
                out.push_back(v);
                out.back().active |= bit;
                if (rest)
                    rest->a.push_back(out.back());
            }
        }
        for (auto &[p, u] : plus)
            for (auto &[q, v] : minus) {
                U shared = p->active & q->active;
                if (bits(shared) < 7)
                    continue;
                // The endpoints are adjacent iff the common face has no third vertex.
                if (bits(p->active) > 8 && bits(q->active) > 8) {
                    bool more = false;
                    for (auto &w : a)
                        if (&w != p && &w != q && (w.active & shared) == shared) {
                            more = true;
                            break;
                        }
                    if (more)
                        continue;
                }
                U high = 0;
                for (int j = 0; j < 9; j++)
                    high |= p->v[j] | q->v[j];
                const bool small = high < (U(1) << 54);
                Point x =
                    small ? intersect<U>(p->v, u, q->v, v) : intersect<Wide>(p->v, u, q->v, v);
                out.emplace_back(x, shared | bit);
                if (rest)
                    rest->a.push_back(out.back());
            }
        a = move(out);
        ++n;
        if (rest)
            rest->n = n;
    }
};
struct State {
    int h, sw;
    i64 z[2]{};
    // Twice the derivative with respect to the unsigned scaled turn.
    i64 der[3][2]{};
    i64 error = 0;
};
i64 size2(i64 x, i64 y) {
    return max({abs(x), abs(y), abs(x + y)});
}
struct Cover {
    int perm[5] = {0, 1, 0}, par[5] = {1, 1, -1}, sgn[5] = {0, 0, -1};
    int gamma, top;
    i64 dif[5][5]{};
    i64 cap[5]{}, uv[5][3]{}, alpha[5]{};
    int at(int i, int h) const { return (perm[i] + par[i] * h + 3) % 3; }
    int pull(int i, int k) const { return (par[i] * (k - perm[i]) + 3) % 3; }
    static int rot(int k, int h) {
        static constexpr int table[3][3] = {{0, -1, 1}, {1, 0, -1}, {-1, 1, 0}};
        return table[k][h] - table[k][0];
    }
    void load(const Grid &u) {
        for (int i = 2; i < 5; ++i) {
            int j = 3 * (i - 2);
            uv[i][0] = -u[j] - u[j + 1];
            uv[i][1] = u[j];
            uv[i][2] = u[j + 1];
            alpha[i] = u[j + 2] * sgn[i];
        }
    }
    void restrict_tip(Poly &p) {
        for (int i : {0, 1, 3, 4})
            for (int k : {0, 2}) {
                Row r{};
                int m = sgn[i] > 0 ? 4 : 2;
                for (int j = 0; j < 9; j++) {
                    Grid z{};
                    z[j] = 1;
                    load(z);
                    i64 term = uv[i][k] - uv[2][k] + (alpha[i] - alpha[2]) * rot(k, 1);
                    r[j] = int(1000000 * term + (j < 3 || j == 3 * i - 4 ? gamma * m : 0));
                }
                int g = 0;
                for (int x : r)
                    g = gcd(g, x);
                assert(g > 0);
                for (int &x : r)
                    x /= g;
                p.split(r);
            }
    }
    void angles(const Poly &p) {
        for (int i = 2; i < 5; i++) {
            i64 high = 0;
            for (auto &v : p.a)
                high = max(high, v.u[3 * i - 4] + 1);
            cap[i] = min<i64>(gamma * 1000, ceildiv(I(top) * high, 1000000));
        }
        // dif[i][j] bounds b_i-b_j in units of 1/K.
        for (int i = 2; i < 5; ++i) {
            dif[i][0] = dif[i][1] = cap[i];
            for (int j = 2; j < 5; ++j)
                if (i != j) {
                    i64 high = 0;
                    for (auto &v : p.a)
                        high = max(high, v.u[3 * i - 4] + 1 - v.u[3 * j - 4]);
                    dif[i][j] = min(cap[i], ceildiv(I(top) * high, 1000000));
                }
        }
    }
    State move_to(State x, int j, int i) const {
        if (i == j)
            return x;
        int h = pull(i, x.h), a = pull(i, (x.h + 1) % 3), b = pull(i, (x.h + 2) % 3);
        i64 d = alpha[j] - alpha[i], u = x.z[0] - uv[i][a], v = x.z[1] - uv[i][b];
        i64 lim = max(dif[i][j], dif[j][i]);
        I acc = 0;
        for (int t = 0; t < 3; t++)
            acc += I(cap[t + 2]) * size2(x.der[t][0], x.der[t][1]);
        x.error += ceildiv(1000 * I(lim) * acc +
                               I(lim) * lim * (1734 * size2(u, v) + 1000 * abs(d) * (h != 0)),
                           1000 * I(K) * K);
        i64 dx = 2 * par[i] * (-u - 2 * v) - 3 * d * ((a == h) - (a == 0));
        i64 dy = 2 * par[i] * (2 * u + v) - 3 * d * ((b == h) - (b == 0));
        for (int t : {i, j})
            if (t >= 2) {
                int c = (t == j ? 1 : -1) * sgn[t];
                x.der[t - 2][0] += c * dx;
                x.der[t - 2][1] += c * dy;
            }
        x.z[0] = u + uv[j][a] + d * rot(a, h);
        x.z[1] = v + uv[j][b] + d * rot(b, h);
        if (par[i] != par[j]) {
            x.sw ^= 1;
            swap(x.z[0], x.z[1]);
            for (auto &q : x.der)
                swap(q[0], q[1]);
        }
        x.h = at(j, h);
        return x;
    }
    i64 loss(const State &x, int k, int sign) const {
        I w = 0;
        i64 weight[5]{};
        int pos[3], neg[3], p = 0, n = 0;
        for (int i = 0; i < 3; ++i) {
            auto &t = x.der[i];
            i64 v = k < 2 ? t[k] : -t[0] - t[1];
            weight[i + 2] = -sign * v;
            if (weight[i + 2] > 0) {
                pos[p++] = i + 2;
                w += I(cap[i + 2]) * weight[i + 2];
            } else if (weight[i + 2] < 0)
                neg[n++] = i + 2;
        }
        if (p && n) {
            // Pair positive and negative coefficients. Take the largest saving first.
            if (n == 2 && dif[pos[0]][neg[0]] > dif[pos[0]][neg[1]])
                swap(neg[0], neg[1]);
            if (p == 2 && cap[pos[0]] - dif[pos[0]][neg[0]] < cap[pos[1]] - dif[pos[1]][neg[0]])
                swap(pos[0], pos[1]);
            for (int i = 0; i < p; ++i)
                for (int j = 0; j < n; ++j) {
                    int a = pos[i], b = neg[j];
                    i64 take = min(weight[a], -weight[b]);
                    w -= I(take) * (cap[a] - dif[a][b]);
                    weight[a] -= take;
                    weight[b] += take;
                }
        }
        return x.error + ceildiv(w, 2 * K);
    }

    i64 lo[2], hi[2], slack;
    bool fixed, nominal;
    void inside(const State &x) {
        slack = min(slack, 1000 * B / top - x.z[0] - x.z[1] - loss(x, 2, 1));
        for (int j = 0; j < 2; j++) {
            i64 b = x.z[j] - (nominal ? 0 : loss(x, j, 1));
            if (fixed)
                slack = min(slack, b);
            else
                lo[j ^ x.sw] = max(lo[j ^ x.sw], -b);
        }
    }
    string word;
    size_t pos;
    int digit() {
        assert(pos < word.size());
        int d = word[pos++] - '0';
        assert(0 <= d && d < 5);
        return d;
    }
    void reject(State x, int i, int depth) {
        assert(depth <= 2 && pos < word.size());
        char c = word[pos++];
        if (c == 'X') {
            int h = digit(), k = digit(), s = digit();
            assert(h != k);
            auto y = move_to(move_to(x, h, i), s, k);
            inside(y);
            for (int j = 0; j < 5; j++)
                if (j != s)
                    reject(y, j, depth + 1);
        } else if (c == 'M') {
            int t = digit(), k = digit();
            assert(t <= 1 && k != t);
            auto y = move_to(x, k, i);
            y.h = (y.h + t + 1) % 3;
            for (int j = 0; j < 5; j++)
                if (j != 1 - t)
                    reject(y, j, depth + 1);
        } else {
            assert('a' <= c && c <= 'j');
            int j = (c - 'a') / 2, h = (c - 'a') % 2;
            auto y = move_to(x, j, i);
            int slot = h ^ x.sw ^ y.sw;
            i64 b = -y.z[slot] - (nominal ? 0 : loss(y, slot, -1));
            if (fixed)
                slack = min(slack, b);
            else
                hi[h ^ x.sw] = min(hi[h ^ x.sw], b);
        }
    }
    bool test(const Grid &v) {
        load(v);
        fixed = word[0] == 'T';
        assert(word.size() >= 3 && (fixed || word[0] == 'W'));
        int h = word[1] - '0';
        assert(h >= 0 && h < 3 && (!fixed || h != 1));
        i64 u[2]{};
        for (int step = 0; step <= (fixed ? 0 : 7); step++) {
            nominal = !step && !fixed;
            slack = 10 * B;
            State origin{h, 0, {u[0], u[1]}};
            for (int k : {0, 1}) {
                lo[k] = -u[k];
                hi[k] = 10 * B;
            }
            if (!fixed)
                inside(origin);
            pos = 2;
            for (int i = 0; i < 5; i++)
                if (!fixed || i == h)
                    reject(origin, i, 0);
            assert(pos == word.size());
            if (fixed)
                return slack > guard;
            if (!nominal && min({-lo[0], -lo[1], hi[0], hi[1], slack}) > guard)
                return true;
            for (int k : {0, 1}) {
                u[k] += lo[k] + min<i64>(24 * B / 100, hi[k] - lo[k]) / 2;
                if (abs(u[k]) > 20 * B)
                    return false;
            }
        }
        return false;
    }
    void verify(Poly p) {
        maxdepth = max(maxdepth, p.n);
        assert(cin >> word);
        if (word == "H") {
            Row r{};
            for (int &u : r)
                assert(cin >> u);
            cuts++;
            Poly q;
            p.split(r, &q);
            verify(move(q));
            verify(move(p));
        } else if (word == "E") {
            assert(p.a.empty());
            empty_nodes++;
        } else {
            assert(!p.a.empty());
            ++leaves;
            angles(p);
            for (auto &v : p.a) {
                ++checked;
                if (!test(v.u)) {
                    cerr << "failure at leaf " << leaves << " point " << checked << " " << word
                         << " at ";
                    for (i64 x : v.u)
                        cerr << x << " ";
                    cerr << endl;
                    assert(false);
                }
            }
        }
    }
    array<int, 4> run() {
        int x, y, u, v;
        assert(cin >> x >> y >> u >> v >> gamma >> top);
        assert(x < y && (x == 2 || x == 4) && (y == 4 || y == 5));
        assert((u == 1 || u == -1) && (v == 1 || v == -1));
        assert(x == 2 && y == 5 && u == -1 && v == 1 && gamma == 14000 && top == 143);
        perm[3] = x % 3;
        perm[4] = y % 3;
        par[3] = x < 3 ? 1 : -1;
        par[4] = -1;
        sgn[3] = par[3] * u;
        sgn[4] = par[4] * v;
        Poly p;
        p.start();
        restrict_tip(p);
        verify(move(p));
        return {x, y, u, v};
    }
};
int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc == 1 || (argc == 2 && string(argv[1]) == "--one"));
    set<array<int, 4>> roots;
    string code;
    while (cin >> code) {
        assert(code == "R");
        Cover tree;
        auto key = tree.run();
        assert(roots.insert(key).second);
    }
    assert(cin.eof() && roots.size() == (argc == 1 ? 12 : 1));
    assert(leaves + empty_nodes == roots.size() + cuts);
    cout << (argc == 1 ? "full" : "one") << " tangent roots " << roots.size() << " leaves "
         << leaves << " vertex_tests " << checked << " cuts " << cuts << " empty "
         << empty_nodes << " depth " << maxdepth << endl;
}
