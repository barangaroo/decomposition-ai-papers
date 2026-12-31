
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error This checker requires assertions
#endif

namespace second {
using namespace std;
using Z = int64_t;
using T = __int128_t;
using Eq = array<Z, 5>;
using Mask = uint64_t;
using P2 = array<Z, 2>;
constexpr Z M = Z(21000) << 36;
constexpr Z L = Z(1) << 25;
constexpr Z D = Z(1) << 36;
constexpr int left[] = {0, 64, 131, 202, 283, 367};
constexpr int ratio[][2] = {{1, 33}, {2, 21}, {8, 49}, {6, 25}, {9, 28}};
constexpr Z maxCoord = Z(1) << 52;
int cuts = 0, total = 0, maxTree = 0;
Z comparisons = 0, checked = 0;
int number() {
    int n = -1;
    if (!(cin >> n))
        throw runtime_error("integer expected");
    return n;
}
string word() {
    string t;
    if (!(cin >> t))
        throw runtime_error("no word");
    return t;
}
Z mag(Z a, Z b) {
    return a * a + a * b + b * b;
}
struct Spin {
    Z u = 1, v = 0, den = 1, e = 0;
    bool flip = false;
    Spin() = default;
    Spin(int i, int side) {
        int s = i % 60 / 10, k = i % 10;
        flip = i >= 60;
        assert(i >= 0 && i < 120 && 1 <= side && side <= 3);
        bool other = k >= 5;
        if (other)
            k = 9 - k;
        Z a = left[k], b = left[k + 1], h = 1000;
        if (side == 2) {
            b += a;
            a *= 2;
            h *= 2;
        }
        if (side == 3) {
            a += b;
            b *= 2;
            h *= 2;
        }
        Z p = side > 1 ? a + b : ratio[k][0], q = side > 1 ? 2 * h : ratio[k][1];
        assert(a * q <= p * h && p * h <= b * q && p < q && q <= 4000);
        den = mag(p, q);
        u = q * q - p * p;
        v = 2 * p * q + p * p;
        if (other)
            swap(u, v);
        while (s--) {
            Z t = u;
            u = -v;
            v += t;
        }
        assert(mag(u, v) == den * den && den < 50000000);
        // Test the actual chord at each endpoint in the unreflected sector.
        for (Z t : {a, b}) {
            Z z = mag(t, h);
            Z j = (h * h - t * t) * den - (q * q - p * p) * z;
            Z k1 = (t * t + 2 * h * t) * den - (p * p + 2 * p * q) * z;
            auto chord = T(j) * j + T(j) * k1 + T(k1) * k1;
            int l = 0;
            while (l < 20 && 1000000 * chord > 9 * T(l) * l * den * den * z * z)
                ++l;
            assert(l <= 19);
            e = max(e, Z(l) * (M / 1000));
        }
    }
    P2 turn(P2 t, bool back) const {
        if (!back && flip)
            swap(t[0], t[1]);
        Z a = back ? u + v : u, b = back ? -v : v;
        T x = T(a) * t[0] - T(b) * t[1], y = T(b) * t[0] + T(a + b) * t[1];
        assert(abs(t[0]) < 128 * M && abs(t[1]) < 128 * M);
        assert(x / den > -128 * M && x / den < 128 * M && y / den > -128 * M &&
               y / den < 128 * M);
        P2 r = {Z(x / den), Z(y / den)};
        if (back && flip)
            swap(r[0], r[1]);
        return r;
    }
};
P2 add(P2 p, P2 q) {
    return {p[0] + q[0], p[1] + q[1]};
}
P2 sub(P2 p, P2 q) {
    return {p[0] - q[0], p[1] - q[1]};
}
struct Mot {
    Spin s[5];
    P2 t[5]{};
    Z err(int i) const { return s[i].e; }
    P2 act(int j, P2 p, bool rev = false) const {
        auto [x, y] = p;
        switch (j) {
        case 0:
            return p;
        case 1:
            return rev ? P2{y, M - x - y} : P2{M - x - y, x};
        case 2:
            return {x, M - x - y};
        default:
            assert(j == 3 || j == 4);
        }
        return rev ? s[j].turn(sub(p, t[j]), true) : add(t[j], s[j].turn(p, false));
    }
    Z reject(int j, P2 p, int a) const {
        assert(0 <= a && a <= 10);
        auto y = act(j, p, true);
        if (a == 9 || a == 10) {
            Z raw = y[0] + y[1] + y[a - 9] - M;
            return (raw / 7) * 4 - err(j);
        }
        int k = a < 3 ? 0 : (a < 6 ? 3 : 4);
        auto [x0, x1] = act(k, y);
        Z r[] = {M - x0 - x1, x0, x1};
        return -r[a % 3] - err(j) - err(k);
    }
    void eval(const string &s, int irow, Z out[64], int &count) const {
        P2 x{irow == 5 ? M : 0, irow == 6 ? M : 0};
        int j = 1, n = 0;
        auto get = [&](char c, int top) {
            int b = s.at(j++) - c;
            assert(0 <= b && b <= top);
            return b;
        };
        auto emit = [&](Z v) {
            assert(n < 64 && abs(v) < 120 * M);
            out[n++] = v;
        };
        if (s.at(0) == 'M') {
            int h = get('0', 1), u = get('0', 4);
            assert(u == 1 - h || u >= 3);
            auto z = act(u, {0, 0});
            z = h ? P2{z[1], z[0]} : P2{z[0], M - z[0] - z[1]};
            for (int k = 0; k < 5; ++k)
                if (k != h && k != 2)
                    emit(reject(k, z, get('a', 10)) - err(u));
        } else {
            assert(s[0] == 'W');
            emit(x[0]);
            emit(x[1]);
            emit(M - x[0] - x[1]);
            for (int i = 0; i < 5; i++) {
                if (s.at(j) != 'X') {
                    emit(reject(i, x, get('a', 10)));
                    continue;
                }
                ++j;
                int b = get('0', 4), c = get('0', 4), d = get('0', 4);
                assert(b != c);
                P2 y = act(i, x, true);
                P2 z = act(c, act(b, y), true);
                Z pad = err(i) + err(b) + (err(c) + err(d)) * 5 / 4;
                if (c > 2 || d > 2) {
                    emit(z[0] + M / 24);
                    emit(z[1] + M / 24);
                    emit(9 * M / 8 - 2 * z[0] - z[1]);
                    emit(9 * M / 8 - z[0] - 2 * z[1]);
                }
                P2 r = act(d, z);
                emit(M - r[0] - r[1] - pad);
                emit(r[0] - pad);
                emit(r[1] - pad);
                for (int l = 0; l < 5; l++)
                    if (l != d)
                        emit(reject(l, r, get('a', 10)) - pad);
            }
        }
        assert(size_t(j) == s.size());
        count = n;
    }
};
struct Inequality {
    Z x, y;
    Eq a;
};
struct Instance {
    Mot cases[7];
    Instance(Spin a, Spin b) {
        for (int i = 0; i < 7; ++i) {
            auto &c = cases[i];
            c.s[3] = a;
            c.s[4] = b;
            for (int j : {3, 4}) {
                Z slack = c.err(j);
                c.t[j] = {-slack, -slack};
                if (i == 2 * j - 5 || i == 2 * j - 4)
                    c.t[j][1 - i % 2] += M + 3 * slack;
            }
        }
    }
    vector<Inequality> rows(const string &s) const {
        Z tab[7][64];
        int n;
        for (int i = 0; i < 7; ++i)
            cases[i].eval(s, i, tab[i], n);
        vector<Inequality> ret;
        // A turn rounds each coordinate with error <1/M.  A row uses at
        // most six turns and the subsequent affine maps are isometries.
        // 128 units cover all rounding, including both basis evaluations.
        for (int j = 0; j < n; ++j) {
            auto coeff = [&](int i) {
                Z u = tab[i][j] - (i ? tab[0][j] : 0) - 128;
                Z a = u >= 0 ? u / (M / L) : -((-u + M / L - 1) / (M / L));
                assert(abs(a) < (Z(1) << 31));
                return a;
            };
            Inequality row;
            row.x = coeff(5);
            row.y = coeff(6);
            for (int i = 0; i < 5; ++i)
                row.a[i] = coeff(i);
            ret.push_back(row);
        }
        return ret;
    }
};

T dot(Eq a, Eq v) {
    T s = 0;
    for (int i = 0; i < 5; i++)
        s += T(a[i]) * v[i];
    return s;
}
Z det3(Z a, Z b, Z c, Z u, Z v, Z w, Z x, Z y, Z z) {
    return a * (v * z - w * y) + b * (w * x - u * z) + c * (u * y - v * x);
}
Z minor3(Eq a, Eq b, Eq c, int i, int j, int k) {
    return det3(a[i], a[j], a[k], b[i], b[j], b[k], c[i], c[j], c[k]);
}
Eq kernel(Eq a, Eq b, Eq c, Eq d) {
    Eq r;
    for (int n = 0; n < 5; ++n) {
        int v[4], m = 0;
        for (int i = 0; i < 5; ++i)
            if (i != n)
                v[m++] = i;
        auto [u, w, y, z] = v;
        r[n] = d[u] * minor3(a, b, c, w, y, z) - d[w] * minor3(a, b, c, u, y, z) +
               d[y] * minor3(a, b, c, u, w, z) - d[z] * minor3(a, b, c, u, w, y);
        if (n % 2)
            r[n] = -r[n];
    }
    return r;
}
struct Vertex {
    Eq p;
    Mask active;
};
struct Region {
    vector<Vertex> verts;
    vector<Eq> sides;
    void insert(Eq x) {
        assert(x[0] > 0 && x[0] <= maxCoord);
        for (Z z : x)
            assert(0 <= z && z <= x[0]);
        Mask m = 0;
        for (int i = 0; i < int(sides.size()); ++i) {
            T s = dot(sides[i], x);
            assert(s >= 0);
            if (!s)
                m |= Mask(1) << i;
        }
        verts.push_back({x, m});
    }
    static Region init() {
        Region p;
        p.sides = {{0, 1, 0, 0, 0}, {0, 0, 1, 0, 0}, {1, -1, -1, 0, 0},
                   {0, 0, 0, 1, 0}, {0, 0, 0, 0, 1}, {1, 0, 0, -1, -1}};
        for (int i : {0, 1, 2})
            for (int j : {0, 1, 2})
                p.insert({1, i == 0, i == 1, j == 0, j == 1});
        return p;
    }
    Region clip(Eq h) const {
        Region a;
        assert(sides.size() < 63);
        a.sides = sides;
        a.sides.push_back(h);
        vector<Vertex> plus, minus;
        for (auto c : verts) {
            T t = dot(h, c.p);
            if (t >= 0) {
                if (!t)
                    c.active |= Mask(1) << sides.size();
                a.verts.push_back(c);
            }
            if (t > 0)
                plus.push_back(c);
            if (t < 0)
                minus.push_back(c);
        }
        assert(!plus.empty() && !minus.empty());
        // A crossing chord is an edge precisely at rank three on its
        // common active equations. Compute its intersection by cofactors.
        for (auto &u : plus)
            for (auto &v : minus) {
                Mask m = u.active & v.active;
                if (__builtin_popcountll(m) < 3)
                    continue;
                bool found = false;
                for (Mask x = m; x && !found; x &= x - 1)
                    for (Mask y = x & (x - 1); y && !found; y &= y - 1)
                        for (Mask z = y & (y - 1); z && !found; z &= z - 1) {
                            Eq t = kernel(sides[__builtin_ctzll(x)], sides[__builtin_ctzll(y)],
                                          sides[__builtin_ctzll(z)], h);
                            if (t[0]) {
                                Z div = 0;
                                for (auto e : t)
                                    div = gcd(div, e);
                                if (t[0] < 0)
                                    div = -div;
                                for (auto &j : t)
                                    j /= div;
                                a.insert(t);
                                found = true;
                            }
                        }
            }
        return a;
    }
};
struct XY {
    double x, y;
};
bool certify(const vector<Inequality> &rows, Eq v) {
    ++checked;
    XY a[128], b[128];
    a[0] = {0, 0};
    a[1] = {1, 0};
    a[2] = {0, 1};
    int count = 3;
    for (auto &r : rows) {
        double k = double(dot(r.a, v)) / double(v[0]);
        int l = 0;
        for (int j = 0; j < count; ++j) {
            auto t = a[j], s = a[(j + 1) % count];
            double f = r.x * t.x + r.y * t.y + k, g = r.x * s.x + r.y * s.y + k;
            if (f >= 0)
                b[l++] = t;
            if ((f > 0 && g < 0) || (f < 0 && g > 0)) {
                b[l++] = {(f * s.x - g * t.x) / (f - g), (f * s.y - g * t.y) / (f - g)};
            }
            assert(l < 126);
        }
        if (!l)
            return false;
        count = l;
        copy(b, b + count, a);
    }
    // The polygon was only used to propose a rational test point.
    double sumx = 0, sumy = 0;
    for (int i = 0; i < count; ++i) {
        sumx += a[i].x;
        sumy += a[i].y;
    }
    Z x = llround(D * sumx / count), y = llround(D * sumy / count);
    assert(x >= 0 && y >= 0 && x + y <= D);
    for (auto &r : rows) {
        ++comparisons;
        T s = dot(r.a, v) * D + (T(r.x) * x + T(r.y) * y) * v[0];
        if (s <= 0)
            return false;
    }
    return true;
}
void traverse(const Instance &g, const Region &p) {
    maxTree = max(maxTree, int(p.sides.size()) - 6);
    string s = word();
    if (s == "H") {
        ++cuts;
        Eq a;
        Z n = 0;
        for (auto &x : a) {
            x = number();
            assert(abs(x) <= 8192);
            n += x * x;
        }
        assert(n <= 8192 * 8192);
        Eq b = a;
        for (auto &x : b)
            x = -x;
        traverse(g, p.clip(b));
        traverse(g, p.clip(a));
    } else {
        auto rows = g.rows(s);
        ++total;
        for (auto &v : p.verts)
            if (!certify(rows, v.p)) {
                cerr << "uncertified " << s << " vertex";
                for (auto x : v.p)
                    cerr << " " << x;
                cerr << endl;
                throw runtime_error("rational test failed");
            }
    }
}
int mirror(int i) {
    return (i >= 60 ? 60 : 0) + (79 - i % 60) % 60;
}
set<pair<int, int>> seen;
int boxes = 0;
void block(int a, int b, int c = 1, int d = 1) {
    string s = word();
    if (s == "L" || s == "R") {
        assert(c == 1 && d == 1);
        for (int side : {2, 3})
            block(a, b, s == "L" ? side : c, s == "R" ? side : d);
        return;
    }
    assert(s == "P");
    int ai = number(), ci = number(), bi = number(), di = number();
    assert(ai == a && ci == c && bi == b && di == d);
    ++boxes;
    traverse(Instance(Spin(a, c), Spin(b, d)), Region::init());
}
void controls() {
    auto base = Region::init();
    assert(base.verts.size() == 9);
    auto q = base.clip({1, -2, 0, 0, 0});
    assert(q.verts.size() == 12);
    for (auto &v : q.verts)
        assert(2 * v.p[1] <= v.p[0]);
    vector<Inequality> w{{4, 0, {-1}}, {0, 4, {-1}}, {-4, -4, {3}}};
    assert(certify(w, {1, 0, 0, 0, 0}));
    w.back().a[0] = 2;
    assert(!certify(w, {1, 0, 0, 0, 0}));
    comparisons = checked = 0;
}
int run(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc == 2 && string(argv[1]) == "--base") {
        controls();
        cout << "independent controls passed\n";
        return 0;
    }
    bool mutant = argc == 2 && string(argv[1]) == "--mutate";
    assert(mutant || argc == 1);
    assert(left[0] == 0 && 2 * left[5] * left[5] + 2000 * left[5] > 1000000);
    for (int j = 0; j < 5; ++j)
        assert(left[j] < left[j + 1]);
    for (int i = 0; i < 120; ++i) {
        Spin a(i, 1), b(mirror(i), 1);
        auto n = [](int j) { return j % 10 < 5 ? j % 10 : 9 - j % 10; };
        assert(n(i) == n(mirror(i)) && a.flip == b.flip);
        assert((i % 60 / 10 + mirror(i) % 60 / 10 + 1) % 6 == 2);
        assert(a.den == b.den && a.u == -b.u && a.v == b.u + b.v);
    }
    for (int i = 0; i < 120; ++i)
        for (int j = 0; j < 120; ++j) {
            if (seen.count({i, j}))
                continue;
            block(i, j);
            seen.emplace(i, j);
            seen.emplace(j, i);
            seen.emplace(mirror(i), mirror(j));
            seen.emplace(mirror(j), mirror(i));
        }
    if (mutant)
        seen.erase({0, 0});
    assert(seen.size() == 14400);
    string extra;
    cin >> extra;
    assert(!cin.bad() && cin.eof() && extra.empty());
    assert(total == boxes + cuts);
    cout << seen.size() << " ordered pairs, " << boxes << " boxes, " << cuts << " cuts, depth "
         << maxTree << ", " << total << " leaves, " << checked << " vertex witnesses, "
         << comparisons << " exact inequalities\n";
    return 0;
}
} // namespace second
int main(int argc, char **argv) {
    try {
        return second::run(argc, argv);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
