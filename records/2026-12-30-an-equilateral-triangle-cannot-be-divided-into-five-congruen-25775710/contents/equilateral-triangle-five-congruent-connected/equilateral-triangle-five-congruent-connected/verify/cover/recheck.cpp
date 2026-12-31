// Independent certificate replay.  No headers from the constructor or the first verifier.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <chrono>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
#ifdef NDEBUG
#error This checker requires assertions.
#endif
using namespace std;
using L = int64_t;
using Z = __int128_t;
using U = __uint128_t;
using W = boost::multiprecision::int256_t;
using Axis = array<int, 7>;
using Vec = array<Z, 7>;
constexpr L DEN = L(1) << 38;
constexpr L B = L(3) << 43;
constexpr L Q = L(1) << 39;
constexpr Z LIMIT = Z(1) << 96;
constexpr int COUNT = 72;
Z ab(Z x) {
    return x < 0 ? -x : x;
}
Z gcd2(Z x, Z y) {
    if (x < y)
        swap(x, y);
    while (y) {
        if (x < (Z(1) << 62))
            return gcd(L(x), L(y));
        Z r = x % y;
        x = y;
        y = r;
    }
    return x;
}
struct EdgePoint {
    Vec v;
    U mark;
    array<L, 7> val;
    EdgePoint(const Vec &a, U bits) : v(a), mark(bits) {
        assert(a[0] > 0 && a[0] <= LIMIT);
        val[0] = DEN;
        for (int j = 1; j < 7; j++) {
            assert(0 <= a[j] && a[j] <= a[0]);
            if (a[0] < (Z(1) << 88))
                val[j] = L((a[j] << 38) / a[0]);
            else {
                Z x = a[j] << 25;
                val[j] = L((x / a[0]) << 13) + L(((x % a[0]) << 13) / a[0]);
            }
        }
    }
    Z eval(const Axis &a) const {
        Z w = 0;
        for (int j = 0; j < 7; j++)
            w += v[j] * a[j];
        return w;
    }
};
Vec meet(const Vec &a, const Vec &b, Z x, Z y) {
    assert(x > 0 && y > 0);
    Vec p;
    if (x <= (Z(1) << 126) / b[0] && y <= (Z(1) << 126) / a[0]) {
        assert(U(x) * b[0] + U(y) * a[0] < (U(1) << 127));
        Z d = 0;
        for (int i = 0; i < 7; i++) {
            p[i] = x * b[i] + y * a[i];
            d = gcd2(d, p[i]);
        }
        for (auto &z : p)
            z /= d;
    } else {
        array<W, 7> t;
        W d = 0;
        for (int i = 0; i < 7; i++) {
            W s = W(x) * W(b[i]) + W(y) * W(a[i]);
            t[i] = s;
            while (s != 0) {
                W r = d % s;
                d = s;
                s = r;
            }
        }
        assert(d > 0);
        for (int i = 0; i < 7; i++) {
            W v = t[i] / d;
            assert(v >= 0 && v <= W(LIMIT));
            p[i] = Z(v);
        }
    }
    return p;
}
struct Hull {
    vector<EdgePoint> verts;
    int n = 0, dim = 0;
    explicit Hull(int d) : dim(d) {
        n = d * 3 / 2;
        for (int z = 0; z < (d == 6 ? 27 : 9); z++) {
            Vec p{};
            p[0] = 20;
            U h = 0;
            for (int i = 0, m = z; i < d / 2; i++, m /= 3) {
                int k = m % 3;
                p[1 + 2 * i] = k == 0 ? 18 : 1;
                p[2 + 2 * i] = k == 1 ? 18 : 1;
                for (int j = 0; j < 3; j++)
                    if (k != j)
                        h |= U(1) << (3 * i + j);
            }
            verts.emplace_back(p, h);
        }
    }
    Hull() = default;
    static int weight(U t) {
        return __builtin_popcountll(uint64_t(t)) + __builtin_popcountll(uint64_t(t >> 64));
    }
    void separate(const Axis &a, Hull *reversed = nullptr) {
        L q = 0;
        for (int j = 0; j < 7; ++j) {
            assert(abs(L(a[j])) <= 65536);
            assert(j <= dim || !a[j]);
            q += L(a[j]) * a[j];
        }
        assert(q > 0 && q <= (L(1) << 32) && n < 128);
        U tag = U(1) << n;
        vector<pair<const EdgePoint *, Z>> plus, minus;
        vector<EdgePoint> retain;
        retain.reserve(verts.size() + 4);
        plus.reserve(verts.size());
        minus.reserve(verts.size());
        if (reversed) {
            reversed->dim = dim;
            reversed->n = n + 1;
            reversed->verts.reserve(verts.size() + 4);
        }
        for (auto &x : verts) {
            Z r = x.eval(a);
            if (r > 0)
                plus.emplace_back(&x, r);
            else if (r < 0)
                minus.emplace_back(&x, -r);
            else {
                retain.push_back(x);
                retain.back().mark |= tag;
                if (reversed)
                    reversed->verts.push_back(retain.back());
            }
        }
        if (!reversed && minus.empty())
            return;
        for (auto &[a, x] : plus)
            retain.push_back(*a);
        if (reversed)
            for (auto &[b, y] : minus)
                reversed->verts.push_back(*b);
        for (auto [a, x] : plus)
            for (auto [b, y] : minus) {
                U shared = a->mark & b->mark;
                if (weight(shared) < dim - 1)
                    continue;
                bool skip = false;
                for (auto &t : verts)
                    if ((t.mark & shared) == shared && &t != a && &t != b) {
                        skip = true;
                        break;
                    }
                if (!skip) {
                    retain.emplace_back(meet(a->v, b->v, x, y), shared | tag);
                    if (reversed)
                        reversed->verts.push_back(retain.back());
                }
            }
        verts.swap(retain);
        ++n;
    }
};
struct OMap {
    L a, b, d; // z multiplies (a+b*omega)/d, with an optional conjugation first
    int parity;
    OMap inverse() const { return parity == 1 ? OMap{a + b, -b, d, 1} : *this; }
    OMap sixth() const { return {-b, a + b, d, parity}; }
    pair<L, L> transpose(L x, L y) const {
        Z u = Z(a) * x + Z(b) * y, v = -Z(b) * x + Z(a + b) * y;
        if (parity < 0)
            v = u - v;
        assert(ab(u / d) < 16 * B && ab(v / d) < 16 * B);
        return {L(u / d), L(v / d)};
    }
};
struct Turn {
    int num = 0, index = 1;
    OMap rot;
    L rad = 0, endpoint = 0;
    void make() {
        assert(num >= 0 && num < 72 && index >= 1 && index < 65536);
        int pts[] = {0, 107, 227, 367, 533, 738, 1000};
        L l = pts[num % 6], r = pts[num % 6 + 1], d = 1000;
        int b = 1;
        while (2 * b <= index)
            b *= 2;
        for (int i = b / 2; i > 0; i /= 2) {
            L m = l + r;
            if (index & i)
                l = m, r *= 2;
            else
                l *= 2, r = m;
            d *= 2;
        }
        L t = l + r, s = 2 * d;
        L k = s * s + s * t + t * t;
        rot = {s * s - t * t, 2 * t * s + t * t, k, 1};
        if (num >= 36) {
            rot.parity = -1;
            rot = rot.sixth();
        }
        for (int i = 0; i < num / 6 % 6; i++)
            rot = rot.sixth();
        auto ceilratio = [](Z a, Z b) { return (a + b - 1) / b; };
        rad = L(ceilratio(Z(Q) * (r - l) * d, 4 * (d * d + l * d + l * l)) +
                ceilratio(Z(Q) * (r - l) * d, k));
        assert(0 < rad && rad < Q / 10);
        if (num / 6 % 2)
            endpoint = L(ceilratio(Z(Q) * (d - l), 6 * d) +
                         ceilratio(Z(Q) * (d - l) * d, 2 * (d * d + l * d + l * l)));
        else
            endpoint = L(ceilratio(Z(Q) * r, 2 * d) +
                         ceilratio(Z(Q) * r * d, 2 * (d * d + d * r + r * r)));
    }
};
struct Edge {
    int a, b;
};
using Stack = vector<Edge>;
using Coeff = array<L, 9>; // 1,mx,my,px,py,qx,qy,x,y
struct Matrix {
    array<Coeff, 4> c{};
    // Nominal line and three scaled angle derivatives. Take the worst sign for each.
    L error = 0;
    void rational(const Coeff &u, L denom) {
        for (int i = 0; i < 9; ++i)
            c[0][i] = L(Z(u[i]) * B / denom);
        error = 20;
    }
    void bound(const Axis &v) {
        for (int i = 0; i < 7; i++)
            c[0][i] += v[i] * (B / 8192);
    }
};
struct Setting {
    int kind;
    Turn a[5];
    int dim() const { return kind ? 6 : 4; }
    void set() {
        assert(kind == 0 || kind == 2 || kind == 3);
        a[0].rot = {1, 0, 1, 1};
        a[1].rot = kind == 3 ? OMap{-1, 0, 1, -1} : OMap{-1, 1, 1, 1};
        a[2].rot = {0, -1, 1, 1};
        for (int i = kind ? 2 : 3; i < 5; i++)
            a[i].make();
    }
    // Add the functional x*(first coordinate) + y*(second coordinate) of the center.
    void aff(Coeff &c, int j, L x, L y) const {
        if (j == 0) {
            c[1] += x;
            c[2] += y;
        } else if (j == 1) {
            c[0] += x;
            c[1] -= x;
            if (kind == 3)
                c[2] += y - x;
            else
                c[1] += y, c[2] -= x;
        } else if (j == 2) {
            if (kind)
                c[5] += x, c[6] += y;
            else
                c[0] += y, c[1] -= y, c[2] += x - y;
        } else if (j == 3)
            c[3] += x, c[4] += y;
        else if (j == 4) {
            c[0] += (x + y) * 5 / 3;
            for (int t = 0; t < 4; t++)
                aff(c, t, -x, -y);
        } else if (j == 5)
            c[0] += (x + y) / 3;
        else if (j == 6)
            c[7] += x, c[8] += y;
        else if (j == 7)
            c[0] += x;
        else if (j == 8)
            c[0] += y;
        else
            assert(j == 9);
    }
    int symmask(int s) const {
        assert(0 <= s && s < (kind == 3 ? 1 : 2));
        if (kind == 0)
            return 24;
        if (kind == 3)
            return 28;
        return s == 0 ? 30 : 29;
    }
    static Stack link(Stack w, int j, int i) {
        if (j != i)
            w.push_back({j, i});
        return w;
    }
    // Pull a scalar test back through the composition, starting at its last motion.
    Matrix expression(const Stack &list, int src, L x, L y, L c, L divisor = 1) const {
        assert(list.size() <= 13 && abs(x) <= 8 && abs(y) <= 8 && abs(c) <= 8);
        assert(divisor == 1 || divisor == 7);
        Matrix f;
        f.c[0][0] = c * B;
        x *= B;
        y *= B;
        int freq[5]{}, sgn = 1;
        auto term = [&](int j, int s) {
            aff(f.c[0], j, s * x, s * y);
            for (int t = 2; t <= 4; ++t)
                if (freq[t]) {
                    int scale = freq[t] * sgn * s;
                    aff(f.c[t - 1], j, scale * (-x + 2 * y), scale * (y - 2 * x));
                }
        };
        for (int z = int(list.size()) - 1; z >= 0; --z) {
            auto [j, i] = list[z];
            if (j == 5) {
                term(5, 1);
                int s = i;
                auto g = kind == 3 ? a[1].rot : a[s ? 2 : 1].rot;
                // Symmetries of T here are always the exact permutation,
                // including when a[2] is a variable rotation.
                if (kind == 2 && s)
                    g = {0, -1, 1, 1};
                tie(x, y) = g.transpose(x, y);
                sgn *= g.parity;
                term(5, -1);
                continue;
            }
            assert(j != i && j >= 0 && j < 5 && i >= 0 && i < 5);
            term(j, 1);
            tie(x, y) = a[j].rot.transpose(x, y);
            freq[j] += sgn;
            sgn *= a[j].rot.parity;
            tie(x, y) = a[i].rot.inverse().transpose(x, y);
            sgn *= a[i].rot.parity;
            freq[i] -= sgn;
            term(i, -1);
            L h = 0;
            for (int t = 2; t < 5; t++)
                h += abs(freq[t]) * a[t].rad;
            f.error += L((Z(h) * h * 1733 * 48) / (Z(1000) * Q)) + 1;
        }
        term(src, 1);
        for (int t = 1; t <= 3; t++)
            for (auto &v : f.c[t])
                v = L(Z(v) * a[t + 1].rad / Q);
        for (auto &row : f.c)
            for (auto &v : row)
                v /= divisor;
        // 7.6e-9 of allowance for integer truncation of the pulled-back coefficients.
        f.error += 200000;
        return f;
    }
    Matrix test(const Stack &w, int src, int s, int sign) const {
        if (s == 0)
            return expression(w, src, -sign, -sign, sign);
        if (s == 1)
            return expression(w, src, sign, 0, 0);
        assert(s == 2);
        return expression(w, src, 0, sign, 0);
    }
    int mode = 0;
    void close(int i, int j, L chord, L unit) const {
        auto p = a[i].rot, r = a[j].rot;
        assert(p.parity == r.parity);
        L u = L(Z(p.a) * Q / p.d) - L(Z(r.a) * Q / r.d);
        L v = L(Z(p.b) * Q / p.d) - L(Z(r.b) * Q / r.d);
        L available = L(Z(chord) * Q / unit) - 1733 * (a[i].rad + a[j].rad) / 1000 - 8;
        assert(available > 0 && Z(available) * available > Z(u) * u + Z(u) * v + Z(v) * v);
    }
    static void accumulate(Matrix &f, const Matrix &g, L x = 1, L y = 1) {
        assert(abs(x) <= 10000 && y >= 1 && y <= 1000000);
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 9; k++)
                f.c[j][k] += L(Z(x) * g.c[j][k] / y);
        f.error += L(ab(Z(x) * g.error) / y) + 40;
    }
    Matrix bary(int i, int j) const { return test({}, i, j, 1); }
    Matrix disp(int i, int j) const {
        Matrix f = bary(i, j);
        f.c[0][0] -= B / 3;
        return f;
    }
    Matrix orientation(int k) const {
        assert(mode > 0 && 0 <= k && k <= 6);
        Matrix f{};
        if (k == 6) {
            assert(mode >= 2);
            accumulate(f, disp(3, mode / 2 - 1), mode % 2 ? 1 : -1);
        } else {
            int s = k % 2 ? -1 : 1;
            f = test({{4, 3}}, 5, k / 2, s);
            f.c[0][0] -= s * (B / 3);
            if (mode == 1)
                accumulate(f, disp(3, k / 2), 2 * s);
        }
        return f;
    }
    void boundnorm(vector<Matrix> &out, int u, int w, int radius) const {
        // The barycentric differences and their pairwise differences
        // give the six projections of the proof.
        Matrix f[3];
        for (int j = 0; j < 3; j++) {
            f[j] = bary(u, j);
            accumulate(f[j], bary(w, j), -1);
        }
        for (int j = 0; j < 3; j++)
            for (int sg : {-1, 1}) {
                Matrix x{}, y{};
                x.c[0][0] = L(Z(B) * 1114 * radius / 1000000);
                y.c[0][0] = L(Z(B) * 193 * radius / 100000);
                accumulate(x, f[j], sg);
                accumulate(y, f[j], sg);
                accumulate(y, f[(j + 1) % 3], -sg);
                out.push_back(x);
                out.push_back(y);
            }
    }
    vector<Matrix> more(int t, int j, int k, int arg) const {
        assert(kind == 0);
        vector<Matrix> out;
        if (t == 0) {
            assert(mode >= 2);
            for (int l = 0; l < 3; l++)
                for (int i : {1, -1}) {
                    Matrix x{};
                    x.c[0][0] = L(Z(43) * B / 1000);
                    accumulate(x, disp(3, l), i);
                    out.push_back(x);
                }
        } else if (t == 1) {
            assert(mode == 1 && (j == 3 || j == 4) && 0 <= k && k < 6);
            for (int h = 0; h < 3; h++)
                for (int i : {1, -1}) {
                    auto f = test({{3, 0}}, 9, h, i);
                    accumulate(f, test({{4, 0}}, 9, h, -i));
                    auto base = test({{j, 0}}, 9, k / 2, k % 2 ? -1 : 1);
                    base.c[0][0] -= (k % 2 ? -1 : 1) * (B / 3);
                    accumulate(f, base, 43, 50);
                    out.push_back(f);
                }
        } else if (t == 2) {
            assert(j >= 0 && j < 3 && 60 <= k && k <= 125 && 0 < arg && arg < 300);
            Z w = 1000 - 3 * k;
            Z z = w * w, h = z - 400000;
            assert((Z(5000000) - 36 * arg * arg) * 1000000 * 20 > 250 * z * z - 204 * h * h);
            boundnorm(out, 0, 5, arg);
            for (int b : {4, 3})
                for (int r = 7; r <= 9; r++) {
                    auto f = test({{b, 0}}, r, j, 1);
                    f.c[0][0] -= L(Z(k) * B / 1000);
                    f.error += 1;
                    out.push_back(f);
                }
        } else {
            assert(mode == 1 && t >= 3 && t < 6 && j >= 0 && j < 3 && k >= 0 && k < 7);
            close(3, j, t == 5 ? 50 : t == 4 ? 30 : 15, 1000);
            const int table[][2] = {{124, 120}, {121, 116}, {115, 115}};
            boundnorm(out, 3, j, table[t - 3][k == 6]);
            boundnorm(out, 3, 5, 40);
            if (k < 6) {
                Matrix q{};
                q.c[0][0] = -L(Z(B) * 104 / 1000);
                accumulate(q, disp(0, k / 2), k % 2 ? -1 : 1);
                out.push_back(q);
            }
        }
        return out;
    }
    int digit(const string &w, size_t &k) const {
        assert(k < w.size());
        int v = w[k++] - '0';
        assert(v >= 0 && v < 5);
        return v;
    }
    void exclude(vector<Matrix> &out, const Stack &w, int src, int i, const string &text,
                 size_t &k, int depth = 0) const {
        assert(k < text.size() && depth <= 6);
        char u = text[k++];
        if (u == 'M') {
            int s = digit(text, k), j = digit(text, k);
            assert(symmask(s) & (1 << j));
            auto b = link(w, j, i);
            b.push_back({5, s});
            int labels = kind == 2 ? (s ? 30 : 29) : symmask(s);
            for (int v = 0; v < 5; v++)
                if (labels & (1 << v))
                    exclude(out, b, src, v, text, k, depth + 1);
        } else if (u == 'X' || u == 'P') {
            int n = 1;
            if (u == 'P') {
                assert(k < text.size());
                n = text[k++] - '0';
                assert(n >= 1 && n <= 8);
            }

            int j = digit(text, k), h = digit(text, k), s = digit(text, k);
            assert(j != h);
            auto b = link(w, j, i);
            if (n > 1)
                close(j, h, 1, 6);
            for (int l = 1; l < n; l++)
                b = link(b, j, h);
            b = link(b, s, h);
            for (int r = 0; r <= 2; ++r)
                out.push_back(test(b, src, r, 1));
            for (int v = 0; v < 5; v++)
                if (v != s)
                    exclude(out, b, src, v, text, k, depth + 1);
        } else if (u == 'j' && mode >= 2) {
            Matrix q{};
            int sign = mode % 2 ? -1 : 1;
            accumulate(q, test(link(w, 4, i), src, mode / 2 - 1, sign), 1, 2);
            accumulate(q, test(link(w, 3, i), src, mode / 2 - 1, -sign), 1, 2);
            out.push_back(q);
        } else if (u == 'm' && kind == 3) {
            out.push_back(expression(link(w, 0, i), src, 8, 4, -4, 7));
        } else {
            int r = u - 'a';
            assert(r >= 0 && r < (kind ? 12 : 9));
            int j = r < 3 ? 0 : r / 3 + (kind ? 1 : 2);
            out.push_back(test(link(w, j, i), src, r % 3, -1));
        }
    }
};

struct Value {
    Z coef[4];
    const Matrix *r;
    void set(const Matrix &m, const EdgePoint &v) {
        r = &m;
        for (int j = 0; j < 4; ++j) {
            auto &row = m.c[j];
            Z t = Z(row[0]) * DEN;
            for (int k = 1; k < 7; ++k)
                t += Z(row[k]) * v.val[k];
            coef[j] = t;
        }
        coef[0] -= Z(m.error) * DEN;
    }
    bool fits(L x, L y) const {
        Z t = coef[0] + Z(x) * r->c[0][7] + Z(y) * r->c[0][8];
        for (int j = 1; j < 4; j++)
            t -= ab(coef[j] + Z(x) * r->c[j][7] + Z(y) * r->c[j][8]);
        return t > 0;
    }
};
void allowance(Matrix &m) {
    Z s = 0;
    for (auto &row : m.c)
        for (int k = 1; k < 7; k++)
            s += ab(row[k]);
    assert(s / DEN < 1LL << 40);
    m.error += L(s / DEN) + 1;
}
struct Pnt {
    double x, y;
    Pnt operator+(Pnt t) const { return {x + t.x, y + t.y}; }
    Pnt operator*(double r) const { return {r * x, r * y}; }
};
struct Side {
    double x, y, z;
    double operator()(Pnt p) const { return x * p.x + y * p.y + z; }
};
// A two-dimensional floating search for a candidate, followed
// by the integer-only acceptance test in Value::fits.
struct Domain {
    Pnt p[400], buf[800], hint{.333, .333};
    int n = 0;
    bool trim(Side s) {
        int k = 0;
        assert(n < 396);
        Pnt a = p[n - 1];
        double u = s(a);
        for (int i = 0; i < n; ++i) {
            Pnt b = p[i];
            double v = s(b);
            if ((u < 0) != (v < 0)) {
                double t = u / (u - v);
                buf[k++] = a * (1 - t) + b * t;
            }
            if (v >= 0)
                buf[k++] = b;
            a = b;
            u = v;
        }
        assert(k <= 400);
        n = k;
        copy(buf, buf + k, p);
        return n != 0;
    }
    bool check(const vector<Value> &rows) {
        auto accepts = [&]() {
            if (!(hint.x >= 0 && hint.y >= 0 && hint.x <= 1 && hint.y <= 1))
                return false;
            L a = llround(hint.x * DEN), b = llround(hint.y * DEN);
            for (auto &z : rows)
                if (!z.fits(a, b))
                    return false;
            return true;
        };
        if (accepts())
            return true;
        n = 3;
        p[0] = {0, 0};
        p[1] = {1, 0};
        p[2] = {0, 1};
        for (int t = 0; t < 180; ++t) {
            Pnt q{};
            for (int j = 0; j < n; ++j)
                q = q + p[j];
            hint = q * (1. / n);
            double worst = 0;
            Side bad{};
            for (auto &r : rows) {
                auto line = [&](int k) {
                    auto &c = r.r->c[k];
                    return Side{double(c[7]), double(c[8]), double(r.coef[k]) / DEN};
                };
                auto f = line(0);
                for (int i = 1; i < 4; i++) {
                    auto g = line(i);
                    double s = g(hint) >= 0 ? 1 : -1;
                    f.x -= s * g.x;
                    f.y -= s * g.y;
                    f.z -= s * g.z;
                }
                f.z -= 100;
                if (f(hint) < worst)
                    worst = f(hint), bad = f;
            }
            if (worst >= 0)
                return accepts();
            if (!trim(bad))
                return false;
        }
        return false;
    }
};
bool certify(vector<Matrix> &rows, const Hull &h, bool free) {
    for (auto &r : rows)
        allowance(r);
    Domain a;
    vector<Value> v(rows.size());
    for (auto &u : h.verts) {
        for (size_t j = 0; j < rows.size(); j++)
            v[j].set(rows[j], u);
        if (free) {
            if (!a.check(v))
                return false;
        } else
            for (auto &x : v)
                if (!x.fits(0, 0))
                    return false;
    }
    return true;
}
struct Review {
    istream &in;
    explicit Review(istream &s) : in(s) {}
    L num(L lo, L hi) {
        L n;
        in >> n;
        assert(in && n >= lo && n <= hi);
        return n;
    }
    string read() {
        string s;
        in >> s;
        assert(in && !s.empty());
        return s;
    }
    Axis axis(int d) {
        Axis p{};
        for (int i = 0; i <= d; ++i)
            p[i] = int(num(-65536, 65536));
        return p;
    }
    Matrix initial(const Setting &s, string w) {
        if (w[0] == 'Q') {
            assert(w.size() == 2);
            return s.orientation(w[1] - '0');
        }
        assert(w.size() == 3);
        int i = w[1] - '0';
        if (w[0] == 'A') {
            assert(i == 0 || (i == 2 && s.kind));
            size_t ptr = 2;
            vector<Matrix> t;
            assert(w[2] >= 'a' && w[2] <= 'm');
            s.exclude(t, {}, i ? 8 : 9, i, w, ptr);
            return t.at(0);
        }
        int j = w[2] - '0';
        assert(w[0] == 'D' && i >= 0 && i <= 2 && j > i && j < 5 && j >= (s.kind ? 2 : 3));
        auto a = s.a[i].rot, b = s.a[j].rot;
        assert(a.parity == b.parity);
        L t = num(1, 166666);
        L x = L(Z(Q) * a.a / a.d) - L(Z(Q) * b.a / b.d);
        L y = L(Z(Q) * a.b / a.d) - L(Z(Q) * b.b / b.d);
        L k = L(Z(t) * Q / 1000000) - (s.a[i].rad + s.a[j].rad) * 1733 / 1000 - 6;
        assert(k > 0 && Z(k) * k > Z(x) * x + Z(y) * y + Z(x) * y);
        int v = i == 0 ? 9 : 6 + i;
        Matrix r = s.test({{j, i}}, v, i, 1);
        r.c[0][0] -= L(Z(1828600 + t) * B / 2000000);
        r.error += 2;
        return r;
    }
    Matrix single(const Setting &s, const string &w) {
        Coeff z{};
        Matrix m;
        if (w == "C") {
            int k = int(num(0, 14));
            int j = k % 3;
            z[0] = (j == 0 ? 1500 : 0) - 1053;
            s.aff(z, k / 3,
                  j == 0   ? -1500
                  : j == 1 ? 1500
                           : 0,
                  j == 0   ? -1500
                  : j == 2 ? 1500
                           : 0);
            m.rational(z, 1500);
            return m;
        }
        assert(w == "V");
        constexpr L q = 3000000, den = q * q;
        L y[7] = {q};
        for (int i = 1; i <= 6; i++)
            y[i] = 3 * num(0, 1000000);
        z[0] = -1393 * (den / 1000);
        for (int j = 0; j < 5; ++j) {
            Coeff a{}, b{};
            s.aff(a, j, 3, 0);
            s.aff(b, j, 0, 3);
            L x = -q, t = -q;
            for (int k = 0; k <= 6; k++)
                x += a[k] * y[k], t += b[k] * y[k];
            assert(x % 3 == 0 && t % 3 == 0);
            x /= 3;
            t /= 3;
            assert(abs(x) < 5 * q && abs(t) < 5 * q);
            L u = q * (8 * x + 4 * t), v = q * (8 * t + 4 * x);
            s.aff(z, j, u, v);
            z[0] -= (u + v) / 3 + 4 * (x * x + x * t + t * t);
        }
        m.rational(z, den);
        return m;
    }
    vector<Matrix> rules(const Setting &s, const string &w) {
        vector<Matrix> r;
        if (w == "L") {
            assert(s.kind == 2 && s.a[2].num == 36);
            int cap = s.a[3].num == 23 && s.a[4].num == 60 ? 7000 : 13500;
            int last = 1;
            Matrix f{};
            f.c[0][0] = -L(Z(B) * 141 / 50);
            f.error = 4;
            for (int i = 2; i < 5; ++i) {
                int u = s.a[i].num;
                int code = u == 36              ? 3
                           : u == 23 || u == 24 ? 2
                           : u == 47 || u == 48 ? 4
                           : u == 59 || u == 60 ? 5
                                                : -1;
                if (i > 2) {
                    assert(code > last && code != 3);
                    last = code;
                }
                L delta = s.a[i].endpoint;
                assert(delta > 0 && Z(delta) * 1000000 <= Z(cap) * Q);
                f.c[0][0] -= delta * (B / Q);
                Setting::accumulate(f, s.test({{i, 0}}, 9, code % 3, 1));
            }
            return {f};
        }
        if (w[0] == 'G') {
            assert(s.kind == 2 && w.size() == 4);
            size_t ptr = 1;
            int i = s.digit(w, ptr), j = s.digit(w, ptr), h = s.digit(w, ptr);
            assert(i < j && j >= 2 && h <= 2);
            L k = num(1, 39000), u = num(1, 500);
            s.close(i, j, k, 1000000);
            int b = (h + 1) % 3;
            for (int t : {-1, 1}) {
                Matrix p{}, q{};
                p.c[0][0] =
                    L(Z(49000) * B / 1000000 - Z(6 * k) * B / 5000000 - Z(u * u) * B / 4000000);
                q.c[0][0] = L(Z(u) * B / 1000);
                p.error = q.error = 6;
                Setting::accumulate(p, s.bary(i, h), t);
                Setting::accumulate(p, s.bary(j, h), -t);
                Setting::accumulate(q, s.bary(i, h), -1);
                Setting::accumulate(q, s.bary(i, b), t);
                Setting::accumulate(q, s.bary(j, b), -t);
                r.push_back(p);
                r.push_back(q);
            }
            return r;
        }
        if (w == "F") {
            int t = num(0, 5), j = num(0, 4), k = num(0, 125), arg = num(0, 299);
            return s.more(t, j, k, arg);
        }
        if (w == "C" || w == "V")
            return {single(s, w)};
        if (w[0] == 'Y') {
            assert(w.size() == 3);
            int i = w[1] - '0', j = w[2] - '0';
            assert(i >= 0 && j > i && j < 5 && j >= (s.kind ? 2 : 3));
            auto a = s.a[i].rot, b = s.a[j].rot;
            assert(a.parity == b.parity);
            L t = num(1, 500000);
            L x = L(Z(Q) * a.a / a.d) - L(Z(Q) * b.a / b.d);
            L y = L(Z(Q) * a.b / a.d) - L(Z(Q) * b.b / b.d);
            L k = L(Z(t) * Q / 1000000) - (s.a[i].rad + s.a[j].rad) * 1733 / 1000 - 6;
            assert(k > 0 && Z(k) * k > Z(x) * x + Z(y) * y + Z(x) * y);
            for (int sign : {1, -1})
                for (int h = 0; h < 3; h++) {
                    Matrix f = s.test({{j, i}}, 5, h, sign);
                    f.c[0][0] += L(Z(510000 - t) * B / 6000000) - sign * (B / 3);
                    f.error += 2;
                    r.push_back(f);
                }
            return r;
        }
        size_t k = 1;
        if (w[0] == 'W') {
            for (int j = 0; j < 3; ++j)
                r.push_back(s.test({}, 6, j, 1));
            for (int j = 0; j < 5; ++j)
                s.exclude(r, {}, 6, j, w, k);
        } else {
            assert(w[0] == 'T');
            int v = s.digit(w, k);
            assert(!v || (v == 2 && s.kind));
            s.exclude(r, {}, v ? 8 : 9, v, w, k);
        }
        assert(k == w.size());
        return r;
    }
    L nodes = 0, leaves = 0, roots = 0, witnesses = 0, angles = 0, restrictions = 0;
    void tree(Setting s, Hull a) {
        while (true) {
            string w = read();
            if (w[0] == 'Z') {
                assert(!s.mode && s.kind == 0 && s.a[3].rot.parity != s.a[4].rot.parity);
                assert(w.size() == 2 && w[1] >= '0' && w[1] <= '2');
                int v = 2 * (w[1] - '0' + 1);
                s.mode = 1;
                tree(s, a);
                s.mode = v;
                tree(s, a);
                s.mode++;
                tree(s, a);
                return;
            }
            if (w[0] == 'A' || w[0] == 'D' || w[0] == 'Q') {
                Matrix r = initial(s, w);
                auto p = axis(s.dim());
                r.bound(p);
                vector<Matrix> l{r};
                assert(certify(l, a, false));
                a.separate(p);
                restrictions++;
            } else if (w == "J") {
                assert(s.kind == 3);
                a.separate({-10, 0, 100});
                a.separate({58, -200});
                a.separate({58, 0, -100});
                a.separate({-42, 200, 100});
            } else if (w == "H") {
                auto p = axis(s.dim());
                Hull b;
                a.separate(p, &b);
                nodes++;
                tree(s, move(b));
            } else if (w[0] == 'S') {
                assert(w.size() == 2);
                int t = w[1] - '0' + 2;
                assert(t >= (s.kind ? 2 : 3) && t < 5);
                angles++;
                s.a[t].index *= 2;
                s.a[t].make();
                tree(s, a);
                s.a[t].index++;
                s.a[t].make();
            } else {
                leaves++;
                witnesses += a.verts.size();
                if (w == "E") {
                    assert(a.verts.empty());
                    return;
                }
                if (w == "B") {
                    assert(s.kind == 0);
                    auto b = s.a[3].rot, c = s.a[4].rot;
                    assert(b.parity == c.parity);
                    L x = L(Z(Q) * b.a / b.d), y = L(Z(Q) * b.b / b.d);
                    L u = L(Z(Q) * c.a / c.d), v = L(Z(Q) * c.b / c.d);
                    L e = (s.a[3].rad + s.a[4].rad) * 1733 / 1000 + 10;
                    Z dot2 = Z(x) * (2 * u + v) + Z(y) * (2 * v + u);
                    Z det = Z(x) * v - Z(y) * u;
                    assert(dot2 + Z(2 * e) * Q < 0 && ab(det) * 866 > Z(e) * Q * 1000);
                    return;
                }
                auto l = rules(s, w);
                if (!certify(l, a, w[0] == 'W')) {
                    cerr << "root " << roots << " leaf " << leaves << " word " << w << " failed"
                         << endl;
                    throw runtime_error("inequality");
                }
                return;
            }
        }
    }
    void run(int kind, int a, int b, int c, int d = 1, int e = 1, int f = 1) {
        assert(read() == "P" && num(0, 3) == kind);
        Setting s{};
        s.kind = kind;
        int id[] = {a, b, c}, path[] = {d, e, f};
        for (int i = !kind; i < 3; ++i) {
            assert(num(0, 71) == id[i] && num(1, 65535) == path[i]);
            s.a[i + 2].num = id[i];
            s.a[i + 2].index = path[i];
        }
        s.set();
        roots++;
        Hull h(s.dim());
        if (kind == 3)
            h.separate({9, -20, -10, 0, 0, 0, 0});
        for (int i = 0; i < 3; ++i) {
            Coeff l{};
            l[0] = i == 0 ? 57 : -3;
            s.aff(l, 4, i == 0 ? -60 : i == 1 ? 60 : 0, i == 0 ? -60 : i == 2 ? 60 : 0);
            Axis v{};
            for (int j = 0; j < 7; j++)
                v[j] = int(l[j]);
            h.separate(v);
        }
        tree(s, move(h));
    }
};

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc == 2 || argc == 5 || argc == 3);
    string label = argv[1];
    int group = argc == 3 ? stoi(argv[2]) : -1;
    if (argc == 3)
        assert(label == "turn" && group >= 0 && group < 72 && group % 36 < 6);
    int type = label == "swap" ? 3 : label == "turn" ? 2 : label == "cyclic" ? 0 : -1;
    assert(type >= 0);
    Review r(cin);
    auto start = [&](int a, int b, int c) {
        assert(a >= 0 && a < 72 && (type == 0 ? a == 0 : a % 36 < 6));
        assert(0 <= b && b <= c && c < 72);
        r.run(type, a, b, c);
    };
    if (argc == 5)
        start(stoi(argv[2]), stoi(argv[3]), stoi(argv[4]));
    else {
        // Build the ordered list, reduce the two free angles by
        // exchange, and insist that each ordered pair is covered once.
        for (int a = 0; a < 72; a++) {
            if (group != -1 && group != a)
                continue;
            if (type ? a % 36 >= 6 : a != 0)
                continue;
            bool seen[72][72]{};
            for (int u = 0; u < 72; u++)
                for (int v = 0; v < 72; v++) {
                    if (seen[u][v])
                        continue;
                    assert(!seen[v][u]);
                    start(a, u, v);
                    seen[u][v] = seen[v][u] = true;
                }
            for (auto &row : seen)
                for (bool x : row)
                    assert(x);
        }
        assert(r.roots * 2 == (type && group == -1 ? 12 : 1) * 72 * 73);
    }
    cin >> ws;
    assert(cin.eof() && !cin.bad());
    cout << (argc == 5   ? "single"
             : argc == 3 ? "group"
                         : "full")
         << " " << label << " roots " << r.roots << " leaves " << r.leaves << " vertex_tests "
         << r.witnesses << " cuts " << r.nodes << " restrictions " << r.restrictions
         << " angle_splits " << r.angles << endl;
}
