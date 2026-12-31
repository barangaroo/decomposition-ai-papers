#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions must be on
#endif
namespace tri {
using i64 = int64_t;
using i128 = __int128_t;
constexpr int N = 9;
#ifdef EXACT
constexpr i64 UNIT = i64(1) << 39;
inline i64 floor_fixed(i128 x) {
    i128 u = x >> 39;
    assert(-(i128(1) << 59) < u && u < (i128(1) << 59));
    return i64(u);
}
struct Scalar {
    i64 l, h;
    Scalar(i64 n = 0) : l(n * UNIT), h(l) { assert(-500000 < n && n < 500000); }
    static Scalar range(i64 a, i64 b) {
        assert(-(i64(1) << 59) < a && a <= b && b < (i64(1) << 59));
        Scalar t;
        t.l = a;
        t.h = b;
        return t;
    }
    Scalar operator-() const { return range(-h, -l); }
    Scalar operator+(const Scalar &b) const { return range(l + b.l, h + b.h); }
    Scalar operator-(const Scalar &b) const { return range(l - b.h, h - b.l); }
    Scalar operator*(const Scalar &b) const {
        if ((l == 0 && h == 0) || (b.l == 0 && b.h == 0))
            return {};
        if (l == h && b.l == b.h) {
            i128 v = i128(l) * b.l;
            return range(floor_fixed(v), -floor_fixed(-v));
        }
        i128 a[] = {i128(l) * b.l, i128(l) * b.h, i128(h) * b.l, i128(h) * b.h};
        return range(floor_fixed(*std::min_element(a, a + 4)),
                     -floor_fixed(-*std::max_element(a, a + 4)));
    }
};
inline Scalar rat(i64 n, i64 d) {
    assert(d > 0);
    i128 num = i128(n) * UNIT;
    i128 q = num / d;
    assert(-(i128(1) << 57) < q && q < (i128(1) << 57));
    return Scalar::range(i64(q) - (num % d < 0), i64(q) + (num % d > 0));
}
#else
using Scalar = double;
inline Scalar rat(i64 n, i64 d) {
    return double(n) / d;
}
#endif
struct V {
    Scalar z[N]{};
    Scalar &operator[](int i) { return z[i]; }
    Scalar operator[](int i) const { return z[i]; }
    V operator+(const V &b) const {
        V v;
        for (int i = 0; i < N; i++)
            v[i] = z[i] + b[i];
        return v;
    }
    V operator-(const V &b) const {
        V v;
        for (int i = 0; i < N; i++)
            v[i] = z[i] - b[i];
        return v;
    }
    V operator-() const {
        V v;
        for (int i = 0; i < N; i++)
            v[i] = -z[i];
        return v;
    }
    V operator*(Scalar x) const {
        V v;
        for (int i = 0; i < N; i++)
            v[i] = z[i] * x;
        return v;
    }
#ifndef EXACT
    double operator()(const V &b) const {
        double y = 0;
        for (int i = 2; i < N; i++)
            y += z[i] * b[i];
        return y;
    }
    double norm() const {
        double t = 0;
        for (int i = 2; i < N; i++)
            t += z[i] * z[i];
        return std::sqrt(t);
    }
    double val(const V &b, double x, double y) const {
        return (*this)(b) + z[0] * x + z[1] * y;
    }
#endif
};
inline V basis(int i) {
    V v;
    v[i] = 1;
    return v;
}
const V X = basis(0), Y = basis(1), I = basis(2);
struct A {
    V x, y;
    A operator+(const A &a) const { return {x + a.x, y + a.y}; }
    A operator-(const A &a) const { return {x - a.x, y - a.y}; }
    A operator-() const { return {-x, -y}; }
    A operator*(Scalar v) const { return {x * v, y * v}; }
    std::array<V, 3> tri() const { return {I - x - y, x, y}; }
};
const A xy = {X, Y}, O = {I * rat(1, 3), I * rat(1, 3)}, Zero = {V(), V()}, B = {I, V()},
        C = {V(), I};
const A center = {basis(3), basis(4)}, p = {basis(5), basis(6)}, q = {basis(7), basis(8)};
struct Mat {
    Scalar a, b, c, d;
    Mat rev(int sign) const { return sign == 1 ? Mat{d, -b, -c, a} : Mat{-d, b, c, -a}; }
    A operator*(const A &y) const { return {y.x * a + y.y * b, y.x * c + y.y * d}; }
    Mat operator*(const Mat &y) const {
        return {a * y.a + b * y.c, a * y.b + b * y.d, c * y.a + d * y.c, c * y.b + d * y.d};
    }
};
const Mat Id = {1, 0, 0, 1}, S = {0, 1, 1, 0}, R = {-1, -1, 1, 0}, F = {-1, -1, 0, 1},
          Z = {0, -1, 1, 1}, J = {-1, -2, 2, 1};
inline V trans(const V &f, const A &a) {
    V w = f;
    w[0] = w[1] = 0;
    return w + a.x * f[0] + a.y * f[1];
}
struct Cell {
    int idx = 0, path = 1; // 6 sectors times 2 parities, path in [1,65535]
    // At most six initial pieces inside [0,1] for r. 0 / 1000, ..., 1000 / 1000.
    static constexpr int step = 6;
    static constexpr int knots[] = {0, 107, 227, 367, 533, 738, 1000};
    static constexpr int count = 12 * step;
    int flip() const { return idx / (6 * step); }
    int sector() const { return idx / step % 6; }
    std::array<i64, 3> interval() const {
        assert(0 <= idx && idx < count && path >= 1 && path < 65536);
        i64 k = 1;
        while (2 * k <= path)
            k *= 2;
        int j = idx % step;
        i64 w = knots[j + 1] - knots[j];
        i64 a = knots[j] * k + w * (path - k);
        return {a, a + w, 1000 * k};
    }
    Mat matrix() const {
        auto [a, b, e] = interval();
        i64 n = a + b, d = 2 * e;
        i64 den = n * n + n * d + d * d;
        auto u = rat(d * d - n * n, den), v = rat(n * n + 2 * n * d, den);
        Mat y = {u, -v, v, u + v};
        for (int i = 0; i < sector(); ++i)
            y = Z * y;
        if (flip())
            y = y * S;
        return y;
    }
    Scalar radius() const {
        // d(theta/sqrt(3))/dr = 1/(1+r+r^2), positive, decreasing and convex.
        // The trapezoidal rule on the left half bounds both half-intervals.
        auto [a, b, e] = interval();
        i64 n = a + b, d = 2 * e;
        return rat(b - a, 4 * e) *
               (rat(e * e, e * e + a * e + a * a) + rat(d * d, d * d + n * d + n * n));
    }
};
struct Config {
    int type;     // 0 cyclic, 2 direct pair, 3 reflected pair
    Cell c[3];    // placements 2,3,4
    int mode = 0; // 1 glide, 2..7 signed component for a reflection about the parent center
    int vars() const { return type ? 6 : 4; }
    int tests() const { return type == 0 ? 9 + (mode >= 2) : type == 2 ? 12 : 13; }
    int nsyms() const { return type == 3 ? 1 : 2; }
    int mask(int s) const {
        assert(s >= 0 && s < nsyms());
        return type == 3 ? 28 : type == 0 ? 24 : (s ? 29 : 30);
    }
    int target(int s) const { return mask(type == 3 ? 0 : 1 - s); }
    Mat sym(int s) const { return type == 3 ? F : s ? R * R : R; }
    int parity(int i) const {
        return i == 0 || i == 1 && type != 3 || i == 2 && !type ? 1
               : i == 1 || c[i - 2].flip()                      ? -1
                                                                : 1;
    }
};
struct Ori {
    Mat m;
    int v[3]{};
    int sign;
    Ori(Mat u = Id, int s = 1, int j = -1) : m(u), sign(s) {
        if (j >= 2)
            v[j - 2] = 1;
    }
    Ori inv() const {
        Ori t(m.rev(sign), sign);
        for (int i = 0; i < 3; i++)
            t.v[i] = -sign * v[i];
        return t;
    }
    Ori operator*(const Ori &o) const {
        Ori t(m * o.m, sign * o.sign);
        for (int i = 0; i < 3; i++)
            t.v[i] = v[i] + sign * o.v[i];
        return t;
    }
};
struct Pos {
    A c;
    std::vector<std::pair<Ori, A>> sum;
    Pos moved(const A &a, const A &b, const Ori &u) const {
        Pos r{a};
        r.sum.reserve(sum.size() + 1);
        r.sum.emplace_back(u, c - b);
        for (auto &[m, w] : sum)
            r.sum.emplace_back(u * m, w);
        return r;
    }
    Pos symm(Mat m, int s) const {
        Pos r{m * (c - O) + O};
        r.sum.reserve(sum.size());
        for (auto &[u, w] : sum)
            r.sum.emplace_back(Ori(m, s) * u, w);
        return r;
    }
};
struct Jet {
    V v, d[3];
    Scalar rem = 0;
#ifndef EXACT
    double low(const V &u, double x = 0, double y = 0) const {
        double k = v.val(u, x, y) - rem;
        for (auto &w : d)
            k -= std::abs(w.val(u, x, y));
        return k;
    }
#endif
};
struct Geo {
    Config cfg;
    Ori o[5], rel[5][5];
    A cs[5];
    std::vector<std::pair<int, V>> test;
    Scalar h[3]{};
    Geo(Config in) : cfg(in) {
        assert(cfg.type == 0 || cfg.type == 2 || cfg.type == 3);
        cs[0] = center;
        cs[1] = cfg.type == 3 ? A{I - center.x - center.y, center.y}
                              : A{I - center.x - center.y, center.x};
        cs[2] = cfg.type ? q : A{center.y, I - center.x - center.y};
        cs[3] = p;
        cs[4] = cfg.type ? O * 5 - center - cs[1] - q - p : O * 2 - p;
        o[0] = Ori();
        o[1] = Ori(cfg.type == 3 ? F : R, cfg.type == 3 ? -1 : 1);
        if (!cfg.type)
            o[2] = Ori(R * R);
        for (int i = cfg.type ? 2 : 3; i < 5; ++i) {
            o[i] = Ori(cfg.c[i - 2].matrix(), cfg.parity(i), i);
            h[i - 2] = cfg.c[i - 2].radius();
        }
        for (int i = 0; i < 5; i++) {
            for (int j = 0; j < 5; ++j)
                rel[i][j] = o[i] * o[j].inv();
            if (i == 0 || i > 1 && (cfg.type || i > 2))
                for (auto f : xy.tri())
                    test.emplace_back(i, f);
        }
        if (cfg.type == 3)
            test.emplace_back(0, (I - X * 2 - Y) * rat(4, 7));
        if (cfg.mode >= 2)
            test.emplace_back(3, V{});
        assert(int(test.size()) == cfg.tests());
    }
    Pos image(int a, int b, const Pos &x) const {
        assert(0 <= a && a < 5 && 0 <= b && b < 5);
        if (a == b)
            return x;
        return x.moved(cs[a], cs[b], rel[a][b]);
    }
    // A positional sum uses differences of two points of T. A term's
    // accumulated angular frequency is signed, since reflections reverse turns.
    Jet jet(const Pos &z, const V &f) const {
        Jet r;
        r.v = trans(f, z.c);
        for (auto &[m, w] : z.sum) {
            A a = m.m * w, da = J * a;
            V t = a.x * f[0] + a.y * f[1], k = da.x * f[0] + da.y * f[1];
            r.v = r.v + t;
            Scalar rad = 0;
            for (int i = 0; i < 3; ++i)
                if (m.v[i]) {
                    assert(std::abs(m.v[i]) < 32);
                    r.d[i] = r.d[i] + k * (h[i] * Scalar(m.v[i]));
                    rad = rad + Scalar(std::abs(m.v[i])) * h[i];
                }
            r.rem = r.rem + rat(1733, 1000) * rad * rad;
        }
        return r;
    }
    Jet exclusion(const Pos &u, int i, int k) const {
        assert(0 <= k && k < int(test.size()));
        if (cfg.mode >= 2 && k == 9) {
            int index = cfg.mode / 2 - 1, sign = cfg.mode % 2 ? -1 : 1;
            auto v = xy.tri()[index] * rat(sign, 2);
            auto a = jet(image(4, i, u), v), b = jet(image(3, i, u), -v);
            a.v = a.v + b.v;
            a.rem = a.rem + b.rem;
            for (int j = 0; j < 3; ++j)
                a.d[j] = a.d[j] + b.d[j];
            return a;
        }
        auto &[t, f] = test[k];
        return jet(image(t, i, u), -f);
    }
    Pos symm(const Pos &z, int s) const { return z.symm(cfg.sym(s), cfg.type == 3 ? -1 : 1); }
    int number(const std::string &w, size_t &n, int count = 5) const {
        assert(n < w.size());
        int j = w[n++] - '0';
        assert(j >= 0 && j < count);
        return j;
    }
    void parse(std::vector<Jet> &out, const std::string &w, size_t &n, const Pos &x, int i,
               int d = 0) const {
        assert(d <= 6 && n < w.size());
        char c = w[n++];
        if (c == 'M') {
            int s = number(w, n, cfg.nsyms()), t = number(w, n);
            assert(cfg.mask(s) & (1 << t));
            Pos z = symm(image(t, i, x), s);
            for (int j = 0; j < 5; ++j)
                if ((1 << j) & cfg.target(s))
                    parse(out, w, n, z, j, d + 1);
        } else if (c == 'X' || c == 'P') {
            int step = c == 'P' ? number(w, n, 9) : 1;
            assert(step >= 1);

            int h = number(w, n), k = number(w, n), s = number(w, n);
            assert(h != k);
            Pos z = image(h, i, x);
            if (step > 1) {
                assert(cfg.parity(h) == cfg.parity(k));
                auto m = rel[h][k].m;
                auto cap =
                    rat(1, 6) - rat(1733, 1000) * ((h >= 2 ? this->h[h - 2] : Scalar(0)) +
                                                   (k >= 2 ? this->h[k - 2] : Scalar(0)));
#ifdef EXACT
                assert(cap.l > 0);
                for (i128 a : {m.a.l - UNIT, m.a.h - UNIT})
                    for (i128 b : {m.c.l, m.c.h})
                        assert(i128(cap.l) * cap.l > a * a + a * b + b * b);
#else
                assert(cap > 0 &&
                       (m.a - 1) * (m.a - 1) + (m.a - 1) * m.c + m.c * m.c < cap * cap);
#endif
                for (int u = 1; u < step; u++)
                    z = image(h, k, z);
            }
            z = image(s, k, z);

            for (auto f : xy.tri())
                out.push_back(jet(z, f));
            for (int j = 0; j < 5; ++j)
                if (j != s)
                    parse(out, w, n, z, j, d + 1);
        } else {
            out.push_back(exclusion(x, i, c - 'a'));
        }
    }
    std::vector<Jet> word(const std::string &w) const {
        std::vector<Jet> out;
        size_t n = 1;
        assert(!w.empty());
        if (w[0] == 'W') {
            for (auto f : xy.tri())
                out.push_back(jet(Pos{xy}, f));
            for (int i = 0; i < 5; ++i)
                parse(out, w, n, Pos{xy}, i);
        } else {
            assert(w[0] == 'T');
            int j = number(w, n);
            assert(j == 0 || (j == 2 && cfg.type));
            parse(out, w, n, Pos{j ? C : Zero}, j);
        }
        assert(n == w.size());
        return out;
    }
    std::pair<int, Scalar> approx(int i) const {
        assert(i >= 2 && i <= 4);
        auto c = cfg.c[i - 2];
        auto [l, r, d] = c.interval();
        bool neg = c.idx / 6 % 2;
        auto rad = neg ? rat((d - l), 2 * d) * (rat(1, 3) + rat(d * d, d * d + l * d + l * l))
                       : rat(r, 2 * d) * (Scalar(1) + rat(d * d, d * d + r * d + r * r));
        return {(c.sector() + 1) / 2 % 3 + 3 * c.flip(), rad};
    }
    Jet corner(int cap, int size = 180) const {
        assert(cfg.type == 2 && cfg.c[0].idx == 36 && size == 180);
        assert(cap == (cfg.c[1].idx == 23 && cfg.c[2].idx == 60 ? 7000 : 13500));
        Jet z{I * rat(size - 3000, 1000)};
        int seen = 3, prev = -1;
        for (int i = 2; i <= 4; i++) {
            auto [code, rad] = approx(i);
#ifdef EXACT
            assert(rad.h <= rat(cap, 1000000).l);
#endif
            assert(!(seen & (1 << code)) && (i > 2 || code == 3));
            if (i >= 3) {
                assert(code > prev && (code == 2 || code == 4 || code == 5));
                prev = code;
            }
            seen |= 1 << code;
            auto f = xy.tri()[code % 3];
            z = add(z, jet(image(i, 0, Pos{Zero}), f - I * rad));
        }
        return z;
    }
    // Each row here must be nonpositive in its stated case.
    Jet orient(int k) const {
        assert(cfg.mode > 0);
        if (k == 6) {
            assert(cfg.mode >= 2);
            return Jet{(p.tri()[cfg.mode / 2 - 1] - I * rat(1, 3)) * (cfg.mode % 2 ? 1 : -1)};
        }
        assert(k >= 0 && k < 6);
        int h = k % 2 ? -1 : 1;
        auto e = jet(image(4, 3, Pos{O}), (xy.tri()[k / 2] - I * rat(1, 3)) * h);
        if (cfg.mode == 1)
            e.v = e.v + (p.tri()[k / 2] - I * rat(1, 3)) * (2 * h);
        return e;
    }
    static Jet add(Jet a, const Jet &b) {
        a.v = a.v + b.v;
        a.rem = a.rem + b.rem;
        for (int j = 0; j < 3; ++j)
            a.d[j] = a.d[j] + b.d[j];
        return a;
    }
    static void dist(std::vector<Jet> &vec, A d, int k) {
        V x = d.x, y = d.y;
        for (int h : {1, -1}) {
            for (auto f : {x - y, x * 2 + y, x + y * 2})
                vec.push_back(Jet{I * rat(193 * k, 100000) - f * h});
            for (auto f : {x, y, x + y})
                vec.push_back(Jet{I * rat(1114 * k, 1000000) - f * h});
        }
    }
    // F rows concern the two remaining pieces in the cyclic case.
    // The integer arguments are in thousandths, except the case indices.
    std::vector<Jet> extra(int t, int j, int k, int arg = 0) const {
        std::vector<Jet> vec;
        assert(!cfg.type);
        if (!t) {
            assert(cfg.mode >= 2);
            for (auto f : p.tri())
                for (int h : {1, -1})
                    vec.push_back(Jet{I * rat(43, 1000) - (f - I * rat(1, 3)) * h});
        } else if (t == 1) {
            assert(cfg.mode == 1 && j >= 3 && j <= 4 && k >= 0 && k < 6);
            auto a = image(3, 0, Pos{Zero}), b = image(4, 0, Pos{Zero});
            auto target = (xy.tri()[k / 2] - I * rat(1, 3)) * rat(k % 2 ? -86 : 86, 100);
            for (auto f : xy.tri())
                for (int h : {1, -1}) {
                    vec.push_back(
                        add(add(jet(a, f * h), jet(b, f * (-h))), jet(j == 3 ? a : b, target)));
                }
        } else if (t == 2) {
            assert(j >= 0 && j < 3 && k >= 60 && k <= 125 && arg >= 1 && arg < 300);
            // 1/12-(3/5)*(arg/1000)^2 > 5/2*(s^4/12-(68/1000)*(s^2-4/10)^2)
            i64 s = 1000 - 3 * k, ss = s * s;
            assert(i128(100000000 - 720 * arg * arg) * 1000000 >
                   i128(250) * ss * ss - i128(204) * (ss - 400000) * (ss - 400000));
            for (int i : {3, 4})
                for (auto z : {Zero, B, C})
                    vec.push_back(jet(image(i, 0, Pos{z}), xy.tri()[j] - I * rat(k, 1000)));
            dist(vec, center - O, arg);
        } else {
            assert(cfg.mode == 1 && t >= 3 && t <= 5 && j >= 0 && j <= 2 && k >= 0 && k < 7 &&
                   cfg.parity(3) == 1);
            auto m = rel[3][j].m;
            auto cap = rat(t == 3 ? 15 : t == 4 ? 30 : 50, 1000) - rat(1733, 1000) * this->h[1];
#ifdef EXACT
            assert(cap.l > 0);
            for (i128 a : {m.a.l - UNIT, m.a.h - UNIT})
                for (i128 b : {m.c.l, m.c.h})
                    assert(i128(cap.l) * cap.l > a * a + a * b + b * b);
#endif
            dist(vec, p - O, 40);
            dist(vec, p - cs[j],
                 t == 3   ? (k == 6 ? 120 : 124)
                 : t == 4 ? (k == 6 ? 116 : 121)
                          : 115);
            if (k != 6)
                vec.push_back(Jet{(center.tri()[k / 2] - I * rat(1, 3)) * (k % 2 ? -1 : 1) -
                                  I * rat(104, 1000)});
        }
        return vec;
    }
    V moment(int t) const {
        assert(t >= 0 && t < 15);
        return cs[t / 3].tri()[t % 3] - I * rat(351, 500);
    }
    V variance(const std::array<int, 6> &y) const {
        V f = -I * rat(1393, 1000);
        A m = {I * rat(y[0], 1000000), I * rat(y[1], 1000000)};
        A b = {I * rat(y[2], 1000000), I * rat(y[3], 1000000)};
        A u = {I * rat(y[4], 1000000), I * rat(y[5], 1000000)};
        A s = cfg.type == 3 ? A{I - m.x - m.y, m.y} : A{I - m.x - m.y, m.x};
        A c = cfg.type ? u : A{m.y, I - m.x - m.y};
        A l[] = {m, s, c, b, cfg.type ? O * 5 - m - s - u - b : O * 2 - b};
        for (int j = 0; j < 5; ++j) {
            A v = cs[j] - O, w = l[j] - O;
            f = f + ((v.x * 2 - w.x) * (w.x[2] * 2 + w.y[2]) +
                     (v.y * 2 - w.y) * (w.x[2] + w.y[2] * 2)) *
                        2;
        }
        return f;
    }
};
} // namespace tri
