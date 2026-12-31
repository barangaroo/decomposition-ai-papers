
#pragma once

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <stdexcept>
#include <vector>

#ifdef NDEBUG
#error Assertions must be enabled.
#endif

namespace tiling {
using i64 = int64_t;
using i128 = __int128_t;
constexpr i64 UNIT = i64(1) << 32;
constexpr int RES = 16384;
constexpr int N = 7;

inline i64 floor_div(i128 a, i64 b) {
    assert(b > 0);
    i128 t = a / b;
    t -= a % b < 0;
    assert(t > -(i128(1) << 58) && t < (i128(1) << 58));
    return i64(t);
}
struct Ival {
    i64 a, b;
    Ival(i64 n = 0) : a(n * UNIT), b(a) {}
    static Ival pair(i64 l, i64 h) {
        assert(-(i64(1) << 58) < l && l <= h && h < (i64(1) << 58));
        Ival v;
        v.a = l;
        v.b = h;
        return v;
    }
    Ival operator-() const { return pair(-b, -a); }
    Ival operator+(Ival v) const { return pair(a + v.a, b + v.b); }
    Ival operator-(Ival v) const { return pair(a - v.b, b - v.a); }
    Ival operator*(Ival v) const {
        if ((a == 0 && b == 0) || (v.a == 0 && v.b == 0))
            return {};
        i128 z[] = {i128(a) * v.a, i128(a) * v.b, i128(b) * v.a, i128(b) * v.b};
        auto mm = std::minmax_element(z, z + 4);
        return pair(floor_div(*mm.first, UNIT), -floor_div(-*mm.second, UNIT));
    }
    double mid() const { return (a + b) * (.5 / UNIT); }
    int under() const {
        i64 n = floor_div(i128(a) * RES, UNIT);
        assert(std::abs(n) < (1LL << 22));
        return int(n);
    }
};
inline Ival rat(i64 n, i64 d) {
    return Ival::pair(floor_div(i128(n) * UNIT, d), -floor_div(-i128(n) * UNIT, d));
}
struct Row {
    int a[N];
    int operator[](int i) const { return a[i]; }
};
struct Form {
    Ival a[N];
    Form operator+(const Form &v) const {
        Form u;
        for (int i = 0; i < N; i++)
            u.a[i] = a[i] + v.a[i];
        return u;
    }
    Form operator-(const Form &v) const {
        Form u;
        for (int i = 0; i < N; i++)
            u.a[i] = a[i] - v.a[i];
        return u;
    }
    Form operator-() const {
        Form u;
        for (int i = 0; i < N; i++)
            u.a[i] = -a[i];
        return u;
    }
    Form operator*(Ival v) const {
        Form u;
        for (int i = 0; i < N; i++)
            u.a[i] = a[i] * v;
        return u;
    }
    Row lower() const {
        Row r;
        for (int i = 0; i < N; i++)
            r.a[i] = a[i].under();
        return r;
    }
};
Form basis(int k) {
    Form f;
    f.a[k] = 1;
    return f;
}
const Form E = basis(0), X = basis(5), Y = basis(6);
struct Pt {
    Form x, y;
    Pt operator+(const Pt &z) const { return {x + z.x, y + z.y}; }
    Pt operator-(const Pt &z) const { return {x - z.x, y - z.y}; }
    Pt operator-() const { return {-x, -y}; }
    std::array<Form, 3> tri() const { return {E - x - y, x, y}; }
};
const Pt zero = {Form{}, Form{}}, point = {X, Y};
Form put(const Form &f, const Pt &z) {
    Form u = f;
    u.a[5] = u.a[6] = 0;
    return u + z.x * f.a[5] + z.y * f.a[6];
}
struct Mat {
    Ival a, b, c, d;
    Mat operator*(const Mat &m) const {
        return {a * m.a + b * m.c, a * m.b + b * m.d, c * m.a + d * m.c, c * m.b + d * m.d};
    }
    Pt operator*(const Pt &p) const { return {p.x * a + p.y * b, p.x * c + p.y * d}; }
    Mat inv(bool neg) const { return neg ? Mat{-d, b, c, -a} : Mat{d, -b, -c, a}; }
};
const Mat ID = {1, 0, 0, 1}, Z60 = {0, -1, 1, 1}, S = {0, 1, 1, 0}, R = {-1, -1, 1, 0},
          R2S = {1, 0, -1, -1};
struct Aff {
    Mat m;
    Pt t;
    Pt operator()(const Pt &p) const { return m * p + t; }
    Aff inv(bool neg) const {
        Mat rev = m.inv(neg);
        return {rev, -(rev * t)};
    }
};

constexpr int L[6] = {0, 64, 131, 202, 283, 367};
constexpr int Num[5] = {1, 2, 8, 6, 9};
constexpr int Den[5] = {33, 21, 49, 25, 28};
// Each cell is a subinterval of one of the 120 coarse sectors, with
// the subdivisions numbered as the nodes of a binary heap.
struct Cell {
    int index, path;
    int j() const { return index % 10 < 5 ? index % 10 : 9 - index % 10; }
    int reflect() const { return index >= 60; }
    int sector() const { return index % 60 / 10; }
    int other() const { return index % 10 >= 5; }
    int mirror() const { return reflect() * 60 + (79 - index % 60) % 60; }
    int level_size() const {
        assert(0 <= index && index < 120 && 1 <= path && path < 1024);
        int s = 1;
        while (2 * s <= path)
            s *= 2;
        return s;
    }
    std::array<i64, 3> ends() const {
        int k = j(), s = level_size(), w = L[k + 1] - L[k];
        i64 a = L[k] * s + w * (path - s);
        return {a, a + w, 1000 * s};
    }
    std::pair<i64, i64> mid() const {
        auto [a, b, c] = ends();
        if (path == 1)
            return {Num[j()], Den[j()]};
        return {a + b, 2 * c};
    }
    int radius() const {
        auto [n, d] = mid();
        auto [a, b, c] = ends();
        assert(a * d <= n * c && n * c <= b * d);
        // e/1000 >= |r-r_0| / sqrt(3 D(r)D(r_0)).
        for (int e = 1; e <= 19; e++) {
            bool ok = true;
            for (i64 k : {a, b}) {
                i128 p = k * d - n * c;
                if (3 * i128(e) * e * (n * n + n * d + d * d) * (k * k + k * c + c * c) <
                    1000000 * p * p)
                    ok = false;
            }
            if (ok)
                return e;
        }
        throw std::runtime_error("cell radius exceeded");
    }
    Mat orientation() const {
        auto [n, d] = mid();
        i64 h = n * n + n * d + d * d;
        Ival a = rat(d * d - n * n, h), b = rat(2 * n * d + n * n, h);
        Mat m = {a, -b, b, a + b};
        if (other())
            m = Z60 * m.inv(false);
        for (int k = 0; k < sector(); k++)
            m = Z60 * m;
        return reflect() ? m * S : m;
    }
};
struct Instruction {
    int h = -1, k = -1, s = -1;
    std::array<int, 5> dig{};
};
struct Rule {
    int sym = -1, i = -1;
    std::array<Instruction, 5> tests;
};
struct Geometry {
    Aff g[5], inv[5];
    Ival err[5];
    Form K[11], H[5][11];
    Geometry(Cell a, Cell b) {
        g[0] = {ID, zero};
        g[1] = {R, {E, Form{}}};
        g[2] = {R2S, {Form{}, E}};
        for (int j = 0; j < 5; ++j) {
            Cell c = j == 3 ? a : b;
            if (j >= 3) {
                err[j] = rat(c.radius(), 1000);
                Pt t{basis(2 * j - 5) * (Ival(1) + err[j] * 3) - E * err[j],
                     basis(2 * j - 4) * (Ival(1) + err[j] * 3) - E * err[j]};
                g[j] = {c.orientation(), t};
            }
            inv[j] = g[j].inv(j == 2 || (j >= 3 && c.reflect()));
        }
        int k = 0;
        for (int j : {0, 3, 4})
            for (auto l : g[j](point).tri())
                K[k++] = l + E * err[j];
        K[9] = (E - X * 2 - Y) * rat(4, 7);
        K[10] = (E - X - Y * 2) * rat(4, 7);
        for (int j = 0; j < 5; j++) {
            auto p = inv[j](point);
            for (int a = 0; a < 11; ++a)
                H[j][a] = put(K[a], p) + E * err[j];
        }
    }
    // First mirror swaps corner pieces 0,2 and the second 1,2.
    Form mark(int sym, int i, int j, int k) const {
        Pt x = sym ? S * g[i].t : g[2](g[i].t);
        return -put(H[j][k], x) - E * err[i];
    }
    std::vector<Row> rows(const Rule &w) const {
        std::vector<Row> out;
        auto add = [&](Form f) { out.push_back(f.lower()); };
        auto digit = [](int k) {
            assert(k >= 0 && k < 11);
            return k;
        };
        if (w.sym >= 0) {
            assert(w.sym < 2);
            assert(w.i == 1 - w.sym || w.i == 3 || w.i == 4);
            for (int j : {1 - w.sym, 3, 4})
                add(mark(w.sym, w.i, j, digit(w.tests[j].k)));
            return out;
        }
        for (auto f : point.tri())
            add(f);
        for (int i = 0; i < 5; ++i) {
            auto &a = w.tests[i];
            int h = a.h, k = a.k, s = a.s;
            if (h < 0) {
                add(-H[i][digit(k)]);
                continue;
            }
            assert(h >= 0 && h < 5 && k >= 0 && k < 5 && s >= 0 && s < 5 && h != k);
            Pt z = inv[k](g[h](inv[i](point)));
            Pt t = g[s](z);
            Ival m = err[i] + err[h] + rat(5, 4) * (err[k] + err[s]);
            if (k >= 3 || s >= 3) {
                add(z.x + E * rat(1, 24));
                add(z.y + E * rat(1, 24));
                add(E * rat(9, 8) - z.x * 2 - z.y);
                add(E * rat(9, 8) - z.x - z.y * 2);
            }
            for (auto f : t.tri())
                add(f - E * m);
            for (int j = 0; j < 5; j++)
                if (j != s)
                    add(-put(H[j][digit(a.dig[j])], t) - E * m);
        }
        return out;
    }
};
} // namespace tiling
