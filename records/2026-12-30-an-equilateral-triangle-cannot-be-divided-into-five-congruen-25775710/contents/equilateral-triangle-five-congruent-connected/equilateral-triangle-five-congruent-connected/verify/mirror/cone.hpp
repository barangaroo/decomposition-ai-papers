
#pragma once
#include "tiles.hpp"
#include <istream>
#include <limits>
#include <ostream>
#include <string>
#include <utility>

namespace tiling {
using Tag = __uint128_t;
using Point = std::array<i64, 5>;
using Small = std::array<int, 5>;
using Big = std::array<i128, 5>;
constexpr i64 LIMIT = i64(1) << 52;
constexpr int MAXNORM = 8192;
template <class A> inline i128 dot(const A &a, const Point &b) {
    i128 s = 0;
    for (int i = 0; i < 5; ++i)
        s += i128(a[i]) * b[i];
    return s;
}
inline Big big(Row r) {
    Big a;
    for (int i = 0; i < 5; ++i)
        a[i] = r[i];
    return a;
}
inline i128 gcd128(i128 a, i128 b) {
    a = a < 0 ? -a : a;
    b = b < 0 ? -b : b;
    while (b) {
        if (a < (i128(1) << 62) && b < (i128(1) << 62))
            return std::gcd(i64(a), i64(b));
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}
inline Point cross(const Point &u, const Point &v, i128 x, i128 y) {
    Big t;
    i128 d = 0;
    for (int i = 0; i < 5; ++i) {
        t[i] = x * v[i] - y * u[i];
        assert(t[i] >= 0);
        d = gcd128(d, t[i]);
    }
    Point p;
    for (int i = 0; i < 5; ++i) {
        assert(d > 0 && t[i] / d <= LIMIT);
        p[i] = i64(t[i] / d);
    }
    assert(p[0] > 0);
    return p;
}
struct Vertex {
    Point x;
    Tag h;
};
struct Poly {
    std::vector<Vertex> v;
    int n = 6;
    bool empty() const { return v.empty(); }
    static Poly base() {
        Poly p;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                p.v.push_back(
                    {{1, i == 1, i == 2, j == 1, j == 2}, Tag(63 ^ (1 << i) ^ (8 << j))});
            }
        return p;
    }
    // The first side is cut >= 0. Both polytopes include their common face.
    std::pair<Poly, Poly> split(Small cut) const {
        i64 size = 0;
        for (auto x : cut) {
            assert(-MAXNORM <= x && x <= MAXNORM);
            size += i64(x) * x;
        }
        assert(0 < size && size <= MAXNORM * MAXNORM);
        assert(n < 128);
        Tag t = Tag(1) << n;
        Poly a, b;
        a.n = b.n = n + 1;
        std::vector<std::pair<const Vertex *, i128>> pl, mi;
        for (auto &w : v) {
            auto d = dot(cut, w.x);
            if (d > 0) {
                pl.push_back({&w, d});
                a.v.push_back(w);
            }
            if (d < 0) {
                mi.push_back({&w, d});
                b.v.push_back(w);
            }
            if (d == 0) {
                a.v.push_back({w.x, w.h | t});
                b.v.push_back(a.v.back());
            }
        }
        assert(!pl.empty() && !mi.empty());
        for (auto [u, x] : pl)
            for (auto [z, y] : mi) {
                Tag shared = u->h & z->h;
                bool edge = true;
                for (auto &w : v)
                    if (&w != u && &w != z && (w.h & shared) == shared) {
                        edge = false;
                        break;
                    }
                if (edge) {
                    auto q = cross(u->x, z->x, x, y);
                    a.v.push_back({q, shared | t});
                    b.v.push_back(a.v.back());
                }
            }
        return {std::move(a), std::move(b)};
    }
};
// Positive circuits of the two free coefficients.
template <class Accept> bool circuits(const std::vector<Row> &con, Accept accept) {
    int n = con.size();
    constexpr int CAP = 64;
    assert(n > 0 && n <= CAP);
    i64 det[CAP][CAP];
    for (int i = 0; i < n; ++i) {
        auto &a = con[i];
        if (a[5] == 0 && a[6] == 0 && !accept(big(a)))
            return false;
        for (int j = i + 1; j < n; ++j) {
            auto &b = con[j];
            i64 v = i64(a[5]) * b[6] - i64(a[6]) * b[5];
            det[i][j] = v;
            det[j][i] = -v;
        }
    }
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            auto &a = con[i];
            auto &b = con[j];
            i64 d = det[i][j];
            if (!d) {
                if (i64(a[5]) * b[5] + i64(a[6]) * b[6] < 0) {
                    int m = a[5] ? 5 : 6;
                    Big f;
                    for (int t = 0; t < 5; ++t)
                        f[t] = i128(std::abs(b[m])) * a[t] + i128(std::abs(a[m])) * b[t];
                    if (!accept(f))
                        return false;
                }
            } else
                for (int k = j + 1; k < n; ++k) {
                    i64 p = det[j][k], q = det[k][i];
                    if (p && q && ((p < 0) == (q < 0)) && ((p < 0) == (d < 0))) {
                        Big f;
                        for (int t = 0; t < 5; ++t)
                            f[t] = i128(std::abs(p)) * a[t] + i128(std::abs(q)) * b[t] +
                                   i128(std::abs(d)) * con[k][t];
                        if (!accept(f))
                            return false;
                    }
                }
        }
    return true;
}
} // namespace tiling
