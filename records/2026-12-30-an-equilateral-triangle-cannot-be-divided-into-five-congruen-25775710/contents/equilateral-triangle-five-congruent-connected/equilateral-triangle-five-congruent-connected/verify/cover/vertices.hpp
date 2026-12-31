#pragma once
#include "polytope.hpp"
#include <bit>
namespace tri {
constexpr i64 M = i64(1) << 31;
using Point = std::array<i128, 7>;
using Snap = std::array<i64, 7>;
struct Vertex {
    Point x;
    Tag active;
    Snap s;
    explicit Vertex(const Point &a, Tag h) : x(a), active(h) {
        assert(a[0] > 0 && a[0] <= (i128(1) << 96));
        s[0] = M;
        for (int j = 1; j < 7; ++j) {
            assert(0 <= a[j] && a[j] <= a[0]);
            s[j] = i64((__uint128_t(a[j]) << 31) / a[0]);
        }
    }
};
inline int pop(Tag u) {
    return __builtin_popcountll(uint64_t(u)) + __builtin_popcountll(uint64_t(u >> 64));
}
inline unsigned first(Tag u) {
    return uint64_t(u) ? __builtin_ctzll(uint64_t(u)) : 64 + __builtin_ctzll(uint64_t(u >> 64));
}
struct Exterior {
    using Store = std::array<i128, 128>;
    Store a, b;
    int k = 0, d;
    Exterior(int dim) : d(dim) { a[0] = 1; }
    bool extend(const Plane &h) {
        auto &cur = k % 2 ? b : a;
        auto &next = k % 2 ? a : b;
        unsigned n = 1 << (d + 1);
        bool nonzero = false;
        for (unsigned mask = (1u << (k + 1)) - 1; mask < n;) {
            i128 v = 0;
            for (unsigned bit = mask; bit; bit &= bit - 1) {
                i128 t = cur[mask ^ (bit & -bit)] * h[__builtin_ctz(bit)];
                v = t - v;
            }
            next[mask] = v;
            nonzero |= v != 0;
            unsigned r = mask & -mask, w = mask + r;
            mask = w | (((mask ^ w) >> 2) / r);
        }
        if (nonzero)
            ++k;
        return nonzero;
    }
    Point cofactors() const {
        assert(k == d && k % 2 == 0);
        Point z{};
        int w = (1 << (d + 1)) - 1;
        for (int j = 0; j <= d; j++)
            z[j] = j % 2 ? -a[w ^ (1 << j)] : a[w ^ (1 << j)];
        if (z[0] < 0)
            for (auto &x : z)
                x = -x;
        return z;
    }
};
struct Poly {
    int dim, n;
    std::vector<Vertex> v;
    std::vector<Plane> planes;
    explicit Poly(int d) : dim(d), n(d / 2 * 3) {
        assert(d == 6 || d == 4);
        for (int i = 0; i < d / 2; ++i) {
            Plane a{}, b{}, c{};
            a[0] = 19;
            a[1 + 2 * i] = -20;
            a[2 + 2 * i] = -20;
            b[0] = c[0] = -1;
            b[1 + 2 * i] = 20;
            c[2 + 2 * i] = 20;
            planes.insert(planes.end(), {a, b, c});
        }
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                for (int k = 0; k < (d == 6 ? 3 : 1); k++) {
                    Point x{};
                    x[0] = 20;
                    Tag mark = 0;
                    int z[] = {i, j, k};
                    for (int a = 0; a < d / 2; a++) {
                        x[1 + 2 * a] = 1 + 17 * (z[a] == 1);
                        x[2 + 2 * a] = 1 + 17 * (z[a] == 2);
                        mark |= Tag(7 ^ (1 << z[a])) << (3 * a);
                    }
                    v.emplace_back(x, mark);
                }
    }
    Poly() = default;
    bool empty() const { return v.empty(); }
    // With an output, retain the closed nonpositive side in it too.
    void cut(const Plane &f, Poly *other = nullptr) {
        i64 sq = 0;
        for (int i = 0; i < 7; i++) {
            assert(-CAP <= f[i] && f[i] <= CAP);
            assert(i <= dim || f[i] == 0);
            sq += i64(f[i]) * f[i];
        }
        assert(0 < sq && sq <= i64(CAP) * CAP);
        assert(n < 128 && int(planes.size()) == n);
        Tag t = Tag(1) << n;
        std::vector<Vertex> r;
        std::vector<const Vertex *> pl, mi;
        pl.reserve(v.size());
        mi.reserve(v.size());
        r.reserve(v.size() + 8);
        if (other) {
            other->v.reserve(v.size() + 8);
            other->dim = dim;
            other->n = n + 1;
            other->planes = planes;
            other->planes.push_back(f);
        }
        for (auto &b : v) {
            i128 w = 0;
            for (int j = 0; j <= dim; j++)
                w += b.x[j] * f[j];
            if (w > 0) {
                pl.push_back(&b);
                r.push_back(b);
            }
            if (w < 0) {
                mi.push_back(&b);
                if (other)
                    other->v.push_back(b);
            }
            if (!w) {
                r.push_back(b);
                r.back().active |= t;
                if (other)
                    other->v.push_back(r.back());
            }
        }
        if (mi.empty() && !other)
            return;
        for (auto b : pl)
            for (auto c : mi) {
                Tag common = b->active & c->active;
                if (pop(common) < dim - 1)
                    continue;
                Exterior w(dim);
                for (Tag z = common; z && w.k < dim - 1; z &= z - 1)
                    w.extend(planes[first(z)]);
                if (w.k < dim - 1)
                    continue;
                bool independent = w.extend(f);
                assert(independent);
                r.emplace_back(w.cofactors(), common | t);
                if (other)
                    other->v.push_back(r.back());
            }
        v = move(r);
        planes.push_back(f);
        n++;
    }
    void restrict_centers(int type) {
        if (type == 3)
            cut({9, -20, -10, 0, 0, 0, 0});
        // c4 has all three barycentric coordinates >= 1/20.
        if (type == 3) {
            cut({37, 0, 60, -60, 0, -60, 0});
            cut({97, 0, -120, 0, -60, 0, -60});
            cut({-83, 0, 60, 60, 60, 60, 60});
        } else if (type == 2) {
            cut({37, 0, 60, -60, 0, -60, 0});
            cut({97, -60, -60, 0, -60, 0, -60});
            cut({-83, 60, 0, 60, 60, 60, 60});
        } else {
            cut({37, 0, 0, -60, 0, 0, 0});
            cut({37, 0, 0, 0, -60, 0, 0});
            cut({-23, 0, 0, 60, 60, 0, 0});
        }
    }
};
} // namespace tri
