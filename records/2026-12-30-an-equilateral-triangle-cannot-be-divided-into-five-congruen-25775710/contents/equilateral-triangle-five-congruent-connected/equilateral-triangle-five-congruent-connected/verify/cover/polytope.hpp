#pragma once
#include "motion.hpp"
#include <bit>
#include <iostream>
#include <stdexcept>
namespace tri {
using Plane = std::array<int, 7>;
using Tag = __uint128_t;
constexpr int CAP = 65536;
constexpr double tol = 1e-10;
#ifndef EXACT
inline V expand(const Plane &p) {
    V f;
    for (int i = 0; i < 7; i++)
        f[i + 2] = p[i];
    return f;
}
inline Plane safe(const V &a, int scale = CAP - 10, bool less = true) {
    Plane out{};
    double sc = scale / a.norm();
    for (int i = 0; i < 7; i++)
        out[i] = int(std::floor(a[i + 2] * sc));
    if (less)
        --out[0];
    return out;
}
inline int pop(Tag u) {
    return __builtin_popcountll(uint64_t(u)) + __builtin_popcountll(uint64_t(u >> 64));
}
struct Vert {
    V x;
    Tag active;
};
struct Poly {
    std::vector<Vert> v;
    int n = 0, dim = 6;
    bool empty() const { return v.empty(); }
    void init(int d) {
        dim = d;
        n = 3 * (d / 2);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                for (int k = 0; k < (d == 6 ? 3 : 1); k++) {
                    V x = I;
                    Tag mark = 0;
                    int z[] = {i, j, k};
                    for (int a = 0; a < d / 2; a++) {
                        x[3 + 2 * a] = .05 + .85 * (z[a] == 1);
                        x[4 + 2 * a] = .05 + .85 * (z[a] == 2);
                        mark |= Tag(7 ^ (1 << z[a])) << (3 * a);
                    }
                    v.push_back({x, mark});
                }
    }
    V mean() const {
        V u;
        for (auto &b : v)
            u = u + b.x;
        return u * (1. / v.size());
    }
    // At each cut the nonnegative part stays in this object.
    bool cut(const Plane &f, Poly *other = nullptr) {
        if (n >= 127)
            throw std::runtime_error("tag");
        V g = expand(f);
        Tag t = Tag(1) << n;
        std::vector<Vert> r;
        std::vector<std::pair<const Vert *, double>> pl, mi;
        pl.reserve(v.size());
        mi.reserve(v.size());
        double e = tol * g.norm();
        for (auto &b : v) {
            double w = g(b.x);
            if (w < -e)
                mi.emplace_back(&b, w);
            else if (w > e)
                pl.emplace_back(&b, w);
        }
        if (mi.empty())
            return false;
        if (pl.empty() && mi.size() == v.size()) {
            if (other)
                *other = std::move(*this);
            v.clear();
            return true;
        }
        r.reserve(v.size() + 6);
        if (other) {
            other->v.reserve(v.size());
            other->n = n + 1;
            other->dim = dim;
            for (auto &b : mi)
                other->v.push_back(*b.first);
        }
        for (auto &b : pl)
            r.push_back(*b.first);
        if (mi.size() + pl.size() < v.size())
            for (auto &b : v)
                if (std::abs(g(b.x)) <= e) {
                    r.push_back({b.x, b.active | t});
                    if (other)
                        other->v.push_back(r.back());
                }
        for (auto &[b, x] : pl) {
            bool simple = pop(b->active) == dim;
            for (auto &[c, y] : mi) {
                Tag common = b->active & c->active;
                if (pop(common) < dim - 1)
                    continue;
                if (!simple && pop(c->active) > dim) {
                    bool skip = false;
                    for (auto &w : v)
                        if ((w.active & common) == common && &w != b && &w != c) {
                            skip = true;
                            break;
                        }
                    if (skip)
                        continue;
                }
                V z = (c->x * x - b->x * y) * (1. / (x - y));
                r.push_back({z, common | t});
                if (other)
                    other->v.push_back(r.back());
            }
        }
        v = move(r);
        n++;
        return true;
    }
    std::pair<double, double> range(const V &f) const {
        double lo = 1e100, hi = -1e100;
        for (auto &b : v) {
            double w = f(b.x);
            lo = std::min(lo, w);
            hi = std::max(hi, w);
        }
        return {lo, hi};
    }
};
#endif
} // namespace tri
