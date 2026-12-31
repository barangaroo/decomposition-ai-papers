#pragma once
#include "probe.hpp"
#include "motion.hpp"
#include <string>
namespace core {
struct Extra {
    const Find &a;
    tri::Config cfg;
    double dy[5], skip = 0, thresh = .01;
    int budget = 0, level = 1;
    Extra(const Find &f, tri::Config c) : a(f), cfg(c) {
        for (int i = 0; i < 5; ++i)
            dy[i] = f.dyj[i] * .22;
    }
    P sym(int s, P x) const {
        if (cfg.type == 3)
            return {1 - x.x - x.y, x.y};
        if (!s)
            return {1 - x.x - x.y, x.x};
        return {x.y, 1 - x.x - x.y};
    }
    bool exclude(P x, int i, double tol, int l, string &w) {
        int k = a.h[i].arg(x);
        if (-a.h[i].b[k](x) > tol) {
            w.push_back('a' + k);
            return true;
        }
        if (!l || --budget < 0)
            return false;
        P y = a.r[i](x);
        size_t n = w.size();
        auto cells = [&](P z, int mask, double err, int d) {
            int need = 0;
            int dig[5];
            for (int j = 0; j < 5; ++j)
                if ((1 << j) & mask) {
                    dig[j] = a.h[j].arg(z);
                    if (-a.h[j].b[dig[j]](z) <= err) {
                        if (!d || ++need > 2)
                            return false;
                        dig[j] = -1;
                    }
                }
            for (int j = 0; j < 5; ++j)
                if ((1 << j) & mask) {
                    if (dig[j] < 0) {
                        if (!exclude(z, j, err, d, w))
                            return false;
                    } else
                        w.push_back('a' + dig[j]);
                }
            return true;
        };
        for (int d = 0; d < l; ++d) {
            for (int s = 0; s < cfg.nsyms(); ++s)
                for (int t = 0; t < 5; ++t)
                    if ((1 << t) & cfg.mask(s)) {
                        auto z = sym(s, a.g[t](y));
                        w.resize(n + 3);
                        if (cells(z, cfg.target(s), tol + dy[t] + dy[i], d)) {
                            w[n] = 'M';
                            w[n + 1] = '0' + s;
                            w[n + 2] = '0' + t;
                            return true;
                        }
                    }
            for (int h = 0; h < 5; ++h) {
                auto u = a.g[h](y);
                if (u.mint() < -1e-10)
                    continue;
                for (int k = 0; k < 5; ++k)
                    if (h != k) {
                        auto z = a.r[k](u);
                        if (z.mint() < -1e-10)
                            continue;
                        for (int s = 0; s < 5; ++s)
                            if (s != k) {
                                auto v = a.g[s](z);
                                double err = tol + dy[i] + dy[h] + dy[k] + dy[s];
                                if (v.mint() <= err)
                                    continue;
                                w.resize(n + 4);
                                if (cells(v, 31 ^ (1 << s), err, d)) {
                                    w[n] = 'X';
                                    w[n + 1] = '0' + h;
                                    w[n + 2] = '0' + k;
                                    w[n + 3] = '0' + s;
                                    return true;
                                }
                            }
                    }
            }
        }
        w.resize(n);
        return false;
    }
    string at(P x, int d, double eps = 0.) {
        string u[5];
        int order[5] = {0, 1, 2, 3, 4};
        double val[5];
        for (int i = 0; i < 5; ++i)
            val[i] = a.h[i].val(x);
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j)
                if (val[order[i]] > val[order[j]])
                    swap(order[i], order[j]);
        for (int i : order)
            if (!exclude(x, i, eps, d, u[i]))
                return "";
        string w = "W";
        for (auto &z : u)
            w += z;
        return w;
    }
};
} // namespace core
