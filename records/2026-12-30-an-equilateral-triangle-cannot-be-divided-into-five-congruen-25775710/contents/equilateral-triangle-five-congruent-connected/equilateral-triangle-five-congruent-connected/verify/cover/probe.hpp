#pragma once

#include <cmath>
#include <algorithm>
#include <vector>
#include <cstring>
#include <cstdio>
#include <cstdint>
#include <array>
using namespace std;
namespace core {
struct P {
    double x, y;
    P operator+(P b) const { return {x + b.x, y + b.y}; }
    P operator-(P b) const { return {x - b.x, y - b.y}; }
    P operator*(double t) const { return {t * x, t * y}; }
    double mint() const { return min({x, y, 1 - x - y}); }
};
struct L {
    double x, y, t;
    double operator()(P p) const { return t + x * p.x + y * p.y; }
};
struct G {
    L x, y;
    P operator()(P p) const { return {x(p), y(p)}; }
    G rev() const {
        double d = 1. / (x.x * y.y - x.y * y.x);
        return {{y.y * d, -x.y * d, d * (x.y * y.t - y.y * x.t)},
                {-y.x * d, x.x * d, d * (y.x * x.t - x.x * y.t)}};
    }
};
struct H {
    int n;
    L b[24];
    double val(P p) const {
        double s = 1e10;
        for (int i = 0; i < n; ++i)
            s = min(s, b[i](p));
        return -s;
    }
    int arg(P p) const {
        int k = 0;
        for (int i = 1; i < n; ++i)
            if (b[i](p) < b[k](p))
                k = i;
        return k;
    }
};
struct Entry {
    int h, k, s;
    int ind[5];
    int pow = 1;
};
struct Word {
    Entry e[5];
    int length() const {
        int j = 0;
        for (auto t : e)
            j += t.h < 0 ? 1 : 7;
        return j;
    }
};
struct Cut {
    double val;
    P pt;
    Word word;
};
struct Find {
    G g[5], r[5];
    H h[5];
    int steps[5][5]{};
    int depth;
    double dy = 0;
    double dyj[5]{};
    Find(G *gs, L *hh, int n, int d) : depth(d) {
        for (int i = 0; i < 5; ++i) {
            g[i] = gs[i];
            r[i] = g[i].rev();
            h[i].n = n;
            memcpy(h[i].b, hh + n * i, n * sizeof(L));
        }
    }
    double one(int a, P x, Entry &e, double minval, double stopval) const {
        double best = h[a].val(x);
        e.h = -1;
        e.k = h[a].arg(x);
        if (!depth || best >= stopval)
            return best;
        P y = r[a](x);
        for (int j = 0; j < 5; ++j) {
            P yy = g[j](y);
            if (yy.mint() <= minval && yy.mint() <= -1e-9)
                continue;
            for (int k = 0; k < 5; ++k)
                if (j != k) {
                    P z = r[k](yy);
                    for (int step = 1; step <= 1 + steps[j][k]; ++step) {
                        if (step > 1)
                            z = r[k](g[j](z));

                        if (g[0](z).mint() < -1e-9)
                            continue; // search optimization, never needed for soundness
                        for (int s = 0; s < 5; ++s)
                            if (step > 1 || s != k) {
                                P t = g[s](z);
                                double delta =
                                    dy * (dyj[a] + step * (dyj[j] + dyj[k]) + dyj[s]);
                                double v = t.mint() - delta, cutoff = max(best, minval);
                                if (v <= cutoff)
                                    continue;
                                int b = 0;
                                for (; b < 5; ++b)
                                    if (b != s) {
                                        v = min(v, h[b].val(t) - delta);
                                        if (v <= cutoff)
                                            break;
                                    }
                                if (b == 5) {
                                    best = v;
                                    e.pow = step;
                                    e.h = j;
                                    e.k = k;
                                    e.s = s;
                                    for (int b = 0; b < 5; ++b)
                                        e.ind[b] = b == s ? -1 : h[b].arg(t);
                                    if (best >= stopval)
                                        return best;
                                }
                            }
                    }
                }
        }
        return best;
    }
    double eval(P x, Word &w, double minval, int stop = 1) const {
        double v = x.mint();
        if (v <= minval)
            return minval;
        double vals[5];
        for (int i = 0; i < 5; ++i)
            vals[i] = h[i].val(x);
        int ks[5] = {0, 1, 2, 3, 4};
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j)
                if (vals[ks[i]] > vals[ks[j]])
                    swap(ks[i], ks[j]);
        for (int q = 0; q < 5; ++q) {
            int a = ks[q];
            if (vals[a] > minval && (stop || vals[a] >= v * .6)) {
                v = min(v, vals[a]);
                w.e[a].h = -1;
                w.e[a].k = h[a].arg(x);
            } else {
                double v2 = one(a, x, w.e[a], minval, stop ? v : 1e20);
                if (v2 <= minval)
                    return minval;
                v = min(v, v2);
            }
        }
        return v;
    }
    vector<Cut> best;
    void save(Cut c) {
        double score = c.val / (1 + c.word.length() * .06);
        int i = 0;
        for (; i < (int)best.size(); ++i) {
            auto &q = best[i];
            auto z = c.pt - q.pt;
            if (q.val / (1 + q.word.length() * .06) < score)
                break;
            if (z.x * z.x + z.y * z.y + z.x * z.y < .0025)
                return;
        }
        if (i >= 10)
            return;
        best.insert(best.begin() + i, c);
        for (int j = i + 1; j < (int)best.size();) {
            auto z = c.pt - best[j].pt;
            if (z.x * z.x + z.y * z.y + z.x * z.y < .0025)
                best.erase(best.begin() + j);
            else
                j++;
        }
        if (best.size() > 10)
            best.pop_back();
    }
    void grid(int n, double edge, int fast = 1) {
        for (int i = 0; i <= n; ++i)
            for (int j = 0; i + j <= n; ++j) {
                P p = {(i + edge) / (n + edge * 3), (j + edge) / (n + edge * 3)};
                Word w{};
                double v = eval(p, w, 1e-9, fast);
                if (v > 1e-9)
                    save({v, p, w});
            }
    }
    void improve(int top = 4) {
        vector<Cut> old = best;
        int i = 0;
        for (auto b : old) {
            if (i++ >= top)
                break;
            P q = b.pt;
            double val = b.val;
            Word w{};
            double d = .05;
            for (int j = 0; j < 12; ++j) {
                bool moved = false;
                for (P t : {P{d, 0}, P{0, d}, P{-d, d}, P{-d, 0}, P{0, -d}, P{d, -d}}) {
                    double u = eval(q + t, w, val, 0);
                    if (u > val + 1e-10) {
                        moved = true;
                        val = u;
                        q = q + t;
                        save({u, q, w});
                    }
                }
                if (!moved)
                    d *= .5;
            }
        }
    }
};
} // namespace core
