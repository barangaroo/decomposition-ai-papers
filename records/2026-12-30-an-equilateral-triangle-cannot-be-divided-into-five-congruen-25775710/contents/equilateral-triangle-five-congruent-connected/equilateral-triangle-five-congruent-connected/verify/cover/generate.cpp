#include "polytope.hpp"
#include "extend.hpp"
#include <cassert>
#include <chrono>
#include <fstream>
#include <map>
#include <memory>
#include <iomanip>
#include <sstream>
#include <tuple>
using namespace std;
using namespace tri;
using namespace core;
// Options for reproducing saved successful search trees. The verifiers
// never read these flags, floating coordinates, budgets, or search plans.
bool extra_pair = false, tight_half = false, deep_grid = false, use_powers = false;
bool mean_test = false, narrow = false, fast_test = false;

using Clock = chrono::steady_clock;
double seconds(Clock::time_point p) {
    return chrono::duration<double>(Clock::now() - p).count();
}
void printplane(ostream &os, Plane p, int d) {
    for (int i = 0; i <= d; i++)
        os << ' ' << p[i];
    os << '\n';
}
void printv(ostream &os, V x) {
    for (int i = 2; i < N; i++)
        os << " " << setprecision(10) << x[i];
}
void configout(ostream &os, Config cfg) {
    os << cfg.type;
    for (int i = !cfg.type; i < 3; ++i)
        os << " " << cfg.c[i].idx << " " << cfg.c[i].path;
}
struct Stats {
    int calls = 0, miss = 0, over = 0, mark = 0, quad = 0, deep = 0, depth = 0, nodes = 0,
        cap = 0;
    long long verts = 0;
};
struct Band {
    double x = 0, y = 0, r = 0;
};
V secant(const Poly &a, V f, Band b = {}) {
    if (f.norm() < 1e-14 && abs(f[0]) + abs(f[1]) < 1e-14)
        return {};
    auto [lo, hi] = a.range(f);
    double d = f[0] * b.x + f[1] * b.y, g = (abs(f[0]) + abs(f[1])) * b.r;
    lo += d - g;
    hi += d + g;
    if (lo >= 0)
        return f;
    if (hi <= 0)
        return -f;
    return f * ((hi + lo) / (hi - lo)) - I * (2 * hi * lo / (hi - lo));
}
V minorant(const Poly &a, const Jet &f, Band b = {}) {
    V v = f.v - I * f.rem;
    for (auto &d : f.d)
        v = v - secant(a, d, b);
    return v;
}
struct Group {
    string prefix;
    vector<vector<Jet>> cells;
};
struct Plan {
    double score = 1e100;
    string rule;
    vector<V> fs;
};
struct Search;
struct Manager {
    Config root;
    ostream &out;
    int verbose = 0, hist = 0, trials = 0, limit = 9000, cap = 13;
    map<array<int, 3>, unique_ptr<Search>> cache;
    Config failed;
    V bad;
    string why;
    Stats stat;
    Manager(Config c, ostream &o) : root(c), out(o) {}
    Search &fetch(Config c);
    bool divide(Config cfg, Poly &a, const V &m);
    bool solve();
};
struct Search {
    Manager *manager = nullptr;
    Config cfg;
    Geo geom;
    ostream &out;
    int verbose = 0, limit = 900;
    Stats st;
    vector<Group> groups;
    vector<pair<string, vector<Jet>>> near;
    bool band = false;
    void moments() {
        if (narrow) {
            assert(cfg.type == 2 && cfg.c[0].idx == 36);
            int cap = cfg.c[1].idx == 23 && cfg.c[2].idx == 60 ? 7000 : 13500;
            int seen = 3;
            for (int i = 2; i <= 4; i++) {
                auto [c, r] = geom.approx(i);
                if ((i == 2 && c != 3) || r >= cap / 1e6 - 1e-9 || (seen & (1 << c)))
                    return;
                seen |= 1 << c;
            }
            near.emplace_back("L", vector<Jet>{geom.corner(cap, 180)});
            return;
        }
        if (!cfg.mode)
            return;
        auto store = [&](int t, int j = 0, int k = 0, int arg = 0) {
            string u = "F " + to_string(t) + " " + to_string(j) + " " + to_string(k) + " " +
                       to_string(arg);
            near.emplace_back(u, geom.extra(t, j, k, arg));
        };
        if (cfg.mode >= 2)
            store(0);
        if (cfg.mode == 1)
            for (int j : {3, 4})
                for (int k = 0; k < 6; k++)
                    store(1, j, k);
        for (int k : {66, 67, 68, 69, 70, 72, 74, 76, 80, 85, 90, 100, 110, 120}) {
            double s = 1 - .003 * k, ss = s * s;
            double u = 2.5 * (ss * ss / 12 - .068 * pow(ss - .4, 2));
            int arg = floor(sqrt((1. / 12 - u) * 5. / 3) * 1000);
            for (int j = 0; j < 3; j++)
                store(2, j, k, arg);
        }
        if (cfg.mode == 1 && cfg.parity(3) == 1)
            for (int j = 0; j < 3; j++) {
                auto u = geom.rel[3][j].m;
                double d = sqrt(max(0., 2 - u.a - u.d)) + geom.h[1] * 1.733 + .000002;
                if (d < .05) {
                    int t = d < .015 ? 3 : d < .03 ? 4 : 5;
                    store(t, j, 6);
                    if (t < 5)
                        for (int k = 0; k < 6; k++)
                            store(t, j, k);
                }
            }
    }
    void pairs() {
        for (int t = cfg.type ? 2 : 3; t < 5; t++)
            for (int j = 0; j < t; j++)
                if (cfg.parity(j) == cfg.parity(t)) {
                    Mat g = geom.rel[t][j].m;
                    double r = 1.733 * (geom.h[t - 2] + (j >= 2 ? geom.h[j - 2] : 0));
                    if (!cfg.type && t == 4 && j == 3 && (g.a + g.d) * .5 + r < -.00001 &&
                        abs(g.c) * .866 - r > .00001)
                        band = true;
                    double k = sqrt(max(0., 2 - g.a - g.d)) + r;
                    int m = int(ceil(k * 1000000)) + 2;
                    if (m >= 500000)
                        continue;
                    if (mean_test && cfg.type == 2 && m < 39000) {
                        auto a = geom.cs[j].tri(), b = geom.cs[t].tri();
                        for (int s = 0; s < 3; s++)
                            for (auto arg : {340, 365, 390, 415, 300, 250}) {
                                double top = .049 - 1.2 * m / 1000000. - arg * arg / 4000000.;
                                if (top < .0005)
                                    continue;
                                V u = a[s] - b[s], v = a[(s + 1) % 3] - b[(s + 1) % 3];
                                vector<Jet> rows;
                                for (int h : {-1, 1}) {
                                    rows.push_back({I * top - u * h});
                                    rows.push_back({I * (arg * .001) - a[s] - v * h});
                                }
                                near.emplace_back("G" + to_string(j) + to_string(t) +
                                                      to_string(s) + " " + to_string(m) + " " +
                                                      to_string(arg),
                                                  move(rows));
                            }
                    }
                    double lower = .085 - m / 6000000.;
                    if (lower < .0002)
                        continue;
                    vector<Jet> v;
                    auto z = geom.image(t, j, Pos{O});
                    for (auto w : xy.tri())
                        for (int h : {-1, 1})
                            v.push_back(geom.jet(z, (w - I * (1. / 3)) * h + I * lower));
                    near.emplace_back("Y" + to_string(j) + to_string(t) + " " + to_string(m),
                                      move(v));
                }
    }

    vector<Jet> ex[5], dirs[3];
    V bad;
    double width = 0;
    string reason;
    Search(Config c, ostream &s) : cfg(c), geom(c), out(s) {
        if (extra_pair)
            pairs();
        moments();
        width = *max_element(geom.h, geom.h + 3) * 1.733;
        for (int i = 0; i < 5; ++i)
            for (int k = 0; k < cfg.tests(); ++k)
                ex[i].push_back(geom.exclusion(Pos{xy}, i, k));
        for (int w : {0, 2})
            if (!w || cfg.type)
                for (int k = 0; k < cfg.tests(); ++k)
                    dirs[w].push_back(geom.exclusion(Pos{w ? C : Zero}, w, k));
        for (int w : {0, 2})
            if (!w || cfg.type)
                for (int s = 0; s < cfg.nsyms(); ++s)
                    for (int t = 0; t < 5; ++t)
                        if (cfg.mask(s) & (1 << t)) {
                            auto y = geom.symm(geom.image(t, w, Pos{w ? C : Zero}), s);
                            Group g;
                            g.prefix = "T" + to_string(w) + "M" + to_string(s) + to_string(t);
                            for (int j = 0; j < 5; ++j)
                                if ((1 << j) & cfg.target(s)) {
                                    vector<Jet> part;
                                    for (int k = 0; k < cfg.tests(); ++k)
                                        part.push_back(geom.exclusion(y, j, k));
                                    g.cells.push_back(move(part));
                                }
                            groups.push_back(move(g));
                        }
    }
    void constraints(Poly &a) {
        if (cfg.mode)
            for (int k = 0; k < 6 + (cfg.mode >= 2); k++) {
                if (a.empty())
                    break;
                V f = minorant(a, geom.orient(k));
                if (a.range(f).second < .0002)
                    continue;
                Plane h{};
                for (int j = 0; j < 7; ++j)
                    h[j] = -int(floor(f[j + 2] * 8192 + 1e-9));
                ++h[0];
                if (a.cut(h)) {
                    out << "Q" << k;
                    printplane(out, h, a.dim);
                }
            }

        auto lift = [&](Jet g, int w, const string &label) {
            V f = g.v - I * g.rem;
            int id = w ? 7 : 3;
            auto z = geom.cs[w];
            for (auto &d : g.d) {
                double ma = abs(d[2]);
                f = f - I * ma - z.x * (abs(d[2] + d[id]) - ma) -
                    z.y * (abs(d[2] + d[id + 1]) - ma);
            }
            if (a.empty() || a.range(f).second < .0002)
                return;
            Plane h{};
            for (int j = 0; j < 7; ++j)
                h[j] = -int(floor(f[j + 2] * 8192 + 1e-9));
            ++h[0];
            if (a.cut(h)) {
                out << label;
                printplane(out, h, a.dim);
            }
        };
        for (int w = 0; w < 3; ++w)
            for (int t = cfg.type ? 2 : 3; t < 5; ++t) {
                if (t <= w || cfg.parity(w) != cfg.parity(t))
                    continue;
                auto g = geom.rel[t][w].m;
                double r = sqrt(max(0., 2 - g.a - g.d)) +
                           1.733 * ((w == 2 ? geom.h[0] : 0) + geom.h[t - 2]);
                int k = int(ceil(1000000 * r)) + 1;
                if (k > 166666)
                    continue;
                auto p = geom.image(t, w, Pos{w == 0 ? Zero : w == 1 ? B : C});
                auto row = geom.jet(p, xy.tri()[w] - I * (1 - .0857 + .5 * k / 1e6));
                // When w=1 the derivative depends on m through its permutation at B.
                lift(row, w == 2 && cfg.type ? 2 : 0,
                     "D" + to_string(w) + to_string(t) + " " + to_string(k));
            }
        for (int w : {0, 2})
            if (!w || cfg.type)
                for (int k = 0; k < cfg.tests(); k++) {
                    if (geom.test[k].first == w)
                        continue;
                    auto g = geom.exclusion(Pos{w ? C : Zero}, w, k);
                    lift(g, w, "A" + to_string(w) + char('a' + k));
                }
    }
    Poly init() {
        Poly a;
        a.init(cfg.vars());
        if (cfg.type == 3) {
            a.cut({9, -20, -10, 0, 0, 0, 0});
            if (tight_half) {
                out << "J\n";
                a.cut({-1, 0, 10});
                a.cut({29, -100});
                a.cut({29, 0, -50});
                a.cut({-21, 100, 50});
            }
        }
        for (auto &f : geom.cs[4].tri()) {
            Plane t{};
            for (int k = 0; k < 7; k++)
                t[k] = int(round(60 * f[k + 2]));
            t[0] -= 3;
            a.cut(t);
        }
        constraints(a);
        return a;
    }
    void marks(const Poly &a, const V &m, Plan &plan) {
        if (band) {
            plan = {0, "B", {}};
            return;
        }
        double best = (narrow ? .00015 : .0006);
        array<int, 6> z{};
        for (int i = 0; i < 6; i++)
            z[i] = int(round(m[i + 3] * 1000000));
        V var = geom.variance(z);
        if (var(m) > best * var.norm()) {
            best = var(m) / var.norm();
            string w = "V";
            for (auto i : z)
                w += " " + to_string(i);
            plan = {0, w, {var * (1. / var.norm())}};
        }
        for (int j = 0; j < 15; j++) {
            V f = geom.moment(j);
            double r = f(m);
            if (r > best) {
                best = r;
                plan = {0, "C " + to_string(j), {f}};
            }
        }
        for (int w : {0, 2})
            if (!w || cfg.type)
                for (int j = 0; j < cfg.tests(); ++j) {
                    if (dirs[w][j].low(m) <= best)
                        continue;
                    V v = minorant(a, dirs[w][j]);
                    if (v(m) > best && v(m) > (narrow ? .000034 : .00015) * v.norm()) {
                        best = v(m);
                        plan = {0, "T" + to_string(w) + char('a' + j), {v * (1. / v.norm())}};
                    }
                }
        for (auto &[label, checks] : near) {
            double val = 1;
            vector<V> fs;
            for (auto &row : checks) {
                if (row.low(m) <= best) {
                    val = -1;
                    break;
                }
                auto f = minorant(a, row);
                if (f(m) <= max(best, (narrow ? .000034 : .00012) * f.norm())) {
                    val = -1;
                    break;
                }
                val = min(val, f(m));
                if (a.range(f).first < 1e-7)
                    fs.push_back(f * (1. / f.norm()));
            }
            if (val > best) {
                best = val;
                plan = {0, label, move(fs)};
                if (plan.fs.empty())
                    return;
            }
        }
        for (auto &g : groups) {
            double val = 1;
            string str = g.prefix;
            vector<V> fs;
            for (auto &cell : g.cells) {
                double d = best;
                V pick;
                int idx = -1;
                for (int i = 0; i < int(cell.size()); ++i) {
                    auto &f = cell[i];
                    if (f.low(m) <= d)
                        continue;
                    V v = minorant(a, f);
                    if (v(m) > d && v(m) > (narrow ? .000034 : .00015) * v.norm()) {
                        pick = v;
                        d = v(m);
                        idx = i;
                    }
                }
                if (idx < 0) {
                    val = -1;
                    break;
                }
                val = min(val, d);
                str += char('a' + idx);
                if (a.range(pick).first < 1e-7)
                    fs.push_back(pick * (1. / pick.norm()));
            }
            if (val > best) {
                best = val;
                plan = {0, str, move(fs)};
                if (plan.fs.empty())
                    return;
            }
        }
    }
    bool project(const vector<V> &lines, const Poly &a, const V &m, Plan &best,
                 const string &code, double value) {
        int n = lines.size();
        double det[80][80];
        if (n > 80)
            return false;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                det[i][j] = lines[i][0] * lines[j][1] - lines[i][1] * lines[j][0];
        vector<V> fs;
        auto emit = [&](V f) {
            double len = f.norm();
            if (len < 1e-14)
                return false;
            f = f * (1. / len);
            f[0] = f[1] = 0;
            if (f(m) < (narrow ? .000034 : .00012))
                return false;
            for (auto &b : a.v)
                if (f(b.x) < 1e-7) {
                    fs.push_back(f);
                    break;
                }
            return true;
        };
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                auto &x = lines[i];
                auto &y = lines[j];
                auto d = det[i][j];
                if (abs(d) < 1e-11) {
                    if (x[0] * y[0] + x[1] * y[1] < 0 && !emit(x + y))
                        return false;
                    continue;
                }
                for (int k = j + 1; k < n; ++k) {
                    double p = det[j][k], q = det[k][i];
                    if (p * d > 1e-15 && q * d > 1e-15 &&
                        !emit(x * abs(p) + y * abs(q) + lines[k] * abs(d)))
                        return false;
                }
            }
        double score = 0;
        for (auto &f : fs) {
            double neg = 0;
            for (auto &b : a.v)
                neg = max(neg, -f(b.x) + 1e-7);
            score = max(score, neg / f(m));
        }
        score = score * (.42 + .026 * log1p(fs.size())) - .002 * value;
        if (fs.empty())
            score = -10;
        if (score < best.score)
            best = {score, code, move(fs)};
        return true;
    }
    bool planpoint(const Poly &a, const V &m, Plan &best, const string &code, P x, double val) {
        vector<Jet> fs = geom.word(code);
        vector<V> con;
        double rmax = 1;
        for (auto &f : fs) {
            double z = f.low(m, x.x, x.y);
            if (z < (narrow ? .0000005 : .000003))
                return false;
        }
        for (double r : {narrow ? .09 : .16, .012, .001, .00012}) {
            if (r == .00012 && !narrow)
                break;
            Band b{x.x, x.y, r};
            con.clear();
            for (auto &f : fs) {
                V v = minorant(a, f, b);
                if (v.val(m, x.x, x.y) < (narrow ? .0000005 : .000003))
                    break;
                con.push_back(v);
            }
            if (con.size() == fs.size()) {
                con.push_back(X - I * (x.x - r));
                con.push_back(I * (x.x + r) - X);
                con.push_back(Y - I * (x.y - r));
                con.push_back(I * (x.y + r) - Y);
                for (auto &h : con) {
                    double k = sqrt(h[0] * h[0] + h[1] * h[1] - h[0] * h[1]);
                    if (k < .1)
                        return false;
                    h = h * (1. / k);
                }
                return project(con, a, m, best, code, val);
            }
        }
        return false;
    }
    void fallback(const Poly &a, const V &m, Plan &best, const Find &obj) {
        Extra r(obj, cfg);
        for (int d : {1, 2}) {
            if (d == 2 && width > .016)
                return;
            r.budget = d == 1 ? 300 : 2500;
            for (int i : {0, 2})
                if (!i || cfg.type) {
                    string w = "T" + to_string(i);
                    if (r.exclude(i ? P{0, 1} : P{0, 0}, i, width * .32, d, w)) {
                        vector<V> fs;
                        bool ok = true;
                        for (auto &j : geom.word(w)) {
                            auto v = minorant(a, j);
                            if (v(m) <= max(1e-6, (narrow ? .000034 : .00018) * v.norm())) {
                                ok = false;
                                break;
                            }
                            if (a.range(v).first < 1e-7)
                                fs.push_back(v * (1. / v.norm()));
                        }
                        if (ok) {
                            best = {0, w, move(fs)};
                            return;
                        }
                    }
                }
            int count = 0;
            for (int grid : {6, 11, 21, 43}) {
                if (fast_test && ((grid == 43 && width > .005) || (grid == 21 && width > .012)))
                    break;
                if (grid > 12 && d == 1)
                    break;
                r.budget =
                    deep_grid ? (grid == 43 ? 80000 : 50000) : (grid == 43 ? 7000 : 4000);
                for (int i = 0; i <= grid && r.budget > 0; i++)
                    for (int j = 0; i + j <= grid && r.budget > 0; ++j) {
                        double e = grid < 20 ? .22 : .36;
                        P x{(i + e) / (grid + 3 * e), (j + e) / (grid + 3 * e)};
                        string w = r.at(x, d, min(x.mint() * .7, max(.001, width * .43)));
                        if (w.empty() || w.size() > 70)
                            continue;
                        if (planpoint(a, m, best, w, x, .01)) {
                            st.deep++;
                            if (++count == 2 || best.score < 0)
                                return;
                        }
                    }
                if (count > 0)
                    return;
            }
        }
    }
    Plane compact(const Poly &a, V f, const V &m) {
        // Optimize the rounding for the present polytope. The plane only selects a split.
        Plane h = safe(f);
        if (f(m) > .000145)
            return h;
        double s = 65000 / f.norm(), gap = 1e30;
        for (int i = 0; i < 13; i++, s *= .974) {
            Plane p{};
            for (int j = 1; j <= a.dim; j++)
                p[j] = int(round(f[j + 2] * s));
            auto [lo, hi] = a.range(f * s - expand(p));
            p[0] = int(floor(lo - 2e-7 * s));
            if ((hi - p[0]) / s < gap) {
                gap = (hi - p[0]) / s;
                h = p;
            }
        }
        return h;
    }
    bool adaptive(const Poly &a, const V &m, Plan &best, Find &obj) {
        Extra r(obj, cfg);
        double range = .0;
        for (int i = 2; i < 5; i++) {
            auto [c, b] = geom.approx(i);
            auto y = obj.g[i](P{0, 0});
            range = max({range, b, c % 3 == 0 ? y.x + y.y : c % 3 == 1 ? 1 - y.x : 1 - y.y});
        }
        if (range > .31 || (!near.empty() && near[0].first == "L" && range > .061))
            return false;
        auto try_tip = [&](int i, int d, double tol) {
            string w = "T" + to_string(i);
            r.budget = 300;
            if (!r.exclude(i ? P{0, 1} : P{0, 0}, i, tol, d, w))
                return false;
            vector<V> fs;
            for (auto &j : geom.word(w)) {
                auto v = minorant(a, j);
                if (v(m) <= max(2.e-7, .000019 * v.norm()))
                    return false;
                if (a.range(v).first < 1.e-7)
                    fs.push_back(v * (1. / v.norm()));
            }
            best = {0, w, move(fs)};
            return true;
        };
        for (int i : {0, 2})
            if (try_tip(i, 1, width * .37))
                return true;
        if (width > .39 * range)
            return true;
        auto p = [&](int h, double x, double y) {
            return h == 0 ? P{x, y} : h == 1 ? P{1 - x - y, x} : P{y, 1 - x - y};
        };
        auto tr = [&](P v, int d, double eps) {
            if (v.mint() <= eps)
                return false;
            string w = r.at(v, d, eps);
            if (w.empty() || w.size() > 70)
                return false;
            if (planpoint(a, m, best, w, v, .01)) {
                st.deep++;
                return true;
            }
            return false;
        };
        int got = 0;
        // Get candidate breakpoints by following the six incident rays of the parent.
        double cuts[3][2][10]{};
        int n[3][2]{};
        for (int h = 0; h < 3; h++) {
            P x = p(h, 0, 0);
            for (int l : {0, 1}) {
                auto &b = cuts[h][l];
                auto &u = n[h][l];
                b[u++] = 0;
                P y = p(h, 1 - l, l);
                for (auto &s : obj.h) {
                    double low = 0;
                    for (int k = 0; k < s.n; k++) {
                        double w = s.b[k](x);
                        if (w >= 0)
                            continue;
                        double d = s.b[k](y) - w;
                        if (d > .5)
                            low = max(low, -w / d);
                    }
                    if (low > width * .3)
                        b[u++] = low;
                }
                sort(b, b + u);
                int k = 1;
                for (int j = 1; j < u; j++)
                    if (b[j] > b[k - 1] + max(.0001, width * .2))
                        b[k++] = b[j];
                u = k;
                b[u] = b[u - 1] + min(.14, range * .73);
            }
        }
        for (int h = 0; h < 3; h++) {
            r.budget = 500;
            for (int j = 0; j < n[h][0]; j++)
                for (int k = 0; k < n[h][1]; k++) {
                    auto &b = cuts[h];
                    P x = p(h, (b[0][j] + b[0][j + 1]) * .5, (b[1][k] + b[1][k + 1]) * .5);
                    if (tr(x, 1, width * .5))
                        if (++got == 2 || best.score < 0)
                            return true;
                }
        }
        if (got)
            return true;
        if (width > .11 * range)
            return true;
        for (int i : {0, 2})
            if (try_tip(i, 2, width * .22))
                return true;
        auto test = [&](int grid, double sc, int d) {
            for (int h = 0; h < 3; h++) {
                r.budget = d == 2 ? 450 : 300;
                for (int j = 0; j < grid; j++)
                    for (int k = 0; k < grid; k++) {
                        if (r.budget < 0)
                            return false;
                        if (tr(p(h, (j + .35) * sc, (k + .35) * sc), d, width * .35))
                            return true;
                    }
            }
            return false;
        };
        if (test(6, range * .22, 1))
            return true;
        if (width > .052 * range)
            return true;
        if (test(7, range * .083, 1))
            return true;
        if (test(7, range * .18, 2))
            return true;
        return width > .016 * range;
    }

    void probe(const Poly &a, const V &m, Plan &best) {
        G maps[5];
        L hh[65];
        int ix = 0;
        for (int i = 0; i < 5; ++i) {
            Mat u = geom.o[i].m;
            auto t = geom.cs[i] - u * center;
            maps[i] = {{u.a, u.b, t.x(m)}, {u.c, u.d, t.y(m)}};
            for (auto &f : ex[i])
                hh[ix++] = {-f.v[0], -f.v[1], -f.v(m)};
        }
        Find obj(maps, hh, cfg.tests(), 0);
        for (int i = 2; i < 5; ++i)
            obj.dyj[i] = geom.h[i - 2] * 1.733;
        if (use_powers)
            for (int h = 0; h < 5; ++h)
                for (int k = 0; k < 5; ++k)
                    if (h != k && cfg.parity(h) == cfg.parity(k)) {
                        auto g = geom.rel[h][k].m;
                        double r = sqrt(max(0., 2 - g.a - g.d)) + obj.dyj[h] + obj.dyj[k];
                        if (r < .166655)
                            obj.steps[h][k] = 5;
                    }
        auto attempt = [&](int grid, int dep, int count, double edgebias) {
            obj.best.clear();
            obj.depth = dep;
            obj.dy = edgebias;
            obj.grid(grid, .25);
            obj.grid(grid, .016);
            if (obj.best.empty())
                return;
            if (obj.best[0].val < width * .91 || grid > 10)
                obj.improve(min(3, count));
            int used = 0;
            for (auto &b : obj.best) {
                string w = "W";
                for (auto j : b.word.e) {
                    if (j.h < 0)
                        w += char('a' + j.k);
                    else {
                        w += (j.pow > 1 ? "P" + to_string(j.pow) : "X") + to_string(j.h) +
                             to_string(j.k) + to_string(j.s);
                        for (int i = 0; i < 5; ++i)
                            if (i != j.s)
                                w += char('a' + j.ind[i]);
                    }
                }
                if (planpoint(a, m, best, w, b.pt, b.val))
                    used++;
                if (used >= count || best.score < -1)
                    break;
            }
        };
        if (narrow && adaptive(a, m, best, obj))
            return;
        attempt(7, 0, 3, 0);
        if (best.score > 20)
            attempt(8, 1, 4, .39);
        if (best.score > 1e50)
            attempt(13, 1, 4, .15);
        if (best.score > 1e50 && width < .014)
            attempt(22, 1, 3, 0);
        if (best.score > 1e50 && width < (fast_test ? .021 : .049))
            fallback(a, m, best, obj);
    }
    bool visit(Poly a) {
        if (a.empty()) {
            out << "E\n";
            return true;
        }
        V m = a.mean();
        bad = m;
        if (manager && ++manager->trials > manager->limit) {
            manager->why = "nodes";
            manager->failed = cfg;
            manager->bad = m;
            return false;
        }
        if (++st.calls > limit && !manager) {
            reason = "limit";
            return false;
        }
        st.cap = max(st.cap, int(a.v.size()));
        st.verts += a.v.size();
        st.depth = max(st.depth, a.n);
        Plan plan;
        marks(a, m, plan);
        if (plan.rule.empty())
            probe(a, m, plan);
        if (verbose > 1) {
            cerr << st.calls << " " << a.n << " " << a.v.size() << " " << plan.rule;
            printv(cerr, m);
            cerr << "\n";
        }
        if (plan.rule.empty()) {
            if (manager)
                return manager->divide(cfg, a, m);
            reason = "witness";
            return false;
        }
        if (plan.rule[0] == 'T')
            st.mark++;
        if (plan.rule[0] == 'W') {
            if (plan.rule.size() > 6)
                st.over++;
            else
                st.miss++;
        }
        if (plan.rule[0] == 'V' || plan.rule[0] == 'C')
            st.quad++;
        auto &fs = plan.fs;
        for (;;) {
            int pick = -1;
            double best = 0;
            for (int i = 0; i < (int)fs.size(); ++i) {
                auto &f = fs[i];
                double sum = 0;
                for (auto &b : a.v) {
                    double r = f(b.x);
                    if (r < 1e-7)
                        sum += max(0., -r) + 1e-6;
                }
                if (sum == 0) {
                    fs[i] = fs.back();
                    fs.pop_back();
                    i--;
                    continue;
                }
                double score = sum / (1e-7 + f(m));
                if (score > best) {
                    best = score;
                    pick = i;
                }
            }
            if (pick < 0)
                break;
            V f = fs[pick];
            fs[pick] = fs.back();
            fs.pop_back();
            Plane h = narrow ? compact(a, f, m) : safe(f);
            if (expand(h)(m) < .01) {
                reason = "weak";
                return false;
            }
            Poly other;
            bool used = a.cut(h, &other);
            if (!used || a.empty() || other.empty()) {
                reason = "split";
                return false;
            }
            out << "H";
            printplane(out, h, a.dim);
            st.nodes++;
            if (!visit(move(other)))
                return false;
        }
        out << plan.rule << "\n";
        return true;
    }
    bool solve() {
        out << "P ";
        configout(out, cfg);
        out << '\n';
        try {
            return visit(init());
        } catch (runtime_error &e) {
            reason = e.what();
            return false;
        }
    }
};
Search &Manager::fetch(Config cfg) {
    array<int, 3> key{cfg.c[0].path, cfg.c[1].path, cfg.c[2].path};
    auto &p = cache[key];
    if (!p) {
        p = make_unique<Search>(cfg, out);
        p->manager = this;
        p->verbose = verbose;
    }
    return *p;
}
bool Manager::divide(Config cfg, Poly &a, const V &m) {
    auto &base = fetch(cfg);
    double maxh = -1;
    int sel = 0, d = 0;
    for (int i = !root.type; i < 3; i++) {
        double width = base.geom.h[i] * (i == 0 ? 1.22 : 1.);
        if (width > maxh)
            maxh = width, sel = i;
        d += int(bit_width(unsigned(cfg.c[i].path)) - 1);
    }
    hist = max(hist, d);
    if (d >= cap || cfg.c[sel].path >= 32768) {
        why = "witness";
        failed = cfg;
        bad = m;
        return false;
    }
    out << "S" << sel << '\n';
    for (int j = 0; j <= 1; j++) {
        Config c = cfg;
        c.c[sel].path = cfg.c[sel].path * 2 + j;
        auto &next = fetch(c);
        Poly b = a;
        next.constraints(b);
        if (!next.visit(move(b)))
            return false;
        if (cache.size() > 750)
            cache.erase({c.c[0].path, c.c[1].path, c.c[2].path});
    }
    return true;
}
bool Manager::solve() {
    failed = root;
    bool ok = fetch(root).solve();
    for (auto &[k, v] : cache) {
        auto t = v->st;
        stat.calls += t.calls;
        stat.nodes += t.nodes;
        stat.verts += t.verts;
        stat.depth = max(stat.depth, t.depth);
        stat.mark += t.mark;
        stat.miss += t.miss;
        stat.over += t.over;
        stat.quad += t.quad;
        stat.deep += t.deep;
        if (!ok && why.empty() && !v->reason.empty()) {
            why = v->reason;
            failed = v->cfg;
            bad = v->bad;
        }
    }
    return ok;
}

// A plan specifies the outer subdivisions and the successful restart points.
// All translation cuts, local words and internal angular subdivisions are generated here.
void expand_plan(istream &in, Config c, ostream &out) {
    char token;
    in >> token;
    assert(in);
    if (token == '.') {
        ostringstream txt;
        Manager m(c, txt);
        m.limit = 2000000;
        m.cap = 60;
        bool ok = m.solve();
        if (!ok) {
            cerr << "regeneration failed: " << m.why << " ";
            configout(cerr, c);
            cerr << endl;
            throw runtime_error("unsolved search box");
        }
        auto t = txt.view();
        out << t.substr(t.find('\n') + 1);
    } else if (token >= '0' && token <= '2') {
        int k = token - '0';
        assert(k >= !c.type && c.c[k].path < 32768);
        out << "S" << k << '\n';
        c.c[k].path *= 2;
        expand_plan(in, c, out);
        ++c.c[k].path;
        expand_plan(in, c, out);
    } else {
        assert(token >= 'A' && token <= 'C' && !c.type && !c.mode);
        int k = token - 'A';
        out << "Z" << k << '\n';
        for (int m : {1, 2 * k + 2, 2 * k + 3}) {
            c.mode = m;
            expand_plan(in, c, out);
        }
    }
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int t, a, b, c, flags;
    while (cin >> t >> a >> b >> c >> flags) {
        Config cfg{t, {{a, 1}, {b, 1}, {c, 1}}};
        extra_pair = flags & 1;
        tight_half = flags & 2;
        deep_grid = flags & 4;
        use_powers = flags & 8;
        mean_test = flags & 16;
        narrow = flags & 32;
        fast_test = flags & 64;
        cout << "P ";
        configout(cout, cfg);
        cout << '\n';
        expand_plan(cin, cfg, cout);
        assert(cout);
    }
    assert(cin.eof());
    cout.flush();
    assert(cout);
}
