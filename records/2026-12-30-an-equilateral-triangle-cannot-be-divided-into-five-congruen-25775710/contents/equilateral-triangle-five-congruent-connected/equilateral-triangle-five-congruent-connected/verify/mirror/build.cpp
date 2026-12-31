
#include "cone.hpp"
#include "finder.hpp"
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <tuple>
using namespace tiling;
using namespace std;
using Mean = array<double, 5>;
struct Stats {
    int calls = 0, limit = 1200, sym = 0, miss = 0, over = 0, depth = 0, probes = 0;
};
double eval(Form f, Mean m) {
    double r = 0;
    for (int i = 0; i < 5; ++i)
        r += f.a[i].mid() * m[i];
    return r;
}
Mean mean(const Poly &p) {
    Mean m{};
    for (auto &v : p.v)
        for (int i = 0; i < 5; ++i)
            m[i] += double(v.x[i]) / v.x[0];
    for (auto &x : m)
        x /= p.v.size();
    return m;
}
double avg(const Big &a, Mean m) {
    double z = 0;
    for (int i = 0; i < 5; ++i)
        z += double(a[i]) * m[i];
    return z;
}
double norm(const Big &a) {
    double z = 0;
    for (int i = 0; i < 5; ++i)
        z += double(a[i]) * double(a[i]);
    return sqrt(z);
}
void print_rule(ostream &os, const Rule &w) {
    if (w.sym >= 0) {
        os << "M" << w.sym << w.i;
        for (int j : {1 - w.sym, 3, 4})
            os << char('a' + w.tests[j].k);
    } else {
        os << "W";
        for (auto a : w.tests) {
            if (a.h < 0) {
                os << char('a' + a.k);
                continue;
            }
            os << "X" << a.h << a.k << a.s;
            for (int j = 0; j < 5; ++j)
                if (j != a.s)
                    os << char('a' + a.dig[j]);
        }
    }
    os << '\n';
}
Small cut_plane(const Big &f) {
    double scale = (MAXNORM - 10) / norm(f);
    Small a;
    for (int i = 0; i < 5; ++i)
        a[i] = int(floor(double(f[i]) * scale));
    --a[0];
    return a;
}
struct Branch {
    Small cut;
    Poly outside;
};
struct Attempt {
    Rule w;
    double score = 1e100;
    vector<Branch> parts;
};
struct Search {
    Geometry geom;
    Stats st;
    ostream &out;
    vector<pair<Rule, vector<array<Form, 11>>>> marks;
    Mean bad;
    int verbose = 0;
    Search(Cell a, Cell b, ostream &os) : geom(a, b), out(os) {
        for (int s : {0, 1})
            for (int i : {1 - s, 3, 4}) {
                Rule w;
                w.sym = s;
                w.i = i;
                vector<array<Form, 11>> group;
                for (int j : {1 - s, 3, 4}) {
                    array<Form, 11> h;
                    for (int k = 0; k < 11; k++)
                        h[k] = geom.mark(s, i, j, k);
                    group.push_back(h);
                }
                marks.emplace_back(w, group);
            }
    }
    // A cut is only a proposal. The exact tree checker tests the
    // leaf inequalities afresh on every vertex, including equality.
    bool plan(const Rule &w, const Poly &a, Mean m, double val, Attempt &best) {
        auto con = geom.rows(w);
        vector<Big> fs;
        auto consider = [&](const Big &f) {
            double u = avg(f, m);
            if (u <= 1e-14)
                return false;
            for (auto &t : a.v)
                if (dot(f, t.x) <= 0) {
                    fs.push_back(f);
                    break;
                }
            return true;
        };
        if (!circuits(con, consider))
            return false;
        if (fs.empty()) {
            best = {w, -1, {}};
            return true;
        }
        Poly b = a;
        vector<Branch> v;
        double cost = 0;
        while (true) {
            int pick = -1;
            double top = 0;
            for (int j = 0; j < int(fs.size()); ++j) {
                double sc = 0, mu = avg(fs[j], m);
                for (auto &t : b.v) {
                    i128 x = dot(fs[j], t.x);
                    if (x <= 0)
                        sc += .02 + double(-x) / t.x[0] / mu;
                }
                if (sc == 0) {
                    fs[j] = fs.back();
                    fs.pop_back();
                    j--;
                    continue;
                }
                if (sc > top) {
                    top = sc;
                    pick = j;
                }
            }
            if (pick == -1)
                break;
            if (b.n >= 122)
                return false;
            auto h = cut_plane(fs[pick]);
            bool pos = false, neg = false;
            for (auto &a : b.v) {
                auto u = dot(h, a.x);
                if (u > 0)
                    pos = true;
                if (u < 0)
                    neg = true;
            }
            if (!pos || !neg)
                return false;
            auto [yes, no] = b.split(h);
            for (auto &t : yes.v)
                if (dot(fs[pick], t.x) <= 0)
                    return false;
            fs[pick] = fs.back();
            fs.pop_back();
            double ratio = 0;
            for (auto &t : b.v)
                ratio += dot(h, t.x) < 0;
            cost += .56 + ratio / b.v.size() + .1 * log1p(top);
            if (cost - .01 * val >= best.score)
                return false;
            b = std::move(yes);
            v.push_back({h, std::move(no)});
        }
        cost -= .01 * val;
        if (cost < best.score)
            best = {w, cost, std::move(v)};
        return true;
    }
    void try_marks(const Poly &a, Mean m, Attempt &best) {
        for (auto &[w, group] : marks) {
            double value = 1e9;
            for (int k = 0; k < 3; ++k) {
                auto &t = group[k];
                double d = 0;
                for (int b = 0; b < 11; ++b) {
                    double x = eval(t[b], m);
                    if (x > d) {
                        d = x;
                        w.tests[k == 0 ? 1 - w.sym : k + 2].k = b;
                    }
                }
                value = min(value, d);
                if (value <= 1e-5)
                    break;
            }
            if (value <= 1e-5)
                continue;
            plan(w, a, m, value, best);
            if (best.score < 0)
                return;
        }
    }
    void probe(const Poly &a, Mean m, Attempt &best) {
        ++st.probes;
        core::G g[5];
        core::L hh[55];
        int k = 0;
        for (int i = 0; i < 5; ++i) {
            auto &f = geom.g[i];
            g[i] = {{f.m.a.mid(), f.m.b.mid(), eval(f.t.x, m)},
                    {f.m.c.mid(), f.m.d.mid(), eval(f.t.y, m)}};
            for (auto &h : geom.H[i])
                hh[k++] = {h.a[5].mid(), h.a[6].mid(), eval(h, m)};
        }
        core::Find obj(g, hh, 11, 0);
        obj.dy3 = geom.err[3].mid();
        obj.dy4 = geom.err[4].mid();
        auto search = [&](int grid, int depth) {
            obj.best.clear();
            obj.depth = depth;
            obj.grid(grid, .23);
            obj.grid(grid, .025);
            if (obj.best.empty())
                return;
            if (obj.best[0].val < .006 || grid > 10)
                obj.improve(3);
            int used = 0;
            for (auto &c : obj.best) {
                auto t = c.word;
                Rule w;
                for (int j = 0; j < 5; ++j) {
                    auto b = t.e[j];
                    auto &q = w.tests[j];
                    q.h = b.h;
                    q.k = b.k;
                    if (q.h >= 0) {
                        q.s = b.s;
                        for (int i = 0; i < 5; ++i)
                            q.dig[i] = b.ind[i];
                    }
                }
                if (plan(w, a, m, c.val, best))
                    ++used;
                if (best.score < 0 || used >= 3)
                    break;
            }
        };
        search(8, 0);
        if (best.score > 2.5)
            search(8, 1);
        if (best.score > 1e50)
            search(23, 1);
    }
    bool visit(const Poly &a) {
        Mean m = mean(a);
        bad = m;
        if (++st.calls > st.limit || a.n > 121)
            return false;
        st.depth = max(st.depth, a.n);
        Attempt best;
        try_marks(a, m, best);
        if (best.score > 1e50)
            probe(a, m, best);
        if (verbose) {
            cerr << st.calls << " " << a.n << " " << a.v.size() << " " << best.score << " ";
            if (best.score < 1e50)
                print_rule(cerr, best.w);
            else
                cerr << endl;
        }
        if (best.score > 1e50)
            return false;
        if (best.w.sym >= 0)
            st.sym++;
        else if (any_of(best.w.tests.begin(), best.w.tests.end(),
                        [](auto &t) { return t.h >= 0; }))
            st.over++;
        else
            st.miss++;
        for (auto &b : best.parts) {
            out << "H";
            for (auto x : b.cut)
                out << " " << x;
            out << '\n';
            if (!visit(b.outside))
                return false;
        }
        print_rule(out, best.w);
        return true;
    }
};
int types = 0, nodes = 0, biggest = 0, maxdepth = 0, sp = 0;
long long tot = 0;
int bins = 0, cap = 900, tracing = 0;
bool rec(Cell a, Cell b, ostream &out, int d = 0) {
    ostringstream path;
    Search search(a, b, path);
    search.st.limit = cap;
    search.verbose = tracing;
    bool ok = search.visit(Poly::base());
    auto t = search.st;
    tot += t.calls;
    if (ok) {
        nodes += t.calls;
        biggest = max(biggest, t.calls);
        maxdepth = max(maxdepth, t.depth);
        bins++;
        out << "P " << a.index << " " << a.path << " " << b.index << " " << b.path << "\n"
            << path.str();
        return true;
    }
    if (d >= 10) {
        cerr << "cannot split " << a.index << ":" << a.path << " " << b.index << ":" << b.path
             << " " << t.calls;
        for (auto z : search.bad)
            cerr << " " << z;
        cerr << endl;
        return false;
    }
    bool cut_a = a.radius() >= b.radius();
    ++sp;
    out << (cut_a ? "L\n" : "R\n");
    for (int i : {0, 1}) {
        auto aa = a, bb = b;
        if (cut_a)
            aa.path = 2 * aa.path + i;
        else
            bb.path = 2 * bb.path + i;
        if (!rec(aa, bb, out, d + 1))
            return false;
    }
    return true;
}
int main(int argc, char **argv) {
    auto tic = chrono::steady_clock::now();
    int first = argc > 1 ? atoi(argv[1]) : 0, last = argc > 2 ? atoi(argv[2]) : 120;
    if (argc > 3)
        cap = atoi(argv[3]);
    if (argc > 4)
        tracing = atoi(argv[4]);
    for (int i = first; i < last; ++i)
        for (int j = i; j < 120; ++j) {
            Cell a{i, 1}, b{j, 1};
            if (pair(i, j) > pair(min(a.mirror(), b.mirror()), max(a.mirror(), b.mirror())))
                continue;
            types++;
            if (!rec(a, b, cout))
                return 2;
            if (types % 250 == 0)
                cerr << types << " cells, " << bins << " boxes, " << nodes << " nodes, " << tot
                     << " trials\n";
        }
    cerr << "roots " << types << " boxes " << bins << " splits " << sp << " leaves " << nodes
         << " max " << biggest << " depth " << maxdepth << " trials " << tot << " ms "
         << chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tic)
                .count()
         << endl;
}
