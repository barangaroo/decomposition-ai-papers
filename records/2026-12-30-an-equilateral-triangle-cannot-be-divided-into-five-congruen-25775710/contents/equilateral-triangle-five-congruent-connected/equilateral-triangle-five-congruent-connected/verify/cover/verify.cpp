#define EXACT
#include "vertices.hpp"
#include <chrono>
#include <fstream>
#include <sstream>
#include <string>
#include <tuple>
using namespace std;
using namespace tri;
// Dyadic lower endpoints. Pad for the entire coefficient interval
// and for rounding the parameter vertex.
struct Score {
    i64 x, y;
    array<i64, 7> a;
    i128 pad = 0;
    explicit Score(const V &v) {
        x = v[0].l;
        y = v[1].l;
        for (int i = 0; i < N; i++) {
            pad += i128(v[i].h - v[i].l) * M;
            if (i >= 2) {
                a[i - 2] = v[i].l;
                pad += abs(v[i].l);
            }
        }
    }
    i128 constant(const Snap &s) const {
        i128 k = 0;
        for (int j = 0; j < 7; ++j)
            k += i128(a[j]) * s[j];
        return k;
    }
};
i128 mag(i128 x) {
    return x < 0 ? -x : x;
}
struct Check {
    Score c, d[3];
    explicit Check(const Jet &j) : c(j.v), d{Score(j.d[0]), Score(j.d[1]), Score(j.d[2])} {
        c.pad += i128(j.rem.h) * M;
        for (auto &e : d)
            c.pad += e.pad;
    }
    bool fixed(const Snap &s) const {
        i128 k = c.constant(s) - c.pad;
        if (k <= 0)
            return false;
        for (auto &u : d)
            k -= mag(u.constant(s));
        return k > 0;
    }
};
struct At {
    const Check *p;
    i128 z[4];
    void fill(const Check &a, const Snap &s) {
        p = &a;
        z[0] = a.c.constant(s) - a.c.pad;
        for (int k = 1; k <= 3; k++)
            z[k] = a.d[k - 1].constant(s);
    }
    bool strict(i64 x, i64 y) const {
        i128 val = z[0] + i128(p->c.x) * x + i128(p->c.y) * y;
        for (int i = 0; i < 3; ++i)
            val -= mag(z[i + 1] + i128(p->d[i].x) * x + i128(p->d[i].y) * y);
        return val > 0;
    }
};
// Floating point only proposes coordinates. Every accepted point
// passes all the strict integer inequalities, including the three sides.
struct PointTest {
    static constexpr double eps = .000000022;
    struct Line {
        double x, y, c;
        double eval(double a, double b) const { return x * a + y * b + c; }
    };
    Line l[256];
    int n;
    double a = .33333333, b = .33333333;
    bool adjust(Line f) {
        if (n == 256)
            return false;
        double r = -(f.c) / (f.x * f.x + f.y * f.y), x = f.x * r, y = f.y * r;
        double lo = -100, hi = 100;
        for (int i = 0; i < n; ++i) {
            auto &u = l[i];
            double val = u.eval(x, y), d = f.x * u.y - f.y * u.x;
            if (abs(d) < 1e-12) {
                if (val < -1e-11)
                    return false;
                continue;
            }
            if (d > 0) {
                if (val + d * lo < 0)
                    lo = -val / d;
            } else if (val + d * hi < 0)
                hi = -val / d;
        }
        if (lo > hi + 1e-10)
            return false;
        l[n++] = f;
        double m = (lo + hi) * .5;
        a = x - f.y * m;
        b = y + f.x * m;
        return true;
    }
    bool find(const vector<At> &f, double e) {
        n = 3;
        l[0] = {1, 0, -e};
        l[1] = {0, 1, -e};
        l[2] = {-1, -1, 1 - e};
        if (a < e || b < e || a + b > 1 - e)
            a = b = 1. / 3.;
        for (size_t i = 3; i < f.size();) {
            auto &row = f[i];
            auto &r = *row.p;
            Line u{double(r.c.x) / UNIT, double(r.c.y) / UNIT, double(row.z[0]) / UNIT / M - e};
            for (int j = 0; j < 3; j++) {
                auto &t = r.d[j];
                double x = double(t.x) / UNIT, y = double(t.y) / UNIT,
                       z = double(row.z[j + 1]) / UNIT / M;
                double s = z + a * x + b * y > 0 ? 1. : -1.;
                u.x -= x * s;
                u.y -= y * s;
                u.c -= z * s;
            }
            if (u.eval(a, b) >= -1e-11) {
                ++i;
                continue;
            }
            if (!adjust(u))
                return false;
            i = 3;
        }
        if (!(a >= 0 && a <= 1 && b >= 0 && b <= 1))
            return false;
        i64 x = llround(a * M), y = llround(b * M);
        for (auto &row : f)
            if (!row.strict(x, y))
                return false;
        return true;
    }
    bool all(const vector<Check> &rows, const Poly &a) {
        vector<At> f(rows.size());
        for (auto &v : a.v) {
            for (size_t i = 0; i < rows.size(); i++)
                f[i].fill(rows[i], v.s);
            if (!find(f, eps) && !find(f, 1.1e-9))
                return false;
        }
        return true;
    }
};
struct Replay {
    istream &in;
    int type = 0, dim;
    int roots = 0;
    long long leaves = 0, vertices = 0, nodes = 0, fix = 0, scope = 0, angles = 0;
    int high = 0;
    explicit Replay(istream &s) : in(s) {}
    int get(int lo, int hi) {
        int t;
        in >> t;
        assert(in && t >= lo && t <= hi);
        return t;
    }
    string token() {
        string s;
        in >> s;
        assert(in && !s.empty());
        return s;
    }
    Plane plane() {
        Plane p{};
        for (int i = 0; i <= dim; i++)
            p[i] = get(-CAP, CAP);
        return p;
    }
    Jet constraint(const Geo &g, const string &w) {
        assert(w.size() == 3);
        int i = w[1] - '0';
        assert(0 <= i && i < 3);
        if (w[0] == 'A') {
            assert(i == 0 || (type && i == 2));
            return g.exclusion(Pos{i ? C : Zero}, i, w[2] - 'a');
        }
        assert(w[0] == 'D');
        int t = w[2] - '0';
        assert(i < t && t >= (type ? 2 : 3) && t < 5 && g.cfg.parity(i) == g.cfg.parity(t));
        int k = get(1, 166666);
        auto r = rat(k, 1000000);
        auto u = r - rat(1733, 1000) * (g.h[t - 2] + (i == 2 ? g.h[0] : Scalar(0)));
        auto m = g.rel[t][i].m;
        assert(u.l > 0);
        for (i128 x : {m.a.l - UNIT, m.a.h - UNIT})
            for (i128 y : {m.c.l, m.c.h})
                assert(i128(u.l) * u.l > x * x + x * y + y * y);
        auto z = g.image(t, i, Pos{i == 0 ? Zero : i == 1 ? B : C});
        return g.jet(z, xy.tri()[i] - I * (rat(9143, 10000) + rat(k, 2000000)));
    }
    bool check(const Geo &g, const Poly &a, const string &w) {
        if (w == "E")
            return a.empty();
        vector<Jet> rows;
        if (w == "B") {
            assert(!type && g.cfg.parity(3) == g.cfg.parity(4));
            Mat z = g.rel[4][3].m;
            auto r = (g.h[1] + g.h[2]) * rat(1733, 1000);
            assert((z.a + z.d + r * Scalar(2)).h < 0);
            return (z.c * z.c * Scalar(3) - r * r * Scalar(4)).l > 0;
        }
        if (w == "L") {
            assert(type == 2);
            int cap = g.cfg.c[1].idx == 23 && g.cfg.c[2].idx == 60 ? 7000 : 13500;
            rows.push_back(g.corner(cap));
        } else if (w[0] == 'G') {
            assert(type == 2 && w.size() == 4);
            int i = w[1] - '0', j = w[2] - '0', s = w[3] - '0';
            assert(i >= 0 && j > i && j >= 2 && j <= 4 && 0 <= s && s < 3);
            assert(g.cfg.parity(i) == g.cfg.parity(j));
            int k = get(1, 39000), t = get(1, 500);
            auto rad = (g.h[j - 2] + (i < 2 ? Scalar(0) : g.h[i - 2])) * rat(1733, 1000);
            auto cap = rat(k, 1000000) - rad;
            auto m = g.rel[j][i].m;
            assert(cap.l > 0);
            for (i128 x : {m.a.l - UNIT, m.a.h - UNIT})
                for (i128 y : {m.c.l, m.c.h})
                    assert(i128(cap.l) * cap.l > x * x + x * y + y * y);
            auto a = g.cs[i].tri(), b = g.cs[j].tri();
            auto top = rat(980000 - 24 * k - 5 * t * t, 20000000);
            int h = (s + 1) % 3;
            for (int sign : {-1, 1}) {
                rows.push_back(Jet{I * top - (a[s] - b[s]) * sign});
                rows.push_back(Jet{I * rat(t, 1000) - a[s] - (a[h] - b[h]) * sign});
            }
        } else if (w == "F") {
            int t = get(0, 5), j = get(0, 4), k = get(0, 125), n = get(0, 299);
            rows = g.extra(t, j, k, n);
        } else if (w[0] == 'Y') {
            assert(w.size() == 3);
            int i = w[1] - '0', j = w[2] - '0';
            assert(i >= 0 && j > i && j < 5 && j >= (type ? 2 : 3) &&
                   g.cfg.parity(i) == g.cfg.parity(j));
            int k = get(1, 500000);
            auto width = (g.h[j - 2] + (i >= 2 ? g.h[i - 2] : Scalar(0))) * rat(1733, 1000);
            auto cap = rat(k, 1000000) - width;
            auto m = g.rel[j][i].m;
            assert(cap.l > 0);
            for (i128 x : {m.a.l - UNIT, m.a.h - UNIT})
                for (i128 y : {m.c.l, m.c.h})
                    assert(i128(cap.l) * cap.l > x * x + x * y + y * y);
            auto z = g.image(j, i, Pos{O});
            for (auto u : xy.tri())
                for (int s : {-1, 1})
                    rows.push_back(g.jet(z, (u - I * rat(1, 3)) * Scalar(s) +
                                                I * rat(510000 - k, 6000000)));
        } else if (w == "C")
            rows.push_back(Jet{g.moment(get(0, 14))});
        else if (w == "V") {
            array<int, 6> y;
            for (auto &j : y)
                j = get(0, 1000000);
            rows.push_back(Jet{g.variance(y)});
        } else
            rows = g.word(w);
        assert(!rows.empty());
        if (w[0] != 'W') {
            fix++;
            for (auto &f : rows) {
                Check z(f);
                assert(z.c.x == 0 && z.c.y == 0);
                for (auto &r : z.d)
                    assert(r.x == 0 && r.y == 0);
                for (auto &v : a.v)
                    if (!z.fixed(v.s))
                        return false;
            }
            return true;
        }
        vector<Check> data;
        data.reserve(rows.size());
        for (auto &f : rows)
            data.emplace_back(f);
        return PointTest{}.all(data, a);
    }
    // H descends into both closed half-spaces. S keeps both angular halves.
    // A, D and Q discard a side only after proving it impossible.
    void tree(const Geo &g, Poly a) {
        for (;;) {
            high = max(high, a.n);
            auto w = token();
            if (w[0] == 'Z') {
                assert(w.size() == 2 && type == 0 && !g.cfg.mode &&
                       g.cfg.parity(3) != g.cfg.parity(4));
                int j = w[1] - '0';
                assert(j >= 0 && j < 3);
                Config c = g.cfg;
                for (int mode : {1, 2 + 2 * j, 3 + 2 * j}) {
                    c.mode = mode;
                    tree(Geo(c), a);
                }
                return;
            }
            if (w == "J") {
                assert(type == 3);
                a.cut({-1, 0, 10});
                a.cut({29, -100});
                a.cut({29, 0, -50});
                a.cut({-21, 100, 50});
                continue;
            }
            if (w == "H") {
                nodes++;
                auto h = plane();
                Poly other;
                a.cut(h, &other);
                tree(g, move(other));
                continue;
            }
            if (w[0] == 'S') {
                angles++;
                assert(w.size() == 2);
                int i = w[1] - '0';
                assert(i >= !type && i < 3);
                auto c = g.cfg;
                c.c[i].path *= 2;
                tree(Geo(c), a);
                ++c.c[i].path;
                tree(Geo(c), move(a));
                return;
            }
            if (w[0] == 'A' || w[0] == 'D' || w[0] == 'Q') {
                scope++;
                if (w[0] == 'Q')
                    assert(w.size() == 2);
                Jet z = w[0] == 'Q' ? g.orient(w[1] - '0') : constraint(g, w);
                auto h = plane();
                for (int i = 0; i <= dim; i++)
                    z.v[i + 2] = z.v[i + 2] + rat(h[i], 8192);
                Check p(z);
                for (auto &b : a.v)
                    assert(p.fixed(b.s));
                a.cut(h);
                continue;
            }
            leaves++;
            vertices += a.v.size();
            if (!check(g, a, w)) {
                cerr << "failure at root " << roots << " leaf " << leaves << " rule " << w
                     << endl;
                throw runtime_error("unproved leaf");
            }
            return;
        }
    }
    void run(Config c) {
        ++roots;
        assert(token() == "P");
        type = c.type;
        assert(get(0, 3) == type);
        for (int i = !type; i < 3; ++i) {
            assert(get(0, Cell::count - 1) == c.c[i].idx);
            assert(get(1, 65535) == c.c[i].path);
        }
        dim = c.vars();
        Poly p(dim);
        p.restrict_centers(type);
        tree(Geo(c), move(p));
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
    assert(label == "cyclic" || label == "swap" || label == "turn");
    int t = label == "cyclic" ? 0 : label == "swap" ? 3 : 2;
    Replay r(cin);
    auto run = [&](int a, int b, int c) {
        assert((!t && a == 0) || (t && (0 <= a && a < 6 || 36 <= a && a < 42)));
        assert(b >= 0 && b <= c && c < 72);
        r.run(Config{t, {{a, 1}, {b, 1}, {c, 1}}});
    };
    if (argc == 5)
        run(stoi(argv[2]), stoi(argv[3]), stoi(argv[4]));
    else {
        for (int j = 0; j < (t ? 12 : 1); j++) {
            if (group != -1 && group != (j < 6 ? j : j + 30))
                continue;
            for (int b = 0; b < 72; b++)
                for (int c = b; c < 72; c++)
                    run(j < 6 ? j : j + 30, b, c);
        }
        assert(r.roots == (t && group == -1 ? 31536 : 2628));
    }
    string tail;
    cin >> ws;
    assert(cin.eof() && !cin.bad());
    cout << (argc == 5   ? "single"
             : argc == 3 ? "group"
                         : "full")
         << " " << label << " roots " << r.roots << " leaves " << r.leaves << " vertex_tests "
         << r.vertices << " cuts " << r.nodes << " restrictions " << r.scope << " angle_splits "
         << r.angles << endl;
}
