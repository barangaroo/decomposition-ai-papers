// Supplemental check of the discarded closed half of every one-sided cut.
// This reuses the first vertex enumerator and the arc endpoints.
// The other terminal rules for point words and the small-angle argument need separate checks.
#define EXACT
#include "../cover/vertices.hpp"
#define INTERVAL_TEST_ONLY
#include "arcs.cpp"
#include <boost/multiprecision/integer.hpp>
#include <utility>
namespace {
using Big = boost::multiprecision::checked_int256_t;
using Wide = boost::multiprecision::checked_int512_t;
using tri::Plane;
using tri::Poly;

struct Coord {
    Z x, y;
    Coord operator-(Coord v) const { return {x - v.x, y - v.y}; }
    Z bary(int j, Z d) const { return j == 0 ? d - x - y : j == 1 ? x : y; }
};
// Common denominator is three times the input denominator.
struct Centroids {
    Z d, u;
    Coord c[5], o;
    Centroids(int f, const tri::Point &v) {
        u = v[0];
        d = 3 * u;
        o = {u, u};
        c[0] = {3 * v[1], 3 * v[2]};
        c[1] = {d - c[0].x - c[0].y, f == 3 ? c[0].y : c[0].x};
        c[2] = f ? Coord{3 * v[5], 3 * v[6]} : Coord{c[0].y, c[1].x};
        c[3] = {3 * v[3], 3 * v[4]};
        c[4] = Coord{5 * u, 5 * u} - c[0] - c[1] - c[2] - c[3];
    }
    Coord tip(int i) const { return {(i == 1) * d, (i == 2) * d}; }
    Z offset(int i, int j) const { return c[i].bary(j, d) - u; }
    void inside(Coord t, int k) const {
        // Euclidean distance is strictly below k/1000.
        assert(k > 0 && k < 300);
        Big x = Big(t.x) * 1000, y = Big(t.y) * 1000, r = Big(d) * k;
        assert(x * x + x * y + y * y < r * r);
    }
};

// Direction of a rotation expressed in the oblique basis. Rotations between two
// variable angles fill an arc of length less than pi, even before subdivision.
struct Unit {
    Z a, b, d;
};
struct Interval {
    Unit ends[2];
    bool swapxy;
    Interval(const Box &q, int i, int j) {
        assert(i != j);
        swapxy = q[i].flip() != q[j].flip();
        for (int r : {0, 1}) {
            Direction v = q[j].v[r], w = q[i].v[swapxy ? r : 1 - r];
            if (!swapxy) {
                w.a += w.b;
                w.b = -w.b;
            }
            ends[r] = {Z(v.a) * w.a - Z(v.b) * w.b, Z(v.a) * w.b + Z(v.b) * (w.a + w.b),
                       Z(v.d) * w.d};
        }
    }
};
struct Coeff {
    int a = 0, b = 0, c = 0;
    void add(int index, int weight) {
        if (index == 0) {
            a -= weight;
            b -= weight;
            c += weight;
        } else if (index == 1)
            a += weight;
        else {
            assert(index == 2);
            b += weight;
        }
    }
    static Coeff bary(int index, int weight) {
        Coeff r;
        r.add(index, weight);
        return r;
    }
};
I critical = 0;
struct Wave {
    Z A, B, C;
    const Interval &r;
    // A + B*a + C*b, where a+b*exp(i*pi/3) runs over the arc.
    Wave(const Interval &arc, Coord z, Coord center, Z d, Coeff row, Z base = 0) : r(arc) {
        if (r.swapxy)
            swap(z.x, z.y);
        A = base + row.c * d + row.a * center.x + row.b * center.y;
        B = row.a * z.x + row.b * z.y;
        C = row.b * z.x + (row.b - row.a) * z.y;
    }
    Big eval(Unit v) const { return Big(A) * v.d + Big(B) * v.a + Big(C) * v.b; }
    Big slope(Unit v) const { return Big(C) * (2 * v.a + v.b) - Big(B) * (v.a + 2 * v.b); }
    bool trough() const {
        if (slope(r.ends[0]) >= 0 || slope(r.ends[1]) <= 0)
            return false;
        critical++;
        return true;
    }
    Big square3() const { return 4 * (Big(B) * B - Big(B) * C + Big(C) * C); }
    void positive() const {
        assert(eval(r.ends[0]) > 0 && eval(r.ends[1]) > 0);
        if (trough())
            assert(A > 0 && 3 * Big(A) * A > square3());
    }
    // Lower bound on the scaled minimum, only for tests with two independent angles.
    Wide lower() const {
        const Wide scale = Wide(1) << 40;
        if (trough()) {
            Wide t = Wide(square3()) * scale * scale;
            Wide k = boost::multiprecision::sqrt(Wide(t / 3)) + 1;
            assert(3 * k * k > t);
            return Wide(A) * scale - k;
        }
        auto end = [&](Unit v) -> Wide { return Wide(eval(v)) * scale / v.d - 1; };
        return min(end(r.ends[0]), end(r.ends[1]));
    }
};
I cutvertices = 0, extra = 0, one = 0, nochange = 0;
struct Phase {
    int f;
    Box q;
    int kind = 0, l = 0, sign = 0; // kind 1 glide, 2 reflection
};
struct Rule {
    const Phase &s;
    const int f;
    const Box &q;
    Rule(const Phase &a) : s(a), f(a.f), q(a.q) {}
    // Test only P<=0, including its boundary. No coefficient of P enters the scalar test.
    void reject(const Poly &del, string_view w, int k) const {
        cutvertices += del.v.size();
        if (del.v.empty())
            nochange++;
        one++;
        auto same = [&](auto test) {
            for (const auto &v : del.v)
                test(Centroids(f, v.x));
        };
        int i = w[1] - '0';
        if (w[0] == 'Q') {
            assert(!f && s.kind && i >= 0 && i < 7);
            if (i == 6) {
                assert(s.kind == 2);
                same([&](const Centroids &z) { assert(s.sign * z.offset(3, s.l) < 0); });
                return;
            }
            int l = i / 2, e = i % 2 ? -1 : 1;
            Interval r(q, 3, 4);
            same([&](const Centroids &z) {
                Z h = (s.kind == 1 ? 2 * z.offset(3, l) : 0) - z.u;
                Wave(r, z.o - z.c[3], z.c[4], z.d, Coeff::bary(l, e), h * e).positive();
            });
            return;
        }
        assert(i >= 0 && i <= 2);
        if (w[0] == 'D') {
            int j = w[2] - '0';
            assert(i < j && j < 5 && k >= 1 && k <= 166666);
            chord(q, i, j, k);
            Interval r(q, i, j);
            same([&](const Centroids &z) {
                Wave(r, z.tip(i) - z.c[i], z.c[j], z.d, Coeff::bary(i, 2000000),
                     -(1828600 + k) * z.d)
                    .positive();
            });
            return;
        }
        assert(w[0] == 'A' && (i == 0 || (f && i == 2)));
        int slot = w[2] - 'a';
        if (!f && slot == 9) {
            assert(s.kind == 2 && i == 0);
            Interval a(q, 0, 3), b(q, 0, 4);
            same([&](const Centroids &z) {
                Coord v = z.tip(0) - z.c[0];
                Wave x(a, v, z.c[3], z.d, Coeff::bary(s.l, -s.sign));
                Wave y(b, v, z.c[4], z.d, Coeff::bary(s.l, s.sign));
                assert(x.lower() + y.lower() > 0);
            });
            return;
        }
        int j = 0;
        Coeff row;
        if (slot == 12) {
            assert(f == 3);
            row = {2, 1, -1};
        } else {
            assert(slot >= 0 && slot < (f ? 12 : 9));
            if (slot >= 3)
                j = slot / 3 + (f ? 1 : 2);
            row = Coeff::bary(slot % 3, -1);
        }
        assert(i != j);
        Interval r(q, i, j);
        same([&](const Centroids &z) {
            Wave(r, z.tip(i) - z.c[i], z.c[j], z.d, row).positive();
        });
    }
    void cyclic(const Poly &cell, int t, int j, int k, int n) const {
        assert(f == 0 && 0 <= t && t <= 5);
        if (t == 0) {
            assert(s.kind == 2);
            for (auto &v : cell.v) {
                Centroids z(f, v.x);
                z.inside(z.c[3] - z.o, 43);
            }
        } else if (t == 1) {
            assert(s.kind == 1 && (j == 3 || j == 4) && 0 <= k && k < 6);
            Interval a(q, 0, 3), b(q, 0, 4);
            for (int l = 0; l < 3; ++l)
                for (int e : {-1, 1}) {
                    Coeff x = Coeff::bary(l, 100 * e), y = Coeff::bary(l, -100 * e);
                    int wt = (k % 2 ? -86 : 86);
                    (j == 3 ? x : y).add(k / 2, wt);
                    for (auto &v : cell.v) {
                        Centroids z(f, v.x);
                        Coord h = z.tip(0) - z.c[0];
                        Wave left(a, h, z.c[3], z.d, x, -wt * z.u), right(b, h, z.c[4], z.d, y);
                        assert(left.lower() + right.lower() > 0);
                    }
                }
        } else if (t == 2) {
            assert(j >= 0 && j <= 2 && k >= 60 && k <= 125 && n >= 1 && n < 300);
            Z x = 1000 - 3 * k;
            Z y = x * x - 400000;
            assert(10 * (5000000 - 36 * Z(n) * n) * 1000000 >
                   125 * x * x * x * x - 102 * y * y);
            Interval a(q, 0, 3), b(q, 0, 4);
            for (auto &v : cell.v) {
                Centroids z(f, v.x);
                z.inside(z.c[0] - z.o, n);
                for (int l : {0, 1, 2})
                    for (int h : {3, 4}) {
                        Wave(h == 3 ? a : b, z.tip(l) - z.c[0], z.c[h], z.d,
                             Coeff::bary(j, 1000), -k * z.d)
                            .positive();
                    }
            }
        } else {
            assert(s.kind == 1 && j >= 0 && j <= 2 && k >= 0 && k <= 6);
            int caps[] = {15, 30, 50}, upper[] = {120, 116, 115}, lower[] = {124, 121, 115};
            chord(q, j, 3, caps[t - 3], 1000);
            for (auto &v : cell.v) {
                Centroids z(f, v.x);
                z.inside(z.c[3] - z.o, 40);
                z.inside(z.c[3] - z.c[j], (k == 6 ? upper : lower)[t - 3]);
                if (k != 6)
                    assert((k % 2 ? -1000 : 1000) * z.offset(0, k / 2) > 104 * z.d);
            }
        }
    }
    void centered(const Poly &cell, int i, int j, int k) const {
        assert(i < j && i >= 0 && j <= 4 && k > 0 && k <= 500000);
        chord(q, i, j, k);
        Interval r(q, i, j);
        for (auto &v : cell.v) {
            Centroids z(f, v.x);
            for (int l : {0, 1, 2})
                for (int h : {-1, 1})
                    Wave(r, z.o - z.c[i], z.c[j], z.d, Coeff::bary(l, 6000000 * h),
                         (510000 - k) * z.d - 6000000 * h * z.u)
                        .positive();
        }
    }
    void projected(const Poly &cell, int i, int j, int l, int k, int t) const {
        assert(f == 2 && i >= 0 && i < j && j <= 4 && l >= 0 && l <= 2);
        assert(k > 0 && k <= 39000 && t > 0 && t <= 500);
        chord(q, i, j, k);
        for (auto &v : cell.v) {
            Centroids z(f, v.x);
            Z a = z.c[i].bary(l, z.d);
            Coord d = z.c[j] - z.c[i];
            Z x = d.bary(l, 0), y = d.bary((l + 1) % 3, 0);
            for (int e : {-1, 1}) {
                assert((a + e * y) * 1000 < t * z.d);
                assert(e * 40000000 * x < (1960000 - 48 * k - 10 * t * t) * z.d);
            }
        }
    }
    void moment(const Poly &cell, int m) const {
        assert(m >= 0 && m < 15);
        for (auto &v : cell.v) {
            Centroids z(f, v.x);
            assert(z.c[m / 3].bary(m % 3, z.d) * 500 > 351 * z.d);
        }
    }
    void tangent(const Poly &cell, tri::Point site) const {
        Centroids w(f, site);
        for (auto &v : cell.v) {
            Centroids z(f, v.x);
            Big value = 0;
            for (int j = 0; j < 5; j++) {
                auto a = w.c[j] - w.o, b = z.c[j] - z.o;
                // Twice the scalar product of a,b minus the squared norm of a.
                Big dot = Big(2 * a.x + a.y) * b.x + Big(a.x + 2 * a.y) * b.y;
                Big norm = a.x * a.x + a.x * a.y + a.y * a.y;
                value += dot * w.d - norm * z.d;
            }
            assert(4000 * value > 1393 * Big(w.d) * w.d * z.d);
        }
    }
};
struct Args {
    string_view word, rest;
    Args(string_view row) {
        size_t split = row.find(' ');
        word = row.substr(0, split);
        rest = split == string_view::npos ? string_view{} : row.substr(split);
    }
    int take() {
        assert(!rest.empty() && rest.front() == ' ');
        rest.remove_prefix(1);
        int n;
        auto p = from_chars(rest.data(), rest.data() + rest.size(), n);
        assert(p.ec == errc{});
        rest.remove_prefix(p.ptr - rest.data());
        return n;
    }
    Plane plane(int d) {
        Plane h{};
        for (int i = 0; i <= d; i++)
            h[i] = take();
        assert(rest.empty());
        return h;
    }
};
// Postpone an ordinary split until a descendant actually needs its vertices.
struct Pending {
    Poly cell;
    Pending *prior = nullptr, *negative = nullptr, *positive = nullptr;
    const Plane *cut = nullptr;
    Poly &get() {
        if (prior) {
            auto &original = prior->get();
            positive->cell = original;
            positive->cell.cut(*cut, &negative->cell);
            positive->prior = nullptr;
            negative->prior = nullptr;
        }
        return cell;
    }
};
void scan(const Phase &s, Pending &p) {
    auto f = s.f;
    for (;;) {
        auto row = line();
        char c = row[0];
        assert(c >= 'A' && c <= 'Z');
        ++tally[int(c)];
        if (c == 'W' || c == 'T' || c == 'L') {
            ++leaves;
            return;
        }
        Args in(row);
        string_view w = in.word;
        if (c == 'H') {
            auto h = in.plane(f ? 6 : 4);
            Pending a, b;
            for (auto u : {&a, &b}) {
                u->prior = &p;
                u->negative = &a;
                u->positive = &b;
                u->cut = &h;
            }
            scan(s, a);
            scan(s, b);
            return;
        }
        if (c == 'S') {
            int i = row[1] - '0' + 2;
            assert(row.size() == 2 && i >= (f ? 2 : 3) && i <= 4);
            auto t = s;
            for (int step : {0, 1}) {
                Pending v{p.get()};
                t.q[i] = Arc(s.q[i].id, 2 * s.q[i].node + step);
                scan(t, v);
            }
            return;
        }
        if (c == 'Z') {
            assert(!f && !s.kind && row.size() == 2 && row[1] >= '0' && row[1] <= '2');
            int l = row[1] - '0';
            for (int e : {0, 1, -1}) {
                Pending v{p.get()};
                scan(Phase{f, s.q, e ? 2 : 1, l, e}, v);
            }
            return;
        }
        if (c == 'J') {
            assert(f == 3 && row.size() == 1);
            Poly &z = p.get();
            for (Plane a :
                 {Plane{-1, 0, 10}, Plane{29, -100}, Plane{29, 0, -50}, Plane{-21, 100, 50}})
                z.cut(a);
            continue;
        }
        Rule rule(s);
        if (c == 'A' || c == 'D' || c == 'Q') {
            int k = c == 'D' ? in.take() : 0;
            assert(w.size() == (c == 'Q' ? 2 : 3));
            Plane h = in.plane(f ? 6 : 4);
            Poly other;
            p.get().cut(h, &other);
            rule.reject(other, w, k);
            continue;
        }
        ++leaves;
        const Poly &set = p.get();
        extra += set.v.size();
        if (c == 'E')
            assert(set.empty());
        else if (c == 'C')
            rule.moment(set, in.take());
        else if (c == 'V') {
            tri::Point site{1000000};
            for (int j = 1; j <= 6; j++) {
                site[j] = in.take();
                assert(site[j] >= 0 && site[j] <= site[0]);
            }
            rule.tangent(set, site);
        } else if (c == 'Y') {
            assert(w.size() == 3);
            rule.centered(set, w[1] - '0', w[2] - '0', in.take());
        } else if (c == 'G') {
            assert(w.size() == 4);
            int k = in.take(), t = in.take();
            rule.projected(set, w[1] - '0', w[2] - '0', w[3] - '0', k, t);
        } else if (c == 'F') {
            int t = in.take(), j = in.take(), k = in.take(), n = in.take();
            rule.cyclic(set, t, j, k, n);
        } else {
            assert(c == 'B');
            obtuse(s.q);
        }
        assert(in.rest.empty());
        return;
    }
}
void full(int f, int i, int j, int k) {
    Args in(line());
    assert(in.word == "P" && in.take() == f);
    if (f) {
        assert(in.take() == i && in.take() == 1);
    }
    assert(in.take() == j && in.take() == 1 && in.take() == k && in.take() == 1 &&
           in.rest.empty());
    Box q = {Arc(0), Arc(f == 3 ? 48 : 12), Arc(f ? i : 24), Arc(j), Arc(k)};
    for (int h = 0; h < (f ? 2 : 3); h++)
        q[h].v[1] = q[h].v[0];
    ++roots;
    Pending p{Poly(f ? 6 : 4)};
    p.get().restrict_centers(f);
    scan(Phase{f, q}, p);
}
} // namespace
int main(int argc, char **argv) {
    if (argc == 2) {
        int k = number(argv[1]);
        assert(k >= 19 && k <= 21);
        Box q{};
        Interval r(q, 0, 1);
        r.ends[0] = {8, -3, 7};
        r.ends[1] = {5, 3, 7};
        // k - 20 cos(theta) is positive at both ends for all three k.
        Wave trial(r, {1, 0}, {0, 0}, 1, {-20, -10, 0}, k);
        assert(trial.eval(r.ends[0]) > 0 && trial.eval(r.ends[1]) > 0);
        assert(trial.trough());
        trial.positive();
        assert(trial.lower() > 0);
        cout << "Interior minimum " << k - 20 << endl;
        return 0;
    }
    assert(argc == 3 || argc == 5);
    int f = number(argv[1]), a = number(argv[2]);
    assert(f == 0 || f == 2 || f == 3);
    if (argc == 5)
        full(f, a, number(argv[3]), number(argv[4]));
    else {
        for (int r = 0; r < 72; r++) {
            if (f == 0 ? r != 0 : f == 2 ? r != a : r % 36 >= 6)
                continue;
            for (int j = 0; j < 72; j++)
                for (int k = j; k < 72; k++)
                    full(f, r, j, k);
        }
        assert(roots == (f == 3 ? 31536 : 2628));
    }
    assert(fgetc(stdin) == EOF && feof(stdin) && !ferror(stdin));
    assert(one == tally['A'] + tally['D'] + tally['Q']);
    assert(leaves == roots + tally['H'] + tally['S'] + 2 * tally['Z']);
    cout << "roots " << roots << " leaves " << leaves << " discarded " << one << " empty "
         << nochange << " cap_vertices " << cutvertices << " other_vertices " << extra
         << " interior_minima " << critical;
    for (int c : string("HSZAJQDYGBLWTCEVF"))
        cout << " " << char(c) << " " << tally[c];
    cout << endl;
}
