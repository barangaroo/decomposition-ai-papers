// Independent replay. Use maximal minors for face incidence and propagate
// changes in all three barycentric coordinates, in the original frame.
#ifdef NDEBUG
#error This checker depends on assertions.
#endif
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using L = long long;
using Z = __int128_t;
using Tag = __uint128_t;
using Half = array<int, 9>;
using Vec = array<L, 9>;
constexpr L D = L(1) << 42, A = L(1) << 31;
int deepest = 0;
L leaves = 0, points = 0, branches = 0, empties = 0;
Z magnitude(Z a) {
    return a < 0 ? -a : a;
}
L up(Z a, Z d) {
    assert(a >= 0 && d > 0 && a / d < (Z(1) << 60));
    return L(a / d) + (a % d != 0);
}
int count(Tag u) {
    return popcount(uint64_t(u)) + popcount(uint64_t(u >> 64));
}
int first(Tag u) {
    assert(u);
    return uint64_t(u) ? countr_zero(uint64_t(u)) : 64 + countr_zero(uint64_t(u >> 64));
}
struct Face {
    Tag mark;
    array<Z, 9> x;
    Vec floor;
    void snap() {
        Z sum = 0;
        for (Z t : x) {
            assert(0 <= t && t < (Z(1) << 99));
            sum += t;
        }
        assert(sum > 0);
        for (int j = 0; j < 9; j++) {
            Z a = x[j] << 21;
            floor[j] = L(((a / sum) << 21) + (((a % sum) << 21) / sum));
        }
    }
    Z value(const Half &f) const {
        Z dot = 0;
        for (int i = 0; i < 9; i++)
            dot += x[i] * f[i];
        return dot;
    }
};
// Accumulate the exterior product of a maximal independent subsequence.
// Minors of order k have modulus at most 2^(14k).
struct Rank {
    Z small[512], large[512];
    int k = 0;
    Rank() { small[0] = 1; }
    bool append(const Half &h) {
        Z *in = k % 2 ? large : small, *out = k % 2 ? small : large;
        bool grows = false;
        unsigned w = (2U << k) - 1;
        while (w < 512) {
            Z s = 0;
            unsigned cols = w;
            int sign = 1;
            while (cols) {
                int j = countr_zero(cols);
                if (h[j])
                    s += in[w ^ (1U << j)] * (h[j] * sign);
                cols &= cols - 1;
                sign = -sign;
            }
            out[w] = s;
            grows |= s != 0;
            unsigned a = w & -w, b = w + a;
            w = b | ((b ^ w) >> (2 + countr_zero(a)));
        }
        if (grows)
            ++k;
        return grows;
    }
    Face finish(Tag mask) {
        assert(k == 8);
        Face p;
        p.mark = mask;
        for (int j = 0; j < 9; j++)
            p.x[j] = (j % 2 ? -1 : 1) * small[511 ^ (1 << j)];
        Z first_nonzero = 0, g = 0;
        bool large_det = false;
        for (Z t : p.x) {
            if (t && !first_nonzero)
                first_nonzero = t;
            large_det |= magnitude(t) >= (Z(1) << 99);
        }
        if (large_det) {
            for (Z t : p.x) {
                t = magnitude(t);
                while (t) {
                    Z z = g % t;
                    g = t;
                    t = z;
                }
            }
            assert(g > 0);
            for (Z &t : p.x)
                t /= g;
        }
        if (first_nonzero < 0)
            for (auto &u : p.x)
                u = -u;
        p.snap();
        return p;
    }
};
struct Region {
    vector<Face> v;
    vector<Half> h;
    void init() {
        for (int j = 0; j < 9; ++j) {
            Half t{};
            t[j] = 1;
            h.push_back(t);
            Face f{};
            f.mark = 511 ^ (1 << j);
            f.x[j] = 1;
            f.snap();
            v.push_back(f);
        }
    }
    void clip(Half row, Region *other = nullptr) {
        L s = 0;
        for (int c : row) {
            assert(-16384 <= c && c <= 16384);
            s += L(c) * c;
        }
        assert(s > 0 && s <= (1LL << 28) && h.size() < 128);
        Tag bit = Tag(1) << h.size();
        vector<Face> save;
        vector<int> a, b;
        for (int i = 0; i < int(v.size()); ++i) {
            auto &u = v[i];
            Z t = u.value(row);
            if (!t)
                u.mark |= bit;
            if (t >= 0)
                save.push_back(u);
            if (t <= 0 && other)
                other->v.push_back(u);
            if (t > 0)
                a.push_back(i);
            if (t < 0)
                b.push_back(i);
        }
        for (int i : a)
            for (int j : b) {
                Tag common = v[i].mark & v[j].mark;
                if (count(common) < 7)
                    continue;
                Rank rank;
                for (Tag q = common; q && rank.k < 7; q &= q - 1)
                    rank.append(h[first(q)]);
                if (rank.k != 7)
                    continue;
                assert(rank.append(row));
                Face u = rank.finish(common | bit);
                save.push_back(u);
                if (other)
                    other->v.push_back(u);
            }
        v.swap(save);
        h.push_back(row);
        if (other)
            other->h = h;
    }
};
using Triple = array<L, 3>;
L norm(const Triple &t) {
    return max({abs(t[0]), abs(t[1]), abs(t[2])});
}
Triple source(const Vec &a, int i) {
    if (i <= 1)
        return {};
    L x = a[3 * i - 6], y = a[3 * i - 5];
    return {-x - y, x, y};
}
L amount(const Vec &a, int i) {
    return i < 2 ? 0 : a[3 * i - 4];
}
struct Point {
    int h;
    Triple z;
    array<Triple, 3> gradient{};
    int slot[3];
    L error = 0;
};
struct Puzzle {
    int map[5][3] = {{0, 1, 2}, {1, 2, 0}, {0, 2, 1}}, inv[5][3], sign[5] = {0, 0, -1};
    int cap;
    L width[5]{};
    L diff[5][5]{};
    Vec a;
    Point step(const Point &p, int from, int to) const {
        if (from == to)
            return p;
        int h = inv[from][p.h];
        Point b{};
        b.h = map[to][h];
        Triple x = source(a, from), y = source(a, to), w{};
        L delta = sign[to] * amount(a, to) - sign[from] * amount(a, from);
        for (int k = 0; k < 3; ++k)
            w[k] = p.z[map[from][k]] - x[k];
        L r = max(diff[from][to], diff[to][from]);
        Z m = 0;
        for (int k = 0; k < 3; k++)
            m += Z(width[k + 2]) * norm(p.gradient[k]);
        b.error =
            p.error + up(m * r, Z(A) * A) +
            up(Z(r) * r * (1734 * norm(w) + (h == 0 ? 0 : 1000 * abs(delta))), 1000 * Z(A) * A);
        for (int k = 0; k < 3; k++) {
            int old = map[from][k], nw = map[to][k];
            b.slot[nw] = p.slot[old];
            // J times a barycentric displacement has components w[k-1]-w[k+1].
            L c = (k == h) - (k == 0);
            auto v = [h](int j) { return (j == h) - (j == 0); };
            L Jv = v((k + 2) % 3) - v((k + 1) % 3);
            b.z[nw] = w[k] + y[k] + delta * Jv;
            L Jw = w[(k + 2) % 3] - w[(k + 1) % 3];
            for (int j = 2; j <= 4; j++) {
                int mult = sign[j] * ((to == j) - (from == j));
                b.gradient[j - 2][nw] =
                    p.gradient[j - 2][old] + mult * (2 * Jw - 3 * delta * c);
            }
        }
        return b;
    }
    bool proposal = false;
    L low(const Point &p, int k, int s) const {
        if (proposal)
            return s * p.z[k];
        L g[3];
        int same = 0;
        Z loss = 0;
        for (int i = 0; i < 3; ++i) {
            g[i] = -s * p.gradient[i][k];
            same += (g[i] > 0);
            if (g[i] > 0)
                loss += Z(width[i + 2]) * g[i];
        }
        if (same && same < 3) {
            // One coefficient of the minority sign. Test both orders of splitting it.
            int mid = 0;
            while ((g[mid] > 0) != (same == 1))
                ++mid;
            auto estimate = [&](int j, int l) {
                L a = abs(g[mid]), b = abs(g[j]), c = abs(g[l]);
                L h = min(a, b), t = min(a - h, c);
                Z u = Z(h) * (same == 1 ? diff[mid + 2][j + 2] : diff[j + 2][mid + 2]);
                u += Z(t) * (same == 1 ? diff[mid + 2][l + 2] : diff[l + 2][mid + 2]);
                if (same == 1)
                    u += Z(a - h - t) * width[mid + 2];
                else
                    u += Z(b - h) * width[j + 2] + Z(c - t) * width[l + 2];
                return u;
            };
            int j = (mid + 1) % 3, l = (mid + 2) % 3;
            loss = min({loss, estimate(j, l), estimate(l, j)});
        }
        return s * p.z[k] - p.error - up(loss, 2 * A);
    }
    void base(Region &p) {
        for (int i : {4, 3, 1, 0})
            for (int k : {0, 2}) {
                Half f{};
                for (int j = 0; j < 9; j++) {
                    a.fill(0);
                    a[j] = 1;
                    Point z{};
                    z.h = 2;
                    Point x = step(z, 2, i);
                    int v = map[i][k];
                    L plus = (sign[i] == 1 ? 4 : 2) * (amount(a, i) + (j < 3));
                    f[j] = int(1000 * x.z[v] + (cap / 500) * plus / 2);
                }
                p.clip(f);
            }
    }
    void limit(const Region &p) {
        for (int i = 2; i <= 4; i++) {
            L t = 0;
            for (auto &v : p.v)
                t = max(t, amount(v.floor, i) + 1);
            width[i] = min(up(Z(cap) * A, 1000000), up(Z(143) * t * A, Z(1000) * D));
        }
        for (int i = 2; i < 5; ++i)
            for (int j = 0; j < 5; ++j) {
                L m = 0;
                for (auto &v : p.v)
                    m = max(m, amount(v.floor, i) - amount(v.floor, j) + 1);
                diff[i][j] = min(width[i], up(Z(143) * A * m, Z(1000) * D));
            }
    }
    string s;
    bool fixed;
    int j;
    L ok, lo[2], hi[2];
    int number() {
        assert(j < int(s.size()));
        int k = s[j++] - '0';
        assert(k >= 0 && k <= 4);
        return k;
    }
    void require(const Point &x) {
        for (int k = 0; k < 3; k++) {
            L t = low(x, k, 1);
            if (k == x.h) {
                ok = min(ok, 1000 * D / 143 + t);
                continue;
            }
            if (fixed)
                ok = min(ok, t);
            else {
                int i = x.slot[k];
                assert(i == 0 || i == 1);
                lo[i] = max(lo[i], -t);
            }
        }
    }
    void parse(const Point &p, int i, int depth) {
        assert(j < int(s.size()) && depth <= 2);
        char c = s[j++];
        if (c == 'M') {
            int r = number(), q = number();
            assert(r < 2 && q != r);
            auto y = step(p, i, q), x = y;
            x.h = (y.h + r + 1) % 3;
            for (int k = 0; k < 3; k++) {
                int u = (k + r + 1) % 3;
                x.z[u] = y.z[k];
                x.slot[u] = y.slot[k];
                for (int l = 0; l < 3; l++)
                    x.gradient[l][u] = y.gradient[l][k];
            }
            for (int h = 0; h < 5; h++)
                if (h != 1 - r)
                    parse(x, h, depth + 1);
        } else if (c == 'X') {
            int r = number(), q = number(), t = number();
            assert(r != q);
            auto x = step(step(p, i, r), q, t);
            require(x);
            for (int h = 0; h < 5; h++)
                if (h != t)
                    parse(x, h, depth + 1);
        } else {
            assert('a' <= c && c <= 'j');
            int q = (c - 'a') / 2, side = (p.h + 1 + (c - 'a') % 2) % 3;
            auto u = step(p, i, q);
            int k = map[q][inv[i][side]];
            L t = low(u, k, -1);
            if (fixed)
                ok = min(ok, t);
            else {
                int l = u.slot[k];
                assert(l == 0 || l == 1);
                hi[l] = min(hi[l], t);
            }
        }
    }
    bool at_vertex() {
        assert(s.size() >= 3);
        fixed = s[0] == 'T';
        assert(fixed || s[0] == 'W');
        int h = s[1] - '0';
        assert(h >= 0 && h <= 2 && (!fixed || h != 1));
        L y[2]{};
        // Vary the trial when the two one-dimensional midpoints are incompatible.
        // A proposal can never certify a leaf.
        for (int rep = 0; rep < 24; rep++) {
            proposal = !fixed && rep == 12;
            if (proposal)
                y[0] = y[1] = 0;
            L radius = rep < 4 || rep >= 12 ? 3 * D / 25 : rep < 8 ? D / 16 : D / 40;
            j = 2;
            Point x{};
            x.h = h;
            x.slot[h] = -1;
            for (int q = 0; q < 2; q++) {
                int k = (h + q + 1) % 3;
                x.z[k] = y[q];
                x.z[h] -= y[q];
                x.slot[k] = q;
                lo[q] = -y[q];
                hi[q] = 9 * D;
            }
            ok = 8 * D;
            if (!fixed)
                require(x);
            for (int i = 0; i < 5; i++)
                if (!fixed || i == h)
                    parse(x, i, 0);
            assert(j == s.size());
            if (fixed)
                return ok > 128;
            if (!proposal && min({-lo[0], -lo[1], hi[0], hi[1], ok}) > 128)
                return true;
            for (int q = 0; q < 2; q++) {
                y[q] += lo[q] + min((hi[q] - lo[q]) / 2, radius);
                if (abs(y[q]) > 19 * D)
                    return false;
            }
        }
        return false;
    }
    void run(Region p) {
        string what;
        assert(cin >> what);
        deepest = max(deepest, int(p.h.size()));
        if (what == "H") {
            branches++;
            Half f;
            for (int &x : f)
                assert(cin >> x);
            Region t;
            p.clip(f, &t);
            run(move(t));
            run(move(p));
        } else if (what == "E") {
            assert(p.v.empty());
            empties++;
        } else {
            ++leaves;
            assert(!p.v.empty());
            limit(p);
            s = what;
            for (auto &v : p.v) {
                points++;
                a = v.floor;
                if (!at_vertex()) {
                    cerr << "leaf " << leaves << " point " << points << " " << s << endl;
                    assert(false);
                }
            }
        }
    }
    string read() {
        int p, q, b, c, t;
        assert(cin >> p >> q >> b >> c >> cap >> t);
        assert((p == 2 && (q == 4 || q == 5)) || (p == 4 && q == 5));
        assert((b == 1 || b == -1) && (c == 1 || c == -1));
        assert(p == 2 && q == 5 && b == -1 && c == 1 && t == 143 && cap == 14000);
        for (int i : {3, 4}) {
            int code = i == 3 ? p : q;
            for (int k = 0; k < 3; k++)
                map[i][k] = (code % 3 + (code < 3 ? k : 3 - k)) % 3;
            sign[i] = (code < 3 ? 1 : -1) * (i == 3 ? b : c);
        }
        for (int i = 0; i < 5; i++)
            for (int k = 0; k < 3; k++)
                inv[i][map[i][k]] = k;
        Region start;
        start.init();
        base(start);
        run(move(start));
        return to_string(p) + to_string(q) + to_string(b) + to_string(c);
    }
};
int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc == 1 || (argc == 2 && string(argv[1]) == "--one"));
    set<string> roots;
    string token;
    while (cin >> token) {
        assert(token == "R");
        Puzzle m;
        auto id = m.read();
        assert(roots.emplace(id).second);
    }
    assert(cin.eof() && roots.size() == (argc == 1 ? 12 : 1));
    assert(branches + roots.size() == leaves + empties);
    cout << (argc == 1 ? "full" : "one") << " tangent roots " << roots.size() << " leaves "
         << leaves << " vertex_tests " << points << " cuts " << branches << " empty " << empties
         << " depth " << deepest << endl;
}
