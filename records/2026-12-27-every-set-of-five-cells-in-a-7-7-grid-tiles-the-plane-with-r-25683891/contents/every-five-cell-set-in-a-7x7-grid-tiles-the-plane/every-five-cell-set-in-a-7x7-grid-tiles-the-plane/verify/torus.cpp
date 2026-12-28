// Second check, written separately from check.py. It does not use the coset test of Lemma 2 or the
// lifting argument of Lemma 1. For each record it rebuilds the copies in the coordinates of the given
// shape X, checks that each copy is an image of X under one of the eight motions plus a translation,
// repeats the copies over the period lattice and marks every cell of a square torus of side k*d*m,
// asserting that each cell is covered exactly once. Then it enumerates all C(49,5) subsets of the grid
// directly and asserts that each is congruent to exactly one record.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <limits>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Verification requires assertions
#endif
using namespace std;

// A check that is never compiled out and names what failed, in the same words on every platform.
[[noreturn]] void fail(const char* what) {
    cerr << "TORUS FAIL: " << what << endl;
    exit(1);
}
#define NEED(cond, what) do { if (!(cond)) fail(what); } while (0)
using P = pair<int, int>;
using Shape = array<P, 5>;

P pose(P p, int e) {  // same convention as the paper: swap if e>=4, negate x if e odd, negate y if e%4>=2
    auto [x, y] = p;
    if (e & 4) swap(x, y);
    if (e & 1) x = -x;
    if (e & 2) y = -y;
    return {x, y};
}

Shape bring(Shape s) {
    int x = s[0].first, y = s[0].second;
    for (auto [a, b] : s) { x = min(x, a); y = min(y, b); }
    for (auto& p : s) { p.first -= x; p.second -= y; }
    sort(s.begin(), s.end());
    return s;
}

Shape image(Shape s, int e) {
    for (P& p : s) p = pose(p, e);
    return bring(s);
}

Shape canon(const Shape& s) {  // least normalized image, by a different order than check.py uses
    Shape best = image(s, 0);
    for (int e = 1; e < 8; e++) best = min(best, image(s, e));
    return best;
}

int wrap(int x, int n) { return (x % n + n) % n; }

// Returns the number of torus cells, after asserting an exact cover.
int_least64_t torus(const Shape& s, int a, int b, int c, const vector<array<int, 3>>& copies) {
    int d = 0;
    for (P u : s) for (P v : s) { d = gcd(d, u.first - v.first); d = gcd(d, u.second - v.second); }
    assert(d > 0);
    int k = 2;  // k = 2 when all differences divided by d have even coordinate sum
    for (P u : s) for (P v : s)
        if (((u.first + u.second - v.first - v.second) / d) % 2) k = 1;
    Shape R = s;
    for (P& p : R) {
        int x = (p.first - s.back().first) / d, y = (p.second - s.back().second) / d;
        p = k == 1 ? P{x, y} : P{(x + y) / 2, (x - y) / 2};
    }
    R = bring(R);
    auto lift = [=](int x, int y) { return k == 1 ? P{d * x, d * y} : P{d * (x + y), d * (x - y)}; };
    const int m = a * c;
    assert(a > 0 && c > 0 && b >= 0 && b < a && m % 5 == 0 && int(copies.size()) * 5 == m);
    const int side = k * d * m;
    vector<unsigned char> seen(size_t(side) * side);
    for (auto [e, u, v] : copies) {
        assert(e >= 0 && e < 8);
        Shape cp = R;
        for (P& p : cp) { P z = pose(p, e); p = lift(z.first + u, z.second + v); }
        bool same = false;
        Shape nc = bring(cp);
        for (int t = 0; t < 8 && !same; t++) same = image(s, t) == nc;
        NEED(same, "a copy is not congruent to the shape");
        // M(L) modulo side: i, j run over L / mZ^2, f over the k cosets of mHZ^2 in mZ^2 (k = 2),
        // and (dx, dy) over the k*d*d cosets of the image of M in Z^2.
        for (int i = 0; i < c; i++) for (int j = 0; j < a; j++) for (int f = 0; f < k; f++) {
            auto [rx, ry] = lift(i * a + b * j + f * m, c * j);
            for (int dx = 0; dx < k * d; dx++) for (int dy = 0; dy < d; dy++)
                for (auto [x, y] : cp) {
                    size_t id = size_t(wrap(x + rx + dx, side)) * side + wrap(y + ry + dy, side);
                    NEED(seen[id] == 0, "a torus cell is covered twice");
                    seen[id] = 1;
                }
        }
    }
    for (auto x : seen) NEED(x == 1, "a torus cell is not covered");
    return int_least64_t(side) * side;
}

int main(int argc, char** argv) {
    if (argc == 2 && string(argv[1]) == "--limits") {  // used by stress.py to build an overflowing number
        cout << numeric_limits<long long>::max() << endl;
        return 0;
    }
    long records = 0;
    cin.exceptions(ios::badbit);
    int_least64_t cells = 0;
    set<Shape> listed;
    Shape s;
    // Read records until only whitespace is left; every integer extraction must succeed. The exact line format
    // (separators, field order) is checked by torus.py, not here.
    while ((cin >> ws) && !cin.eof()) {
        cin >> s[0].first >> s[0].second;
        for (int i = 1; i < 5; i++) cin >> s[i].first >> s[i].second;
        NEED(cin, "unreadable input in the shape of a record");
        int a, b, c, n;
        cin >> a >> b >> c >> n;
        NEED(cin, "unreadable input in the lattice or copy count of a record");
        NEED(n >= 1 && n <= 12 && a >= 1 && a <= 60 && c >= 1 && c <= 60, "lattice or copy count out of range");
        vector<array<int, 3>> copies(n);
        for (auto& w : copies) {
            long long e, u, v;  // read wide, check the range, then narrow
            cin >> e >> u >> v;
            NEED(cin, "unreadable input in a copy of a record");
            NEED(e >= 0 && e < 8 && u >= -1000 && u <= 1000 && v >= -1000 && v <= 1000,
                 "copy motion or translation out of range");
            w = {int(e), int(u), int(v)};
        }
        for (auto [x, y] : s) NEED(x >= 0 && x < 7 && y >= 0 && y < 7, "a shape cell lies outside the grid");
        NEED(bring(s) == s, "a shape is not normalized and sorted");
        bool fresh = listed.insert(canon(s)).second;
        NEED(fresh, "two records are congruent");
        cells += torus(s, a, b, c, copies);
        ++records;
    }
    NEED(cin.eof() && records == 73413, "input does not end after 73413 records");
    int_least64_t total = 0;
    for (int i = 0; i < 49; i++) for (int j = i + 1; j < 49; j++) for (int h = j + 1; h < 49; h++)
    for (int u = h + 1; u < 49; u++) for (int v = u + 1; v < 49; v++) {
        Shape t = {P{i / 7, i % 7}, P{j / 7, j % 7}, P{h / 7, h % 7}, P{u / 7, u % 7}, P{v / 7, v % 7}};
        NEED(listed.count(canon(t)) == 1, "a subset is congruent to no record");
        ++total;
    }
    assert(total == 1906884);
    cout << "TORUS OK: " << records << " records, all " << total
         << " subsets congruent to a record, each torus covered exactly once (" << cells
         << " cells in total)" << endl;
}
