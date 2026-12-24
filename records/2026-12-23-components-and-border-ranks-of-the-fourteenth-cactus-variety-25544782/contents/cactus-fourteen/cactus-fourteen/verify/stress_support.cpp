// Independent enumeration by exact supports in characteristic 101.
#ifdef NDEBUG
#error Verification requires assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int P = 101, M = 26;
using Vec = array<int, M>;
using Mat = array<Vec, M>;
int inv[P] = {};
int norm(int x) {
    x %= P;
    return x < 0 ? x + P : x;
}
struct Basis {
    int d, len = 0;
    Mat row{};
    explicit Basis(int n) : d(n) {}
    void add(Vec v) {
        if (len == d)
            return;
        for (int i = 0; i < d; ++i) {
            int a = norm(v[i]);
            if (!a)
                continue;
            if (row[i][i]) {
                for (int j = i + 1; j < d; ++j)
                    v[j] -= a * row[i][j];
            } else {
                for (int j = i; j < d; ++j)
                    row[i][j] = norm(v[j] * inv[a]);
                len++;
                return;
            }
        }
    }
    int nulls(Mat &out) {
        int k = 0;
        for (int i = 0; i < d; ++i)
            if (!row[i][i]) {
                Vec &v = out[k++];
                v.fill(0);
                v[i] = 1;
                for (int j = i - 1; j >= 0; --j)
                    if (row[j][j]) {
                        int c = 0;
                        for (int t = j + 1; t <= i; ++t)
                            c -= row[j][t] * v[t];
                        v[j] = norm(c);
                    }
            }
        return k;
    }
};
struct Term {
    int offset, dim; // 0 <= offset < width (before transposing)
    Mat data;
};
struct Pencil {
    int h = 0, w = 0;
    Mat C{};
    vector<Term> vars;
    // Start with the whole source as V. For every solution of the
    // affine system, ker(C + sum t_j B_j) lies in V. Replace V with
    // the preimage under C of the sum of all B_j(V), until stationary.
    int lower(bool trans) const {
        const int m = (trans ? w : h), n = (trans ? h : w);
        Mat V{};
        for (int i = 0; i < n; ++i)
            V[i][i] = 1;
        int r = n;
        for (;;) {
            Basis span(m);
            for (auto &t : vars) {
                const int s = t.offset, e = s + t.dim;
                for (int j = 0; j < r && span.len < m; ++j) {
                    Vec v{};
                    if (!trans) {
                        for (int x = 0; x < h; ++x)
                            for (int y = s; y < e; ++y)
                                v[x] += t.data[x][y] * V[j][y];
                    } else {
                        for (int x = 0; x < h; ++x)
                            for (int y = s; y < e; ++y)
                                v[y] += t.data[x][y] * V[j][x];
                    }
                    span.add(v);
                }
                if (span.len == m)
                    break;
            }
            if (span.len == m)
                return n - r;
            Mat left;
            int count = span.nulls(left);
            Basis eq(n);
            for (int j = 0; j < count; ++j) {
                Vec v{};
                if (!trans) {
                    for (int x = 0; x < h; ++x)
                        for (int y = 0; y < w; ++y)
                            v[y] += C[x][y] * left[j][x];
                } else {
                    for (int x = 0; x < h; ++x)
                        for (int y = 0; y < w; ++y)
                            v[x] += C[x][y] * left[j][y];
                }
                for (int i = 0; i < n; ++i)
                    v[i] = norm(v[i]);
                eq.add(v);
            }
            int k = eq.nulls(V);
            assert(k <= r);
            if (k == r || !k)
                return n - k;
            r = k;
        }
    }
    int lower() const {
        assert(h < M && w < M);
        int a = lower(false);
        return (a == min(h, w) || vars.empty()) ? a : max(a, lower(true));
    }
};

struct Region {
    int index, mask, piv;
};
struct Array {
    int n = 0, v[5][5][20]{};
};
struct Test {
    int type, h;
    Array terms[36];
    unordered_map<uint64_t, int> saved;
};
using RowSet = array<int, 5>;
using Word = vector<int>;
using Support = set<Word>;
vector<Test> tests;
vector<Region> sets;
vector<Word> groups;
long long calls = 0, candidates = 0, leaves = 0;
bool compatible[144][144];
int limits[3] = {140, 32, 32};
void load() {
    for (int i = 1; i < P; i++)
        for (int j = 1; j < P; j++)
            if (i * j % P == 1)
                inv[i] = j;
    int n;
    cin >> n;
    assert(n == 36);
    for (int i = 0; i < n; i++) {
        int t;
        cin >> t;
        assert(t >= 1 && t <= 5);
        Word row(t);
        for (int &j : row)
            cin >> j;
        groups.push_back(row);
        for (int m = 1; m < 1 << t; m++)
            sets.push_back({i, m, m & -m});
    }
    assert(sets.size() == 144);
    for (int i = 0; i < 144; i++)
        for (int j = 0; j < 144; j++) {
            auto a = sets[i], b = sets[j];
            compatible[i][j] = a.index != b.index || (!(a.mask & b.piv) && !(a.piv & b.mask));
        }
    int count;
    cin >> count;
    assert(count == 306);
    tests.resize(count);
    for (auto &t : tests) {
        int k;
        cin >> t.type >> t.h >> k;
        assert(t.type == (&t < &tests[136] ? 0 : &t < &tests[221] ? 1 : 2));
        assert(t.type >= 0 && t.type < 3 && t.h > 0 && t.h <= 20 && k >= 0 && k <= 36);
        for (int i = 0; i < k; i++) {
            int a, r;
            cin >> a >> r;
            assert(a >= 0 && a < 36 && r > 0 && r <= 5);
            auto &A = t.terms[a];
            A.n = r;
            for (int m = 0; m < (int)groups[a].size(); m++)
                for (int x = 0; x < r; x++)
                    for (int y = 0; y < t.h; y++) {
                        cin >> A.v[m][x][y];
                        assert(cin && 0 <= A.v[m][x][y] && A.v[m][x][y] < P);
                    }
        }
    }
    assert(cin);
}
// Each index denotes a nonempty exact support. All its entries are
// nonzero. Normalize by any one of them and leave the others free.
int check(Test &t, RowSet a, int n, Pencil &pencil, int best) {
    if (best >= t.h)
        return best;
    if (!n) {
        if (pencil.w <= best)
            return best;
        ++calls;
        return max(best, pencil.lower());
    }
    auto k = sets[a[n - 1]];
    auto &Y = t.terms[k.index];
    int off = pencil.w;
    size_t before = pencil.vars.size();
    pencil.w += Y.n;
    assert(pencil.w < M);
    for (int m = k.mask; m && best < t.h; m &= m - 1) {
        int pivot = __builtin_ctz(m);
        for (int u = k.mask; u; u &= u - 1) {
            int r = __builtin_ctz(u);
            if (r != pivot) {
                auto &term = pencil.vars.emplace_back();
                term.offset = off;
                term.dim = Y.n;
            }
            Mat &B = (r == pivot ? pencil.C : pencil.vars.back().data);
            for (int i = 0; i < Y.n; i++)
                for (int j = 0; j < t.h; j++)
                    B[j][off + i] = Y.v[r][i][j];
        }
        best = check(t, a, n - 1, pencil, best);
        pencil.vars.resize(before);
    }
    pencil.w = off;
    return best;
}
int bound(Test &t, const RowSet &a, int n) {
    if (!n)
        return 0;
    uint64_t code = 0;
    for (int j = 0; j < n; j++)
        code = code * 256 + a[j] + 1;
    if (auto it = t.saved.find(code); it != t.saved.end())
        return it->second;
    int cap = 0, best = 0;
    for (int j = 0; j < n; j++)
        cap += t.terms[sets[a[j]].index].n;
    cap = min(t.h, cap);
    if (n > 1)
        for (int j = 0; j < n && best < cap; j++) {
            auto sub = a;
            for (int i = j; i < n - 1; i++)
                sub[i] = a[i + 1];
            best = max(best, bound(t, sub, n - 1));
        }
    if (best < cap) {
        Pencil p;
        p.h = t.h;
        p.vars.reserve(14);
        best = check(t, a, n, p, best);
    }
    t.saved.emplace(code, best);
    return best;
}
int score(Test &t, const RowSet &q, int n) {
    RowSet a{};
    int m = 0;
    for (int i = 0; i < n; i++)
        if (t.terms[sets[q[i]].index].n)
            a[m++] = q[i];
    return bound(t, a, m);
}
struct Profile {
    uint8_t x[320] = {};
    void join(const Profile &p) {
        for (int j = 0; j < 320; j++)
            x[j] = max(x[j], p.x[j]);
    }
    bool possible() const {
        int a = 0, b = 0, c = 0;
        for (int j = 0; j < 136; j++)
            a += x[j];
        if (a > 140)
            return false;
        for (int j = 136; j < 221; j++)
            b += x[j];
        if (b > 32)
            return false;
        for (int j = 221; j < 306; j++)
            c += x[j];
        return c <= 32;
    }
};
Profile pairs[144][144];
void start() {
    for (int i = 0; i < 144; i++)
        for (int j = 0; j < i; j++)
            if (compatible[i][j]) {
                RowSet a{j, i};
                for (int d = 0; d < 306; d++)
                    pairs[j][i].x[d] = score(tests[d], a, 2);
            }
}
set<Support> passed, finalists;
void finish(const RowSet &a) {
    Support lines;
    set<int> used;
    for (int i : a) {
        const Region &row = sets[i];
        assert(used.insert(row.index).second);
        Word line;
        for (int bits = row.mask; bits; bits &= bits - 1)
            line.push_back(groups[row.index][__builtin_ctz(bits)]);
        lines.insert(line);
    }
    assert(passed.insert(lines).second);
    // For every consecutive pair of nonzero coefficients, normalize
    // also in the basis with the first pair vector replaced by the
    // sum of the two. This change is valid if the coefficients differ.
    for (int i : a) {
        auto row = sets[i];
        for (int bits = row.mask; bits & (bits - 1); bits &= bits - 1) {
            int x = __builtin_ctz(bits), y = __builtin_ctz(bits & (bits - 1));
            int sum[3] = {};
            for (auto &src : tests)
                if (src.type) {
                    Test t{};
                    t.h = src.h;
                    for (int z : a)
                        t.terms[sets[z].index] = src.terms[sets[z].index];
                    auto &r = t.terms[row.index];
                    for (int j = 0; j < r.n; j++)
                        for (int k = 0; k < t.h; k++)
                            r.v[x][j][k] = norm(r.v[x][j][k] + r.v[y][j][k]);
                    sum[src.type] += max(score(src, a, 5), score(t, a, 5));
                }
            assert(sum[1] > 32 || sum[2] > 32);
        }
    }
    int sum[3] = {};
    for (auto &t : tests) {
        Basis b(t.h);
        for (int z : a) {
            auto row = sets[z];
            auto &c = t.terms[row.index];
            for (int j = 0; j < c.n; j++) {
                Vec vec{};
                for (int m = row.mask; m; m &= m - 1)
                    for (int k = 0; k < t.h; k++)
                        vec[k] += c.v[__builtin_ctz(m)][j][k];
                b.add(vec);
            }
        }
        sum[t.type] += b.len;
    }
    assert(sum[1] == 32 && sum[2] == 32);
    if (sum[0] <= 140) {
        assert(sum[0] == 140);
        finalists.insert(lines);
    } else
        assert(sum[0] == 148);
}
void decide(const RowSet &a, const Profile &h) {
    ++candidates;
    int s[3] = {};
    for (int j = 0; j < 306; j++)
        s[tests[j].type] += h.x[j];
    for (int j = 0; j < 306; j++) {
        auto &t = tests[j];
        if (h.x[j] >= t.h)
            continue;
        int n = 0;
        for (int x : a)
            n += t.terms[sets[x].index].n != 0;
        if (n < 3)
            continue;
        int v = score(t, a, 5);
        assert(v >= h.x[j]);
        s[t.type] += v - h.x[j];
        if (s[t.type] > limits[t.type])
            return;
    }
    ++leaves;
    finish(a);
}
long long tried[6] = {};
// Increasing tuples enumerate supports without ordering the rows.
// A prefix with a high pair bound excludes every extension.
template <int depth> void extend(RowSet a, const Profile &h, int begin) {
    for (int i = begin; i <= 139 + depth; i++) {
        bool ok = true;
        for (int j = 0; j < depth; j++)
            ok &= compatible[a[j]][i];
        if (!ok)
            continue;
        tried[depth + 1]++;
        Profile v = h;
        for (int j = 0; j < depth; j++)
            v.join(pairs[a[j]][i]);
        if (!v.possible())
            continue;
        a[depth] = i;
        if constexpr (depth == 4)
            decide(a, v);
        else
            extend<depth + 1>(a, v, i + 1);
    }
}
int main() {
    load();
    start();
    extend<0>({}, Profile(), 0);
    assert(tried[5] == 1698894 && candidates == 695 && leaves == 3);
    Support x = {{0}, {11}, {33}, {66}, {36, 63}};
    Support y = {{0}, {11}, {13, 31}, {16, 61}, {15, 36, 51, 63}};
    Support z = {{0}, {2, 20}, {3, 30}, {4, 40}, {6, 60}};
    assert((passed == set<Support>{x, y, z}));
    assert((finalists == set<Support>{x, y}));
    cout << "In characteristic 101 the independent enumeration gives 695 after pair tests, "
            "three supports and two spaces."
         << endl;
}
