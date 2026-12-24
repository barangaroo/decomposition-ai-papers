// Independent search for ordinary border rank at fourteen.
// The assertions are part of the verification.
#ifdef NDEBUG
#error Verification requires assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;

// The coordinates are those in (22). A pair ij is stored as 10*i+j.
// The three tests have their slice contributions removed before search.

namespace search {
using Byte = unsigned char;
constexpr int prime = 103;
constexpr int W[9] = {10000, -202, -200, 100, 402, 101, -201, -9798, -10101};
constexpr int limits[3] = {32, 32, 140};
int inv[prime];
int mod(int x) {
    int r = x % prime;
    return r < 0 ? r + prime : r;
}
int F(int i, int j, int k) {
    array<int, 3> m = {i, j, k};
    sort(m.begin(), m.end());
    int e = m[0] * 100 + m[1] * 10 + m[2];
    if (e == 155)
        return -1;
    return e == 17 || e == 58 || e == 124 || e == 233 || e == 356 || e == 466;
}

// Row space in echelon form, storing only the pivot rows.
constexpr int maxside = 42;
using Vector = array<int, maxside>;
struct Rows {
    int n, rank = 0;
    Vector a[maxside];
    int used[maxside]{};
    explicit Rows(int length) : n(length) { assert(n <= maxside); }
    void put(Vector z) {
        for (int i = 0; i < n; i++) {
            int t = mod(z[i]);
            if (!t)
                continue;
            if (used[i]) {
                for (int j = i + 1; j < n; j++)
                    z[j] -= t * a[i][j];
            } else {
                used[i] = 1;
                rank++;
                a[i][i] = 1;
                for (int j = i + 1; j < n; j++)
                    a[i][j] = mod(z[j] * inv[t]);
                return;
            }
        }
    }
    template <class Action> void kernel(Action act) const {
        for (int i = 0; i < n; i++)
            if (!used[i]) {
                Vector v{};
                v[i] = 1;
                for (int j = i - 1; j >= 0; j--)
                    if (used[j]) {
                        int t = 0;
                        for (int k = j + 1; k <= i; k++)
                            t -= a[j][k] * v[k];
                        v[j] = mod(t);
                    }
                act(v);
            }
    }
};

struct Weight {
    int b;
    vector<int> raw, free;
    int slice = -1, offset = -1;
};
vector<Weight> weights;
int group[72], pos[72];
int total = 0;
void setup() {
    for (int i = 1; i < prime; i++)
        for (int j = 1; j < prime; j++)
            if (i * j % prime == 1)
                inv[i] = j;
    map<int, vector<int>> table;
    for (int i = 0; i < 9; i++)
        for (int j = 0; j < 9; j++)
            table[W[i] + W[j]].push_back(i * 10 + j);
    for (auto &item : table) {
        Weight z;
        z.b = item.first;
        z.raw = item.second;
        z.free = z.raw;
        z.offset = total;
        for (int k = 0; k < 9; k++)
            if (z.b == -W[k])
                z.slice = k;
        if (z.slice >= 0) {
            auto p = find_if(z.free.rbegin(), z.free.rend(),
                             [&](int x) { return F(x / 10, x % 10, z.slice); });
            assert(p != z.free.rend());
            z.free.erase(p.base() - 1);
        }
        assert(z.free.size() >= 1 && z.free.size() <= 5);
        for (int j = 0; j < int(z.free.size()); j++) {
            assert(total < 72);
            pos[total] = j;
            group[total++] = int(weights.size());
        }
        weights.push_back(z);
    }
    assert(weights.size() == 36 && total == 72);
}

// Signed coordinate index for (A exterior, B unchanged), the transpose
// version, and the double exterior product. A zero return means zero.
int product_id(int type, int xy, int v) {
    int i = xy / 10, j = xy % 10, c = 0;
    if (type == 1)
        swap(i, j);
    if (type < 2) {
        if (i == v)
            return 0;
        return (i < v ? 1 : -1) * (1 + 100 * min(i, v) + 10 * max(i, v) + j);
    }
    int k = v / 10, l = v % 10;
    if (i == k || j == l)
        return 0;
    c = 1 + 1000 * min(i, k) + 100 * max(i, k) + 10 * min(j, l) + max(j, l);
    return (i < k) == (j < l) ? c : -c;
}

struct Cell {
    int width = 0;
    // data[free basis index][column][output coordinate]
    int data[5][5][20]{};
};
struct Layer {
    int test, weight, h;
    array<Cell, 36> cells{};
    unordered_map<uint64_t, Byte> memo;
};
vector<Layer> layers;
int start[4];
void make_layers(int type) {
    start[type] = int(layers.size());
    map<int, vector<int>> inputs;
    if (type < 2) {
        for (int j = 0; j < 9; j++)
            inputs[W[j]].push_back(j);
    } else {
        for (auto &g : weights)
            inputs[g.b] = g.free;
    }
    // All output coordinates are indexed before quotienting out products of slices.
    map<int, set<int>> outputs;
    for (auto &g : weights)
        for (int x : g.raw)
            for (int i = 0; i < 9; i++)
                for (int j = 0; j < (type < 2 ? 1 : 9); j++) {
                    int e = product_id(type, x, type < 2 ? i : 10 * i + j);
                    if (e)
                        outputs[g.b + W[i] + (type < 2 ? 0 : W[j])].insert(abs(e));
                }
    int base = 0, sum = 0;
    for (auto &y : outputs) {
        map<int, int> location;
        int n = 0;
        for (int i : y.second)
            location.emplace(i, n++);
        Rows sub(n);
        // For the double product retain ALL input columns here, including
        // the nine directions removed in the quotient H/L.
        for (auto &g : weights)
            if (g.slice >= 0) {
                vector<int> inp;
                int iw = y.first - g.b;
                if (type == 2) {
                    for (auto &u : weights)
                        if (u.b == iw)
                            inp = u.raw;
                } else if (inputs.count(iw))
                    inp = inputs.at(iw);
                for (int t : inp) {
                    Vector z{};
                    for (int x : g.raw) {
                        int e = product_id(type, x, t);
                        if (e)
                            z[location.at(abs(e))] += (e > 0 ? 1 : -1) * F(x / 10, x % 10, g.slice);
                    }
                    sub.put(z);
                }
            }
        base += sub.rank;
        if (sub.rank == n)
            continue;
        layers.emplace_back();
        auto &b = layers.back();
        b.test = type;
        b.weight = y.first;
        b.h = n - sub.rank;
        sum += b.h;
        assert(b.h <= 20);
        vector<Vector> dual;
        sub.kernel([&](const Vector &v) { dual.push_back(v); });
        for (int u = 0; u < 36; u++) {
            auto &g = weights[u];
            if (!inputs.count(y.first - g.b))
                continue;
            auto &inp = inputs.at(y.first - g.b);
            auto &c = b.cells[u];
            assert(inp.size() <= 5);
            for (int i = 0; i < int(g.free.size()); i++)
                for (int j = 0; j < int(inp.size()); j++) {
                    int e = product_id(type, g.free[i], inp[j]);
                    if (!e)
                        continue;
                    for (int k = 0; k < b.h; k++) {
                        int val = dual[k][location.at(abs(e))] * (e > 0 ? 1 : -1);
                        c.data[i][j][k] = val;
                        if (val)
                            c.width = int(inp.size());
                    }
                }
        }
    }
    assert(base == (type < 2 ? 80 : 665));
    assert(sum == (type < 2 ? 244 : 631));
    start[type + 1] = int(layers.size());
}

// A forced part of the image of M = C + sum x_i B_i.
// If D lies in that image for all coefficients and each B_i z lies in D,
// so does C z. Iterate this inclusion and repeat for the transpose.
struct Pencil {
    int height, columns = 0, blocks = 0;
    const Cell *block[5];
    int pivot[5], tails[5], offset[5];
    void add(const Cell &c, int p, int allowed) {
        if (!c.width)
            return;
        int t = blocks++;
        block[t] = &c;
        pivot[t] = p;
        offset[t] = columns;
        tails[t] = allowed & ~(1 << p);
        columns += c.width;
    }
    int fixed(bool dual) const {
        int n = dual ? height : columns, m = dual ? columns : height;
        Rows D(m);
        for (;;) {
            Rows annihilators(n);
            D.kernel([&](const Vector &y) {
                for (int b = 0; b < blocks; b++) {
                    const Cell &c = *block[b];
                    for (int t = tails[b]; t; t &= t - 1) {
                        const auto &M = c.data[__builtin_ctz(t)];
                        Vector v{};
                        for (int j = 0; j < c.width; j++) {
                            int l = offset[b] + j;
                            if (dual) {
                                for (int k = 0; k < height; k++)
                                    v[k] += M[j][k] * y[l];
                            } else {
                                for (int k = 0; k < height; k++)
                                    v[l] += M[j][k] * y[k];
                            }
                        }
                        // Normalize before elimination to keep all int products bounded.
                        for (int j = 0; j < n; j++)
                            v[j] = mod(v[j]);
                        annihilators.put(v);
                    }
                }
            });
            int r = D.rank;
            annihilators.kernel([&](const Vector &x) {
                Vector z{};
                for (int b = 0; b < blocks; b++) {
                    const Cell &c = *block[b];
                    const auto &C = c.data[pivot[b]];
                    for (int j = 0; j < c.width; j++) {
                        int l = offset[b] + j;
                        if (dual) {
                            for (int k = 0; k < height; k++)
                                z[l] += C[j][k] * x[k];
                        } else {
                            for (int k = 0; k < height; k++)
                                z[k] += C[j][k] * x[l];
                        }
                    }
                }
                for (int j = 0; j < m; j++)
                    z[j] = mod(z[j]);
                D.put(z);
            });
            if (D.rank == r || D.rank == min(n, m))
                return D.rank;
        }
    }
    int lower() const {
        if (!blocks)
            return 0;
        int t = fixed(false);
        return t == min(height, columns) ? t : max(t, fixed(true));
    }
};
struct Row {
    int i;      // global index of the pivot
    int mask;   // allowed entries in its weight block
    int marked; // entries already required to be nonzero
    int w() const { return group[i]; }
};
using Chart = array<Row, 5>;
long long evals = 0;
int value(Layer &b, const Chart &v, int n, int omit = -1, int newpivot = -1) {
    // Each nonempty row code is in [1,2303], occupying 12 bits.
    // At most five rows are present. Zero contributions are omitted.
    uint64_t code = 0;
    Pencil p;
    p.height = b.h;
    for (int j = 0; j < n; j++) {
        const Row &q = v[j];
        auto &cell = b.cells[q.w()];
        if (!cell.width)
            continue;
        int a = j == omit ? newpivot : pos[q.i];
        int id = 32 * (weights[q.w()].offset + a) + q.mask;
        code = (code << 12) | id;
        p.add(cell, a, q.mask);
    }
    if (!p.blocks)
        return 0;
    auto it = b.memo.find(code);
    if (it != b.memo.end())
        return it->second;
    ++evals;
    int val = p.lower();
    b.memo.emplace(code, Byte(val));
    return val;
}
Chart chart(const int *indices, int n) {
    // Rows in reduced echelon form. Later pivots are unavailable in
    // every other row. With only some pivots specified, this is a relaxation.
    Chart q{};
    for (int j = 0; j < n; j++) {
        int i = indices[j];
        int bit = 1 << pos[i];
        int mask = (1 << weights[group[i]].free.size()) - bit;
        for (int k = j + 1; k < n; k++)
            if (group[indices[k]] == group[i])
                mask &= ~(1 << pos[indices[k]]);
        q[j] = {i, mask, bit};
    }
    return q;
}
constexpr int pitch = 320;
// Rank by output weight. Combining two valid lower bounds pointwise
// is valid because the output is graded. All entries are at most 19.
struct Profile {
    array<Byte, pitch> v{};
    void combine(const Profile &p) {
        for (int j = 0; j < pitch; j++)
            v[j] = max(v[j], p.v[j]);
    }
    bool feasible() const {
        for (int test = 0; test < 3; test++) {
            int sum = 0;
            for (int j = start[test]; j < start[test + 1]; j++)
                sum += v[j];
            if (sum > limits[test])
                return false;
        }
        return true;
    }
};
Profile evaluate(const int *a, int n) {
    auto q = chart(a, n);
    Profile h;
    for (int j = 0; j < start[3]; j++)
        h.v[j] = Byte(value(layers[j], q, n));
    return h;
}
int tri(int a, int b, int c) {
    return a + b * (b - 1) / 2 + c * (c - 1) * (c - 2) / 6;
}
vector<Profile> triples;
void init_triples() {
    vector<Profile> pairs(72 * 72), single(72);
    for (int i = 0; i < 72; i++)
        single[i] = evaluate(&i, 1);
    for (int i = 0; i < 72; i++)
        for (int j = i + 1; j < 72; j++) {
            int p[2] = {i, j};
            auto &s = pairs[i * 72 + j];
            s = evaluate(p, 2);
            s.combine(single[i]);
            s.combine(single[j]);
        }
    triples.resize(59640);
    for (int i = 0; i < 72; i++)
        for (int j = i + 1; j < 72; j++)
            for (int k = j + 1; k < 72; k++) {
                int p[3] = {i, j, k};
                auto &s = triples[tri(i, j, k)];
                s = evaluate(p, 3);
                s.combine(pairs[72 * i + j]);
                s.combine(pairs[72 * i + k]);
                s.combine(pairs[72 * j + k]);
            }
}
long long all = 0, pass3 = 0, pass5 = 0;
long long nodes = 0, leaves = 0;
int local_max(Layer &b, const Chart &q, int i, Chart &u, int n, int best) {
    // Use every subset of the relevant rows and every normalization
    // by a marked coordinate. Free coefficients need no field enumeration.
    if (best == b.h)
        return best;
    if (i == 5)
        return n ? max(best, value(b, u, n)) : best;
    if (!b.cells[q[i].w()].width)
        return local_max(b, q, i + 1, u, n, best);
    for (int v = q[i].marked; v && best < b.h; v &= v - 1) {
        int j = __builtin_ctz(v);
        u[n] = {weights[q[i].w()].offset + j, q[i].mask, 1 << j};
        best = local_max(b, q, i + 1, u, n + 1, best);
    }
    return local_max(b, q, i + 1, u, n, best);
}
using Support = set<set<int>>;
set<Support> candidates, retained;
Support support(const Chart &q) {
    Support out;
    for (auto r : q) {
        set<int> piece;
        for (int mask = r.mask; mask; mask &= mask - 1)
            piece.insert(weights[r.w()].free[__builtin_ctz(mask)]);
        out.insert(piece);
    }
    assert(out.size() == 5);
    return out;
}
void finish(const Chart &q, const Profile &h) {
    // Test every difference from the first coordinate on each support.
    // If x_a-x_c is nonzero, replacing e_c by e_c+e_a still gives a
    // vector with all coordinates nonzero in the modified support.
    for (int j = 0; j < 5; j++) {
        const Row &r = q[j];
        int w = r.w();
        for (int i = 0; i < j; i++)
            assert(q[i].w() != w);
        int a = pos[r.i];
        for (int set = r.mask ^ (1 << a); set; set &= set - 1) {
            int c = __builtin_ctz(set);
            int sum[3] = {};
            for (int id = 0; id < start[3]; id++) {
                auto &b = layers[id];
                int lo = h.v[id];
                if (b.cells[w].width && lo < b.h) {
                    Layer tmp;
                    tmp.cells = b.cells;
                    tmp.h = b.h;
                    auto &g = tmp.cells[w];
                    for (int j0 = 0; j0 < g.width; j0++)
                        for (int k = 0; k < b.h; k++)
                            g.data[c][j0][k] += g.data[a][j0][k];
                    Chart u{};
                    lo = local_max(tmp, q, 0, u, 0, lo);
                }
                sum[b.test] += lo;
            }

            assert(sum[0] > 32 || sum[1] > 32);
        }
    }
    int r[3] = {};
    for (auto &b : layers) {
        Rows space(b.h);
        for (auto a : q) {
            auto &cell = b.cells[a.w()];
            for (int j = 0; j < cell.width; j++) {
                Vector v{};
                for (int t = a.mask; t; t &= t - 1)
                    for (int k = 0; k < b.h; k++)
                        v[k] += cell.data[__builtin_ctz(t)][j][k];
                space.put(v);
            }
        }
        r[b.test] += space.rank;
    }
    // Equal entries can be scaled to one independently on each row.
    auto pattern = support(q);
    assert(candidates.insert(pattern).second);
    assert(r[0] == 32 && r[1] == 32);
    if (r[2] <= 140) {
        assert(r[2] == 140);
        retained.insert(pattern);
    } else
        assert(r[2] == 148);
}
void partition(Chart q, Profile h, int changed = -1) {
    // Split undecided coordinates into zero and nonzero. A child keeps
    // all prior bounds even when the new test finds a weaker bound.
    ++nodes;
    Chart use{};
    int sum[3] = {};
    for (int j = 0; j < start[3]; j++)
        sum[layers[j].test] += h.v[j];
    for (int j = 0; j < start[3]; j++) {
        auto &b = layers[j];
        int t = b.test;
        if (h.v[j] == b.h || (changed >= 0 && !b.cells[changed].width))
            continue;
        int u = local_max(b, q, 0, use, 0, h.v[j]);
        if (u > h.v[j]) {
            sum[t] += u - h.v[j];
            h.v[j] = Byte(u);
            if (sum[t] > limits[t])
                return;
        }
    }
    for (auto &r : q)
        if (r.mask != r.marked) {
            int bit = 1 << __builtin_ctz(r.mask ^ r.marked);
            r.mask -= bit;
            partition(q, h, r.w());
            r.mask += bit;
            r.marked += bit;
            partition(q, h, r.w());
            return;
        }
    leaves++;
    finish(q, h);
}
void refine(const int *a, Profile h) {
    ++pass3;
    Chart q = chart(a, 5);
    for (int t = 0; t < 3; t++) {
        int r = 0;
        for (int j = start[t]; j < start[t + 1]; j++)
            r += h.v[j];
        for (int j = start[t]; j < start[t + 1]; j++) {
            auto &b = layers[j];
            if (h.v[j] == b.h)
                continue;
            int u = value(b, q, 5);
            if (u > h.v[j]) {
                r += u - h.v[j];
                h.v[j] = Byte(u);
            }
            if (r > limits[t])
                return;
        }
    }
    ++pass5;
    partition(q, h);
}
void search_all() {
    // All increasing 5-tuples of 72 pivot positions. A violating
    // four-index prefix excludes every choice of the fifth.
    for (int i = 0; i < 68; i++)
        for (int j = i + 1; j < 69; j++)
            for (int k = j + 1; k < 70; k++)
                for (int l = k + 1; l < 71; l++) {
                    Profile sub = triples[tri(i, j, k)];
                    sub.combine(triples[tri(i, j, l)]);
                    sub.combine(triples[tri(i, k, l)]);
                    sub.combine(triples[tri(j, k, l)]);
                    all += 71 - l;
                    if (!sub.feasible())
                        continue;
                    for (int m = l + 1; m < 72; m++) {
                        Profile h = sub;
                        h.combine(triples[tri(i, j, m)]);
                        h.combine(triples[tri(i, k, m)]);
                        h.combine(triples[tri(i, l, m)]);
                        h.combine(triples[tri(j, k, m)]);
                        h.combine(triples[tri(j, l, m)]);
                        h.combine(triples[tri(k, l, m)]);
                        if (!h.feasible())
                            continue;
                        int a[5] = {i, j, k, l, m};
                        refine(a, h);
                    }
                }
}
} // namespace search
int main() {
    using namespace search;
    setup();
    for (int i = 0; i < 3; i++)
        make_layers(i);
    assert(start[1] == 85 && start[2] == 170 && start[3] == 306 && start[3] <= pitch);
    init_triples();
    search_all();
    assert(all == 13991544 && pass3 == 429 && pass5 == 391);
    assert(nodes == 1271 && leaves == 3);
    Support x = {{0}, {11}, {33}, {12, 21}, {36, 63}};
    Support y = {{0}, {11}, {13, 31}, {16, 61}, {15, 36, 51, 63}};
    Support z = {{0}, {2, 20}, {3, 30}, {4, 40}, {6, 60}};
    assert((candidates == set<Support>{x, y, z}));
    assert((retained == set<Support>{x, y}));
    cout << "In characteristic 103, all 13991544 pivot choices give 429 after triples, "
            "391 after all five rows and three supports after splitting. "
            "All coefficients on each support agree. Two spaces remain."
         << endl;
}
