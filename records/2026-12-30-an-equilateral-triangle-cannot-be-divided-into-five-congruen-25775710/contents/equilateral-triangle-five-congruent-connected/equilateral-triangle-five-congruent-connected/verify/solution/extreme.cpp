// An additional proof of the small-turn estimates. Reuse the simplex
// clipping routine but check every word on a polytope of possible turns.
#include "clip.hpp"
using Triple = array<i64, 3>;
using Angles = array<i64, 5>;
constexpr int N = 20;
constexpr i64 safety = 80;
using Corner = array<I, 3>;
i64 size3(Triple x) {
    return max({abs(x[0]), abs(x[1]), abs(x[2])});
}
struct Range {
    i64 bound[5][5]{};
    Angles b{};
    vector<Angles> vertices;
    void generate(int known) {
        if (known == 31) {
            vertices.push_back(b);
            return;
        }
        for (int i : {2, 3, 4})
            if (!((known >> i) & 1)) {
                for (int j : {0, 2, 3, 4})
                    if ((known >> j) & 1) {
                        for (i64 v : {b[j] + bound[i][j], b[j] - bound[j][i]}) {
                            if (v < 0 || v > bound[i][0])
                                continue;
                            bool ok = true;
                            for (int k : {2, 3, 4})
                                if ((known >> k) & 1)
                                    ok &= (v - b[k] <= bound[i][k] && b[k] - v <= bound[k][i]);
                            if (ok) {
                                b[i] = v;
                                generate(known | (1 << i));
                            }
                        }
                    }
            }
    }
    int n;
    i64 delta[5][5][N]{};
    i64 span[5][5]{};
    void build(const Poly &p, int top, int cap, const Angles &sign) {
        for (int i : {2, 3, 4})
            for (int j : {0, 2, 3, 4})
                if (i != j) {
                    i64 M = 0;
                    for (auto &point : p.a) {
                        auto &x = point.u;
                        M = max(M, x[3 * i - 4] + 1 - (j == 0 ? 0 : x[3 * j - 4]));
                    }
                    bound[i][j] = min<i64>(cap * 1000, ceildiv(I(top) * M * K, 1000 * B));
                    assert(0 <= bound[i][j] && bound[i][j] <= 14000000);
                }
        vertices.clear();
        generate(3);
        sort(vertices.begin(), vertices.end());
        vertices.erase(unique(vertices.begin(), vertices.end()), vertices.end());
        n = int(vertices.size());
        assert(n > 0 && n <= N && vertices.front() == Angles{});
        for (int i = 0; i < 5; i++)
            for (int j = 0; j < 5; j++) {
                i64 m = 0;
                for (int h = 0; h < n; h++) {
                    auto &v = vertices[h];
                    i64 d = sign[j] * v[j] - sign[i] * v[i];
                    delta[i][j][h] = d;
                    m = max(m, abs(d));
                }
                span[i][j] = m;
            }
    }
};
struct Track {
    int anchor, owner[3];
    Triple center;
    Corner extra[N];
    // Extremes of the affine correction, measured in units 1/(2BK).
    Corner below, above;
    i64 error;
};
i64 margin = 10 * B;
long long cornerTests = 0, wordSteps = 0;
int largest = 0;
bool mutate = false;
struct Trial {
    int cap, top;
    Angles sign;
    int apply[5][3], inverse[5][3];
    Triple shift[5]{};
    Angles angle{};
    Range domain;
    string word;
    void load(const Grid &g) {
        for (int i : {2, 3, 4}) {
            int t = 3 * (i - 2);
            shift[i] = {-g[t] - g[t + 1], g[t], g[t + 1]};
            angle[i] = g[t + 2] * sign[i];
        }
    }
    void root(Poly &p) {
        // Nonnegative barycentric coordinates of all images of C.
        for (int j : {0, 1, 3, 4})
            for (int k : {0, 2}) {
                Row r{};
                for (int t = 0; t < 9; t++) {
                    Grid u{};
                    u[t] = 1;
                    load(u);
                    // J(V_1-V_0)=(-1,-1,2).
                    i64 term =
                        shift[j][k] - shift[2][k] + (angle[j] - angle[2]) * (k == 0 ? -1 : 2);
                    i64 radius = (sign[j] > 0 ? 2 : 1) * cap;
                    r[t] = int(1000000 * term + 2 * radius * (t < 3 || t == 3 * j - 4));
                }
                int g = 0;
                for (int x : r)
                    g = gcd(g, x);
                assert(g > 0);
                for (int &x : r)
                    x /= g;
                p.split(r);
            }
    }
    // First do H_{ji}, then the parent cycle raised to the power turn.
    void move(const Track &in, Track &out, int i, int j, int turn = 0) {
        assert(&in != &out);
        int h = inverse[i][in.anchor];
        out.anchor = (apply[j][h] + turn) % 3;
        Triple r, w{}, a;
        w[h]++;
        w[0]--;
        i64 d = angle[j] - angle[i];
        I M = 0;
        int dest[3];
        for (int k = 0; k < 3; k++) {
            int from = apply[i][k], to = (apply[j][k] + turn) % 3;
            dest[k] = to;
            out.owner[to] = in.owner[from];
            r[k] = in.center[from] - shift[i][k];
            M = max(M, max(-in.below[k], in.above[k]));
        }
        for (int k = 0; k < 3; k++) {
            int u = (k + 2) % 3, v = (k + 1) % 3;
            out.center[dest[k]] = r[k] + shift[j][k] + d * (w[u] - w[v]);
            a[k] = 2 * (r[u] - r[v]) - 3 * d * w[k];
        }
        assert(size3(out.center) < 80 * B && size3(a) < 400 * B);
        i64 rad = domain.span[i][j];
        out.error =
            in.error + ceildiv(I(1000) * rad * M +
                                   I(rad) * rad * (1733 * size3(r) + 1000 * (h ? abs(d) : 0)),
                               I(1000) * K * K);
        out.below = {};
        out.above = {};
        for (int l = 0; l < domain.n; l++) {
            i64 t = domain.delta[i][j][l];
            for (int k = 0; k < 3; k++) {
                int to = dest[k];
                I extra = out.extra[l][to] = in.extra[l][apply[i][k]] + I(a[k]) * t;
                out.below[to] = min(out.below[to], extra);
                out.above[to] = max(out.above[to], extra);
            }
        }
    }
    size_t pos;
    int digit() {
        assert(pos < word.size());
        int d = word[pos++] - '0';
        assert(d >= 0 && d < 5);
        return d;
    }
    i64 lower[2], upper[2], tight;
    bool fixed, nominal;
    i64 bound(const Track &x, int k, int r) {
        i64 b = r * x.center[k];
        if (!nominal)
            b -= x.error + ceildiv(r > 0 ? -x.below[k] : x.above[k], 2 * K);
        return b;
    }
    void inside(const Track &x) {
        for (int k : {0, 1, 2}) {
            i64 b = bound(x, k, 1);
            if (k == x.anchor)
                tight = min(tight, b + 1000 * B / top);
            else if (fixed)
                tight = min(tight, b);
            else {
                int t = x.owner[k];
                assert(t < 2);
                lower[t] = max(lower[t], -b);
            }
        }
    }
    void exclude(const Track &x, int i, int level) {
        assert(level <= 2 && pos < word.size());
        char tag = word[pos++];
        Track y;
        if (tag == 'M' || tag == 'X') {
            int j = digit(), k = digit(), s;
            if (tag == 'M') {
                assert(j <= 1 && k != j);
                move(x, y, i, k, j + 1);
                s = 1 - j;
            } else {
                s = digit();
                assert(j != k);
                Track mid;
                move(x, mid, i, j);
                move(mid, y, k, s);
                inside(y);
            }
            for (int r = 0; r < 5; r++)
                if (r != s)
                    exclude(y, r, level + 1);
        } else {
            assert(tag >= 'a' && tag <= 'j');
            int j = (tag - 'a') / 2;
            int index = (x.anchor + 1 + (tag - 'a') % 2) % 3;
            int k = apply[j][inverse[i][index]];
            move(x, y, i, j);
            i64 b = bound(y, k, -1);
            if (fixed)
                tight = min(tight, b);
            else {
                int t = y.owner[k];
                assert(t < 2);
                upper[t] = min(upper[t], b);
            }
        }
    }
    bool test(const Grid &g) {
        load(g);
        fixed = word[0] == 'T';
        assert(word.size() >= 3 && (fixed || word[0] == 'W'));
        int h = word[1] - '0', u = (h + 1) % 3, v = (h + 2) % 3;
        assert(h >= 0 && h < 3 && (!fixed || h != 1));
        Track x{};
        x.anchor = h;
        x.owner[h] = 2;
        x.owner[u] = 0;
        x.owner[v] = 1;
        // A wide interval in one slot can harm the margin in the other.
        // Try displacements on both sides of its midpoint if necessary.
        constexpr int choices[] = {50, 50, 50, 50, 50, 45, 45, 55, 55, 32, 32,
                                   68, 68, 17, 17, 83, 83, 5,  5,  95, 95};
        for (int pass = 0; pass < (fixed ? 1 : int(size(choices))); pass++) {
            wordSteps++;
            nominal = pass == 0 && !fixed;
            lower[0] = lower[1] = -100 * B;
            upper[0] = upper[1] = 10 * B;
            tight = 10 * B;
            pos = 2;
            if (fixed)
                exclude(x, h, 0);
            else {
                inside(x);
                for (int i = 0; i < 5; i++)
                    exclude(x, i, 0);
                tight = min({tight, -lower[0], -lower[1], upper[0], upper[1]});
            }
            assert(pos == word.size());
            if (!nominal && tight > safety) {
                margin = min(margin, tight);
                return true;
            }
            if (!fixed) {
                for (int k = 0; k < 2; k++) {
                    x.center[k == 0 ? u : v] +=
                        lower[k] +
                        min<i64>(24 * B / 100, upper[k] - lower[k]) * choices[pass] / 100;
                }
                x.center[h] = -x.center[u] - x.center[v];
                assert(size3(x.center) <= 40 * B);
            }
        }
        return false;
    }
    void visit(Poly p) {
        assert(cin >> word);
        if (word == "H") {
            Row r;
            for (int &x : r)
                assert(cin >> x);
            Poly q;
            p.split(r, &q);
            cuts++;
            visit(std::move(q));
            visit(std::move(p));
        } else {
            assert(!p.a.empty() && word != "E");
            domain.build(p, top, cap, sign);
            largest = max(largest, domain.n);
            leaves++;
            if (mutate && leaves == 1)
                word = "T0a";
            for (auto &v : p.a) {
                ++checked;
                cornerTests += domain.n;
                if (!test(v.u)) {
                    cerr << "Failed " << leaves << " " << checked << " " << word << endl;
                    for (auto x : v.u)
                        cerr << x << " ";
                    cerr << endl;
                    assert(false);
                }
            }
        }
    }
    array<int, 4> run(int mode) {
        int x, y, m, n;
        assert(cin >> x >> y >> m >> n >> cap >> top);
        assert(2 <= x && x < y && x != 3 && 4 <= y && y <= 5 && abs(m) == 1 && abs(n) == 1);
        bool tough = x == 2 && y == 5 && m == -1 && n == 1;
        if (mode == 2)
            assert(tough && top == 143 && cap == 14000);
        else
            assert(top == 180 && cap == (tough ? 7000 : 13500));
        int maps[5] = {0, 1, 3, x, y};
        sign = {0, 0, -1, (x < 3 ? m : -m), -n};
        for (int i = 0; i < 5; i++)
            for (int k = 0; k < 3; k++) {
                int j = (maps[i] % 3 + (maps[i] < 3 ? k : 3 - k)) % 3;
                apply[i][k] = j;
                inverse[i][j] = k;
            }
        Poly p;
        p.start();
        root(p);
        visit(std::move(p));
        return {x, y, m, n};
    }
};
int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc == 2 || argc == 3);
    int mode = stoi(argv[1]);
    assert(mode >= 0 && mode <= 2);
    if (argc == 3) {
        assert(string(argv[2]) == "--mutate");
        mutate = true;
    }
    string t;
    set<array<int, 4>> keys;
    while (cin >> t) {
        assert(t == "R");
        Trial t;
        auto key = t.run(mode);
        assert(keys.insert(key).second);
        cout << "Roots " << keys.size() << " leaves " << leaves << " vertices " << checked
             << " corner_pairs " << cornerTests << " largest " << largest << " margin "
             << margin << " attempts " << wordSteps << endl;
    }
    assert(cin.eof() && keys.size() == (mode == 0 ? 12 : 1));
    assert(leaves == cuts + int(keys.size()));
}
