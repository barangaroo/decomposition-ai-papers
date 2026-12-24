/*
 * Exact Rigorous Classification & Orbit Decomposition of ALL [10, 5, >=5]_4 Linear Codes
 * Zero floating-point arithmetic; 100% exact GF(4) and integer arithmetic.
 *
 * Outputs (written to the directory passed as argv[1], default "."):
 *   - classes.json                  : Complete structured JSON of all 4 classes, groups, invariants,
 *                                     orbit summaries, and 3-mode intersection statistics.
 *   - summary.txt                   : Complete human-readable mathematical report & tables.
 *   - mi_pair_orbits_ordered.txt    : All 55,054 ordered semilinear MI pair orbit reps (sum = 561,272).
 *   - mi_pair_orbits_unordered.txt  : All 28,318 unordered semilinear+transpose MI pair orbit reps.
 */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using namespace std;

// Exact GF(4) = F_2[x]/(x^2 + x + 1): 0=0, 1=1, 2=omega, 3=omega^2=omega+1
static constexpr uint8_t mul4[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t inv4[4] = {0, 1, 3, 2};
static constexpr uint8_t frob4[4] = {0, 1, 3, 2};

using Mat5x5 = array<array<uint8_t, 5>, 5>;
using Mat5x10 = array<array<uint8_t, 10>, 5>;
using Perm10 = array<int, 10>;

static int fact10_tbl[11];

Perm10 compose(const Perm10 &a, const Perm10 &b) {
    Perm10 r;
    for (int i = 0; i < 10; i++) r[i] = a[b[i]];
    return r;
}

Perm10 invert(const Perm10 &a) {
    Perm10 r;
    for (int i = 0; i < 10; i++) r[a[i]] = i;
    return r;
}

int perm_to_id(const Perm10 &p) {
    int id = 0, used_mask = 0;
    for (int i = 0; i < 10; i++) {
        int smaller = __builtin_popcount(((1 << p[i]) - 1) & ~used_mask);
        id += smaller * fact10_tbl[9 - i];
        used_mask |= (1 << p[i]);
    }
    return id;
}

int perm_order(const Perm10 &p) {
    Perm10 cur = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
    for (int k = 1; k <= 120; k++) {
        cur = compose(cur, p);
        bool is_id = true;
        for (int i = 0; i < 10; i++) if (cur[i] != i) is_id = false;
        if (is_id) return k;
    }
    assert(false);
    return -1;
}

int griesmer(int q, int k, int d) {
    int s = 0;
    long long qi = 1;
    for (int i = 0; i < k; i++) {
        s += static_cast<int>((d + qi - 1) / qi);
        qi *= q;
    }
    return s;
}

int gf4_rank(vector<vector<uint8_t>> M) {
    int nr = static_cast<int>(M.size());
    int nc = static_cast<int>(M[0].size());
    int rk = 0;
    for (int c = 0; c < nc && rk < nr; c++) {
        int pv = -1;
        for (int r = rk; r < nr; r++) if (M[r][c]) { pv = r; break; }
        if (pv == -1) continue;
        swap(M[rk], M[pv]);
        uint8_t ip = inv4[M[rk][c]];
        for (int j = c; j < nc; j++) M[rk][j] = mul4[M[rk][j]][ip];
        for (int r = 0; r < nr; r++) {
            if (r != rk && M[r][c]) {
                uint8_t f = M[r][c];
                for (int j = c; j < nc; j++) M[r][j] ^= mul4[f][M[rk][j]];
            }
        }
        rk++;
    }
    return rk;
}

int rref_5x10(Mat5x10 &M, array<int, 5> &piv_cols) {
    int rk = 0;
    piv_cols.fill(-1);
    for (int c = 0; c < 10 && rk < 5; c++) {
        int pv = -1;
        for (int r = rk; r < 5; r++) if (M[r][c]) { pv = r; break; }
        if (pv == -1) continue;
        swap(M[rk], M[pv]);
        uint8_t ip = inv4[M[rk][c]];
        for (int j = c; j < 10; j++) M[rk][j] = mul4[M[rk][j]][ip];
        for (int r = 0; r < 5; r++) {
            if (r != rk && M[r][c]) {
                uint8_t f = M[r][c];
                for (int j = c; j < 10; j++) M[r][j] ^= mul4[f][M[rk][j]];
            }
        }
        piv_cols[rk++] = c;
    }
    return rk;
}

Mat5x10 canonical_rref(Mat5x10 G) {
    array<int, 5> piv;
    int rk = rref_5x10(G, piv);
    assert(rk == 5);
    return G;
}

Mat5x10 dual_matrix(const Mat5x10 &G) {
    Mat5x10 R = G;
    array<int, 5> piv;
    int rk = rref_5x10(R, piv);
    assert(rk == 5);
    bool is_piv[10] = {};
    for (int i = 0; i < 5; i++) is_piv[piv[i]] = true;
    int non_piv[5], np = 0;
    for (int c = 0; c < 10; c++) if (!is_piv[c]) non_piv[np++] = c;
    assert(np == 5);
    Mat5x10 H{};
    for (int i = 0; i < 5; i++) {
        H[i][non_piv[i]] = 1;
        for (int r = 0; r < 5; r++) H[i][piv[r]] = R[r][non_piv[i]];
    }
    for (int r = 0; r < 5; r++) {
        for (int s = 0; s < 5; s++) {
            uint8_t dot = 0;
            for (int c = 0; c < 10; c++) dot ^= mul4[G[r][c]][H[s][c]];
            assert(dot == 0);
        }
    }
    return canonical_rref(H);
}

Mat5x10 frob_matrix(const Mat5x10 &G) {
    Mat5x10 F{};
    for (int r = 0; r < 5; r++)
        for (int c = 0; c < 10; c++)
            F[r][c] = frob4[G[r][c]];
    return F;
}

// Left action: (pi . (d odot u))_{pi[j]} = d[j] * u[j]
Mat5x10 apply_mon_map(const Mat5x10 &G, const Perm10 &pi, const array<uint8_t, 10> &d) {
    Mat5x10 out{};
    for (int r = 0; r < 5; r++)
        for (int j = 0; j < 10; j++)
            out[r][pi[j]] = mul4[d[j]][G[r][j]];
    return out;
}

Mat5x10 apply_perm(const Mat5x10 &G, const Perm10 &pi) {
    Mat5x10 out{};
    for (int r = 0; r < 5; r++)
        for (int j = 0; j < 10; j++)
            out[r][pi[j]] = G[r][j];
    return out;
}

Mat5x10 sys_to_G(const Mat5x5 &P) {
    Mat5x10 G{};
    for (int i = 0; i < 5; i++) {
        G[i][i] = 1;
        for (int j = 0; j < 5; j++) G[i][5 + j] = P[i][j];
    }
    return G;
}

int min_weight(const Mat5x10 &G) {
    int best = 11;
    for (int mask = 1; mask < 1024; mask++) {
        uint8_t v[10] = {};
        for (int r = 0; r < 5; r++) {
            uint8_t cr = (mask >> (2 * r)) & 3;
            if (!cr) continue;
            for (int c = 0; c < 10; c++) if (G[r][c]) v[c] ^= mul4[cr][G[r][c]];
        }
        int w = 0;
        for (int c = 0; c < 10; c++) if (v[c]) w++;
        if (w < best) best = w;
    }
    return best;
}

struct CodeInfo {
    Mat5x10 G;
    Mat5x10 H;
    array<int, 11> wdist{};
    vector<int> S5;
    array<bool, 1024> inS5{};
    array<int, 10> pdeg{};
    array<array<int, 10>, 10> pairdeg{};
    array<vector<int>, 10> by_max;
    int self_comp_cnt = 0;
    vector<int> sorted_pdeg;
    vector<int> sorted_pairdeg;
    vector<int> inv_key;
};

CodeInfo analyze_code(const Mat5x10 &G) {
    CodeInfo info;
    info.G = G;
    info.H = dual_matrix(G);
    info.wdist.fill(0);
    info.inS5.fill(false);
    info.pdeg.fill(0);
    for (auto &row : info.pairdeg) row.fill(0);

    for (int mask = 0; mask < 1024; mask++) {
        uint8_t v[10] = {};
        for (int r = 0; r < 5; r++) {
            uint8_t cr = (mask >> (2 * r)) & 3;
            if (!cr) continue;
            for (int c = 0; c < 10; c++) if (G[r][c]) v[c] ^= mul4[cr][G[r][c]];
        }
        int w = 0, s = 0;
        for (int c = 0; c < 10; c++) if (v[c]) { w++; s |= (1 << c); }
        info.wdist[w]++;
        if (w == 5 && !info.inS5[s]) {
            info.inS5[s] = true;
            info.S5.push_back(s);
        }
    }
    sort(info.S5.begin(), info.S5.end());
    for (int b : info.S5) {
        if (info.inS5[0x3FF ^ b]) info.self_comp_cnt++;
        int mx = 31 - __builtin_clz(b);
        info.by_max[mx].push_back(b);
        for (int i = 0; i < 10; i++) if ((b >> i) & 1) {
            info.pdeg[i]++;
            for (int j = i + 1; j < 10; j++) if ((b >> j) & 1) {
                info.pairdeg[i][j]++;
                info.pairdeg[j][i]++;
            }
        }
    }
    info.sorted_pdeg.assign(info.pdeg.begin(), info.pdeg.end());
    sort(info.sorted_pdeg.begin(), info.sorted_pdeg.end());
    for (int i = 0; i < 10; i++)
        for (int j = i + 1; j < 10; j++)
            info.sorted_pairdeg.push_back(info.pairdeg[i][j]);
    sort(info.sorted_pairdeg.begin(), info.sorted_pairdeg.end());

    info.inv_key.assign(info.wdist.begin(), info.wdist.end());
    info.inv_key.push_back(static_cast<int>(info.S5.size()));
    info.inv_key.push_back(info.self_comp_cnt);
    info.inv_key.insert(info.inv_key.end(), info.sorted_pdeg.begin(), info.sorted_pdeg.end());
    info.inv_key.insert(info.inv_key.end(), info.sorted_pairdeg.begin(), info.sorted_pairdeg.end());
    return info;
}

vector<array<uint8_t, 10>> solve_diag_scalings(const CodeInfo &A, const CodeInfo &B, const Perm10 &pi) {
    uint8_t M[25][10];
    for (int r = 0; r < 5; r++)
        for (int s = 0; s < 5; s++)
            for (int j = 0; j < 10; j++)
                M[r * 5 + s][j] = mul4[A.G[r][j]][B.H[s][pi[j]]];

    int rk = 0, piv_col[10];
    bool is_piv[10] = {};
    for (int c = 0; c < 10 && rk < 25; c++) {
        int pv = -1;
        for (int r = rk; r < 25; r++) if (M[r][c]) { pv = r; break; }
        if (pv == -1) continue;
        if (pv != rk) for (int j = c; j < 10; j++) swap(M[rk][j], M[pv][j]);
        uint8_t ip = inv4[M[rk][c]];
        for (int j = c; j < 10; j++) M[rk][j] = mul4[M[rk][j]][ip];
        for (int r = 0; r < 25; r++) {
            if (r != rk && M[r][c]) {
                uint8_t f = M[r][c];
                for (int j = c; j < 10; j++) M[r][j] ^= mul4[f][M[rk][j]];
            }
        }
        piv_col[rk++] = c;
        is_piv[c] = true;
    }
    int nullity = 10 - rk;
    if (nullity == 0) return {};

    vector<int> free_cols;
    for (int c = 0; c < 10; c++) if (!is_piv[c]) free_cols.push_back(c);

    vector<array<uint8_t, 10>> basis(nullity);
    for (int b = 0; b < nullity; b++) {
        basis[b].fill(0);
        int fc = free_cols[b];
        basis[b][fc] = 1;
        for (int i = 0; i < rk; i++) basis[b][piv_col[i]] = M[i][fc];
    }

    vector<array<uint8_t, 10>> res;
    int total = 1 << (2 * nullity);
    for (int mask = 1; mask < total; mask++) {
        array<uint8_t, 10> d{};
        for (int b = 0; b < nullity; b++) {
            uint8_t cb = (mask >> (2 * b)) & 3;
            if (!cb) continue;
            for (int j = 0; j < 10; j++) d[j] ^= mul4[cb][basis[b][j]];
        }
        if (d[0] != 1) continue;
        bool ok = true;
        for (int j = 0; j < 10; j++) if (d[j] == 0) { ok = false; break; }
        if (!ok) continue;
        // Direct verification via RREF equality.
        assert(canonical_rref(apply_mon_map(A.G, pi, d)) == canonical_rref(B.G));
        res.push_back(d);
    }
    return res;
}

struct MonMap {
    Perm10 pi;
    array<uint8_t, 10> d;
};

vector<MonMap> find_monomial_maps(const CodeInfo &A, const CodeInfo &B, bool find_all, int *s5_iso_cnt = nullptr) {
    if (s5_iso_cnt) *s5_iso_cnt = 0;
    if (A.inv_key != B.inv_key) return {};

    vector<MonMap> maps;
    Perm10 pi{};
    bool used[10] = {};

    function<void(int)> dfs = [&](int k) {
        if (!find_all && !maps.empty()) return;
        if (k == 10) {
            if (s5_iso_cnt) (*s5_iso_cnt)++;
            auto ds = solve_diag_scalings(A, B, pi);
            for (const auto &d : ds) {
                maps.push_back({pi, d});
                if (!find_all) return;
            }
            return;
        }
        for (int v = 0; v < 10; v++) {
            if (used[v] || B.pdeg[v] != A.pdeg[k]) continue;
            bool ok = true;
            for (int i = 0; i < k; i++) if (B.pairdeg[pi[i]][v] != A.pairdeg[i][k]) { ok = false; break; }
            if (!ok) continue;
            pi[k] = v;
            for (int b : A.by_max[k]) {
                int nb = 0;
                for (int i = 0; i <= k; i++) if ((b >> i) & 1) nb |= (1 << pi[i]);
                if (!B.inS5[nb]) { ok = false; break; }
            }
            if (!ok) continue;
            used[v] = true;
            dfs(k + 1);
            used[v] = false;
            if (!find_all && !maps.empty()) return;
        }
    };
    dfs(0);
    return maps;
}

struct GroupAnalysis {
    int order = 0;
    bool abelian = true;
    int center_size = 0;
    int comm_size = 0;
    map<int, int> order_dist;
    string name;
};

GroupAnalysis analyze_perm_group(const vector<Perm10> &G) {
    GroupAnalysis ga;
    ga.order = static_cast<int>(G.size());
    set<Perm10> gset(G.begin(), G.end());
    for (const auto &x : G) {
        ga.order_dist[perm_order(x)]++;
        for (const auto &y : G) assert(gset.count(compose(x, y)));
    }
    // Center
    for (const auto &x : G) {
        bool central = true;
        for (const auto &y : G) {
            if (compose(x, y) != compose(y, x)) { central = false; ga.abelian = false; break; }
        }
        if (central) ga.center_size++;
    }
    // Commutator subgroup (closure of {x y x^-1 y^-1})
    set<Perm10> comm;
    Perm10 id = {0,1,2,3,4,5,6,7,8,9};
    comm.insert(id);
    for (const auto &x : G)
        for (const auto &y : G)
            comm.insert(compose(compose(x, y), compose(invert(x), invert(y))));
    bool changed = true;
    while (changed) {
        changed = false;
        vector<Perm10> cur(comm.begin(), comm.end());
        for (const auto &a : cur)
            for (const auto &b : cur)
                if (comm.insert(compose(a, b)).second) changed = true;
    }
    ga.comm_size = static_cast<int>(comm.size());

    if (ga.order == 4 && ga.abelian && ga.order_dist[4] == 2) ga.name = "C_4";
    else if (ga.order == 5) ga.name = "C_5";
    else if (ga.order == 8 && ga.abelian && ga.order_dist[8] == 4) ga.name = "C_8";
    else if (ga.order == 8 && !ga.abelian && ga.order_dist[2] == 1 && ga.order_dist[4] == 6 && ga.center_size == 2 && ga.comm_size == 2) ga.name = "Q_8";
    else if (ga.order == 10 && ga.abelian && ga.order_dist[10] == 4) ga.name = "C_10";
    else if (ga.order == 10 && !ga.abelian && ga.order_dist[2] == 5 && ga.order_dist[5] == 4) ga.name = "D_5";
    else if (ga.order == 16 && !ga.abelian && ga.order_dist[2] == 5 && ga.order_dist[4] == 6 && ga.order_dist[8] == 4 && ga.center_size == 2 && ga.comm_size == 4) ga.name = "SD_16";
    else ga.name = "UNKNOWN";
    assert(ga.name != "UNKNOWN");
    return ga;
}

struct SysEnumResult {
    long long nodes = 0;
    int all_rows_cnt = 0;
    map<array<uint8_t, 5>, int> r1_orb_cnt;
    vector<Mat5x5> solutions;
    vector<array<uint8_t, 5>> sol_r1;
    vector<int> row1_orbit_sizes;
};

SysEnumResult enumerate_systematic(bool use_frob_on_row1) {
    SysEnumResult out;
    uint8_t P[5][5] = {};
    P[0][0] = 0;
    for (int j = 1; j < 5; j++) P[0][j] = 1;

    vector<array<uint8_t, 5>> all_rows;
    for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++)
    for (int c = 0; c < 4; c++)
    for (int d = 0; d < 4; d++) {
        int arr[5] = {1, a, b, c, d};
        int nz = 0;
        for (int j = 0; j < 5; j++) if (arr[j]) nz++;
        if (nz < 4) continue;
        bool ok = true;
        for (int s = 1; s <= 3; s++) {
            int w = 1;
            for (int j = 1; j < 5; j++) if ((arr[j] ^ s) != 0) w++;
            if (w < 3) { ok = false; break; }
        }
        if (ok) all_rows.push_back({1, (uint8_t)a, (uint8_t)b, (uint8_t)c, (uint8_t)d});
    }
    out.all_rows_cnt = static_cast<int>(all_rows.size());

    for (auto r : all_rows) {
        auto r0 = r;
        sort(r0.begin() + 1, r0.end());
        auto canon = r0;
        if (use_frob_on_row1) {
            auto rf = r;
            for (int j = 1; j < 5; j++) rf[j] = frob4[rf[j]];
            sort(rf.begin() + 1, rf.end());
            canon = min(r0, rf);
        }
        out.r1_orb_cnt[canon]++;
    }
    int r1_sum = 0;
    for (const auto &[k, cnt] : out.r1_orb_cnt) r1_sum += cnt;
    assert(r1_sum == out.all_rows_cnt);

    struct Combo { uint8_t v[5]; uint8_t lhs_wt; };

    function<void(int, const vector<Combo>&, const vector<array<uint8_t, 5>>&, const array<uint8_t, 5>&, int)> backtrack =
        [&](int r, const vector<Combo> &combos, const vector<array<uint8_t, 5>> &cand_rows,
            const array<uint8_t, 5> &r1, int orb_sz) {
            out.nodes++;
            if (r == 5) {
                Mat5x5 sol{};
                for (int i = 0; i < 5; i++)
                    for (int j = 0; j < 5; j++)
                        sol[i][j] = P[i][j];
                out.solutions.push_back(sol);
                out.sol_r1.push_back(r1);
                out.row1_orbit_sizes.push_back(orb_sz);
                return;
            }
            int col_zeros[5] = {};
            for (int i = 0; i < r; i++)
                for (int j = 0; j < 5; j++)
                    if (P[i][j] == 0) col_zeros[j]++;

            vector<array<uint8_t, 5>> next_cands;
            for (const auto &row : cand_rows) {
                if (r >= 3) {
                    array<uint8_t, 5> prev;
                    for (int j = 0; j < 5; j++) prev[j] = P[r - 1][j];
                    if (row < prev) continue;
                }
                bool ok = true;
                for (int j = 1; j < 5; j++) {
                    if (row[j] == 0 && col_zeros[j] >= 1) { ok = false; break; }
                }
                if (!ok) continue;
                for (const auto &cb : combos) {
                    int need = 5 - (cb.lhs_wt + 1);
                    if (need <= 0) continue;
                    for (int s = 1; s <= 3; s++) {
                        int w = 0;
                        for (int j = 0; j < 5; j++) if ((cb.v[j] ^ mul4[s][row[j]]) != 0) w++;
                        if (w < need) { ok = false; break; }
                    }
                    if (!ok) break;
                }
                if (ok) next_cands.push_back(row);
            }

            for (const auto &row : next_cands) {
                for (int j = 0; j < 5; j++) P[r][j] = row[j];
                vector<Combo> new_combos = combos;
                for (int s = 1; s <= 3; s++) {
                    Combo nc;
                    nc.lhs_wt = 1;
                    for (int j = 0; j < 5; j++) nc.v[j] = mul4[s][row[j]];
                    new_combos.push_back(nc);
                }
                for (const auto &cb : combos) {
                    if (cb.lhs_wt >= 4) continue;
                    for (int s = 1; s <= 3; s++) {
                        Combo nc;
                        nc.lhs_wt = cb.lhs_wt + 1;
                        for (int j = 0; j < 5; j++) nc.v[j] = cb.v[j] ^ mul4[s][row[j]];
                        new_combos.push_back(nc);
                    }
                }
                backtrack(r + 1, new_combos, next_cands, r1, orb_sz);
            }
        };

    for (const auto &[r1, orb_sz] : out.r1_orb_cnt) {
        for (int j = 0; j < 5; j++) P[1][j] = r1[j];
        vector<Combo> combos;
        for (int s0 = 0; s0 < 4; s0++)
        for (int s1 = 0; s1 < 4; s1++) {
            if (!s0 && !s1) continue;
            Combo cb;
            cb.lhs_wt = static_cast<uint8_t>((s0 != 0) + (s1 != 0));
            for (int j = 0; j < 5; j++) cb.v[j] = mul4[s0][P[0][j]] ^ mul4[s1][P[1][j]];
            combos.push_back(cb);
        }
        backtrack(2, combos, all_rows, r1, orb_sz);
    }
    return out;
}

int dim_W(const Mat5x10 &G1, const Mat5x10 &G2) {
    vector<vector<uint8_t>> M(25, vector<uint8_t>(10));
    for (int r = 0; r < 5; r++)
        for (int s = 0; s < 5; s++)
            for (int c = 0; c < 10; c++)
                M[r * 5 + s][c] = mul4[G1[r][c]][G2[s][c]];
    return gf4_rank(M);
}

string json_mat5x10(const Mat5x10 &M) {
    ostringstream os;
    os << "[";
    for (int r = 0; r < 5; r++) {
        os << "[";
        for (int c = 0; c < 10; c++) os << (int)M[r][c] << (c == 9 ? "]" : ",");
        if (r < 4) os << ",";
    }
    os << "]";
    return os.str();
}

template <typename T>
string json_arr10(const array<T, 10> &a) {
    ostringstream os;
    os << "[";
    for (int i = 0; i < 10; i++) os << (int)a[i] << (i == 9 ? "]" : ",");
    return os.str();
}

string json_vec_int(const vector<int> &v) {
    ostringstream os;
    os << "[";
    for (size_t i = 0; i < v.size(); i++) os << v[i] << (i + 1 == v.size() ? "]" : ",");
    return os.str();
}

int main(int argc, char **argv) {
    string out_dir = (argc >= 2) ? string(argv[1]) : string(".");

    fact10_tbl[0] = 1;
    for (int i = 1; i <= 10; i++) fact10_tbl[i] = fact10_tbl[i - 1] * i;
    const int FACT10 = fact10_tbl[10];      // 3,628,800
    const long long POW3_9 = 19683LL;
    const long long PM10_SIZE = static_cast<long long>(FACT10) * POW3_9;

    ostringstream report;
    report << "================================================================================\n";
    report << "EXACT CLASSIFICATION & ORBIT DECOMPOSITION OF ALL [10, 5, >=5]_4 LINEAR CODES\n";
    report << "================================================================================\n\n";

    // =========================================================================
    // PART 1: Griesmer Bound & Systematic Reduction Audit
    // =========================================================================
    assert(griesmer(4, 5, 6) == 11);
    for (int w = 1; w <= 4; w++) {
        int g = griesmer(4, 6 - w, 5);
        assert(g == 11 - w && g > 10 - w);
    }
    report << "1. GRIESMER BOUND & NMDS AUDIT\n";
    report << "   - g_4(5, 6) = 6 + 2 + 1 + 1 + 1 = 11 > 10  => every [10, 5, >=5]_4 code has d = 5.\n";
    report << "   - For w in {1,2,3,4}: g_4(6-w, 5) = 11 - w > 10 - w => no dual codeword of weight w.\n";
    report << "   - Since C^perp is [10, 5, >=5]_4, d(C^perp) = 5 as well: every [10,5,>=5]_4 code is NMDS.\n";
    report << "   - Consequence: S_5(C^perp) = S_5(C)^c = {[10]\\B : B in S_5(C)}.\n\n";

    auto res_semi = enumerate_systematic(true);
    auto res_mon = enumerate_systematic(false);
    assert(res_semi.solutions.size() == 9144);
    assert(res_semi.nodes == 16108);
    assert(res_mon.solutions.size() == 15048);
    assert(res_mon.nodes == 26557);

    // Directly verify d(C) == 5 and d(C^perp) == 5 on ALL 15,048 monomial systematic solutions
    for (const auto &P : res_mon.solutions) {
        Mat5x10 G = sys_to_G(P);
        assert(min_weight(G) == 5);
        assert(min_weight(dual_matrix(G)) == 5);
    }

    report << "2. SYSTEMATIC ENUMERATION AUDIT (100% LOSSLESS)\n";
    report << "   - Valid candidate rows (wt>=4, wt(row + s*row0)>=3): " << res_semi.all_rows_cnt << "\n";
    report << "   - Semilinear row1 reps (S_4 x Frob): " << res_semi.r1_orb_cnt.size() << " reps\n";
    for (const auto &[r1, cnt] : res_semi.r1_orb_cnt) {
        report << "       r1=(" << (int)r1[0] << "," << (int)r1[1] << "," << (int)r1[2] << ","
               << (int)r1[3] << "," << (int)r1[4] << ")  orbit_size=" << cnt << "\n";
    }
    report << "   - Semilinear systematic enum (classify_gf4_10_5_5.cpp): nodes=" << res_semi.nodes
           << ", solutions=" << res_semi.solutions.size() << "\n";
    report << "   - Monomial-only row1 reps (S_4 only): " << res_mon.r1_orb_cnt.size()
           << " reps, nodes=" << res_mon.nodes << ", solutions=" << res_mon.solutions.size() << "\n";
    report << "   - Direct min-weight check on all 15,048 solutions: 15,048/15,048 have d=5 and d^perp=5.\n\n";

    // =========================================================================
    // PART 2: Exact Monomial & Semilinear Equivalence Classification
    // =========================================================================
    vector<CodeInfo> reps;
    map<vector<int>, vector<int>> bucket_to_reps;
    vector<int> mon_raw_cnt;
    vector<long long> mon_norm_wt;

    for (size_t idx = 0; idx < res_mon.solutions.size(); idx++) {
        CodeInfo info = analyze_code(sys_to_G(res_mon.solutions[idx]));
        auto &bkt = bucket_to_reps[info.inv_key];
        int found = -1;
        for (int cid : bkt) {
            if (!find_monomial_maps(info, reps[cid], false).empty()) { found = cid; break; }
        }
        if (found == -1) {
            found = static_cast<int>(reps.size());
            reps.push_back(info);
            bkt.push_back(found);
            mon_raw_cnt.push_back(0);
            mon_norm_wt.push_back(0);
        }
        mon_raw_cnt[found]++;
        mon_norm_wt[found] += 6LL * res_mon.row1_orbit_sizes[idx];
    }

    const int K = static_cast<int>(reps.size());
    assert(K == 4);

    // Classify ALL 9,144 semilinear systematic solutions against the 4 exact monomial reps
    vector<int> semi9144_raw_cnt(K, 0);
    vector<long long> semi9144_norm_wt(K, 0);
    vector<map<array<uint8_t, 5>, int>> semi9144_by_r1(K);
    for (size_t idx = 0; idx < res_semi.solutions.size(); idx++) {
        CodeInfo info = analyze_code(sys_to_G(res_semi.solutions[idx]));
        auto &bkt = bucket_to_reps[info.inv_key];
        int found = -1;
        for (int cid : bkt) {
            if (!find_monomial_maps(info, reps[cid], false).empty()) { found = cid; break; }
        }
        assert(found != -1);
        semi9144_raw_cnt[found]++;
        semi9144_norm_wt[found] += 6LL * res_semi.row1_orbit_sizes[idx];
        semi9144_by_r1[found][res_semi.sol_r1[idx]]++;
    }
    int sum9144 = 0;
    for (int i = 0; i < K; i++) sum9144 += semi9144_raw_cnt[i];
    assert(sum9144 == 9144);

    // =========================================================================
    // PART 3: Exact Automorphisms, Duals, Frobenius Conjugates, & Orbit Sums
    // =========================================================================
    struct ClassFullData {
        CodeInfo info;
        int s5_aut_sz = 0;
        vector<MonMap> aut_mon;
        vector<MonMap> frob_maps; // maps bar(C) -> C
        vector<MonMap> dual_maps; // maps C^perp -> C
        vector<Perm10> perm_mon;
        vector<Perm10> perm_frob;
        vector<Perm10> perm_semi;
        GroupAnalysis grp_mon;
        GroupAnalysis grp_semi;
        int proj_diag_aut = 0;
        int frob_class = -1;
        int dual_class = -1;
        int rk_w_gg = 0;
        int rk_w_gbar = 0;
        int raw_mon_cnt = 0;
        int raw_9144_cnt = 0;
        long long norm_count = 0;
        long long distinct_codes_on_10 = 0;
    };

    vector<ClassFullData> classes(K);
    long long total_distinct_codes = 0;
    long long total_norm_matrices = 0;

    report << "3. EXACT EQUIVALENCE CLASSES (4 MONOMIAL = 4 SEMILINEAR CLASSES)\n\n";

    for (int i = 0; i < K; i++) {
        auto &cd = classes[i];
        cd.info = reps[i];
        cd.raw_mon_cnt = mon_raw_cnt[i];
        cd.raw_9144_cnt = semi9144_raw_cnt[i];

        // Verify S_5(C^perp) == S_5(C)^c explicitly.
        CodeInfo Cdual = analyze_code(cd.info.H);
        for (int b : cd.info.S5) assert(Cdual.inS5[0x3FF ^ b]);
        assert(Cdual.S5.size() == cd.info.S5.size());

        // Exact Aut_mon(M_i)
        cd.aut_mon = find_monomial_maps(cd.info, cd.info, true, &cd.s5_aut_sz);
        set<Perm10> sm;
        Perm10 id_p = {0,1,2,3,4,5,6,7,8,9};
        for (const auto &m : cd.aut_mon) {
            sm.insert(m.pi);
            if (m.pi == id_p) cd.proj_diag_aut++;
        }
        assert(cd.proj_diag_aut == 1);
        assert(sm.size() == cd.aut_mon.size());
        cd.perm_mon.assign(sm.begin(), sm.end());
        cd.grp_mon = analyze_perm_group(cd.perm_mon);

        // Frobenius conjugate bar(M_i)
        CodeInfo Cbar = analyze_code(frob_matrix(cd.info.G));
        for (int j = 0; j < K; j++) {
            auto fm = find_monomial_maps(Cbar, reps[j], true);
            if (!fm.empty()) {
                cd.frob_class = j;
                cd.frob_maps = std::move(fm);
                break;
            }
        }
        assert(cd.frob_class == i); // All 4 classes are self-conjugate.

        set<Perm10> sf;
        for (const auto &m : cd.frob_maps) {
            sf.insert(m.pi);
            assert(!sm.count(m.pi));
        }
        assert(sf.size() == cd.frob_maps.size());
        assert(sf.size() == sm.size());
        cd.perm_frob.assign(sf.begin(), sf.end());
        cd.perm_semi = cd.perm_mon;
        cd.perm_semi.insert(cd.perm_semi.end(), cd.perm_frob.begin(), cd.perm_frob.end());
        assert(static_cast<int>(cd.perm_semi.size()) == cd.s5_aut_sz);
        cd.grp_semi = analyze_perm_group(cd.perm_semi);

        // Euclidean dual M_i^perp
        for (int j = 0; j < K; j++) {
            auto dm = find_monomial_maps(Cdual, reps[j], true);
            if (!dm.empty()) {
                cd.dual_class = j;
                cd.dual_maps = std::move(dm);
                break;
            }
        }
        assert(cd.dual_class == i); // All 4 classes are monomially self-dual.
        assert(cd.dual_maps.size() == cd.aut_mon.size());

        // Bilinear ranks
        cd.rk_w_gg = dim_W(cd.info.G, cd.info.G);
        cd.rk_w_gbar = dim_W(cd.info.G, frob_matrix(cd.info.G));
        assert(cd.rk_w_gg == 10 && cd.rk_w_gbar == 10);

        // Exact Orbit-Stabilizer identities
        long long paut_mon = static_cast<long long>(cd.aut_mon.size());
        assert((43200LL * static_cast<long long>(cd.info.S5.size())) % paut_mon == 0);
        cd.norm_count = (43200LL * static_cast<long long>(cd.info.S5.size())) / paut_mon;
        assert(cd.norm_count == mon_norm_wt[i]);
        assert(cd.norm_count == semi9144_norm_wt[i]);

        assert(PM10_SIZE % paut_mon == 0);
        cd.distinct_codes_on_10 = PM10_SIZE / paut_mon;
        total_distinct_codes += cd.distinct_codes_on_10;
        total_norm_matrices += cd.norm_count;

        report << "--- Class M_" << i << " ---\n";
        report << "  |S_5| = " << cd.info.S5.size() << ",  |S_5 cap S_5^c| = " << cd.info.self_comp_cnt
               << ",  |Aut(S_5)| = " << cd.s5_aut_sz << "\n";
        report << "  Weight distribution: ";
        for (int w = 0; w <= 10; w++) if (cd.info.wdist[w]) report << w << ":" << cd.info.wdist[w] << " ";
        report << "\n  S_5 point degrees:  " << json_vec_int(cd.info.sorted_pdeg) << "\n";
        report << "  |PAut_mon| = " << cd.grp_mon.order << " (" << cd.grp_mon.name << "),  "
               << "|Aut_mon| = " << 3 * cd.grp_mon.order << ",  "
               << "induced S_10 subgroup = " << cd.perm_mon.size() << ",  "
               << "diag aut = 3 (proj = 1)\n";
        report << "  |PAut_semi| = " << cd.grp_semi.order << " (" << cd.grp_semi.name << "),  "
               << "|Aut_semi| = " << 3 * cd.grp_semi.order << "  (self-conjugate: bar(M_" << i << ") ~_mon M_" << i << ")\n";
        report << "  Euclidean dual M_" << i << "^perp ~_mon M_" << cd.dual_class
               << " (monomially self-dual); dim W(G,G) = " << cd.rk_w_gg
               << ", dim W(G,bar(G)) = " << cd.rk_w_gbar << "\n";
        report << "  Distinct [10,5,5]_4 codes on [10] in M_" << i << ": " << cd.distinct_codes_on_10 << "\n";
        report << "  Normalized systematic matrices |N(M_" << i << ")| = " << cd.norm_count
               << " (raw_mon=" << cd.raw_mon_cnt << ", raw_9144=" << cd.raw_9144_cnt << ")\n";
        report << "  Generator matrix G_" << i << " (5x10):\n";
        for (int r = 0; r < 5; r++) {
            report << "    ";
            for (int c = 0; c < 10; c++) report << (int)cd.info.G[r][c] << (c == 9 ? "\n" : " ");
        }
        report << "  Parity-check matrix H_" << i << " (5x10):\n";
        for (int r = 0; r < 5; r++) {
            report << "    ";
            for (int c = 0; c < 10; c++) report << (int)cd.info.H[r][c] << (c == 9 ? "\n" : " ");
        }
        report << "  Sample Frobenius witness (bar(M_" << i << ") -> M_" << i << "): "
               << "pi=" << json_arr10(cd.frob_maps[0].pi) << " d=" << json_arr10(cd.frob_maps[0].d) << "\n";
        report << "  Sample Dual witness (M_" << i << "^perp -> M_" << i << "): "
               << "pi=" << json_arr10(cd.dual_maps[0].pi) << " d=" << json_arr10(cd.dual_maps[0].d) << "\n\n";
    }

    report << "TOTAL distinct [10,5,5]_4 codes on [10]: " << total_distinct_codes << "\n";
    report << "TOTAL normalized systematic matrices |N|: " << total_norm_matrices
           << "  (sum of raw_9144 = 9,144; sum of raw_mon = 15,048)\n\n";

    // Explicit matrix-level sanity check of our twisted Frobenius pair action.
    // Check that for every (a, b) and sample sigma, applying Frobenius + g (g in perm_frob[a]) + diag scalings
    // sends (M_a, sigma . M_b) to (M_a, (g * sigma * f_b^{-1}) . M_b) with identical rowspace.
    {
        Perm10 test_sig = {3, 7, 1, 9, 0, 5, 2, 8, 4, 6};
        for (int a = 0; a < K; a++) {
            const auto &gm = classes[a].frob_maps[0]; // gm.pi . (gm.d odot bar(M_a)) == M_a
            for (int b = 0; b < K; b++) {
                const auto &fb = classes[b].frob_maps[0]; // fb.pi . (fb.d odot bar(M_b)) == M_b
                // So bar(M_b) == fb.d^{-1} odot (fb.pi^{-1} . M_b)
                Mat5x10 C1_img = apply_mon_map(frob_matrix(classes[a].info.G), gm.pi, gm.d);
                assert(canonical_rref(C1_img) == canonical_rref(classes[a].info.G));

                // Mode 2 after Frobenius + gm.pi: gm.pi . test_sig . bar(M_b)
                Mat5x10 C2_after = apply_perm(frob_matrix(apply_perm(classes[b].info.G, test_sig)), gm.pi);
                // Should equal diag * ((gm.pi * test_sig * fb.pi^{-1}) . M_b)
                Perm10 target_perm = compose(compose(gm.pi, test_sig), invert(fb.pi));
                array<uint8_t, 10> d_fix{};
                Perm10 gs = compose(gm.pi, test_sig);
                // For coordinate j of bar(M_b): moved to gs[j] by gs, scaled by fb.d[j]^{-1}, so multiply slot gs[j] by fb.d[j]
                for (int j = 0; j < 10; j++) d_fix[gs[j]] = fb.d[j];
                Mat5x10 C2_fixed{};
                for (int r = 0; r < 5; r++)
                    for (int c = 0; c < 10; c++)
                        C2_fixed[r][c] = mul4[d_fix[c]][C2_after[r][c]];
                assert(canonical_rref(C2_fixed) == canonical_rref(apply_perm(classes[b].info.G, target_perm)));
            }
        }
    }

    // =========================================================================
    // PART 4: Exact Pair Orbit Decomposition & 2/3-Mode Support Intersection
    // =========================================================================
    int mask_to_5idx[1024];
    memset(mask_to_5idx, -1, sizeof(mask_to_5idx));
    int cnt5 = 0;
    for (int m = 0; m < 1024; m++) if (__builtin_popcount(m) == 5) mask_to_5idx[m] = cnt5++;
    assert(cnt5 == 252);

    uint8_t comp_mask[1024] = {};
    for (int a = 0; a < K; a++)
        for (int b : classes[a].info.S5)
            comp_mask[0x3FF ^ b] |= (1u << a);

    vector<Perm10> all_perms(FACT10);
    {
        Perm10 p = {0,1,2,3,4,5,6,7,8,9};
        int idx = 0;
        do { all_perms[idx++] = p; } while (next_permutation(p.begin(), p.end()));
        assert(idx == FACT10);
    }

    vector<vector<int>> lc_of_perm(K, vector<int>(FACT10, -1));
    vector<vector<int>> lc_rep_perm_id(K);
    vector<vector<uint8_t>> lc_mi_mask(K);

    for (int b = 0; b < K; b++) {
        int ab_sz = static_cast<int>(classes[b].perm_mon.size());
        int nb_cosets = 0;
        lc_rep_perm_id[b].reserve(FACT10 / ab_sz);
        lc_mi_mask[b].reserve(FACT10 / ab_sz);
        for (int pid = 0; pid < FACT10; pid++) {
            if (lc_of_perm[b][pid] != -1) continue;
            int cid = nb_cosets++;
            lc_rep_perm_id[b].push_back(pid);
            const Perm10 &sig = all_perms[pid];
            for (const Perm10 &u : classes[b].perm_mon) {
                int qid = perm_to_id(compose(sig, u));
                assert(lc_of_perm[b][qid] == -1);
                lc_of_perm[b][qid] = cid;
            }
            uint8_t hit = 0;
            for (int blk : classes[b].info.S5) {
                int nb = 0, tmp = blk;
                while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << sig[bit]); }
                hit |= comp_mask[nb];
                if (hit == 0xF) break;
            }
            lc_mi_mask[b].push_back(static_cast<uint8_t>(0xF ^ hit));
        }
        assert(nb_cosets == FACT10 / ab_sz);
    }

    struct OrbitRep {
        int a, b;
        int lc_id;
        Perm10 sig;
        int orb_sz;
        int dim_w;
    };

    struct PairStats {
        int a = 0, b = 0;
        int total_cosets = 0;
        int total_mon_orbits = 0;
        int total_semi_orbits = 0;
        int mi_cosets = 0;
        int mi_mon_orbits = 0;
        int mi_semi_orbits = 0;
        int mi_unord_orbits = 0; // for a==b, semilinear+transpose; for a<b, same as mi_semi_orbits
        map<int, int> mi_semi_orb_size_hist;
        map<int, int> mi_unord_dim_w_hist;
        int killed_by_3mode = 0;
        array<long long, 4> rep_triples_by_c{};
        array<long long, 4> full_triples_by_c{};
        vector<OrbitRep> ordered_reps;
        vector<OrbitRep> unordered_reps;
    };

    vector<PairStats> pstats(K * K);
    long long grand_total_cosets = 0, grand_total_mon_orbs = 0, grand_total_semi_orbs = 0;
    long long grand_mi_cosets = 0, grand_mi_mon_orbs = 0, grand_mi_semi_orbs = 0;
    long long grand_unord_mi_orbs = 0;
    long long grand_rep_triples = 0, grand_full_triples = 0;

    for (int a = 0; a < K; a++) {
        for (int b = 0; b < K; b++) {
            auto &ps = pstats[a * K + b];
            ps.a = a;
            ps.b = b;
            int N = static_cast<int>(lc_rep_perm_id[b].size());
            ps.total_cosets = N;
            const Perm10 fb_inv = invert(classes[b].frob_maps[0].pi);

            // (i) Monomial orbits under A_mon(M_a)
            vector<uint8_t> vis_m(N, 0);
            int mon_sum = 0, mi_mon_sum = 0;
            for (int cid = 0; cid < N; cid++) {
                if (vis_m[cid]) continue;
                bool is_mi = ((lc_mi_mask[b][cid] >> a) & 1) != 0;
                int sz = 0;
                const Perm10 &sig = all_perms[lc_rep_perm_id[b][cid]];
                for (const Perm10 &g : classes[a].perm_mon) {
                    int ncid = lc_of_perm[b][perm_to_id(compose(g, sig))];
                    assert((((lc_mi_mask[b][ncid] >> a) & 1) != 0) == is_mi);
                    if (!vis_m[ncid]) { vis_m[ncid] = 1; sz++; }
                }
                ps.total_mon_orbits++;
                mon_sum += sz;
                if (is_mi) { ps.mi_mon_orbits++; mi_mon_sum += sz; }
            }
            assert(mon_sum == N);

            // (ii) Semilinear orbits under A_semi(M_a) (monomial + Frobenius twisted.)
            vector<uint8_t> vis_s(N, 0);
            int semi_sum = 0, mi_semi_sum = 0;
            for (int cid = 0; cid < N; cid++) {
                if (vis_s[cid]) continue;
                bool is_mi = ((lc_mi_mask[b][cid] >> a) & 1) != 0;
                int sz = 0;
                const Perm10 &sig = all_perms[lc_rep_perm_id[b][cid]];
                for (const Perm10 &g : classes[a].perm_mon) {
                    int ncid = lc_of_perm[b][perm_to_id(compose(g, sig))];
                    assert((((lc_mi_mask[b][ncid] >> a) & 1) != 0) == is_mi);
                    if (!vis_s[ncid]) { vis_s[ncid] = 1; sz++; }
                }
                for (const Perm10 &g : classes[a].perm_frob) {
                    int ncid = lc_of_perm[b][perm_to_id(compose(compose(g, sig), fb_inv))];
                    assert((((lc_mi_mask[b][ncid] >> a) & 1) != 0) == is_mi);
                    if (!vis_s[ncid]) { vis_s[ncid] = 1; sz++; }
                }
                ps.total_semi_orbits++;
                semi_sum += sz;
                if (is_mi) {
                    ps.mi_semi_orbits++;
                    mi_semi_sum += sz;
                    ps.mi_semi_orb_size_hist[sz]++;
                    int dw = dim_W(classes[a].info.G, apply_perm(classes[b].info.G, sig));
                    ps.ordered_reps.push_back({a, b, cid, sig, sz, dw});
                }
            }
            assert(semi_sum == N);
            assert(mi_semi_sum == mi_mon_sum);
            ps.mi_cosets = mi_semi_sum;

            // (iii) Unordered orbits (a <= b; for a == b, explicit BFS closure under A_semi(M_a) + transpose.)
            if (a < b) {
                ps.mi_unord_orbits = ps.mi_semi_orbits;
                ps.unordered_reps = ps.ordered_reps;
                for (const auto &rep : ps.unordered_reps) ps.mi_unord_dim_w_hist[rep.dim_w]++;
            } else if (a == b) {
                vector<uint8_t> vis_t(N, 0);
                int trans_sum = 0;
                for (int cid = 0; cid < N; cid++) {
                    if (vis_t[cid] || !((lc_mi_mask[b][cid] >> a) & 1)) continue;
                    // Exact BFS closure under A_mon, A_frob, and inversion.
                    queue<int> q;
                    vis_t[cid] = 1;
                    q.push(cid);
                    int sz = 0;
                    while (!q.empty()) {
                        int u = q.front();
                        q.pop();
                        sz++;
                        const Perm10 &usig = all_perms[lc_rep_perm_id[b][u]];
                        // Inversion
                        int inv_cid = lc_of_perm[b][perm_to_id(invert(usig))];
                        assert(((lc_mi_mask[b][inv_cid] >> a) & 1) != 0);
                        if (!vis_t[inv_cid]) { vis_t[inv_cid] = 1; q.push(inv_cid); }
                        // A_mon
                        for (const Perm10 &g : classes[a].perm_mon) {
                            int v = lc_of_perm[b][perm_to_id(compose(g, usig))];
                            if (!vis_t[v]) { vis_t[v] = 1; q.push(v); }
                        }
                        // A_frob
                        for (const Perm10 &g : classes[a].perm_frob) {
                            int v = lc_of_perm[b][perm_to_id(compose(compose(g, usig), fb_inv))];
                            if (!vis_t[v]) { vis_t[v] = 1; q.push(v); }
                        }
                    }
                    trans_sum += sz;
                    ps.mi_unord_orbits++;
                    const Perm10 &sig = all_perms[lc_rep_perm_id[b][cid]];
                    int dw = dim_W(classes[a].info.G, apply_perm(classes[b].info.G, sig));
                    ps.mi_unord_dim_w_hist[dw]++;
                    ps.unordered_reps.push_back({a, b, cid, sig, sz, dw});
                }
                assert(trans_sum == ps.mi_cosets);
            }

            grand_total_cosets += ps.total_cosets;
            grand_total_mon_orbs += ps.total_mon_orbits;
            grand_total_semi_orbs += ps.total_semi_orbits;
            grand_mi_cosets += ps.mi_cosets;
            grand_mi_mon_orbs += ps.mi_mon_orbits;
            grand_mi_semi_orbs += ps.mi_semi_orbits;
            if (a <= b) grand_unord_mi_orbs += ps.mi_unord_orbits;
        }
    }

    // 3-Mode Support Intersection across ALL 55,054 ordered MI pair orbits
    for (int a = 0; a < K; a++) {
        vector<vector<array<uint64_t, 4>>> tau_bits(K);
        for (int c = 0; c < K; c++) {
            map<array<uint64_t, 4>, int> uniq;
            int N = static_cast<int>(lc_rep_perm_id[c].size());
            for (int cid = 0; cid < N; cid++) {
                if (!((lc_mi_mask[c][cid] >> a) & 1)) continue;
                const Perm10 &tau = all_perms[lc_rep_perm_id[c][cid]];
                array<uint64_t, 4> bs = {0, 0, 0, 0};
                for (int blk : classes[c].info.S5) {
                    int nb = 0, tmp = blk;
                    while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << tau[bit]); }
                    int idx = mask_to_5idx[nb];
                    bs[idx >> 6] |= (1ULL << (idx & 63));
                }
                uniq[bs]++;
            }
            for (const auto &[bs, mult] : uniq) {
                assert(mult == 2); // Each S_5 support set has exactly 2 A_mon cosets (tau & tau*f_c)
                tau_bits[c].push_back(bs);
            }
        }

        for (int b = 0; b < K; b++) {
            auto &ps = pstats[a * K + b];
            for (const auto &rep : ps.ordered_reps) {
                array<uint64_t, 4> comp_sig = {0, 0, 0, 0};
                for (int blk : classes[b].info.S5) {
                    int nb = 0, tmp = blk;
                    while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << rep.sig[bit]); }
                    int idx = mask_to_5idx[0x3FF ^ nb];
                    comp_sig[idx >> 6] |= (1ULL << (idx & 63));
                }
                long long cnt_all = 0;
                for (int c = 0; c < K; c++) {
                    long long cnt_c = 0;
                    for (const auto &tb : tau_bits[c]) {
                        if (((tb[0] & comp_sig[0]) | (tb[1] & comp_sig[1]) |
                             (tb[2] & comp_sig[2]) | (tb[3] & comp_sig[3])) == 0) {
                            cnt_c += 2;
                        }
                    }
                    ps.rep_triples_by_c[c] += cnt_c;
                    ps.full_triples_by_c[c] += cnt_c * rep.orb_sz;
                    cnt_all += cnt_c;
                }
                if (cnt_all == 0) ps.killed_by_3mode++;
            }
            assert(ps.killed_by_3mode == 0);
            for (int c = 0; c < K; c++) {
                grand_rep_triples += ps.rep_triples_by_c[c];
                grand_full_triples += ps.full_triples_by_c[c];
            }
        }
    }

    // Cross-check transpose symmetry for off-diagonal pairs (a, b) vs (b, a)
    for (int a = 0; a < K; a++) {
        for (int b = a + 1; b < K; b++) {
            const auto &ab = pstats[a * K + b];
            const auto &ba = pstats[b * K + a];
            assert(ab.mi_mon_orbits == ba.mi_mon_orbits);
            assert(ab.mi_semi_orbits == ba.mi_semi_orbits);
            assert(1LL * ab.mi_cosets * static_cast<long long>(classes[b].perm_mon.size()) ==
                   1LL * ba.mi_cosets * static_cast<long long>(classes[a].perm_mon.size()));
        }
    }

    report << "4. EXACT PAIR ORBIT DECOMPOSITION (MODULO DIAGONAL GAUGE D_1, D_2 ABSORBED INTO D_3)\n";
    report << "   Fixing C_1 = M_a and C_2 = sigma(M_b), distinct C_2 modulo D_2 correspond bijectively\n";
    report << "   to left cosets sigma*A_mon(M_b) in S_10 / A_mon(M_b) (each coset represents 3^9 = 19,683\n";
    report << "   diagonally scaled codes, since |ProjDiagAut(M_b)| = 1 for all b).\n";
    report << "   The semilinear stabilizer A_semi(M_a) acts by g.(sigma A_b) = (g sigma) A_b for g in A_mon(M_a)\n";
    report << "   and g.(sigma A_b) = (g sigma f_b^{-1}) A_b for g in A_semi(M_a)\\A_mon(M_a).\n\n";
    report << "   Pair     | TotalCosets | MonOrbs | SemiOrbs |  MI_Cosets | MI_MonOrbs | MI_SemiOrbs | UnordOrbs | 3ModeKilled | FullTriples\n";
    report << "   ---------+-------------+---------+----------+------------+------------+-------------+-----------+-------------+-------------\n";
    for (int a = 0; a < K; a++) {
        for (int b = 0; b < K; b++) {
            const auto &ps = pstats[a * K + b];
            long long ft = ps.full_triples_by_c[0] + ps.full_triples_by_c[1] + ps.full_triples_by_c[2] + ps.full_triples_by_c[3];
            report << "   (M_" << a << ",M_" << b << ") | "
                   << setw(11) << ps.total_cosets << " | "
                   << setw(7) << ps.total_mon_orbits << " | "
                   << setw(8) << ps.total_semi_orbits << " | "
                   << setw(10) << ps.mi_cosets << " | "
                   << setw(10) << ps.mi_mon_orbits << " | "
                   << setw(11) << ps.mi_semi_orbits << " | ";
            if (a <= b) report << setw(9) << ps.mi_unord_orbits << " | ";
            else report << setw(9) << "-" << " | ";
            report << setw(11) << ps.killed_by_3mode << " | " << ft << "\n";
        }
    }
    report << "   ---------+-------------+---------+----------+------------+------------+-------------+-----------+-------------+-------------\n";
    report << "   TOTAL    | " << setw(11) << grand_total_cosets << " | "
           << setw(7) << grand_total_mon_orbs << " | "
           << setw(8) << grand_total_semi_orbs << " | "
           << setw(10) << grand_mi_cosets << " | "
           << setw(10) << grand_mi_mon_orbs << " | "
           << setw(11) << grand_mi_semi_orbs << " | "
           << setw(9) << grand_unord_mi_orbs << " | "
           << setw(11) << 0 << " | " << grand_full_triples << "\n\n";

    // Print dim W(G_1, G_2) distribution across all 28,318 unordered MI pair orbits.
    map<int, int> global_dim_w;
    for (int a = 0; a < K; a++)
        for (int b = a; b < K; b++)
            for (const auto &[dw, cnt] : pstats[a * K + b].mi_unord_dim_w_hist)
                global_dim_w[dw] += cnt;

    report << "5. BILINEAR SPAN DIMENSION dim W(G_1, G_2) ACROSS ALL " << grand_unord_mi_orbs << " UNORDERED MI PAIR ORBITS\n";
    for (const auto &[dw, cnt] : global_dim_w) {
        report << "   dim W(G_1, G_2) = " << dw << ": " << cnt << " unordered orbits\n";
    }
    report << "\n6. SEARCH SPACE CONCLUSION\n";
    report << "   - Pure 2-mode support intersection reduces " << grand_total_cosets << " cosets -> "
           << grand_mi_cosets << " MI cosets (" << grand_mi_semi_orbs << " ordered\n";
    report << "     semilinear orbits, " << grand_unord_mi_orbs << " unordered semilinear+transpose orbits), eliminating NO code classes.\n";
    report << "   - Pure 3-mode support intersection eliminates 0 / " << grand_mi_semi_orbs
           << " MI pair orbits (leaving " << grand_rep_triples << "\n";
    report << "     orbit-rep triples / " << grand_full_triples << " full coset triples).\n";
    report << "   - Therefore, testing rank <= 10 exhaustively via the pair spread-set condition I(G_1, G_2)\n";
    report << "     requires checking EXACTLY " << grand_unord_mi_orbs << " unordered (or "
           << grand_mi_semi_orbs << " ordered) MI pair orbits.\n";

    // =========================================================================
    // PART 5: Write Outputs (summary.txt, classes.json, mi_pair_orbits_*.txt)
    // =========================================================================
    {
        ofstream f(out_dir + "/summary.txt");
        assert(f.good());
        f << report.str();
    }

    {
        ofstream f(out_dir + "/mi_pair_orbits_ordered.txt");
        assert(f.good());
        f << "# Exact ordered semilinear mutually-intersecting pair orbit representatives (C_1 = M_a, C_2 = sigma(M_b))\n";
        f << "# Total orbits: " << grand_mi_semi_orbs << ", exact sum of orb_size_cosets: " << grand_mi_cosets << "\n";
        f << "# Format: a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 orb_size_cosets dim_W\n";
        long long chk_cnt = 0, chk_sum = 0;
        for (int a = 0; a < K; a++) {
            for (int b = 0; b < K; b++) {
                for (const auto &rep : pstats[a * K + b].ordered_reps) {
                    f << rep.a << " " << rep.b;
                    for (int j = 0; j < 10; j++) f << " " << rep.sig[j];
                    f << " " << rep.orb_sz << " " << rep.dim_w << "\n";
                    chk_cnt++;
                    chk_sum += rep.orb_sz;
                }
            }
        }
        assert(chk_cnt == grand_mi_semi_orbs && chk_sum == grand_mi_cosets);
    }

    {
        ofstream f(out_dir + "/mi_pair_orbits_unordered.txt");
        assert(f.good());
        long long unord_coset_sum = 0;
        for (int a = 0; a < K; a++)
            for (int b = a; b < K; b++)
                unord_coset_sum += pstats[a * K + b].mi_cosets;
        f << "# Exact unordered (a <= b, with transpose symmetry for a == b) semilinear MI pair orbit representatives\n";
        f << "# Total orbits: " << grand_unord_mi_orbs << ", sum of orb_size_cosets over a<=b: " << unord_coset_sum << "\n";
        f << "# Format: a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 orb_size_cosets dim_W\n";
        long long chk_cnt = 0, chk_sum = 0;
        for (int a = 0; a < K; a++) {
            for (int b = a; b < K; b++) {
                for (const auto &rep : pstats[a * K + b].unordered_reps) {
                    f << rep.a << " " << rep.b;
                    for (int j = 0; j < 10; j++) f << " " << rep.sig[j];
                    f << " " << rep.orb_sz << " " << rep.dim_w << "\n";
                    chk_cnt++;
                    chk_sum += rep.orb_sz;
                }
            }
        }
        assert(chk_cnt == grand_unord_mi_orbs && chk_sum == unord_coset_sum);
    }

    {
        ofstream f(out_dir + "/classes.json");
        assert(f.good());
        f << "{\n";
        f << "  \"parameters\": {\"q\": 4, \"n\": 10, \"k\": 5, \"d\": 5, \"d_perp\": 5, \"nmds\": true},\n";
        f << "  \"systematic_audit\": {\n";
        f << "    \"griesmer_g4_5_6\": 11,\n";
        f << "    \"valid_candidate_rows\": " << res_semi.all_rows_cnt << ",\n";
        f << "    \"semilinear_row1_reps\": " << res_semi.r1_orb_cnt.size() << ",\n";
        f << "    \"semilinear_nodes\": " << res_semi.nodes << ",\n";
        f << "    \"semilinear_solutions\": " << res_semi.solutions.size() << ",\n";
        f << "    \"monomial_row1_reps\": " << res_mon.r1_orb_cnt.size() << ",\n";
        f << "    \"monomial_nodes\": " << res_mon.nodes << ",\n";
        f << "    \"monomial_solutions\": " << res_mon.solutions.size() << ",\n";
        f << "    \"total_normalized_systematic_matrices\": " << total_norm_matrices << ",\n";
        f << "    \"total_distinct_codes_on_10\": " << total_distinct_codes << "\n";
        f << "  },\n";
        f << "  \"num_monomial_classes\": " << K << ",\n";
        f << "  \"num_semilinear_classes\": " << K << ",\n";
        f << "  \"classes\": [\n";
        for (int i = 0; i < K; i++) {
            const auto &cd = classes[i];
            f << "    {\n";
            f << "      \"id\": " << i << ",\n";
            f << "      \"name\": \"M_" << i << "\",\n";
            f << "      \"G\": " << json_mat5x10(cd.info.G) << ",\n";
            f << "      \"H\": " << json_mat5x10(cd.info.H) << ",\n";
            f << "      \"weight_distribution\": {";
            bool first = true;
            for (int w = 0; w <= 10; w++) {
                if (cd.info.wdist[w]) {
                    if (!first) f << ", ";
                    f << "\"" << w << "\": " << cd.info.wdist[w];
                    first = false;
                }
            }
            f << "},\n";
            f << "      \"num_S5\": " << cd.info.S5.size() << ",\n";
            f << "      \"num_S5_cap_S5c\": " << cd.info.self_comp_cnt << ",\n";
            f << "      \"aut_S5_size\": " << cd.s5_aut_sz << ",\n";
            f << "      \"S5_point_degrees_sorted\": " << json_vec_int(cd.info.sorted_pdeg) << ",\n";
            f << "      \"S5_masks\": " << json_vec_int(cd.info.S5) << ",\n";
            f << "      \"paut_mon_size\": " << cd.grp_mon.order << ",\n";
            f << "      \"aut_mon_size\": " << 3 * cd.grp_mon.order << ",\n";
            f << "      \"paut_mon_group\": \"" << cd.grp_mon.name << "\",\n";
            f << "      \"induced_perm_mon_size\": " << cd.perm_mon.size() << ",\n";
            f << "      \"proj_diag_aut_size\": " << cd.proj_diag_aut << ",\n";
            f << "      \"full_diag_aut_size\": " << 3 * cd.proj_diag_aut << ",\n";
            f << "      \"paut_semi_size\": " << cd.grp_semi.order << ",\n";
            f << "      \"aut_semi_size\": " << 3 * cd.grp_semi.order << ",\n";
            f << "      \"paut_semi_group\": \"" << cd.grp_semi.name << "\",\n";
            f << "      \"self_conjugate\": true,\n";
            f << "      \"frob_class\": " << cd.frob_class << ",\n";
            f << "      \"dual_class\": " << cd.dual_class << ",\n";
            f << "      \"dim_W_G_G\": " << cd.rk_w_gg << ",\n";
            f << "      \"dim_W_G_Gbar\": " << cd.rk_w_gbar << ",\n";
            f << "      \"distinct_codes_on_10\": " << cd.distinct_codes_on_10 << ",\n";
            f << "      \"normalized_systematic_matrices\": " << cd.norm_count << ",\n";
            f << "      \"raw_9144_count\": " << cd.raw_9144_cnt << ",\n";
            f << "      \"raw_15048_count\": " << cd.raw_mon_cnt << ",\n";
            f << "      \"paut_mon_elements\": [";
            for (size_t e = 0; e < cd.aut_mon.size(); e++) {
                if (e) f << ", ";
                f << "{\"pi\": " << json_arr10(cd.aut_mon[e].pi) << ", \"d\": " << json_arr10(cd.aut_mon[e].d) << "}";
            }
            f << "],\n";
            f << "      \"frob_witness\": {\"pi\": " << json_arr10(cd.frob_maps[0].pi)
              << ", \"d\": " << json_arr10(cd.frob_maps[0].d) << "},\n";
            f << "      \"dual_witness\": {\"pi\": " << json_arr10(cd.dual_maps[0].pi)
              << ", \"d\": " << json_arr10(cd.dual_maps[0].d) << "}\n";
            f << "    }" << (i + 1 < K ? "," : "") << "\n";
        }
        f << "  ],\n";
        f << "  \"pair_orbits\": {\n";
        f << "    \"grand_total_cosets\": " << grand_total_cosets << ",\n";
        f << "    \"grand_total_mon_orbits\": " << grand_total_mon_orbs << ",\n";
        f << "    \"grand_total_semi_orbits\": " << grand_total_semi_orbs << ",\n";
        f << "    \"grand_mi_cosets\": " << grand_mi_cosets << ",\n";
        f << "    \"grand_mi_mon_orbits\": " << grand_mi_mon_orbs << ",\n";
        f << "    \"grand_mi_semi_orbits\": " << grand_mi_semi_orbs << ",\n";
        f << "    \"grand_unordered_mi_orbits\": " << grand_unord_mi_orbs << ",\n";
        f << "    \"grand_rep_triples_3mode\": " << grand_rep_triples << ",\n";
        f << "    \"grand_full_triples_3mode\": " << grand_full_triples << ",\n";
        f << "    \"unordered_dim_W_hist\": {";
        bool fdw = true;
        for (const auto &[dw, cnt] : global_dim_w) {
            if (!fdw) f << ", ";
            f << "\"" << dw << "\": " << cnt;
            fdw = false;
        }
        f << "},\n";
        f << "    \"by_pair\": [\n";
        for (int idx = 0; idx < K * K; idx++) {
            const auto &ps = pstats[idx];
            long long rt = ps.rep_triples_by_c[0] + ps.rep_triples_by_c[1] + ps.rep_triples_by_c[2] + ps.rep_triples_by_c[3];
            long long ft = ps.full_triples_by_c[0] + ps.full_triples_by_c[1] + ps.full_triples_by_c[2] + ps.full_triples_by_c[3];
            f << "      {\"a\": " << ps.a << ", \"b\": " << ps.b
              << ", \"total_cosets\": " << ps.total_cosets
              << ", \"total_mon_orbits\": " << ps.total_mon_orbits
              << ", \"total_semi_orbits\": " << ps.total_semi_orbits
              << ", \"mi_cosets\": " << ps.mi_cosets
              << ", \"mi_mon_orbits\": " << ps.mi_mon_orbits
              << ", \"mi_semi_orbits\": " << ps.mi_semi_orbits
              << ", \"mi_unordered_orbits\": " << (ps.a <= ps.b ? ps.mi_unord_orbits : 0)
              << ", \"killed_by_3mode\": " << ps.killed_by_3mode
              << ", \"rep_triples\": " << rt
              << ", \"full_triples\": " << ft << "}"
              << (idx + 1 < K * K ? "," : "") << "\n";
        }
        f << "    ]\n";
        f << "  }\n";
        f << "}\n";
    }

    cout << report.str();
    cout << "[ALL ASSERTIONS PASSED] Wrote classes.json, summary.txt, mi_pair_orbits_ordered.txt, mi_pair_orbits_unordered.txt to "
         << out_dir << "\n";
    return 0;
}
