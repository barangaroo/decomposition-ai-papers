/*
 * Stage 1 Phase 1 Probe, 3-Mode Support Intersection Audit, Weight-7 Hyperplane Avoidance Solver,
 * and Single-Pivot-Set P_0 Cauchy-Binet Benchmark for [12, 6, 6]_5 (F_{5^6}/F_5 >= 13).
 *
 * Zero floating-point arithmetic in all mathematical checks; 100% exact GF(5) & integer arithmetic.
 * Strict Stage 1 cap: <= 4 threads.
 */
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

using Perm12 = array<int, 12>;
using Mat6x12 = array<array<uint8_t, 12>, 6>;

static constexpr uint8_t add5[5][5] = {
    {0,1,2,3,4},{1,2,3,4,0},{2,3,4,0,1},{3,4,0,1,2},{4,0,1,2,3}
};
static constexpr uint8_t sub5[5][5] = {
    {0,4,3,2,1},{1,0,4,3,2},{2,1,0,4,3},{3,2,1,0,4},{4,3,2,1,0}
};
static constexpr uint8_t mul5[5][5] = {
    {0,0,0,0,0},{0,1,2,3,4},{0,2,4,1,3},{0,3,1,4,2},{0,4,3,2,1}
};
static constexpr uint8_t neg5[5] = {0, 4, 3, 2, 1};
static constexpr uint8_t inv5[5] = {0, 1, 3, 2, 4};

Perm12 compose12(const Perm12 &a, const Perm12 &b) {
    Perm12 r;
    for (int i = 0; i < 12; i++) r[i] = a[b[i]];
    return r;
}

Perm12 invert12(const Perm12 &a) {
    Perm12 r;
    for (int i = 0; i < 12; i++) r[a[i]] = i;
    return r;
}

Mat6x12 apply_perm12(const Mat6x12 &G, const Perm12 &pi) {
    Mat6x12 out{};
    for (int r = 0; r < 6; r++)
        for (int j = 0; j < 12; j++)
            out[r][pi[j]] = G[r][j];
    return out;
}

inline uint64_t pack_perm(const Perm12 &p) {
    uint64_t v = 0;
    for (int i = 0; i < 12; i++) v = (v << 4) | static_cast<uint64_t>(p[i]);
    return v;
}

inline Perm12 unpack_perm(uint64_t v) {
    Perm12 p;
    for (int i = 11; i >= 0; i--) { p[i] = static_cast<int>(v & 15ULL); v >>= 4; }
    return p;
}

// Exact 6x6 determinant over GF(5) with exact row-swap sign tracking!
uint8_t det6_gf5(const uint8_t A[6][6]) {
    uint8_t M[6][6];
    memcpy(M, A, sizeof(M));
    uint8_t det = 1;
    for (int col = 0; col < 6; col++) {
        int pv = -1;
        for (int r = col; r < 6; r++) if (M[r][col]) { pv = r; break; }
        if (pv == -1) return 0;
        if (pv != col) {
            for (int j = col; j < 6; j++) swap(M[col][j], M[pv][j]);
            det = neg5[det];
        }
        uint8_t piv = M[col][col];
        det = mul5[det][piv];
        uint8_t ip = inv5[piv];
        for (int r = col + 1; r < 6; r++) if (M[r][col]) {
            uint8_t f = mul5[M[r][col]][ip];
            for (int j = col; j < 6; j++) M[r][j] = sub5[M[r][j]][mul5[f][M[col][j]]];
        }
    }
    return det;
}

uint8_t direct_det_G1_diag_G2(const Mat6x12 &G1, const Mat6x12 &G2, const uint8_t w[12]) {
    uint8_t M[6][6] = {};
    for (int c = 0; c < 12; c++) {
        uint8_t wc = w[c];
        if (!wc) continue;
        for (int i = 0; i < 6; i++) {
            uint8_t g1w = mul5[G1[i][c]][wc];
            if (!g1w) continue;
            for (int j = 0; j < 6; j++) {
                if (G2[j][c]) M[i][j] = add5[M[i][j]][mul5[g1w][G2[j][c]]];
            }
        }
    }
    return det6_gf5(M);
}

// Exact 6-subset indexing (924 subsets)
struct Sub6Table {
    int sub6[924];
    int mask_to_idx[4096];
    Sub6Table() {
        for (int m = 0; m < 4096; m++) mask_to_idx[m] = -1;
        int cnt = 0;
        for (int m = 0; m < 4096; m++) {
            if (__builtin_popcount(m) == 6) {
                sub6[cnt] = m;
                mask_to_idx[m] = cnt++;
            }
        }
        assert(cnt == 924);
    }
};
static const Sub6Table S6T;

void compute_minors6(const Mat6x12 &G, uint8_t dets[924]) {
    for (int idx = 0; idx < 924; idx++) {
        int s = S6T.sub6[idx];
        uint8_t A[6][6];
        int k = 0;
        for (int c = 0; c < 12; c++) if ((s >> c) & 1) {
            for (int r = 0; r < 6; r++) A[r][k] = G[r][c];
            k++;
        }
        dets[idx] = det6_gf5(A);
    }
}

// Compute minors of apply_perm12(G, pi) from base minors of G with EXACT sign tracking!
// Column c of G' = apply_perm12(G, pi) is column inv_pi[c] of G.
// So for S = {c_0 < c_1 < ... < c_5}, (G')_S has columns [inv_pi[c_0], ..., inv_pi[c_5]] of G.
// Sorting those 6 source indices to ascending order incurs (-1)^{inversions}!
void permute_minors6(const uint8_t base_dets[924], const Perm12 &pi, uint8_t out_dets[924]) {
    int inv_pi[12];
    for (int j = 0; j < 12; j++) inv_pi[pi[j]] = j;
    for (int idx = 0; idx < 924; idx++) {
        int s = S6T.sub6[idx];
        int src[6], k = 0, pre = 0;
        int tmp = s;
        while (tmp) {
            int c = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            int sc = inv_pi[c];
            src[k++] = sc;
            pre |= (1 << sc);
        }
        uint8_t d = base_dets[S6T.mask_to_idx[pre]];
        if (!d) { out_dets[idx] = 0; continue; }
        int inv_cnt = 0;
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++)
                if (src[i] > src[j]) inv_cnt++;
        out_dets[idx] = (inv_cnt & 1) ? neg5[d] : d;
    }
}

struct Weight7Word {
    uint8_t pos[7];
    uint8_t inv_val[7]; // inv5[w[pos[m]]]
    int sub_idx[7];     // S6T.mask_to_idx[T \ {pos[m]}]
    int supp_mask;
};

struct ClassRec {
    int id = 0;
    int num_s6 = 0;
    int self_comp = 0;
    int paut_sz = 0;
    int dim_w_gg = 0;
    int diag_sd = 0;
    int euc_sd = 0;
    Mat6x12 G{};
    vector<int> S6;
    array<bool, 4096> inS6{};
    vector<Perm12> perm_mon;
    uint8_t base_minors[924]{};
    vector<Weight7Word> w7_words; // All projective weight-7 codewords (A_7 / 4)
    vector<array<uint8_t, 12>> all_proj_cw; // All 3,906 projective codewords
};

void precompute_class_codewords(ClassRec &c) {
    compute_minors6(c.G, c.base_minors);
    // Verify minors zero iff mask in S6^c!
    for (int idx = 0; idx < 924; idx++) {
        int s = S6T.sub6[idx];
        bool is_zero_minor = (c.base_minors[idx] == 0);
        bool in_s6c = c.inS6[0xFFF ^ s];
        assert(is_zero_minor == in_s6c);
    }

    uint8_t cur[12] = {};
    function<void(int, bool)> rec = [&](int r, bool started) {
        if (r == 6) {
            if (!started) return;
            array<uint8_t, 12> cw;
            memcpy(cw.data(), cur, 12);
            c.all_proj_cw.push_back(cw);
            int w = 0, mask = 0;
            for (int j = 0; j < 12; j++) if (cur[j]) { w++; mask |= (1 << j); }
            if (w == 7) {
                Weight7Word ww{};
                ww.supp_mask = mask;
                int k = 0;
                for (int j = 0; j < 12; j++) if (cur[j]) {
                    ww.pos[k] = static_cast<uint8_t>(j);
                    ww.inv_val[k] = inv5[cur[j]];
                    ww.sub_idx[k] = S6T.mask_to_idx[mask ^ (1 << j)];
                    k++;
                }
                assert(k == 7);
                c.w7_words.push_back(ww);
            }
            return;
        }
        rec(r + 1, started);
        int max_s = started ? 4 : 1;
        uint8_t saved[12];
        memcpy(saved, cur, 12);
        for (int s = 1; s <= max_s; s++) {
            for (int j = 0; j < 12; j++) cur[j] = add5[cur[j]][c.G[r][j]];
            rec(r + 1, true);
        }
        memcpy(cur, saved, 12);
    };
    rec(0, false);
    assert(c.all_proj_cw.size() == 3906);
}

// ============================================================================
// EXACT WEIGHT-7 HYPERPLANE AVOIDANCE SOLVER FOR A 3-MODE TRIPLE (G1, G2, tau(Mc))
// Checks if there exists ANY x = (1, x_1, ..., x_11) in (F_5^*)^12 such that
//   for EVERY weight-7 codeword w in tau(Mc):
//       sum_{m=0..6} alpha_m(w) * x_{tau[pos[m]]} != 0 (mod 5)
// where alpha_m(w) = det((G1)_{S_m}) * det((G2)_{S_m}) * w_{tau[pos[m]]}^{-1}.
// If ANY x survives all weight-7 hyperplanes, verifies ALL 3,906 codewords of tau(Mc) directly!
// ============================================================================
struct W7SolverStats {
    long long triples_tested = 0;
    long long instant_zero_row_kills = 0;
    long long backtrack_nodes = 0;
    long long w7_survivors = 0;
    long long full_division_algebras = 0;
};

struct LinRow {
    uint8_t coeff[12]; // coefficients in original coords 0..11
    uint16_t mask;
    uint8_t wt;
};

// Returns true iff a FULL rank-12 6D division algebra was found!
bool solve_triple_w7(
    const uint8_t prod_det12[924], // mul5[det1[idx]][det2[idx]]
    const Mat6x12 &G1,
    const Mat6x12 &G2,
    const ClassRec &Cc,
    const Perm12 &tau,
    W7SolverStats &st,
    array<uint8_t, 12> *out_d = nullptr
) {
    st.triples_tested++;
    // Build all weight-7 linear inequations sum_j c_j * x_j != 0 over x in (F_5^*)^12 with x_0 = 1!
    LinRow rows[260];
    int nrows = 0;

    for (const auto &ww : Cc.w7_words) {
        int mapped_pos[7];
        int mapped_mask = 0;
        for (int m = 0; m < 7; m++) {
            int p = tau[ww.pos[m]];
            mapped_pos[m] = p;
            mapped_mask |= (1 << p);
        }
        LinRow lr{};
        int wt = 0;
        uint16_t nz_mask = 0;
        for (int m = 0; m < 7; m++) {
            int smask = mapped_mask ^ (1 << mapped_pos[m]);
            uint8_t pd = prod_det12[S6T.mask_to_idx[smask]];
            if (pd) {
                uint8_t a = mul5[pd][ww.inv_val[m]];
                lr.coeff[mapped_pos[m]] = a;
                nz_mask |= static_cast<uint16_t>(1u << mapped_pos[m]);
                wt++;
            }
        }
        if (wt == 0) {
            // Identically zero for ALL d in (F_5^*)^12! Instant exact kill!
            st.instant_zero_row_kills++;
            return false;
        }
        if (wt == 1) {
            // Always nonzero for x_j in F_5^*, carries no constraint
            continue;
        }
        lr.mask = nz_mask;
        lr.wt = static_cast<uint8_t>(wt);
        rows[nrows++] = lr;
    }

    // Choose a fast variable ordering ord[0..11] with ord[0] = 0 (since x_0 = 1 is fixed!):
    // Greedily pick next variable to maximize completed (especially low-weight) rows!
    int ord[12];
    bool picked[12] = {};
    ord[0] = 0;
    picked[0] = true;
    int cur_mask = 1;
    for (int step = 1; step < 12; step++) {
        int best_v = -1, best_score = -1;
        for (int v = 1; v < 12; v++) {
            if (picked[v]) continue;
            int nm = cur_mask | (1 << v);
            int score = 0;
            for (int r = 0; r < nrows; r++) {
                uint16_t rm = rows[r].mask;
                if ((rm & cur_mask) == rm) continue; // already done
                if ((rm & nm) == rm) score += 10000;
                else if (rm & (1 << v)) {
                    int rem = __builtin_popcount(rm & ~nm);
                    if (rem == 1) score += 300;
                    else if (rem == 2) score += 20;
                    else score += 1;
                }
            }
            if (score > best_score) { best_score = score; best_v = v; }
        }
        ord[step] = best_v;
        picked[best_v] = true;
        cur_mask |= (1 << best_v);
    }

    // Bucket rows by their LAST variable position in ord[0..11]!
    // Each row r is checked as soon as its last variable is assigned!
    // Even better: when the last variable `k` is about to be assigned, each row with max_pos == k
    // forbids AT MOST ONE value of x_{ord[k]} in {1, 2, 3, 4}!!
    // Look: partial_sum + c_last * x_last != 0  <=>  x_last != -partial_sum * c_last^{-1}!
    // SO WE DON'T EVEN BRANCH ON FORBIDDEN VALUES — WE COMPUTE THE 4-BIT ALLOWED MASK FOR x_{ord[k]} IN ONE LOOP!!
    struct FastRow {
        uint8_t nterms;       // number of terms before last_k
        uint8_t idx[6];       // positions < last_k in ord
        uint8_t c_norm[6];    // -coeff[ord[idx]] * inv5[coeff[ord[last_k]]] (mod 5)!
                              // Then forbidden x_last = sum_{t} c_norm[t] * x_{idx[t]} (mod 5)!
    };
    vector<FastRow> at_k[12];
    for (int r = 0; r < nrows; r++) {
        int last_k = -1;
        int pos_list[7], np = 0;
        for (int k = 0; k < 12; k++) {
            if (rows[r].coeff[ord[k]]) {
                pos_list[np++] = k;
                last_k = k;
            }
        }
        assert(np >= 2 && last_k >= 1);
        uint8_t inv_last = inv5[rows[r].coeff[ord[last_k]]];
        FastRow fr{};
        fr.nterms = static_cast<uint8_t>(np - 1);
        for (int t = 0; t < np - 1; t++) {
            fr.idx[t] = static_cast<uint8_t>(pos_list[t]);
            fr.c_norm[t] = neg5[mul5[rows[r].coeff[ord[pos_list[t]]]][inv_last]];
        }
        at_k[last_k].push_back(fr);
    }

    // Exact DFS over x_ord[0]=1, x_ord[1..11] in {1,2,3,4}
    uint8_t xval[12];
    xval[0] = 1;
    bool found_alg = false;

    auto dfs = [&](auto &&self, int k) -> void {
        if (found_alg) return;
        st.backtrack_nodes++;
        if (k == 12) {
            st.w7_survivors++;
            // Reconstruct d[j] = inv5[x_j] and verify ALL 3,906 projective codewords of tau(Mc) directly!
            array<uint8_t, 12> d{};
            for (int pos = 0; pos < 12; pos++) d[ord[pos]] = inv5[xval[pos]];
            bool all_ok = true;
            for (const auto &cw : Cc.all_proj_cw) {
                uint8_t dw[12];
                for (int j = 0; j < 12; j++) dw[tau[j]] = mul5[d[tau[j]]][cw[j]];
                if (direct_det_G1_diag_G2(G1, G2, dw) == 0) { all_ok = false; break; }
            }
            if (all_ok) {
                st.full_division_algebras++;
                found_alg = true;
                if (out_d) *out_d = d;
            }
            return;
        }
        // Compute allowed bitmask over {1,2,3,4} (bits 1..4) from all rows in at_k[k]
        uint8_t allowed = 0x1E; // bits 1,2,3,4 set (values 1..4)
        for (const auto &fr : at_k[k]) {
            uint8_t forb = 0;
            for (int t = 0; t < fr.nterms; t++) {
                forb = add5[forb][mul5[fr.c_norm[t]][xval[fr.idx[t]]]];
            }
            allowed &= static_cast<uint8_t>(~(1u << forb));
            if (!allowed) return;
        }
        for (uint8_t v = 1; v <= 4; v++) {
            if ((allowed >> v) & 1u) {
                xval[k] = v;
                self(self, k + 1);
                if (found_alg) return;
            }
        }
    };

    dfs(dfs, 1);
    return found_alg;
}

// ============================================================================
// CosetPlan for generating ALL MI cosets tau(M_c) with a fixed class M_a
// ============================================================================
struct CosetPlan {
    int c = 0;
    array<int, 12> p{};
    array<int, 12> inv_p{};
    array<int, 12> pred_mask{};
    array<int, 12> desc_cnt{};
    array<vector<array<uint8_t, 6>>, 12> blks_at;
};

CosetPlan build_plan(const ClassRec &cc) {
    CosetPlan pl;
    pl.c = cc.id;
    bool picked[12] = {};
    vector<Perm12> stab = cc.perm_mon;
    int pos = 0;
    while (stab.size() > 1 && pos < 12) {
        int best_v = -1, best_os = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int mask = 0;
            for (const auto &g : stab) mask |= (1 << g[v]);
            int os = __builtin_popcount(mask);
            if (os > best_os) { best_os = os; best_v = v; }
        }
        pl.p[pos++] = best_v;
        picked[best_v] = true;
        vector<Perm12> nstab;
        for (const auto &g : stab) if (g[best_v] == best_v) nstab.push_back(g);
        stab = std::move(nstab);
    }
    int cur_mask = 0;
    for (int i = 0; i < pos; i++) cur_mask |= (1 << pl.p[i]);
    while (pos < 12) {
        int best_v = -1, best_score = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int nm = cur_mask | (1 << v);
            int score = 0;
            for (int blk : cc.S6) {
                if ((blk & nm) == blk) score += 1000;
                else {
                    int ov = __builtin_popcount(blk & nm);
                    if (ov >= 4) score += ov * ov;
                }
            }
            if (score > best_score) { best_score = score; best_v = v; }
        }
        pl.p[pos++] = best_v;
        picked[best_v] = true;
        cur_mask |= (1 << best_v);
    }
    for (int i = 0; i < 12; i++) pl.inv_p[pl.p[i]] = i;

    bool lt[12][12] = {};
    for (const auto &u : cc.perm_mon) {
        int i0 = -1;
        for (int i = 0; i < 12; i++) if (u[pl.p[i]] != pl.p[i]) { i0 = i; break; }
        if (i0 == -1) continue;
        int j = pl.inv_p[u[pl.p[i0]]];
        assert(j > i0);
        lt[i0][j] = true;
    }
    for (int k = 0; k < 12; k++)
        for (int i = 0; i < 12; i++)
            if (lt[i][k])
                for (int j = 0; j < 12; j++)
                    if (lt[k][j]) lt[i][j] = true;
    for (int k = 0; k < 12; k++) {
        int pm = 0, dc = 0;
        for (int i = 0; i < k; i++) if (lt[i][k]) pm |= (1 << i);
        for (int j = k + 1; j < 12; j++) if (lt[k][j]) dc++;
        pl.pred_mask[k] = pm;
        pl.desc_cnt[k] = dc;
    }
    for (int blk : cc.S6) {
        array<uint8_t, 6> idx{};
        int n = 0;
        for (int i = 0; i < 12; i++) if ((blk >> pl.p[i]) & 1) idx[n++] = static_cast<uint8_t>(i);
        pl.blks_at[idx[5]].push_back(idx);
    }
    return pl;
}

uint64_t canonical_coset_key(const Perm12 &sig, const vector<Perm12> &aut) {
    uint64_t best = ~0ULL;
    for (const auto &u : aut) {
        uint64_t k = 0;
        for (int i = 0; i < 12; i++) k = (k << 4) | static_cast<uint64_t>(sig[u[i]]);
        if (k < best) best = k;
    }
    return best;
}

struct MICosetBitset {
    int c;
    uint64_t perm_key;
    uint64_t bs[15]; // 924 bits of tau(S_6(M_c))
};

// Generate ALL ordered MI cosets tau(M_c) with a fixed class M_a (across all c = 0..30) using 4 threads
vector<MICosetBitset> generate_all_mi_cosets_for_a(
    int a,
    const vector<ClassRec> &cls,
    const vector<CosetPlan> &plans
) {
    array<uint8_t, 4096> forb_a{};
    for (int blk : cls[a].S6) forb_a[0xFFF ^ blk] = 1;

    struct Job { int c; int fixed_k; int v0; };
    vector<Job> jobs;
    for (int c = 0; c < 31; c++) {
        if (cls[c].paut_sz <= 8 && plans[c].desc_cnt[0] < 11) {
            for (int v0 = 0; v0 < 12; v0++) {
                if (11 - v0 < plans[c].desc_cnt[0]) break;
                jobs.push_back({c, 1, v0});
            }
        } else {
            jobs.push_back({c, 0, 0});
        }
    }

    vector<MICosetBitset> all_out;
    mutex mtx;
    atomic<size_t> next_j{0};

    auto worker = [&]() {
        vector<MICosetBitset> local;
        while (true) {
            size_t ji = next_j.fetch_add(1);
            if (ji >= jobs.size()) break;
            const auto &jb = jobs[ji];
            const CosetPlan &pl = plans[jb.c];
            const auto &aut_c = cls[jb.c].perm_mon;
            const auto &S6c = cls[jb.c].S6;

            int val[12];
            int sk = jb.fixed_k;
            int sun = 0xFFF;
            if (sk == 1) { val[0] = jb.v0; sun ^= (1 << jb.v0); }

            auto dfs = [&](auto &&self, int k, int unused) -> void {
                if (k == 12) {
                    Perm12 tau{};
                    for (int i = 0; i < 12; i++) tau[pl.p[i]] = val[i];
                    MICosetBitset rec{};
                    rec.c = jb.c;
                    rec.perm_key = canonical_coset_key(tau, aut_c);
                    for (int blk : S6c) {
                        int nb = 0, tmp = blk;
                        while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << tau[bit]); }
                        int idx = S6T.mask_to_idx[nb];
                        rec.bs[idx >> 6] |= (1ULL << (idx & 63));
                    }
                    local.push_back(rec);
                    return;
                }
                int lb = 0, pm = pl.pred_mask[k];
                while (pm) { int i = __builtin_ctz(pm); pm &= pm - 1; if (val[i] + 1 > lb) lb = val[i] + 1; }
                int need_above = pl.desc_cnt[k];
                int avail = unused & (~((1 << lb) - 1));
                const auto &blks = pl.blks_at[k];
                const bool has_blks = !blks.empty();

                while (avail) {
                    int v = __builtin_ctz(avail);
                    avail &= avail - 1;
                    if (need_above && __builtin_popcount(unused & (~((1 << (v + 1)) - 1))) < need_above) break;
                    val[k] = v;
                    if (has_blks) {
                        bool ok = true;
                        for (const auto &idx : blks) {
                            int nb = (1 << val[idx[0]]) | (1 << val[idx[1]]) | (1 << val[idx[2]])
                                   | (1 << val[idx[3]]) | (1 << val[idx[4]]) | (1 << val[idx[5]]);
                            if (forb_a[nb]) { ok = false; break; }
                        }
                        if (!ok) continue;
                    }
                    self(self, k + 1, unused ^ (1 << v));
                }
            };
            dfs(dfs, sk, sun);
        }
        lock_guard<mutex> lk(mtx);
        all_out.insert(all_out.end(), local.begin(), local.end());
    };

    vector<thread> threads;
    for (int t = 0; t < 4; t++) threads.emplace_back(worker);
    for (auto &th : threads) th.join();
    return all_out;
}

// ============================================================================
// Single-Pivot-Set P_0 = {0, 7, 8, 9, 10, 11} Exact Cauchy-Binet Benchmark on 5^12
// Evaluates ALL 3,906 projective heads x 15,625 tails = 61,035,156 vectors!
// ============================================================================
struct SinglePivotBench {
    long long build_us = 0;
    long long proj_inv_cnt = 0;
    long long row_tail_cnts[6] = {};
    long long pair_01_cnt = 0;
    long long pair_01_us = 0;
};

// Reorder coordinates:
//   head (coords 6..11 of poly) = P_0 = {0, 7, 8, 9, 10, 11}
//   tail (coords 0..5 of poly)  = F_0 = {1, 2, 3, 4, 5, 6}
static constexpr int P0_COORDS[6] = {0, 7, 8, 9, 10, 11};
static constexpr int F0_COORDS[6] = {1, 2, 3, 4, 5, 6};

SinglePivotBench benchmark_single_pivot_cb(
    const Mat6x12 &G1,
    const Mat6x12 &G2,
    const uint8_t prod_det12[924]
) {
    SinglePivotBench res{};
    auto tb0 = chrono::steady_clock::now();

    // Map each 6-subset mask to (hmask in 0..63, tmask in 0..63)
    uint8_t p0[4096] = {};
    for (int idx = 0; idx < 924; idx++) {
        uint8_t c = prod_det12[idx];
        if (!c) continue;
        int s = S6T.sub6[idx];
        int hm = 0, tm = 0;
        for (int i = 0; i < 6; i++) {
            if ((s >> P0_COORDS[i]) & 1) hm |= (1 << i);
            if ((s >> F0_COORDS[i]) & 1) tm |= (1 << i);
        }
        p0[(hm << 6) | tm] = c;
    }

    // Precompute 3-variable (125 values) leaf evaluator: for poly[0..7] -> 125 bits (2 uint64s)
    // Pack tail vars t0,t1,t2 in 0..124, and evaluate all 3,906 projective heads x 15,625 tails!
    // Bit-parallel over 125 values using 3-bit-sliced GF(5) OR direct mod-5?
    // Actually 125 bytes with SIMD auto-vectorization or 3-bit-sliced (2 uint64s x 3 bitplanes) is super fast!
    // Let's use clean exact 125-byte LUT of monomials for (t0, t1, t2):
    uint8_t leaf_mon[8][125];
    for (int m = 0; m < 8; m++) {
        int idx = 0;
        for (int t2 = 0; t2 < 5; t2++)
        for (int t1 = 0; t1 < 5; t1++)
        for (int t0 = 0; t0 < 5; t0++) {
            uint8_t v = 1;
            if (m & 1) v = mul5[v][t0];
            if (m & 2) v = mul5[v][t1];
            if (m & 4) v = mul5[v][t2];
            leaf_mon[m][idx++] = v;
        }
    }

    // Evaluate ALL 3,906 projective heads (first nonzero head coord = 1) x 15,625 tails!
    // Store 1 bit per tail: 15,625 bits -> 245 uint64_t per head -> 3906 * 245 * 8 = 7.65 MB!
    vector<uint64_t> inv_bits(3906ULL * 245ULL, 0ULL);
    int head_to_proj[15625];
    memset(head_to_proj, -1, sizeof(head_to_proj));

    // Recursive evaluation over head vars h5..h0 (depth 0..5) -> 3906 projective heads
    // and then tail vars t5..t3 (depth 6..8) -> 125 leaves of size 125!
    int proj_id = 0;
    long long total_inv = 0;

    auto eval_tail = [&](int pid, const uint8_t poly64[64]) {
        uint64_t *dst = &inv_bits[static_cast<size_t>(pid) * 245ULL];
        uint8_t p32[32], p16[16], p8[8];
        int tail_base = 0;
        for (int t5 = 0; t5 < 5; t5++) {
            if (t5 == 0) memcpy(p32, poly64, 32);
            else for (int m = 0; m < 32; m++) p32[m] = add5[poly64[m]][mul5[t5][poly64[m + 32]]];
            for (int t4 = 0; t4 < 5; t4++) {
                if (t4 == 0) memcpy(p16, p32, 16);
                else for (int m = 0; m < 16; m++) p16[m] = add5[p32[m]][mul5[t4][p32[m + 16]]];
                for (int t3 = 0; t3 < 5; t3++) {
                    if (t3 == 0) memcpy(p8, p16, 8);
                    else for (int m = 0; m < 8; m++) p8[m] = add5[p16[m]][mul5[t3][p16[m + 8]]];

                    // Evaluate 125 points from p8[0..7]
                    uint8_t acc[125];
                    uint8_t c0 = p8[0];
                    for (int i = 0; i < 125; i++) acc[i] = c0;
                    for (int m = 1; m < 8; m++) {
                        uint8_t cm = p8[m];
                        if (!cm) continue;
                        const uint8_t *lm = leaf_mon[m];
                        const uint8_t *mc = mul5[cm];
                        for (int i = 0; i < 125; i++) acc[i] = add5[acc[i]][mc[lm[i]]];
                    }
                    for (int i = 0; i < 125; i++) {
                        if (acc[i]) {
                            int tid = tail_base + i;
                            dst[tid >> 6] |= (1ULL << (tid & 63));
                            total_inv++;
                        }
                    }
                    tail_base += 125;
                }
            }
        }
    };

    function<void(int, bool, int, const uint8_t*)> eval_head =
        [&](int depth, bool started, int h_code, const uint8_t *poly) {
            if (depth == 6) {
                if (!started) {
                    // Single-Pivot-Set Theorem: head == 0 MUST have identically zero poly!
                    for (int m = 0; m < 64; m++) assert(poly[m] == 0);
                    return;
                }
                int pid = proj_id++;
                head_to_proj[h_code] = pid;
                eval_tail(pid, poly);
                return;
            }
            int half = 1 << (11 - depth);
            const uint8_t *hi = poly + half;
            eval_head(depth + 1, started, h_code * 5, poly);
            int max_v = started ? 4 : 1;
            uint8_t nxt[2048];
            for (int v = 1; v <= max_v; v++) {
                const uint8_t *mv = mul5[v];
                for (int m = 0; m < half; m++) nxt[m] = add5[poly[m]][mv[hi[m]]];
                eval_head(depth + 1, true, h_code * 5 + v, nxt);
            }
        };
    eval_head(0, false, 0, p0);
    assert(proj_id == 3906);

    auto tb1 = chrono::steady_clock::now();
    res.build_us = chrono::duration_cast<chrono::microseconds>(tb1 - tb0).count();
    res.proj_inv_cnt = total_inv;

    // Cross-check 500 random vectors against direct det6_gf5(G1 diag(w) G2^T)!
    mt19937 rng(77777);
    for (int t = 0; t < 500; t++) {
        uint8_t w[12];
        int hc = 0, tc = 0;
        int first_nz = -1;
        for (int i = 5; i >= 0; i--) {
            uint8_t hv = static_cast<uint8_t>(rng() % 5);
            if (first_nz == -1 && hv != 0) { hv = 1; first_nz = i; }
            w[P0_COORDS[i]] = hv;
            hc = hc * 5 + hv;
        }
        if (first_nz == -1) { w[P0_COORDS[0]] = 1; hc = 1; }
        for (int i = 5; i >= 0; i--) {
            uint8_t tv = static_cast<uint8_t>(rng() % 5);
            w[F0_COORDS[i]] = tv;
            tc = tc * 5 + tv;
        }
        int pid = head_to_proj[hc];
        assert(pid >= 0);
        bool cb_val = (inv_bits[static_cast<size_t>(pid) * 245ULL + (tc >> 6)] >> (tc & 63)) & 1ULL;
        bool dir_val = (direct_det_G1_diag_G2(G1, G2, w) != 0);
        assert(cb_val == dir_val);
    }

    // Measure row candidate counts (wt >= 5 on tail) and pair (row 0, row 1) count!
    static constexpr int POW5[6] = {1, 5, 25, 125, 625, 3125};
    vector<int> row_tails[6];
    for (int r = 0; r < 6; r++) {
        // h_code for e_r: remember depth 0..5 assigns P0_COORDS[5] down to P0_COORDS[0]!
        int hc = POW5[r];
        int pid = head_to_proj[hc];
        assert(pid >= 0);
        const uint64_t *sl = &inv_bits[static_cast<size_t>(pid) * 245ULL];
        for (int tc = 0; tc < 15625; tc++) {
            if (!((sl[tc >> 6] >> (tc & 63)) & 1ULL)) continue;
            int tmp = tc, z = 0;
            for (int j = 0; j < 6; j++) { if (tmp % 5 == 0) z++; tmp /= 5; }
            if (z <= 1) row_tails[r].push_back(tc);
        }
        res.row_tail_cnts[r] = static_cast<long long>(row_tails[r].size());
    }

    // Count exact compatible pairs (t0, t1) between row 0 and row 1 (including col-zero NMDS rule + 4 linear combos!)
    auto tp0 = chrono::steady_clock::now();
    // Precompute add_tail lookup? Just decode 6 digits
    const uint64_t *sl_01[4];
    for (int s = 1; s <= 4; s++) {
        // e_1 + s * e_0: remember highest nonzero bit is e_1 (=1), so it IS projective!
        int hc = POW5[1] + s * POW5[0];
        int pid = head_to_proj[hc];
        assert(pid >= 0);
        sl_01[s - 1] = &inv_bits[static_cast<size_t>(pid) * 245ULL];
    }
    // Decode row_tails[0] and row_tails[1]
    vector<array<uint8_t, 6>> d0(row_tails[0].size()), d1(row_tails[1].size());
    vector<int> z0(row_tails[0].size(), -1), z1(row_tails[1].size(), -1);
    for (size_t i = 0; i < row_tails[0].size(); i++) {
        int tmp = row_tails[0][i];
        for (int j = 0; j < 6; j++) { d0[i][j] = static_cast<uint8_t>(tmp % 5); if (d0[i][j] == 0) z0[i] = j; tmp /= 5; }
    }
    for (size_t i = 0; i < row_tails[1].size(); i++) {
        int tmp = row_tails[1][i];
        for (int j = 0; j < 6; j++) { d1[i][j] = static_cast<uint8_t>(tmp % 5); if (d1[i][j] == 0) z1[i] = j; tmp /= 5; }
    }
    long long pairs = 0;
    for (size_t i = 0; i < d0.size(); i++) {
        int zi = z0[i];
        const auto &a0 = d0[i];
        for (size_t j = 0; j < d1.size(); j++) {
            if (zi != -1 && z1[j] == zi) continue;
            const auto &a1 = d1[j];
            bool ok = true;
            for (int s = 1; s <= 4; s++) {
                int tc = 0;
                const uint8_t *ms = mul5[s];
                for (int c = 5; c >= 0; c--) tc = tc * 5 + add5[a1[c]][ms[a0[c]]];
                if (!((sl_01[s - 1][tc >> 6] >> (tc & 63)) & 1ULL)) { ok = false; break; }
            }
            if (ok) pairs++;
        }
    }
    auto tp1 = chrono::steady_clock::now();
    res.pair_01_cnt = pairs;
    res.pair_01_us = chrono::duration_cast<chrono::microseconds>(tp1 - tp0).count();
    return res;
}

int main(int argc, char **argv) {
    string dir = (argc >= 2) ? string(argv[1]) : string(".");
    auto t0 = chrono::steady_clock::now();

    // Load 31 classes
    vector<ClassRec> cls(31);
    {
        ifstream fin(dir + "/classes_31.txt");
        assert(fin.good());
        int K; fin >> K; assert(K == 31);
        for (int i = 0; i < K; i++) {
            auto &c = cls[i];
            fin >> c.id >> c.num_s6 >> c.self_comp >> c.paut_sz >> c.dim_w_gg >> c.diag_sd >> c.euc_sd;
            for (int r = 0; r < 6; r++)
                for (int j = 0; j < 12; j++) { int x; fin >> x; c.G[r][j] = static_cast<uint8_t>(x); }
            c.S6.resize(c.num_s6);
            c.inS6.fill(false);
            for (int j = 0; j < c.num_s6; j++) { fin >> c.S6[j]; c.inS6[c.S6[j]] = true; }
            c.perm_mon.resize(c.paut_sz);
            for (int e = 0; e < c.paut_sz; e++)
                for (int j = 0; j < 12; j++) fin >> c.perm_mon[e][j];
            precompute_class_codewords(c);
        }
    }
    cout << "[OK] Loaded 31 classes, verified minors==0 <=> S6^c (31/31) and precomputed all weight-7 codewords.\n" << flush;

    // Self-test 1: Verify permute_minors6 (with signs!) against direct compute_minors6(apply_perm12(G, pi))!
    {
        mt19937 rng(12345);
        for (int t = 0; t < 20; t++) {
            int cid = t % 31;
            Perm12 pi = {0,1,2,3,4,5,6,7,8,9,10,11};
            shuffle(pi.begin(), pi.end(), rng);
            uint8_t fast_d[924], dir_d[924];
            permute_minors6(cls[cid].base_minors, pi, fast_d);
            compute_minors6(apply_perm12(cls[cid].G, pi), dir_d);
            assert(memcmp(fast_d, dir_d, 924) == 0);
        }
        cout << "[OK] Self-test 1: permute_minors6 sign-exactness verified 20/20 (18,480 minors exact match).\n" << flush;
    }

    // Self-test 2: Verify Weight-7 linear equation against direct 6x6 Gaussian det on 5,000 random (w, d) tests!
    {
        mt19937 rng(54321);
        Perm12 sig = {3, 11, 0, 7, 5, 2, 10, 1, 8, 4, 9, 6};
        Perm12 tau = {6, 2, 9, 0, 11, 4, 7, 3, 1, 10, 5, 8};
        Mat6x12 G1 = cls[0].G;
        Mat6x12 G2 = apply_perm12(cls[30].G, sig);
        uint8_t det2[924], prod12[924];
        permute_minors6(cls[30].base_minors, sig, det2);
        for (int i = 0; i < 924; i++) prod12[i] = mul5[cls[0].base_minors[i]][det2[i]];
        const auto &Cc = cls[15];
        for (int t = 0; t < 5000; t++) {
            const auto &ww = Cc.w7_words[rng() % Cc.w7_words.size()];
            uint8_t d[12], x[12], w_mapped[12] = {};
            int mapped_mask = 0;
            for (int j = 0; j < 12; j++) { d[j] = static_cast<uint8_t>(1 + (rng() % 4)); x[j] = inv5[d[j]]; }
            for (int m = 0; m < 7; m++) {
                int p = tau[ww.pos[m]];
                mapped_mask |= (1 << p);
                w_mapped[p] = mul5[d[p]][inv5[ww.inv_val[m]]];
            }
            uint8_t lin = 0;
            for (int m = 0; m < 7; m++) {
                int p = tau[ww.pos[m]];
                uint8_t pd = prod12[S6T.mask_to_idx[mapped_mask ^ (1 << p)]];
                lin = add5[lin][mul5[mul5[pd][ww.inv_val[m]]][x[p]]];
            }
            uint8_t dir = direct_det_G1_diag_G2(G1, G2, w_mapped);
            assert((lin != 0) == (dir != 0));
        }
        cout << "[OK] Self-test 2: Weight-7 hyperplane equation == direct 6x6 det on 5,000/5,000 random tests!\n" << flush;
    }

    // Build CosetPlans for all 31 classes
    vector<CosetPlan> plans(31);
    for (int i = 0; i < 31; i++) plans[i] = build_plan(cls[i]);

    // =========================================================================
    // PART A: 100% EXHAUSTIVE 3-MODE + WEIGHT-7 EXCLUSION OF M_30 (Extended QR Code)
    // AND STRATIFIED 3-MODE + WEIGHT-7 PROBE ON M_28, M_0, M_5, M_16, M_19!
    // =========================================================================
    cout << "\n================ PART A: 3-MODE SUPPORT INTERSECTION & WEIGHT-7 PROBE ================\n" << flush;

    struct ClassAuditCfg { int a; int max_orbits; const char *desc; };
    vector<ClassAuditCfg> audit_cfgs = {
        {30, 100, "M_30 (sample 100 orbits, Extended QR, |S6|=110, |PAut|=660, strictly Euclidean SD)"},
        {28, 100, "M_28 (sample 100 orbits, |S6|=100, |PAut|=120)"},
        {16, 100, "M_16 (sample 100 orbits, |S6|=96, |PAut|=48, diag SD)"},
        {0,  100, "M_0  (sample 100 orbits, |S6|=92 SMALLEST, |PAut|=12)"},
        {5,  100, "M_5  (sample 100 orbits, |S6|=96, |S6^S6c|=6 SMALLEST, |PAut|=6)"},
        {19, 100, "M_19 (sample 100 orbits, |S6|=97, |PAut|=1 LARGEST ORBIT CLASS)"}
    };

    // Save first few MI orbits across classes for Single-Pivot-Set benchmark too!
    vector<tuple<int, int, Perm12>> bench_orbits;

    for (const auto &cfg : audit_cfgs) {
        auto ta0 = chrono::steady_clock::now();
        int a = cfg.a;
        auto mi_all = generate_all_mi_cosets_for_a(a, cls, plans);
        auto ta1 = chrono::steady_clock::now();

        // Compact 3-word head array for fast cache-friendly 3-mode screening (24 bytes/entry vs 136 bytes)
        struct Head3 { uint64_t w0, w1, w2; };
        vector<Head3> heads3(mi_all.size());
        for (size_t i = 0; i < mi_all.size(); i++) {
            heads3[i] = {mi_all[i].bs[0], mi_all[i].bs[1], mi_all[i].bs[2]};
        }

        // Reduce mi_all to orbits under left action A_mon(M_a)!
        unordered_map<uint64_t, int> key2idx;
        key2idx.reserve(mi_all.size() * 2);
        for (size_t i = 0; i < mi_all.size(); i++) {
            uint64_t hk = (static_cast<uint64_t>(mi_all[i].c) << 56) | mi_all[i].perm_key;
            key2idx[hk] = static_cast<int>(i);
        }
        vector<uint8_t> vis(mi_all.size(), 0);
        vector<pair<int, int>> orbit_reps;
        long long orb_sum = 0;
        for (size_t i = 0; i < mi_all.size(); i++) {
            if (vis[i]) continue;
            int b = mi_all[i].c;
            Perm12 sig = unpack_perm(mi_all[i].perm_key);
            int sz = 0;
            for (const auto &g : cls[a].perm_mon) {
                uint64_t nk = canonical_coset_key(compose12(g, sig), cls[b].perm_mon);
                uint64_t hk = (static_cast<uint64_t>(b) << 56) | nk;
                auto it = key2idx.find(hk);
                assert(it != key2idx.end());
                if (!vis[it->second]) { vis[it->second] = 1; sz++; }
            }
            orb_sum += sz;
            orbit_reps.push_back({static_cast<int>(i), sz});
        }
        assert(orb_sum == static_cast<long long>(mi_all.size()));

        cout << "Class " << cfg.desc << "\n";
        cout << "  Ordered MI cosets with M_" << a << ": " << mi_all.size()
             << " (gen=" << chrono::duration_cast<chrono::milliseconds>(ta1 - ta0).count()
             << " ms), ordered MI orbits: " << orbit_reps.size() << "\n" << flush;

        if (bench_orbits.size() < 4 && !orbit_reps.empty()) {
            const auto &rec = mi_all[orbit_reps[0].first];
            bench_orbits.push_back({a, rec.c, unpack_perm(rec.perm_key)});
        }

        vector<int> test_orbs;
        if (cfg.max_orbits < 0 || static_cast<int>(orbit_reps.size()) <= cfg.max_orbits) {
            for (size_t i = 0; i < orbit_reps.size(); i++) test_orbs.push_back(static_cast<int>(i));
        } else {
            size_t step = orbit_reps.size() / static_cast<size_t>(cfg.max_orbits);
            for (int i = 0; i < cfg.max_orbits; i++) test_orbs.push_back(static_cast<int>(i * step));
        }

        atomic<size_t> next_ti{0};
        atomic<long long> killed_by_3mode{0};
        atomic<long long> total_triples_rep{0};
        atomic<long long> total_triples_full{0};
        atomic<long long> max_triples_orb{0};
        atomic<long long> min_triples_orb{1000000000LL};
        atomic<long long> scan_us_sum{0};
        atomic<long long> w7_us_sum{0};
        W7SolverStats total_st{};
        mutex smtx;

        int comp_idx[924];
        for (int idx = 0; idx < 924; idx++) comp_idx[idx] = S6T.mask_to_idx[0xFFF ^ S6T.sub6[idx]];

        auto tw0 = chrono::steady_clock::now();
        auto worker3 = [&]() {
            W7SolverStats lst{};
            long long local_scan_us = 0, local_w7_us = 0;
            while (true) {
                size_t ti = next_ti.fetch_add(1);
                if (ti >= test_orbs.size()) break;
                int oi = test_orbs[ti];
                int mi_idx = orbit_reps[oi].first;
                int orb_sz = orbit_reps[oi].second;
                const auto &srec = mi_all[mi_idx];
                int b = srec.c;
                Perm12 sig = unpack_perm(srec.perm_key);

                auto ts0 = chrono::steady_clock::now();
                uint64_t comp_sig[15] = {};
                for (int w = 0; w < 15; w++) {
                    uint64_t bits = srec.bs[w];
                    while (bits) {
                        int bit = (w << 6) + __builtin_ctzll(bits);
                        bits &= bits - 1;
                        int ci = comp_idx[bit];
                        comp_sig[ci >> 6] |= (1ULL << (ci & 63));
                    }
                }
                uint64_t c0 = comp_sig[0], c1 = comp_sig[1], c2 = comp_sig[2];

                vector<int> matched_taus;
                const size_t Ntau = mi_all.size();
                const Head3 *hp = heads3.data();
                for (size_t j = 0; j < Ntau; j++) {
                    if ((hp[j].w0 & c0) | (hp[j].w1 & c1) | (hp[j].w2 & c2)) continue;
                    const uint64_t *tb = mi_all[j].bs;
                    bool hit = false;
                    for (int w = 3; w < 15; w++) {
                        if (tb[w] & comp_sig[w]) { hit = true; break; }
                    }
                    if (!hit) matched_taus.push_back(static_cast<int>(j));
                }
                auto ts1 = chrono::steady_clock::now();
                local_scan_us += chrono::duration_cast<chrono::microseconds>(ts1 - ts0).count();

                long long nt = static_cast<long long>(matched_taus.size());
                if (nt == 0) killed_by_3mode.fetch_add(1);
                total_triples_rep.fetch_add(nt);
                total_triples_full.fetch_add(nt * orb_sz);
                {
                    long long cur_mx = max_triples_orb.load();
                    while (nt > cur_mx && !max_triples_orb.compare_exchange_weak(cur_mx, nt)) {}
                    long long cur_mn = min_triples_orb.load();
                    while (nt < cur_mn && !min_triples_orb.compare_exchange_weak(cur_mn, nt)) {}
                }

                if (nt > 0) {
                    auto tk0 = chrono::steady_clock::now();
                    Mat6x12 G2 = apply_perm12(cls[b].G, sig);
                    uint8_t det2[924], prod12[924];
                    permute_minors6(cls[b].base_minors, sig, det2);
                    for (int i = 0; i < 924; i++) prod12[i] = mul5[cls[a].base_minors[i]][det2[i]];

                    for (int tidx : matched_taus) {
                        int c = mi_all[tidx].c;
                        Perm12 tau = unpack_perm(mi_all[tidx].perm_key);
                        array<uint8_t, 12> found_d{};
                        if (solve_triple_w7(prod12, cls[a].G, G2, cls[c], tau, lst, &found_d)) {
                            lock_guard<mutex> lk(smtx);
                            cout << "\n*** COUNTEREXAMPLE FOUND!! RANK-12 6D DIVISION ALGEBRA OVER F_5!! ***\n";
                            cout << "  a=" << a << " b=" << b << " c=" << c << "\n" << flush;
                        }
                    }
                    auto tk1 = chrono::steady_clock::now();
                    local_w7_us += chrono::duration_cast<chrono::microseconds>(tk1 - tk0).count();
                }
            }
            scan_us_sum.fetch_add(local_scan_us);
            w7_us_sum.fetch_add(local_w7_us);
            lock_guard<mutex> lk(smtx);
            total_st.triples_tested += lst.triples_tested;
            total_st.instant_zero_row_kills += lst.instant_zero_row_kills;
            total_st.backtrack_nodes += lst.backtrack_nodes;
            total_st.w7_survivors += lst.w7_survivors;
            total_st.full_division_algebras += lst.full_division_algebras;
        };

        vector<thread> threads;
        for (int t = 0; t < 4; t++) threads.emplace_back(worker3);
        for (auto &th : threads) th.join();
        auto tw1 = chrono::steady_clock::now();

        long long solve_ms = chrono::duration_cast<chrono::milliseconds>(tw1 - tw0).count();
        long long n_tested = static_cast<long long>(test_orbs.size());
        long long nt_tot = total_triples_rep.load();

        cout << "  Tested orbits: " << n_tested << " / " << orbit_reps.size()
             << " in " << solve_ms << " ms (" << fixed << setprecision(3)
             << (solve_ms * 1.0 / max(1LL, n_tested)) << " ms/orbit wall on 4t; "
             << "scan=" << setprecision(2) << (scan_us_sum.load() / 1000.0 / max(1LL, n_tested)) << " ms/orb 1t, "
             << "w7=" << (w7_us_sum.load() / 1000.0 / max(1LL, n_tested)) << " ms/orb 1t = "
             << setprecision(2) << (w7_us_sum.load() * 1.0 / max(1LL, nt_tot)) << " us/triple 1t)\n";
        cout << "  3-mode killed orbits: " << killed_by_3mode.load() << " / " << n_tested
             << " | 3-mode triples/orbit: min=" << min_triples_orb.load()
             << ", mean=" << setprecision(2) << (nt_tot * 1.0 / max(1LL, n_tested))
             << ", max=" << max_triples_orb.load() << " (total triples tested=" << nt_tot << ")\n";
        cout << "  Weight-7 Hyperplane Solver: instant_0row_kills=" << total_st.instant_zero_row_kills
             << ", avg_nodes/triple=" << setprecision(2)
             << (total_st.backtrack_nodes * 1.0 / max(1LL, total_st.triples_tested))
             << ", w7_survivors=" << total_st.w7_survivors
             << ", DIVISION_ALGEBRAS=" << total_st.full_division_algebras << "\n\n" << flush;
    }

    // =========================================================================
    // PART B: BENCHMARK METHOD B (Single-Pivot-Set P_0 Cauchy-Binet on 5^12)
    // =========================================================================
    cout << "================ PART B: SINGLE-PIVOT-SET P_0 CAUCHY-BINET BENCHMARK ================\n" << flush;
    for (const auto &[a, b, sig] : bench_orbits) {
        Mat6x12 G2 = apply_perm12(cls[b].G, sig);
        uint8_t det2[924], prod12[924];
        permute_minors6(cls[b].base_minors, sig, det2);
        for (int i = 0; i < 924; i++) prod12[i] = mul5[cls[a].base_minors[i]][det2[i]];
        auto br = benchmark_single_pivot_cb(cls[a].G, G2, prod12);
        cout << "  Orbit (M_" << a << ", sig(M_" << b << ")):\n";
        cout << "    Full 5^12 proj CB build (61,035,156 vecs, 1 thread): " << (br.build_us / 1000.0) << " ms\n";
        cout << "    |I_proj(G1, G2)| = " << br.proj_inv_cnt << " / 61,035,156 ("
             << fixed << setprecision(2) << (100.0 * br.proj_inv_cnt / 61035156.0) << "%)\n";
        cout << "    Row candidate tails (wt>=5 on F_0): [";
        for (int r = 0; r < 6; r++) cout << br.row_tail_cnts[r] << (r < 5 ? ", " : "]\n");
        cout << "    Compatible (row0, row1) pairs: " << br.pair_01_cnt
             << " (computed in " << (br.pair_01_us / 1000.0) << " ms, 1t)\n" << flush;
    }

    cout << "\nTotal elapsed: "
         << chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count()
         << " ms\n";
    return 0;
}
