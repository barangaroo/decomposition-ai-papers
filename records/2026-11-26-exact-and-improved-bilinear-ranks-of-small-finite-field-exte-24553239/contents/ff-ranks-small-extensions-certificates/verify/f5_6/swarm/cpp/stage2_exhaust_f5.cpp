/* PACKAGING NOTE (ff-ranks-small-extensions bundle): the default --dir was a hard-coded absolute path
 * in the swarm's original; it is now ".". Pass --dir <folder holding classes_31.txt etc.>. Nothing else changed. */
/*
 * Stage 2 Ultra-Fast Asymmetric Exhaustor & Exact S_3-Reduced 3-Mode Triple Counter
 * Target A: R_{F_5}(D) >= 13 for ALL 6-dimensional division algebras D / F_5
 *
 * Architecture:
 *   1. Exact S_3 mode-symmetry reduction: orders the 31 classes M_0..M_30 by DECREASING |PAut_mon|
 *      (order[0]=M_30 [660], ..., order[30]=M_19 [1]), and enumerates u <= v <= w:
 *        - u < v < w : sigma = ordered A_a-orbit rep in v; tau = all MI cosets in w
 *        - u < v = w : sigma = ordered A_a-orbit rep in v; tau = all MI cosets in v with orb_id(tau) >= orb_id(sigma)
 *        - u = v < w : sigma = unordered (A_a + inv) orbit rep in u; tau = all MI cosets in w
 *        - u = v = w : sigma = ordered A_a-orbit rep in u; tau = all MI cosets in u with orb_id(tau) >= orb_id(sigma)
 *   2. Cache-blocked 32-orbit batched 3-mode bitset scan (streaming 2-word 16-byte heads from DRAM
 *      once per 32 orbits -> massive DRAM bandwidth reduction!).
 *   3. Ultra-fast 64-way ALLOW64 Weight-7 Hyperplane Avoidance Solver:
 *      - Dynamic low-weight variable ordering (prioritizing weight <= 4 rows into coords 0..5)
 *      - Exact 64-bit bit-parallel evaluation of Block 2 (x6, x7, x8) and Block 3 (x9, x10, x11)
 *        via 5KB L1-resident ALLOW64[125][5] LUT + branchless 6-term integer MAC + MOD5[100] LUT!
 *      - Exact 3,906-codeword fallback verification on every Weight-7 survivor.
 *   4. Per-class checkpointing (--u-start, --u-end, --threads, --count-only, --bench-100, --export-100).
 *
 * Zero floating-point in all mathematical checks; 100% exact GF(5) & integer arithmetic.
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
#include <queue>
#include <random>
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

static uint8_t MOD5[128];
static uint64_t ALLOW64[125][5];

void init_tables() {
    for (int i = 0; i < 128; i++) MOD5[i] = static_cast<uint8_t>(i % 5);
    for (int ca = 0; ca < 5; ca++) {
        for (int cb = 0; cb < 5; cb++) {
            for (int cc = 0; cc < 5; cc++) {
                int cid = ca * 25 + cb * 5 + cc;
                for (int sp = 0; sp < 5; sp++) {
                    uint64_t mask = 0;
                    for (int b = 0; b < 64; b++) {
                        int xa = 1 + (b & 3);
                        int xb = 1 + ((b >> 2) & 3);
                        int xc = 1 + ((b >> 4) & 3);
                        if ((sp + ca * xa + cb * xb + cc * xc) % 5 != 0) {
                            mask |= (1ULL << b);
                        }
                    }
                    ALLOW64[cid][sp] = mask;
                }
            }
        }
    }
}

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
            for (int j = 0; j < 6; j++)
                if (G2[j][c]) M[i][j] = add5[M[i][j]][mul5[g1w][G2[j][c]]];
        }
    }
    return det6_gf5(M);
}

struct Sub6Table {
    int sub6[924];
    int mask_to_idx[4096];
    int comp_idx[924];
    Sub6Table() {
        for (int m = 0; m < 4096; m++) mask_to_idx[m] = -1;
        int cnt = 0;
        for (int m = 0; m < 4096; m++) if (__builtin_popcount(m) == 6) {
            sub6[cnt] = m; mask_to_idx[m] = cnt++;
        }
        assert(cnt == 924);
        for (int i = 0; i < 924; i++) comp_idx[i] = mask_to_idx[0xFFF ^ sub6[i]];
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

void permute_minors6(const uint8_t base_dets[924], const Perm12 &pi, uint8_t out_dets[924]) {
    int inv_pi[12];
    for (int j = 0; j < 12; j++) inv_pi[pi[j]] = j;
    for (int idx = 0; idx < 924; idx++) {
        int s = S6T.sub6[idx];
        int src[6], k = 0, pre = 0, tmp = s;
        while (tmp) {
            int c = __builtin_ctz(tmp); tmp &= tmp - 1;
            int sc = inv_pi[c]; src[k++] = sc; pre |= (1 << sc);
        }
        uint8_t d = base_dets[S6T.mask_to_idx[pre]];
        if (!d) { out_dets[idx] = 0; continue; }
        int inv_cnt = 0;
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) if (src[i] > src[j]) inv_cnt++;
        out_dets[idx] = (inv_cnt & 1) ? neg5[d] : d;
    }
}

struct W7Word {
    uint8_t pos[7];
    uint8_t inv_val[7];
};

struct ClassRec {
    int id = 0, num_s6 = 0, self_comp = 0, paut_sz = 0, dim_w_gg = 0, diag_sd = 0, euc_sd = 0;
    Mat6x12 G{};
    vector<int> S6;
    array<bool, 4096> inS6{};
    vector<Perm12> perm_mon;
    uint8_t base_minors[924]{};
    vector<W7Word> w7_words;
    vector<array<uint8_t, 12>> all_proj_cw;
};

void precompute_class(ClassRec &c) {
    compute_minors6(c.G, c.base_minors);
    uint8_t cur[12] = {};
    function<void(int, bool)> rec = [&](int r, bool started) {
        if (r == 6) {
            if (!started) return;
            array<uint8_t, 12> cw;
            memcpy(cw.data(), cur, 12);
            c.all_proj_cw.push_back(cw);
            int w = 0;
            for (int j = 0; j < 12; j++) if (cur[j]) w++;
            if (w == 7) {
                W7Word ww{}; int k = 0;
                for (int j = 0; j < 12; j++) if (cur[j]) {
                    ww.pos[k] = static_cast<uint8_t>(j);
                    ww.inv_val[k] = inv5[cur[j]];
                    k++;
                }
                assert(k == 7);
                c.w7_words.push_back(ww);
            }
            return;
        }
        rec(r + 1, started);
        int max_s = started ? 4 : 1;
        uint8_t saved[12]; memcpy(saved, cur, 12);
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
// ULTRA-FAST 64-WAY ALLOW64 WEIGHT-7 HYPERPLANE AVOIDANCE SOLVER
// ============================================================================
struct BlkRow {
    const uint64_t *lut; // points to ALLOW64[cid] (5 uint64_t entries)
    uint8_t idx[6];      // variable positions (< 6 for blk2, < 9 for blk3); unused padded to 0
    uint8_t c[6];        // coeffs (0..4); unused padded to 0
};

struct SmallRow {
    uint8_t nterms;
    uint8_t idx[5];
    uint8_t c_norm[5]; // forbidden x_k = MOD5[sum c_norm[t] * x[idx[t]]]
};

struct SolverStats {
    long long triples = 0;
    long long zero_kills = 0;
    long long blk1_leaves = 0;
    long long blk2_surv = 0;
    long long w7_surv = 0;
    long long div_algs = 0;
};

// Returns true iff a FULL rank-12 6D division algebra is found (or planted w7 solution if planted_only=true).
bool solve_triple_w7_64way(
    const uint8_t prod_det12[924],
    const Mat6x12 &G1,
    const Mat6x12 &G2,
    const ClassRec &Cc,
    const Perm12 &tau,
    SolverStats &st,
    bool planted_only = false,
    array<uint8_t, 12> *out_x = nullptr
) {
    st.triples++;

    // Step 1: Extract all active Weight-7 linear inequations (wt >= 2)
    struct RawRow {
        uint8_t pos[7];
        uint8_t val[7];
        uint16_t mask;
        uint8_t wt;
    };
    RawRow raw[260];
    int nrows = 0;
    int low_deg[12] = {}; // weighted count of low-weight rows containing coordinate j
    uint16_t low_masks[260];
    int n_low = 0;

    for (const auto &ww : Cc.w7_words) {
        int mp[7];
        int mmask = 0;
        for (int m = 0; m < 7; m++) {
            int p = tau[ww.pos[m]];
            mp[m] = p;
            mmask |= (1 << p);
        }
        RawRow rr{};
        int wt = 0;
        uint16_t nz_mask = 0;
        for (int m = 0; m < 7; m++) {
            uint8_t pd = prod_det12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
            if (pd) {
                rr.pos[wt] = static_cast<uint8_t>(mp[m]);
                rr.val[wt] = mul5[pd][ww.inv_val[m]];
                nz_mask |= static_cast<uint16_t>(1u << mp[m]);
                wt++;
            }
        }
        if (wt == 0) { st.zero_kills++; return false; }
        if (wt == 1) continue;
        rr.mask = nz_mask;
        rr.wt = static_cast<uint8_t>(wt);
        raw[nrows++] = rr;
        if (wt <= 5) {
            low_masks[n_low++] = nz_mask;
            int w_score = (wt == 2) ? 1000 : (wt == 3 ? 200 : (wt == 4 ? 30 : 4));
            for (int t = 0; t < wt; t++) low_deg[rr.pos[t]] += w_score;
        }
    }

    // Step 2: Fast low-weight dynamic variable ordering ord[0..11] (O(12 * n_low) ~ 1 us!)
    // Pick ord[0] = highest low_deg coordinate (normalize x_{ord[0]} = 1!)
    // Greedily pick ord[1..8] to pack low-weight rows into 0..5 and 0..8!
    int ord[12];
    int inv_ord[12];
    uint16_t picked_mask = 0;
    {
        int v0 = 0;
        for (int v = 1; v < 12; v++) if (low_deg[v] > low_deg[v0]) v0 = v;
        ord[0] = v0; inv_ord[v0] = 0; picked_mask = static_cast<uint16_t>(1u << v0);
    }
    for (int step = 1; step < 9; step++) {
        int best_v = -1, best_sc = -1;
        for (int v = 0; v < 12; v++) {
            if ((picked_mask >> v) & 1u) continue;
            uint16_t nm = static_cast<uint16_t>(picked_mask | (1u << v));
            int sc = 0;
            for (int i = 0; i < n_low; i++) {
                uint16_t rm = low_masks[i];
                if ((rm & picked_mask) == rm) continue;
                if ((rm & nm) == rm) sc += 2000;
                else if (rm & (1u << v)) {
                    int rem = __builtin_popcount(rm & ~nm);
                    sc += (rem == 1) ? 120 : (rem == 2 ? 12 : 1);
                }
            }
            if (sc > best_sc) { best_sc = sc; best_v = v; }
        }
        ord[step] = best_v;
        inv_ord[best_v] = step;
        picked_mask |= static_cast<uint16_t>(1u << best_v);
    }
    {
        int step = 9;
        for (int v = 0; v < 12; v++) if (!((picked_mask >> v) & 1u)) {
            ord[step] = v; inv_ord[v] = step; step++;
        }
        assert(step == 12);
    }

    // Step 3: Partition rows into flat zero-truncation arrays:
    //   - blk1 (flat 240 rows, bucketed by max_pos in 1..5 via off1[0..6])
    //   - blk2 (max_pos in 6..8)
    //   - blk3 (max_pos in 9..11)
    uint8_t row_mp[260];
    int cnt_k[6] = {};
    for (int r = 0; r < nrows; r++) {
        const RawRow &rr = raw[r];
        int mp = -1;
        for (int t = 0; t < rr.wt; t++) {
            int op = inv_ord[rr.pos[t]];
            if (op > mp) mp = op;
        }
        row_mp[r] = static_cast<uint8_t>(mp);
        if (mp <= 5) cnt_k[mp]++;
    }
    int off1[7] = {};
    for (int k = 1; k <= 5; k++) off1[k + 1] = off1[k] + cnt_k[k];
    int cur1[6];
    for (int k = 0; k < 6; k++) cur1[k] = off1[k];

    SmallRow blk1[260];
    BlkRow blk2[260], blk3[260];
    int n_blk2 = 0, n_blk3 = 0;

    for (int r = 0; r < nrows; r++) {
        const RawRow &rr = raw[r];
        int max_p = row_mp[r];
        int op[7];
        for (int t = 0; t < rr.wt; t++) op[t] = inv_ord[rr.pos[t]];
        if (max_p <= 5) {
            SmallRow &sr = blk1[cur1[max_p]++];
            uint8_t c_last = 0;
            for (int t = 0; t < rr.wt; t++) if (op[t] == max_p) { c_last = rr.val[t]; break; }
            uint8_t inv_last = inv5[c_last];
            int nt = 0;
            for (int t = 0; t < rr.wt; t++) if (op[t] != max_p) {
                sr.idx[nt] = static_cast<uint8_t>(op[t]);
                sr.c_norm[nt] = neg5[mul5[rr.val[t]][inv_last]];
                nt++;
            }
            sr.nterms = static_cast<uint8_t>(nt);
        } else if (max_p <= 8) {
            BlkRow br{};
            int c6 = 0, c7 = 0, c8 = 0, nt = 0;
            for (int t = 0; t < rr.wt; t++) {
                int p = op[t];
                if (p == 6) c6 = rr.val[t];
                else if (p == 7) c7 = rr.val[t];
                else if (p == 8) c8 = rr.val[t];
                else { br.idx[nt] = static_cast<uint8_t>(p); br.c[nt] = rr.val[t]; nt++; }
            }
            br.lut = ALLOW64[c6 * 25 + c7 * 5 + c8];
            blk2[n_blk2++] = br;
        } else {
            BlkRow br{};
            int c9 = 0, c10 = 0, c11 = 0, nt = 0;
            for (int t = 0; t < rr.wt; t++) {
                int p = op[t];
                if (p == 9) c9 = rr.val[t];
                else if (p == 10) c10 = rr.val[t];
                else if (p == 11) c11 = rr.val[t];
                else { br.idx[nt] = static_cast<uint8_t>(p); br.c[nt] = rr.val[t]; nt++; }
            }
            br.lut = ALLOW64[c9 * 25 + c10 * 5 + c11];
            blk3[n_blk3++] = br;
        }
    }

    // Step 4: Iterative Block-1 DFS (k = 1..5), followed by 64-way Block-2 & 64-way Block-3!
    uint8_t x[12];
    x[0] = 1;
    uint8_t stk_m[6];

    auto calc_blk1 = [&](int k) -> uint8_t {
        uint8_t al = 0x1E;
        int lo = off1[k], hi = off1[k + 1];
        for (int i = lo; i < hi; i++) {
            const SmallRow &sr = blk1[i];
            uint32_t s = 0;
            for (int t = 0; t < sr.nterms; t++) s += sr.c_norm[t] * x[sr.idx[t]];
            al &= static_cast<uint8_t>(~(1u << MOD5[s]));
            if (!al) return 0;
        }
        return al;
    };

    int k = 1;
    stk_m[1] = calc_blk1(1);

    while (k >= 1) {
        uint8_t m = stk_m[k];
        if (!m) { k--; continue; }
        uint8_t v = static_cast<uint8_t>(__builtin_ctz(m));
        stk_m[k] = static_cast<uint8_t>(m & (m - 1));
        x[k] = v;

        if (k < 5) {
            k++;
            stk_m[k] = calc_blk1(k);
            continue;
        }

        // Depth 5 leaf -> 64-way Block 2 evaluation (x6, x7, x8)!
        st.blk1_leaves++;
        uint64_t alive2 = ~0ULL;
        for (int i = 0; i < n_blk2; i++) {
            const BlkRow &br = blk2[i];
            uint32_t s = br.c[0] * x[br.idx[0]] + br.c[1] * x[br.idx[1]]
                       + br.c[2] * x[br.idx[2]] + br.c[3] * x[br.idx[3]]
                       + br.c[4] * x[br.idx[4]] + br.c[5] * x[br.idx[5]];
            alive2 &= br.lut[MOD5[s]];
            if (!alive2) break;
        }
        while (alive2) {
            int b2 = __builtin_ctzll(alive2);
            alive2 &= alive2 - 1;
            st.blk2_surv++;
            x[6] = static_cast<uint8_t>(1 + (b2 & 3));
            x[7] = static_cast<uint8_t>(1 + ((b2 >> 2) & 3));
            x[8] = static_cast<uint8_t>(1 + ((b2 >> 4) & 3));

            // 64-way Block 3 evaluation (x9, x10, x11)!
            uint64_t alive3 = ~0ULL;
            for (int i = 0; i < n_blk3; i++) {
                const BlkRow &br = blk3[i];
                uint32_t s = br.c[0] * x[br.idx[0]] + br.c[1] * x[br.idx[1]]
                           + br.c[2] * x[br.idx[2]] + br.c[3] * x[br.idx[3]]
                           + br.c[4] * x[br.idx[4]] + br.c[5] * x[br.idx[5]];
                alive3 &= br.lut[MOD5[s]];
                if (!alive3) break;
            }
            while (alive3) {
                int b3 = __builtin_ctzll(alive3);
                alive3 &= alive3 - 1;
                st.w7_surv++;
                x[9]  = static_cast<uint8_t>(1 + (b3 & 3));
                x[10] = static_cast<uint8_t>(1 + ((b3 >> 2) & 3));
                x[11] = static_cast<uint8_t>(1 + ((b3 >> 4) & 3));

                if (planted_only) {
                    if (out_x) for (int o = 0; o < 12; o++) (*out_x)[ord[o]] = x[o];
                    return true;
                }
                // Full exact 3,906-codeword check!
                array<uint8_t, 12> d{};
                for (int o = 0; o < 12; o++) d[ord[o]] = inv5[x[o]];
                bool all_ok = true;
                for (const auto &cw : Cc.all_proj_cw) {
                    uint8_t dw[12];
                    for (int j = 0; j < 12; j++) dw[tau[j]] = mul5[d[tau[j]]][cw[j]];
                    if (direct_det_G1_diag_G2(G1, G2, dw) == 0) { all_ok = false; break; }
                }
                if (all_ok) {
                    st.div_algs++;
                    if (out_x) for (int o = 0; o < 12; o++) (*out_x)[ord[o]] = d[ord[o]];
                    return true;
                }
            }
        }
    }
    return false;
}

// ============================================================================
// CosetPlan + MI coset generator (for a fixed a = order[u], only classes w >= u!)
// ============================================================================
struct CosetPlan {
    array<int, 12> p{}, inv_p{}, pred_mask{}, desc_cnt{};
    array<vector<array<uint8_t, 6>>, 12> blks_at;
};

CosetPlan build_plan(const ClassRec &cc) {
    CosetPlan pl;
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
        pl.p[pos++] = best_v; picked[best_v] = true;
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
                else { int ov = __builtin_popcount(blk & nm); if (ov >= 4) score += ov * ov; }
            }
            if (score > best_score) { best_score = score; best_v = v; }
        }
        pl.p[pos++] = best_v; picked[best_v] = true; cur_mask |= (1 << best_v);
    }
    for (int i = 0; i < 12; i++) pl.inv_p[pl.p[i]] = i;
    bool lt[12][12] = {};
    for (const auto &u : cc.perm_mon) {
        int i0 = -1;
        for (int i = 0; i < 12; i++) if (u[pl.p[i]] != pl.p[i]) { i0 = i; break; }
        if (i0 == -1) continue;
        lt[i0][pl.inv_p[u[pl.p[i0]]]] = true;
    }
    for (int k = 0; k < 12; k++)
        for (int i = 0; i < 12; i++) if (lt[i][k])
            for (int j = 0; j < 12; j++) if (lt[k][j]) lt[i][j] = true;
    for (int k = 0; k < 12; k++) {
        int pm = 0, dc = 0;
        for (int i = 0; i < k; i++) if (lt[i][k]) pm |= (1 << i);
        for (int j = k + 1; j < 12; j++) if (lt[k][j]) dc++;
        pl.pred_mask[k] = pm; pl.desc_cnt[k] = dc;
    }
    for (int blk : cc.S6) {
        array<uint8_t, 6> idx{}; int n = 0;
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

struct MICoset {
    int rank_c;      // rank w in 0..30 (c = order[w])
    int c;
    int orb_id;      // A_a-orbit ID within rank_c
    uint64_t perm_key;
    uint64_t bs[15];
};

struct Head2 { uint64_t w0, w1; };

// Single-pass 31-bit MI generator using inversion symmetry (14.8s + ~2s expansion for ALL 31 classes!):
// Generates all 496 pairs (u <= v) with larger |PAut| on b=order[u], then inverts A_b * sigma^{-1}
// into packed (rank_w << 56) | canon_perm_key for all u = 0..30 (total 37.8M uint64_t = 302 MB)!
vector<vector<uint64_t>> gen_all_mi_packed(
    const vector<int> &order,
    const vector<ClassRec> &cls,
    const vector<CosetPlan> &plans,
    int num_threads
) {
    uint32_t comp_mask[4096] = {};
    for (int a = 0; a < 31; a++)
        for (int blk : cls[a].S6) comp_mask[0xFFF ^ blk] |= (1u << a);

    struct Job { int u, b; uint32_t tmask; int sk, v0; };
    vector<Job> jobs;
    for (int u = 0; u < 31; u++) {
        int b = order[u];
        uint32_t tm = 0;
        for (int v = u; v < 31; v++) tm |= (1u << order[v]);
        if (cls[b].paut_sz <= 8 && plans[b].desc_cnt[0] < 11) {
            for (int v0 = 0; v0 < 12; v0++) {
                if (11 - v0 < plans[b].desc_cnt[0]) break;
                jobs.push_back({u, b, tm, 1, v0});
            }
        } else {
            jobs.push_back({u, b, tm, 0, 0});
        }
    }

    int rank_of[31];
    for (int u = 0; u < 31; u++) rank_of[order[u]] = u;

    // Collect raw (v, sigma) per u (where u <= v, b=order[u], a=order[v], sigma(M_b) MI with M_a)
    vector<vector<uint64_t>> raw_by_u(31); // packed (v << 56) | pack_perm(sigma)
    mutex mtx;
    atomic<size_t> nj{0};
    auto wf = [&]() {
        vector<vector<uint64_t>> loc(31);
        while (true) {
            size_t ji = nj.fetch_add(1);
            if (ji >= jobs.size()) break;
            const auto &jb = jobs[ji];
            const CosetPlan &pl = plans[jb.b];
            int val[12], sun = 0xFFF;
            if (jb.sk == 1) { val[0] = jb.v0; sun ^= (1 << jb.v0); }
            auto dfs = [&](auto &&self, int k, int unused, uint32_t alive) -> void {
                if (k == 12) {
                    if (alive) {
                        Perm12 sig{};
                        for (int i = 0; i < 12; i++) sig[pl.p[i]] = val[i];
                        uint64_t pk = pack_perm(sig);
                        uint32_t tmp = alive;
                        while (tmp) {
                            int a = __builtin_ctz(tmp); tmp &= tmp - 1;
                            int v = rank_of[a];
                            loc[jb.u].push_back((static_cast<uint64_t>(v) << 56) | pk);
                        }
                    }
                    return;
                }
                int lb = 0, pm = pl.pred_mask[k];
                while (pm) { int i = __builtin_ctz(pm); pm &= pm - 1; if (val[i] + 1 > lb) lb = val[i] + 1; }
                int na = pl.desc_cnt[k];
                int avail = unused & (~((1 << lb) - 1));
                const auto &blks = pl.blks_at[k];
                bool hb = !blks.empty();
                while (avail) {
                    int v = __builtin_ctz(avail); avail &= avail - 1;
                    if (na && __builtin_popcount(unused & (~((1 << (v + 1)) - 1))) < na) break;
                    val[k] = v;
                    uint32_t nalive = alive;
                    if (hb) {
                        for (const auto &idx : blks) {
                            int nb = (1<<val[idx[0]])|(1<<val[idx[1]])|(1<<val[idx[2]])
                                   | (1<<val[idx[3]])|(1<<val[idx[4]])|(1<<val[idx[5]]);
                            nalive &= ~comp_mask[nb];
                            if (!nalive) break;
                        }
                        if (!nalive) continue;
                    }
                    self(self, k + 1, unused ^ (1 << v), nalive);
                }
            };
            dfs(dfs, jb.sk, sun, jb.tmask);
        }
        lock_guard<mutex> lk(mtx);
        for (int u = 0; u < 31; u++)
            if (!loc[u].empty()) raw_by_u[u].insert(raw_by_u[u].end(), loc[u].begin(), loc[u].end());
    };
    vector<thread> ths;
    for (int t = 0; t < num_threads; t++) ths.emplace_back(wf);
    for (auto &th : ths) th.join();

    // Expand each u in parallel: for each (v, sig) in raw_by_u[u], invert sig -> inv_sig,
    // apply all h in A_b (b = order[u]) to get canon(h * inv_sig, A_a) (a = order[v]), sort & deduplicate!
    vector<vector<uint64_t>> mi_by_u(31);
    atomic<int> nu{0};
    auto exp_w = [&]() {
        while (true) {
            int u = nu.fetch_add(1);
            if (u >= 31) break;
            int b = order[u];
            const auto &aut_b = cls[b].perm_mon;
            auto &dst = mi_by_u[u];
            dst.reserve(raw_by_u[u].size() * 4);
            for (uint64_t item : raw_by_u[u]) {
                int v = static_cast<int>(item >> 56);
                int a = order[v];
                const auto &aut_a = cls[a].perm_mon;
                Perm12 inv_sig = invert12(unpack_perm(item & 0xFFFFFFFFFFFFULL));
                uint64_t v_hi = static_cast<uint64_t>(v) << 56;
                if (u == v) {
                    // For u == v, raw_by_u[u] ALREADY contains ALL MI left cosets of A_b (self-inverse set)!
                    dst.push_back(v_hi | canonical_coset_key(unpack_perm(item & 0xFFFFFFFFFFFFULL), aut_a));
                } else {
                    for (const auto &h : aut_b) {
                        dst.push_back(v_hi | canonical_coset_key(compose12(h, inv_sig), aut_a));
                    }
                }
            }
            sort(dst.begin(), dst.end());
            dst.erase(unique(dst.begin(), dst.end()), dst.end());
            vector<uint64_t>().swap(raw_by_u[u]); // free immediately
        }
    };
    vector<thread> eths;
    for (int t = 0; t < num_threads; t++) eths.emplace_back(exp_w);
    for (auto &th : eths) th.join();
    return mi_by_u;
}

// Materialize full MICoset vector (with bs[15] and zero-hash lower_bound orb_id) for a single u
vector<MICoset> materialize_u(
    int u,
    const vector<uint64_t> &packed_u,
    const vector<int> &order,
    const vector<ClassRec> &cls,
    int start_w[32],
    int end_w[32]
) {
    int a = order[u];
    vector<MICoset> mi(packed_u.size());
    for (int w = 0; w < 32; w++) { start_w[w] = 0; end_w[w] = 0; }
    for (size_t i = 0; i < packed_u.size(); i++) {
        int w = static_cast<int>(packed_u[i] >> 56);
        int c = order[w];
        uint64_t pk = packed_u[i] & 0xFFFFFFFFFFFFULL;
        mi[i].rank_c = w;
        mi[i].c = c;
        mi[i].orb_id = -1;
        mi[i].perm_key = pk;
        memset(mi[i].bs, 0, sizeof(mi[i].bs));
        Perm12 tau = unpack_perm(pk);
        for (int blk : cls[c].S6) {
            int nb = 0, tmp = blk;
            while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << tau[bit]); }
            int idx = S6T.mask_to_idx[nb];
            mi[i].bs[idx >> 6] |= (1ULL << (idx & 63));
        }
        end_w[w] = static_cast<int>(i) + 1;
    }
    for (int w = u; w < 31; w++) {
        start_w[w] = (w == u) ? 0 : end_w[w - 1];
        if (end_w[w] < start_w[w]) end_w[w] = start_w[w];
    }
    // Zero-hash orbit ID assignment via binary search on sorted slice [start_w[w], end_w[w])!
    for (int w = u; w < 31; w++) {
        int c = order[w];
        int lo = start_w[w], hi = end_w[w];
        int oid = 0;
        for (int i = lo; i < hi; i++) {
            if (mi[i].orb_id != -1) continue;
            Perm12 sig = unpack_perm(mi[i].perm_key);
            for (const auto &g : cls[a].perm_mon) {
                uint64_t nk = canonical_coset_key(compose12(g, sig), cls[c].perm_mon);
                auto it = lower_bound(mi.begin() + lo, mi.begin() + hi, nk,
                                      [](const MICoset &m, uint64_t val) { return m.perm_key < val; });
                assert(it != mi.begin() + hi && it->perm_key == nk);
                it->orb_id = oid;
            }
            oid++;
        }
    }
    return mi;
}

int main(int argc, char **argv) {
    init_tables();
    string dir = "."; // PACKAGING: was an absolute path; pass --dir
    int num_threads = 4;
    bool count_only = false;
    bool bench_100 = false;
    bool export_100 = false;
    bool quick_export_100 = false;
    int u_start = 0, u_end = 30;

    for (int i = 1; i < argc; i++) {
        string arg = argv[i];
        if (arg == "--dir" && i + 1 < argc) dir = argv[++i];
        else if (arg == "--threads" && i + 1 < argc) num_threads = stoi(argv[++i]);
        else if (arg == "--count-only") count_only = true;
        else if (arg == "--bench-100") bench_100 = true;
        else if (arg == "--export-100") export_100 = true;
        else if (arg == "--quick-export-100") { quick_export_100 = true; export_100 = true; count_only = true; }
        else if (arg == "--u-start" && i + 1 < argc) u_start = stoi(argv[++i]);
        else if (arg == "--u-end" && i + 1 < argc) u_end = stoi(argv[++i]);
    }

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
            precompute_class(c);
        }
    }

    // Decreasing |PAut_mon| ordering
    vector<int> order(31);
    for (int i = 0; i < 31; i++) order[i] = i;
    sort(order.begin(), order.end(), [&](int x, int y) {
        if (cls[x].paut_sz != cls[y].paut_sz) return cls[x].paut_sz > cls[y].paut_sz;
        return x < y;
    });

    // Self-test: Planted recovery on all 31 classes with 64-way ALLOW64 solver!
    {
        mt19937 rng(987654);
        for (int c = 0; c < 31; c++) {
            Perm12 tau = {0,1,2,3,4,5,6,7,8,9,10,11};
            shuffle(tau.begin(), tau.end(), rng);
            array<uint8_t, 12> x_plant{};
            for (int j = 0; j < 12; j++) x_plant[j] = static_cast<uint8_t>(1 + (rng() % 4));
            uint8_t prod12[924];
            for (int i = 0; i < 924; i++) prod12[i] = static_cast<uint8_t>(1 + (rng() % 4));
            bool fixed = false;
            for (int iter = 0; iter < 50 && !fixed; iter++) {
                fixed = true;
                for (const auto &ww : cls[c].w7_words) {
                    int mmask = 0, mp[7];
                    for (int m = 0; m < 7; m++) { mp[m] = tau[ww.pos[m]]; mmask |= (1 << mp[m]); }
                    uint8_t sum = 0;
                    for (int m = 0; m < 7; m++) {
                        uint8_t pd = prod12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
                        sum = add5[sum][mul5[mul5[pd][ww.inv_val[m]]][x_plant[mp[m]]]];
                    }
                    if (sum == 0) {
                        int m_tweak = static_cast<int>(rng() % 7);
                        int sidx = S6T.mask_to_idx[mmask ^ (1 << mp[m_tweak])];
                        prod12[sidx] = static_cast<uint8_t>((prod12[sidx] % 4) + 1);
                        fixed = false;
                    }
                }
            }
            assert(fixed);
            SolverStats st{};
            array<uint8_t, 12> x_rec{};
            assert(solve_triple_w7_64way(prod12, cls[0].G, cls[0].G, cls[c], tau, st, true, &x_rec));
            for (const auto &ww : cls[c].w7_words) {
                int mmask = 0, mp[7];
                for (int m = 0; m < 7; m++) { mp[m] = tau[ww.pos[m]]; mmask |= (1 << mp[m]); }
                uint8_t sum = 0;
                for (int m = 0; m < 7; m++) {
                    uint8_t pd = prod12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
                    sum = add5[sum][mul5[mul5[pd][ww.inv_val[m]]][x_rec[mp[m]]]];
                }
                assert(sum != 0);
            }
        }
        cout << "[OK] Self-test: 64-way ALLOW64 solver recovered planted x* on 31/31 classes M_0..M_30!\n" << flush;
    }

    vector<CosetPlan> plans(31);
    for (int i = 0; i < 31; i++) plans[i] = build_plan(cls[i]);

    // Mode: --bench-100 (load stratified_100_orbits.txt and benchmark 64-way solver!)
    if (bench_100) {
        struct BenchOrb {
            int u, v, a, b;
            Perm12 sig;
            long long expected_triples;
        };
        vector<BenchOrb> orbs;
        {
            ifstream fin(dir + "/stratified_100_orbits.txt");
            assert(fin.good());
            string line;
            while (getline(fin, line)) {
                if (line.empty() || line[0] == '#') continue;
                istringstream iss(line);
                BenchOrb bo{};
                iss >> bo.u >> bo.v >> bo.a >> bo.b;
                for (int j = 0; j < 12; j++) iss >> bo.sig[j];
                iss >> bo.expected_triples;
                orbs.push_back(bo);
            }
        }
        cout << "[INFO] Benchmarking 64-way ALLOW64 solver on " << orbs.size()
             << " stratified orbits (" << num_threads << " threads)...\n" << flush;

        // Group orbits by u so we only generate mi_ge_u once per u!
        map<int, vector<int>> by_u;
        for (size_t i = 0; i < orbs.size(); i++) by_u[orbs[i].u].push_back(static_cast<int>(i));

        SolverStats grand{};
        long long total_w7_us_1t = 0;
        long long total_scan_us_1t = 0;
        auto tb0 = chrono::steady_clock::now();

        ofstream flog(dir + "/bench_100_checksums.txt");
        flog << "# u v a b p0..p11 s3_triples w7_surv div_algs\n";

        auto tgen0 = chrono::steady_clock::now();
        auto mi_by_u = gen_all_mi_packed(order, cls, plans, num_threads);
        auto tgen1 = chrono::steady_clock::now();
        cout << "[OK] Single-pass 31-bit MI generator built ALL 31 classes in "
             << chrono::duration_cast<chrono::milliseconds>(tgen1 - tgen0).count() << " ms!\n" << flush;

        for (const auto &[u, oidxs] : by_u) {
            int a = order[u];
            int start_w[32], end_w[32];
            auto mi = materialize_u(u, mi_by_u[u], order, cls, start_w, end_w);

            vector<Head2> h2(mi.size());
            for (size_t i = 0; i < mi.size(); i++) h2[i] = {mi[i].bs[0], mi[i].bs[1]};

            for (int oi : oidxs) {
                const auto &bo = orbs[oi];
                // Find bo in mi slice [start_w[bo.v], end_w[bo.v])
                uint64_t pk = canonical_coset_key(bo.sig, cls[bo.b].perm_mon);
                int sig_idx = -1;
                for (int i = start_w[bo.v]; i < end_w[bo.v]; i++) {
                    if (mi[i].perm_key == pk) { sig_idx = i; break; }
                }
                assert(sig_idx != -1);
                int sig_oid = mi[sig_idx].orb_id;

                auto ts0 = chrono::steady_clock::now();
                uint64_t comp_sig[15] = {};
                for (int w = 0; w < 15; w++) {
                    uint64_t bits = mi[sig_idx].bs[w];
                    while (bits) {
                        int bit = (w << 6) + __builtin_ctzll(bits); bits &= bits - 1;
                        int ci = S6T.comp_idx[bit];
                        comp_sig[ci >> 6] |= (1ULL << (ci & 63));
                    }
                }
                uint64_t c0 = comp_sig[0], c1 = comp_sig[1];
                vector<int> matched;
                // Only scan w >= bo.v! For w == bo.v require orb_id >= sig_oid!
                for (int j = start_w[bo.v]; j < static_cast<int>(mi.size()); j++) {
                    if (mi[j].rank_c == bo.v && mi[j].orb_id < sig_oid) continue;
                    if ((h2[j].w0 & c0) | (h2[j].w1 & c1)) continue;
                    const uint64_t *tb = mi[j].bs;
                    bool hit = false;
                    for (int w = 2; w < 15; w++) if (tb[w] & comp_sig[w]) { hit = true; break; }
                    if (!hit) matched.push_back(j);
                }
                auto ts1 = chrono::steady_clock::now();
                total_scan_us_1t += chrono::duration_cast<chrono::microseconds>(ts1 - ts0).count();
                assert(static_cast<long long>(matched.size()) == bo.expected_triples);

                // Run 64-way solver across matched triples on num_threads
                Mat6x12 G2 = apply_perm12(cls[bo.b].G, bo.sig);
                uint8_t det2[924], prod12[924];
                permute_minors6(cls[bo.b].base_minors, bo.sig, det2);
                for (int i = 0; i < 924; i++) prod12[i] = mul5[cls[a].base_minors[i]][det2[i]];

                SolverStats ost{};
                atomic<size_t> nxt{0};
                atomic<long long> orb_w7_us{0};
                mutex omtx;
                auto wfn = [&]() {
                    SolverStats ls{};
                    auto k0 = chrono::steady_clock::now();
                    while (true) {
                        size_t idx = nxt.fetch_add(1);
                        if (idx >= matched.size()) break;
                        const auto &trec = mi[matched[idx]];
                        Perm12 tau = unpack_perm(trec.perm_key);
                        assert(!solve_triple_w7_64way(prod12, cls[a].G, G2, cls[trec.c], tau, ls));
                    }
                    auto k1 = chrono::steady_clock::now();
                    orb_w7_us.fetch_add(chrono::duration_cast<chrono::microseconds>(k1 - k0).count());
                    lock_guard<mutex> lk(omtx);
                    ost.triples += ls.triples; ost.zero_kills += ls.zero_kills;
                    ost.blk1_leaves += ls.blk1_leaves; ost.blk2_surv += ls.blk2_surv;
                    ost.w7_surv += ls.w7_surv; ost.div_algs += ls.div_algs;
                };
                vector<thread> ths;
                for (int t = 0; t < num_threads; t++) ths.emplace_back(wfn);
                for (auto &th : ths) th.join();

                total_w7_us_1t += orb_w7_us.load();
                grand.triples += ost.triples; grand.zero_kills += ost.zero_kills;
                grand.blk1_leaves += ost.blk1_leaves; grand.blk2_surv += ost.blk2_surv;
                grand.w7_surv += ost.w7_surv; grand.div_algs += ost.div_algs;

                flog << bo.u << " " << bo.v << " " << bo.a << " " << bo.b;
                for (int j = 0; j < 12; j++) flog << " " << bo.sig[j];
                flog << " " << ost.triples << " " << ost.w7_surv << " " << ost.div_algs << "\n";
            }
        }
        auto tb1 = chrono::steady_clock::now();
        long long wall_ms = chrono::duration_cast<chrono::milliseconds>(tb1 - tb0).count();
        cout << "\n================ 64-WAY ALLOW64 BENCHMARK ON " << orbs.size() << " STRATIFIED ORBITS ================\n";
        cout << "Total triples solved : " << grand.triples << "\n";
        cout << "Instant 0-row kills  : " << grand.zero_kills << "\n";
        cout << "Avg blk1 leaves/tri  : " << fixed << setprecision(2) << (grand.blk1_leaves * 1.0 / max(1LL, grand.triples)) << "\n";
        cout << "Avg blk2 surv/tri    : " << (grand.blk2_surv * 1.0 / max(1LL, grand.triples)) << "\n";
        cout << "Total w7 survivors   : " << grand.w7_surv << "\n";
        cout << "DIVISION ALGEBRAS    : " << grand.div_algs << "\n";
        cout << "1t W7 solver speed   : " << setprecision(2) << (total_w7_us_1t * 1.0 / max(1LL, grand.triples))
             << " us/triple (total 1t CPU = " << (total_w7_us_1t / 1000.0) << " ms)\n";
        cout << "1t 3-mode scan time  : " << (total_scan_us_1t / 1000.0) << " ms ("
             << (total_scan_us_1t / 1000.0 / orbs.size()) << " ms/orbit 1t)\n";
        cout << "Total wall (" << num_threads << "t, incl gen): " << wall_ms << " ms\n";
        return 0;
    }

    // =========================================================================
    // FULL S_3-REDUCED EXACT TRIPLE COUNT (count_only) OR FULL EXHAUSTION!
    // Uses cache-blocked 32-orbit batched 3-mode bitset scanning!
    // =========================================================================
    cout << "================================================================================\n";
    cout << (count_only ? "EXACT S_3-REDUCED 3-MODE MI TRIPLE COUNT (ALL 31 CLASSES, u <= v <= w)\n"
                        : "FULL STAGE 2 ASYMMETRIC EXHAUSTION (u=" + to_string(u_start) + ".." + to_string(u_end) + ")\n");
    cout << "Threads: " << num_threads << "\n";
    cout << "================================================================================\n" << flush;

    long long grand_s3_orbits = 0;
    long long grand_s3_triples = 0;
    SolverStats grand_st{};

    struct ExportOrb {
        int u, v, a, b;
        Perm12 sig;
        long long n_triples;
    };
    vector<ExportOrb> exported_orbs;

    auto tg0 = chrono::steady_clock::now();
    auto mi_by_u = gen_all_mi_packed(order, cls, plans, num_threads);
    auto tg1 = chrono::steady_clock::now();
    cout << "[OK] Single-pass 31-bit MI generator built ALL 31 classes in "
         << chrono::duration_cast<chrono::milliseconds>(tg1 - tg0).count() << " ms!\n" << flush;

    for (int u = u_start; u <= u_end; u++) {
        auto tu0 = chrono::steady_clock::now();
        int a = order[u];
        int start_w[32], end_w[32];
        auto mi = materialize_u(u, mi_by_u[u], order, cls, start_w, end_w);
        vector<uint64_t>().swap(mi_by_u[u]); // free packed memory after materializing u
        auto tu1 = chrono::steady_clock::now();

        struct OrbTask {
            int mi_idx;
            int v;
            int w_start;
            int w_end_inc;
            int min_oid_same_v;
        };
        vector<OrbTask> tasks;

        for (int w = u; w < 31; w++) {
            int lo = start_w[w], hi = end_w[w];
            int n_slice = hi - lo;
            if (n_slice == 0) continue;

            // Ordered orbit reps: first index i in [lo, hi) with each distinct orb_id!
            int max_oid = -1;
            for (int i = lo; i < hi; i++) if (mi[i].orb_id > max_oid) max_oid = mi[i].orb_id;
            vector<uint8_t> seen_oid(max_oid + 1, 0);
            vector<int> ord_reps;
            for (int i = lo; i < hi; i++) {
                if (!seen_oid[mi[i].orb_id]) {
                    seen_oid[mi[i].orb_id] = 1;
                    ord_reps.push_back(i);
                }
            }

            if (w == u) {
                for (int ridx : ord_reps) tasks.push_back({ridx, u, u, u, mi[ridx].orb_id});
                if (u < 30) {
                    vector<uint8_t> vis_t(n_slice, 0);
                    for (int i = lo; i < hi; i++) {
                        if (vis_t[i - lo]) continue;
                        queue<int> q;
                        vis_t[i - lo] = 1; q.push(i);
                        while (!q.empty()) {
                            int cur = q.front(); q.pop();
                            Perm12 usig = unpack_perm(mi[cur].perm_key);
                            uint64_t ik = canonical_coset_key(invert12(usig), cls[a].perm_mon);
                            auto it_i = lower_bound(mi.begin() + lo, mi.begin() + hi, ik,
                                                    [](const MICoset &m, uint64_t val) { return m.perm_key < val; });
                            assert(it_i != mi.begin() + hi && it_i->perm_key == ik);
                            int ii = static_cast<int>(it_i - mi.begin());
                            if (!vis_t[ii - lo]) { vis_t[ii - lo] = 1; q.push(ii); }
                            for (const auto &g : cls[a].perm_mon) {
                                uint64_t nk = canonical_coset_key(compose12(g, usig), cls[a].perm_mon);
                                auto it_g = lower_bound(mi.begin() + lo, mi.begin() + hi, nk,
                                                        [](const MICoset &m, uint64_t val) { return m.perm_key < val; });
                                assert(it_g != mi.begin() + hi && it_g->perm_key == nk);
                                int ni = static_cast<int>(it_g - mi.begin());
                                if (!vis_t[ni - lo]) { vis_t[ni - lo] = 1; q.push(ni); }
                            }
                        }
                        tasks.push_back({i, u, u + 1, 30, -1});
                    }
                }
            } else {
                for (int ridx : ord_reps) tasks.push_back({ridx, w, w, 30, mi[ridx].orb_id});
            }
        }

        // If quick_export_100: only retain the 3-4 stratified candidate tasks for this u!
        if (quick_export_100) {
            vector<OrbTask> picked;
            vector<int> cand_t;
            for (size_t ti = 0; ti < tasks.size(); ti++) {
                if ((u < 30 && tasks[ti].v > u) || (u == 30 && tasks[ti].v == 30)) cand_t.push_back(static_cast<int>(ti));
            }
            int want = (u < 7) ? 4 : 3;
            for (int k = 0; k < want && !cand_t.empty(); k++) {
                int ti = cand_t[(static_cast<size_t>(k) * cand_t.size()) / static_cast<size_t>(want)];
                picked.push_back(tasks[ti]);
            }
            tasks = std::move(picked);
        }

        // Group tasks into 64-orbit L1-transposed batches sharing the SAME (w_start, w_end_inc) range!
        struct Batch { int t_lo, t_hi, j_lo, j_hi; };
        vector<Batch> batches;
        for (size_t i = 0; i < tasks.size(); ) {
            size_t j = i;
            int ws = tasks[i].w_start, we = tasks[i].w_end_inc;
            while (j < tasks.size() && j - i < 64 && tasks[j].w_start == ws && tasks[j].w_end_inc == we) j++;
            batches.push_back({static_cast<int>(i), static_cast<int>(j), start_w[ws], end_w[we]});
            i = j;
        }

        atomic<size_t> next_b{0};
        atomic<long long> u_triples{0};
        SolverStats u_st{};
        vector<long long> task_triples(tasks.size(), 0);
        mutex umtx;

        auto worker = [&]() {
            SolverStats ls{};
            uint64_t col_ok[924]; // 7.4 KB L1-resident: bit k = 1 iff orbit k ALLOWS 6-subset idx!
            int v_b[64], moid_b[64];
            vector<int> hits_b[64];

            while (true) {
                size_t bi = next_b.fetch_add(1);
                if (bi >= batches.size()) break;
                const auto &bt = batches[bi];
                int nb = bt.t_hi - bt.t_lo;
                uint64_t init_mask = (nb == 64) ? ~0ULL : ((1ULL << nb) - 1ULL);
                for (int idx = 0; idx < 924; idx++) col_ok[idx] = init_mask;

                for (int k = 0; k < nb; k++) {
                    const auto &tk = tasks[bt.t_lo + k];
                    v_b[k] = tk.v;
                    moid_b[k] = tk.min_oid_same_v;
                    uint64_t clear_bit = ~(1ULL << k);
                    const uint64_t *sb = mi[tk.mi_idx].bs;
                    for (int w = 0; w < 15; w++) {
                        uint64_t bits = sb[w];
                        while (bits) {
                            int bit = (w << 6) + __builtin_ctzll(bits); bits &= bits - 1;
                            col_ok[S6T.comp_idx[bit]] &= clear_bit;
                        }
                    }
                    if (!count_only) hits_b[k].clear();
                }

                long long local_cnt[64] = {};
                const MICoset *mp = mi.data();
                for (int j = bt.j_lo; j < bt.j_hi; j++) {
                    uint64_t alive = init_mask;
                    const uint64_t *tb = mp[j].bs;
                    for (int w = 0; w < 15; w++) {
                        uint64_t bits = tb[w];
                        int base_idx = w << 6;
                        while (bits) {
                            int bpos = __builtin_ctzll(bits);
                            bits &= bits - 1;
                            alive &= col_ok[base_idx + bpos];
                            if (!alive) goto next_tau;
                        }
                    }
                    {
                        int rc = mp[j].rank_c;
                        int oid = mp[j].orb_id;
                        while (alive) {
                            int k = __builtin_ctzll(alive);
                            alive &= alive - 1;
                            if (rc == v_b[k] && oid < moid_b[k]) continue;
                            local_cnt[k]++;
                            if (!count_only) hits_b[k].push_back(j);
                        }
                    }
                    next_tau:;
                }

                long long bsum = 0;
                for (int k = 0; k < nb; k++) {
                    task_triples[bt.t_lo + k] = local_cnt[k];
                    bsum += local_cnt[k];
                    if (!count_only && local_cnt[k] > 0) {
                        const auto &tk = tasks[bt.t_lo + k];
                        int b = order[tk.v];
                        Perm12 sig = unpack_perm(mi[tk.mi_idx].perm_key);
                        Mat6x12 G2 = apply_perm12(cls[b].G, sig);
                        uint8_t det2[924], prod12[924];
                        permute_minors6(cls[b].base_minors, sig, det2);
                        for (int i = 0; i < 924; i++) prod12[i] = mul5[cls[a].base_minors[i]][det2[i]];
                        for (int tidx : hits_b[k]) {
                            Perm12 tau = unpack_perm(mp[tidx].perm_key);
                            if (solve_triple_w7_64way(prod12, cls[a].G, G2, cls[mp[tidx].c], tau, ls)) {
                                lock_guard<mutex> lk(umtx);
                                cout << "\n*** COUNTEREXAMPLE FOUND!! u=" << u << " a=" << a << " b=" << b
                                     << " c=" << mp[tidx].c << " ***\n" << flush;
                            }
                        }
                    }
                }
                u_triples.fetch_add(bsum);
            }
            if (!count_only) {
                lock_guard<mutex> lk(umtx);
                u_st.triples += ls.triples; u_st.zero_kills += ls.zero_kills;
                u_st.blk1_leaves += ls.blk1_leaves; u_st.blk2_surv += ls.blk2_surv;
                u_st.w7_surv += ls.w7_surv; u_st.div_algs += ls.div_algs;
            }
        };

        vector<thread> ths;
        for (int t = 0; t < num_threads; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();

        auto tu2 = chrono::steady_clock::now();
        long long gen_ms = chrono::duration_cast<chrono::milliseconds>(tu1 - tu0).count();
        long long scan_ms = chrono::duration_cast<chrono::milliseconds>(tu2 - tu1).count();
        long long ut = u_triples.load();

        grand_s3_orbits += static_cast<long long>(tasks.size());
        grand_s3_triples += ut;
        grand_st.triples += u_st.triples; grand_st.w7_surv += u_st.w7_surv; grand_st.div_algs += u_st.div_algs;

        // Export 3-4 stratified orbits per u (total ~100 orbits across all 31 classes!)
        // Only export tasks with w_end_inc == 30 and v > u (or u == 30) so bench_100 matches cleanly!
        if (export_100) {
            vector<int> cand_t;
            for (size_t ti = 0; ti < tasks.size(); ti++) {
                if ((u < 30 && tasks[ti].v > u) || (u == 30 && tasks[ti].v == 30)) {
                    if (task_triples[ti] > 0) cand_t.push_back(static_cast<int>(ti));
                }
            }
            int want = (u < 7) ? 4 : 3; // 7*4 + 24*3 = 28 + 72 = 100 exact!
            if (!cand_t.empty()) {
                for (int k = 0; k < want; k++) {
                    int ti = cand_t[(static_cast<size_t>(k) * cand_t.size()) / static_cast<size_t>(want)];
                    const auto &tk = tasks[ti];
                    exported_orbs.push_back({u, tk.v, a, order[tk.v], unpack_perm(mi[tk.mi_idx].perm_key), task_triples[ti]});
                }
            }
        }

        cout << "  u=" << setw(2) << u << " (M_" << setw(2) << a << ", |PAut|=" << setw(3) << cls[a].paut_sz
             << "): mi_ge_u=" << setw(7) << mi.size() << ", tasks=" << setw(6) << tasks.size()
             << ", S3_triples=" << setw(10) << ut
             << " | gen=" << setw(4) << gen_ms << "ms, " << (count_only ? "scan=" : "scan+w7=") << setw(5) << scan_ms << "ms";
        if (!count_only) cout << " | w7_surv=" << u_st.w7_surv << " div=" << u_st.div_algs;
        cout << "\n" << flush;
    }

    if (export_100) {
        ofstream fout(dir + "/stratified_100_orbits.txt");
        assert(fout.good());
        fout << "# 100 stratified S_3-reduced MI pair orbits across all 31 classes M_0..M_30 (for CPU/CUDA/Python cross-check)\n";
        fout << "# Format: u v a b p0..p11 exact_s3_triples\n";
        for (const auto &eo : exported_orbs) {
            fout << eo.u << " " << eo.v << " " << eo.a << " " << eo.b;
            for (int j = 0; j < 12; j++) fout << " " << eo.sig[j];
            fout << " " << eo.n_triples << "\n";
        }
        cout << "[OK] Exported " << exported_orbs.size() << " stratified orbits to " << dir << "/stratified_100_orbits.txt\n";
    }

    auto t1 = chrono::steady_clock::now();
    cout << "\n================================================================================\n";
    cout << "GRAND S_3-REDUCED ORBIT TASKS : " << grand_s3_orbits << "\n";
    cout << "GRAND S_3-REDUCED 3-MODE TRIPLES : " << grand_s3_triples << "\n";
    if (!count_only) {
        cout << "GRAND W7 SURVIVORS : " << grand_st.w7_surv << ", DIVISION ALGEBRAS : " << grand_st.div_algs << "\n";
    }
    cout << "Total wall elapsed (" << num_threads << "t): "
         << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
