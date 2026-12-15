/*
 * ============================================================================
 * INDEPENDENT CUDA VERIFIER A (verify_cuda_a.cu)
 * Target A: R_{F_5}(D) >= 13 for ALL 6-dimensional division algebras D / F_5
 * ============================================================================
 * Algorithm A:
 *   - Exact S_3 mode-symmetry reduction (u <= v <= w, decreasing |PAut_mon|)
 *   - 15 x uint64_t 924-bit support bitsets + GPU-accelerated 3-mode screening
 *   - 64-way ALLOW64[125][5] bit-parallel Weight-7 Hyperplane Avoidance solver
 *     with dynamic low-weight ordering on coords 0..5, 64-way Block 2 (6..8),
 *     and 64-way Block 3 (9..11) — 100% zero-heap, zero-float, exact GF(5)
 *   - Exact 3,906-codeword fallback verification on every Weight-7 survivor
 *
 * Compilation:
 *   CUDA GPU : nvcc -O3 -std=c++17 verify_cuda_a.cu -o verify_cuda_a
 *   CPU Host : clang++ -std=c++20 -O3 -Wall -Wextra -Werror -DHOST_ONLY -x c++ verify_cuda_a.cu -o verify_cuda_a_cpu
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define HD __host__ __device__
#define CUDA_CHECK(call) do { \
    cudaError_t err__ = (call); \
    if (err__ != cudaSuccess) { \
        fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err__)); \
        exit(1); \
    } \
} while (0)
#else
#define HD
#endif

using namespace std;

HD inline int ctz32_a(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return __ffs(static_cast<int>(x)) - 1;
#else
    return __builtin_ctz(x);
#endif
}

HD inline int ctz64_a(uint64_t x) {
#if defined(__CUDA_ARCH__)
    return __ffsll(static_cast<long long>(x)) - 1;
#else
    return __builtin_ctzll(x);
#endif
}

HD inline int popcnt32_a(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return __popc(x);
#else
    return __builtin_popcount(x);
#endif
}

namespace cuda_a {

static constexpr uint8_t ADD5[5][5] = {
    {0,1,2,3,4},{1,2,3,4,0},{2,3,4,0,1},{3,4,0,1,2},{4,0,1,2,3}
};
static constexpr uint8_t SUB5[5][5] = {
    {0,4,3,2,1},{1,0,4,3,2},{2,1,0,4,3},{3,2,1,0,4},{4,3,2,1,0}
};
static constexpr uint8_t MUL5[5][5] = {
    {0,0,0,0,0},{0,1,2,3,4},{0,2,4,1,3},{0,3,1,4,2},{0,4,3,2,1}
};
static constexpr uint8_t NEG5[5] = {0, 4, 3, 2, 1};
static constexpr uint8_t INV5[5] = {0, 1, 3, 2, 4};

struct DeviceTablesA {
    uint8_t mod5[128];
    uint64_t allow64[31][5]; // 3-variable projective normalized (first nz = 1): 1.24 KB!
    uint8_t pid3[125];
    uint8_t inv_lead3[125];
    int16_t mask_to_idx[4096];
    uint16_t sub6[924];
    uint16_t comp_idx[924];
    // Per-class Weight-7 words (max 240 per class)
    uint16_t w7_cnt[31];
    uint8_t w7_pos[31][240][7];
    uint8_t w7_inv[31][240][7];
    // Per-class generator matrices G (6x12)
    uint8_t G[31][6][12];
};

static DeviceTablesA H_TBL;

#ifdef __CUDACC__
__device__ DeviceTablesA D_TBL;
#endif

void init_tables_a() {
    for (int i = 0; i < 128; i++) H_TBL.mod5[i] = static_cast<uint8_t>(i % 5);
    // Build projective-normalized 3-var ALLOW64[31][5] and pid3/inv_lead3 LUTs
    int p3_map[125];
    for (int i = 0; i < 125; i++) p3_map[i] = -1;
    int p3_cnt = 0;
    for (int c0 = 0; c0 < 5; c0++)
        for (int c1 = 0; c1 < 5; c1++)
            for (int c2 = 0; c2 < 5; c2++) {
                int raw = (c0 * 5 + c1) * 5 + c2;
                int lead = c0 ? c0 : (c1 ? c1 : c2);
                if (!lead) { H_TBL.pid3[raw] = 255; H_TBL.inv_lead3[raw] = 0; continue; }
                int il = INV5[lead];
                int n0 = MUL5[c0][il], n1 = MUL5[c1][il], n2 = MUL5[c2][il];
                int nraw = (n0 * 5 + n1) * 5 + n2;
                if (p3_map[nraw] == -1) {
                    int pid = p3_cnt++;
                    p3_map[nraw] = pid;
                    for (int sp = 0; sp < 5; sp++) {
                        uint64_t m = 0;
                        for (int b = 0; b < 64; b++) {
                            int x0 = 1 + (b & 3);
                            int x1 = 1 + ((b >> 2) & 3);
                            int x2 = 1 + ((b >> 4) & 3);
                            if ((sp + n0 * x0 + n1 * x1 + n2 * x2) % 5 != 0) m |= (1ULL << b);
                        }
                        H_TBL.allow64[pid][sp] = m;
                    }
                }
                H_TBL.pid3[raw] = static_cast<uint8_t>(p3_map[nraw]);
                H_TBL.inv_lead3[raw] = static_cast<uint8_t>(il);
            }
    assert(p3_cnt == 31);

    for (int m = 0; m < 4096; m++) H_TBL.mask_to_idx[m] = -1;
    int cnt = 0;
    for (int m = 0; m < 4096; m++) {
        if (__builtin_popcount(m) == 6) {
            H_TBL.sub6[cnt] = static_cast<uint16_t>(m);
            H_TBL.mask_to_idx[m] = static_cast<int16_t>(cnt);
            cnt++;
        }
    }
    assert(cnt == 924);
    for (int i = 0; i < 924; i++) {
        H_TBL.comp_idx[i] = static_cast<uint16_t>(H_TBL.mask_to_idx[0xFFF ^ H_TBL.sub6[i]]);
    }
}

HD uint8_t det6_a(const uint8_t A[6][6]) {
    uint8_t M[6][6];
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = A[i][j];
    uint8_t det = 1;
    for (int col = 0; col < 6; col++) {
        int pv = -1;
        for (int r = col; r < 6; r++) if (M[r][col]) { pv = r; break; }
        if (pv == -1) return 0;
        if (pv != col) {
            for (int j = col; j < 6; j++) { uint8_t t = M[col][j]; M[col][j] = M[pv][j]; M[pv][j] = t; }
            det = NEG5[det];
        }
        uint8_t piv = M[col][col];
        det = MUL5[det][piv];
        uint8_t ip = INV5[piv];
        for (int r = col + 1; r < 6; r++) if (M[r][col]) {
            uint8_t f = MUL5[M[r][col]][ip];
            for (int j = col; j < 6; j++) M[r][j] = SUB5[M[r][j]][MUL5[f][M[col][j]]];
        }
    }
    return det;
}

HD uint8_t eval_det_a(const uint8_t G1[6][12], const uint8_t G2[6][12], const uint8_t w[12]) {
    uint8_t M[6][6];
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = 0;
    for (int c = 0; c < 12; c++) {
        uint8_t wc = w[c];
        if (!wc) continue;
        for (int i = 0; i < 6; i++) {
            uint8_t g1w = MUL5[G1[i][c]][wc];
            if (!g1w) continue;
            for (int j = 0; j < 6; j++)
                if (G2[j][c]) M[i][j] = ADD5[M[i][j]][MUL5[g1w][G2[j][c]]];
        }
    }
    return det6_a(M);
}

// Verify ALL 3,906 projective codewords of tau(M_c) scaled by d directly (exact fallback!)
HD bool verify_all_3906_a(
    const DeviceTablesA &tbl,
    const uint8_t G1[6][12],
    const uint8_t G2[6][12],
    int c,
    const uint8_t tau[12],
    const uint8_t d[12]
) {
    // Iterative base-5 enumeration of all 3,906 projective coefficient vectors (first nonzero = 1)
    uint8_t G3[6][12];
    for (int r = 0; r < 6; r++)
        for (int j = 0; j < 12; j++)
            G3[r][tau[j]] = MUL5[d[tau[j]]][tbl.G[c][r][j]];

    for (int first = 0; first < 6; first++) {
        int rem = 5 - first;
        int total = 1;
        for (int k = 0; k < rem; k++) total *= 5;
        for (int mask = 0; mask < total; mask++) {
            uint8_t w[12];
            for (int j = 0; j < 12; j++) w[j] = G3[first][j];
            int tmp = mask;
            for (int r = first + 1; r < 6; r++) {
                uint8_t cr = static_cast<uint8_t>(tmp % 5);
                tmp /= 5;
                if (cr) {
                    for (int j = 0; j < 12; j++) w[j] = ADD5[w[j]][MUL5[cr][G3[r][j]]];
                }
            }
            if (eval_det_a(G1, G2, w) == 0) return false;
        }
    }
    return true;
}

struct TripleResultA {
    uint32_t w7_surv;
    uint32_t div_alg;
    uint32_t zero_kill;
};

struct SmallRA { uint8_t nt; uint8_t idx[5]; uint8_t cn[5]; };
struct Blk2A { uint8_t pid; uint8_t c0, c1, c2, c3, c4, c5; };
struct Blk3A { uint8_t pid; uint8_t c[9]; };

HD inline uint8_t eval_blk1_a(const DeviceTablesA &tbl, const SmallRA blk1[240], int lo, int hi, const uint8_t x[12]) {
    uint8_t al = 0x1E;
    for (int i = lo; i < hi; i++) {
        uint32_t s = 0;
        int nt = blk1[i].nt;
        for (int t = 0; t < nt; t++) s += blk1[i].cn[t] * x[blk1[i].idx[t]];
        al &= static_cast<uint8_t>(~(1u << tbl.mod5[s]));
        if (!al) return 0;
    }
    return al;
}

// ============================================================================
// CORE DEVICE/HOST SOLVER A: 5+3+3 Projective 1.24 KB ALLOW64 + s04 Precompute
// Zero lambdas inside __host__ __device__, flat 240-row bucketing (zero truncation!)
// ============================================================================
HD TripleResultA solve_one_triple_a(
    const DeviceTablesA &tbl,
    const uint8_t prod12[924],
    const uint8_t G1[6][12],
    const uint8_t G2[6][12],
    int c,
    const uint8_t tau[12],
    bool planted_only,
    uint8_t out_x[12]
) {
    TripleResultA res = {0, 0, 0};

    uint8_t r_pos[240][7];
    uint8_t r_val[240][7];
    uint8_t r_wt[240];
    int nrows = 0;

    int low_deg[12];
    for (int i = 0; i < 12; i++) low_deg[i] = 0;
    uint16_t low_masks[240];
    int n_low = 0;

    const int nw7 = tbl.w7_cnt[c];
    for (int w = 0; w < nw7; w++) {
        int mp[7];
        int mmask = 0;
        for (int m = 0; m < 7; m++) {
            int p = tau[tbl.w7_pos[c][w][m]];
            mp[m] = p;
            mmask |= (1 << p);
        }
        int wt = 0;
        uint16_t nzm = 0;
        for (int m = 0; m < 7; m++) {
            uint8_t pd = prod12[tbl.mask_to_idx[mmask ^ (1 << mp[m])]];
            if (pd) {
                r_pos[nrows][wt] = static_cast<uint8_t>(mp[m]);
                r_val[nrows][wt] = MUL5[pd][tbl.w7_inv[c][w][m]];
                nzm |= static_cast<uint16_t>(1u << mp[m]);
                wt++;
            }
        }
        if (wt == 0) { res.zero_kill = 1; return res; }
        if (wt == 1) continue;
        r_wt[nrows] = static_cast<uint8_t>(wt);
        if (wt <= 5) {
            low_masks[n_low++] = nzm;
            int sc = (wt == 2) ? 1000 : (wt == 3 ? 200 : (wt == 4 ? 30 : 4));
            for (int t = 0; t < wt; t++) low_deg[r_pos[nrows][t]] += sc;
        }
        nrows++;
    }

    // Dynamic low-weight variable ordering ord[0..11] (shrinking active low_masks!)
    uint8_t ord[12], inv_ord[12];
    uint16_t pmask = 0;
    {
        int v0 = 0;
        for (int v = 1; v < 12; v++) if (low_deg[v] > low_deg[v0]) v0 = v;
        ord[0] = static_cast<uint8_t>(v0);
        inv_ord[v0] = 0;
        pmask = static_cast<uint16_t>(1u << v0);
    }
    int active_low = n_low;
    for (int step = 1; step < 9; step++) {
        int best_v = -1, best_sc = -1;
        for (int v = 0; v < 12; v++) {
            if ((pmask >> v) & 1u) continue;
            uint16_t nm = static_cast<uint16_t>(pmask | (1u << v));
            int sc = 0;
            for (int i = 0; i < active_low; i++) {
                uint16_t rm = low_masks[i];
                if ((rm & nm) == rm) sc += 2000;
                else if (rm & (1u << v)) {
                    int rem = popcnt32_a(static_cast<uint32_t>(rm & ~nm));
                    sc += (rem == 1) ? 120 : (rem == 2 ? 12 : 1);
                }
            }
            if (sc > best_sc) { best_sc = sc; best_v = v; }
        }
        ord[step] = static_cast<uint8_t>(best_v);
        inv_ord[best_v] = static_cast<uint8_t>(step);
        pmask |= static_cast<uint16_t>(1u << best_v);
        int nl = 0;
        for (int i = 0; i < active_low; i++) {
            if ((low_masks[i] & pmask) != low_masks[i]) low_masks[nl++] = low_masks[i];
        }
        active_low = nl;
    }
    {
        int step = 9;
        for (int v = 0; v < 12; v++) if (!((pmask >> v) & 1u)) {
            ord[step] = static_cast<uint8_t>(v);
            inv_ord[v] = static_cast<uint8_t>(step);
            step++;
        }
    }

    // Flat 2-pass zero-truncation bucketing into:
    //   Block 1: max_p in 1..5  (SmallRA, iterative DFS on x[1..5])
    //   Block 2: max_p in 6..8  (Blk2A, 64-bit 1.24KB ALLOW64 on x[6..8], with s04 precomputed at k=4!)
    //   Block 3: max_p in 9..11 (Blk3A, 64-bit 1.24KB ALLOW64 on x[9..11])
    uint8_t row_mp[240];
    uint8_t cnt_k[6] = {0,0,0,0,0,0};
    for (int r = 0; r < nrows; r++) {
        int wt = r_wt[r], mp = -1;
        for (int t = 0; t < wt; t++) {
            int p = inv_ord[r_pos[r][t]];
            if (p > mp) mp = p;
        }
        row_mp[r] = static_cast<uint8_t>(mp);
        if (mp <= 5) cnt_k[mp]++;
    }
    uint8_t off1[7] = {0,0,0,0,0,0,0};
    for (int k = 1; k <= 5; k++) off1[k + 1] = static_cast<uint8_t>(off1[k] + cnt_k[k]);
    uint8_t cur1[6];
    for (int k = 0; k < 6; k++) cur1[k] = off1[k];

    SmallRA blk1[240];
    Blk2A blk2[240];
    Blk3A blk3[240];
    int n2 = 0, n3 = 0;

    for (int r = 0; r < nrows; r++) {
        int wt = r_wt[r];
        int op[7];
        for (int t = 0; t < wt; t++) op[t] = inv_ord[r_pos[r][t]];
        int max_p = row_mp[r];
        if (max_p <= 5) {
            int slot = cur1[max_p]++;
            uint8_t cl = 0;
            for (int t = 0; t < wt; t++) if (op[t] == max_p) { cl = r_val[r][t]; break; }
            uint8_t il = INV5[cl];
            int nt = 0;
            for (int t = 0; t < wt; t++) if (op[t] != max_p) {
                blk1[slot].idx[nt] = static_cast<uint8_t>(op[t]);
                blk1[slot].cn[nt] = NEG5[MUL5[r_val[r][t]][il]];
                nt++;
            }
            blk1[slot].nt = static_cast<uint8_t>(nt);
        } else if (max_p <= 8) {
            uint8_t cv[9] = {0,0,0,0,0,0,0,0,0};
            for (int t = 0; t < wt; t++) cv[op[t]] = r_val[r][t];
            int raw = (cv[6] * 5 + cv[7]) * 5 + cv[8];
            uint8_t il = tbl.inv_lead3[raw];
            Blk2A br;
            br.pid = tbl.pid3[raw];
            br.c0 = MUL5[cv[0]][il];
            br.c1 = MUL5[cv[1]][il];
            br.c2 = MUL5[cv[2]][il];
            br.c3 = MUL5[cv[3]][il];
            br.c4 = MUL5[cv[4]][il];
            br.c5 = MUL5[cv[5]][il];
            blk2[n2++] = br;
        } else {
            uint8_t cv[12] = {0,0,0,0,0,0,0,0,0,0,0,0};
            for (int t = 0; t < wt; t++) cv[op[t]] = r_val[r][t];
            int raw = (cv[9] * 5 + cv[10]) * 5 + cv[11];
            uint8_t il = tbl.inv_lead3[raw];
            Blk3A br;
            br.pid = tbl.pid3[raw];
            for (int i = 0; i < 9; i++) br.c[i] = MUL5[cv[i]][il];
            blk3[n3++] = br;
        }
    }

    uint8_t x[12];
    x[0] = 1;
    uint8_t stk_m[5];
    uint8_t s04[240];

    int k = 1;
    stk_m[1] = eval_blk1_a(tbl, blk1, off1[1], off1[2], x);

    while (k >= 1) {
        uint8_t m = stk_m[k];
        if (!m) { k--; continue; }
        uint8_t v = static_cast<uint8_t>(ctz32_a(m));
        stk_m[k] = static_cast<uint8_t>(m & (m - 1));
        x[k] = v;

        if (k < 4) {
            k++;
            stk_m[k] = eval_blk1_a(tbl, blk1, off1[k], off1[k + 1], x);
            continue;
        }

        // k == 4: evaluate allowed x[5] first!
        uint8_t m5 = eval_blk1_a(tbl, blk1, off1[5], off1[6], x);
        if (!m5) continue;

        const uint32_t x1 = x[1], x2 = x[2], x3 = x[3], x4 = x[4];
        // Precompute s04[i] ONCE across all surviving x[5] (if >=2 values of x[5] survive, huge win!)
        if ((m5 & (m5 - 1)) != 0) {
            for (int i = 0; i < n2; i++) {
                const Blk2A &br = blk2[i];
                s04[i] = tbl.mod5[br.c0 + br.c1 * x1 + br.c2 * x2 + br.c3 * x3 + br.c4 * x4];
            }
            while (m5) {
                const uint32_t x5 = static_cast<uint32_t>(ctz32_a(m5));
                m5 &= static_cast<uint8_t>(m5 - 1);
                x[5] = static_cast<uint8_t>(x5);

                uint64_t alive2 = ~0ULL;
                for (int i = 0; i < n2; i++) {
                    alive2 &= tbl.allow64[blk2[i].pid][tbl.mod5[s04[i] + blk2[i].c5 * x5]];
                    if (!alive2) break;
                }
                while (alive2) {
                    int b2 = ctz64_a(alive2);
                    alive2 &= alive2 - 1;
                    const uint32_t x6 = static_cast<uint32_t>(1 + (b2 & 3));
                    const uint32_t x7 = static_cast<uint32_t>(1 + ((b2 >> 2) & 3));
                    const uint32_t x8 = static_cast<uint32_t>(1 + ((b2 >> 4) & 3));
                    x[6] = static_cast<uint8_t>(x6);
                    x[7] = static_cast<uint8_t>(x7);
                    x[8] = static_cast<uint8_t>(x8);

                    uint64_t alive3 = ~0ULL;
                    for (int i = 0; i < n3; i++) {
                        const Blk3A &br = blk3[i];
                        uint32_t s = br.c[0]
                                   + br.c[1] * x1 + br.c[2] * x2 + br.c[3] * x3 + br.c[4] * x4
                                   + br.c[5] * x5 + br.c[6] * x6 + br.c[7] * x7 + br.c[8] * x8;
                        alive3 &= tbl.allow64[br.pid][tbl.mod5[s]];
                        if (!alive3) break;
                    }
                    while (alive3) {
                        int b3 = ctz64_a(alive3);
                        alive3 &= alive3 - 1;
                        res.w7_surv++;
                        x[9]  = static_cast<uint8_t>(1 + (b3 & 3));
                        x[10] = static_cast<uint8_t>(1 + ((b3 >> 2) & 3));
                        x[11] = static_cast<uint8_t>(1 + ((b3 >> 4) & 3));

                        if (planted_only) {
                            if (out_x) for (int o = 0; o < 12; o++) out_x[ord[o]] = x[o];
                            return res;
                        }
                        uint8_t d[12];
                        for (int o = 0; o < 12; o++) d[ord[o]] = INV5[x[o]];
                        if (verify_all_3906_a(tbl, G1, G2, c, tau, d)) {
                            res.div_alg++;
                            if (out_x) for (int j = 0; j < 12; j++) out_x[j] = d[j];
                            return res;
                        }
                    }
                }
            }
        } else {
            // Single surviving x[5]: evaluate blk2 directly with early break (no s04 pass!)
            const uint32_t x5 = static_cast<uint32_t>(ctz32_a(m5));
            x[5] = static_cast<uint8_t>(x5);
            uint64_t alive2 = ~0ULL;
            for (int i = 0; i < n2; i++) {
                const Blk2A &br = blk2[i];
                uint32_t s = br.c0 + br.c1 * x1 + br.c2 * x2 + br.c3 * x3 + br.c4 * x4 + br.c5 * x5;
                alive2 &= tbl.allow64[br.pid][tbl.mod5[s]];
                if (!alive2) break;
            }
            while (alive2) {
                int b2 = ctz64_a(alive2);
                alive2 &= alive2 - 1;
                const uint32_t x6 = static_cast<uint32_t>(1 + (b2 & 3));
                const uint32_t x7 = static_cast<uint32_t>(1 + ((b2 >> 2) & 3));
                const uint32_t x8 = static_cast<uint32_t>(1 + ((b2 >> 4) & 3));
                x[6] = static_cast<uint8_t>(x6);
                x[7] = static_cast<uint8_t>(x7);
                x[8] = static_cast<uint8_t>(x8);

                uint64_t alive3 = ~0ULL;
                for (int i = 0; i < n3; i++) {
                    const Blk3A &br = blk3[i];
                    uint32_t s = br.c[0]
                               + br.c[1] * x1 + br.c[2] * x2 + br.c[3] * x3 + br.c[4] * x4
                               + br.c[5] * x5 + br.c[6] * x6 + br.c[7] * x7 + br.c[8] * x8;
                    alive3 &= tbl.allow64[br.pid][tbl.mod5[s]];
                    if (!alive3) break;
                }
                while (alive3) {
                    int b3 = ctz64_a(alive3);
                    alive3 &= alive3 - 1;
                    res.w7_surv++;
                    x[9]  = static_cast<uint8_t>(1 + (b3 & 3));
                    x[10] = static_cast<uint8_t>(1 + ((b3 >> 2) & 3));
                    x[11] = static_cast<uint8_t>(1 + ((b3 >> 4) & 3));

                    if (planted_only) {
                        if (out_x) for (int o = 0; o < 12; o++) out_x[ord[o]] = x[o];
                        return res;
                    }
                    uint8_t d[12];
                    for (int o = 0; o < 12; o++) d[ord[o]] = INV5[x[o]];
                    if (verify_all_3906_a(tbl, G1, G2, c, tau, d)) {
                        res.div_alg++;
                        if (out_x) for (int j = 0; j < 12; j++) out_x[j] = d[j];
                        return res;
                    }
                }
            }
        }
    }
    return res;
}

#ifdef __CUDACC__
struct GpuTripleJobA {
    int orb_local_id;
    int c;
    uint64_t tau_key;
};

struct GpuOrbDataA {
    uint8_t prod12[924];
    uint8_t G1[6][12];
    uint8_t G2[6][12];
    uint64_t comp_sig[15];
    int v;
    int moid;
    int j_lo;
    int j_hi;
};

struct GpuMIMetaA {
    int rank_c;
    int orb_id;
    int c;
    uint64_t perm_key;
};

// GPU-native 3-mode bitset scan: 1 thread per tau in [global_j_lo, global_j_hi)
// Uses 3 KB __shared__ cache for head masks & ranges (n_orbs <= 128, blockDim.x = 256).
__global__ void kernel_scan_3mode_a(
    const uint64_t *mi_bs, // flat mi_size * 15 uint64_t
    const GpuMIMetaA *mi_meta,
    int global_j_lo,
    int global_j_hi,
    const GpuOrbDataA *orbs,
    int n_orbs,
    GpuTripleJobA *out_jobs,
    unsigned int max_jobs,
    unsigned int *d_njobs
) {
    __shared__ uint64_t sc0[128], sc1[128];
    __shared__ int sjlo[128], sjhi[128];
    if (static_cast<int>(threadIdx.x) < n_orbs) {
        sc0[threadIdx.x] = orbs[threadIdx.x].comp_sig[0];
        sc1[threadIdx.x] = orbs[threadIdx.x].comp_sig[1];
        sjlo[threadIdx.x] = orbs[threadIdx.x].j_lo;
        sjhi[threadIdx.x] = orbs[threadIdx.x].j_hi;
    }
    __syncthreads();

    int j = global_j_lo + static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
    if (j >= global_j_hi) return;
    const uint64_t *tb = mi_bs + static_cast<size_t>(j) * 15ULL;
    uint64_t t0 = tb[0], t1 = tb[1];
    bool meta_loaded = false;
    GpuMIMetaA meta{};
    for (int k = 0; k < n_orbs; k++) {
        if (j < sjlo[k] || j >= sjhi[k]) continue;
        if ((t0 & sc0[k]) | (t1 & sc1[k])) continue;
        if (!meta_loaded) { meta = mi_meta[j]; meta_loaded = true; }
        if (meta.rank_c == orbs[k].v && meta.orb_id < orbs[k].moid) continue;
        const uint64_t *cb = orbs[k].comp_sig;
        if ((tb[2] & cb[2]) | (tb[3] & cb[3]) | (tb[4] & cb[4]) | (tb[5] & cb[5])) continue;
        if ((tb[6] & cb[6]) | (tb[7] & cb[7]) | (tb[8] & cb[8]) | (tb[9] & cb[9])) continue;
        if ((tb[10] & cb[10]) | (tb[11] & cb[11]) | (tb[12] & cb[12]) | (tb[13] & cb[13]) | (tb[14] & cb[14])) continue;
        unsigned int pos = atomicAdd(d_njobs, 1u);
        if (pos < max_jobs) {
            out_jobs[pos] = {k, meta.c, meta.perm_key};
        }
    }
}

__global__ void kernel_solve_triples_a(
    const GpuOrbDataA *orbs,
    const GpuTripleJobA *jobs,
    int n_jobs,
    unsigned long long *d_w7_surv,
    unsigned long long *d_div_alg,
    unsigned long long *d_zero_kill
) {
    int idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= n_jobs) return;
    GpuTripleJobA jb = jobs[idx];
    const GpuOrbDataA &od = orbs[jb.orb_local_id];
    uint8_t tau[12];
    uint64_t pk = jb.tau_key;
    for (int i = 11; i >= 0; i--) { tau[i] = static_cast<uint8_t>(pk & 15ULL); pk >>= 4; }
    TripleResultA r = solve_one_triple_a(D_TBL, od.prod12, od.G1, od.G2, jb.c, tau, false, nullptr);
    if (r.w7_surv) atomicAdd(d_w7_surv, static_cast<unsigned long long>(r.w7_surv));
    if (r.div_alg) atomicAdd(d_div_alg, static_cast<unsigned long long>(r.div_alg));
    if (r.zero_kill) atomicAdd(d_zero_kill, static_cast<unsigned long long>(r.zero_kill));
}
#endif

// ============================================================================
// HOST INFRASTRUCTURE (Classification loader, MI cosets, Self-Tests, CLI)
// ============================================================================
using Perm12 = array<int, 12>;

Perm12 compose12(const Perm12 &a, const Perm12 &b) {
    Perm12 r; for (int i = 0; i < 12; i++) r[i] = a[b[i]]; return r;
}
Perm12 invert12(const Perm12 &a) {
    Perm12 r; for (int i = 0; i < 12; i++) r[a[i]] = i; return r;
}
Perm12 unpack_perm(uint64_t v) {
    Perm12 p; for (int i = 11; i >= 0; i--) { p[i] = static_cast<int>(v & 15ULL); v >>= 4; } return p;
}

struct ClassHostA {
    int id = 0, num_s6 = 0, self_comp = 0, paut_sz = 0, dim_w_gg = 0, diag_sd = 0, euc_sd = 0;
    vector<int> S6;
    vector<Perm12> perm_mon;
    uint8_t base_minors[924]{};
};

void compute_minors_a(const uint8_t G[6][12], uint8_t dets[924]) {
    for (int idx = 0; idx < 924; idx++) {
        int s = H_TBL.sub6[idx];
        uint8_t A[6][6]; int k = 0;
        for (int c = 0; c < 12; c++) if ((s >> c) & 1) {
            for (int r = 0; r < 6; r++) A[r][k] = G[r][c];
            k++;
        }
        dets[idx] = det6_a(A);
    }
}

void permute_minors_a(const uint8_t base[924], const Perm12 &pi, uint8_t out[924]) {
    int inv_pi[12]; for (int j = 0; j < 12; j++) inv_pi[pi[j]] = j;
    for (int idx = 0; idx < 924; idx++) {
        int s = H_TBL.sub6[idx], src[6], k = 0, pre = 0, tmp = s;
        while (tmp) { int c = __builtin_ctz(tmp); tmp &= tmp - 1; int sc = inv_pi[c]; src[k++] = sc; pre |= (1 << sc); }
        uint8_t d = base[H_TBL.mask_to_idx[pre]];
        if (!d) { out[idx] = 0; continue; }
        int inv = 0;
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) if (src[i] > src[j]) inv++;
        out[idx] = (inv & 1) ? NEG5[d] : d;
    }
}

void load_classes_a(const string &path, vector<ClassHostA> &cls) {
    ifstream fin(path);
    assert(fin.good());
    int K; fin >> K; assert(K == 31);
    cls.resize(31);
    for (int i = 0; i < 31; i++) {
        auto &c = cls[i];
        fin >> c.id >> c.num_s6 >> c.self_comp >> c.paut_sz >> c.dim_w_gg >> c.diag_sd >> c.euc_sd;
        for (int r = 0; r < 6; r++)
            for (int j = 0; j < 12; j++) { int x; fin >> x; H_TBL.G[i][r][j] = static_cast<uint8_t>(x); }
        c.S6.resize(c.num_s6);
        for (int j = 0; j < c.num_s6; j++) fin >> c.S6[j];
        c.perm_mon.resize(c.paut_sz);
        for (int e = 0; e < c.paut_sz; e++) for (int j = 0; j < 12; j++) fin >> c.perm_mon[e][j];
        compute_minors_a(H_TBL.G[i], c.base_minors);

        // Extract all projective weight-7 codewords into H_TBL
        int nw7 = 0;
        uint8_t cur[12] = {};
        function<void(int, bool)> rec = [&](int r, bool started) {
            if (r == 6) {
                if (!started) return;
                int w = 0; for (int j = 0; j < 12; j++) if (cur[j]) w++;
                if (w == 7) {
                    int k = 0;
                    for (int j = 0; j < 12; j++) if (cur[j]) {
                        H_TBL.w7_pos[i][nw7][k] = static_cast<uint8_t>(j);
                        H_TBL.w7_inv[i][nw7][k] = INV5[cur[j]];
                        k++;
                    }
                    nw7++;
                }
                return;
            }
            rec(r + 1, started);
            int ms = started ? 4 : 1;
            uint8_t sav[12]; memcpy(sav, cur, 12);
            for (int s = 1; s <= ms; s++) {
                for (int j = 0; j < 12; j++) cur[j] = ADD5[cur[j]][H_TBL.G[i][r][j]];
                rec(r + 1, true);
            }
            memcpy(cur, sav, 12);
        };
        rec(0, false);
        assert(nw7 >= 132 && nw7 <= 240);
        H_TBL.w7_cnt[i] = static_cast<uint16_t>(nw7);
    }
}

struct CosetPlanA {
    array<int, 12> p{}, inv_p{}, pred_mask{}, desc_cnt{};
    array<vector<array<uint8_t, 6>>, 12> blks_at;
};

CosetPlanA build_plan_a(const ClassHostA &cc) {
    CosetPlanA pl;
    bool picked[12] = {};
    vector<Perm12> stab = cc.perm_mon;
    int pos = 0;
    while (stab.size() > 1 && pos < 12) {
        int bv = -1, bo = -1;
        for (int v = 0; v < 12; v++) if (!picked[v]) {
            int m = 0; for (const auto &g : stab) m |= (1 << g[v]);
            int os = __builtin_popcount(m);
            if (os > bo) { bo = os; bv = v; }
        }
        pl.p[pos++] = bv; picked[bv] = true;
        vector<Perm12> ns; for (const auto &g : stab) if (g[bv] == bv) ns.push_back(g);
        stab = std::move(ns);
    }
    int cm = 0; for (int i = 0; i < pos; i++) cm |= (1 << pl.p[i]);
    while (pos < 12) {
        int bv = -1, bs = -1;
        for (int v = 0; v < 12; v++) if (!picked[v]) {
            int nm = cm | (1 << v), sc = 0;
            for (int blk : cc.S6) {
                if ((blk & nm) == blk) sc += 1000;
                else { int ov = __builtin_popcount(blk & nm); if (ov >= 4) sc += ov * ov; }
            }
            if (sc > bs) { bs = sc; bv = v; }
        }
        pl.p[pos++] = bv; picked[bv] = true; cm |= (1 << bv);
    }
    for (int i = 0; i < 12; i++) pl.inv_p[pl.p[i]] = i;
    bool lt[12][12] = {};
    for (const auto &u : cc.perm_mon) {
        int i0 = -1; for (int i = 0; i < 12; i++) if (u[pl.p[i]] != pl.p[i]) { i0 = i; break; }
        if (i0 != -1) lt[i0][pl.inv_p[u[pl.p[i0]]]] = true;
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

uint64_t canon_coset_a(const Perm12 &sig, const vector<Perm12> &aut) {
    uint64_t best = ~0ULL;
    for (const auto &u : aut) {
        uint64_t k = 0;
        for (int i = 0; i < 12; i++) k = (k << 4) | static_cast<uint64_t>(sig[u[i]]);
        if (k < best) best = k;
    }
    return best;
}

struct MICosetA { int rank_c, c, orb_id; uint64_t perm_key; uint64_t bs[15]; };

inline uint64_t pack_perm_a(const Perm12 &p) {
    uint64_t v = 0; for (int i = 0; i < 12; i++) v = (v << 4) | static_cast<uint64_t>(p[i]); return v;
}

// Single-pass 31-bit MI generator using inversion symmetry (generates ALL 31 classes in ~17s on 4t!)
vector<vector<uint64_t>> gen_all_mi_packed_a(
    const vector<int> &order, const vector<ClassHostA> &cls, const vector<CosetPlanA> &plans, int nthreads
) {
    uint32_t comp_mask[4096] = {};
    for (int a = 0; a < 31; a++) for (int blk : cls[a].S6) comp_mask[0xFFF ^ blk] |= (1u << a);
    struct Job { int u, b; uint32_t tm; int sk, v0; };
    vector<Job> jobs;
    for (int u = 0; u < 31; u++) {
        int b = order[u]; uint32_t tm = 0; for (int v = u; v < 31; v++) tm |= (1u << order[v]);
        if (cls[b].paut_sz <= 8 && plans[b].desc_cnt[0] < 11) {
            for (int v0 = 0; v0 < 12; v0++) { if (11 - v0 < plans[b].desc_cnt[0]) break; jobs.push_back({u, b, tm, 1, v0}); }
        } else jobs.push_back({u, b, tm, 0, 0});
    }
    int rank_of[31]; for (int u = 0; u < 31; u++) rank_of[order[u]] = u;
    vector<vector<uint64_t>> raw_by_u(31);
    mutex mtx; atomic<size_t> nj{0};
    auto wf = [&]() {
        vector<vector<uint64_t>> loc(31);
        while (true) {
            size_t ji = nj.fetch_add(1); if (ji >= jobs.size()) break;
            const auto &jb = jobs[ji]; const CosetPlanA &pl = plans[jb.b];
            int val[12], sun = 0xFFF; if (jb.sk == 1) { val[0] = jb.v0; sun ^= (1 << jb.v0); }
            auto dfs = [&](auto &&self, int k, int unused, uint32_t alive) -> void {
                if (k == 12) {
                    if (alive) {
                        Perm12 sig{}; for (int i = 0; i < 12; i++) sig[pl.p[i]] = val[i];
                        uint64_t pk = pack_perm_a(sig); uint32_t tmp = alive;
                        while (tmp) { int a = __builtin_ctz(tmp); tmp &= tmp - 1; loc[jb.u].push_back((static_cast<uint64_t>(rank_of[a]) << 56) | pk); }
                    }
                    return;
                }
                int lb = 0, pm = pl.pred_mask[k];
                while (pm) { int i = __builtin_ctz(pm); pm &= pm - 1; if (val[i] + 1 > lb) lb = val[i] + 1; }
                int na = pl.desc_cnt[k], avail = unused & (~((1 << lb) - 1));
                const auto &blks = pl.blks_at[k]; bool hb = !blks.empty();
                while (avail) {
                    int v = __builtin_ctz(avail); avail &= avail - 1;
                    if (na && __builtin_popcount(unused & (~((1 << (v + 1)) - 1))) < na) break;
                    val[k] = v; uint32_t nalive = alive;
                    if (hb) {
                        for (const auto &idx : blks) {
                            int nb = (1<<val[idx[0]])|(1<<val[idx[1]])|(1<<val[idx[2]])|(1<<val[idx[3]])|(1<<val[idx[4]])|(1<<val[idx[5]]);
                            nalive &= ~comp_mask[nb]; if (!nalive) break;
                        }
                        if (!nalive) continue;
                    }
                    self(self, k + 1, unused ^ (1 << v), nalive);
                }
            };
            dfs(dfs, jb.sk, sun, jb.tm);
        }
        lock_guard<mutex> lk(mtx);
        for (int u = 0; u < 31; u++) if (!loc[u].empty()) raw_by_u[u].insert(raw_by_u[u].end(), loc[u].begin(), loc[u].end());
    };
    vector<thread> ths; for (int t = 0; t < nthreads; t++) ths.emplace_back(wf);
    for (auto &th : ths) th.join();

    vector<vector<uint64_t>> mi_by_u(31);
    atomic<int> nu{0};
    auto ew = [&]() {
        while (true) {
            int u = nu.fetch_add(1); if (u >= 31) break;
            int b = order[u]; const auto &aut_b = cls[b].perm_mon;
            auto &dst = mi_by_u[u]; dst.reserve(raw_by_u[u].size() * 4);
            for (uint64_t item : raw_by_u[u]) {
                int v = static_cast<int>(item >> 56), a = order[v];
                const auto &aut_a = cls[a].perm_mon;
                uint64_t v_hi = static_cast<uint64_t>(v) << 56;
                if (u == v) {
                    dst.push_back(v_hi | canon_coset_a(unpack_perm(item & 0xFFFFFFFFFFFFULL), aut_a));
                } else {
                    Perm12 isig = invert12(unpack_perm(item & 0xFFFFFFFFFFFFULL));
                    for (const auto &h : aut_b) dst.push_back(v_hi | canon_coset_a(compose12(h, isig), aut_a));
                }
            }
            sort(dst.begin(), dst.end());
            dst.erase(unique(dst.begin(), dst.end()), dst.end());
            vector<uint64_t>().swap(raw_by_u[u]);
        }
    };
    vector<thread> eths; for (int t = 0; t < nthreads; t++) eths.emplace_back(ew);
    for (auto &th : eths) th.join();
    return mi_by_u;
}

vector<MICosetA> materialize_u_a(int u, const vector<uint64_t> &pu, const vector<int> &order, const vector<ClassHostA> &cls, int sw[32], int ew[32]) {
    int a = order[u];
    vector<MICosetA> mi(pu.size());
    for (int w = 0; w < 32; w++) { sw[w] = 0; ew[w] = 0; }
    for (size_t i = 0; i < pu.size(); i++) {
        int w = static_cast<int>(pu[i] >> 56), c = order[w];
        uint64_t pk = pu[i] & 0xFFFFFFFFFFFFULL;
        mi[i].rank_c = w; mi[i].c = c; mi[i].orb_id = -1; mi[i].perm_key = pk;
        memset(mi[i].bs, 0, sizeof(mi[i].bs));
        Perm12 tau = unpack_perm(pk);
        for (int blk : cls[c].S6) {
            int nb = 0, tmp = blk;
            while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << tau[bit]); }
            int idx = H_TBL.mask_to_idx[nb]; mi[i].bs[idx >> 6] |= (1ULL << (idx & 63));
        }
        ew[w] = static_cast<int>(i) + 1;
    }
    for (int w = u; w < 31; w++) { sw[w] = (w == u) ? 0 : ew[w - 1]; if (ew[w] < sw[w]) ew[w] = sw[w]; }
    for (int w = u; w < 31; w++) {
        int c = order[w], lo = sw[w], hi = ew[w], oid = 0;
        for (int i = lo; i < hi; i++) if (mi[i].orb_id == -1) {
            Perm12 s = unpack_perm(mi[i].perm_key);
            for (const auto &g : cls[a].perm_mon) {
                uint64_t nk = canon_coset_a(compose12(g, s), cls[c].perm_mon);
                auto it = lower_bound(mi.begin() + lo, mi.begin() + hi, nk,
                                      [](const MICosetA &m, uint64_t val) { return m.perm_key < val; });
                assert(it != mi.begin() + hi && it->perm_key == nk);
                it->orb_id = oid;
            }
            oid++;
        }
    }
    return mi;
}

// Embedded Self-Tests + Positive Control (F_{5^4}/F_5) + Planted 31/31!
void run_self_tests_a(const vector<ClassHostA> &cls) {
    // 1. Verify projective ALLOW64[31][5] + pid3/inv_lead3 across all 124*5*64 = 39,680 cases
    for (int c0 = 0; c0 < 5; c0++) for (int c1 = 0; c1 < 5; c1++) for (int c2 = 0; c2 < 5; c2++) {
        int raw = (c0 * 5 + c1) * 5 + c2;
        if (!raw) continue;
        uint8_t pid = H_TBL.pid3[raw], il = H_TBL.inv_lead3[raw];
        assert(pid < 31 && il >= 1 && il <= 4);
        for (int sp = 0; sp < 5; sp++) {
            uint8_t nsp = MUL5[sp][il];
            uint64_t m = H_TBL.allow64[pid][nsp];
            for (int b = 0; b < 64; b++) {
                int x0 = 1 + (b & 3), x1 = 1 + ((b >> 2) & 3), x2 = 1 + ((b >> 4) & 3);
                bool exp = ((sp + c0 * x0 + c1 * x1 + c2 * x2) % 5 != 0);
                assert((((m >> b) & 1ULL) != 0) == exp);
            }
        }
    }
    // 2. Sign-exact minors check (20 random perms)
    mt19937 rng(111111);
    for (int t = 0; t < 20; t++) {
        int cid = t % 31;
        Perm12 pi = {0,1,2,3,4,5,6,7,8,9,10,11}; shuffle(pi.begin(), pi.end(), rng);
        uint8_t fast_d[924], dir_d[924], Gp[6][12] = {};
        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) Gp[r][pi[j]] = H_TBL.G[cid][r][j];
        permute_minors_a(cls[cid].base_minors, pi, fast_d);
        compute_minors_a(Gp, dir_d);
        assert(memcmp(fast_d, dir_d, 924) == 0);
    }
    // 3. Weight-7 linear eq == direct 6x6 det (2,000 random tests)
    {
        Perm12 sig = {4, 10, 1, 7, 9, 0, 11, 2, 6, 3, 8, 5};
        Perm12 tau = {8, 3, 11, 0, 5, 9, 1, 6, 10, 4, 2, 7};
        uint8_t G2[6][12] = {}, det2[924], prod12[924];
        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) G2[r][sig[j]] = H_TBL.G[30][r][j];
        permute_minors_a(cls[30].base_minors, sig, det2);
        for (int i = 0; i < 924; i++) prod12[i] = MUL5[cls[0].base_minors[i]][det2[i]];
        int c = 12;
        for (int t = 0; t < 2000; t++) {
            int wi = static_cast<int>(rng() % H_TBL.w7_cnt[c]);
            uint8_t d[12], x[12], wmap[12] = {};
            int mmask = 0;
            for (int j = 0; j < 12; j++) { d[j] = static_cast<uint8_t>(1 + (rng() % 4)); x[j] = INV5[d[j]]; }
            for (int m = 0; m < 7; m++) {
                int p = tau[H_TBL.w7_pos[c][wi][m]];
                mmask |= (1 << p);
                wmap[p] = MUL5[d[p]][INV5[H_TBL.w7_inv[c][wi][m]]];
            }
            uint8_t lin = 0;
            for (int m = 0; m < 7; m++) {
                int p = tau[H_TBL.w7_pos[c][wi][m]];
                uint8_t pd = prod12[H_TBL.mask_to_idx[mmask ^ (1 << p)]];
                lin = ADD5[lin][MUL5[MUL5[pd][H_TBL.w7_inv[c][wi][m]]][x[p]]];
            }
            assert((lin != 0) == (eval_det_a(H_TBL.G[0], G2, wmap) != 0));
        }
    }
    // 4. Planted x* recovery on all 31 classes M_0..M_30!
    for (int c = 0; c < 31; c++) {
        uint8_t tau[12] = {0,1,2,3,4,5,6,7,8,9,10,11};
        shuffle(tau, tau + 12, rng);
        uint8_t xp[12], prod12[924];
        for (int j = 0; j < 12; j++) xp[j] = static_cast<uint8_t>(1 + (rng() % 4));
        for (int i = 0; i < 924; i++) prod12[i] = static_cast<uint8_t>(1 + (rng() % 4));
        bool ok = false;
        for (int it = 0; it < 50 && !ok; it++) {
            ok = true;
            for (int wi = 0; wi < H_TBL.w7_cnt[c]; wi++) {
                int mp[7], mm = 0;
                for (int m = 0; m < 7; m++) { mp[m] = tau[H_TBL.w7_pos[c][wi][m]]; mm |= (1 << mp[m]); }
                uint8_t s = 0;
                for (int m = 0; m < 7; m++) {
                    uint8_t pd = prod12[H_TBL.mask_to_idx[mm ^ (1 << mp[m])]];
                    s = ADD5[s][MUL5[MUL5[pd][H_TBL.w7_inv[c][wi][m]]][xp[mp[m]]]];
                }
                if (s == 0) {
                    int mt = static_cast<int>(rng() % 7);
                    int sidx = H_TBL.mask_to_idx[mm ^ (1 << mp[mt])];
                    prod12[sidx] = static_cast<uint8_t>((prod12[sidx] % 4) + 1);
                    ok = false;
                }
            }
        }
        assert(ok);
        uint8_t xrec[12] = {};
        TripleResultA r = solve_one_triple_a(H_TBL, prod12, H_TBL.G[0], H_TBL.G[0], c, tau, true, xrec);
        assert(r.w7_surv >= 1);
        for (int wi = 0; wi < H_TBL.w7_cnt[c]; wi++) {
            int mp[7], mm = 0;
            for (int m = 0; m < 7; m++) { mp[m] = tau[H_TBL.w7_pos[c][wi][m]]; mm |= (1 << mp[m]); }
            uint8_t s = 0;
            for (int m = 0; m < 7; m++) {
                uint8_t pd = prod12[H_TBL.mask_to_idx[mm ^ (1 << mp[m])]];
                s = ADD5[s][MUL5[MUL5[pd][H_TBL.w7_inv[c][wi][m]]][xrec[mp[m]]]];
            }
            assert(s != 0);
        }
    }
    // 5. Positive Control: Elliptic [8,4,4]_5 AG code -> exact F_{5^4}/F_5 rank-8 recovery!
    {
        auto det_k = [](int k, vector<vector<uint8_t>> M) -> uint8_t {
            uint8_t det = 1;
            for (int col = 0; col < k; col++) {
                int pv = -1; for (int r = col; r < k; r++) if (M[r][col]) { pv = r; break; }
                if (pv == -1) return 0;
                if (pv != col) { swap(M[col], M[pv]); det = NEG5[det]; }
                det = MUL5[det][M[col][col]];
                uint8_t ip = INV5[M[col][col]];
                for (int r = col + 1; r < k; r++) if (M[r][col]) {
                    uint8_t f = MUL5[M[r][col]][ip];
                    for (int j = col; j < k; j++) M[r][j] = SUB5[M[r][j]][MUL5[f][M[col][j]]];
                }
            }
            return det;
        };
        auto inv_k = [](int k, vector<vector<uint8_t>> A) {
            vector<vector<uint8_t>> I(k, vector<uint8_t>(k, 0));
            for (int i = 0; i < k; i++) I[i][i] = 1;
            for (int col = 0; col < k; col++) {
                int pv = -1; for (int r = col; r < k; r++) if (A[r][col]) { pv = r; break; }
                assert(pv != -1); swap(A[col], A[pv]); swap(I[col], I[pv]);
                uint8_t ip = INV5[A[col][col]];
                for (int j = 0; j < k; j++) { A[col][j] = MUL5[A[col][j]][ip]; I[col][j] = MUL5[I[col][j]][ip]; }
                for (int r = 0; r < k; r++) if (r != col && A[r][col]) {
                    uint8_t f = A[r][col];
                    for (int j = 0; j < k; j++) { A[r][j] = SUB5[A[r][j]][MUL5[f][A[col][j]]]; I[r][j] = SUB5[I[r][j]][MUL5[f][I[col][j]]]; }
                }
            }
            return I;
        };
        const uint8_t px[7] = {0,0,2,2,3,3,4}, py[7] = {1,4,1,4,1,4,2};
        vector<vector<uint8_t>> G(4, vector<uint8_t>(8, 0)), V(8, vector<uint8_t>(8, 0));
        for (int j = 0; j < 7; j++) {
            uint8_t x = px[j], y = py[j], x2 = MUL5[x][x], x3 = MUL5[x2][x], x4 = MUL5[x3][x];
            G[0][j]=1; G[1][j]=x; G[2][j]=y; G[3][j]=x2;
            V[0][j]=1; V[1][j]=x; V[2][j]=y; V[3][j]=x2; V[4][j]=MUL5[x][y]; V[5][j]=x3; V[6][j]=MUL5[x2][y]; V[7][j]=x4;
        }
        G[3][7] = 1; V[7][7] = 1;
        auto Vinv = inv_k(8, V);
        using F4 = array<uint8_t, 4>;
        auto fm = [](const F4 &a, const F4 &b) {
            uint8_t t[7] = {};
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) t[i+j] = ADD5[t[i+j]][MUL5[a[i]][b[j]]];
            for (int i = 6; i >= 4; i--) if (t[i]) {
                t[i-4] = ADD5[t[i-4]][MUL5[t[i]][3]]; t[i-3] = ADD5[t[i-3]][t[i]]; t[i-2] = ADD5[t[i-2]][t[i]];
            }
            return F4{t[0],t[1],t[2],t[3]};
        };
        auto fp = [&](F4 a, int e) { F4 r={1,0,0,0}; while (e>0) { if (e&1) r=fm(r,a); a=fm(a,a); e>>=1; } return r; };
        F4 gen={0,1,0,0}, one={1,0,0,0}, alpha{}, beta{};
        bool fq = false;
        for (int e = 1; e < 624 && !fq; e++) if (e % 26 != 0) {
            F4 a = fp(gen, e);
            F4 rhs = {ADD5[ADD5[fm(fm(a,a),a)[0]][a[0]]][1], ADD5[fm(fm(a,a),a)[1]][a[1]],
                      ADD5[fm(fm(a,a),a)[2]][a[2]], ADD5[fm(fm(a,a),a)[3]][a[3]]};
            if (fp(rhs, 312) == one) {
                for (int k = 0; k < 624; k++) {
                    F4 b = fp(gen, k);
                    if (fm(b,b) == rhs) {
                        F4 a2 = fm(a,a);
                        vector<vector<uint8_t>> B(4, vector<uint8_t>(4));
                        for (int r = 0; r < 4; r++) { B[0][r]=one[r]; B[1][r]=a[r]; B[2][r]=b[r]; B[3][r]=a2[r]; }
                        if (det_k(4, B) != 0) { alpha=a; beta=b; fq=true; break; }
                    }
                }
            }
        }
        assert(fq);
        F4 a2=fm(alpha,alpha), a3=fm(a2,alpha), a4=fm(a3,alpha);
        F4 be[8]={one,alpha,beta,a2,fm(alpha,beta),a3,fm(a2,beta),a4};
        const array<uint8_t, 8> D0 = {1,2,4,3,2,1,3,4};
        vector<vector<uint8_t>> G3s(4, vector<uint8_t>(8, 0));
        for (int t = 0; t < 4; t++) for (int j = 0; j < 8; j++) {
            uint8_t s = 0; for (int k = 0; k < 8; k++) s = ADD5[s][MUL5[be[k][t]][Vinv[j][k]]];
            G3s[t][j] = MUL5[INV5[D0[j]]][s];
        }
        uint8_t dsq[256] = {};
        for (int m = 0; m < 256; m++) if (__builtin_popcount(m) == 4) {
            vector<vector<uint8_t>> A(4, vector<uint8_t>(4)); int k = 0;
            for (int j = 0; j < 8; j++) if ((m >> j) & 1) { for (int r = 0; r < 4; r++) A[r][k]=G[r][j]; k++; }
            uint8_t d = det_k(4, A); dsq[m] = MUL5[d][d];
        }
        vector<array<uint8_t, 8>> pcw, w5;
        for (int f = 0; f < 4; f++) {
            int rem = 3 - f, tot = 1; for (int i = 0; i < rem; i++) tot *= 5;
            for (int mk = 0; mk < tot; mk++) {
                array<uint8_t, 8> v{}; for (int j = 0; j < 8; j++) v[j] = G3s[f][j];
                int tmp = mk;
                for (int r = f + 1; r < 4; r++) {
                    uint8_t cr = static_cast<uint8_t>(tmp % 5); tmp /= 5;
                    if (cr) for (int j = 0; j < 8; j++) v[j] = ADD5[v[j]][MUL5[cr][G3s[r][j]]];
                }
                int wt = 0; for (int j = 0; j < 8; j++) if (v[j]) wt++;
                pcw.push_back(v); if (wt == 5) w5.push_back(v);
            }
        }
        struct R8 { uint8_t c[8]; int lk; }; vector<R8> rows;
        for (const auto &w : w5) {
            int mm = 0; for (int j = 0; j < 8; j++) if (w[j]) mm |= (1 << j);
            R8 r{}; int nz = 0, lk = -1;
            for (int j = 0; j < 8; j++) if (w[j]) { uint8_t a = MUL5[dsq[mm ^ (1 << j)]][INV5[w[j]]]; r.c[j]=a; if (a) { nz++; lk=j; } }
            if (nz >= 2) { r.lk = lk; rows.push_back(r); }
        }
        bool got_D0 = false; int nvalid = 0;
        uint8_t xv[8]; xv[0] = 1;
        function<void(int)> dfs8 = [&](int k) {
            if (k == 8) {
                array<uint8_t, 8> d{}; for (int j = 0; j < 8; j++) d[j] = INV5[xv[j]];
                for (const auto &w : pcw) {
                    vector<vector<uint8_t>> M(4, vector<uint8_t>(4, 0));
                    for (int j = 0; j < 8; j++) { uint8_t dw = MUL5[d[j]][w[j]]; if (!dw) continue;
                        for (int r = 0; r < 4; r++) for (int s = 0; s < 4; s++) M[r][s] = ADD5[M[r][s]][MUL5[dw][MUL5[G[r][j]][G[s][j]]]];
                    }
                    if (det_k(4, M) == 0) return;
                }
                if (d == D0) got_D0 = true;
                nvalid++; return;
            }
            uint8_t al = 0x1E;
            for (const auto &r : rows) if (r.lk == k) {
                uint8_t s = 0; for (int j = 0; j < k; j++) s = ADD5[s][MUL5[r.c[j]][xv[j]]];
                al &= static_cast<uint8_t>(~(1u << NEG5[MUL5[s][INV5[r.c[k]]]]));
                if (!al) return;
            }
            for (uint8_t v = 1; v <= 4; v++) if ((al >> v) & 1u) { xv[k] = v; dfs8(k + 1); }
        };
        dfs8(1);
        assert(got_D0 && nvalid == 18);
    }
    cout << "[VERIFIER A OK] All self-tests PASSED (ALLOW64 39,680, minors 18,480, w7 eq 2,000, planted 31/31, F_{5^4} rank-8 PC 18/18).\n" << flush;
}

} // namespace cuda_a

int main(int argc, char **argv) {
    using namespace cuda_a;
    init_tables_a();

    string classes_path = "classes_31.txt";
    string verify100_path = "";
    string out_json = "cuda_a_report.json";
    int nthreads = 4;
    int u_start = 0, u_end = 30;
    bool full_mode = false;

    for (int i = 1; i < argc; i++) {
        string arg = argv[i];
        if (arg == "--classes" && i + 1 < argc) classes_path = argv[++i];
        else if (arg == "--verify-100" && i + 1 < argc) verify100_path = argv[++i];
        else if (arg == "--out-json" && i + 1 < argc) out_json = argv[++i];
        else if (arg == "--threads" && i + 1 < argc) nthreads = stoi(argv[++i]);
        else if (arg == "--u-start" && i + 1 < argc) u_start = stoi(argv[++i]);
        else if (arg == "--u-end" && i + 1 < argc) u_end = stoi(argv[++i]);
        else if (arg == "--full") full_mode = true;
    }

    auto t0 = chrono::steady_clock::now();
    vector<ClassHostA> cls;
    load_classes_a(classes_path, cls);
    run_self_tests_a(cls);

#ifdef __CUDACC__
    CUDA_CHECK(cudaMemcpyToSymbol(D_TBL, &H_TBL, sizeof(DeviceTablesA)));
    int dev = 0; cudaDeviceProp prop{};
    CUDA_CHECK(cudaGetDeviceProperties(&prop, dev));
    cout << "[VERIFIER A GPU] Active CUDA device: " << prop.name << " (" << prop.multiProcessorCount << " SMs)\n" << flush;
#else
    cout << "[VERIFIER A CPU] Running in HOST_ONLY verification mode (" << nthreads << " threads)\n" << flush;
#endif

    vector<int> order(31);
    for (int i = 0; i < 31; i++) order[i] = i;
    sort(order.begin(), order.end(), [&](int x, int y) {
        return (cls[x].paut_sz != cls[y].paut_sz) ? (cls[x].paut_sz > cls[y].paut_sz) : (x < y);
    });
    vector<CosetPlanA> plans(31);
    for (int i = 0; i < 31; i++) plans[i] = build_plan_a(cls[i]);

    // Mode 1: --verify-100 stratified cross-check
    if (!verify100_path.empty()) {
        struct BO { int u, v, a, b; Perm12 sig; long long exp_tri; };
        vector<BO> orbs;
        {
            ifstream fin(verify100_path);
            assert(fin.good());
            string line;
            while (getline(fin, line)) {
                if (line.empty() || line[0] == '#') continue;
                istringstream iss(line);
                BO bo{}; iss >> bo.u >> bo.v >> bo.a >> bo.b;
                for (int j = 0; j < 12; j++) iss >> bo.sig[j];
                iss >> bo.exp_tri;
                orbs.push_back(bo);
            }
        }
        map<int, vector<int>> by_u;
        for (size_t i = 0; i < orbs.size(); i++) by_u[orbs[i].u].push_back(static_cast<int>(i));

        long long tot_tri = 0, tot_w7 = 0, tot_div = 0, tot_zk = 0, solve_us = 0;
        uint64_t checksum = 0;
        auto mi_all_u = gen_all_mi_packed_a(order, cls, plans, nthreads);

        for (const auto &[u, oidxs] : by_u) {
            int a = order[u];
            int sw[32] = {}, ew[32] = {};
            auto mi = materialize_u_a(u, mi_all_u[u], order, cls, sw, ew);

            for (int oi : oidxs) {
                const auto &bo = orbs[oi];
                uint64_t pk = canon_coset_a(bo.sig, cls[bo.b].perm_mon);
                int sidx = -1;
                for (int i = sw[bo.v]; i < ew[bo.v]; i++) if (mi[i].perm_key == pk) { sidx = i; break; }
                assert(sidx != -1);
                int soid = mi[sidx].orb_id;

                uint64_t comp_sig[15] = {};
                for (int w = 0; w < 15; w++) {
                    uint64_t bits = mi[sidx].bs[w];
                    while (bits) {
                        int bit = (w << 6) + __builtin_ctzll(bits); bits &= bits - 1;
                        int ci = H_TBL.comp_idx[bit];
                        comp_sig[ci >> 6] |= (1ULL << (ci & 63));
                    }
                }
                vector<int> hits;
                for (int j = sw[bo.v]; j < static_cast<int>(mi.size()); j++) {
                    if (mi[j].rank_c == bo.v && mi[j].orb_id < soid) continue;
                    const uint64_t *tb = mi[j].bs;
                    bool bad = false;
                    for (int w = 0; w < 15; w++) if (tb[w] & comp_sig[w]) { bad = true; break; }
                    if (!bad) hits.push_back(j);
                }
                assert(static_cast<long long>(hits.size()) == bo.exp_tri);

                uint8_t G2[6][12] = {}, det2[924], prod12[924];
                for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) G2[r][bo.sig[j]] = H_TBL.G[bo.b][r][j];
                permute_minors_a(cls[bo.b].base_minors, bo.sig, det2);
                for (int i = 0; i < 924; i++) prod12[i] = MUL5[cls[a].base_minors[i]][det2[i]];

                auto ts0 = chrono::steady_clock::now();
                long long ow7 = 0, odiv = 0, ozk = 0;
#ifdef __CUDACC__
                if (!hits.empty()) {
                    GpuOrbDataA hod{};
                    memcpy(hod.prod12, prod12, 924);
                    memcpy(hod.G1, H_TBL.G[a], 72);
                    memcpy(hod.G2, G2, 72);
                    vector<GpuTripleJobA> hjobs(hits.size());
                    for (size_t k = 0; k < hits.size(); k++) hjobs[k] = {0, mi[hits[k]].c, mi[hits[k]].perm_key};
                    GpuOrbDataA *d_orb = nullptr; GpuTripleJobA *d_jobs = nullptr;
                    unsigned long long *d_w7 = nullptr, *d_dv = nullptr, *d_zk = nullptr;
                    CUDA_CHECK(cudaMalloc(&d_orb, sizeof(GpuOrbDataA)));
                    CUDA_CHECK(cudaMalloc(&d_jobs, hjobs.size() * sizeof(GpuTripleJobA)));
                    CUDA_CHECK(cudaMalloc(&d_w7, sizeof(unsigned long long)));
                    CUDA_CHECK(cudaMalloc(&d_dv, sizeof(unsigned long long)));
                    CUDA_CHECK(cudaMalloc(&d_zk, sizeof(unsigned long long)));
                    CUDA_CHECK(cudaMemcpy(d_orb, &hod, sizeof(GpuOrbDataA), cudaMemcpyHostToDevice));
                    CUDA_CHECK(cudaMemcpy(d_jobs, hjobs.data(), hjobs.size() * sizeof(GpuTripleJobA), cudaMemcpyHostToDevice));
                    CUDA_CHECK(cudaMemset(d_w7, 0, sizeof(unsigned long long)));
                    CUDA_CHECK(cudaMemset(d_dv, 0, sizeof(unsigned long long)));
                    CUDA_CHECK(cudaMemset(d_zk, 0, sizeof(unsigned long long)));
                    int blk = 128, grd = static_cast<int>((hjobs.size() + blk - 1) / blk);
                    kernel_solve_triples_a<<<grd, blk>>>(d_orb, d_jobs, static_cast<int>(hjobs.size()), d_w7, d_dv, d_zk);
                    CUDA_CHECK(cudaDeviceSynchronize());
                    unsigned long long hw7 = 0, hdv = 0, hzk = 0;
                    CUDA_CHECK(cudaMemcpy(&hw7, d_w7, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                    CUDA_CHECK(cudaMemcpy(&hdv, d_dv, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                    CUDA_CHECK(cudaMemcpy(&hzk, d_zk, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                    ow7 = static_cast<long long>(hw7); odiv = static_cast<long long>(hdv); ozk = static_cast<long long>(hzk);
                    cudaFree(d_orb); cudaFree(d_jobs); cudaFree(d_w7); cudaFree(d_dv); cudaFree(d_zk);
                }
#else
                atomic<size_t> nxt{0}; atomic<long long> aw7{0}, adv{0}, azk{0};
                auto wf = [&]() {
                    while (true) {
                        size_t k = nxt.fetch_add(1);
                        if (k >= hits.size()) break;
                        const auto &tr = mi[hits[k]];
                        uint8_t tau[12]; uint64_t tp = tr.perm_key;
                        for (int i = 11; i >= 0; i--) { tau[i] = static_cast<uint8_t>(tp & 15ULL); tp >>= 4; }
                        TripleResultA r = solve_one_triple_a(H_TBL, prod12, H_TBL.G[a], G2, tr.c, tau, false, nullptr);
                        aw7 += r.w7_surv; adv += r.div_alg; azk += r.zero_kill;
                    }
                };
                vector<thread> ths; for (int t = 0; t < nthreads; t++) ths.emplace_back(wf);
                for (auto &th : ths) th.join();
                ow7 = aw7.load(); odiv = adv.load(); ozk = azk.load();
#endif
                auto ts1 = chrono::steady_clock::now();
                solve_us += chrono::duration_cast<chrono::microseconds>(ts1 - ts0).count();
                tot_tri += static_cast<long long>(hits.size());
                tot_w7 += ow7; tot_div += odiv; tot_zk += ozk;
                checksum = checksum * 1315423911ULL ^ (static_cast<uint64_t>(hits.size()) << 16) ^ static_cast<uint64_t>(ow7);
            }
        }
        auto t1 = chrono::steady_clock::now();
        long long ms = chrono::duration_cast<chrono::milliseconds>(t1 - t0).count();
        cout << "[VERIFIER A --verify-100 COMPLETE] orbits=" << orbs.size()
             << " triples=" << tot_tri << " zero_kills=" << tot_zk
             << " w7_surv=" << tot_w7 << " div_algs=" << tot_div
             << " checksum=0x" << hex << checksum << dec
             << " solve_ms=" << (solve_us / 1000) << " (" << fixed << setprecision(2)
             << (static_cast<double>(solve_us) / static_cast<double>(tot_tri)) << " us/tri wall)"
             << " elapsed=" << ms << " ms\n" << flush;
        return 0;
    }

    // Mode 2: --full S_3-reduced exhaustion across u_start..u_end (GPU batched or CPU threads)
    if (full_mode) {
        long long grand_tri = 0, grand_w7 = 0, grand_div = 0, grand_zk = 0;
        ostringstream js;
        js << "{\n  \"verifier\": \"verify_cuda_a\",\n  \"u_start\": " << u_start << ", \"u_end\": " << u_end << ",\n  \"by_u\": [\n";

        auto mi_all_u = gen_all_mi_packed_a(order, cls, plans, nthreads);
        for (int u = u_start; u <= u_end; u++) {
            auto tu0 = chrono::steady_clock::now();
            int a = order[u];
            int sw[32] = {}, ew[32] = {};
            auto mi = materialize_u_a(u, mi_all_u[u], order, cls, sw, ew);
            vector<uint64_t>().swap(mi_all_u[u]);

            struct Task { int mi_idx, v, ws, we, moid; };
            vector<Task> tasks;
            for (int w = u; w < 31; w++) {
                int lo = sw[w], hi = ew[w], ns = hi - lo;
                if (ns == 0) continue;
                int max_oid = -1;
                for (int i = lo; i < hi; i++) if (mi[i].orb_id > max_oid) max_oid = mi[i].orb_id;
                vector<uint8_t> so(max_oid + 1, 0); vector<int> oreps;
                for (int i = lo; i < hi; i++) if (!so[mi[i].orb_id]) { so[mi[i].orb_id] = 1; oreps.push_back(i); }
                if (w == u) {
                    for (int r : oreps) tasks.push_back({r, u, u, u, mi[r].orb_id});
                    if (u < 30) {
                        vector<uint8_t> vt(ns, 0);
                        for (int i = lo; i < hi; i++) if (!vt[i - lo]) {
                            queue<int> q; vt[i - lo] = 1; q.push(i);
                            while (!q.empty()) {
                                int cur = q.front(); q.pop();
                                Perm12 us = unpack_perm(mi[cur].perm_key);
                                uint64_t ik = canon_coset_a(invert12(us), cls[a].perm_mon);
                                auto iti = lower_bound(mi.begin() + lo, mi.begin() + hi, ik, [](const MICosetA &m, uint64_t val){ return m.perm_key < val; });
                                int ii = static_cast<int>(iti - mi.begin());
                                if (!vt[ii - lo]) { vt[ii - lo] = 1; q.push(ii); }
                                for (const auto &g : cls[a].perm_mon) {
                                    uint64_t nk = canon_coset_a(compose12(g, us), cls[a].perm_mon);
                                    auto itg = lower_bound(mi.begin() + lo, mi.begin() + hi, nk, [](const MICosetA &m, uint64_t val){ return m.perm_key < val; });
                                    int ni = static_cast<int>(itg - mi.begin());
                                    if (!vt[ni - lo]) { vt[ni - lo] = 1; q.push(ni); }
                                }
                            }
                            tasks.push_back({i, u, u + 1, 30, -1});
                        }
                    }
                } else {
                    for (int r : oreps) tasks.push_back({r, w, w, 30, mi[r].orb_id});
                }
            }

            long long utri = 0, uw7 = 0, udiv = 0, uzk = 0;
#ifdef __CUDACC__
            // GPU-native fused 3-mode scan + Weight-7 solve (zero CPU scan bottleneck on Colab!)
            if (!mi.empty() && !tasks.empty()) {
                vector<uint64_t> h_mibs(mi.size() * 15ULL);
                vector<GpuMIMetaA> h_mimeta(mi.size());
                for (size_t i = 0; i < mi.size(); i++) {
                    memcpy(&h_mibs[i * 15ULL], mi[i].bs, 15 * sizeof(uint64_t));
                    h_mimeta[i] = {mi[i].rank_c, mi[i].orb_id, mi[i].c, mi[i].perm_key};
                }
                unsigned int cap_jobs = 8000000u;
                const size_t CHUNK = 128;
                uint64_t *d_mibs = nullptr; GpuMIMetaA *d_mimeta = nullptr;
                GpuOrbDataA *d_orbs = nullptr; GpuTripleJobA *d_jobs = nullptr;
                unsigned int *d_njobs = nullptr;
                unsigned long long *d_w7 = nullptr, *d_dv = nullptr, *d_zk = nullptr;
                CUDA_CHECK(cudaMalloc(&d_mibs, h_mibs.size() * sizeof(uint64_t)));
                CUDA_CHECK(cudaMalloc(&d_mimeta, h_mimeta.size() * sizeof(GpuMIMetaA)));
                CUDA_CHECK(cudaMalloc(&d_orbs, CHUNK * sizeof(GpuOrbDataA)));
                CUDA_CHECK(cudaMalloc(&d_jobs, static_cast<size_t>(cap_jobs) * sizeof(GpuTripleJobA)));
                CUDA_CHECK(cudaMalloc(&d_njobs, sizeof(unsigned int)));
                CUDA_CHECK(cudaMalloc(&d_w7, sizeof(unsigned long long)));
                CUDA_CHECK(cudaMalloc(&d_dv, sizeof(unsigned long long)));
                CUDA_CHECK(cudaMalloc(&d_zk, sizeof(unsigned long long)));
                CUDA_CHECK(cudaMemcpy(d_mibs, h_mibs.data(), h_mibs.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMemcpy(d_mimeta, h_mimeta.data(), h_mimeta.size() * sizeof(GpuMIMetaA), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMemset(d_w7, 0, sizeof(unsigned long long)));
                CUDA_CHECK(cudaMemset(d_dv, 0, sizeof(unsigned long long)));
                CUDA_CHECK(cudaMemset(d_zk, 0, sizeof(unsigned long long)));

                vector<GpuOrbDataA> horbs(CHUNK);
                for (size_t base = 0; base < tasks.size(); base += CHUNK) {
                    size_t lim = min(tasks.size(), base + CHUNK);
                    int nchunk = static_cast<int>(lim - base);
                    int gj_lo = static_cast<int>(mi.size()), gj_hi = 0;
                    for (int k = 0; k < nchunk; k++) {
                        const auto &tk = tasks[base + k];
                        int b = order[tk.v];
                        Perm12 sig = unpack_perm(mi[tk.mi_idx].perm_key);
                        memcpy(horbs[k].G1, H_TBL.G[a], 72);
                        memset(horbs[k].G2, 0, 72);
                        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) horbs[k].G2[r][sig[j]] = H_TBL.G[b][r][j];
                        uint8_t det2[924]; permute_minors_a(cls[b].base_minors, sig, det2);
                        for (int i = 0; i < 924; i++) horbs[k].prod12[i] = MUL5[cls[a].base_minors[i]][det2[i]];
                        memset(horbs[k].comp_sig, 0, sizeof(horbs[k].comp_sig));
                        for (int w = 0; w < 15; w++) {
                            uint64_t bits = mi[tk.mi_idx].bs[w];
                            while (bits) {
                                int bit = (w << 6) + __builtin_ctzll(bits); bits &= bits - 1;
                                int ci = H_TBL.comp_idx[bit]; horbs[k].comp_sig[ci >> 6] |= (1ULL << (ci & 63));
                            }
                        }
                        horbs[k].v = tk.v; horbs[k].moid = tk.moid;
                        horbs[k].j_lo = sw[tk.ws]; horbs[k].j_hi = ew[tk.we];
                        if (horbs[k].j_lo < gj_lo) gj_lo = horbs[k].j_lo;
                        if (horbs[k].j_hi > gj_hi) gj_hi = horbs[k].j_hi;
                    }
                    if (gj_hi <= gj_lo) continue;
                    CUDA_CHECK(cudaMemcpy(d_orbs, horbs.data(), static_cast<size_t>(nchunk) * sizeof(GpuOrbDataA), cudaMemcpyHostToDevice));
                    CUDA_CHECK(cudaMemset(d_njobs, 0, sizeof(unsigned int)));
                    int span = gj_hi - gj_lo;
                    int sblk = 256, sgrd = (span + sblk - 1) / sblk;
                    kernel_scan_3mode_a<<<sgrd, sblk>>>(d_mibs, d_mimeta, gj_lo, gj_hi, d_orbs, nchunk, d_jobs, cap_jobs, d_njobs);
                    CUDA_CHECK(cudaGetLastError());
                    unsigned int h_njobs = 0;
                    CUDA_CHECK(cudaMemcpy(&h_njobs, d_njobs, sizeof(unsigned int), cudaMemcpyDeviceToHost));
                    if (h_njobs > cap_jobs) {
                        cudaFree(d_jobs);
                        cap_jobs = h_njobs + 1000000u;
                        CUDA_CHECK(cudaMalloc(&d_jobs, static_cast<size_t>(cap_jobs) * sizeof(GpuTripleJobA)));
                        CUDA_CHECK(cudaMemset(d_njobs, 0, sizeof(unsigned int)));
                        kernel_scan_3mode_a<<<sgrd, sblk>>>(d_mibs, d_mimeta, gj_lo, gj_hi, d_orbs, nchunk, d_jobs, cap_jobs, d_njobs);
                        CUDA_CHECK(cudaGetLastError());
                        CUDA_CHECK(cudaMemcpy(&h_njobs, d_njobs, sizeof(unsigned int), cudaMemcpyDeviceToHost));
                        assert(h_njobs <= cap_jobs);
                    }
                    if (h_njobs > 0) {
                        utri += static_cast<long long>(h_njobs);
                        int blk = 128, grd = static_cast<int>((h_njobs + blk - 1) / blk);
                        kernel_solve_triples_a<<<grd, blk>>>(d_orbs, d_jobs, static_cast<int>(h_njobs), d_w7, d_dv, d_zk);
                        CUDA_CHECK(cudaGetLastError());
                        CUDA_CHECK(cudaDeviceSynchronize());
                    }
                }
                unsigned long long hw7 = 0, hdv = 0, hzk = 0;
                CUDA_CHECK(cudaMemcpy(&hw7, d_w7, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                CUDA_CHECK(cudaMemcpy(&hdv, d_dv, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                CUDA_CHECK(cudaMemcpy(&hzk, d_zk, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                uw7 = static_cast<long long>(hw7); udiv = static_cast<long long>(hdv); uzk = static_cast<long long>(hzk);
                cudaFree(d_mibs); cudaFree(d_mimeta); cudaFree(d_orbs); cudaFree(d_jobs);
                cudaFree(d_njobs); cudaFree(d_w7); cudaFree(d_dv); cudaFree(d_zk);
            }
#else
            // 64-orbit L1-transposed col_ok[924] fused scan + 5+3+3 projective ALLOW64 solve on CPU!
            struct OrbWorkA {
                int v, moid;
                uint8_t G2[6][12];
                uint8_t prod12[924];
            };
            const int Nmi = static_cast<int>(mi.size());
            const int Ntasks = static_cast<int>(tasks.size());
            const int B = 64;
            const int nbatches = (Ntasks + B - 1) / B;
            atomic<int> nxt_b{0};
            atomic<long long> atri{0}, aw7{0}, adv{0}, azk{0};
            auto cpu_worker = [&]() {
                vector<OrbWorkA> ow(B);
                uint64_t col_ok[924];
                while (true) {
                    int bi = nxt_b.fetch_add(1);
                    if (bi >= nbatches) break;
                    int t0_idx = bi * B, t1_idx = min(Ntasks, t0_idx + B);
                    int nb = t1_idx - t0_idx;
                    uint64_t full_mask = (nb == 64) ? ~0ULL : ((1ULL << nb) - 1ULL);
                    for (int i = 0; i < 924; i++) col_ok[i] = full_mask;
                    int b_jlo = Nmi, b_jhi = 0;
                    int jlo_arr[64], jhi_arr[64];
                    for (int k = 0; k < nb; k++) {
                        const auto &tk = tasks[t0_idx + k];
                        jlo_arr[k] = sw[tk.ws]; jhi_arr[k] = ew[tk.we];
                        if (jlo_arr[k] < b_jlo) b_jlo = jlo_arr[k];
                        if (jhi_arr[k] > b_jhi) b_jhi = jhi_arr[k];
                        uint64_t clr = ~(1ULL << k);
                        for (int w = 0; w < 15; w++) {
                            uint64_t bits = mi[tk.mi_idx].bs[w];
                            while (bits) {
                                int bit = (w << 6) + __builtin_ctzll(bits); bits &= bits - 1;
                                col_ok[H_TBL.comp_idx[bit]] &= clr;
                            }
                        }
                        int b = order[tk.v];
                        Perm12 sig = unpack_perm(mi[tk.mi_idx].perm_key);
                        ow[k].v = tk.v; ow[k].moid = tk.moid;
                        memset(ow[k].G2, 0, 72);
                        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) ow[k].G2[r][sig[j]] = H_TBL.G[b][r][j];
                        uint8_t det2[924]; permute_minors_a(cls[b].base_minors, sig, det2);
                        for (int i = 0; i < 924; i++) ow[k].prod12[i] = MUL5[cls[a].base_minors[i]][det2[i]];
                    }
                    long long ltri = 0, lw7 = 0, ldv = 0, lzk = 0;
                    for (int j = b_jlo; j < b_jhi; j++) {
                        uint64_t alive = full_mask;
                        const uint64_t *tb = mi[j].bs;
                        for (int w = 0; w < 15; w++) {
                            uint64_t bits = tb[w];
                            int base_bit = w << 6;
                            while (bits) {
                                int idx = base_bit + __builtin_ctzll(bits); bits &= bits - 1;
                                alive &= col_ok[idx];
                                if (!alive) goto next_tau_a;
                            }
                        }
                        {
                            int rc = mi[j].rank_c, oid = mi[j].orb_id, c_cls = mi[j].c;
                            uint8_t tau[12]; uint64_t tp = mi[j].perm_key;
                            for (int i = 11; i >= 0; i--) { tau[i] = static_cast<uint8_t>(tp & 15ULL); tp >>= 4; }
                            while (alive) {
                                int k = __builtin_ctzll(alive); alive &= alive - 1;
                                if (j < jlo_arr[k] || j >= jhi_arr[k]) continue;
                                if (rc == ow[k].v && oid < ow[k].moid) continue;
                                TripleResultA r = solve_one_triple_a(H_TBL, ow[k].prod12, H_TBL.G[a], ow[k].G2, c_cls, tau, false, nullptr);
                                ltri++; lw7 += r.w7_surv; ldv += r.div_alg; lzk += r.zero_kill;
                            }
                        }
                    next_tau_a:;
                    }
                    atri += ltri; aw7 += lw7; adv += ldv; azk += lzk;
                }
            };
            vector<thread> wths; for (int t = 0; t < nthreads; t++) wths.emplace_back(cpu_worker);
            for (auto &th : wths) th.join();
            utri = atri.load(); uw7 = aw7.load(); udiv = adv.load(); uzk = azk.load();
#endif
            auto tu1 = chrono::steady_clock::now();
            long long ums = chrono::duration_cast<chrono::milliseconds>(tu1 - tu0).count();
            grand_tri += utri; grand_w7 += uw7; grand_div += udiv; grand_zk += uzk;
            cout << "  [A] u=" << setw(2) << u << " (M_" << setw(2) << a << "): triples=" << setw(10) << utri
                 << " zero_kills=" << setw(7) << uzk << " w7_surv=" << setw(5) << uw7
                 << " div_algs=" << udiv << " time=" << ums << " ms\n" << flush;
            if (u > u_start) js << ",\n";
            js << "    {\"u\": " << u << ", \"a\": " << a << ", \"triples\": " << utri
               << ", \"zero_kills\": " << uzk << ", \"w7_surv\": " << uw7 << ", \"div_algs\": " << udiv
               << ", \"ms\": " << ums << "}";
            // Write valid incremental checkpoint JSON after every completed class u!
            {
                auto tnow = chrono::steady_clock::now();
                long long cur_ms = chrono::duration_cast<chrono::milliseconds>(tnow - t0).count();
                ofstream fchk(out_json);
                fchk << js.str() << "\n  ],\n  \"completed_up_to_u\": " << u
                     << ",\n  \"total_triples\": " << grand_tri << ",\n  \"total_zero_kills\": " << grand_zk
                     << ",\n  \"total_w7_surv\": " << grand_w7 << ",\n  \"total_div_algs\": " << grand_div
                     << ",\n  \"elapsed_ms\": " << cur_ms << "\n}\n";
            }
        }
        auto t1 = chrono::steady_clock::now();
        long long total_ms = chrono::duration_cast<chrono::milliseconds>(t1 - t0).count();
        js << "\n  ],\n  \"total_triples\": " << grand_tri << ",\n  \"total_zero_kills\": " << grand_zk
           << ",\n  \"total_w7_surv\": " << grand_w7 << ",\n  \"total_div_algs\": " << grand_div
           << ",\n  \"elapsed_ms\": " << total_ms << "\n}\n";
        ofstream fout(out_json); fout << js.str();
        cout << "[VERIFIER A FULL COMPLETE] triples=" << grand_tri << " w7_surv=" << grand_w7
             << " div_algs=" << grand_div << " elapsed=" << total_ms << " ms -> " << out_json << "\n";
    }
    return 0;
}
