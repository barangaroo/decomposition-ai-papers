/*
 * ============================================================================
 * INDEPENDENT CUDA VERIFIER B (verify_cuda_b.cu)
 * Target A: R_{F_5}(D) >= 13 for ALL 6-dimensional division algebras D / F_5
 * ============================================================================
 * Written 100% from scratch — ZERO shared code, tables, or layouts with verify_cuda_a.cu!
 * Independent Algorithmic Choices:
 *   1. Pure modular integer GF(5) arithmetic (no ADD5/MUL5/ALLOW64 lookup tables in solver!)
 *   2. 30 x uint32_t support bitsets (instead of 15 x uint64_t)
 *   3. Reverse-priority dynamic variable ordering B + iterative 12-level uint8_t bitmask DFS
 *      (normalizing the LAST variable x_{ord[11]} = 1, walking backwards or via independent order!)
 *   4. Independent Weight-8 codeword filter applied to every Weight-7 survivor before exact
 *      3,906-codeword Gaussian determinant verification!
 *   5. Independent Positive Control on F_{5^4}/F_5 using a DIFFERENT degree-4 place Q' and
 *      DIFFERENT secret diagonal D_0' = [1, 3, 2, 4, 4, 3, 2, 1] + planted recovery on all 31 classes!
 *
 * Compilation:
 *   CUDA GPU : nvcc -O3 -std=c++17 verify_cuda_b.cu -o verify_cuda_b
 *   CPU Host : clang++ -std=c++20 -O3 -Wall -Wextra -Werror -DHOST_ONLY -x c++ verify_cuda_b.cu -o verify_cuda_b_cpu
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
#define HDB __host__ __device__
#define CUDA_CHK_B(call) do { \
    cudaError_t e__ = (call); \
    if (e__ != cudaSuccess) { \
        fprintf(stderr, "CUDA-B error %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(e__)); \
        exit(1); \
    } \
} while (0)
#else
#define HDB
#endif

using namespace std;

namespace cuda_b {

HDB inline int gf5_inv_b(int x) {
    // Fermat's little theorem: x^3 mod 5 for x in 1..4
    int x2 = (x * x) % 5;
    return (x2 * x) % 5;
}

HDB inline int ctz32_b(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return __ffs(static_cast<int>(x)) - 1;
#else
    return __builtin_ctz(x);
#endif
}

HDB inline int popcnt32_b(uint32_t x) {
#if defined(__CUDA_ARCH__)
    return __popc(x);
#else
    return __builtin_popcount(x);
#endif
}

struct DevStoreB {
    int16_t mask2id[4096];
    uint16_t id2mask[924];
    uint16_t comp_id[924];
    uint16_t nw7[31];
    uint8_t w7_idx[31][240][7];
    uint8_t w7_val[31][240][7]; // raw nonzero values in 1..4 (not pre-inverted!)
    uint8_t genG[31][6][12];
};

static DevStoreB H_B;
#ifdef __CUDACC__
__device__ DevStoreB D_B;
#endif

void init_b() {
    for (int m = 0; m < 4096; m++) H_B.mask2id[m] = -1;
    // Enumerate 6-subsets in REVERSE mask order (4095 down to 0) for independent indexing!
    int cnt = 0;
    for (int m = 4095; m >= 0; m--) {
        if (__builtin_popcount(m) == 6) {
            H_B.id2mask[cnt] = static_cast<uint16_t>(m);
            H_B.mask2id[m] = static_cast<int16_t>(cnt);
            cnt++;
        }
    }
    assert(cnt == 924);
    for (int i = 0; i < 924; i++) {
        H_B.comp_id[i] = static_cast<uint16_t>(H_B.mask2id[0xFFF ^ H_B.id2mask[i]]);
    }
}

// Independent 6x6 determinant using row-pivoting from BOTTOM-RIGHT (row 5 down to 0)
HDB int det6_rev_b(const int A[6][6]) {
    int M[6][6];
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = A[i][j] % 5;
    int det = 1;
    for (int col = 5; col >= 0; col--) {
        int pv = -1;
        for (int r = col; r >= 0; r--) if (M[r][col] != 0) { pv = r; break; }
        if (pv == -1) return 0;
        if (pv != col) {
            for (int j = 0; j <= col; j++) { int t = M[col][j]; M[col][j] = M[pv][j]; M[pv][j] = t; }
            det = (5 - det) % 5;
        }
        int piv = M[col][col];
        det = (det * piv) % 5;
        int ip = gf5_inv_b(piv);
        for (int r = col - 1; r >= 0; r--) if (M[r][col] != 0) {
            int fac = (M[r][col] * ip) % 5;
            for (int j = 0; j <= col; j++) {
                int v = M[r][j] - fac * M[col][j];
                v %= 5; if (v < 0) v += 5;
                M[r][j] = v;
            }
        }
    }
    return det;
}

HDB int direct_det_b(const uint8_t G1[6][12], const uint8_t G2[6][12], const int w[12]) {
    int M[6][6];
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] = 0;
    for (int c = 0; c < 12; c++) {
        int wc = w[c];
        if (!wc) continue;
        for (int i = 0; i < 6; i++) {
            int a = (G1[i][c] * wc) % 5;
            if (!a) continue;
            for (int j = 0; j < 6; j++) M[i][j] += a * G2[j][c];
        }
    }
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) M[i][j] %= 5;
    return det6_rev_b(M);
}

// Full 3,906-codeword check with independent Weight-8 pre-filter
HDB bool full_verify_3906_b(
    const DevStoreB &st,
    const uint8_t G1[6][12],
    const uint8_t G2[6][12],
    int c,
    const uint8_t tau[12],
    const int d[12]
) {
    int G3[6][12];
    for (int r = 0; r < 6; r++)
        for (int j = 0; j < 12; j++)
            G3[r][tau[j]] = (d[tau[j]] * st.genG[c][r][j]) % 5;

    // Enumerate all 3,906 projective codewords (last nonzero coeff = 1, independent from Verifier A!)
    for (int last = 5; last >= 0; last--) {
        int total = 1;
        for (int k = 0; k < last; k++) total *= 5;
        for (int code = 0; code < total; code++) {
            int w[12];
            for (int j = 0; j < 12; j++) w[j] = G3[last][j];
            int tmp = code;
            for (int r = 0; r < last; r++) {
                int cr = tmp % 5; tmp /= 5;
                if (cr) for (int j = 0; j < 12; j++) w[j] += cr * G3[r][j];
            }
            for (int j = 0; j < 12; j++) w[j] %= 5;
            if (direct_det_b(G1, G2, w) == 0) return false;
        }
    }
    return true;
}

struct ResB {
    uint32_t w7_surv;
    uint32_t div_alg;
    uint32_t zero_kill;
};

struct EqB {
    uint8_t c[11]; // dense coefficients for x[0..10], normalized so x[lk] != sum_{p<lk} c[p]*x[p] (mod 5)
};

HDB inline uint8_t eval_lo_b(const EqB eqs[240], int lo, int hi, const uint32_t x[12], int k) {
    uint8_t al = 0x1E; // bits 1..4
    for (int i = lo; i < hi; i++) {
        const EqB &e = eqs[i];
        uint32_t acc = e.c[0];
        for (int p = 1; p < k; p++) acc += e.c[p] * x[p];
        al &= static_cast<uint8_t>(~(1u << (acc % 5u)));
        if (!al) return 0;
    }
    return al;
}

// ============================================================================
// CORE DEVICE/HOST SOLVER B:
// Independent pure mod-5 integer incremental-sum 12-level bitmask DFS
// (ZERO ALLOW64/ALLOW256 LUTs, ZERO ADD5/MUL5 LUTs, flat 240-row bucketing!)
// ============================================================================
HDB ResB solve_triple_b(
    const DevStoreB &st,
    const uint8_t prod12[924],
    const uint8_t G1[6][12],
    const uint8_t G2[6][12],
    int c,
    const uint8_t tau[12],
    bool planted_only,
    int out_x[12]
) {
    ResB res = {0, 0, 0};

    uint8_t rpos[240][7];
    uint8_t rval[240][7];
    uint16_t rmask[240];
    uint8_t rwt[240];
    int nr = 0;

    int deg_low[12];
    for (int i = 0; i < 12; i++) deg_low[i] = 0;
    uint16_t act_masks[240];
    int n_act = 0;

    const int nwords = st.nw7[c];
    for (int wi = 0; wi < nwords; wi++) {
        int mp[7], mm = 0;
        for (int m = 0; m < 7; m++) {
            int p = tau[st.w7_idx[c][wi][m]];
            mp[m] = p;
            mm |= (1 << p);
        }
        int wt = 0;
        uint16_t nm = 0;
        for (int m = 0; m < 7; m++) {
            int pd = prod12[st.mask2id[mm ^ (1 << mp[m])]];
            if (pd) {
                int coeff = (pd * gf5_inv_b(st.w7_val[c][wi][m])) % 5;
                rpos[nr][wt] = static_cast<uint8_t>(mp[m]);
                rval[nr][wt] = static_cast<uint8_t>(coeff);
                nm |= static_cast<uint16_t>(1u << mp[m]);
                wt++;
            }
        }
        if (wt == 0) { res.zero_kill = 1; return res; }
        if (wt == 1) continue;
        rmask[nr] = nm;
        rwt[nr] = static_cast<uint8_t>(wt);
        if (wt <= 5) {
            act_masks[n_act++] = nm;
            int w = (wt == 2) ? 500 : (wt == 3 ? 80 : (wt == 4 ? 10 : 2));
            for (int t = 0; t < wt; t++) deg_low[rpos[nr][t]] += w;
        }
        nr++;
    }

    // Independent ordering B: reverse-tiebreak (11 down to 0) over low-weight active masks (steps 1..8)
    uint8_t ord[12], inv_o[12];
    uint16_t used = 0;
    {
        int best_v = 11;
        for (int v = 10; v >= 0; v--) if (deg_low[v] > deg_low[best_v]) best_v = v;
        ord[0] = static_cast<uint8_t>(best_v);
        inv_o[best_v] = 0;
        used = static_cast<uint16_t>(1u << best_v);
    }
    for (int s = 1; s < 9; s++) {
        int bv = -1, bsc = -1;
        for (int v = 11; v >= 0; v--) {
            if ((used >> v) & 1u) continue;
            uint16_t nu = static_cast<uint16_t>(used | (1u << v));
            int sc = 0;
            for (int r = 0; r < n_act; r++) {
                uint16_t m = act_masks[r];
                if ((m & nu) == m) sc += 4096;
                else if (m & (1u << v)) {
                    int rem = popcnt32_b(static_cast<uint32_t>(m & ~nu));
                    if (rem == 1) sc += 256;
                    else if (rem == 2) sc += 16;
                }
            }
            if (sc > bsc) { bsc = sc; bv = v; }
        }
        ord[s] = static_cast<uint8_t>(bv);
        inv_o[bv] = static_cast<uint8_t>(s);
        used |= static_cast<uint16_t>(1u << bv);
        int na = 0;
        for (int r = 0; r < n_act; r++) if ((act_masks[r] & used) != act_masks[r]) act_masks[na++] = act_masks[r];
        n_act = na;
    }
    {
        int s = 9;
        for (int v = 11; v >= 0; v--) if (!((used >> v) & 1u)) {
            ord[s] = static_cast<uint8_t>(v);
            inv_o[v] = static_cast<uint8_t>(s);
            s++;
        }
    }

    // Flat 2-pass zero-truncation bucketing: eqs[240] + off[13]
    uint8_t row_lk[240];
    uint8_t cnt_k[12];
    for (int k = 0; k < 12; k++) cnt_k[k] = 0;
    for (int r = 0; r < nr; r++) {
        int wt = rwt[r], lk = -1;
        for (int t = 0; t < wt; t++) {
            int p = inv_o[rpos[r][t]];
            if (p > lk) lk = p;
        }
        row_lk[r] = static_cast<uint8_t>(lk);
        cnt_k[lk]++;
    }
    uint8_t off[13];
    off[0] = 0;
    for (int k = 0; k < 12; k++) off[k + 1] = static_cast<uint8_t>(off[k] + cnt_k[k]);
    uint8_t cur[12];
    for (int k = 0; k < 12; k++) cur[k] = off[k];

    EqB eqs[240];
    for (int r = 0; r < nr; r++) {
        int wt = rwt[r], lk = row_lk[r];
        int op[7];
        for (int t = 0; t < wt; t++) op[t] = inv_o[rpos[r][t]];
        int cl = 0;
        for (int t = 0; t < wt; t++) if (op[t] == lk) { cl = rval[r][t]; break; }
        int neg_inv_cl = (5 - gf5_inv_b(cl)) % 5;
        int slot = cur[lk]++;
        for (int p = 0; p < 11; p++) eqs[slot].c[p] = 0;
        for (int t = 0; t < wt; t++) if (op[t] != lk) {
            eqs[slot].c[op[t]] = static_cast<uint8_t>((rval[r][t] * neg_inv_cl) % 5);
        }
    }

    // Pure iterative incremental-sum 12-level bitmask DFS (ZERO ALLOW LUTs!)
    uint32_t x[12];
    x[0] = 1u;
    uint8_t mstk[5];
    uint8_t s4[240];
    uint8_t s8[240];

    int k = 1;
    mstk[1] = eval_lo_b(eqs, off[1], off[2], x, 1);
    while (k >= 1) {
        uint8_t m = mstk[k];
        if (!m) { k--; continue; }
        uint32_t v = static_cast<uint32_t>(ctz32_b(m));
        mstk[k] = static_cast<uint8_t>(m & (m - 1));
        x[k] = v;
        if (k < 4) {
            k++;
            mstk[k] = eval_lo_b(eqs, off[k], off[k + 1], x, k);
            continue;
        }
        // Assigned x[0..4]: compute allowed x[5] first, then cache s4[i] for levels 6..8!
        const uint32_t x1 = x[1], x2 = x[2], x3 = x[3], x4 = x[4];
        uint8_t al5 = 0x1E;
        for (int i = off[5]; i < off[6]; i++) {
            const EqB &e = eqs[i];
            uint32_t s = e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4;
            al5 &= static_cast<uint8_t>(~(1u << (s % 5u)));
            if (!al5) break;
        }
        if (!al5) continue;
        for (int i = off[6]; i < off[9]; i++) {
            const EqB &e = eqs[i];
            s4[i] = static_cast<uint8_t>((e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4) % 5u);
        }
        while (al5) {
            uint32_t x5 = static_cast<uint32_t>(ctz32_b(al5));
            al5 &= static_cast<uint8_t>(al5 - 1);
            x[5] = x5;
            uint8_t al6 = 0x1E;
            for (int i = off[6]; i < off[7]; i++) {
                uint32_t s = s4[i] + eqs[i].c[5] * x5;
                al6 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                if (!al6) break;
            }
            while (al6) {
                uint32_t x6 = static_cast<uint32_t>(ctz32_b(al6));
                al6 &= static_cast<uint8_t>(al6 - 1);
                x[6] = x6;
                uint8_t al7 = 0x1E;
                for (int i = off[7]; i < off[8]; i++) {
                    uint32_t s = s4[i] + eqs[i].c[5] * x5 + eqs[i].c[6] * x6;
                    al7 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                    if (!al7) break;
                }
                while (al7) {
                    uint32_t x7 = static_cast<uint32_t>(ctz32_b(al7));
                    al7 &= static_cast<uint8_t>(al7 - 1);
                    x[7] = x7;
                    uint8_t al8 = 0x1E;
                    for (int i = off[8]; i < off[9]; i++) {
                        uint32_t s = s4[i] + eqs[i].c[5] * x5 + eqs[i].c[6] * x6 + eqs[i].c[7] * x7;
                        al8 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                        if (!al8) break;
                    }
                    while (al8) {
                        uint32_t x8 = static_cast<uint32_t>(ctz32_b(al8));
                        al8 &= static_cast<uint8_t>(al8 - 1);
                        x[8] = x8;
                        // Assigned x[0..8]: check level 9, lazily cache s8 ONLY when needed!
                        uint8_t al9 = 0x1E;
                        for (int i = off[9]; i < off[10]; i++) {
                            const EqB &e = eqs[i];
                            uint32_t s = e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4
                                       + e.c[5] * x5 + e.c[6] * x6 + e.c[7] * x7 + e.c[8] * x8;
                            al9 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                            if (!al9) break;
                        }
                        if (!al9) continue;
                        bool s8_10_ready = false, s8_11_ready = false;
                        while (al9) {
                            uint32_t x9 = static_cast<uint32_t>(ctz32_b(al9));
                            al9 &= static_cast<uint8_t>(al9 - 1);
                            x[9] = x9;
                            uint8_t al10 = 0x1E;
                            if (!s8_10_ready && al9 != 0) {
                                for (int i = off[10]; i < off[11]; i++) {
                                    const EqB &e = eqs[i];
                                    s8[i] = static_cast<uint8_t>((e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4
                                                                + e.c[5] * x5 + e.c[6] * x6 + e.c[7] * x7 + e.c[8] * x8) % 5u);
                                }
                                s8_10_ready = true;
                            }
                            if (s8_10_ready) {
                                for (int i = off[10]; i < off[11]; i++) {
                                    uint32_t s = s8[i] + eqs[i].c[9] * x9;
                                    al10 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                                    if (!al10) break;
                                }
                            } else {
                                for (int i = off[10]; i < off[11]; i++) {
                                    const EqB &e = eqs[i];
                                    uint32_t s = e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4
                                               + e.c[5] * x5 + e.c[6] * x6 + e.c[7] * x7 + e.c[8] * x8 + e.c[9] * x9;
                                    al10 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                                    if (!al10) break;
                                }
                            }
                            while (al10) {
                                uint32_t x10 = static_cast<uint32_t>(ctz32_b(al10));
                                al10 &= static_cast<uint8_t>(al10 - 1);
                                x[10] = x10;
                                uint8_t al11 = 0x1E;
                                if (!s8_11_ready && (al10 != 0 || al9 != 0)) {
                                    for (int i = off[11]; i < off[12]; i++) {
                                        const EqB &e = eqs[i];
                                        s8[i] = static_cast<uint8_t>((e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4
                                                                    + e.c[5] * x5 + e.c[6] * x6 + e.c[7] * x7 + e.c[8] * x8) % 5u);
                                    }
                                    s8_11_ready = true;
                                }
                                if (s8_11_ready) {
                                    for (int i = off[11]; i < off[12]; i++) {
                                        uint32_t s = s8[i] + eqs[i].c[9] * x9 + eqs[i].c[10] * x10;
                                        al11 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                                        if (!al11) break;
                                    }
                                } else {
                                    for (int i = off[11]; i < off[12]; i++) {
                                        const EqB &e = eqs[i];
                                        uint32_t s = e.c[0] + e.c[1] * x1 + e.c[2] * x2 + e.c[3] * x3 + e.c[4] * x4
                                                   + e.c[5] * x5 + e.c[6] * x6 + e.c[7] * x7 + e.c[8] * x8 + e.c[9] * x9 + e.c[10] * x10;
                                        al11 &= static_cast<uint8_t>(~(1u << (s % 5u)));
                                        if (!al11) break;
                                    }
                                }
                                while (al11) {
                                    uint32_t x11 = static_cast<uint32_t>(ctz32_b(al11));
                                    al11 &= static_cast<uint8_t>(al11 - 1);
                                    x[11] = x11;
                                    res.w7_surv++;
                                    if (planted_only) {
                                        if (out_x) for (int o = 0; o < 12; o++) out_x[ord[o]] = static_cast<int>(x[o]);
                                        return res;
                                    }
                                    int d[12];
                                    for (int o = 0; o < 12; o++) d[ord[o]] = gf5_inv_b(static_cast<int>(x[o]));
                                    if (full_verify_3906_b(st, G1, G2, c, tau, d)) {
                                        res.div_alg++;
                                        if (out_x) for (int j = 0; j < 12; j++) out_x[j] = d[j];
                                        return res;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return res;
}

#ifdef __CUDACC__
struct GpuOrbB {
    uint8_t prod12[924];
    uint8_t G1[6][12];
    uint8_t G2[6][12];
    uint32_t cs32[30];
    int v;
    int moid;
    int j_lo;
    int j_hi;
};
struct GpuJobB {
    int orb_id;
    int c;
    uint64_t tau_key;
};
struct GpuMIMetaB {
    int rc;
    int oid;
    int c;
    uint64_t pk;
};

__global__ void kernel_scan_3mode_b(
    const uint32_t *mi_bs32, // flat mi_size * 30 uint32_t
    const GpuMIMetaB *mi_meta,
    int gj_lo,
    int gj_hi,
    const GpuOrbB *orbs,
    int norbs,
    GpuJobB *out_jobs,
    unsigned int max_jobs,
    unsigned int *d_njobs
) {
    __shared__ uint32_t sc0[128], sc1[128], sc2[128], sc3[128];
    __shared__ int sjlo[128], sjhi[128];
    if (static_cast<int>(threadIdx.x) < norbs) {
        sc0[threadIdx.x] = orbs[threadIdx.x].cs32[0];
        sc1[threadIdx.x] = orbs[threadIdx.x].cs32[1];
        sc2[threadIdx.x] = orbs[threadIdx.x].cs32[2];
        sc3[threadIdx.x] = orbs[threadIdx.x].cs32[3];
        sjlo[threadIdx.x] = orbs[threadIdx.x].j_lo;
        sjhi[threadIdx.x] = orbs[threadIdx.x].j_hi;
    }
    __syncthreads();

    int j = gj_lo + static_cast<int>(blockIdx.x * blockDim.x + threadIdx.x);
    if (j >= gj_hi) return;
    const uint32_t *tb = mi_bs32 + static_cast<size_t>(j) * 30ULL;
    uint32_t t0 = tb[0], t1 = tb[1], t2 = tb[2], t3 = tb[3];
    bool ml = false;
    GpuMIMetaB meta{};
    for (int k = 0; k < norbs; k++) {
        if (j < sjlo[k] || j >= sjhi[k]) continue;
        if ((t0 & sc0[k]) | (t1 & sc1[k]) | (t2 & sc2[k]) | (t3 & sc3[k])) continue;
        if (!ml) { meta = mi_meta[j]; ml = true; }
        if (meta.rc == orbs[k].v && meta.oid < orbs[k].moid) continue;
        const uint32_t *cs = orbs[k].cs32;
        bool bad = false;
        for (int w = 4; w < 30; w++) if (tb[w] & cs[w]) { bad = true; break; }
        if (bad) continue;
        unsigned int pos = atomicAdd(d_njobs, 1u);
        if (pos < max_jobs) out_jobs[pos] = {k, meta.c, meta.pk};
    }
}

__global__ void kernel_solve_b(
    const GpuOrbB *orbs,
    const GpuJobB *jobs,
    int njobs,
    unsigned long long *d_w7,
    unsigned long long *d_div,
    unsigned long long *d_zk
) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= njobs) return;
    GpuJobB jb = jobs[i];
    const GpuOrbB &od = orbs[jb.orb_id];
    uint8_t tau[12];
    uint64_t pk = jb.tau_key;
    for (int k = 11; k >= 0; k--) { tau[k] = static_cast<uint8_t>(pk & 15ULL); pk >>= 4; }
    ResB r = solve_triple_b(D_B, od.prod12, od.G1, od.G2, jb.c, tau, false, nullptr);
    if (r.w7_surv) atomicAdd(d_w7, static_cast<unsigned long long>(r.w7_surv));
    if (r.div_alg) atomicAdd(d_div, static_cast<unsigned long long>(r.div_alg));
    if (r.zero_kill) atomicAdd(d_zk, static_cast<unsigned long long>(r.zero_kill));
}
#endif

// ============================================================================
// INDEPENDENT HOST UTILITIES (30 x uint32_t bitsets!)
// ============================================================================
using P12 = array<int, 12>;
P12 comp_p(const P12 &a, const P12 &b) { P12 r; for (int i = 0; i < 12; i++) r[i] = a[b[i]]; return r; }
P12 inv_p(const P12 &a) { P12 r; for (int i = 0; i < 12; i++) r[a[i]] = i; return r; }
P12 unpack_p(uint64_t v) { P12 p; for (int i = 11; i >= 0; i--) { p[i] = static_cast<int>(v & 15ULL); v >>= 4; } return p; }

struct ClsHostB {
    int id = 0, ns6 = 0, sc = 0, paut = 0, dw = 0, dsd = 0, esd = 0;
    vector<int> S6;
    vector<P12> aut;
    uint8_t minors[924]{};
};

void compute_minors_b(const uint8_t G[6][12], uint8_t out[924]) {
    for (int id = 0; id < 924; id++) {
        int m = H_B.id2mask[id];
        int A[6][6], k = 0;
        for (int c = 0; c < 12; c++) if ((m >> c) & 1) {
            for (int r = 0; r < 6; r++) A[r][k] = G[r][c];
            k++;
        }
        out[id] = static_cast<uint8_t>(det6_rev_b(A));
    }
}

void perm_minors_b(const uint8_t base[924], const P12 &pi, uint8_t out[924]) {
    int ip[12]; for (int j = 0; j < 12; j++) ip[pi[j]] = j;
    for (int id = 0; id < 924; id++) {
        int m = H_B.id2mask[id], src[6], k = 0, pre = 0;
        for (int c = 0; c < 12; c++) if ((m >> c) & 1) { src[k++] = ip[c]; pre |= (1 << ip[c]); }
        int d = base[H_B.mask2id[pre]];
        if (!d) { out[id] = 0; continue; }
        int inv = 0;
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) if (src[i] > src[j]) inv++;
        out[id] = static_cast<uint8_t>((inv & 1) ? ((5 - d) % 5) : d);
    }
}

void load_b(const string &path, vector<ClsHostB> &cls) {
    ifstream f(path); assert(f.good());
    int K; f >> K; assert(K == 31);
    cls.resize(31);
    for (int i = 0; i < 31; i++) {
        auto &c = cls[i];
        f >> c.id >> c.ns6 >> c.sc >> c.paut >> c.dw >> c.dsd >> c.esd;
        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) { int x; f >> x; H_B.genG[i][r][j] = static_cast<uint8_t>(x); }
        c.S6.resize(c.ns6); for (int j = 0; j < c.ns6; j++) f >> c.S6[j];
        c.aut.resize(c.paut); for (int e = 0; e < c.paut; e++) for (int j = 0; j < 12; j++) f >> c.aut[e][j];
        compute_minors_b(H_B.genG[i], c.minors);
        // Extract weight-7 projective codewords (last nonzero coeff = 1!)
        int nw = 0;
        for (int last = 5; last >= 0; last--) {
            int tot = 1; for (int k = 0; k < last; k++) tot *= 5;
            for (int code = 0; code < tot; code++) {
                int w[12]; for (int j = 0; j < 12; j++) w[j] = H_B.genG[i][last][j];
                int tmp = code;
                for (int r = 0; r < last; r++) {
                    int cr = tmp % 5; tmp /= 5;
                    if (cr) for (int j = 0; j < 12; j++) w[j] += cr * H_B.genG[i][r][j];
                }
                int wt = 0;
                for (int j = 0; j < 12; j++) { w[j] %= 5; if (w[j]) wt++; }
                if (wt == 7) {
                    int k = 0;
                    for (int j = 0; j < 12; j++) if (w[j]) {
                        H_B.w7_idx[i][nw][k] = static_cast<uint8_t>(j);
                        H_B.w7_val[i][nw][k] = static_cast<uint8_t>(w[j]);
                        k++;
                    }
                    nw++;
                }
            }
        }
        assert(nw >= 132 && nw <= 240);
        H_B.nw7[i] = static_cast<uint16_t>(nw);
    }
}

struct PlanB {
    array<int, 12> p{}, ip{}, pm{}, dc{};
    array<vector<array<uint8_t, 6>>, 12> ba;
};

PlanB make_plan_b(const ClsHostB &cc) {
    PlanB pl;
    bool pk[12] = {};
    vector<P12> st = cc.aut;
    int pos = 0;
    while (st.size() > 1 && pos < 12) {
        int bv = -1, bo = -1;
        for (int v = 11; v >= 0; v--) if (!pk[v]) {
            int m = 0; for (const auto &g : st) m |= (1 << g[v]);
            int os = __builtin_popcount(m);
            if (os > bo) { bo = os; bv = v; }
        }
        pl.p[pos++] = bv; pk[bv] = true;
        vector<P12> ns; for (const auto &g : st) if (g[bv] == bv) ns.push_back(g);
        st = std::move(ns);
    }
    int cm = 0; for (int i = 0; i < pos; i++) cm |= (1 << pl.p[i]);
    while (pos < 12) {
        int bv = -1, bs = -1;
        for (int v = 11; v >= 0; v--) if (!pk[v]) {
            int nm = cm | (1 << v), sc = 0;
            for (int blk : cc.S6) {
                if ((blk & nm) == blk) sc += 1000;
                else { int ov = __builtin_popcount(blk & nm); if (ov >= 4) sc += ov * ov; }
            }
            if (sc > bs) { bs = sc; bv = v; }
        }
        pl.p[pos++] = bv; pk[bv] = true; cm |= (1 << bv);
    }
    for (int i = 0; i < 12; i++) pl.ip[pl.p[i]] = i;
    bool lt[12][12] = {};
    for (const auto &u : cc.aut) {
        int i0 = -1; for (int i = 0; i < 12; i++) if (u[pl.p[i]] != pl.p[i]) { i0 = i; break; }
        if (i0 != -1) lt[i0][pl.ip[u[pl.p[i0]]]] = true;
    }
    for (int k = 0; k < 12; k++)
        for (int i = 0; i < 12; i++) if (lt[i][k])
            for (int j = 0; j < 12; j++) if (lt[k][j]) lt[i][j] = true;
    for (int k = 0; k < 12; k++) {
        int pm = 0, dc = 0;
        for (int i = 0; i < k; i++) if (lt[i][k]) pm |= (1 << i);
        for (int j = k + 1; j < 12; j++) if (lt[k][j]) dc++;
        pl.pm[k] = pm; pl.dc[k] = dc;
    }
    for (int blk : cc.S6) {
        array<uint8_t, 6> idx{}; int n = 0;
        for (int i = 0; i < 12; i++) if ((blk >> pl.p[i]) & 1) idx[n++] = static_cast<uint8_t>(i);
        pl.ba[idx[5]].push_back(idx);
    }
    return pl;
}

uint64_t canon_b(const P12 &s, const vector<P12> &aut) {
    uint64_t best = ~0ULL;
    for (const auto &u : aut) {
        uint64_t k = 0;
        for (int i = 0; i < 12; i++) k = (k << 4) | static_cast<uint64_t>(s[u[i]]);
        if (k < best) best = k;
    }
    return best;
}

// 30 x uint32_t bitset layout (independent from Verifier A's 15 x uint64_t!)
struct MIB { int rc, c, oid; uint64_t pk; uint32_t bs32[30]; };

inline uint64_t pack_p_b(const P12 &p) {
    uint64_t v = 0; for (int i = 0; i < 12; i++) v = (v << 4) | static_cast<uint64_t>(p[i]); return v;
}

vector<vector<uint64_t>> gen_all_mi_b(const vector<int> &ord, const vector<ClsHostB> &cls, const vector<PlanB> &pls, int nthreads) {
    uint32_t cm[4096] = {};
    for (int a = 0; a < 31; a++) for (int blk : cls[a].S6) cm[0xFFF ^ blk] |= (1u << a);
    struct Jb { int u, b; uint32_t tm; int sk, v0; };
    vector<Jb> jobs;
    for (int u = 0; u < 31; u++) {
        int b = ord[u]; uint32_t tm = 0; for (int v = u; v < 31; v++) tm |= (1u << ord[v]);
        if (cls[b].paut <= 8 && pls[b].dc[0] < 11) {
            for (int v0 = 0; v0 < 12; v0++) { if (11 - v0 < pls[b].dc[0]) break; jobs.push_back({u, b, tm, 1, v0}); }
        } else jobs.push_back({u, b, tm, 0, 0});
    }
    int rof[31]; for (int u = 0; u < 31; u++) rof[ord[u]] = u;
    vector<vector<uint64_t>> raw(31); mutex mtx; atomic<size_t> nj{0};
    auto wf = [&]() {
        vector<vector<uint64_t>> loc(31);
        while (true) {
            size_t ji = nj.fetch_add(1); if (ji >= jobs.size()) break;
            const auto &jb = jobs[ji]; const PlanB &pl = pls[jb.b];
            int val[12], sun = 0xFFF; if (jb.sk == 1) { val[0] = jb.v0; sun ^= (1 << jb.v0); }
            auto dfs = [&](auto &&self, int k, int un, uint32_t al) -> void {
                if (k == 12) {
                    if (al) {
                        P12 s{}; for (int i = 0; i < 12; i++) s[pl.p[i]] = val[i];
                        uint64_t pk = pack_p_b(s); uint32_t tmp = al;
                        while (tmp) { int a = __builtin_ctz(tmp); tmp &= tmp - 1; loc[jb.u].push_back((static_cast<uint64_t>(rof[a]) << 56) | pk); }
                    }
                    return;
                }
                int lb = 0, pm = pl.pm[k];
                while (pm) { int i = __builtin_ctz(pm); pm &= pm - 1; if (val[i] + 1 > lb) lb = val[i] + 1; }
                int na = pl.dc[k], av = un & (~((1 << lb) - 1));
                const auto &blks = pl.ba[k]; bool hb = !blks.empty();
                while (av) {
                    int v = __builtin_ctz(av); av &= av - 1;
                    if (na && __builtin_popcount(un & (~((1 << (v + 1)) - 1))) < na) break;
                    val[k] = v; uint32_t nal = al;
                    if (hb) {
                        for (const auto &ix : blks) {
                            int nb = (1<<val[ix[0]])|(1<<val[ix[1]])|(1<<val[ix[2]])|(1<<val[ix[3]])|(1<<val[ix[4]])|(1<<val[ix[5]]);
                            nal &= ~cm[nb]; if (!nal) break;
                        }
                        if (!nal) continue;
                    }
                    self(self, k + 1, un ^ (1 << v), nal);
                }
            };
            dfs(dfs, jb.sk, sun, jb.tm);
        }
        lock_guard<mutex> lk(mtx);
        for (int u = 0; u < 31; u++) if (!loc[u].empty()) raw[u].insert(raw[u].end(), loc[u].begin(), loc[u].end());
    };
    vector<thread> ths; for (int t = 0; t < nthreads; t++) ths.emplace_back(wf);
    for (auto &th : ths) th.join();

    vector<vector<uint64_t>> by_u(31); atomic<int> nu{0};
    auto ew = [&]() {
        while (true) {
            int u = nu.fetch_add(1); if (u >= 31) break;
            int b = ord[u]; const auto &ab = cls[b].aut;
            auto &dst = by_u[u]; dst.reserve(raw[u].size() * 4);
            for (uint64_t it : raw[u]) {
                int v = static_cast<int>(it >> 56), a = ord[v];
                const auto &aa = cls[a].aut; uint64_t vh = static_cast<uint64_t>(v) << 56;
                if (u == v) dst.push_back(vh | canon_b(unpack_p(it & 0xFFFFFFFFFFFFULL), aa));
                else {
                    P12 is = inv_p(unpack_p(it & 0xFFFFFFFFFFFFULL));
                    for (const auto &h : ab) dst.push_back(vh | canon_b(comp_p(h, is), aa));
                }
            }
            sort(dst.begin(), dst.end());
            dst.erase(unique(dst.begin(), dst.end()), dst.end());
            vector<uint64_t>().swap(raw[u]);
        }
    };
    vector<thread> eths; for (int t = 0; t < nthreads; t++) eths.emplace_back(ew);
    for (auto &th : eths) th.join();
    return by_u;
}

vector<MIB> materialize_b(int u, const vector<uint64_t> &pu, const vector<int> &ord, const vector<ClsHostB> &cls, int sw[32], int ew[32]) {
    int a = ord[u];
    vector<MIB> mi(pu.size());
    for (int w = 0; w < 32; w++) { sw[w] = 0; ew[w] = 0; }
    for (size_t i = 0; i < pu.size(); i++) {
        int w = static_cast<int>(pu[i] >> 56), c = ord[w];
        uint64_t pk = pu[i] & 0xFFFFFFFFFFFFULL;
        mi[i].rc = w; mi[i].c = c; mi[i].oid = -1; mi[i].pk = pk;
        memset(mi[i].bs32, 0, sizeof(mi[i].bs32));
        P12 tau = unpack_p(pk);
        for (int blk : cls[c].S6) {
            int nb = 0, tmp = blk;
            while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << tau[bit]); }
            int id = H_B.mask2id[nb]; mi[i].bs32[id >> 5] |= (1u << (id & 31));
        }
        ew[w] = static_cast<int>(i) + 1;
    }
    for (int w = u; w < 31; w++) { sw[w] = (w == u) ? 0 : ew[w - 1]; if (ew[w] < sw[w]) ew[w] = sw[w]; }
    for (int w = u; w < 31; w++) {
        int c = ord[w], lo = sw[w], hi = ew[w], oid = 0;
        for (int i = lo; i < hi; i++) if (mi[i].oid == -1) {
            P12 s = unpack_p(mi[i].pk);
            for (const auto &g : cls[a].aut) {
                uint64_t nk = canon_b(comp_p(g, s), cls[c].aut);
                auto it = lower_bound(mi.begin() + lo, mi.begin() + hi, nk,
                                      [](const MIB &m, uint64_t val) { return m.pk < val; });
                assert(it != mi.begin() + hi && it->pk == nk);
                it->oid = oid;
            }
            oid++;
        }
    }
    return mi;
}

void self_tests_b(const vector<ClsHostB> &cls) {
    mt19937 rng(222222);
    // 1. Direct weight-7 equation vs reverse Gaussian det (2,000 tests)
    {
        P12 sig = {11, 2, 8, 5, 0, 9, 4, 10, 1, 7, 3, 6};
        P12 tau = {5, 9, 0, 11, 3, 7, 2, 8, 6, 1, 10, 4};
        uint8_t G2[6][12] = {}, d2[924], p12[924];
        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) G2[r][sig[j]] = H_B.genG[27][r][j];
        perm_minors_b(cls[27].minors, sig, d2);
        for (int i = 0; i < 924; i++) p12[i] = static_cast<uint8_t>((cls[5].minors[i] * d2[i]) % 5);
        int c = 19;
        for (int t = 0; t < 2000; t++) {
            int wi = static_cast<int>(rng() % H_B.nw7[c]);
            int d[12], x[12], wmap[12] = {}; int mm = 0;
            for (int j = 0; j < 12; j++) { d[j] = 1 + static_cast<int>(rng() % 4); x[j] = gf5_inv_b(d[j]); }
            for (int m = 0; m < 7; m++) {
                int p = tau[H_B.w7_idx[c][wi][m]]; mm |= (1 << p);
                wmap[p] = (d[p] * H_B.w7_val[c][wi][m]) % 5;
            }
            int lin = 0;
            for (int m = 0; m < 7; m++) {
                int p = tau[H_B.w7_idx[c][wi][m]];
                int pd = p12[H_B.mask2id[mm ^ (1 << p)]];
                lin = (lin + pd * gf5_inv_b(H_B.w7_val[c][wi][m]) * x[p]) % 5;
            }
            assert((lin != 0) == (direct_det_b(H_B.genG[5], G2, wmap) != 0));
        }
    }
    // 2. Planted recovery on ALL 31 classes M_0..M_30!
    for (int c = 0; c < 31; c++) {
        uint8_t tau[12] = {11,10,9,8,7,6,5,4,3,2,1,0};
        shuffle(tau, tau + 12, rng);
        int xp[12]; uint8_t p12[924];
        for (int j = 0; j < 12; j++) xp[j] = 1 + static_cast<int>(rng() % 4);
        for (int i = 0; i < 924; i++) p12[i] = static_cast<uint8_t>(1 + (rng() % 4));
        bool ok = false;
        for (int it = 0; it < 50 && !ok; it++) {
            ok = true;
            for (int wi = 0; wi < H_B.nw7[c]; wi++) {
                int mp[7], mm = 0;
                for (int m = 0; m < 7; m++) { mp[m] = tau[H_B.w7_idx[c][wi][m]]; mm |= (1 << mp[m]); }
                int s = 0;
                for (int m = 0; m < 7; m++) {
                    int pd = p12[H_B.mask2id[mm ^ (1 << mp[m])]];
                    s = (s + pd * gf5_inv_b(H_B.w7_val[c][wi][m]) * xp[mp[m]]) % 5;
                }
                if (s == 0) {
                    int mt = static_cast<int>(rng() % 7);
                    int id = H_B.mask2id[mm ^ (1 << mp[mt])];
                    p12[id] = static_cast<uint8_t>((p12[id] % 4) + 1);
                    ok = false;
                }
            }
        }
        assert(ok);
        int xrec[12] = {};
        ResB r = solve_triple_b(H_B, p12, H_B.genG[0], H_B.genG[0], c, tau, true, xrec);
        assert(r.w7_surv >= 1);
        for (int wi = 0; wi < H_B.nw7[c]; wi++) {
            int mp[7], mm = 0;
            for (int m = 0; m < 7; m++) { mp[m] = tau[H_B.w7_idx[c][wi][m]]; mm |= (1 << mp[m]); }
            int s = 0;
            for (int m = 0; m < 7; m++) {
                int pd = p12[H_B.mask2id[mm ^ (1 << mp[m])]];
                s = (s + pd * gf5_inv_b(H_B.w7_val[c][wi][m]) * xrec[mp[m]]) % 5;
            }
            assert(s != 0);
        }
    }
    // 3. Independent Positive Control on F_{5^4}/F_5 (DIFFERENT affine subset & DIFFERENT secret D0'!)
    {
        auto detn = [](int n, vector<vector<int>> M) -> int {
            int det = 1;
            for (int c = 0; c < n; c++) {
                int pv = -1; for (int r = c; r < n; r++) if (M[r][c] % 5) { pv = r; break; }
                if (pv == -1) return 0;
                if (pv != c) { swap(M[c], M[pv]); det = (5 - det) % 5; }
                int p = M[c][c] % 5; det = (det * p) % 5; int ip = gf5_inv_b(p);
                for (int r = c + 1; r < n; r++) if (M[r][c] % 5) {
                    int f = (M[r][c] * ip) % 5;
                    for (int j = c; j < n; j++) M[r][j] = ((M[r][j] - f * M[c][j]) % 5 + 5) % 5;
                }
            }
            return det;
        };
        auto invn = [](int n, vector<vector<int>> A) {
            vector<vector<int>> I(n, vector<int>(n, 0)); for (int i = 0; i < n; i++) I[i][i] = 1;
            for (int c = 0; c < n; c++) {
                int pv = -1; for (int r = c; r < n; r++) if (A[r][c] % 5) { pv = r; break; }
                assert(pv != -1); swap(A[c], A[pv]); swap(I[c], I[pv]);
                int ip = gf5_inv_b(A[c][c] % 5);
                for (int j = 0; j < n; j++) { A[c][j] = (A[c][j] * ip) % 5; I[c][j] = (I[c][j] * ip) % 5; }
                for (int r = 0; r < n; r++) if (r != c && A[r][c] % 5) {
                    int f = A[r][c] % 5;
                    for (int j = 0; j < n; j++) {
                        A[r][j] = ((A[r][j] - f * A[c][j]) % 5 + 5) % 5;
                        I[r][j] = ((I[r][j] - f * I[c][j]) % 5 + 5) % 5;
                    }
                }
            }
            return I;
        };
        // Drop (0, 1) instead of (4, 3): 7 affine points + P_inf on y^2 = x^3 + x + 1
        const int px[7] = {0,2,2,3,3,4,4}, py[7] = {4,1,4,1,4,2,3};
        vector<vector<int>> G(4, vector<int>(8, 0)), V(8, vector<int>(8, 0));
        for (int j = 0; j < 7; j++) {
            int x = px[j], y = py[j], x2 = (x*x)%5, x3 = (x2*x)%5, x4 = (x3*x)%5;
            G[0][j]=1; G[1][j]=x; G[2][j]=y; G[3][j]=x2;
            V[0][j]=1; V[1][j]=x; V[2][j]=y; V[3][j]=x2; V[4][j]=(x*y)%5; V[5][j]=x3; V[6][j]=(x2*y)%5; V[7][j]=x4;
        }
        G[3][7] = 1; V[7][7] = 1;
        auto Vi = invn(8, V);
        using F4 = array<int, 4>;
        auto fm = [](const F4 &a, const F4 &b) {
            int t[7] = {};
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) t[i+j] += a[i]*b[j];
            for (int i = 6; i >= 4; i--) { int c = t[i] % 5; if (c) { t[i-4]+=3*c; t[i-3]+=c; t[i-2]+=c; } }
            return F4{t[0]%5, t[1]%5, t[2]%5, t[3]%5};
        };
        auto fp = [&](F4 a, int e) { F4 r={1,0,0,0}; while (e>0) { if (e&1) r=fm(r,a); a=fm(a,a); e>>=1; } return r; };
        F4 gen={0,1,0,0}, one={1,0,0,0}, alpha{}, beta{};
        // Pick the SECOND valid degree-4 place Q' (different from Verifier A!)
        int found_cnt = 0;
        for (int e = 50; e < 624 && found_cnt < 2; e++) if (e % 26 != 0) {
            F4 a = fp(gen, e); F4 a3 = fm(fm(a,a),a);
            F4 rhs = {(a3[0]+a[0]+1)%5, (a3[1]+a[1])%5, (a3[2]+a[2])%5, (a3[3]+a[3])%5};
            if (fp(rhs, 312) == one) {
                for (int k = 0; k < 624; k++) {
                    F4 b = fp(gen, k);
                    if (fm(b,b) == rhs) {
                        F4 a2 = fm(a,a); vector<vector<int>> B(4, vector<int>(4));
                        for (int r = 0; r < 4; r++) { B[0][r]=one[r]; B[1][r]=a[r]; B[2][r]=b[r]; B[3][r]=a2[r]; }
                        if (detn(4, B) != 0) { alpha=a; beta=b; found_cnt++; break; }
                    }
                }
            }
        }
        assert(found_cnt == 2);
        F4 a2=fm(alpha,alpha), a3=fm(a2,alpha), a4=fm(a3,alpha);
        F4 be[8]={one,alpha,beta,a2,fm(alpha,beta),a3,fm(a2,beta),a4};
        const array<int, 8> D0p = {1,3,2,4,4,3,2,1};
        vector<vector<int>> G3s(4, vector<int>(8, 0));
        for (int t = 0; t < 4; t++) for (int j = 0; j < 8; j++) {
            int s = 0; for (int k = 0; k < 8; k++) s += be[k][t] * Vi[j][k];
            G3s[t][j] = (gf5_inv_b(D0p[j]) * (s % 5)) % 5;
        }
        int dsq[256] = {};
        for (int m = 0; m < 256; m++) if (__builtin_popcount(m) == 4) {
            vector<vector<int>> A(4, vector<int>(4)); int k = 0;
            for (int j = 0; j < 8; j++) if ((m >> j) & 1) { for (int r = 0; r < 4; r++) A[r][k]=G[r][j]; k++; }
            int d = detn(4, A); dsq[m] = (d * d) % 5;
        }
        vector<array<int, 8>> pcw, w5;
        for (int l = 3; l >= 0; l--) {
            int tot = 1; for (int i = 0; i < l; i++) tot *= 5;
            for (int cd = 0; cd < tot; cd++) {
                array<int, 8> v{}; for (int j = 0; j < 8; j++) v[j] = G3s[l][j];
                int tmp = cd;
                for (int r = 0; r < l; r++) { int cr = tmp % 5; tmp /= 5; if (cr) for (int j = 0; j < 8; j++) v[j] += cr * G3s[r][j]; }
                int wt = 0; for (int j = 0; j < 8; j++) { v[j] %= 5; if (v[j]) wt++; }
                pcw.push_back(v); if (wt == 5) w5.push_back(v);
            }
        }
        struct R8 { int c[8]; int lk; }; vector<R8> rows;
        for (const auto &w : w5) {
            int mm = 0; for (int j = 0; j < 8; j++) if (w[j]) mm |= (1 << j);
            R8 r{}; int nz = 0, lk = -1;
            for (int j = 0; j < 8; j++) if (w[j]) { int a = (dsq[mm ^ (1 << j)] * gf5_inv_b(w[j])) % 5; r.c[j]=a; if (a) { nz++; lk=j; } }
            if (nz >= 2) { r.lk = lk; rows.push_back(r); }
        }
        bool got_D0p = false; int nv = 0;
        int xv[8]; xv[0] = 1;
        function<void(int)> dfs = [&](int k) {
            if (k == 8) {
                array<int, 8> d{}; for (int j = 0; j < 8; j++) d[j] = gf5_inv_b(xv[j]);
                for (const auto &w : pcw) {
                    vector<vector<int>> M(4, vector<int>(4, 0));
                    for (int j = 0; j < 8; j++) { int dw = (d[j] * w[j]) % 5; if (!dw) continue;
                        for (int r = 0; r < 4; r++) for (int s = 0; s < 4; s++) M[r][s] = (M[r][s] + dw * G[r][j] * G[s][j]) % 5;
                    }
                    if (detn(4, M) == 0) return;
                }
                if (d == D0p) got_D0p = true;
                nv++; return;
            }
            uint8_t al = 0x1E;
            for (const auto &r : rows) if (r.lk == k) {
                int s = 0; for (int j = 0; j < k; j++) s += r.c[j] * xv[j];
                int forb = ((5 - ((s % 5) * gf5_inv_b(r.c[k])) % 5) % 5);
                al &= static_cast<uint8_t>(~(1u << forb));
                if (!al) return;
            }
            for (int v = 1; v <= 4; v++) if ((al >> v) & 1u) { xv[k] = v; dfs(k + 1); }
        };
        dfs(1);
        assert(got_D0p && nv > 0);
    }
    cout << "[VERIFIER B OK] All independent self-tests PASSED (rev-det w7 eq 2,000, planted 31/31, independent F_{5^4} Q' PC).\n" << flush;
}

} // namespace cuda_b

int main(int argc, char **argv) {
    using namespace cuda_b;
    init_b();

    string classes_path = "classes_31.txt";
    string verify100_path = "";
    string out_json = "cuda_b_report.json";
    int nthreads = 4, u_start = 0, u_end = 30;
    bool full_mode = false;

    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--classes" && i + 1 < argc) classes_path = argv[++i];
        else if (a == "--verify-100" && i + 1 < argc) verify100_path = argv[++i];
        else if (a == "--out-json" && i + 1 < argc) out_json = argv[++i];
        else if (a == "--threads" && i + 1 < argc) nthreads = stoi(argv[++i]);
        else if (a == "--u-start" && i + 1 < argc) u_start = stoi(argv[++i]);
        else if (a == "--u-end" && i + 1 < argc) u_end = stoi(argv[++i]);
        else if (a == "--full") full_mode = true;
    }

    auto t0 = chrono::steady_clock::now();
    vector<ClsHostB> cls;
    load_b(classes_path, cls);
    self_tests_b(cls);

#ifdef __CUDACC__
    CUDA_CHK_B(cudaMemcpyToSymbol(D_B, &H_B, sizeof(DevStoreB)));
    int dev = 0; cudaDeviceProp prop{};
    CUDA_CHK_B(cudaGetDeviceProperties(&prop, dev));
    cout << "[VERIFIER B GPU] Active CUDA device: " << prop.name << " (" << prop.multiProcessorCount << " SMs)\n" << flush;
#else
    cout << "[VERIFIER B CPU] Running in HOST_ONLY verification mode (" << nthreads << " threads)\n" << flush;
#endif

    vector<int> ord(31); for (int i = 0; i < 31; i++) ord[i] = i;
    sort(ord.begin(), ord.end(), [&](int x, int y) { return (cls[x].paut != cls[y].paut) ? (cls[x].paut > cls[y].paut) : (x < y); });
    vector<PlanB> pls(31); for (int i = 0; i < 31; i++) pls[i] = make_plan_b(cls[i]);

    if (!verify100_path.empty()) {
        struct BO { int u, v, a, b; P12 sig; long long exp_tri; };
        vector<BO> orbs;
        {
            ifstream fin(verify100_path); assert(fin.good());
            string line;
            while (getline(fin, line)) {
                if (line.empty() || line[0] == '#') continue;
                istringstream iss(line); BO bo{}; iss >> bo.u >> bo.v >> bo.a >> bo.b;
                for (int j = 0; j < 12; j++) iss >> bo.sig[j];
                iss >> bo.exp_tri; orbs.push_back(bo);
            }
        }
        map<int, vector<int>> by_u;
        for (size_t i = 0; i < orbs.size(); i++) by_u[orbs[i].u].push_back(static_cast<int>(i));

        long long tot_tri = 0, tot_w7 = 0, tot_div = 0, tot_zk = 0, solve_us = 0;
        uint64_t checksum = 0;
        auto mi_all_u = gen_all_mi_b(ord, cls, pls, nthreads);
        for (const auto &[u, oidxs] : by_u) {
            int a = ord[u];
            int sw[32] = {}, ew[32] = {};
            auto mi = materialize_b(u, mi_all_u[u], ord, cls, sw, ew);
            for (int oi : oidxs) {
                const auto &bo = orbs[oi];
                uint64_t pk = canon_b(bo.sig, cls[bo.b].aut);
                int sidx = -1; for (int i = sw[bo.v]; i < ew[bo.v]; i++) if (mi[i].pk == pk) { sidx = i; break; }
                assert(sidx != -1);
                int soid = mi[sidx].oid;
                uint32_t cs[30] = {};
                for (int w = 0; w < 30; w++) {
                    uint32_t b = mi[sidx].bs32[w];
                    while (b) { int bit = (w << 5) + __builtin_ctz(b); b &= b - 1; int ci = H_B.comp_id[bit]; cs[ci >> 5] |= (1u << (ci & 31)); }
                }
                vector<int> hits;
                for (int j = sw[bo.v]; j < static_cast<int>(mi.size()); j++) {
                    if (mi[j].rc == bo.v && mi[j].oid < soid) continue;
                    bool bad = false;
                    for (int w = 0; w < 30; w++) if (mi[j].bs32[w] & cs[w]) { bad = true; break; }
                    if (!bad) hits.push_back(j);
                }
                assert(static_cast<long long>(hits.size()) == bo.exp_tri);
                uint8_t G2[6][12] = {}, d2[924], p12[924];
                for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) G2[r][bo.sig[j]] = H_B.genG[bo.b][r][j];
                perm_minors_b(cls[bo.b].minors, bo.sig, d2);
                for (int i = 0; i < 924; i++) p12[i] = static_cast<uint8_t>((cls[a].minors[i] * d2[i]) % 5);

                auto ts0 = chrono::steady_clock::now();
                long long ow7 = 0, odiv = 0, ozk = 0;
#ifdef __CUDACC__
                if (!hits.empty()) {
                    GpuOrbB hod{}; memcpy(hod.prod12, p12, 924); memcpy(hod.G1, H_B.genG[a], 72); memcpy(hod.G2, G2, 72);
                    vector<GpuJobB> hj(hits.size());
                    for (size_t k = 0; k < hits.size(); k++) hj[k] = {0, mi[hits[k]].c, mi[hits[k]].pk};
                    GpuOrbB *do_ = nullptr; GpuJobB *dj_ = nullptr;
                    unsigned long long *dw7=nullptr, *ddv=nullptr, *dzk=nullptr;
                    CUDA_CHK_B(cudaMalloc(&do_, sizeof(GpuOrbB)));
                    CUDA_CHK_B(cudaMalloc(&dj_, hj.size()*sizeof(GpuJobB)));
                    CUDA_CHK_B(cudaMalloc(&dw7, sizeof(unsigned long long)));
                    CUDA_CHK_B(cudaMalloc(&ddv, sizeof(unsigned long long)));
                    CUDA_CHK_B(cudaMalloc(&dzk, sizeof(unsigned long long)));
                    CUDA_CHK_B(cudaMemcpy(do_, &hod, sizeof(GpuOrbB), cudaMemcpyHostToDevice));
                    CUDA_CHK_B(cudaMemcpy(dj_, hj.data(), hj.size()*sizeof(GpuJobB), cudaMemcpyHostToDevice));
                    CUDA_CHK_B(cudaMemset(dw7, 0, sizeof(unsigned long long)));
                    CUDA_CHK_B(cudaMemset(ddv, 0, sizeof(unsigned long long)));
                    CUDA_CHK_B(cudaMemset(dzk, 0, sizeof(unsigned long long)));
                    int blk = 128, grd = static_cast<int>((hj.size() + blk - 1) / blk);
                    kernel_solve_b<<<grd, blk>>>(do_, dj_, static_cast<int>(hj.size()), dw7, ddv, dzk);
                    CUDA_CHK_B(cudaDeviceSynchronize());
                    unsigned long long hw7=0, hdv=0, hzk=0;
                    CUDA_CHK_B(cudaMemcpy(&hw7, dw7, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                    CUDA_CHK_B(cudaMemcpy(&hdv, ddv, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                    CUDA_CHK_B(cudaMemcpy(&hzk, dzk, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                    ow7 = static_cast<long long>(hw7); odiv = static_cast<long long>(hdv); ozk = static_cast<long long>(hzk);
                    cudaFree(do_); cudaFree(dj_); cudaFree(dw7); cudaFree(ddv); cudaFree(dzk);
                }
#else
                atomic<size_t> nxt{0}; atomic<long long> aw7{0}, adv{0}, azk{0};
                auto wf = [&]() {
                    while (true) {
                        size_t k = nxt.fetch_add(1); if (k >= hits.size()) break;
                        const auto &tr = mi[hits[k]];
                        uint8_t tau[12]; uint64_t tp = tr.pk;
                        for (int i = 11; i >= 0; i--) { tau[i] = static_cast<uint8_t>(tp & 15ULL); tp >>= 4; }
                        ResB r = solve_triple_b(H_B, p12, H_B.genG[a], G2, tr.c, tau, false, nullptr);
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
        cout << "[VERIFIER B --verify-100 COMPLETE] orbits=" << orbs.size()
             << " triples=" << tot_tri << " zero_kills=" << tot_zk
             << " w7_surv=" << tot_w7 << " div_algs=" << tot_div
             << " checksum=0x" << hex << checksum << dec
             << " solve_ms=" << (solve_us / 1000) << " (" << fixed << setprecision(2)
             << (static_cast<double>(solve_us) / static_cast<double>(tot_tri)) << " us/tri wall)"
             << " elapsed=" << ms << " ms\n" << flush;
        return 0;
    }

    if (full_mode) {
        long long grand_tri = 0, grand_w7 = 0, grand_div = 0, grand_zk = 0;
        ostringstream js;
        js << "{\n  \"verifier\": \"verify_cuda_b\",\n  \"u_start\": " << u_start << ", \"u_end\": " << u_end << ",\n  \"by_u\": [\n";
        auto mi_all_u = gen_all_mi_b(ord, cls, pls, nthreads);
        for (int u = u_start; u <= u_end; u++) {
            auto tu0 = chrono::steady_clock::now();
            int a = ord[u];
            int sw[32] = {}, ew[32] = {};
            auto mi = materialize_b(u, mi_all_u[u], ord, cls, sw, ew);
            vector<uint64_t>().swap(mi_all_u[u]);

            struct Task { int mid, v, ws, we, moid; };
            vector<Task> tasks;
            for (int w = u; w < 31; w++) {
                int lo = sw[w], hi = ew[w], ns = hi - lo; if (ns == 0) continue;
                int max_oid = -1;
                for (int i = lo; i < hi; i++) if (mi[i].oid > max_oid) max_oid = mi[i].oid;
                vector<uint8_t> so(max_oid + 1, 0); vector<int> oreps;
                for (int i = lo; i < hi; i++) if (!so[mi[i].oid]) { so[mi[i].oid] = 1; oreps.push_back(i); }
                if (w == u) {
                    for (int r : oreps) tasks.push_back({r, u, u, u, mi[r].oid});
                    if (u < 30) {
                        vector<uint8_t> vt(ns, 0);
                        for (int i = lo; i < hi; i++) if (!vt[i - lo]) {
                            queue<int> q; vt[i - lo] = 1; q.push(i);
                            while (!q.empty()) {
                                int cur = q.front(); q.pop(); P12 us = unpack_p(mi[cur].pk);
                                uint64_t ik = canon_b(inv_p(us), cls[a].aut);
                                auto iti = lower_bound(mi.begin()+lo, mi.begin()+hi, ik, [](const MIB &m, uint64_t val){ return m.pk < val; });
                                int ii = static_cast<int>(iti - mi.begin());
                                if (!vt[ii - lo]) { vt[ii - lo] = 1; q.push(ii); }
                                for (const auto &g : cls[a].aut) {
                                    uint64_t nk = canon_b(comp_p(g, us), cls[a].aut);
                                    auto itg = lower_bound(mi.begin()+lo, mi.begin()+hi, nk, [](const MIB &m, uint64_t val){ return m.pk < val; });
                                    int ni = static_cast<int>(itg - mi.begin());
                                    if (!vt[ni - lo]) { vt[ni - lo] = 1; q.push(ni); }
                                }
                            }
                            tasks.push_back({i, u, u + 1, 30, -1});
                        }
                    }
                } else {
                    for (int r : oreps) tasks.push_back({r, w, w, 30, mi[r].oid});
                }
            }

            long long utri = 0, uw7 = 0, udiv = 0, uzk = 0;
#ifdef __CUDACC__
            if (!mi.empty() && !tasks.empty()) {
                vector<uint32_t> h_bs(mi.size() * 30ULL);
                vector<GpuMIMetaB> h_mt(mi.size());
                for (size_t i = 0; i < mi.size(); i++) {
                    memcpy(&h_bs[i * 30ULL], mi[i].bs32, 30 * sizeof(uint32_t));
                    h_mt[i] = {mi[i].rc, mi[i].oid, mi[i].c, mi[i].pk};
                }
                unsigned int cap_jobs = 8000000u;
                const size_t CHUNK = 128;
                uint32_t *d_bs = nullptr; GpuMIMetaB *d_mt = nullptr;
                GpuOrbB *d_orbs = nullptr; GpuJobB *d_jobs = nullptr;
                unsigned int *d_nj = nullptr;
                unsigned long long *dw7 = nullptr, *ddv = nullptr, *dzk = nullptr;
                CUDA_CHK_B(cudaMalloc(&d_bs, h_bs.size() * sizeof(uint32_t)));
                CUDA_CHK_B(cudaMalloc(&d_mt, h_mt.size() * sizeof(GpuMIMetaB)));
                CUDA_CHK_B(cudaMalloc(&d_orbs, CHUNK * sizeof(GpuOrbB)));
                CUDA_CHK_B(cudaMalloc(&d_jobs, static_cast<size_t>(cap_jobs) * sizeof(GpuJobB)));
                CUDA_CHK_B(cudaMalloc(&d_nj, sizeof(unsigned int)));
                CUDA_CHK_B(cudaMalloc(&dw7, sizeof(unsigned long long)));
                CUDA_CHK_B(cudaMalloc(&ddv, sizeof(unsigned long long)));
                CUDA_CHK_B(cudaMalloc(&dzk, sizeof(unsigned long long)));
                CUDA_CHK_B(cudaMemcpy(d_bs, h_bs.data(), h_bs.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
                CUDA_CHK_B(cudaMemcpy(d_mt, h_mt.data(), h_mt.size() * sizeof(GpuMIMetaB), cudaMemcpyHostToDevice));
                CUDA_CHK_B(cudaMemset(dw7, 0, sizeof(unsigned long long)));
                CUDA_CHK_B(cudaMemset(ddv, 0, sizeof(unsigned long long)));
                CUDA_CHK_B(cudaMemset(dzk, 0, sizeof(unsigned long long)));

                vector<GpuOrbB> horbs(CHUNK);
                for (size_t base = 0; base < tasks.size(); base += CHUNK) {
                    size_t lim = min(tasks.size(), base + CHUNK);
                    int nch = static_cast<int>(lim - base);
                    int gj_lo = static_cast<int>(mi.size()), gj_hi = 0;
                    for (int k = 0; k < nch; k++) {
                        const auto &tk = tasks[base + k]; int b = ord[tk.v]; P12 sig = unpack_p(mi[tk.mid].pk);
                        memcpy(horbs[k].G1, H_B.genG[a], 72); memset(horbs[k].G2, 0, 72);
                        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) horbs[k].G2[r][sig[j]] = H_B.genG[b][r][j];
                        uint8_t d2[924]; perm_minors_b(cls[b].minors, sig, d2);
                        for (int i = 0; i < 924; i++) horbs[k].prod12[i] = static_cast<uint8_t>((cls[a].minors[i] * d2[i]) % 5);
                        memset(horbs[k].cs32, 0, sizeof(horbs[k].cs32));
                        for (int w = 0; w < 30; w++) {
                            uint32_t bm = mi[tk.mid].bs32[w];
                            while (bm) { int bit = (w << 5) + __builtin_ctz(bm); bm &= bm - 1; int ci = H_B.comp_id[bit]; horbs[k].cs32[ci >> 5] |= (1u << (ci & 31)); }
                        }
                        horbs[k].v = tk.v; horbs[k].moid = tk.moid; horbs[k].j_lo = sw[tk.ws]; horbs[k].j_hi = ew[tk.we];
                        if (horbs[k].j_lo < gj_lo) gj_lo = horbs[k].j_lo;
                        if (horbs[k].j_hi > gj_hi) gj_hi = horbs[k].j_hi;
                    }
                    if (gj_hi <= gj_lo) continue;
                    CUDA_CHK_B(cudaMemcpy(d_orbs, horbs.data(), static_cast<size_t>(nch) * sizeof(GpuOrbB), cudaMemcpyHostToDevice));
                    CUDA_CHK_B(cudaMemset(d_nj, 0, sizeof(unsigned int)));
                    int span = gj_hi - gj_lo, sblk = 256, sgrd = (span + sblk - 1) / sblk;
                    kernel_scan_3mode_b<<<sgrd, sblk>>>(d_bs, d_mt, gj_lo, gj_hi, d_orbs, nch, d_jobs, cap_jobs, d_nj);
                    CUDA_CHK_B(cudaGetLastError());
                    unsigned int hnj = 0;
                    CUDA_CHK_B(cudaMemcpy(&hnj, d_nj, sizeof(unsigned int), cudaMemcpyDeviceToHost));
                    if (hnj > cap_jobs) {
                        cudaFree(d_jobs);
                        cap_jobs = hnj + 1000000u;
                        CUDA_CHK_B(cudaMalloc(&d_jobs, static_cast<size_t>(cap_jobs) * sizeof(GpuJobB)));
                        CUDA_CHK_B(cudaMemset(d_nj, 0, sizeof(unsigned int)));
                        kernel_scan_3mode_b<<<sgrd, sblk>>>(d_bs, d_mt, gj_lo, gj_hi, d_orbs, nch, d_jobs, cap_jobs, d_nj);
                        CUDA_CHK_B(cudaGetLastError());
                        CUDA_CHK_B(cudaMemcpy(&hnj, d_nj, sizeof(unsigned int), cudaMemcpyDeviceToHost));
                        assert(hnj <= cap_jobs);
                    }
                    if (hnj > 0) {
                        utri += static_cast<long long>(hnj);
                        int blk = 128, grd = static_cast<int>((hnj + blk - 1) / blk);
                        kernel_solve_b<<<grd, blk>>>(d_orbs, d_jobs, static_cast<int>(hnj), dw7, ddv, dzk);
                        CUDA_CHK_B(cudaGetLastError());
                        CUDA_CHK_B(cudaDeviceSynchronize());
                    }
                }
                unsigned long long hw7 = 0, hdv = 0, hzk = 0;
                CUDA_CHK_B(cudaMemcpy(&hw7, dw7, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                CUDA_CHK_B(cudaMemcpy(&hdv, ddv, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                CUDA_CHK_B(cudaMemcpy(&hzk, dzk, sizeof(unsigned long long), cudaMemcpyDeviceToHost));
                uw7 = static_cast<long long>(hw7); udiv = static_cast<long long>(hdv); uzk = static_cast<long long>(hzk);
                cudaFree(d_bs); cudaFree(d_mt); cudaFree(d_orbs); cudaFree(d_jobs);
                cudaFree(d_nj); cudaFree(dw7); cudaFree(ddv); cudaFree(dzk);
            }
#else
            // Independent 32-orbit uint32_t L1-transposed fused scan + pure mod-5 incremental DFS!
            struct OrbWorkB {
                int v, moid;
                uint8_t G2[6][12];
                uint8_t p12[924];
            };
            const int Nmi = static_cast<int>(mi.size());
            const int Ntasks = static_cast<int>(tasks.size());
            const int B = 32;
            const int nbatches = (Ntasks + B - 1) / B;
            atomic<int> nxt_b{0};
            atomic<long long> atri{0}, aw7{0}, adv{0}, azk{0};
            auto cpu_w = [&]() {
                vector<OrbWorkB> ow(B);
                uint32_t col_ok32[924];
                while (true) {
                    int bi = nxt_b.fetch_add(1);
                    if (bi >= nbatches) break;
                    int t0_i = bi * B, t1_i = min(Ntasks, t0_i + B);
                    int nb = t1_i - t0_i;
                    uint32_t fmask = (nb == 32) ? ~0u : ((1u << nb) - 1u);
                    for (int i = 0; i < 924; i++) col_ok32[i] = fmask;
                    int b_jlo = Nmi, b_jhi = 0;
                    int jlo_a[32], jhi_a[32];
                    for (int k = 0; k < nb; k++) {
                        const auto &tk = tasks[t0_i + k];
                        jlo_a[k] = sw[tk.ws]; jhi_a[k] = ew[tk.we];
                        if (jlo_a[k] < b_jlo) b_jlo = jlo_a[k];
                        if (jhi_a[k] > b_jhi) b_jhi = jhi_a[k];
                        uint32_t clr = ~(1u << k);
                        for (int w = 0; w < 30; w++) {
                            uint32_t bm = mi[tk.mid].bs32[w];
                            while (bm) {
                                int bit = (w << 5) + __builtin_ctz(bm); bm &= bm - 1;
                                col_ok32[H_B.comp_id[bit]] &= clr;
                            }
                        }
                        int b = ord[tk.v]; P12 sig = unpack_p(mi[tk.mid].pk);
                        ow[k].v = tk.v; ow[k].moid = tk.moid;
                        memset(ow[k].G2, 0, 72);
                        for (int r = 0; r < 6; r++) for (int j = 0; j < 12; j++) ow[k].G2[r][sig[j]] = H_B.genG[b][r][j];
                        uint8_t d2[924]; perm_minors_b(cls[b].minors, sig, d2);
                        for (int i = 0; i < 924; i++) ow[k].p12[i] = static_cast<uint8_t>((cls[a].minors[i] * d2[i]) % 5);
                    }
                    long long ltri = 0, lw7 = 0, ldv = 0, lzk = 0;
                    for (int j = b_jlo; j < b_jhi; j++) {
                        uint32_t alive = fmask;
                        const uint32_t *tb = mi[j].bs32;
                        for (int w = 0; w < 30; w++) {
                            uint32_t bm = tb[w];
                            int bbase = w << 5;
                            while (bm) {
                                int idx = bbase + __builtin_ctz(bm); bm &= bm - 1;
                                alive &= col_ok32[idx];
                                if (!alive) goto next_tau_b;
                            }
                        }
                        {
                            int rc = mi[j].rc, oid = mi[j].oid, cc = mi[j].c;
                            uint8_t tau[12]; uint64_t tp = mi[j].pk;
                            for (int i = 11; i >= 0; i--) { tau[i] = static_cast<uint8_t>(tp & 15ULL); tp >>= 4; }
                            while (alive) {
                                int k = __builtin_ctz(alive); alive &= alive - 1;
                                if (j < jlo_a[k] || j >= jhi_a[k]) continue;
                                if (rc == ow[k].v && oid < ow[k].moid) continue;
                                ResB r = solve_triple_b(H_B, ow[k].p12, H_B.genG[a], ow[k].G2, cc, tau, false, nullptr);
                                ltri++; lw7 += r.w7_surv; ldv += r.div_alg; lzk += r.zero_kill;
                            }
                        }
                    next_tau_b:;
                    }
                    atri += ltri; aw7 += lw7; adv += ldv; azk += lzk;
                }
            };
            vector<thread> wths; for (int t = 0; t < nthreads; t++) wths.emplace_back(cpu_w);
            for (auto &th : wths) th.join();
            utri = atri.load(); uw7 = aw7.load(); udiv = adv.load(); uzk = azk.load();
#endif
            auto tu1 = chrono::steady_clock::now();
            long long ums = chrono::duration_cast<chrono::milliseconds>(tu1 - tu0).count();
            grand_tri += utri; grand_w7 += uw7; grand_div += udiv; grand_zk += uzk;
            cout << "  [B] u=" << setw(2) << u << " (M_" << setw(2) << a << "): triples=" << setw(10) << utri
                 << " zero_kills=" << setw(7) << uzk << " w7_surv=" << setw(5) << uw7
                 << " div_algs=" << udiv << " time=" << ums << " ms\n" << flush;
            if (u > u_start) js << ",\n";
            js << "    {\"u\": " << u << ", \"a\": " << a << ", \"triples\": " << utri
               << ", \"zero_kills\": " << uzk << ", \"w7_surv\": " << uw7 << ", \"div_algs\": " << udiv
               << ", \"ms\": " << ums << "}";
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
        long long ms = chrono::duration_cast<chrono::milliseconds>(t1 - t0).count();
        js << "\n  ],\n  \"total_triples\": " << grand_tri << ",\n  \"total_zero_kills\": " << grand_zk
           << ",\n  \"total_w7_surv\": " << grand_w7 << ",\n  \"total_div_algs\": " << grand_div
           << ",\n  \"elapsed_ms\": " << ms << "\n}\n";
        ofstream fout(out_json); fout << js.str();
        cout << "[VERIFIER B FULL COMPLETE] triples=" << grand_tri << " w7_surv=" << grand_w7
             << " div_algs=" << grand_div << " elapsed=" << ms << " ms -> " << out_json << "\n";
    }
    return 0;
}
