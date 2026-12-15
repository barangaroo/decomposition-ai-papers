// X-14 Exact Exhaustive Binary RMFE GPU Solver (CUDA C++)
// Supports:
//   - Positive control: (5, 10)_2  (--k 5 --m 10, poly 0x409)  -> EXISTS
//   - Negative control: (6, 12)_2  (--k 6 --m 12, poly 0x1053) -> IMPOSSIBLE
//   - Positive control: (6, 13)_2  (--k 6 --m 13, poly 0x201B) -> EXISTS (exercises gap-1 9-intersection path!)
//   - Main target:      (7, 14)_2  (--k 7 --m 14, poly 0x402B) -> EXHAUSTIVE over all 1,170 Frobenius reps
//
// Mathematical soundness for (k, m)_2 with max_dimV = m - k <= 7:
//   WLOG u_0 = 1, 1 < u_1 < u_2 < ... < u_{k-1} < 2^m,
//   u_1 = frob_rep(u_1), and frob_rep(u_i) >= u_1 for all i >= 2.
//   At depth 3 (1, u_1, u_2, u_3), V_3 = span(u_1, u_2, u_3, u_1 u_2, u_1 u_3, u_2 u_3) has dim <= 6.
//   Let U_3 = span(1, u_1, u_2, u_3). Since 1, u_1, u_2, u_3 are 4 distinct nonzero elements, dim U_3 in {3, 4}.
//   - When max_dimV == 5 (e.g. (5,10)_2) or max_dimV == 6 (e.g. (6,12)_2):
//       If dim V_3 == max_dimV, V = V_3 is fixed, so all remaining u_j must lie in V_3.
//       Otherwise (dim V_3 < max_dimV), push (u1,u2,u3) to rare buffer for exact CPU/DFS finish.
//   - When max_dimV == 7 (e.g. (6,13)_2 and (7,14)_2):
//       Case 1: dim V_3 == 6 and dim U_3 == 4:
//         For every remaining u_j (j >= 4), dim((V_3 + u_j U_3)/V_3) <= 1 => dim ker(x -> u_j x mod V_3) >= 3.
//         Since P1 = span(1, u1) and P2 = span(u2, u3) are disjoint 2D subspaces of U_3,
//         there exist a in {1, u1, 1^u1} and b in {u2, u3, u2^u3} with u_j*a in V_3 and u_j*b in V_3.
//         Equivalently y = u_j*a lies in V_3 \cap (a b^{-1}) V_3, and u_j = a^{-1} y.
//       Case 2: dim V_3 == 6 and dim U_3 == 3:
//         dim ker(x -> u_j x mod V_3) on P1 = span(1, u1) is >= 1 => u_j in \cup_{a in {1,u1,1^u1}} a^{-1} V_3.
//       Case 3: dim V_3 == 5 and dim U_3 == 4:
//         dim((V_3 + u_j U_3)/V_3) <= 2 => dim ker >= 2. Since Q = span(1, u1, u2) has dim 3,
//         dim(ker \cap Q) >= 1 => u_j in \cup_{a in Q\{0}} a^{-1} V_3.
//       Case 4: dim V_3 <= 4, or (dim V_3 == 5 and dim U_3 == 3):
//         Push (u1, u2, u3) to rare buffer and solve exhaustively via exact recursive DFS on host.

#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>

#define CUDA_CHECK(x) do { \
    cudaError_t e = (x); \
    if (e != cudaSuccess) { \
        fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(e)); \
        exit(1); \
    } \
} while (0)

struct RareTriple {
    uint16_t u1, u2, u3;
};

// Device constant tables pointers
__constant__ uint16_t* c_exp;
__constant__ uint16_t* c_log;
__constant__ uint16_t* c_sq;
__constant__ uint16_t* c_frob;
__constant__ int c_m;
__constant__ int c_k;
__constant__ int c_max_dimV;
__constant__ int c_N;

// Host tables
static std::vector<uint16_t> h_exp, h_log, h_sq, h_frob;
static int g_N = 16384;

static uint32_t default_poly(int m) {
    switch (m) {
        case 8:  return (1u<<8)  | (1u<<4) | (1u<<3) | (1u<<1) | 1u; // 0x11B
        case 9:  return (1u<<9)  | (1u<<4) | 1u;                     // 0x211
        case 10: return (1u<<10) | (1u<<3) | 1u;                     // 0x409
        case 11: return (1u<<11) | (1u<<2) | 1u;                     // 0x805
        case 12: return (1u<<12) | (1u<<6) | (1u<<4) | (1u<<1) | 1u; // 0x1053
        case 13: return (1u<<13) | (1u<<4) | (1u<<3) | (1u<<1) | 1u; // 0x201B
        case 14: return (1u<<14) | (1u<<5) | (1u<<3) | (1u<<1) | 1u; // 0x402B
        default: fprintf(stderr, "Unsupported m=%d\n", m); exit(1);
    }
}

static inline uint16_t gf_mul_slow(uint16_t a, uint16_t b, int m, uint32_t poly) {
    uint32_t res = 0, aa = a, hi = 1u << m;
    while (b) {
        if (b & 1u) res ^= aa;
        aa <<= 1;
        if (aa & hi) aa ^= poly;
        b >>= 1;
    }
    return (uint16_t)res;
}

static void init_gf_host(int m, uint32_t poly) {
    g_N = 1 << m;
    h_exp.assign(3 * g_N, 0);
    h_log.assign(g_N, 0);
    h_sq.assign(g_N, 0);
    h_frob.assign(g_N, 0);

    // Find primitive element
    uint16_t g = 2;
    for (; g < g_N; g++) {
        uint16_t x = 1;
        bool ok = true;
        for (int i = 1; i < g_N - 1; i++) {
            x = gf_mul_slow(x, g, m, poly);
            if (x == 1) { ok = false; break; }
        }
        if (ok) break;
    }
    uint16_t x = 1;
    int ord = g_N - 1;
    for (int i = 0; i < ord; i++) {
        h_exp[i] = x;
        h_exp[i + ord] = x;
        h_exp[i + 2 * ord] = x;
        h_log[x] = (uint16_t)i;
        x = gf_mul_slow(x, g, m, poly);
    }
    h_log[0] = 0;
    for (int a = 0; a < g_N; a++) h_sq[a] = gf_mul_slow((uint16_t)a, (uint16_t)a, m, poly);
    for (int a = 0; a < g_N; a++) {
        uint16_t mn = (uint16_t)a, cur = (uint16_t)a;
        for (int r = 0; r < m; r++) {
            if (cur < mn) mn = cur;
            cur = h_sq[cur];
        }
        h_frob[a] = mn;
    }
}

static inline uint16_t h_mul(uint16_t a, uint16_t b) {
    if (!a || !b) return 0;
    return h_exp[h_log[a] + h_log[b]];
}

// Register-friendly compact basis (up to 14 vectors, unrolled reduction)
template<int MAXD>
struct CompactBasis {
    uint16_t v[MAXD];
    uint16_t p[MAXD];
    int dim;

    __device__ __host__ inline CompactBasis() : dim(0) {}

    __device__ __host__ inline uint16_t reduce(uint16_t x) const {
        for (int i = 0; i < dim; i++) {
            if (x & p[i]) x ^= v[i];
        }
        return x;
    }

    __device__ __host__ inline bool contains(uint16_t x) const {
        return reduce(x) == 0;
    }

    __device__ __host__ inline bool insert(uint16_t x) {
        x = reduce(x);
        if (!x) return false;
        v[dim] = x;
#ifdef __CUDA_ARCH__
        p[dim] = (uint16_t)(1u << (31 - __clz((uint32_t)x)));
#else
        p[dim] = (uint16_t)(1u << (31 - __builtin_clz((uint32_t)x)));
#endif
        dim++;
        return true;
    }
};

// Device helper: test if candidate c > u3 is valid given (u1, u2, u3, V3, WV3)
__device__ inline bool valid_cand_d(
    uint16_t c, uint16_t u1, uint16_t u2, uint16_t u3,
    uint16_t lu1, uint16_t lu2, uint16_t lu3,
    const CompactBasis<7>& V3, const CompactBasis<14>& WV3,
    int max_dimV
) {
    if (c <= u3) return false;
    if (__ldg(&c_frob[c]) < u1) return false;
    if (WV3.contains(__ldg(&c_sq[c]))) return false;

    CompactBasis<7> V4 = V3;
    if (!V4.contains(c)) {
        if (V4.dim >= max_dimV) return false;
        V4.insert(c);
    }
    uint16_t lc = __ldg(&c_log[c]);
    uint16_t p1 = __ldg(&c_exp[lu1 + lc]);
    if (!V4.contains(p1)) {
        if (V4.dim >= max_dimV) return false;
        V4.insert(p1);
    }
    uint16_t p2 = __ldg(&c_exp[lu2 + lc]);
    if (!V4.contains(p2)) {
        if (V4.dim >= max_dimV) return false;
        V4.insert(p2);
    }
    uint16_t p3 = __ldg(&c_exp[lu3 + lc]);
    if (!V4.contains(p3)) {
        if (V4.dim >= max_dimV) return false;
        V4.insert(p3);
    }
    return true;
}

// Device helper: given candidate list cands[0..nc-1] (deduplicated, sorted or unsorted),
// search for rem = k - 4 elements (rem in {1, 2, 3}) completing (1, u1, u2, u3)
__device__ inline void finish_from_cands_d(
    uint16_t u1, uint16_t u2, uint16_t u3,
    uint16_t lu1, uint16_t lu2, uint16_t lu3,
    uint16_t sq1, uint16_t sq2, uint16_t sq3,
    const CompactBasis<7>& V3,
    const uint16_t* cands, int nc,
    int k, int max_dimV,
    int* d_found, uint16_t* d_sol
) {
    int rem = k - 4;
    if (nc < rem) return;

    if (rem == 1) {
        // k = 5: any valid cand u4 works if 1, sq1, sq2, sq3, sq4 independent mod V4
        for (int a = 0; a < nc; a++) {
            uint16_t u4 = cands[a];
            uint16_t l4 = __ldg(&c_log[u4]);
            CompactBasis<14> B;
            for (int i = 0; i < V3.dim; i++) { B.v[i] = V3.v[i]; B.p[i] = V3.p[i]; }
            B.dim = V3.dim;
            B.insert(u4);
            B.insert(__ldg(&c_exp[lu1 + l4]));
            B.insert(__ldg(&c_exp[lu2 + l4]));
            B.insert(__ldg(&c_exp[lu3 + l4]));
            if (B.dim > max_dimV) continue;
            if (!B.insert(1) || !B.insert(sq1) || !B.insert(sq2) || !B.insert(sq3) || !B.insert(__ldg(&c_sq[u4]))) continue;
            if (atomicCAS(d_found, 0, 1) == 0) {
                d_sol[0] = 1; d_sol[1] = u1; d_sol[2] = u2; d_sol[3] = u3; d_sol[4] = u4;
            }
            return;
        }
        return;
    }

    if (rem == 2) {
        // k = 6: pairs (u4 < u5)
        for (int a = 0; a < nc; a++) {
            uint16_t u4 = cands[a];
            uint16_t l4 = __ldg(&c_log[u4]);
            CompactBasis<7> V4 = V3;
            V4.insert(u4);
            V4.insert(__ldg(&c_exp[lu1 + l4]));
            V4.insert(__ldg(&c_exp[lu2 + l4]));
            V4.insert(__ldg(&c_exp[lu3 + l4]));
            if (V4.dim > max_dimV) continue;
            for (int b = a + 1; b < nc; b++) {
                uint16_t u5 = cands[b];
                uint16_t l5 = __ldg(&c_log[u5]);
                CompactBasis<14> B;
                for (int i = 0; i < V4.dim; i++) { B.v[i] = V4.v[i]; B.p[i] = V4.p[i]; }
                B.dim = V4.dim;
                B.insert(u5);
                if (B.dim > max_dimV) continue;
                B.insert(__ldg(&c_exp[lu1 + l5]));
                if (B.dim > max_dimV) continue;
                B.insert(__ldg(&c_exp[lu2 + l5]));
                if (B.dim > max_dimV) continue;
                B.insert(__ldg(&c_exp[lu3 + l5]));
                if (B.dim > max_dimV) continue;
                B.insert(__ldg(&c_exp[l4 + l5]));
                if (B.dim > max_dimV) continue;
                if (!B.insert(1) || !B.insert(sq1) || !B.insert(sq2) || !B.insert(sq3) ||
                    !B.insert(__ldg(&c_sq[u4])) || !B.insert(__ldg(&c_sq[u5]))) continue;
                if (atomicCAS(d_found, 0, 1) == 0) {
                    d_sol[0] = 1; d_sol[1] = u1; d_sol[2] = u2; d_sol[3] = u3;
                    d_sol[4] = (u4 < u5 ? u4 : u5);
                    d_sol[5] = (u4 < u5 ? u5 : u4);
                }
                return;
            }
        }
        return;
    }

    // rem == 3 (k = 7): triples (u4, u5, u6)
    for (int a = 0; a < nc; a++) {
        uint16_t u4 = cands[a];
        uint16_t l4 = __ldg(&c_log[u4]);
        CompactBasis<7> V4 = V3;
        V4.insert(u4);
        V4.insert(__ldg(&c_exp[lu1 + l4]));
        V4.insert(__ldg(&c_exp[lu2 + l4]));
        V4.insert(__ldg(&c_exp[lu3 + l4]));
        if (V4.dim > max_dimV) continue;

        uint16_t sq4 = __ldg(&c_sq[u4]);
        {
            CompactBasis<14> WV4;
            for (int i = 0; i < V4.dim; i++) { WV4.v[i] = V4.v[i]; WV4.p[i] = V4.p[i]; }
            WV4.dim = V4.dim;
            if (!WV4.insert(1) || !WV4.insert(sq1) || !WV4.insert(sq2) || !WV4.insert(sq3) || !WV4.insert(sq4))
                continue;
        }

        for (int b = a + 1; b < nc; b++) {
            uint16_t u5 = cands[b];
            uint16_t l5 = __ldg(&c_log[u5]);
            CompactBasis<7> V5 = V4;
            if (!V5.contains(u5)) { if (V5.dim >= max_dimV) continue; V5.insert(u5); }
            uint16_t t;
            t = __ldg(&c_exp[lu1 + l5]); if (!V5.contains(t)) { if (V5.dim >= max_dimV) continue; V5.insert(t); }
            t = __ldg(&c_exp[lu2 + l5]); if (!V5.contains(t)) { if (V5.dim >= max_dimV) continue; V5.insert(t); }
            t = __ldg(&c_exp[lu3 + l5]); if (!V5.contains(t)) { if (V5.dim >= max_dimV) continue; V5.insert(t); }
            t = __ldg(&c_exp[l4  + l5]); if (!V5.contains(t)) { if (V5.dim >= max_dimV) continue; V5.insert(t); }

            uint16_t sq5 = __ldg(&c_sq[u5]);
            for (int c_idx = b + 1; c_idx < nc; c_idx++) {
                uint16_t u6 = cands[c_idx];
                uint16_t l6 = __ldg(&c_log[u6]);
                CompactBasis<14> B;
                for (int i = 0; i < V5.dim; i++) { B.v[i] = V5.v[i]; B.p[i] = V5.p[i]; }
                B.dim = V5.dim;
                if (!B.contains(u6)) { if (B.dim >= max_dimV) continue; B.insert(u6); }
                t = __ldg(&c_exp[lu1 + l6]); if (!B.contains(t)) { if (B.dim >= max_dimV) continue; B.insert(t); }
                t = __ldg(&c_exp[lu2 + l6]); if (!B.contains(t)) { if (B.dim >= max_dimV) continue; B.insert(t); }
                t = __ldg(&c_exp[lu3 + l6]); if (!B.contains(t)) { if (B.dim >= max_dimV) continue; B.insert(t); }
                t = __ldg(&c_exp[l4  + l6]); if (!B.contains(t)) { if (B.dim >= max_dimV) continue; B.insert(t); }
                t = __ldg(&c_exp[l5  + l6]); if (!B.contains(t)) { if (B.dim >= max_dimV) continue; B.insert(t); }

                if (!B.insert(1) || !B.insert(sq1) || !B.insert(sq2) || !B.insert(sq3) ||
                    !B.insert(sq4) || !B.insert(sq5) || !B.insert(__ldg(&c_sq[u6]))) continue;
                if (atomicCAS(d_found, 0, 1) == 0) {
                    d_sol[0] = 1; d_sol[1] = u1; d_sol[2] = u2; d_sol[3] = u3;
                    d_sol[4] = u4; d_sol[5] = u5; d_sol[6] = u6;
                }
                return;
            }
        }
    }
}

// Main kernel: one block per u2 (with u2 > u1 and frob_rep[u2] >= u1), threads stride over u3 > u2.
__global__ void exact_u1_kernel(
    uint16_t u1,
    const uint16_t* __restrict__ u2_list,
    int n_u2,
    int* d_found,
    uint16_t* d_sol,
    RareTriple* d_rare,
    uint32_t* d_rare_cnt,
    uint32_t max_rare,
    uint64_t* d_triples_cnt
) {
    if (*d_found) return;
    int bid = blockIdx.x;
    if (bid >= n_u2) return;

    uint16_t u2 = u2_list[bid];
    int N = c_N;
    int ord = N - 1;
    int k = c_k;
    int max_dimV = c_max_dimV;

    uint16_t sq1 = __ldg(&c_sq[u1]);
    uint16_t sq2 = __ldg(&c_sq[u2]);
    uint16_t lu1 = __ldg(&c_log[u1]);
    uint16_t lu2 = __ldg(&c_log[u2]);
    uint16_t p12 = __ldg(&c_exp[lu1 + lu2]);

    CompactBasis<7> V2;
    V2.insert(u1);
    V2.insert(u2);
    V2.insert(p12);
    {
        CompactBasis<14> WV2;
        for (int i = 0; i < V2.dim; i++) { WV2.v[i] = V2.v[i]; WV2.p[i] = V2.p[i]; }
        WV2.dim = V2.dim;
        if (!WV2.insert(1) || !WV2.insert(sq1) || !WV2.insert(sq2)) return;
    }

    // Precompute a in {1, u1, 1^u1} and their inverse logs
    uint16_t la2 = __ldg(&c_log[1u ^ u1]);
    uint16_t linv_a[3] = {
        0,
        (uint16_t)((ord - lu1) % ord),
        (uint16_t)((ord - la2) % ord)
    };
    bool u2_in_P1 = (u2 == (uint16_t)(1u ^ u1));

    // Precompute Q = span(1, u1, u2) \ {0} (7 elements, valid when !u2_in_P1)
    uint16_t Q_inv_log[7];
    if (!u2_in_P1) {
        uint16_t q[7] = {
            1, u1, u2,
            (uint16_t)(1u ^ u1),
            (uint16_t)(1u ^ u2),
            (uint16_t)(u1 ^ u2),
            (uint16_t)(1u ^ u1 ^ u2)
        };
        for (int i = 0; i < 7; i++) {
            uint16_t lq = __ldg(&c_log[q[i]]);
            Q_inv_log[i] = (uint16_t)((ord - lq) % ord);
        }
    }

    uint64_t local_triples = 0;

    for (int u3_i = (int)u2 + 1 + threadIdx.x; u3_i < N; u3_i += blockDim.x) {
        if ((u3_i & 255) == 0 && *d_found) break;
        uint16_t u3 = (uint16_t)u3_i;
        if (__ldg(&c_frob[u3]) < u1) continue;
        local_triples++;

        uint16_t lu3 = __ldg(&c_log[u3]);
        uint16_t p13 = __ldg(&c_exp[lu1 + lu3]);
        uint16_t p23 = __ldg(&c_exp[lu2 + lu3]);

        CompactBasis<7> V3 = V2;
        V3.insert(u3);
        V3.insert(p13);
        V3.insert(p23);
        if (V3.dim > max_dimV) continue;

        uint16_t sq3 = __ldg(&c_sq[u3]);
        CompactBasis<14> WV3;
        for (int i = 0; i < V3.dim; i++) { WV3.v[i] = V3.v[i]; WV3.p[i] = V3.p[i]; }
        WV3.dim = V3.dim;
        if (!WV3.insert(1) || !WV3.insert(sq1) || !WV3.insert(sq2) || !WV3.insert(sq3)) continue;

        // Branch 1: max_dimV <= 6 (handles (5,10)_2 and (6,12)_2)
        if (max_dimV <= 6) {
            if (V3.dim == max_dimV) {
                // V is FIXED = V3! Enumerate all 2^dim elements of V3
                uint16_t elems[64];
                elems[0] = 0;
                int cnt = 1;
                for (int i = 0; i < V3.dim; i++) {
                    uint16_t vi = V3.v[i];
                    for (int j = 0; j < cnt; j++) elems[cnt + j] = elems[j] ^ vi;
                    cnt <<= 1;
                }
                uint16_t cands[64];
                int nc = 0;
                for (int e = 1; e < cnt; e++) {
                    uint16_t c = elems[e];
                    if (valid_cand_d(c, u1, u2, u3, lu1, lu2, lu3, V3, WV3, max_dimV)) {
                        cands[nc++] = c;
                    }
                }
                finish_from_cands_d(u1, u2, u3, lu1, lu2, lu3, sq1, sq2, sq3, V3, cands, nc, k, max_dimV, d_found, d_sol);
            } else if (V3.dim == max_dimV - 1) {
                // Gap == 1: for every remaining u_j, dim((V3 + u_j U3)/V3) <= 1 => u_j in \cup_{a in {1,u1,1^u1}} a^{-1} V3
                // At most 3 * (2^5 - 1) = 93 nonzero elements!
                uint16_t elems[32];
                elems[0] = 0;
                int cnt = 1;
                for (int i = 0; i < V3.dim; i++) {
                    uint16_t vi = V3.v[i];
                    for (int j = 0; j < cnt; j++) elems[cnt + j] = elems[j] ^ vi;
                    cnt <<= 1;
                }
                uint16_t cands[96];
                int nc = 0;
                for (int ia = 0; ia < 3; ia++) {
                    uint16_t l_ainv = linv_a[ia];
                    for (int e = 1; e < cnt; e++) {
                        uint16_t cand = __ldg(&c_exp[l_ainv + __ldg(&c_log[elems[e]])]);
                        if (valid_cand_d(cand, u1, u2, u3, lu1, lu2, lu3, V3, WV3, max_dimV)) {
                            bool dup = false;
                            for (int d = 0; d < nc; d++) if (cands[d] == cand) { dup = true; break; }
                            if (!dup && nc < 96) cands[nc++] = cand;
                        }
                    }
                }
                if (nc >= k - 4) {
                    finish_from_cands_d(u1, u2, u3, lu1, lu2, lu3, sq1, sq2, sq3, V3, cands, nc, k, max_dimV, d_found, d_sol);
                }
            } else {
                uint32_t idx = atomicAdd(d_rare_cnt, 1u);
                if (idx < max_rare) d_rare[idx] = {u1, u2, u3};
            }
            continue;
        }

        // Branch 2: max_dimV == 7 (handles (6,13)_2 and (7,14)_2)
        bool dimU3_is_4 = (!u2_in_P1) &&
                          (u3 != (uint16_t)(1u ^ u1)) &&
                          (u3 != (uint16_t)(1u ^ u2)) &&
                          (u3 != (uint16_t)(u1 ^ u2)) &&
                          (u3 != (uint16_t)(1u ^ u1 ^ u2));

        if (V3.dim == 6 && dimU3_is_4) {
            // Case 1 (>99.6% of all triples): 9-intersection trick!
            // Pull V3 basis into scalar registers for zero-spill reduction
            uint16_t v0 = V3.v[0], v1 = V3.v[1], v2 = V3.v[2], v3 = V3.v[3], v4 = V3.v[4], v5 = V3.v[5];
            uint16_t p0 = V3.p[0], p1 = V3.p[1], p2 = V3.p[2], p3 = V3.p[3], p4 = V3.p[4], p5 = V3.p[5];
            uint16_t lv[6] = {
                __ldg(&c_log[v0]), __ldg(&c_log[v1]), __ldg(&c_log[v2]),
                __ldg(&c_log[v3]), __ldg(&c_log[v4]), __ldg(&c_log[v5])
            };

            uint16_t lb_vals[3] = {lu2, lu3, __ldg(&c_log[u2 ^ u3])};

            uint16_t cands[64];
            int nc = 0;
            bool overflow = false;

            for (int ia = 0; ia < 3 && !overflow; ia++) {
                uint16_t l_ainv = linv_a[ia];
                for (int ib = 0; ib < 3 && !overflow; ib++) {
                    // c^{-1} = b * a^{-1}
                    uint16_t l_cinv = lb_vals[ib] + l_ainv;
                    if (l_cinv >= ord) l_cinv -= ord;

                    // Fast check if V3 \cap c V3 is nontrivial
                    uint16_t rv[6], rp[6];
                    int rdim = 0;
                    bool hit = false;
                    #pragma unroll
                    for (int i = 0; i < 6; i++) {
                        uint16_t w = __ldg(&c_exp[l_cinv + lv[i]]);
                        if (w & p0) w ^= v0;
                        if (w & p1) w ^= v1;
                        if (w & p2) w ^= v2;
                        if (w & p3) w ^= v3;
                        if (w & p4) w ^= v4;
                        if (w & p5) w ^= v5;
                        for (int j = 0; j < rdim; j++) {
                            if (w & rp[j]) w ^= rv[j];
                        }
                        if (!w) { hit = true; break; }
                        rv[rdim] = w;
                        rp[rdim] = (uint16_t)(1u << (31 - __clz((uint32_t)w)));
                        rdim++;
                    }
                    if (!hit) continue;

                    // Extract full kernel of (y -> c^{-1} y mod V3) on V3
                    uint16_t kv[6], kp[6];
                    uint8_t km[6];
                    int kdim = 0;
                    uint8_t ker_basis[6];
                    int nker = 0;
                    #pragma unroll
                    for (int i = 0; i < 6; i++) {
                        uint16_t w = __ldg(&c_exp[l_cinv + lv[i]]);
                        if (w & p0) w ^= v0;
                        if (w & p1) w ^= v1;
                        if (w & p2) w ^= v2;
                        if (w & p3) w ^= v3;
                        if (w & p4) w ^= v4;
                        if (w & p5) w ^= v5;
                        uint8_t msk = (uint8_t)(1u << i);
                        for (int j = 0; j < kdim; j++) {
                            if (w & kp[j]) { w ^= kv[j]; msk ^= km[j]; }
                        }
                        if (!w) {
                            ker_basis[nker++] = msk;
                        } else {
                            kv[kdim] = w;
                            kp[kdim] = (uint16_t)(1u << (31 - __clz((uint32_t)w)));
                            km[kdim] = msk;
                            kdim++;
                        }
                    }

                    // Enumerate all 2^nker - 1 nonzero kernel combinations
                    int ncomb = (1 << nker);
                    for (int mask = 1; mask < ncomb; mask++) {
                        uint8_t cm = 0;
                        for (int j = 0; j < nker; j++) if ((mask >> j) & 1) cm ^= ker_basis[j];
                        uint16_t y = 0;
                        if (cm & 1)  y ^= v0;
                        if (cm & 2)  y ^= v1;
                        if (cm & 4)  y ^= v2;
                        if (cm & 8)  y ^= v3;
                        if (cm & 16) y ^= v4;
                        if (cm & 32) y ^= v5;
                        uint16_t cand = __ldg(&c_exp[l_ainv + __ldg(&c_log[y])]);
                        if (valid_cand_d(cand, u1, u2, u3, lu1, lu2, lu3, V3, WV3, max_dimV)) {
                            bool dup = false;
                            for (int d = 0; d < nc; d++) if (cands[d] == cand) { dup = true; break; }
                            if (!dup) {
                                if (nc < 64) cands[nc++] = cand;
                                else { overflow = true; break; }
                            }
                        }
                    }
                }
            }

            if (overflow) {
                uint32_t idx = atomicAdd(d_rare_cnt, 1u);
                if (idx < max_rare) d_rare[idx] = {u1, u2, u3};
            } else if (nc >= k - 4) {
                finish_from_cands_d(u1, u2, u3, lu1, lu2, lu3, sq1, sq2, sq3, V3, cands, nc, k, max_dimV, d_found, d_sol);
            }
        } else if (V3.dim == 6 && !dimU3_is_4) {
            // Case 2: dim V3 == 6, dim U3 == 3 -> scan \cup_{a in {1,u1,1^u1}} a^{-1} V3 (<= 192 elements)
            uint16_t elems[64];
            elems[0] = 0;
            int cnt = 1;
            for (int i = 0; i < 6; i++) {
                uint16_t vi = V3.v[i];
                for (int j = 0; j < cnt; j++) elems[cnt + j] = elems[j] ^ vi;
                cnt <<= 1;
            }
            uint16_t cands[192];
            int nc = 0;
            for (int ia = 0; ia < 3; ia++) {
                uint16_t l_ainv = linv_a[ia];
                for (int e = 1; e < cnt; e++) {
                    uint16_t cand = __ldg(&c_exp[l_ainv + __ldg(&c_log[elems[e]])]);
                    if (valid_cand_d(cand, u1, u2, u3, lu1, lu2, lu3, V3, WV3, max_dimV)) {
                        bool dup = false;
                        for (int d = 0; d < nc; d++) if (cands[d] == cand) { dup = true; break; }
                        if (!dup && nc < 192) cands[nc++] = cand;
                    }
                }
            }
            if (nc >= k - 4) {
                finish_from_cands_d(u1, u2, u3, lu1, lu2, lu3, sq1, sq2, sq3, V3, cands, nc, k, max_dimV, d_found, d_sol);
            }
        } else if (V3.dim == 5 && dimU3_is_4) {
            // Case 3: dim V3 == 5, dim U3 == 4 -> scan \cup_{a in Q\{0}} a^{-1} V3 (<= 217 elements)
            uint16_t elems[32];
            elems[0] = 0;
            int cnt = 1;
            for (int i = 0; i < 5; i++) {
                uint16_t vi = V3.v[i];
                for (int j = 0; j < cnt; j++) elems[cnt + j] = elems[j] ^ vi;
                cnt <<= 1;
            }
            uint16_t cands[224];
            int nc = 0;
            for (int iq = 0; iq < 7; iq++) {
                uint16_t l_qinv = Q_inv_log[iq];
                for (int e = 1; e < cnt; e++) {
                    uint16_t cand = __ldg(&c_exp[l_qinv + __ldg(&c_log[elems[e]])]);
                    if (valid_cand_d(cand, u1, u2, u3, lu1, lu2, lu3, V3, WV3, max_dimV)) {
                        bool dup = false;
                        for (int d = 0; d < nc; d++) if (cands[d] == cand) { dup = true; break; }
                        if (!dup && nc < 224) cands[nc++] = cand;
                    }
                }
            }
            if (nc >= k - 4) {
                finish_from_cands_d(u1, u2, u3, lu1, lu2, lu3, sq1, sq2, sq3, V3, cands, nc, k, max_dimV, d_found, d_sol);
            }
        } else {
            // Case 4: dim V3 <= 4, or (dim V3 == 5 and dim U3 == 3) -> rare buffer for host exact DFS
            uint32_t idx = atomicAdd(d_rare_cnt, 1u);
            if (idx < max_rare) d_rare[idx] = {u1, u2, u3};
        }
    }

    if (local_triples) atomicAdd((unsigned long long*)d_triples_cnt, (unsigned long long)local_triples);
}

// Host exact recursive DFS for rare triples
static bool host_dfs_finish(
    std::vector<uint16_t>& u, int depth, int k, int max_dimV,
    const CompactBasis<14>& V, std::vector<uint16_t>& out_sol
) {
    if (depth == k) {
        CompactBasis<14> WV = V;
        for (int i = 0; i < k; i++) {
            if (!WV.insert(h_sq[u[i]])) return false;
        }
        out_sol = u;
        return true;
    }

    uint16_t u1 = u[1];
    uint16_t start = u[depth - 1] + 1;

    // Fast path: if V.dim == max_dimV, next element MUST lie in V!
    if (V.dim == max_dimV) {
        uint16_t elems[128];
        elems[0] = 0;
        int cnt = 1;
        for (int i = 0; i < V.dim; i++) {
            uint16_t vi = V.v[i];
            for (int j = 0; j < cnt; j++) elems[cnt + j] = elems[j] ^ vi;
            cnt <<= 1;
        }
        for (int e = 1; e < cnt; e++) {
            uint16_t c = elems[e];
            if (c < start || h_frob[c] < u1) continue;
            bool ok = true;
            for (int i = 1; i < depth; i++) {
                if (!V.contains(h_mul(u[i], c))) { ok = false; break; }
            }
            if (!ok) continue;
            // Quick square independence check
            CompactBasis<14> WV = V;
            for (int i = 0; i < depth; i++) { if (!WV.insert(h_sq[u[i]])) { ok = false; break; } }
            if (!ok || !WV.insert(h_sq[c])) continue;
            u[depth] = c;
            if (host_dfs_finish(u, depth + 1, k, max_dimV, V, out_sol)) return true;
        }
        return false;
    }

    for (int c_i = start; c_i < g_N; c_i++) {
        uint16_t c = (uint16_t)c_i;
        if (h_frob[c] < u1) continue;
        CompactBasis<14> Vn = V;
        if (!Vn.contains(c)) { if (Vn.dim >= max_dimV) continue; Vn.insert(c); }
        bool ok = true;
        for (int i = 1; i < depth; i++) {
            uint16_t p = h_mul(u[i], c);
            if (!Vn.contains(p)) {
                if (Vn.dim >= max_dimV) { ok = false; break; }
                Vn.insert(p);
            }
        }
        if (!ok) continue;
        CompactBasis<14> WV = Vn;
        for (int i = 0; i < depth; i++) { if (!WV.insert(h_sq[u[i]])) { ok = false; break; } }
        if (!ok || !WV.insert(h_sq[c])) continue;
        u[depth] = c;
        if (host_dfs_finish(u, depth + 1, k, max_dimV, Vn, out_sol)) return true;
    }
    return false;
}

static bool solve_rare_host(const std::vector<RareTriple>& rares, int k, int max_dimV, std::vector<uint16_t>& out_sol) {
    std::vector<uint16_t> u(k, 0);
    for (const auto& rt : rares) {
        u[0] = 1; u[1] = rt.u1; u[2] = rt.u2; u[3] = rt.u3;
        CompactBasis<14> V3;
        V3.insert(rt.u1);
        V3.insert(rt.u2);
        V3.insert(rt.u3);
        V3.insert(h_mul(rt.u1, rt.u2));
        V3.insert(h_mul(rt.u1, rt.u3));
        V3.insert(h_mul(rt.u2, rt.u3));
        if (V3.dim > max_dimV) continue;
        if (host_dfs_finish(u, 4, k, max_dimV, V3, out_sol)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    int k = 7, m = 14;
    int rep_start = 0, rep_end = -1;
    int batch_size = 50;
    std::string ckpt_path = "";
    uint32_t poly = 0;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--k") && i + 1 < argc) k = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--m") && i + 1 < argc) m = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--poly") && i + 1 < argc) poly = (uint32_t)strtoul(argv[++i], nullptr, 0);
        else if (!strcmp(argv[i], "--rep-start") && i + 1 < argc) rep_start = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--rep-end") && i + 1 < argc) rep_end = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--batch") && i + 1 < argc) batch_size = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--ckpt") && i + 1 < argc) ckpt_path = argv[++i];
    }
    if (!poly) poly = default_poly(m);
    int max_dimV = m - k;
    if (max_dimV > 7 || k < 5 || k > 7) {
        fprintf(stderr, "Supported: k in {5,6,7} with m - k <= 7 (got k=%d, m=%d)\n", k, m);
        return 1;
    }

    init_gf_host(m, poly);
    std::vector<uint16_t> reps;
    for (int a = 2; a < g_N; a++) {
        if (h_frob[a] == a) reps.push_back((uint16_t)a);
    }
    if (rep_end < 0 || rep_end > (int)reps.size()) rep_end = (int)reps.size();

    printf("=== Exact GPU RMFE Solver: (%d, %d)_2 | poly=0x%x | max_dimV=%d | reps [%d, %d) / %zu ===\n",
           k, m, poly, max_dimV, rep_start, rep_end, reps.size());
    fflush(stdout);

    // Upload GF tables to GPU
    uint16_t *d_exp, *d_log, *d_sq, *d_frob;
    CUDA_CHECK(cudaMalloc(&d_exp, h_exp.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_log, h_log.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_sq, h_sq.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_frob, h_frob.size() * sizeof(uint16_t)));
    CUDA_CHECK(cudaMemcpy(d_exp, h_exp.data(), h_exp.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_log, h_log.data(), h_log.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_sq, h_sq.data(), h_sq.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_frob, h_frob.data(), h_frob.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));

    CUDA_CHECK(cudaMemcpyToSymbol(c_exp, &d_exp, sizeof(d_exp)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_log, &d_log, sizeof(d_log)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_sq, &d_sq, sizeof(d_sq)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_frob, &d_frob, sizeof(d_frob)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_m, &m, sizeof(m)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_k, &k, sizeof(k)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_max_dimV, &max_dimV, sizeof(max_dimV)));
    CUDA_CHECK(cudaMemcpyToSymbol(c_N, &g_N, sizeof(g_N)));

    int* d_found;
    uint16_t* d_sol;
    uint16_t* d_u2;
    uint32_t max_rare = 4000000;
    RareTriple* d_rare;
    uint32_t* d_rare_cnt;
    uint64_t* d_triples_cnt;

    CUDA_CHECK(cudaMalloc(&d_found, sizeof(int)));
    CUDA_CHECK(cudaMalloc(&d_sol, 16 * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_u2, g_N * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_rare, max_rare * sizeof(RareTriple)));
    CUDA_CHECK(cudaMalloc(&d_rare_cnt, sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_triples_cnt, sizeof(uint64_t)));

    CUDA_CHECK(cudaMemset(d_found, 0, sizeof(int)));
    CUDA_CHECK(cudaMemset(d_triples_cnt, 0, sizeof(uint64_t)));

    auto t0 = std::chrono::steady_clock::now();
    uint64_t total_rare = 0;
    bool found = false;
    std::vector<uint16_t> sol(k, 0);

    for (int r = rep_start; r < rep_end && !found; r++) {
        uint16_t u1 = reps[r];
        std::vector<uint16_t> h_u2;
        h_u2.reserve(g_N);
        for (int a = u1 + 1; a < g_N; a++) {
            if (h_frob[a] >= u1) h_u2.push_back((uint16_t)a);
        }
        if (h_u2.empty()) continue;

        CUDA_CHECK(cudaMemcpy(d_u2, h_u2.data(), h_u2.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_rare_cnt, 0, sizeof(uint32_t)));

        int n_u2 = (int)h_u2.size();
        exact_u1_kernel<<<n_u2, 256>>>(
            u1, d_u2, n_u2, d_found, d_sol, d_rare, d_rare_cnt, max_rare, d_triples_cnt
        );
        CUDA_CHECK(cudaDeviceSynchronize());

        int h_found = 0;
        CUDA_CHECK(cudaMemcpy(&h_found, d_found, sizeof(int), cudaMemcpyDeviceToHost));
        if (h_found) {
            CUDA_CHECK(cudaMemcpy(sol.data(), d_sol, k * sizeof(uint16_t), cudaMemcpyDeviceToHost));
            found = true;
            break;
        }

        uint32_t h_rc = 0;
        CUDA_CHECK(cudaMemcpy(&h_rc, d_rare_cnt, sizeof(uint32_t), cudaMemcpyDeviceToHost));
        if (h_rc > max_rare) {
            fprintf(stderr, "ERROR: rare buffer overflow at rep %d (u1=%u): %u > %u\n", r, u1, h_rc, max_rare);
            return 2;
        }
        if (h_rc > 0) {
            total_rare += h_rc;
            std::vector<RareTriple> rares(h_rc);
            CUDA_CHECK(cudaMemcpy(rares.data(), d_rare, h_rc * sizeof(RareTriple), cudaMemcpyDeviceToHost));
            if (solve_rare_host(rares, k, max_dimV, sol)) {
                found = true;
                break;
            }
        }

        if ((r + 1 - rep_start) % batch_size == 0 || r + 1 == rep_end) {
            uint64_t h_triples = 0;
            CUDA_CHECK(cudaMemcpy(&h_triples, d_triples_cnt, sizeof(uint64_t), cudaMemcpyDeviceToHost));
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("[batch] reps_done=%d/%d (last_u1=%u) | elapsed=%.2fs | triples=%llu | rare=%llu\n",
                   r + 1, rep_end, u1, sec, (unsigned long long)h_triples, (unsigned long long)total_rare);
            fflush(stdout);
            if (!ckpt_path.empty()) {
                std::ofstream ck(ckpt_path, std::ios::trunc);
                ck << "k=" << k << " m=" << m << " poly=0x" << std::hex << poly << std::dec
                   << " rep_start=" << rep_start << " rep_done=" << (r + 1) << " rep_end=" << rep_end
                   << " triples=" << h_triples << " rare=" << total_rare << " elapsed=" << sec << "\n";
            }
        }
    }

    uint64_t h_triples = 0;
    CUDA_CHECK(cudaMemcpy(&h_triples, d_triples_cnt, sizeof(uint64_t), cudaMemcpyDeviceToHost));
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    if (found) {
        printf("RESULT (%d, %d)_2: EXISTS! u=[", k, m);
        for (int i = 0; i < k; i++) printf("%s%u", i ? "," : "", sol[i]);
        printf("] | poly=0x%x | elapsed=%.2fs | triples=%llu | rare=%llu\n",
               poly, sec, (unsigned long long)h_triples, (unsigned long long)total_rare);
    } else if (rep_start == 0 && rep_end == (int)reps.size()) {
        printf("RESULT (%d, %d)_2: EXHAUSTIVELY IMPOSSIBLE! | poly=0x%x | elapsed=%.2fs | triples=%llu | rare=%llu\n",
               k, m, poly, sec, (unsigned long long)h_triples, (unsigned long long)total_rare);
    } else {
        printf("RESULT (%d, %d)_2: NONE IN REPS [%d, %d) | poly=0x%x | elapsed=%.2fs | triples=%llu | rare=%llu\n",
               k, m, rep_start, rep_end, poly, sec, (unsigned long long)h_triples, (unsigned long long)total_rare);
    }

    cudaFree(d_exp); cudaFree(d_log); cudaFree(d_sq); cudaFree(d_frob);
    cudaFree(d_found); cudaFree(d_sol); cudaFree(d_u2); cudaFree(d_rare);
    cudaFree(d_rare_cnt); cudaFree(d_triples_cnt);
    return 0;
}
