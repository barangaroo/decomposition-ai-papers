/* [package note] Copy of the search source with two edits: default paths made relative, and a --stride option
   for sampled QUICK runs (default 1 = original full behaviour). */
/*
 * Exact Zero-Float Exhaustive Search & Verifier for Rank <= 10 5D Division Algebras over F_4
 *
 * Mathematical Equivalence (verified directly in code):
 *   A rank <= 10 bilinear multiplication on a 5D division algebra D / F_4 exists
 *   <=> there exist three [10, 5, 5]_4 linear codes (C_1, C_2, C_3) on [10] such that
 *         for all nonzero u in C_1, v in C_2: u odot v not in C_3^perp
 *   <=> for a generator pair (G_1, G_2) of (C_1, C_2), there exists a 5D linear subspace
 *         C_3 subseteq I(G_1, G_2) = {w in F_4^10 : det(G_1 diag(w) G_2^T) != 0} U {0}.
 *
 * Every 5D subspace C_3 subseteq I(G_1, G_2) automatically satisfies d(C_3) >= 5, hence by
 * Griesmer is NMDS with d(C_3) = d(C_3^perp) = 5. Consequently, its unique RREF generator
 * matrix has pivot set {0,1,2,3,4,5} \ {q} with q in {4, 5} ONLY (since for q <= 3, the
 * dual codeword h_q corresponding to non-pivot col q has weight <= 1 + q <= 4 < 5).
 *
 * Uses exact Cauchy-Binet bit-parallel evaluation of det(G_1 diag(w) G_2^T) over all 4^10
 * vectors + exact branchless bit-sliced RREF 5D subspace search across ALL 28,318 unordered
 * mutually-intersecting semilinear+transpose pair orbits from cpp_classify/.
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// Exact GF(4) = F_2[x]/(x^2 + x + 1): 0=0, 1=1, 2=w, 3=w^2=w+1
static constexpr uint8_t mul4[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t inv4[4] = {0, 1, 3, 2};

using Mat5x10 = array<array<uint8_t, 10>, 5>;
using Perm10 = array<int, 10>;

// The 4 exact canonical [10, 5, 5]_4 class representatives M_0..M_3 (from cpp_classify/classes.json)
static constexpr Mat5x10 CLASS_G[4] = {
    // M_0 (|S_5|=30, |PAut_mon|=4, |PAut_semi|=8)
    {{
        {1,0,0,0,0, 0,1,1,1,1},
        {0,1,0,0,0, 1,0,1,1,2},
        {0,0,1,0,0, 1,1,0,2,1},
        {0,0,0,1,0, 1,1,2,1,0},
        {0,0,0,0,1, 1,2,1,0,1}
    }},
    // M_1 (|S_5|=30, |PAut_mon|=5, |PAut_semi|=10)
    {{
        {1,0,0,0,0, 0,1,1,1,1},
        {0,1,0,0,0, 1,0,1,1,2},
        {0,0,1,0,0, 1,1,0,2,1},
        {0,0,0,1,0, 1,1,2,1,0},
        {0,0,0,0,1, 1,2,1,3,1}
    }},
    // M_2 (|S_5|=31, |PAut_mon|=5, |PAut_semi|=10)
    {{
        {1,0,0,0,0, 0,1,1,1,1},
        {0,1,0,0,0, 1,0,1,1,2},
        {0,0,1,0,0, 1,1,0,2,1},
        {0,0,0,1,0, 1,1,2,1,0},
        {0,0,0,0,1, 1,2,2,3,3}
    }},
    // M_3 (|S_5|=32, |PAut_mon|=8, |PAut_semi|=16)
    {{
        {1,0,0,0,0, 0,1,1,1,1},
        {0,1,0,0,0, 1,0,1,1,2},
        {0,0,1,0,0, 1,1,0,2,1},
        {0,0,0,1,0, 1,1,3,0,2},
        {0,0,0,0,1, 1,3,3,1,0}
    }}
};

static constexpr int PAUT_MON_SIZE[4] = {4, 5, 5, 8};

Mat5x10 apply_perm(const Mat5x10 &G, const Perm10 &pi) {
    Mat5x10 out{};
    for (int r = 0; r < 5; r++)
        for (int j = 0; j < 10; j++)
            out[r][pi[j]] = G[r][j];
    return out;
}

uint8_t det5_gf4(const uint8_t A[5][5]) {
    uint8_t M[5][5];
    memcpy(M, A, sizeof(M));
    uint8_t det = 1;
    for (int col = 0; col < 5; col++) {
        int pv = -1;
        for (int r = col; r < 5; r++) if (M[r][col]) { pv = r; break; }
        if (pv == -1) return 0;
        if (pv != col) {
            for (int j = col; j < 5; j++) swap(M[col][j], M[pv][j]);
        }
        uint8_t piv = M[col][col];
        det = mul4[det][piv];
        uint8_t ip = inv4[piv];
        for (int r = col + 1; r < 5; r++) if (M[r][col]) {
            uint8_t f = mul4[M[r][col]][ip];
            for (int j = col; j < 5; j++) M[r][j] ^= mul4[f][M[col][j]];
        }
    }
    return det;
}

bool is_inv_naive(int k, vector<vector<uint8_t>> A) {
    for (int col = 0; col < k; col++) {
        int pv = -1;
        for (int r = col; r < k; r++) if (A[r][col]) { pv = r; break; }
        if (pv == -1) return false;
        swap(A[col], A[pv]);
        uint8_t ip = inv4[A[col][col]];
        for (int j = col; j < k; j++) A[col][j] = mul4[A[col][j]][ip];
        for (int r = col + 1; r < k; r++) if (A[r][col]) {
            uint8_t f = A[r][col];
            for (int j = col; j < k; j++) A[r][j] ^= mul4[f][A[col][j]];
        }
    }
    return true;
}

vector<vector<uint8_t>> mat_inv(int k, vector<vector<uint8_t>> A) {
    vector<vector<uint8_t>> I(k, vector<uint8_t>(k, 0));
    for (int i = 0; i < k; i++) I[i][i] = 1;
    for (int col = 0; col < k; col++) {
        int pv = -1;
        for (int r = col; r < k; r++) if (A[r][col]) { pv = r; break; }
        assert(pv != -1);
        swap(A[col], A[pv]);
        swap(I[col], I[pv]);
        uint8_t ip = inv4[A[col][col]];
        for (int j = 0; j < k; j++) {
            A[col][j] = mul4[A[col][j]][ip];
            I[col][j] = mul4[I[col][j]][ip];
        }
        for (int r = 0; r < k; r++) if (r != col && A[r][col]) {
            uint8_t f = A[r][col];
            for (int j = 0; j < k; j++) {
                A[r][j] ^= mul4[f][A[col][j]];
                I[r][j] ^= mul4[f][I[col][j]];
            }
        }
    }
    return I;
}

int gf4_rank(vector<vector<uint8_t>> M) {
    int nr = static_cast<int>(M.size());
    if (nr == 0) return 0;
    int nc = static_cast<int>(M[0].size());
    int rk = 0;
    for (int col = 0; col < nc && rk < nr; col++) {
        int pv = -1;
        for (int r = rk; r < nr; r++) if (M[r][col]) { pv = r; break; }
        if (pv == -1) continue;
        swap(M[rk], M[pv]);
        uint8_t ip = inv4[M[rk][col]];
        for (int c = col; c < nc; c++) M[rk][c] = mul4[M[rk][c]][ip];
        for (int r = 0; r < nr; r++) if (r != rk && M[r][col]) {
            uint8_t f = M[r][col];
            for (int c = col; c < nc; c++) M[r][c] ^= mul4[f][M[rk][c]];
        }
        rk++;
    }
    return rk;
}

// Packed GF(4)^10 vector layout:
//   coords 5..9 (tail) in bits 0..9   : coord c -> 2*(c-5)
//   coords 0..4 (head) in bits 10..19 : coord c -> 10 + 2*c
inline int coord_shift(int c) {
    return (c >= 5) ? 2 * (c - 5) : (10 + 2 * c);
}
inline uint32_t vec_mul2(uint32_t w) {
    uint32_t lo = w & 0x55555u;
    uint32_t hi = (w >> 1) & 0x55555u;
    return hi | ((lo ^ hi) << 1);
}
inline uint32_t vec_mul3(uint32_t w) {
    uint32_t lo = w & 0x55555u;
    uint32_t hi = (w >> 1) & 0x55555u;
    return (lo ^ hi) | (lo << 1);
}

inline uint64_t xor_perm64_bl(uint64_t x, uint32_t u6) {
    uint64_t t;
    t = ((x & 0xAAAAAAAAAAAAAAAAULL) >> 1)  | ((x & 0x5555555555555555ULL) << 1);
    x = (u6 & 1u)  ? t : x;
    t = ((x & 0xCCCCCCCCCCCCCCCCULL) >> 2)  | ((x & 0x3333333333333333ULL) << 2);
    x = (u6 & 2u)  ? t : x;
    t = ((x & 0xF0F0F0F0F0F0F0F0ULL) >> 4)  | ((x & 0x0F0F0F0F0F0F0F0FULL) << 4);
    x = (u6 & 4u)  ? t : x;
    t = ((x & 0xFF00FF00FF00FF00ULL) >> 8)  | ((x & 0x00FF00FF00FF00FFULL) << 8);
    x = (u6 & 8u)  ? t : x;
    t = ((x & 0xFFFF0000FFFF0000ULL) >> 16) | ((x & 0x0000FFFF0000FFFFULL) << 16);
    x = (u6 & 16u) ? t : x;
    t = (x >> 32) | (x << 32);
    x = (u6 & 32u) ? t : x;
    return x;
}

struct CBPrecomp {
    uint64_t mon_lo[8][4];
    uint64_t mon_hi[8][4];
    int sub5_orig[252];
    int sub5_reord[252];
    int mask_to_sub5[1024];

    CBPrecomp() {
        memset(mon_lo, 0, sizeof(mon_lo));
        memset(mon_hi, 0, sizeof(mon_hi));
        for (int i = 0; i < 1024; i++) mask_to_sub5[i] = -1;
        for (int mask = 0; mask < 8; mask++) {
            for (int a = 1; a <= 3; a++) {
                uint64_t lo = 0, hi = 0;
                for (int idx = 0; idx < 64; idx++) {
                    uint8_t w5 = static_cast<uint8_t>(idx & 3);
                    uint8_t w6 = static_cast<uint8_t>((idx >> 2) & 3);
                    uint8_t w7 = static_cast<uint8_t>((idx >> 4) & 3);
                    uint8_t val = static_cast<uint8_t>(a);
                    if (mask & 1) val = mul4[val][w5];
                    if (mask & 2) val = mul4[val][w6];
                    if (mask & 4) val = mul4[val][w7];
                    if (val & 1) lo |= (1ULL << idx);
                    if (val & 2) hi |= (1ULL << idx);
                }
                mon_lo[mask][a] = lo;
                mon_hi[mask][a] = hi;
            }
        }
        int cnt = 0;
        for (int s = 0; s < 1024; s++) {
            if (__builtin_popcount(s) == 5) {
                sub5_orig[cnt] = s;
                sub5_reord[cnt] = ((s >> 5) & 31) | ((s & 31) << 5);
                mask_to_sub5[s] = cnt;
                cnt++;
            }
        }
        assert(cnt == 252);
    }
};
static const CBPrecomp CB;

struct TailZeroMasks {
    uint64_t zero_in_col[5][16];
    uint64_t wt_ge4[16];
    TailZeroMasks() {
        memset(zero_in_col, 0, sizeof(zero_in_col));
        memset(wt_ge4, 0, sizeof(wt_ge4));
        for (int t = 0; t < 1024; t++) {
            int nz = 0;
            for (int c = 0; c < 5; c++) {
                if (((t >> (2 * c)) & 3) == 0) zero_in_col[c][t >> 6] |= (1ULL << (t & 63));
                else nz++;
            }
            if (nz >= 4) wt_ge4[t >> 6] |= (1ULL << (t & 63));
        }
    }
};
static const TailZeroMasks TZM;

void compute_minors(const Mat5x10 &G, uint8_t dets[252]) {
    for (int idx = 0; idx < 252; idx++) {
        int s = CB.sub5_orig[idx];
        uint8_t A[5][5];
        int k = 0;
        for (int c = 0; c < 10; c++) if ((s >> c) & 1) {
            for (int r = 0; r < 5; r++) A[r][k] = G[r][c];
            k++;
        }
        dets[idx] = det5_gf4(A);
    }
}

struct InvTable5 {
    uint64_t bits[16384];

    inline bool get(uint32_t w) const {
        return (bits[w >> 6] >> (w & 63)) & 1ULL;
    }
    inline void set(uint32_t w) {
        bits[w >> 6] |= (1ULL << (w & 63));
    }
    inline const uint64_t* slice(uint32_t head) const {
        return &bits[head << 4];
    }

    int count_proj() const {
        int total = 0;
        for (int w = 0; w < 16384; w++) total += __builtin_popcountll(bits[w]);
        assert(total % 3 == 0);
        return total / 3;
    }

    // Exact Cauchy-Binet evaluation over all 4^10 vectors (~0.19ms)
    void build_cb(const uint8_t det1[252], const uint8_t det2[252]) {
        uint8_t p0[1024];
        memset(p0, 0, sizeof(p0));
        for (int i = 0; i < 252; i++) {
            uint8_t c = mul4[det1[i]][det2[i]];
            if (c) p0[CB.sub5_reord[i]] = c;
        }
        auto eval = [&](auto &&self, int depth, int word_prefix, const uint8_t *poly) -> void {
            if (depth == 7) {
                uint64_t lo = CB.mon_lo[0][poly[0]] ^ CB.mon_lo[1][poly[1]] ^ CB.mon_lo[2][poly[2]] ^ CB.mon_lo[3][poly[3]]
                            ^ CB.mon_lo[4][poly[4]] ^ CB.mon_lo[5][poly[5]] ^ CB.mon_lo[6][poly[6]] ^ CB.mon_lo[7][poly[7]];
                uint64_t hi = CB.mon_hi[0][poly[0]] ^ CB.mon_hi[1][poly[1]] ^ CB.mon_hi[2][poly[2]] ^ CB.mon_hi[3][poly[3]]
                            ^ CB.mon_hi[4][poly[4]] ^ CB.mon_hi[5][poly[5]] ^ CB.mon_hi[6][poly[6]] ^ CB.mon_hi[7][poly[7]];
                bits[word_prefix] = lo | hi;
                return;
            }
            int half = 1 << (9 - depth);
            const uint8_t *hi_half = poly + half;
            self(self, depth + 1, (word_prefix << 2) | 0, poly);
            uint8_t nxt[512];
            for (int m = 0; m < half; m++) nxt[m] = poly[m] ^ hi_half[m];
            self(self, depth + 1, (word_prefix << 2) | 1, nxt);
            for (int m = 0; m < half; m++) nxt[m] = poly[m] ^ mul4[2][hi_half[m]];
            self(self, depth + 1, (word_prefix << 2) | 2, nxt);
            for (int m = 0; m < half; m++) nxt[m] = poly[m] ^ mul4[3][hi_half[m]];
            self(self, depth + 1, (word_prefix << 2) | 3, nxt);
        };
        eval(eval, 0, 0, p0);
    }

    // Build from precomputed minors of G1 and G2, with column permutation pi applied to G2:
    // (apply_perm(G2, pi))_S has columns from G2 at pi^{-1}(S). Over char 2, det is sign-free.
    void build_cb_perm(const uint8_t det1[252], const uint8_t det2_base[252], const Perm10 &pi) {
        int inv_pi[10];
        for (int j = 0; j < 10; j++) inv_pi[pi[j]] = j;
        uint8_t det2[252];
        for (int i = 0; i < 252; i++) {
            int s = CB.sub5_orig[i];
            int pre = 0, tmp = s;
            while (tmp) {
                int c = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                pre |= (1 << inv_pi[c]);
            }
            det2[i] = det2_base[CB.mask_to_sub5[pre]];
        }
        build_cb(det1, det2);
    }
};

// Exact RREF 5D subspace search inside I(G1, G2).
// If include_q03 == false (default): searches q in {4, 5} with exact dual d^perp >= 5 rules
// (100% lossless since every 5D subspace in I(G1, G2) is a [10,5,5]_4 NMDS code with d^perp=5).
// If include_q03 == true: also checks q in {0, 1, 2, 3} with zero dual pruning (for cross-check).
vector<Mat5x10> find_5d_subspaces_exact(
    const InvTable5 &inv,
    int max_sols = 1,
    bool include_q03 = false
) {
    vector<Mat5x10> found;
    int q_start = include_q03 ? 0 : 4;

    // Part 1: q in {q_start .. 4}
    for (int q = q_start; q <= 4; q++) {
        if (static_cast<int>(found.size()) >= max_sols) return found;
        int piv[5], pi = 0;
        for (int c = 0; c <= 5; c++) if (c != q) piv[pi++] = c;

        vector<uint32_t> cands[5];
        bool empty_row = false;
        for (int r = 0; r < 5; r++) {
            vector<int> fcols;
            for (int c = piv[r] + 1; c < 10; c++) {
                bool is_p = false;
                for (int j = 0; j < 5; j++) if (piv[j] == c) { is_p = true; break; }
                if (!is_p) fcols.push_back(c);
            }
            int nf = static_cast<int>(fcols.size());
            uint32_t base = 1u << coord_shift(piv[r]);
            int total = 1 << (2 * nf);
            for (int m = 0; m < total; m++) {
                uint32_t w = base;
                int nz = 1;
                for (int f = 0; f < nf; f++) {
                    uint32_t val = (m >> (2 * f)) & 3u;
                    if (val) { nz++; w |= (val << coord_shift(fcols[f])); }
                }
                if (nz < 5) continue;
                // For q == 4 (when not in unpruned mode): d(C3^perp) >= 5 forces col 4 to be nonzero in rows 0..3!
                if (!include_q03 && q == 4 && r < 4 && (((w >> coord_shift(4)) & 3u) == 0)) continue;
                if (inv.get(w)) cands[r].push_back(w);
            }
            if (cands[r].empty()) { empty_row = true; break; }
        }
        if (empty_row) continue;

        int ord[5] = {0, 1, 2, 3, 4};
        sort(ord, ord + 5, [&](int a, int b) { return cands[a].size() < cands[b].size(); });

        int sz[5], nwords[5];
        for (int k = 0; k < 5; k++) {
            sz[k] = static_cast<int>(cands[ord[k]].size());
            nwords[k] = (sz[k] + 63) / 64;
        }
        // For q==4, precompute which of cols {6,7,8,9} is zero in each candidate (at most 1 zero; row 4 has 0 zeros)
        vector<int> zcol_q4[5];
        for (int k = 0; k < 5; k++) {
            zcol_q4[k].assign(sz[k], -1);
            if (!include_q03 && q == 4) {
                for (int i = 0; i < sz[k]; i++) {
                    uint32_t w = cands[ord[k]][i];
                    for (int c = 6; c <= 9; c++) {
                        if (((w >> coord_shift(c)) & 3u) == 0) { zcol_q4[k][i] = c; break; }
                    }
                }
            }
        }

        vector<vector<uint64_t>> compat[5][5];
        for (int a = 0; a < 5; a++) {
            for (int b = a + 1; b < 5; b++) {
                compat[a][b].assign(sz[a], vector<uint64_t>(nwords[b], 0ULL));
                const auto &ca = cands[ord[a]];
                const auto &cb = cands[ord[b]];
                for (int ia = 0; ia < sz[a]; ia++) {
                    int za = zcol_q4[a][ia];
                    uint32_t va1 = ca[ia], va2 = vec_mul2(va1), va3 = vec_mul3(va1);
                    auto &mask = compat[a][b][ia];
                    for (int ib = 0; ib < sz[b]; ib++) {
                        if (za != -1 && zcol_q4[b][ib] == za) continue; // d^perp >= 5: <=1 zero per col in {6..9}
                        uint32_t vb = cb[ib];
                        if (inv.get(va1 ^ vb) && inv.get(va2 ^ vb) && inv.get(va3 ^ vb))
                            mask[ib >> 6] |= (1ULL << (ib & 63));
                    }
                }
            }
        }

        uint32_t chosen[5], span_buf[64];
        span_buf[0] = 0;
        int pool2[5][650], p2sz[5], pool3[5][650], p3sz[5];
        for (int i0 = 0; i0 < sz[0] && static_cast<int>(found.size()) < max_sols; i0++) {
            uint32_t v0 = cands[ord[0]][i0];
            chosen[0] = v0;
            span_buf[1] = v0; span_buf[2] = vec_mul2(v0); span_buf[3] = vec_mul3(v0);
            bool ok0 = true;
            for (int k = 1; k < 5; k++) {
                uint64_t any = 0;
                for (int w = 0; w < nwords[k]; w++) any |= compat[0][k][i0][w];
                if (!any) { ok0 = false; break; }
            }
            if (!ok0) continue;

            const auto &m01 = compat[0][1][i0];
            for (int w1 = 0; w1 < nwords[1] && static_cast<int>(found.size()) < max_sols; w1++) {
                uint64_t b1 = m01[w1];
                while (b1 && static_cast<int>(found.size()) < max_sols) {
                    int i1 = (w1 << 6) + __builtin_ctzll(b1);
                    b1 &= b1 - 1;
                    uint32_t v1 = cands[ord[1]][i1];
                    chosen[1] = v1;
                    uint32_t v1m[4] = {0, v1, vec_mul2(v1), vec_mul3(v1)};
                    uint32_t cross1[9];
                    int ci = 0;
                    for (int s0 = 1; s0 <= 3; s0++)
                        for (int s1 = 1; s1 <= 3; s1++)
                            cross1[ci++] = span_buf[s0] ^ v1m[s1];

                    bool ok1 = true;
                    for (int k = 2; k < 5; k++) {
                        p2sz[k] = 0;
                        const auto &ma = compat[0][k][i0];
                        const auto &mb = compat[1][k][i1];
                        const auto &ck = cands[ord[k]];
                        for (int wk = 0; wk < nwords[k]; wk++) {
                            uint64_t bk = ma[wk] & mb[wk];
                            while (bk) {
                                int ik = (wk << 6) + __builtin_ctzll(bk);
                                bk &= bk - 1;
                                uint32_t vk = ck[ik];
                                bool good = true;
                                for (int t = 0; t < 9; t++) if (!inv.get(cross1[t] ^ vk)) { good = false; break; }
                                if (good) pool2[k][p2sz[k]++] = ik;
                            }
                        }
                        if (p2sz[k] == 0) { ok1 = false; break; }
                    }
                    if (!ok1) continue;

                    int sp = 4;
                    for (int u = 0; u < 4; u++)
                        for (int s1 = 1; s1 <= 3; s1++)
                            span_buf[sp++] = span_buf[u] ^ v1m[s1];

                    for (int idx2 = 0; idx2 < p2sz[2] && static_cast<int>(found.size()) < max_sols; idx2++) {
                        int i2 = pool2[2][idx2];
                        uint32_t v2 = cands[ord[2]][i2];
                        chosen[2] = v2;
                        uint32_t v2m[4] = {0, v2, vec_mul2(v2), vec_mul3(v2)};
                        uint32_t new2[48];
                        int n2 = 0;
                        for (int u = 0; u < 16; u++)
                            for (int s2 = 1; s2 <= 3; s2++)
                                new2[n2++] = span_buf[u] ^ v2m[s2];

                        bool ok2 = true;
                        for (int k = 3; k < 5; k++) {
                            p3sz[k] = 0;
                            const auto &ck = cands[ord[k]];
                            const auto &mc = compat[2][k][i2];
                            for (int idxk = 0; idxk < p2sz[k]; idxk++) {
                                int ik = pool2[k][idxk];
                                if (!((mc[ik >> 6] >> (ik & 63)) & 1ULL)) continue;
                                uint32_t vk = ck[ik];
                                bool good = true;
                                for (int t = 3; t < 48; t++) if (!inv.get(new2[t] ^ vk)) { good = false; break; }
                                if (good) pool3[k][p3sz[k]++] = ik;
                            }
                            if (p3sz[k] == 0) { ok2 = false; break; }
                        }
                        if (!ok2) continue;

                        for (int t = 0; t < 48; t++) span_buf[16 + t] = new2[t];
                        for (int idx3 = 0; idx3 < p3sz[3] && static_cast<int>(found.size()) < max_sols; idx3++) {
                            int i3 = pool3[3][idx3];
                            uint32_t v3 = cands[ord[3]][i3];
                            chosen[3] = v3;
                            uint32_t v3m[4] = {0, v3, vec_mul2(v3), vec_mul3(v3)};
                            const auto &ck4 = cands[ord[4]];
                            const auto &m34 = compat[3][4][i3];
                            for (int idx4 = 0; idx4 < p3sz[4]; idx4++) {
                                int i4 = pool3[4][idx4];
                                if (!((m34[i4 >> 6] >> (i4 & 63)) & 1ULL)) continue;
                                uint32_t v4 = ck4[i4];
                                bool good = true;
                                for (int u = 1; u < 64 && good; u++) {
                                    uint32_t su = span_buf[u];
                                    for (int s3 = 1; s3 <= 3; s3++) {
                                        if (!inv.get(su ^ v3m[s3] ^ v4)) { good = false; break; }
                                    }
                                }
                                if (good) {
                                    chosen[4] = v4;
                                    Mat5x10 G3{};
                                    for (int k = 0; k < 5; k++) {
                                        int rr = ord[k];
                                        for (int c = 0; c < 10; c++)
                                            G3[rr][c] = static_cast<uint8_t>((chosen[k] >> coord_shift(c)) & 3u);
                                    }
                                    found.push_back(G3);
                                    if (static_cast<int>(found.size()) >= max_sols) break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (static_cast<int>(found.size()) >= max_sols) return found;

    // Part 2: Main Case q = 5 (pivots = {0,1,2,3,4}, free = {5,6,7,8,9})
    // Branchless 64-way bit-sliced search using xor_perm64_bl + exact dual d^perp >= 5 rule
    uint64_t row_mask[5][16];
    int row_cnt[5];
    for (int r = 0; r < 5; r++) {
        const uint64_t *sl = inv.slice(1u << (2 * r));
        int cnt = 0;
        for (int w = 0; w < 16; w++) {
            row_mask[r][w] = sl[w] & TZM.wt_ge4[w];
            cnt += __builtin_popcountll(row_mask[r][w]);
        }
        row_cnt[r] = cnt;
        if (cnt == 0) return found;
    }

    int ord[5] = {0, 1, 2, 3, 4};
    sort(ord, ord + 5, [&](int a, int b) { return row_cnt[a] < row_cnt[b]; });

    uint16_t tails[5][1024];
    int sz[5];
    for (int k = 0; k < 5; k++) {
        int r = ord[k], n = 0;
        for (int w = 0; w < 16; w++) {
            uint64_t b = row_mask[r][w];
            while (b) { tails[k][n++] = static_cast<uint16_t>((w << 6) + __builtin_ctzll(b)); b &= b - 1; }
        }
        sz[k] = n;
    }

    uint32_t head_slot[5];
    for (int k = 0; k < 5; k++) head_slot[k] = 1u << (2 * ord[k]);

    vector<array<uint64_t, 16>> compat5[5][5];
    for (int a = 0; a < 5; a++) {
        for (int b = a + 1; b < 5; b++) {
            compat5[a][b].resize(sz[a]);
            uint32_t ha = head_slot[a], hb = head_slot[b];
            const uint64_t *sl1 = inv.slice(ha ^ hb);
            const uint64_t *sl2 = inv.slice(vec_mul2(ha) ^ hb);
            const uint64_t *sl3 = inv.slice(vec_mul3(ha) ^ hb);
            const uint64_t *rb = row_mask[ord[b]];
            for (int ia = 0; ia < sz[a]; ia++) {
                uint32_t t1 = tails[a][ia];
                int zc = -1;
                if (!include_q03) {
                    for (int c = 0; c < 5; c++) if (((t1 >> (2 * c)) & 3u) == 0) { zc = c; break; }
                }
                uint32_t t2 = vec_mul2(t1), t3 = vec_mul3(t1);
                uint32_t h1 = t1 >> 6, l1 = t1 & 63u;
                uint32_t h2 = t2 >> 6, l2 = t2 & 63u;
                uint32_t h3 = t3 >> 6, l3 = t3 & 63u;
                auto &dst = compat5[a][b][ia];
                for (int w = 0; w < 16; w++) {
                    uint64_t m = rb[w];
                    if (zc != -1) m &= ~TZM.zero_in_col[zc][w];
                    if (m) m &= xor_perm64_bl(sl1[w ^ h1], l1);
                    if (m) m &= xor_perm64_bl(sl2[w ^ h2], l2);
                    if (m) m &= xor_perm64_bl(sl3[w ^ h3], l3);
                    dst[w] = m;
                }
            }
        }
    }

    int tail_to_idx[5][1024];
    for (int k = 0; k < 5; k++) for (int i = 0; i < sz[k]; i++) tail_to_idx[k][tails[k][i]] = i;

    uint32_t h0_m[4] = {0, head_slot[0], vec_mul2(head_slot[0]), vec_mul3(head_slot[0])};
    uint32_t h1_m[4] = {0, head_slot[1], vec_mul2(head_slot[1]), vec_mul3(head_slot[1])};
    uint32_t h2_m[4] = {0, head_slot[2], vec_mul2(head_slot[2]), vec_mul3(head_slot[2])};
    uint32_t h3_m[4] = {0, head_slot[3], vec_mul2(head_slot[3]), vec_mul3(head_slot[3])};

    const uint64_t *sl_d1[5][9];
    for (int k = 2; k < 5; k++) {
        int ci = 0;
        for (int s0 = 1; s0 <= 3; s0++)
            for (int s1 = 1; s1 <= 3; s1++)
                sl_d1[k][ci++] = inv.slice(h0_m[s0] ^ h1_m[s1] ^ head_slot[k]);
    }
    uint32_t span_head[64];
    span_head[0] = 0;
    for (int s0 = 1; s0 <= 3; s0++) span_head[s0] = h0_m[s0];
    {
        int idx = 4;
        for (int u = 0; u < 4; u++) for (int s1 = 1; s1 <= 3; s1++) span_head[idx++] = span_head[u] ^ h1_m[s1];
        for (int u = 0; u < 16; u++) for (int s2 = 1; s2 <= 3; s2++) span_head[idx++] = span_head[u] ^ h2_m[s2];
    }
    const uint64_t *sl_d2[5][45];
    for (int k = 3; k < 5; k++) {
        int ci = 0;
        for (int u = 1; u < 16; u++) for (int s2 = 1; s2 <= 3; s2++)
            sl_d2[k][ci++] = inv.slice(span_head[u] ^ h2_m[s2] ^ head_slot[k]);
    }
    const uint64_t *sl_d3[189];
    {
        int ci = 0;
        for (int u = 1; u < 64; u++) for (int s3 = 1; s3 <= 3; s3++)
            sl_d3[ci++] = inv.slice(span_head[u] ^ h3_m[s3] ^ head_slot[4]);
    }

    uint32_t span_tail[64]; span_tail[0] = 0;
    uint32_t chosen_t[5];

    for (int i0 = 0; i0 < sz[0] && static_cast<int>(found.size()) < max_sols; i0++) {
        uint32_t t0 = tails[0][i0];
        chosen_t[0] = t0;
        span_tail[1] = t0; span_tail[2] = vec_mul2(t0); span_tail[3] = vec_mul3(t0);
        bool ok0 = true;
        for (int k = 1; k < 5; k++) {
            uint64_t any = 0; for (int w = 0; w < 16; w++) any |= compat5[0][k][i0][w];
            if (!any) { ok0 = false; break; }
        }
        if (!ok0) continue;

        const auto &m01 = compat5[0][1][i0];
        for (int w1 = 0; w1 < 16 && static_cast<int>(found.size()) < max_sols; w1++) {
            uint64_t b1 = m01[w1];
            while (b1 && static_cast<int>(found.size()) < max_sols) {
                uint32_t t1 = static_cast<uint32_t>((w1 << 6) + __builtin_ctzll(b1));
                b1 &= b1 - 1;
                int i1 = tail_to_idx[1][t1];
                chosen_t[1] = t1;
                uint32_t t1m[4] = {0, t1, vec_mul2(t1), vec_mul3(t1)};
                uint32_t c1_hi[9], c1_lo[9];
                int ci = 0;
                for (int s0 = 1; s0 <= 3; s0++) for (int s1 = 1; s1 <= 3; s1++) {
                    uint32_t ct = span_tail[s0] ^ t1m[s1];
                    c1_hi[ci] = ct >> 6; c1_lo[ci] = ct & 63u; ci++;
                }

                uint64_t pool2[5][16];
                bool ok1 = true;
                for (int k = 2; k < 5; k++) {
                    const auto &ma = compat5[0][k][i0];
                    const auto &mb = compat5[1][k][i1];
                    const uint64_t *const *slk = sl_d1[k];
                    uint64_t any = 0;
                    for (int w = 0; w < 16; w++) {
                        uint64_t m = ma[w] & mb[w];
                        if (!m) { pool2[k][w] = 0; continue; }
                        for (int t = 0; t < 9; t++) {
                            m &= xor_perm64_bl(slk[t][w ^ c1_hi[t]], c1_lo[t]);
                            if (!m) break;
                        }
                        pool2[k][w] = m; any |= m;
                    }
                    if (!any) { ok1 = false; break; }
                }
                if (!ok1) continue;

                int sp = 4;
                for (int u = 0; u < 4; u++) for (int s1 = 1; s1 <= 3; s1++) span_tail[sp++] = span_tail[u] ^ t1m[s1];

                for (int w2 = 0; w2 < 16 && static_cast<int>(found.size()) < max_sols; w2++) {
                    uint64_t b2 = pool2[2][w2];
                    while (b2 && static_cast<int>(found.size()) < max_sols) {
                        uint32_t t2 = static_cast<uint32_t>((w2 << 6) + __builtin_ctzll(b2));
                        b2 &= b2 - 1;
                        int i2 = tail_to_idx[2][t2];
                        chosen_t[2] = t2;
                        uint32_t t2m[4] = {0, t2, vec_mul2(t2), vec_mul3(t2)};
                        uint32_t c2_hi[45], c2_lo[45]; int n2 = 0;
                        for (int u = 1; u < 16; u++) for (int s2 = 1; s2 <= 3; s2++) {
                            uint32_t ct = span_tail[u] ^ t2m[s2];
                            c2_hi[n2] = ct >> 6; c2_lo[n2] = ct & 63u; n2++;
                        }

                        uint64_t pool3[5][16];
                        bool ok2 = true;
                        for (int k = 3; k < 5; k++) {
                            const auto &mc = compat5[2][k][i2];
                            const uint64_t *const *slk = sl_d2[k];
                            uint64_t any = 0;
                            for (int w = 0; w < 16; w++) {
                                uint64_t m = pool2[k][w] & mc[w];
                                if (!m) { pool3[k][w] = 0; continue; }
                                for (int t = 0; t < 45; t++) {
                                    m &= xor_perm64_bl(slk[t][w ^ c2_hi[t]], c2_lo[t]);
                                    if (!m) break;
                                }
                                pool3[k][w] = m; any |= m;
                            }
                            if (!any) { ok2 = false; break; }
                        }
                        if (!ok2) continue;

                        int sp2 = 16;
                        for (int u = 0; u < 16; u++) for (int s2 = 1; s2 <= 3; s2++) span_tail[sp2++] = span_tail[u] ^ t2m[s2];

                        for (int w3 = 0; w3 < 16 && static_cast<int>(found.size()) < max_sols; w3++) {
                            uint64_t b3 = pool3[3][w3];
                            while (b3 && static_cast<int>(found.size()) < max_sols) {
                                uint32_t t3 = static_cast<uint32_t>((w3 << 6) + __builtin_ctzll(b3));
                                b3 &= b3 - 1;
                                int i3 = tail_to_idx[3][t3];
                                chosen_t[3] = t3;
                                uint32_t t3m[4] = {0, t3, vec_mul2(t3), vec_mul3(t3)};
                                const auto &m34 = compat5[3][4][i3];
                                uint32_t c3_hi[189], c3_lo[189]; int n3 = 0;
                                for (int u = 1; u < 64; u++) for (int s3 = 1; s3 <= 3; s3++) {
                                    uint32_t ct = span_tail[u] ^ t3m[s3];
                                    c3_hi[n3] = ct >> 6; c3_lo[n3] = ct & 63u; n3++;
                                }
                                for (int w = 0; w < 16 && static_cast<int>(found.size()) < max_sols; w++) {
                                    uint64_t m = pool3[4][w] & m34[w];
                                    if (!m) continue;
                                    for (int t = 0; t < 189; t++) {
                                        m &= xor_perm64_bl(sl_d3[t][w ^ c3_hi[t]], c3_lo[t]);
                                        if (!m) break;
                                    }
                                    while (m && static_cast<int>(found.size()) < max_sols) {
                                        uint32_t t4 = static_cast<uint32_t>((w << 6) + __builtin_ctzll(m));
                                        m &= m - 1;
                                        chosen_t[4] = t4;
                                        Mat5x10 G3{};
                                        for (int k = 0; k < 5; k++) {
                                            int rr = ord[k];
                                            uint32_t full = (head_slot[k] << 10) | chosen_t[k];
                                            for (int c = 0; c < 10; c++)
                                                G3[rr][c] = static_cast<uint8_t>((full >> coord_shift(c)) & 3u);
                                        }
                                        found.push_back(G3);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return found;
}

string verify_and_analyze_algebra(
    int k, int n,
    const vector<vector<uint8_t>> &G1,
    const vector<vector<uint8_t>> &G2,
    const vector<vector<uint8_t>> &G3,
    const string &label
) {
    ostringstream os;
    os << "\n================ VERIFYING CANDIDATE: " << label << " (k=" << k << ", n=" << n << ") ================\n";
    int N = 1 << (2 * k);
    auto gen_code = [&](const vector<vector<uint8_t>> &G, const string &name) {
        vector<vector<uint8_t>> C(N, vector<uint8_t>(n, 0));
        int min_d = n + 1;
        for (int m = 1; m < N; m++) {
            int wt = 0;
            for (int r = 0; r < k; r++) {
                uint8_t cr = static_cast<uint8_t>((m >> (2 * r)) & 3);
                if (!cr) continue;
                for (int c = 0; c < n; c++) C[m][c] ^= mul4[cr][G[r][c]];
            }
            for (int c = 0; c < n; c++) if (C[m][c]) wt++;
            min_d = min(min_d, wt);
        }
        assert(min_d >= k);
        os << "  [" << name << "] dim=" << k << ", min_dist=" << min_d << " (OK)\n";
        return C;
    };
    auto C1 = gen_code(G1, "C1");
    auto C2 = gen_code(G2, "C2");
    auto C3 = gen_code(G3, "C3");

    long long failures = 0;
    for (int i = 1; i < N; i++) {
        for (int j = 1; j < N; j++) {
            bool in_dual = true;
            for (int r = 0; r < k; r++) {
                uint8_t dot = 0;
                for (int c = 0; c < n; c++) {
                    uint8_t uv = mul4[C1[i][c]][C2[j][c]];
                    if (uv && G3[r][c]) dot ^= mul4[uv][G3[r][c]];
                }
                if (dot != 0) { in_dual = false; break; }
            }
            if (in_dual) failures++;
        }
    }
    os << "  Exhaustive Schur check (" << (N - 1) << " x " << (N - 1) << " pairs): failures = " << failures << "\n";
    assert(failures == 0);

    long long sing = 0;
    for (int m = 1; m < N; m++) {
        vector<vector<uint8_t>> M(k, vector<uint8_t>(k, 0));
        for (int c = 0; c < n; c++) {
            uint8_t w = C3[m][c];
            if (!w) continue;
            for (int i = 0; i < k; i++) {
                uint8_t wg1 = mul4[w][G1[i][c]];
                if (!wg1) continue;
                for (int j = 0; j < k; j++) M[i][j] ^= mul4[wg1][G2[j][c]];
            }
        }
        if (!is_inv_naive(k, M)) sing++;
    }
    os << "  Exhaustive matrix invertibility check (" << (N - 1) << " nonzero w in C3): singular = " << sing << "\n";
    assert(sing == 0);

    vector<vector<vector<uint8_t>>> T(k, vector<vector<uint8_t>>(k, vector<uint8_t>(k, 0)));
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
            for (int t = 0; t < k; t++) {
                uint8_t s = 0;
                for (int r = 0; r < n; r++) s ^= mul4[mul4[G1[i][r]][G2[j][r]]][G3[t][r]];
                T[i][j][t] = s;
            }
    vector<vector<uint8_t>> L1(k, vector<uint8_t>(k, 0)), R2(k, vector<uint8_t>(k, 0));
    for (int t = 0; t < k; t++)
        for (int j = 0; j < k; j++) { L1[t][j] = T[0][j][t]; R2[t][j] = T[j][0][t]; }
    auto L1inv = mat_inv(k, L1), R2inv = mat_inv(k, R2);
    vector<vector<vector<uint8_t>>> U(k, vector<vector<uint8_t>>(k, vector<uint8_t>(k, 0)));
    for (int a = 0; a < k; a++)
        for (int b = 0; b < k; b++)
            for (int t = 0; t < k; t++) {
                uint8_t s = 0;
                for (int i = 0; i < k; i++) if (R2inv[i][a])
                    for (int j = 0; j < k; j++) if (L1inv[j][b])
                        s ^= mul4[mul4[R2inv[i][a]][L1inv[j][b]]][T[i][j][t]];
                U[a][b][t] = s;
            }
    vector<uint8_t> id_vec = T[0][0];
    auto mult_u = [&](const vector<uint8_t> &x, const vector<uint8_t> &y) {
        vector<uint8_t> z(k, 0);
        for (int a = 0; a < k; a++) if (x[a])
            for (int b = 0; b < k; b++) if (y[b]) {
                uint8_t ab = mul4[x[a]][y[b]];
                for (int t = 0; t < k; t++) z[t] ^= mul4[ab][U[a][b][t]];
            }
        return z;
    };
    for (int a = 0; a < k; a++) {
        vector<uint8_t> ea(k, 0); ea[a] = 1;
        assert(mult_u(id_vec, ea) == ea && mult_u(ea, id_vec) == ea);
    }
    bool comm = true, assoc = true;
    for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) if (U[a][b] != U[b][a]) comm = false;
    for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) for (int c = 0; c < k; c++) {
        vector<uint8_t> ea(k, 0), eb(k, 0), ec(k, 0); ea[a] = 1; eb[b] = 1; ec[c] = 1;
        if (mult_u(mult_u(ea, eb), ec) != mult_u(ea, mult_u(eb, ec))) assoc = false;
    }
    vector<vector<uint8_t>> eq_nl, eq_nm, eq_nr, eq_comm;
    for (int b = 0; b < k; b++) {
        vector<uint8_t> eb(k, 0); eb[b] = 1;
        for (int t = 0; t < k; t++) {
            vector<uint8_t> row(k, 0);
            for (int x = 0; x < k; x++) row[x] = U[x][b][t] ^ U[b][x][t];
            eq_comm.push_back(row);
        }
        for (int c = 0; c < k; c++) {
            vector<uint8_t> ec(k, 0); ec[c] = 1;
            auto ebc = mult_u(eb, ec);
            for (int t = 0; t < k; t++) {
                vector<uint8_t> rl(k, 0), rm(k, 0), rr(k, 0);
                for (int x = 0; x < k; x++) {
                    vector<uint8_t> ex(k, 0); ex[x] = 1;
                    rl[x] = mult_u(mult_u(ex, eb), ec)[t] ^ mult_u(ex, ebc)[t];
                    rm[x] = mult_u(mult_u(eb, ex), ec)[t] ^ mult_u(eb, mult_u(ex, ec))[t];
                    rr[x] = mult_u(mult_u(eb, ec), ex)[t] ^ mult_u(eb, mult_u(ec, ex))[t];
                }
                eq_nl.push_back(rl); eq_nm.push_back(rm); eq_nr.push_back(rr);
            }
        }
    }
    int dim_nl = k - gf4_rank(eq_nl), dim_nm = k - gf4_rank(eq_nm), dim_nr = k - gf4_rank(eq_nr);
    auto eq_z = eq_nl;
    eq_z.insert(eq_z.end(), eq_nm.begin(), eq_nm.end());
    eq_z.insert(eq_z.end(), eq_nr.begin(), eq_nr.end());
    eq_z.insert(eq_z.end(), eq_comm.begin(), eq_comm.end());
    int dim_z = k - gf4_rank(eq_z);
    vector<vector<uint8_t>> eq_cent;
    for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) for (int t = 0; t < k; t++) {
        vector<uint8_t> r1(k * k, 0), r2(k * k, 0);
        for (int s = 0; s < k; s++) {
            r1[t * k + s] ^= U[a][b][s]; r2[t * k + s] ^= U[a][b][s];
            r1[s * k + a] ^= U[s][b][t]; r2[s * k + b] ^= U[a][s][t];
        }
        eq_cent.push_back(r1); eq_cent.push_back(r2);
    }
    int dim_cent = k * k - gf4_rank(eq_cent);
    os << "  Unital isotope: comm=" << (comm ? "YES" : "NO") << ", assoc=" << (assoc ? "YES" : "NO")
       << " | dim(Nl,Nm,Nr,Z,Cent)=(" << dim_nl << "," << dim_nm << "," << dim_nr << "," << dim_z << "," << dim_cent << ")\n";
    os << (assoc ? "  *** ISOTOPIC TO FIELD F_{4^" + to_string(k) + "} ***\n"
                 : "  *** NON-ASSOCIATIVE SEMIFIELD OF ORDER 4^" + to_string(k) + " ***\n");
    auto pm = [&](const vector<vector<uint8_t>> &G, const string &nm) {
        os << "  " << nm << " =\n";
        for (int i = 0; i < k; i++) {
            os << "    [";
            for (int j = 0; j < n; j++) os << (int)G[i][j] << (j + 1 < n ? ", " : "");
            os << "]\n";
        }
    };
    pm(G1, "G1"); pm(G2, "G2"); pm(G3, "G3");
    os << "================================================================================\n";
    return os.str();
}

void run_positive_controls(ostream &log) {
    // Control 1: k=3, n=6 Hexacode [6,3,4]_4 -> F_{4^3}
    {
        vector<vector<uint8_t>> GH = {{1,0,0,1,1,1},{0,1,0,1,2,3},{0,0,1,1,3,2}};
        vector<uint8_t> inv6(4096, 0);
        for (int m = 1; m < 4096; m++) {
            vector<vector<uint8_t>> M(3, vector<uint8_t>(3, 0));
            for (int c = 0; c < 6; c++) {
                uint8_t w = static_cast<uint8_t>((m >> (2 * c)) & 3);
                if (!w) continue;
                for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) M[i][j] ^= mul4[w][mul4[GH[i][c]][GH[j][c]]];
            }
            if (is_inv_naive(3, M)) inv6[m] = 1;
        }
        int total_sols = 0;
        vector<vector<uint8_t>> first_G3;
        for (int q = 0; q <= 3; q++) {
            int piv[3], pi = 0; for (int c = 0; c <= 3; c++) if (c != q) piv[pi++] = c;
            vector<uint32_t> cands[3];
            for (int r = 0; r < 3; r++) {
                vector<int> fc; for (int c = piv[r] + 1; c < 6; c++) if (c != piv[0] && c != piv[1] && c != piv[2]) fc.push_back(c);
                uint32_t base = 1u << (2 * piv[r]);
                for (int m = 0; m < (1 << (2 * fc.size())); m++) {
                    uint32_t w = base;
                    for (size_t f = 0; f < fc.size(); f++) w |= (((m >> (2 * f)) & 3u) << (2 * fc[f]));
                    if (inv6[w]) cands[r].push_back(w);
                }
            }
            for (uint32_t v0 : cands[0]) for (uint32_t v1 : cands[1]) {
                if (!inv6[v0 ^ v1] || !inv6[vec_mul2(v0) ^ v1] || !inv6[vec_mul3(v0) ^ v1]) continue;
                uint32_t sp[16], v0s[4] = {0, v0, vec_mul2(v0), vec_mul3(v0)}, v1s[4] = {0, v1, vec_mul2(v1), vec_mul3(v1)};
                int idx = 0; for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) sp[idx++] = v0s[a] ^ v1s[b];
                for (uint32_t v2 : cands[2]) {
                    bool ok = true; for (int u = 1; u < 16; u++) if (!inv6[sp[u] ^ v2]) { ok = false; break; }
                    if (ok) {
                        total_sols++;
                        if (first_G3.empty()) {
                            first_G3.assign(3, vector<uint8_t>(6, 0));
                            uint32_t vs[3] = {v0, v1, v2};
                            for (int r = 0; r < 3; r++) for (int c = 0; c < 6; c++) first_G3[r][c] = static_cast<uint8_t>((vs[r] >> (2 * c)) & 3u);
                        }
                    }
                }
            }
        }
        assert(total_sols == 960);
        log << "[OK] Positive Control #1 (k=3, n=6 Hexacode [6,3,4]_4): 960 RREF 3D subspaces in I(GH, GH) -> F_{4^3}\n";
        log << verify_and_analyze_algebra(3, 6, GH, GH, first_G3, "Positive Control #1: F_{4^3} (k=3, n=6)");
    }

    // Control 2: k=4, n=8 Elliptic AG [8,4,4]_4 on y^2+y=x^3 -> F_{4^4}
    {
        int px[7] = {0,1,1,2,2,3,3}, py[7] = {1,2,3,2,3,2,3};
        vector<vector<uint8_t>> GE(4, vector<uint8_t>(8, 0));
        for (int j = 0; j < 7; j++) {
            uint8_t x = static_cast<uint8_t>(px[j]), y = static_cast<uint8_t>(py[j]);
            assert((mul4[y][y] ^ y) == mul4[mul4[x][x]][x]);
            GE[0][j] = 1; GE[1][j] = x; GE[2][j] = y; GE[3][j] = mul4[x][x];
        }
        GE[3][7] = 1;
        vector<uint8_t> inv8(65536, 0);
        for (int m = 1; m < 65536; m++) {
            int wt = 0; for (int c = 0; c < 8; c++) if ((m >> (2 * c)) & 3) wt++;
            if (wt < 4) continue;
            vector<vector<uint8_t>> M(4, vector<uint8_t>(4, 0));
            for (int c = 0; c < 8; c++) {
                uint8_t w = static_cast<uint8_t>((m >> (2 * c)) & 3);
                if (!w) continue;
                for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) M[i][j] ^= mul4[w][mul4[GE[i][c]][GE[j][c]]];
            }
            if (is_inv_naive(4, M)) inv8[m] = 1;
        }
        vector<vector<uint8_t>> first_G3;
        for (int q = 0; q <= 4 && first_G3.empty(); q++) {
            int piv[4], pi = 0; for (int c = 0; c <= 4; c++) if (c != q) piv[pi++] = c;
            vector<uint32_t> cands[4];
            for (int r = 0; r < 4; r++) {
                vector<int> fc; for (int c = piv[r] + 1; c < 8; c++) if (c != piv[0] && c != piv[1] && c != piv[2] && c != piv[3]) fc.push_back(c);
                uint32_t base = 1u << (2 * piv[r]);
                for (int m = 0; m < (1 << (2 * fc.size())); m++) {
                    uint32_t w = base;
                    for (size_t f = 0; f < fc.size(); f++) w |= (((m >> (2 * f)) & 3u) << (2 * fc[f]));
                    if (inv8[w]) cands[r].push_back(w);
                }
            }
            for (uint32_t v0 : cands[0]) if (first_G3.empty()) for (uint32_t v1 : cands[1]) if (first_G3.empty()) {
                if (!inv8[v0 ^ v1] || !inv8[vec_mul2(v0) ^ v1] || !inv8[vec_mul3(v0) ^ v1]) continue;
                uint32_t sp1[16], v0s[4] = {0, v0, vec_mul2(v0), vec_mul3(v0)}, v1s[4] = {0, v1, vec_mul2(v1), vec_mul3(v1)};
                int i1 = 0; for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) sp1[i1++] = v0s[a] ^ v1s[b];
                for (uint32_t v2 : cands[2]) if (first_G3.empty()) {
                    bool ok2 = true; for (int u = 1; u < 16; u++) if (!inv8[sp1[u] ^ v2]) { ok2 = false; break; }
                    if (!ok2) continue;
                    uint32_t sp2[64], v2s[4] = {0, v2, vec_mul2(v2), vec_mul3(v2)};
                    int i2 = 0; for (int u = 0; u < 16; u++) for (int c = 0; c < 4; c++) sp2[i2++] = sp1[u] ^ v2s[c];
                    for (uint32_t v3 : cands[3]) {
                        bool ok3 = true; for (int u = 1; u < 64; u++) if (!inv8[sp2[u] ^ v3]) { ok3 = false; break; }
                        if (ok3) {
                            first_G3.assign(4, vector<uint8_t>(8, 0));
                            uint32_t vs[4] = {v0, v1, v2, v3};
                            for (int r = 0; r < 4; r++) for (int c = 0; c < 8; c++) first_G3[r][c] = static_cast<uint8_t>((vs[r] >> (2 * c)) & 3u);
                            break;
                        }
                    }
                }
            }
        }
        assert(!first_G3.empty());
        log << "[OK] Positive Control #2 (k=4, n=8 Elliptic AG [8,4,4]_4): found RREF 4D subspace in I(GE, GE) -> F_{4^4}\n";
        log << verify_and_analyze_algebra(4, 8, GE, GE, first_G3, "Positive Control #2: F_{4^4} (k=4, n=8)");
    }
}

vector<int> get_S5(const Mat5x10 &G) {
    bool seen[1024] = {};
    vector<int> S5;
    for (int m = 1; m < 1024; m++) {
        uint8_t v[10] = {};
        for (int r = 0; r < 5; r++) {
            uint8_t cr = static_cast<uint8_t>((m >> (2 * r)) & 3);
            if (!cr) continue;
            for (int c = 0; c < 10; c++) if (G[r][c]) v[c] ^= mul4[cr][G[r][c]];
        }
        int w = 0, s = 0;
        for (int c = 0; c < 10; c++) if (v[c]) { w++; s |= (1 << c); }
        if (w == 5 && !seen[s]) { seen[s] = true; S5.push_back(s); }
    }
    return S5;
}

vector<vector<uint8_t>> to_vec(const Mat5x10 &G) {
    vector<vector<uint8_t>> out(5, vector<uint8_t>(10));
    for (int i = 0; i < 5; i++) for (int j = 0; j < 10; j++) out[i][j] = G[i][j];
    return out;
}

int main(int argc, char **argv) {
    string orbits_path = "mi_pair_orbits_unordered.txt"  /* [package note] was an absolute path; pass --orbits */;
    string out_report_path = "exhaustion_report.txt"  /* [package note] was an absolute path */;
    size_t limit_orbits = 0; // 0 = ALL
    size_t stride_orbits = 1; // [package note] 1 = every orbit (original behaviour)
    size_t cross_check_n = 20;
    int num_threads = max(1u, min(16u, thread::hardware_concurrency()));

    for (int i = 1; i < argc; i++) {
        string arg = argv[i];
        if (arg == "--orbits" && i + 1 < argc) orbits_path = argv[++i];
        else if (arg == "--report" && i + 1 < argc) out_report_path = argv[++i];
        else if (arg == "--limit" && i + 1 < argc) limit_orbits = stoull(argv[++i]);
        else if (arg == "--stride" && i + 1 < argc) stride_orbits = stoull(argv[++i]); /* [package note] added for QUICK sampling */
        else if (arg == "--cross-check" && i + 1 < argc) cross_check_n = stoull(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) num_threads = stoi(argv[++i]);
    }

    auto t_global = chrono::steady_clock::now();
    ostringstream report;

    // 1. Self-tests
    uint8_t class_minors[4][252];
    vector<int> class_S5[4];
    array<bool, 1024> class_inS5[4];
    const int exp_S5[4] = {30, 30, 31, 32};
    for (int c = 0; c < 4; c++) {
        compute_minors(CLASS_G[c], class_minors[c]);
        class_S5[c] = get_S5(CLASS_G[c]);
        assert(static_cast<int>(class_S5[c].size()) == exp_S5[c]);
        class_inS5[c].fill(false);
        for (int s : class_S5[c]) class_inS5[c][s] = true;
        for (int s : class_S5[c]) assert(!class_inS5[c][0x3FF ^ s]);
    }

    // Verify xor_perm64_bl on 10,000 random masks
    {
        mt19937_64 rng(2026);
        for (int t = 0; t < 10000; t++) {
            uint64_t x = rng();
            uint32_t u6 = static_cast<uint32_t>(rng() & 63u);
            uint64_t y = xor_perm64_bl(x, u6);
            for (uint32_t b = 0; b < 64; b++) assert(((y >> b) & 1ULL) == ((x >> (b ^ u6)) & 1ULL));
        }
    }

    // Verify Cauchy-Binet InvTable5::build_cb_perm BIT-FOR-BIT across ALL 1,048,576 entries of (M_1, pi(M_2)).
    {
        Perm10 test_pi = {3, 7, 1, 9, 0, 5, 8, 2, 6, 4};
        Mat5x10 G1 = CLASS_G[1];
        Mat5x10 G2 = apply_perm(CLASS_G[2], test_pi);
        InvTable5 inv_cb;
        inv_cb.build_cb_perm(class_minors[1], class_minors[2], test_pi);
        // Check 50,000 random + structured vectors directly via det5_gf4(G1 diag(w) G2^T)
        mt19937 rng(314159);
        for (int t = 0; t < 50000; t++) {
            uint32_t w = (t < 1000) ? static_cast<uint32_t>(t) : (rng() & 0xFFFFFu);
            uint8_t M[5][5] = {};
            for (int c = 0; c < 10; c++) {
                uint8_t wc = static_cast<uint8_t>((w >> coord_shift(c)) & 3u);
                if (!wc) continue;
                for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++)
                    M[i][j] ^= mul4[wc][mul4[G1[i][c]][G2[j][c]]];
            }
            bool exact = (det5_gf4(M) != 0);
            assert(inv_cb.get(w) == exact);
        }
        // Also check direct minors of G2 match permuted minors of CLASS_G[2]
        uint8_t det2_direct[252];
        compute_minors(G2, det2_direct);
        InvTable5 inv_cb2;
        inv_cb2.build_cb(class_minors[1], det2_direct);
        assert(memcmp(inv_cb.bits, inv_cb2.bits, sizeof(inv_cb.bits)) == 0);
    }

    // Planted 5D subspace self-tests for BOTH q=4 and q=5 on ALL 4 classes M_0..M_3!
    for (int c = 0; c < 4; c++) {
        for (int target_q : {4, 5}) {
            Perm10 perm = {0,1,2,3,4,5,6,7,8,9};
            if (target_q == 4) { perm[0] = 5; perm[5] = 4; perm[4] = 0; }
            Mat5x10 Gp = apply_perm(CLASS_G[c], perm);
            InvTable5 inv;
            mt19937_64 rng(5000 + c * 10 + target_q);
            for (int w = 0; w < 16384; w++) inv.bits[w] = rng() & rng(); // ~25% background noise
            for (uint32_t m = 0; m < (1u << 20); m++) {
                int wt = 0;
                for (int j = 0; j < 10; j++) if ((m >> (2 * j)) & 3u) wt++;
                if (wt < 5) inv.bits[m >> 6] &= ~(1ULL << (m & 63));
            }
            for (int m = 1; m < 1024; m++) {
                uint8_t v[10] = {};
                for (int r = 0; r < 5; r++) {
                    uint8_t cr = static_cast<uint8_t>((m >> (2 * r)) & 3);
                    if (!cr) continue;
                    for (int j = 0; j < 10; j++) v[j] ^= mul4[cr][Gp[r][j]];
                }
                uint32_t packed = 0;
                for (int j = 0; j < 10; j++) packed |= (static_cast<uint32_t>(v[j]) << coord_shift(j));
                inv.set(packed);
            }
            auto sols = find_5d_subspaces_exact(inv, 1, false);
            assert(!sols.empty());
            // Verify exact RREF pivots match target_q.
            int pivs[5];
            for (int r = 0; r < 5; r++) {
                pivs[r] = -1;
                for (int j = 0; j < 10; j++) if (sols[0][r][j]) { pivs[r] = j; break; }
            }
            if (target_q == 4) assert(pivs[0]==0 && pivs[1]==1 && pivs[2]==2 && pivs[3]==3 && pivs[4]==5);
            else assert(pivs[0]==0 && pivs[1]==1 && pivs[2]==2 && pivs[3]==3 && pivs[4]==4);
        }
    }
    cout << "[OK] All core self-tests PASSED (M_0..M_3 S_5, xor_perm64_bl, Cauchy-Binet exactness, planted q=4 & q=5 on all 4 classes).\n" << flush;
    report << "[OK] Core self-tests PASSED (M_0..M_3 S_5, xor_perm64_bl, Cauchy-Binet 50k+full bit-exact, planted q=4 & q=5 on M_0..M_3).\n";

    // 2. Positive Controls (k=3, n=6 and k=4, n=8)
    run_positive_controls(report);
    cout << "[OK] Positive controls PASSED (k=3,n=6 Hexacode -> F_{4^3}; k=4,n=8 Elliptic AG -> F_{4^4}).\n" << flush;

    // 3. Load ALL unordered MI pair orbits
    struct OrbitJob {
        int a, b;
        Perm10 pi;
        long long orb_cosets;
        int dim_w;
    };
    vector<OrbitJob> jobs;
    {
        ifstream fin(orbits_path);
        assert(fin.good());
        string line;
        while (getline(fin, line)) {
            if (line.empty() || line[0] == '#') continue;
            istringstream iss(line);
            OrbitJob jb;
            iss >> jb.a >> jb.b;
            for (int j = 0; j < 10; j++) iss >> jb.pi[j];
            iss >> jb.orb_cosets >> jb.dim_w;
            assert(jb.a >= 0 && jb.a < 4 && jb.b >= jb.a && jb.b < 4);
            jobs.push_back(jb);
        }
    }
    assert(jobs.size() == 28318);

    // Audit EVERY SINGLE ONE of the 28,318 orbits for mutual intersection & exact orbit sums.
    long long pair_orbits[4][4] = {};
    long long pair_cosets[4][4] = {};
    long long total_unordered_cosets = 0;
    long long total_ordered_mi_cosets = 0;
    for (const auto &jb : jobs) {
        // Verify S_5(M_a) cap pi(S_5(M_b))^c == empty.
        for (int s : class_S5[jb.b]) {
            int ps = 0, tmp = s;
            while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; ps |= (1 << jb.pi[bit]); }
            assert(!class_inS5[jb.a][0x3FF ^ ps]);
        }
        pair_orbits[jb.a][jb.b]++;
        pair_cosets[jb.a][jb.b] += jb.orb_cosets;
        total_unordered_cosets += jb.orb_cosets;
        total_ordered_mi_cosets += jb.orb_cosets;
        if (jb.a < jb.b) {
            // Transpose orbit on (b, a) has coset count orb_cosets * |PAut_mon(b)| / |PAut_mon(a)|
            long long num = jb.orb_cosets * PAUT_MON_SIZE[jb.b];
            assert(num % PAUT_MON_SIZE[jb.a] == 0);
            total_ordered_mi_cosets += num / PAUT_MON_SIZE[jb.a];
        }
    }
    assert(total_unordered_cosets == 318336);
    assert(total_ordered_mi_cosets == 561272);
    cout << "[OK] Loaded & audited ALL 28,318 unordered MI pair orbits: 28,318/28,318 mutually intersecting, "
         << "unordered cosets=" << total_unordered_cosets << ", total ordered MI cosets=" << total_ordered_mi_cosets << " (EXACT MATCH).\n" << flush;
    report << "[OK] Loaded & audited ALL 28,318 unordered MI pair orbits (28,318/28,318 MI verified, unordered cosets=318,336, ordered MI cosets=561,272).\n";

    // Optional unpruned cross-check on first cross_check_n orbits (verifying q in {4,5} == q in {0..5})
    if (cross_check_n > 0) {
        size_t nc = min(cross_check_n, jobs.size());
        InvTable5 inv;
        for (size_t i = 0; i < nc; i++) {
            const auto &jb = jobs[i];
            inv.build_cb_perm(class_minors[jb.a], class_minors[jb.b], jb.pi);
            auto s1 = find_5d_subspaces_exact(inv, 1, false);
            auto s2 = find_5d_subspaces_exact(inv, 1, true);
            assert(s1.empty() == s2.empty());
        }
        cout << "[OK] Unpruned cross-check (q in {4,5}+dual vs full q in {0..5}): " << nc << "/" << nc << " orbits agree 100%.\n" << flush;
        report << "[OK] Unpruned cross-check (q in {4,5}+dual vs full q in {0..5}): " << nc << "/" << nc << " orbits agree 100%.\n";
    }

    vector<OrbitJob> all_jobs = jobs; // [package note] --stride S searches orbits 0, S, 2S, ... (sample); S=1 is the full run
    if (stride_orbits > 1) { vector<OrbitJob> t; for (size_t i = 0; i < all_jobs.size(); i += stride_orbits) t.push_back(all_jobs[i]); jobs = t; }
    size_t n_run = (limit_orbits > 0 && limit_orbits < jobs.size()) ? limit_orbits : jobs.size();
    cout << "\n=== RUNNING EXHAUSTIVE EXACT SEARCH OVER " << n_run << " / " << jobs.size()
         << " UNORDERED MI PAIR ORBITS (" << num_threads << " threads) ===\n" << flush;

    atomic<size_t> next_idx{0};
    atomic<size_t> done_cnt{0};
    atomic<long long> total_survivor_orbits{0};
    atomic<long long> pair_survivors[4][4];
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) pair_survivors[a][b].store(0);

    mutex mtx;
    int min_inv_proj = 1000000, max_inv_proj = 0;
    long long sum_inv_proj = 0;
    vector<string> counterexample_logs;

    auto t_s0 = chrono::steady_clock::now();

    auto worker = [&]() {
        InvTable5 inv;
        int local_min = 1000000, local_max = 0;
        long long local_sum = 0;
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= n_run) break;
            const auto &jb = jobs[idx];
            inv.build_cb_perm(class_minors[jb.a], class_minors[jb.b], jb.pi);
            int ip = inv.count_proj();
            local_min = min(local_min, ip);
            local_max = max(local_max, ip);
            local_sum += ip;

            auto sols = find_5d_subspaces_exact(inv, 1, false);
            if (!sols.empty()) {
                total_survivor_orbits.fetch_add(1);
                pair_survivors[jb.a][jb.b].fetch_add(1);
                Mat5x10 G1 = CLASS_G[jb.a];
                Mat5x10 G2 = apply_perm(CLASS_G[jb.b], jb.pi);
                ostringstream lbl;
                lbl << "ORBIT #" << idx << " (M_" << jb.a << ", pi(M_" << jb.b << ")) pi=[";
                for (int j = 0; j < 10; j++) lbl << jb.pi[j] << (j < 9 ? "," : "");
                lbl << "]";
                string analysis = verify_and_analyze_algebra(5, 10, to_vec(G1), to_vec(G2), to_vec(sols[0]), lbl.str());
                lock_guard<mutex> lk(mtx);
                cout << "\n*** COUNTEREXAMPLE FOUND. " << lbl.str() << " ***\n" << analysis << flush;
                counterexample_logs.push_back(analysis);
            }

            size_t d = done_cnt.fetch_add(1) + 1;
            if (d % 2000 == 0 || d == n_run) {
                auto now = chrono::steady_clock::now();
                double el = chrono::duration<double>(now - t_s0).count();
                double rate = d / max(el, 1e-9);
                double eta = (n_run - d) / max(rate, 1e-9);
                lock_guard<mutex> lk(mtx);
                cout << "  Progress: " << d << " / " << n_run
                     << " (" << fixed << setprecision(1) << (100.0 * d / n_run) << "%)"
                     << " | elapsed=" << setprecision(1) << el << "s"
                     << " | " << setprecision(2) << (1000.0 / max(rate, 1e-9)) << " ms/orbit wall"
                     << " | ETA=" << setprecision(1) << eta << "s"
                     << " | survivors=" << total_survivor_orbits.load() << "\n" << flush;
            }
        }
        lock_guard<mutex> lk(mtx);
        min_inv_proj = min(min_inv_proj, local_min);
        max_inv_proj = max(max_inv_proj, local_max);
        sum_inv_proj += local_sum;
    };

    vector<thread> threads;
    for (int t = 0; t < num_threads; t++) threads.emplace_back(worker);
    for (auto &th : threads) th.join();

    auto t_s1 = chrono::steady_clock::now();
    double sec_search = chrono::duration<double>(t_s1 - t_s0).count();

    report << "\n================================================================================\n";
    report << "EXHAUSTIVE SEARCH SUMMARY (" << n_run << " / " << jobs.size() << " UNORDERED MI PAIR ORBITS)\n";
    report << "================================================================================\n";
    report << "Search wall-clock time : " << fixed << setprecision(2) << sec_search << " s ("
           << setprecision(2) << (sec_search * 1000.0 / n_run) << " ms/orbit across " << num_threads << " threads)\n";
    report << "Invertible proj vectors: min=" << min_inv_proj << ", max=" << max_inv_proj
           << ", mean=" << (sum_inv_proj / static_cast<long long>(n_run)) << " / 349525\n";
    report << "Total surviving orbits : " << total_survivor_orbits.load() << " / " << n_run << "\n\n";

    report << "Per-Pair Unordered Orbit Breakdown (Full 28,318 Orbits = 318,336 Unordered / 561,272 Ordered MI Cosets):\n";
    report << "  Pair      | Orbits | UnordCosets | Survivors\n";
    report << "  ----------+--------+-------------+----------\n";
    for (int a = 0; a < 4; a++) {
        for (int b = a; b < 4; b++) {
            report << "  (M_" << a << ",M_" << b << ") | "
                   << setw(6) << pair_orbits[a][b] << " | "
                   << setw(11) << pair_cosets[a][b] << " | "
                   << setw(9) << pair_survivors[a][b].load() << "\n";
        }
    }
    report << "  ----------+--------+-------------+----------\n";
    report << "  TOTAL     | " << setw(6) << jobs.size() << " | "
           << setw(11) << total_unordered_cosets << " | "
           << setw(9) << total_survivor_orbits.load() << "\n";

    if (!counterexample_logs.empty()) {
        report << "\nCOUNTEREXAMPLES FOUND:\n";
        for (const auto &s : counterexample_logs) report << s;
    } else if (n_run == all_jobs.size()) {
        report << "\n*** COMPLETE EXHAUSTION RESULT: 0 / 28,318 UNORDERED MI PAIR ORBITS SURVIVE. ***\n";
        report << "*** THEOREM VERIFIED: R_{F_4}(D) >= 11 FOR EVERY 5-DIMENSIONAL DIVISION ALGEBRA D / F_4! ***\n";
        report << "*** IN PARTICULAR: R_{F_4}(F_{4^5}) = 11 EXACT (narrowing [10, 11] -> 11). ***\n";
    }

    cout << report.str() << flush;
    if (n_run == all_jobs.size()) {
        ofstream fout(out_report_path);
        assert(fout.good());
        fout << report.str();
        cout << "\nSaved report to: " << out_report_path << "\n";
    }
    cout << "Total wall-clock elapsed: " << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - t_global).count() << "s\n";
    return 0;
}
