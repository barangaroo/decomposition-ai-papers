// =============================================================================
// MASTER SELF-CONTAINED VERIFIER FOR THEOREM: R_{F_2}(D) >= 22
//   (For every 8-dimensional division algebra D / F_2, in particular F_{2^8})
// =============================================================================
//
// Proves from first principles using 100% exact integer / GF(2) arithmetic (zero floats):
//   PART 1: Exhaustively proves [17, 9, 5]_2 exists (positive control) and [18, 10, 5]_2
//           does NOT exist => [20, 12, 5]_2 does not exist. Combined with the Universal
//           4-Set Covering Lemma for C_20 (verified over all 4,845 4-sets), any [21, 8, 8]_2
//           code with a zero coordinate (B_1 > 0) cannot belong to any mutually intersecting pair.
//   PART 2: Exhaustively classifies from scratch:
//           - All 47 inequivalent [13, 7, >= 4]_2 residual codes (using only trivial c0 = (1<<w0)-1 break),
//           - All 13 inequivalent [21, 8, >= 8]_2 codes (exact S_21 deduplication, 13 distinct invariant buckets),
//           - Exact MacWilliams dual weights B_1..B_5 and exact identity verification,
//           - Exact full automorphism groups Aut(C) for all 12 B_1=0 codes + Aut(C_20) (order 23,040),
//             verifying 100% of every group element preserves its code,
//           - Exact Aut(C_20)-orbit decomposition of all 255 codim-1 subcodes of C_20 (15+20+60+160=255).
//   PART 3: C_20 Codim-1 Non-Intersection Lemma:
//           Using exact GF(2) linear-rank / nullity-1 span propagation on {0..19} with Aut(C_20):
//           - Positive control: relaxed dim-7 (C_20, E_rel) finds verified 0-disjoint witness!
//           - Proves ALL 4 inequivalent codim-1 subcodes E subset C_20 cannot mutually intersect C_20.
//           - Corollary: no odd-odd pair (A, B) of C_20+1 extensions can intersect with pi(c_B) = c_A.
//   PART 4: Exhaustive Exact Exclusion of ALL 78 Unordered Pairs of the 12 B_1=0 [21, 8, 8]_2 Codes:
//           Using the unified exact 21-coord GF(2) linear-rank (W8) + nullity-1 (W9) propagator:
//           - 77 / 78 pairs proved EXACT UNSAT!
//           - The unique surviving pair (the doubly-even AG(2,3) code with itself, simultaneously a
//             built-in POSITIVE CONTROL!) is exhaustively enumerated: recovers ALL 7,776 distinct
//             mutually intersecting copies (22 Aut-orbits), verifying 0/65,025 disjoint pairs on each.
//   PART 5: Exhaustive 3-Mode Exclusion of the Unique 2-Mode Survivor:
//           Tests all 22 Aut-orbit representatives against all 7,776 copies -> 0 pairwise-intersecting
//           triples exist.
//
// CONCLUSION: Zero triples (C_1, C_2, C_3) of pairwise mutually intersecting binary linear
// [21, 8, >= 8]_2 codes exist => R_{F_2}(D) >= 22 for every 8D division algebra D / F_2.
//
// Build: clang++ -std=c++20 -O3 -march=native -Wall -Wextra -pthread verify_lb22_theorem.cpp -o verify_lb22_theorem
// Run:   ./verify_lb22_theorem [num_threads=15]
// =============================================================================
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <map>
#include <set>
#include <unordered_set>
#include <unordered_map>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
#include <cstring>
#include <cassert>
#include <functional>
#include <string>
using namespace std;

static constexpr uint32_t ALL20 = (1u << 20) - 1;
static constexpr uint32_t ALL21 = (1u << 21) - 1;
using Perm20 = array<int, 20>;
using Perm21 = array<int, 21>;

// =============================================================================
// PART 1: EXACT NONEXISTENCE OF [18, 10, 5]_2 (=> [20, 12, 5]_2 DOES NOT EXIST)
// =============================================================================
// A binary [n, n-8, >= 5]_2 code has an 8 x n parity-check matrix H = [I_8 | P]
// whose n columns in F_2^8 \ {0} are distinct with no 2, 3, or 4 summing to 0.
// Equivalently, choosing m = n - 8 columns of P (weight >= 4, pairwise dist >= 3,
// no 3 cols summing to weight <= 1, no 4 cols summing to 0).
static bool check_dual_d5_exists(int n, long long &out_nodes) {
    const int k_extra = n - 8; // 9 for [17,9,5], 10 for [18,10,5]
    // Precompute candidate columns of weight >= 4 in {1..255}
    vector<uint8_t> cands;
    for (int v = 1; v < 256; v++) if (__builtin_popcount(v) >= 4) cands.push_back((uint8_t)v);
    // Bitmask representation using 4 x uint64_t for {0..255}
    struct Mask256 {
        uint64_t w[4];
        inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
        inline void clr(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
        inline bool get(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
        inline int count_from(int start) const {
            int c = 0;
            for (int i = 0; i < 4; i++) {
                uint64_t m = w[i];
                int lo = i * 64, hi = lo + 63;
                if (hi < start) continue;
                if (lo < start) m &= (~0ULL << (start - lo));
                c += __builtin_popcountll(m);
            }
            return c;
        }
    };
    Mask256 init_av{{0, 0, 0, 0}};
    for (uint8_t v : cands) init_av.set(v);

    // Symmetry break on first column of P: WLOG col 0 has minimum weight w0 in {4..8},
    // normalized by S_8 to (1<<w0)-1!
    uint8_t chosen[16];
    long long nodes = 0;
    bool found = false;

    function<void(int, int, const Mask256 &)> dfs = [&](int depth, int min_v, const Mask256 &av) {
        if (found) return;
        nodes++;
        if (depth == k_extra) { found = true; return; }
        int need = k_extra - depth;
        if (av.count_from(min_v) < need) return;
        for (int wi = min_v >> 6; wi < 4; wi++) {
            uint64_t m = av.w[wi];
            if (wi == (min_v >> 6)) m &= (~0ULL << (min_v & 63));
            while (m && !found) {
                int x = (wi << 6) + __builtin_ctzll(m);
                m &= m - 1;
                Mask256 nav = av;
                // Ban x, dist <= 2 from x (so x^y has wt >= 3)
                nav.clr(x);
                for (int b1 = 0; b1 < 8; b1++) {
                    nav.clr(x ^ (1 << b1));
                    for (int b2 = b1 + 1; b2 < 8; b2++) nav.clr(x ^ (1 << b1) ^ (1 << b2));
                }
                // Ban x ^ chosen[a] and (x ^ chosen[a]) ^ e_b (so no 3 cols sum to wt <= 1)
                for (int a = 0; a < depth; a++) {
                    int s2 = x ^ chosen[a];
                    nav.clr(s2);
                    for (int b = 0; b < 8; b++) nav.clr(s2 ^ (1 << b));
                }
                // Ban x ^ chosen[a] ^ chosen[b] (so no 4 cols sum to 0)
                for (int a = 0; a < depth; a++)
                    for (int b = a + 1; b < depth; b++)
                        nav.clr(x ^ chosen[a] ^ chosen[b]);
                chosen[depth] = (uint8_t)x;
                dfs(depth + 1, x + 1, nav);
            }
        }
    };

    for (int w0 = 4; w0 <= 8 && !found; w0++) {
        uint8_t c0 = (uint8_t)((1u << w0) - 1u);
        Mask256 av1{{0, 0, 0, 0}};
        for (uint8_t v : cands) {
            if (__builtin_popcount(v) < w0) continue;
            if (__builtin_popcount(v ^ c0) < 3) continue;
            av1.set(v);
        }
        chosen[0] = c0;
        dfs(1, 1, av1);
    }
    out_nodes = nodes;
    return found;
}

// =============================================================================
// PART 2: EXHAUSTIVE CLASSIFICATION OF ALL [13, 7, >= 4]_2 & [21, 8, >= 8]_2 CODES
// =============================================================================
using Cap13 = array<uint8_t, 13>;

static array<uint32_t, 7> nullspace_13(const Cap13 &cols) {
    uint32_t H[6] = {};
    for (int r = 0; r < 6; r++)
        for (int c = 0; c < 13; c++)
            if ((cols[c] >> r) & 1) H[r] |= (1u << c);
    int piv_col[6], rk = 0;
    bool is_piv[13] = {};
    for (int c = 0; c < 13 && rk < 6; c++) {
        int pv = -1;
        for (int r = rk; r < 6; r++) if ((H[r] >> c) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(H[rk], H[pv]);
        for (int r = 0; r < 6; r++) if (r != rk && ((H[r] >> c) & 1)) H[r] ^= H[rk];
        piv_col[rk] = c; is_piv[c] = true; rk++;
    }
    assert(rk == 6);
    array<uint32_t, 7> basis;
    int bi = 0;
    for (int c = 0; c < 13; c++) {
        if (is_piv[c]) continue;
        uint32_t v = (1u << c);
        for (int r = 0; r < 6; r++) if ((H[r] >> c) & 1) v |= (1u << piv_col[r]);
        basis[bi++] = v;
    }
    assert(bi == 7);
    return basis;
}

struct Code13 {
    Cap13 cap;
    array<uint32_t, 7> G;
    array<uint32_t, 128> cw;
    array<int, 14> wd;
    vector<int> inv;
    uint64_t cap_mask;
    array<array<int, 3>, 13> col_sig;
};

static Code13 build_code13(const Cap13 &cap) {
    Code13 C;
    C.cap = cap;
    C.cap_mask = 0;
    for (uint8_t v : cap) C.cap_mask |= (1ULL << v);
    C.G = nullspace_13(cap);
    C.cw[0] = 0; C.wd.fill(0);
    for (int c = 0; c < 13; c++) C.col_sig[c] = {0, 0, 0};
    for (int m = 1; m < 128; m++) {
        int b = __builtin_ctz(m);
        C.cw[m] = C.cw[m ^ (1 << b)] ^ C.G[b];
        int w = __builtin_popcount(C.cw[m]);
        assert(w >= 4);
        C.wd[w]++;
        if (w >= 4 && w <= 6)
            for (int c = 0; c < 13; c++) if ((C.cw[m] >> c) & 1) C.col_sig[c][w - 4]++;
    }
    for (int i = 0; i < 14; i++) C.inv.push_back(C.wd[i]);
    for (int j = 0; j < 3; j++) {
        vector<int> s(13); for (int c = 0; c < 13; c++) s[c] = C.col_sig[c][j];
        sort(s.begin(), s.end());
        for (int x : s) C.inv.push_back(x);
    }
    return C;
}

static bool caps_equivalent(const Code13 &A, const Code13 &B) {
    if (A.inv != B.inv) return false;
    vector<uint8_t> check_at[6];
    for (int j = 6; j < 13; j++) check_at[31 - __builtin_clz(A.cap[j])].push_back(A.cap[j]);
    uint8_t img[6], span_piv[6] = {};
    uint64_t usedB = 0;
    function<bool(int)> dfs = [&](int k) -> bool {
        if (k == 6) return true;
        for (int b = 0; b < 13; b++) {
            if ((usedB >> b) & 1ULL) continue;
            if (B.col_sig[b] != A.col_sig[k]) continue;
            uint8_t v = B.cap[b], x = v; int np = -1;
            for (int bit = 5; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (span_piv[bit]) x ^= span_piv[bit]; else { np = bit; break; }
            }
            if (np == -1) continue;
            img[k] = v;
            bool ok = true;
            for (uint8_t comb : check_at[k]) {
                uint8_t mapped = 0; for (int i = 0; i <= k; i++) if ((comb >> i) & 1) mapped ^= img[i];
                if (!((B.cap_mask >> mapped) & 1ULL)) { ok = false; break; }
            }
            if (!ok) continue;
            span_piv[np] = x; usedB |= (1ULL << b);
            if (dfs(k + 1)) return true;
            usedB &= ~(1ULL << b); span_piv[np] = 0;
        }
        return false;
    };
    return dfs(0);
}

static vector<Code13> classify_all_13_7_4(long long &out_nodes, long long &out_raw) {
    vector<Cap13> raw_caps;
    uint8_t ch[7];
    long long nodes = 0;
    function<void(int, int, uint64_t)> dfs = [&](int depth, int min_v, uint64_t avail) {
        nodes++;
        if (depth == 7) {
            Cap13 cap;
            for (int i = 0; i < 6; i++) cap[i] = (1u << i);
            for (int i = 0; i < 7; i++) cap[6 + i] = ch[i];
            raw_caps.push_back(cap);
            return;
        }
        int need = 7 - depth;
        uint64_t mask = avail & (~0ULL << min_v);
        if (__builtin_popcountll(mask) < need) return;
        while (mask) {
            int x = __builtin_ctzll(mask); mask &= mask - 1;
            if (__builtin_popcountll(mask) < need - 1) break;
            uint64_t nav = avail;
            nav &= ~(1ULL << x);
            for (int b = 0; b < 6; b++) nav &= ~(1ULL << (x ^ (1 << b)));
            for (int i = 0; i < depth; i++) nav &= ~(1ULL << (x ^ ch[i]));
            ch[depth] = (uint8_t)x;
            dfs(depth + 1, x + 1, nav);
        }
    };
    // Trivially lossless symmetry break ONLY on minimum-weight column c0 = (1<<w0)-1!
    for (int w0 = 3; w0 <= 6; w0++) {
        uint8_t c0 = (uint8_t)((1u << w0) - 1u);
        uint64_t av0 = 0;
        for (int v = 1; v < 64; v++)
            if (__builtin_popcount(v) >= w0 && __builtin_popcount(v ^ c0) >= 2) av0 |= (1ULL << v);
        ch[0] = c0;
        dfs(1, 1, av0);
    }
    out_nodes = nodes;
    out_raw = (long long)raw_caps.size();
    map<vector<int>, vector<Code13>> buckets;
    vector<Code13> all13;
    for (const auto &cap : raw_caps) {
        Code13 C = build_code13(cap);
        auto &vec = buckets[C.inv];
        bool dup = false;
        for (const auto &ex : vec) if (caps_equivalent(C, ex)) { dup = true; break; }
        if (!dup) { vec.push_back(C); all13.push_back(C); }
    }
    return all13;
}

static long long comb_fn(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - i + 1) / i;
    return r;
}
static long long krawtchouk(int n, int k, int x) {
    long long s = 0;
    for (int j = 0; j <= k; j++) {
        long long t = comb_fn(x, j) * comb_fn(n - x, k - j);
        s += (j & 1) ? -t : t;
    }
    return s;
}

struct Code21 {
    int id = -1;
    array<uint32_t, 8> G;
    array<uint8_t, 21> cols;
    array<uint32_t, 256> cw;
    array<int, 22> wd;
    array<int, 6> B;
    array<array<int, 6>, 21> col_sig;
    vector<int> inv;
    array<int, 8> info_idx;
    array<uint8_t, 21> sys_cols;
    bool is_odd = false;
    vector<uint32_t> nz, w8, w9;
    vector<int> w8_of[21], w9_of[21];
    vector<vector<int>> duals; // D2, D3, D4
    vector<int> duals_of_pt[21];
    vector<uint8_t> cov4_w8; // W8 covering table for subsets of size <= 4
    uint32_t u2[21], u2_any;
    uint32_t u3[21][21], u3_pair[21], u3_any;
    uint32_t u4[21][21][21];
    int cov2 = 0, cov3 = 0;
    vector<Perm21> auts;
    vector<int> fixed_pts;
    vector<int> c20_punct_pts; // coordinates c such that puncturing at c gives C_20!
};

static Code21 build_code21(const array<uint32_t, 8> &G) {
    Code21 C;
    C.G = G;
    C.cw[0] = 0; C.wd.fill(0);
    for (int c = 0; c < 21; c++) {
        uint8_t col = 0;
        for (int r = 0; r < 8; r++) if ((G[r] >> c) & 1u) col |= (1u << r);
        C.cols[c] = col;
        C.col_sig[c] = {0, 0, 0, 0, 0, 0};
    }
    const int wmap[6] = {8, 9, 10, 12, 13, 14};
    for (int m = 1; m < 256; m++) {
        int b = __builtin_ctz(m);
        C.cw[m] = C.cw[m ^ (1 << b)] ^ G[b];
        int w = __builtin_popcount(C.cw[m]);
        assert(w >= 8);
        C.wd[w]++;
        C.nz.push_back(C.cw[m]);
        if (w & 1) C.is_odd = true;
        if (w == 8) {
            int idx = (int)C.w8.size(); C.w8.push_back(C.cw[m]);
            for (int c = 0; c < 21; c++) if ((C.cw[m] >> c) & 1u) C.w8_of[c].push_back(idx);
        } else if (w == 9) {
            int idx = (int)C.w9.size(); C.w9.push_back(C.cw[m]);
            for (int c = 0; c < 21; c++) if ((C.cw[m] >> c) & 1u) C.w9_of[c].push_back(idx);
        }
        for (int wi = 0; wi < 6; wi++)
            if (w == wmap[wi])
                for (int c = 0; c < 21; c++) if ((C.cw[m] >> c) & 1u) C.col_sig[c][wi]++;
    }
    // Exact MacWilliams B_0..B_5 + verify exact identity
    for (int k = 0; k <= 5; k++) {
        long long val = krawtchouk(21, k, 0);
        for (int w = 8; w <= 21; w++) if (C.wd[w]) val += (long long)C.wd[w] * krawtchouk(21, k, w);
        assert(val % 256 == 0);
        C.B[k] = (int)(val / 256);
    }
    long long lhs = 128LL * (7 * C.B[1] + 7 * C.B[2] + C.B[3] + C.B[4]);
    long long rhs = 128LL * 7 - 5LL * (C.wd[9] + C.wd[13]) + 128LL * C.wd[16] + 315LL * C.wd[17]
                  + 640LL * C.wd[18] + 1155LL * C.wd[19] + 1920LL * C.wd[20] + 3003LL * C.wd[21];
    assert(lhs == rhs);

    for (int w = 8; w <= 21; w++) C.inv.push_back(C.wd[w]);
    for (int k = 1; k <= 5; k++) C.inv.push_back(C.B[k]);
    vector<array<int, 6>> ss(C.col_sig.begin(), C.col_sig.end());
    sort(ss.begin(), ss.end());
    for (auto &s : ss) for (int x : s) C.inv.push_back(x);

    // Info set prioritizing rare col_sigs
    map<array<int, 6>, int> sf;
    for (int c = 0; c < 21; c++) sf[C.col_sig[c]]++;
    vector<int> ord(21); for (int c = 0; c < 21; c++) ord[c] = c;
    sort(ord.begin(), ord.end(), [&](int a, int b) {
        if (sf[C.col_sig[a]] != sf[C.col_sig[b]]) return sf[C.col_sig[a]] < sf[C.col_sig[b]];
        return C.col_sig[a] < C.col_sig[b];
    });
    uint32_t R[8]; for (int r = 0; r < 8; r++) R[r] = G[r];
    int rk = 0;
    for (int c : ord) {
        if (rk == 8) break;
        int pv = -1; for (int r = rk; r < 8; r++) if ((R[r] >> c) & 1u) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> c) & 1u)) R[r] ^= R[rk];
        C.info_idx[rk++] = c;
    }
    assert(rk == 8);
    for (int c = 0; c < 21; c++) {
        uint8_t col = 0; for (int r = 0; r < 8; r++) if ((R[r] >> c) & 1u) col |= (1u << r);
        C.sys_cols[c] = col;
    }
    // W8 cov2 and cov3
    bool c2[21][21] = {}, c3[21][21][21] = {};
    for (uint32_t u : C.w8) {
        int b[8], nb = 0;
        for (int c = 0; c < 21; c++) if ((u >> c) & 1u) b[nb++] = c;
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++) {
                c2[b[i]][b[j]] = true;
                for (int k = j + 1; k < 8; k++) c3[b[i]][b[j]][b[k]] = true;
            }
    }
    for (int i = 0; i < 21; i++)
        for (int j = i + 1; j < 21; j++) {
            if (c2[i][j]) C.cov2++;
            for (int k = j + 1; k < 21; k++) if (c3[i][j][k]) C.cov3++;
        }
    // Check which coordinates puncture C to C_20 ([20,8,8] doubly-even, A8=130, A12=120, A16=5)
    for (int c = 0; c < 21; c++) {
        uint32_t mask = ALL21 ^ (1u << c);
        int w8c = 0, w12c = 0, w16c = 0; bool ok = true;
        for (uint32_t u : C.nz) {
            int w = __builtin_popcount(u & mask);
            if (w == 8) w8c++; else if (w == 12) w12c++; else if (w == 16) w16c++;
            else { ok = false; break; }
        }
        if (ok && w8c == 130 && w12c == 120 && w16c == 5) C.c20_punct_pts.push_back(c);
    }
    return C;
}

static bool codes21_equivalent(const Code21 &A, const Code21 &B) {
    if (A.inv != B.inv) return false;
    int cntB[256] = {}; for (int c = 0; c < 21; c++) cntB[B.cols[c]]++;
    vector<pair<uint8_t, int>> chk[8];
    bool is_info[21] = {}; for (int i = 0; i < 8; i++) is_info[A.info_idx[i]] = true;
    int zA = 0;
    for (int c = 0; c < 21; c++) {
        if (is_info[c]) continue;
        uint8_t sc = A.sys_cols[c];
        if (sc == 0) { zA++; continue; }
        chk[31 - __builtin_clz(sc)].push_back({sc, c});
    }
    if (cntB[0] != zA) return false;
    uint8_t img[8], piv[8] = {};
    uint32_t usedB = 0; int used_val[256] = {};
    function<bool(int)> dfs = [&](int k) -> bool {
        if (k == 8) return true;
        int ca = A.info_idx[k];
        for (int b = 0; b < 21; b++) {
            if ((usedB >> b) & 1u) continue;
            if (B.col_sig[b] != A.col_sig[ca]) continue;
            uint8_t v = B.cols[b];
            bool dup_v = false;
            for (int b2 = 0; b2 < b; b2++)
                if (!((usedB >> b2) & 1u) && B.cols[b2] == v && B.col_sig[b2] == A.col_sig[ca]) { dup_v = true; break; }
            if (dup_v) continue;
            uint8_t x = v; int np = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (piv[bit]) x ^= piv[bit]; else { np = bit; break; }
            }
            if (np == -1) continue;
            img[k] = v; used_val[v]++;
            if (used_val[v] > cntB[v]) { used_val[v]--; continue; }
            vector<uint8_t> added; bool ok = true;
            for (auto &[sc, ac] : chk[k]) {
                uint8_t m = 0; for (int i = 0; i <= k; i++) if ((sc >> i) & 1) m ^= img[i];
                if (used_val[m] + 1 > cntB[m]) { ok = false; break; }
                used_val[m]++; added.push_back(m);
            }
            if (!ok) { for (uint8_t m : added) used_val[m]--; used_val[v]--; continue; }
            piv[np] = x; usedB |= (1u << b);
            if (dfs(k + 1)) return true;
            usedB &= ~(1u << b); piv[np] = 0;
            for (uint8_t m : added) used_val[m]--; used_val[v]--;
        }
        return false;
    };
    return dfs(0);
}

static array<uint32_t, 7> good_basis_13(const Code13 &R) {
    vector<uint32_t> cws(R.cw.begin() + 1, R.cw.end());
    sort(cws.begin(), cws.end(), [](uint32_t a, uint32_t b) { return __builtin_popcount(a) < __builtin_popcount(b); });
    array<uint32_t, 7> bas; uint32_t span[128] = {0}; int rk = 0;
    while (rk < 7) {
        int bw = 100, bw4 = -1; uint32_t bv = 0; int csz = 1 << rk;
        for (uint32_t v : cws) {
            bool in = false; for (int m = 0; m < csz; m++) if (span[m] == v) { in = true; break; }
            if (in) continue;
            int w = __builtin_popcount(v); if (w > bw) break;
            int w4 = 0;
            for (int m = 0; m < csz; m++) {
                int nw = __builtin_popcount(span[m] ^ v);
                if (nw == 4) w4 += 10; else if (nw == 5) w4 += 2;
            }
            if (w < bw || (w == bw && w4 > bw4)) { bw = w; bw4 = w4; bv = v; }
        }
        bas[rk] = bv;
        for (int m = 0; m < csz; m++) span[csz | m] = span[m] ^ bv;
        rk++;
    }
    return bas;
}

static vector<Code21> classify_all_21_8_8(const vector<Code13> &all13, long long &out_nodes, long long &out_raw) {
    map<vector<int>, vector<Code21>> buckets;
    vector<Code21> all21;
    long long tot_nodes = 0, tot_raw = 0;
    for (const auto &R : all13) {
        auto b7 = good_basis_13(R);
        uint32_t cw_r[128] = {}; uint8_t wr[128] = {};
        for (int m = 1; m < 128; m++) {
            int b = __builtin_ctz(m); cw_r[m] = cw_r[m ^ (1 << b)] ^ b7[b]; wr[m] = (uint8_t)__builtin_popcount(cw_r[m]);
        }
        assert(wr[1] == 4);
        uint8_t cw_l[128] = {};
        array<uint32_t, 8> curG; curG[0] = 0xFFu;
        auto is_valid = [&](int r, uint8_t lv) -> bool {
            int prev = 1 << r;
            for (int m = 0; m < prev; m++) {
                int w_r = wr[prev | m];
                if (w_r >= 8) continue;
                int wl = __builtin_popcount(cw_l[m] ^ lv);
                if (wl + w_r < 8 || (8 - wl) + w_r < 8) return false;
            }
            return true;
        };
        function<void(int)> bt = [&](int r) {
            tot_nodes++;
            if (r == 7) {
                tot_raw++;
                Code21 C = build_code21(curG);
                auto &vec = buckets[C.inv];
                bool dup = false;
                for (const auto &ex : vec) if (codes21_equivalent(C, ex)) { dup = true; break; }
                if (!dup) { C.id = (int)all21.size(); vec.push_back(C); all21.push_back(C); }
                return;
            }
            int prev = 1 << r;
            for (int lv = 0; lv < 128; lv++) {
                if (!is_valid(r, (uint8_t)lv)) continue;
                for (int m = 0; m < prev; m++) cw_l[prev | m] = cw_l[m] ^ (uint8_t)lv;
                curG[r + 1] = ((uint32_t)lv) | (b7[r] << 8);
                bt(r + 1);
            }
        };
        // Lossless S_7 symmetry breaking on left rows a_0, a_1, a_2 (bit 7 = 0 fixed via row 0 = 0xFF)
        cw_l[1] = 0x0F; curG[1] = 0x0Fu | (b7[0] << 8);
        for (int lo1 = 0; lo1 <= 4; lo1++) {
            for (int hi1 = 0; hi1 <= 3; hi1++) {
                uint8_t a1 = (uint8_t)(((1u << lo1) - 1u) | (((1u << hi1) - 1u) << 4));
                if (!is_valid(1, a1)) continue;
                cw_l[2] = a1; cw_l[3] = 0x0F ^ a1;
                curG[2] = ((uint32_t)a1) | (b7[1] << 8);
                int sz[4] = {lo1, 4 - lo1, hi1, 3 - hi1};
                int st[4] = {0, lo1, 4, 4 + hi1};
                for (int c0 = 0; c0 <= sz[0]; c0++)
                for (int c1 = 0; c1 <= sz[1]; c1++)
                for (int c2 = 0; c2 <= sz[2]; c2++)
                for (int c3 = 0; c3 <= sz[3]; c3++) {
                    uint8_t a2 = 0; int cs[4] = {c0, c1, c2, c3};
                    for (int blk = 0; blk < 4; blk++)
                        for (int t = 0; t < cs[blk]; t++) a2 |= (1u << (st[blk] + t));
                    if (!is_valid(2, a2)) continue;
                    for (int m = 0; m < 4; m++) cw_l[4 | m] = cw_l[m] ^ a2;
                    curG[3] = ((uint32_t)a2) | (b7[2] << 8);
                    bt(3);
                }
            }
        }
    }
    assert(buckets.size() == all21.size());
    out_nodes = tot_nodes; out_raw = tot_raw;
    return all21;
}

// Compute and 100%-verify full Aut(C) for a B_1 = 0 [21, 8, 8]_2 code (handles B_2 > 0 properly!)
static void compute_and_verify_aut21(Code21 &C) {
    assert(C.B[1] == 0);
    // Group columns of C by their 8-bit value
    vector<int> val_idxs[256];
    for (int c = 0; c < 21; c++) val_idxs[C.cols[c]].push_back(c);

    bool is_info[21] = {}; for (int i = 0; i < 8; i++) is_info[C.info_idx[i]] = true;
    vector<pair<uint8_t, int>> chk[8];
    for (int c = 0; c < 21; c++) if (!is_info[c]) {
        uint8_t sc = C.sys_cols[c];
        chk[31 - __builtin_clz(sc)].push_back({sc, c});
    }
    uint8_t img[8], piv[8] = {};
    int used_cnt[256] = {};
    vector<Perm21> auts;

    // Map each info_idx[k] -> target column index, then expand multiplicities of equal columns!
    // Even simpler: assign an explicit target column index p[c] for every column c!
    Perm21 cur_p;
    uint32_t used_col = 0;
    function<void(int)> dfs = [&](int k) {
        if (k == 8) { auts.push_back(cur_p); return; }
        int ca = C.info_idx[k];
        for (int b = 0; b < 21; b++) {
            if ((used_col >> b) & 1u) continue;
            if (C.col_sig[b] != C.col_sig[ca]) continue;
            uint8_t v = C.cols[b], x = v; int np = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (piv[bit]) x ^= piv[bit]; else { np = bit; break; }
            }
            if (np == -1) continue;
            img[k] = v;
            cur_p[ca] = b;
            used_col |= (1u << b); used_cnt[v]++;

            // Assign all non-info columns in chk[k] (handle multiplicity up to 2 via tiny recursion)
            const auto &ck = chk[k];
            function<void(size_t)> assign_chk = [&](size_t ci) {
                if (ci == ck.size()) {
                    piv[np] = x;
                    dfs(k + 1);
                    piv[np] = 0;
                    return;
                }
                auto [sc, ac] = ck[ci];
                uint8_t m = 0; for (int i = 0; i <= k; i++) if ((sc >> i) & 1) m ^= img[i];
                for (int tb : val_idxs[m]) {
                    if ((used_col >> tb) & 1u) continue;
                    cur_p[ac] = tb;
                    used_col |= (1u << tb);
                    assign_chk(ci + 1);
                    used_col &= ~(1u << tb);
                }
            };
            assign_chk(0);
            used_cnt[v]--; used_col &= ~(1u << b);
        }
    };
    dfs(0);
    // Verify 100% of elements preserve C!
    unordered_set<uint32_t> cw_set(C.nz.begin(), C.nz.end());
    for (const auto &p : auts) {
        uint32_t seen = 0;
        for (int c = 0; c < 21; c++) seen |= (1u << p[c]);
        assert(seen == ALL21);
        for (int r = 0; r < 8; r++) {
            uint32_t v = C.G[r], pv = 0;
            while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << p[j]); }
            assert(cw_set.count(pv) == 1);
        }
    }
    C.auts = std::move(auts);
    C.fixed_pts.clear();
    for (int c = 0; c < 21; c++) {
        bool fx = true; for (const auto &g : C.auts) if (g[c] != c) { fx = false; break; }
        if (fx) C.fixed_pts.push_back(c);
    }
    // Precompute exact D2, D3, D4 dual words & W8 covering tables (u2, u3, u4)
    C.duals.clear();
    for (int c = 0; c < 21; c++) C.duals_of_pt[c].clear();
    for (int a = 0; a < 21; a++)
    for (int b = a + 1; b < 21; b++) {
        uint8_t x2 = C.cols[a] ^ C.cols[b];
        if (x2 == 0) C.duals.push_back({a, b});
        for (int c = b + 1; c < 21; c++) {
            uint8_t x3 = x2 ^ C.cols[c];
            if (x3 == 0) C.duals.push_back({a, b, c});
            for (int d = c + 1; d < 21; d++)
                if ((x3 ^ C.cols[d]) == 0) C.duals.push_back({a, b, c, d});
        }
    }
    for (size_t di = 0; di < C.duals.size(); di++)
        for (int x : C.duals[di]) C.duals_of_pt[x].push_back((int)di);
    C.cov4_w8.assign(1u << 21, 0);
    for (uint32_t u : C.w8) {
        int bits[8], nb = 0;
        for (int k = 0; k < 21; k++) if ((u >> k) & 1u) bits[nb++] = k;
        for (int a = 0; a < 8; a++)
        for (int b = a + 1; b < 8; b++) {
            uint32_t m2 = (1u << bits[a]) | (1u << bits[b]); C.cov4_w8[m2] = 1;
            for (int c = b + 1; c < 8; c++) {
                uint32_t m3 = m2 | (1u << bits[c]); C.cov4_w8[m3] = 1;
                for (int d = c + 1; d < 8; d++) C.cov4_w8[m3 | (1u << bits[d])] = 1;
            }
        }
    }
    C.u2_any = C.u3_any = 0;
    memset(C.u2, 0, sizeof(C.u2)); memset(C.u3, 0, sizeof(C.u3));
    memset(C.u3_pair, 0, sizeof(C.u3_pair)); memset(C.u4, 0, sizeof(C.u4));
    for (int a = 0; a < 21; a++)
    for (int b = 0; b < 21; b++) if (b != a) {
        if (!C.cov4_w8[(1u << a) | (1u << b)]) { C.u2[a] |= (1u << b); C.u2_any |= (1u << a); }
        for (int c = 0; c < 21; c++) if (c != a && c != b) {
            if (!C.cov4_w8[(1u << a) | (1u << b) | (1u << c)]) {
                C.u3[a][b] |= (1u << c); C.u3_pair[a] |= (1u << b); C.u3_any |= (1u << a);
            }
            for (int d = 0; d < 21; d++) if (d != a && d != b && d != c)
                if (!C.cov4_w8[(1u << a) | (1u << b) | (1u << c) | (1u << d)]) C.u4[a][b][c] |= (1u << d);
        }
    }
}

// =============================================================================
// PART 3: C_20 CODIMENSION-1 NON-INTERSECTION LEMMA
// =============================================================================
struct OddCode20 {
    int orig_id;
    int punct_pt;
    array<uint32_t, 8> G20;
    array<uint8_t, 20> c20_cols, ev_cols;
    vector<uint32_t> c20_nz, ev_nz, w8_c20, w8_ev;
    vector<int> w8_c20_of[20], w8_ev_of[20];
    int ev_d4_deg[20];
    vector<Perm20> aut_c20;
};

static vector<Perm20> compute_and_verify_aut_c20(const array<uint32_t, 8> &G20, const array<uint8_t, 20> &cols20, const vector<uint32_t> &c20_nz) {
    uint32_t R[8]; for (int r = 0; r < 8; r++) R[r] = G20[r];
    int rk = 0; bool is_info[20] = {};
    for (int c = 0; c < 20 && rk < 8; c++) {
        int pv = -1; for (int r = rk; r < 8; r++) if ((R[r] >> c) & 1u) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> c) & 1u)) R[r] ^= R[rk];
        is_info[c] = true; rk++;
    }
    assert(rk == 8);
    array<uint8_t, 20> sys{};
    for (int c = 0; c < 20; c++) {
        uint8_t v = 0; for (int r = 0; r < 8; r++) if ((R[r] >> c) & 1u) v |= (1u << r);
        sys[c] = v;
    }
    int v2i[256]; fill(v2i, v2i + 256, -1);
    for (int c = 0; c < 20; c++) { assert(v2i[cols20[c]] == -1); v2i[cols20[c]] = c; }
    vector<pair<uint8_t, int>> chk[8];
    for (int c = 0; c < 20; c++) if (!is_info[c]) chk[31 - __builtin_clz(sys[c])].push_back({sys[c], c});
    uint8_t img[8], piv[8] = {}; uint32_t used = 0;
    vector<Perm20> auts;
    function<void(int)> dfs = [&](int k) {
        if (k == 8) {
            Perm20 p;
            for (int c = 0; c < 20; c++) {
                uint8_t sc = sys[c], m = 0;
                for (int i = 0; i < 8; i++) if ((sc >> i) & 1) m ^= img[i];
                p[c] = v2i[m];
            }
            auts.push_back(p);
            return;
        }
        for (int b = 0; b < 20; b++) {
            if ((used >> b) & 1u) continue;
            uint8_t v = cols20[b], x = v; int np = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (piv[bit]) x ^= piv[bit]; else { np = bit; break; }
            }
            if (np == -1) continue;
            img[k] = v; bool ok = true;
            for (auto &[sc, ac] : chk[k]) {
                uint8_t m = 0; for (int i = 0; i <= k; i++) if ((sc >> i) & 1) m ^= img[i];
                if (v2i[m] == -1) { ok = false; break; }
            }
            if (!ok) continue;
            piv[np] = x; used |= (1u << b); dfs(k + 1); used &= ~(1u << b); piv[np] = 0;
        }
    };
    dfs(0);
    assert(auts.size() == 23040);
    unordered_set<uint32_t> cset(c20_nz.begin(), c20_nz.end());
    for (const auto &p : auts) {
        for (int r = 0; r < 8; r++) {
            uint32_t v = G20[r], pv = 0;
            while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << p[j]); }
            assert(cset.count(pv) == 1);
        }
    }
    return auts;
}

static OddCode20 extract_odd_code20(const Code21 &C, int punct_pt) {
    OddCode20 O; O.orig_id = C.id; O.punct_pt = punct_pt;
    auto drop_bit = [&](uint32_t v) -> uint32_t {
        uint32_t lo = v & ((1u << punct_pt) - 1u);
        uint32_t hi = (v >> (punct_pt + 1)) << punct_pt;
        return lo | hi;
    };
    for (int r = 0; r < 8; r++) O.G20[r] = drop_bit(C.G[r]);
    O.c20_cols.fill(0);
    for (int r = 0; r < 8; r++) for (int c = 0; c < 20; c++) if ((O.G20[r] >> c) & 1u) O.c20_cols[c] |= (1u << r);
    for (uint32_t u : C.nz) {
        uint32_t v20 = drop_bit(u);
        O.c20_nz.push_back(v20);
        if (__builtin_popcount(v20) == 8) {
            int idx = (int)O.w8_c20.size(); O.w8_c20.push_back(v20);
            for (int c = 0; c < 20; c++) if ((v20 >> c) & 1u) O.w8_c20_of[c].push_back(idx);
        }
        if (!((u >> punct_pt) & 1u)) {
            O.ev_nz.push_back(v20);
            if (__builtin_popcount(v20) == 8) {
                int idx = (int)O.w8_ev.size(); O.w8_ev.push_back(v20);
                for (int c = 0; c < 20; c++) if ((v20 >> c) & 1u) O.w8_ev_of[c].push_back(idx);
            }
        }
    }
    assert(O.c20_nz.size() == 255 && O.w8_c20.size() == 130 && O.ev_nz.size() == 127);
    vector<uint32_t> bas;
    for (uint32_t v : O.ev_nz) {
        uint32_t x = v; for (uint32_t b : bas) if ((x ^ b) < x) x ^= b;
        if (x) { bas.push_back(x); sort(bas.begin(), bas.end(), greater<uint32_t>()); }
    }
    assert(bas.size() == 7);
    O.ev_cols.fill(0);
    for (int r = 0; r < 7; r++) for (int c = 0; c < 20; c++) if ((bas[r] >> c) & 1u) O.ev_cols[c] |= (1u << r);
    memset(O.ev_d4_deg, 0, sizeof(O.ev_d4_deg));
    for (int a = 0; a < 20; a++)
    for (int b = a + 1; b < 20; b++) {
        uint8_t x2 = O.ev_cols[a] ^ O.ev_cols[b];
        if (x2 == 0) { O.ev_d4_deg[a] += 20; O.ev_d4_deg[b] += 20; }
        for (int c = b + 1; c < 20; c++) {
            uint8_t x3 = x2 ^ O.ev_cols[c];
            if (x3 == 0) { O.ev_d4_deg[a] += 5; O.ev_d4_deg[b] += 5; O.ev_d4_deg[c] += 5; }
            for (int d = c + 1; d < 20; d++)
                if ((x3 ^ O.ev_cols[d]) == 0) { O.ev_d4_deg[a]++; O.ev_d4_deg[b]++; O.ev_d4_deg[c]++; O.ev_d4_deg[d]++; }
        }
    }
    O.aut_c20 = compute_and_verify_aut_c20(O.G20, O.c20_cols, O.c20_nz);
    return O;
}

struct State20 {
    int8_t pi[20], inv[20];
    uint32_t domB[20], domA[20], placedB, placedA;
    int placed;
};

static inline bool rB20(State20 &st, int uj, uint32_t allow, pair<int, int> *q, int &qt) {
    uint32_t nd = st.domB[uj] & allow; if (!nd) return false;
    if (nd != st.domB[uj]) {
        uint32_t diff = st.domB[uj] ^ nd; st.domB[uj] = nd;
        while (diff) {
            int ri = __builtin_ctz(diff); diff &= diff - 1;
            if (st.inv[ri] == -1 && ((st.domA[ri] >> uj) & 1u)) {
                st.domA[ri] &= ~(1u << uj); if (!st.domA[ri]) return false;
                if (__builtin_popcount(st.domA[ri]) == 1) q[qt++] = {__builtin_ctz(st.domA[ri]), ri};
            }
        }
        if (__builtin_popcount(nd) == 1) q[qt++] = {uj, __builtin_ctz(nd)};
    }
    return true;
}
static inline bool rA20(State20 &st, int ui, uint32_t allow, pair<int, int> *q, int &qt) {
    uint32_t nd = st.domA[ui] & allow; if (!nd) return false;
    if (nd != st.domA[ui]) {
        uint32_t diff = st.domA[ui] ^ nd; st.domA[ui] = nd;
        while (diff) {
            int rj = __builtin_ctz(diff); diff &= diff - 1;
            if (st.pi[rj] == -1 && ((st.domB[rj] >> ui) & 1u)) {
                st.domB[rj] &= ~(1u << ui); if (!st.domB[rj]) return false;
                if (__builtin_popcount(st.domB[rj]) == 1) q[qt++] = {rj, __builtin_ctz(st.domB[rj])};
            }
        }
        if (__builtin_popcount(nd) == 1) q[qt++] = {__builtin_ctz(nd), ui};
    }
    return true;
}

static bool assign20(const OddCode20 &O, State20 &st, int js, int is) {
    pair<int, int> q[128]; int qh = 0, qt = 0; q[qt++] = {js, is};
    while (qh < qt) {
        assert(qt < 128);
        auto [j, i] = q[qh++];
        if (st.pi[j] != -1) { if (st.pi[j] != i) return false; continue; }
        if (st.inv[i] != -1) { if (st.inv[i] != j) return false; continue; }
        if (!((st.domB[j] >> i) & 1u) || !((st.domA[i] >> j) & 1u)) return false;
        st.pi[j] = i; st.inv[i] = j; st.domB[j] = (1u << i); st.domA[i] = (1u << j);
        st.placedB |= (1u << j); st.placedA |= (1u << i); st.placed++;
        for (int j2 = 0; j2 < 20; j2++) if (st.pi[j2] == -1 && ((st.domB[j2] >> i) & 1u)) {
            st.domB[j2] &= ~(1u << i); if (!st.domB[j2]) return false;
            if (__builtin_popcount(st.domB[j2]) == 1) q[qt++] = {j2, __builtin_ctz(st.domB[j2])};
        }
        for (int i2 = 0; i2 < 20; i2++) if (st.inv[i2] == -1 && ((st.domA[i2] >> j) & 1u)) {
            st.domA[i2] &= ~(1u << j); if (!st.domA[i2]) return false;
            if (__builtin_popcount(st.domA[i2]) == 1) q[qt++] = {__builtin_ctz(st.domA[i2]), i2};
        }
        for (int vi : O.w8_ev_of[j]) {
            uint32_t v = O.w8_ev[vi], pm = v & st.placedB;
            if (__builtin_popcount(pm) < 3) continue;
            uint8_t piv[8] = {}; uint32_t m = pm;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint8_t val = O.c20_cols[st.pi[x]];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                if (!val) return false;
            }
            uint32_t unp = v ^ pm; if (!unp) continue;
            uint32_t cand = 0, um = unp;
            while (um) { int uj = __builtin_ctz(um); um &= um - 1; cand |= st.domB[uj]; }
            uint32_t forb = 0;
            while (cand) {
                int i2 = __builtin_ctz(cand); cand &= cand - 1;
                uint8_t val = O.c20_cols[i2];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                if (!val) forb |= (1u << i2);
            }
            if (forb) {
                uint32_t allow = (~forb) & ALL20; um = unp;
                while (um) { int uj = __builtin_ctz(um); um &= um - 1; if (st.domB[uj] & forb) if (!rB20(st, uj, allow, q, qt)) return false; }
            }
        }
        for (int ui_idx : O.w8_c20_of[i]) {
            uint32_t u = O.w8_c20[ui_idx], pm = u & st.placedA;
            if (__builtin_popcount(pm) < 2) continue;
            uint8_t piv[7] = {}; int nullity = 0; uint32_t m = pm;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint8_t val = O.ev_cols[st.inv[x]];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                if (!val) { if (++nullity >= 2) return false; }
            }
            if (nullity == 1) {
                uint32_t unp = u ^ pm; if (!unp) continue;
                uint32_t cand = 0, um = unp;
                while (um) { int ui = __builtin_ctz(um); um &= um - 1; cand |= st.domA[ui]; }
                uint32_t forb = 0;
                while (cand) {
                    int j2 = __builtin_ctz(cand); cand &= cand - 1;
                    uint8_t val = O.ev_cols[j2];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                    if (!val) forb |= (1u << j2);
                }
                if (forb) {
                    uint32_t allow = (~forb) & ALL20; um = unp;
                    while (um) { int ui = __builtin_ctz(um); um &= um - 1; if (st.domA[ui] & forb) if (!rA20(st, ui, allow, q, qt)) return false; }
                }
            }
        }
    }
    return true;
}

static bool solve_c20_codim1(const OddCode20 &O, int n_threads, long long &out_nodes) {
    State20 init; memset(init.pi, -1, 20); memset(init.inv, -1, 20);
    init.placed = 0; init.placedB = init.placedA = 0;
    for (int k = 0; k < 20; k++) init.domB[k] = init.domA[k] = ALL20;
    auto filter_G = [](const State20 &st, const vector<Perm20> &G_stab) {
        vector<Perm20> Gn;
        for (const auto &g : G_stab) {
            bool ok = true; for (int i = 0; i < 20; i++) if (st.inv[i] != -1 && g[i] != i) { ok = false; break; }
            if (ok) Gn.push_back(g);
        }
        return Gn;
    };
    struct Task { State20 st; vector<Perm20> G; };
    atomic<bool> found(false); atomic<long long> total_nodes(0);

    auto expand = [&](const State20 &st, const vector<Perm20> &G_stab, auto &emit) {
        if (G_stab.size() > 1) {
            int bj = -1, bc = 100, bd = -1;
            for (int j = 0; j < 20; j++) if (st.pi[j] == -1) {
                int c = __builtin_popcount(st.domB[j]), d = O.ev_d4_deg[j];
                if (c < bc || (c == bc && d > bd)) { bc = c; bd = d; bj = j; }
            }
            uint32_t rem = st.domB[bj];
            while (rem) {
                int i = __builtin_ctz(rem);
                for (const auto &g : G_stab) rem &= ~(1u << g[i]);
                State20 nxt = st;
                if (assign20(O, nxt, bj, i)) emit(nxt, filter_G(nxt, G_stab));
            }
        } else {
            bool pickB = true; int bv = -1, bc = 100, bd = -1;
            for (int j = 0; j < 20; j++) if (st.pi[j] == -1) {
                int c = __builtin_popcount(st.domB[j]), d = O.ev_d4_deg[j];
                if (c < bc || (c == bc && d > bd)) { bc = c; bd = d; bv = j; pickB = true; }
            }
            for (int i = 0; i < 20; i++) if (st.inv[i] == -1) {
                int c = __builtin_popcount(st.domA[i]);
                if (c < bc) { bc = c; bd = -1; bv = i; pickB = false; }
            }
            if (pickB) {
                uint32_t m = st.domB[bv];
                while (m) { int i = __builtin_ctz(m); m &= m - 1; State20 nxt = st; if (assign20(O, nxt, bv, i)) emit(nxt, G_stab); }
            } else {
                uint32_t m = st.domA[bv];
                while (m) { int j = __builtin_ctz(m); m &= m - 1; State20 nxt = st; if (assign20(O, nxt, j, bv)) emit(nxt, G_stab); }
            }
        }
    };
    auto check_leaf = [&](const State20 &st) {
        for (uint32_t u : O.c20_nz)
            for (uint32_t v : O.ev_nz) {
                uint32_t pv = 0, vv = v;
                while (vv) { int j = __builtin_ctz(vv); vv &= vv - 1; pv |= (1u << st.pi[j]); }
                if ((u & pv) == 0) return;
            }
        found.store(true);
    };
    vector<Task> frontier; frontier.push_back({init, O.aut_c20});
    for (int d = 0; d < 7 && frontier.size() < 2048 && !found.load(); d++) {
        vector<Task> nf;
        for (auto &tk : frontier) {
            if (found.load()) break;
            total_nodes++;
            if (tk.st.placed == 20) { check_leaf(tk.st); continue; }
            auto emit = [&](const State20 &ns, vector<Perm20> ng) { nf.push_back({ns, std::move(ng)}); };
            expand(tk.st, tk.G, emit);
        }
        frontier = std::move(nf);
    }
    if (!found.load() && !frontier.empty()) {
        atomic<size_t> idx_at(0);
        auto worker = [&]() {
            long long ln = 0;
            function<void(const State20 &, const vector<Perm20> &)> dfs = [&](const State20 &st, const vector<Perm20> &G_stab) {
                if (found.load(memory_order_relaxed)) return;
                ln++;
                if (st.placed == 20) { check_leaf(st); return; }
                auto emit = [&](const State20 &ns, const vector<Perm20> &ng) { dfs(ns, ng); };
                expand(st, G_stab, emit);
            };
            while (!found.load(memory_order_relaxed)) {
                size_t idx = idx_at.fetch_add(1); if (idx >= frontier.size()) break;
                dfs(frontier[idx].st, frontier[idx].G);
            }
            total_nodes.fetch_add(ln);
        };
        int nt = min(n_threads, (int)frontier.size());
        vector<thread> ths; for (int t = 0; t < nt; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
    out_nodes = total_nodes.load();
    return found.load();
}

// =============================================================================
// PART 4 & 5: UNIFIED 21-COORD EXACT LINEAR-RANK / NULLITY-1 PAIR SOLVER
//             + FULL ENUMERATION & 3-MODE EXCLUSION OF ANY 2-MODE SURVIVOR
// =============================================================================
struct State21 {
    int8_t pi[21], inv[21];
    uint32_t domB[21], domA[21], placedB, placedA;
    int placed;
};

static inline bool rB21(State21 &st, int uj, uint32_t allow, pair<int, int> *q, int &qt) {
    uint32_t nd = st.domB[uj] & allow; if (!nd) return false;
    if (nd != st.domB[uj]) {
        uint32_t diff = st.domB[uj] ^ nd; st.domB[uj] = nd;
        while (diff) {
            int ri = __builtin_ctz(diff); diff &= diff - 1;
            if (st.inv[ri] == -1 && ((st.domA[ri] >> uj) & 1u)) {
                st.domA[ri] &= ~(1u << uj); if (!st.domA[ri]) return false;
                if (__builtin_popcount(st.domA[ri]) == 1) q[qt++] = {__builtin_ctz(st.domA[ri]), ri};
            }
        }
        if (__builtin_popcount(nd) == 1) q[qt++] = {uj, __builtin_ctz(nd)};
    }
    return true;
}
static inline bool rA21(State21 &st, int ui, uint32_t allow, pair<int, int> *q, int &qt) {
    uint32_t nd = st.domA[ui] & allow; if (!nd) return false;
    if (nd != st.domA[ui]) {
        uint32_t diff = st.domA[ui] ^ nd; st.domA[ui] = nd;
        while (diff) {
            int rj = __builtin_ctz(diff); diff &= diff - 1;
            if (st.pi[rj] == -1 && ((st.domB[rj] >> ui) & 1u)) {
                st.domB[rj] &= ~(1u << ui); if (!st.domB[rj]) return false;
                if (__builtin_popcount(st.domB[rj]) == 1) q[qt++] = {rj, __builtin_ctz(st.domB[rj])};
            }
        }
        if (__builtin_popcount(nd) == 1) q[qt++] = {__builtin_ctz(nd), ui};
    }
    return true;
}

static bool assign21(const Code21 &A, const Code21 &B, State21 &st, int js, int is) {
    const int min_k_A = (A.B[2] > 0) ? 1 : (A.B[3] > 0) ? 2 : 3;
    const int min_k_B = (B.B[2] > 0) ? 1 : (B.B[3] > 0) ? 2 : 3;
    pair<int, int> q[128]; int qh = 0, qt = 0; q[qt++] = {js, is};
    while (qh < qt) {
        assert(qt < 128);
        auto [j, i] = q[qh++];
        if (st.pi[j] != -1) { if (st.pi[j] != i) return false; continue; }
        if (st.inv[i] != -1) { if (st.inv[i] != j) return false; continue; }
        if (!((st.domB[j] >> i) & 1u) || !((st.domA[i] >> j) & 1u)) return false;
        st.pi[j] = i; st.inv[i] = j; st.domB[j] = (1u << i); st.domA[i] = (1u << j);
        st.placedB |= (1u << j); st.placedA |= (1u << i); st.placed++;
        for (int j2 = 0; j2 < 21; j2++) if (st.pi[j2] == -1 && ((st.domB[j2] >> i) & 1u)) {
            st.domB[j2] &= ~(1u << i); if (!st.domB[j2]) return false;
            if (__builtin_popcount(st.domB[j2]) == 1) q[qt++] = {j2, __builtin_ctz(st.domB[j2])};
        }
        for (int i2 = 0; i2 < 21; i2++) if (st.inv[i2] == -1 && ((st.domA[i2] >> j) & 1u)) {
            st.domA[i2] &= ~(1u << j); if (!st.domA[i2]) return false;
            if (__builtin_popcount(st.domA[i2]) == 1) q[qt++] = {__builtin_ctz(st.domA[i2]), i2};
        }
        // Direct D2, D3, D4 dual-word vs W8 covering propagation (both sides!)
        for (int di : B.duals_of_pt[j]) {
            const auto &f = B.duals[di];
            int sz = (int)f.size(), unp = 0, u_j[4], p_i[4], np = 0;
            for (int x : f) { if (st.pi[x] == -1) u_j[unp++] = x; else p_i[np++] = st.pi[x]; }
            if (unp == 0) {
                uint32_t m = 0; for (int k = 0; k < sz; k++) m |= (1u << p_i[k]);
                if (A.cov4_w8[m]) return false;
            } else if (unp == 1) {
                uint32_t allowed = (sz == 2) ? A.u2[p_i[0]] : (sz == 3) ? A.u3[p_i[0]][p_i[1]] : A.u4[p_i[0]][p_i[1]][p_i[2]];
                if (!rB21(st, u_j[0], allowed, q, qt)) return false;
            } else if (sz == 3 && unp == 2) {
                uint32_t allowed = A.u3_pair[p_i[0]];
                if (!rB21(st, u_j[0], allowed, q, qt)) return false;
                if (!rB21(st, u_j[1], allowed, q, qt)) return false;
            }
        }
        for (int di : A.duals_of_pt[i]) {
            const auto &g = A.duals[di];
            int sz = (int)g.size(), unp = 0, u_i[4], p_j[4], np = 0;
            for (int x : g) { if (st.inv[x] == -1) u_i[unp++] = x; else p_j[np++] = st.inv[x]; }
            if (unp == 0) {
                uint32_t m = 0; for (int k = 0; k < sz; k++) m |= (1u << p_j[k]);
                if (B.cov4_w8[m]) return false;
            } else if (unp == 1) {
                uint32_t allowed = (sz == 2) ? B.u2[p_j[0]] : (sz == 3) ? B.u3[p_j[0]][p_j[1]] : B.u4[p_j[0]][p_j[1]][p_j[2]];
                if (!rA21(st, u_i[0], allowed, q, qt)) return false;
            } else if (sz == 3 && unp == 2) {
                uint32_t allowed = B.u3_pair[p_j[0]];
                if (!rA21(st, u_i[0], allowed, q, qt)) return false;
                if (!rA21(st, u_i[1], allowed, q, qt)) return false;
            }
        }
        // W8(B) linearly independent in G_A (rank 8!)
        for (int vi : B.w8_of[j]) {
            uint32_t v = B.w8[vi], pm = v & st.placedB;
            if (__builtin_popcount(pm) < min_k_A) continue;
            uint8_t piv[8] = {}; uint32_t m = pm;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint8_t val = A.cols[st.pi[x]];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                if (!val) return false;
            }
            uint32_t unp = v ^ pm; if (!unp) continue;
            uint32_t cand = 0, um = unp;
            while (um) { int uj = __builtin_ctz(um); um &= um - 1; cand |= st.domB[uj]; }
            uint32_t forb = 0;
            while (cand) {
                int i2 = __builtin_ctz(cand); cand &= cand - 1;
                uint8_t val = A.cols[i2];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                if (!val) forb |= (1u << i2);
            }
            if (forb) {
                uint32_t allow = (~forb) & ALL21; um = unp;
                while (um) { int uj = __builtin_ctz(um); um &= um - 1; if (st.domB[uj] & forb) if (!rB21(st, uj, allow, q, qt)) return false; }
            }
        }
        // W8(A) linearly independent in G_B (rank 8!)
        for (int ui_idx : A.w8_of[i]) {
            uint32_t u = A.w8[ui_idx], pm = u & st.placedA;
            if (__builtin_popcount(pm) < min_k_B) continue;
            uint8_t piv[8] = {}; uint32_t m = pm;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint8_t val = B.cols[st.inv[x]];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                if (!val) return false;
            }
            uint32_t unp = u ^ pm; if (!unp) continue;
            uint32_t cand = 0, um = unp;
            while (um) { int ui = __builtin_ctz(um); um &= um - 1; cand |= st.domA[ui]; }
            uint32_t forb = 0;
            while (cand) {
                int j2 = __builtin_ctz(cand); cand &= cand - 1;
                uint8_t val = B.cols[j2];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                if (!val) forb |= (1u << j2);
            }
            if (forb) {
                uint32_t allow = (~forb) & ALL21; um = unp;
                while (um) { int ui = __builtin_ctz(um); um &= um - 1; if (st.domA[ui] & forb) if (!rA21(st, ui, allow, q, qt)) return false; }
            }
        }
        // W9(B) has nullity <= 1 in G_A (rank 8!)
        if (!B.w9.empty()) {
            for (int vi : B.w9_of[j]) {
                uint32_t v = B.w9[vi], pm = v & st.placedB;
                if (__builtin_popcount(pm) < min_k_A + 1) continue;
                uint8_t piv[8] = {}; int nul = 0; uint32_t m = pm;
                while (m) {
                    int x = __builtin_ctz(m); m &= m - 1;
                    uint8_t val = A.cols[st.pi[x]];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                    if (!val) { if (++nul >= 2) return false; }
                }
                if (nul == 1) {
                    uint32_t unp = v ^ pm; if (!unp) continue;
                    uint32_t cand = 0, um = unp;
                    while (um) { int uj = __builtin_ctz(um); um &= um - 1; cand |= st.domB[uj]; }
                    uint32_t forb = 0;
                    while (cand) {
                        int i2 = __builtin_ctz(cand); cand &= cand - 1;
                        uint8_t val = A.cols[i2];
                        while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                        if (!val) forb |= (1u << i2);
                    }
                    if (forb) {
                        uint32_t allow = (~forb) & ALL21; um = unp;
                        while (um) { int uj = __builtin_ctz(um); um &= um - 1; if (st.domB[uj] & forb) if (!rB21(st, uj, allow, q, qt)) return false; }
                    }
                }
            }
        }
        // W9(A) has nullity <= 1 in G_B (rank 8!)
        if (!A.w9.empty()) {
            for (int ui_idx : A.w9_of[i]) {
                uint32_t u = A.w9[ui_idx], pm = u & st.placedA;
                if (__builtin_popcount(pm) < min_k_B + 1) continue;
                uint8_t piv[8] = {}; int nul = 0; uint32_t m = pm;
                while (m) {
                    int x = __builtin_ctz(m); m &= m - 1;
                    uint8_t val = B.cols[st.inv[x]];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                    if (!val) { if (++nul >= 2) return false; }
                }
                if (nul == 1) {
                    uint32_t unp = u ^ pm; if (!unp) continue;
                    uint32_t cand = 0, um = unp;
                    while (um) { int ui = __builtin_ctz(um); um &= um - 1; cand |= st.domA[ui]; }
                    uint32_t forb = 0;
                    while (cand) {
                        int j2 = __builtin_ctz(cand); cand &= cand - 1;
                        uint8_t val = B.cols[j2];
                        while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                        if (!val) forb |= (1u << j2);
                    }
                    if (forb) {
                        uint32_t allow = (~forb) & ALL21; um = unp;
                        while (um) { int ui = __builtin_ctz(um); um &= um - 1; if (st.domA[ui] & forb) if (!rA21(st, ui, allow, q, qt)) return false; }
                    }
                }
            }
        }
    }
    return true;
}

static bool is_valid_pair_21(const Code21 &A, const Code21 &B, const Perm21 &pi) {
    uint32_t pB[255];
    for (size_t k = 0; k < 255; k++) {
        uint32_t v = B.nz[k], pv = 0;
        while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << pi[j]); }
        pB[k] = pv;
    }
    for (uint32_t u : A.nz)
        for (size_t k = 0; k < 255; k++)
            if ((u & pB[k]) == 0) return false;
    return true;
}

static vector<int> orbits_21(const vector<Perm21> &grp) {
    bool seen[21] = {}; vector<int> reps;
    for (int i = 0; i < 21; i++) {
        if (seen[i]) continue;
        int mn = 21; for (const auto &g : grp) { seen[g[i]] = true; mn = min(mn, g[i]); }
        reps.push_back(mn);
    }
    return reps;
}

// Solve one 21-coord branch (optional fixed pair j_fix -> i_fix where i_fix is fixed by Aut(A)!).
// If enumerate_all == true, collects ALL valid leaf permutations modulo Aut(A)!
static vector<Perm21> solve_21_core(const Code21 &A, const Code21 &B, int j_fix, int i_fix,
                                    bool enumerate_all, int n_threads, long long &out_nodes) {
    State21 init; memset(init.pi, -1, 21); memset(init.inv, -1, 21);
    init.placed = 0; init.placedB = init.placedA = 0;
    for (int k = 0; k < 21; k++) init.domB[k] = init.domA[k] = ALL21;
    // Root domain filtering from D2 and D3 uncovered sets (100% lossless!)
    for (const auto &f : B.duals) {
        if (f.size() == 2) for (int j : f) init.domB[j] &= A.u2_any;
        else if (f.size() == 3) for (int j : f) init.domB[j] &= A.u3_any;
    }
    for (const auto &g : A.duals) {
        if (g.size() == 2) for (int i : g) init.domA[i] &= B.u2_any;
        else if (g.size() == 3) for (int i : g) init.domA[i] &= B.u3_any;
    }
    // Sync domB and domA
    for (int j = 0; j < 21; j++) {
        uint32_t m = 0;
        for (int i = 0; i < 21; i++) if (((init.domB[j] >> i) & 1u) && ((init.domA[i] >> j) & 1u)) m |= (1u << i);
        init.domB[j] = m;
        if (!m) { out_nodes = 1; return {}; }
    }
    for (int i = 0; i < 21; i++) {
        uint32_t m = 0;
        for (int j = 0; j < 21; j++) if ((init.domB[j] >> i) & 1u) m |= (1u << j);
        init.domA[i] = m;
        if (!m) { out_nodes = 1; return {}; }
    }
    if (j_fix >= 0) {
        if (!assign21(A, B, init, j_fix, i_fix)) { out_nodes = 1; return {}; }
    }
    auto filter_G = [](const State21 &st, const vector<Perm21> &G_stab) {
        vector<Perm21> Gn;
        for (const auto &g : G_stab) {
            bool ok = true; for (int i = 0; i < 21; i++) if (st.inv[i] != -1 && g[i] != i) { ok = false; break; }
            if (ok) Gn.push_back(g);
        }
        return Gn;
    };
    vector<Perm21> init_G = filter_G(init, A.auts);
    struct Task { State21 st; vector<Perm21> G; };
    atomic<bool> stop_flag(false);
    atomic<long long> total_nodes(0);
    mutex sol_mtx;
    vector<Perm21> sols;

    auto expand = [&](const State21 &st, const vector<Perm21> &G_stab, auto &emit) {
        if (G_stab.size() > 1) {
            int bj = -1, bc = 100, bd = -1;
            for (int j = 0; j < 21; j++) if (st.pi[j] == -1) {
                int c = __builtin_popcount(st.domB[j]);
                int d = (int)B.duals_of_pt[j].size();
                if (c < bc || (c == bc && d > bd)) { bc = c; bd = d; bj = j; }
            }
            uint32_t rem = st.domB[bj];
            while (rem) {
                int i = __builtin_ctz(rem);
                for (const auto &g : G_stab) rem &= ~(1u << g[i]);
                State21 nxt = st;
                if (assign21(A, B, nxt, bj, i)) emit(nxt, filter_G(nxt, G_stab));
            }
        } else {
            bool pickB = true; int bv = -1, bc = 100, bd = -1;
            for (int j = 0; j < 21; j++) if (st.pi[j] == -1) {
                int c = __builtin_popcount(st.domB[j]), d = (int)B.duals_of_pt[j].size();
                if (c < bc || (c == bc && d > bd)) { bc = c; bd = d; bv = j; pickB = true; }
            }
            for (int i = 0; i < 21; i++) if (st.inv[i] == -1) {
                int c = __builtin_popcount(st.domA[i]), d = (int)A.duals_of_pt[i].size();
                if (c < bc || (c == bc && d > bd)) { bc = c; bd = d; bv = i; pickB = false; }
            }
            if (pickB) {
                uint32_t m = st.domB[bv];
                while (m) { int i = __builtin_ctz(m); m &= m - 1; State21 nxt = st; if (assign21(A, B, nxt, bv, i)) emit(nxt, G_stab); }
            } else {
                uint32_t m = st.domA[bv];
                while (m) { int j = __builtin_ctz(m); m &= m - 1; State21 nxt = st; if (assign21(A, B, nxt, j, bv)) emit(nxt, G_stab); }
            }
        }
    };
    auto check_leaf = [&](const State21 &st) {
        Perm21 p; for (int k = 0; k < 21; k++) p[k] = st.pi[k];
        if (!is_valid_pair_21(A, B, p)) return;
        lock_guard<mutex> lk(sol_mtx);
        sols.push_back(p);
        if (!enumerate_all) stop_flag.store(true);
    };

    vector<Task> frontier; frontier.push_back({init, init_G});
    for (int d = 0; d < 6 && frontier.size() < 2048 && !stop_flag.load(); d++) {
        vector<Task> nf;
        for (auto &tk : frontier) {
            if (stop_flag.load()) break;
            total_nodes++;
            if (tk.st.placed == 21) { check_leaf(tk.st); continue; }
            auto emit = [&](const State21 &ns, vector<Perm21> ng) { nf.push_back({ns, std::move(ng)}); };
            expand(tk.st, tk.G, emit);
        }
        frontier = std::move(nf);
    }
    if (!stop_flag.load() && !frontier.empty()) {
        atomic<size_t> idx_at(0);
        auto worker = [&]() {
            long long ln = 0;
            function<void(const State21 &, const vector<Perm21> &)> dfs = [&](const State21 &st, const vector<Perm21> &G_stab) {
                if (stop_flag.load(memory_order_relaxed)) return;
                ln++;
                if (st.placed == 21) { check_leaf(st); return; }
                auto emit = [&](const State21 &ns, const vector<Perm21> &ng) { dfs(ns, ng); };
                expand(st, G_stab, emit);
            };
            while (!stop_flag.load(memory_order_relaxed)) {
                size_t idx = idx_at.fetch_add(1); if (idx >= frontier.size()) break;
                dfs(frontier[idx].st, frontier[idx].G);
            }
            total_nodes.fetch_add(ln);
        };
        int nt = min(n_threads, (int)frontier.size());
        vector<thread> ths; for (int t = 0; t < nt; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
    out_nodes = total_nodes.load();
    return sols;
}

static array<uint32_t, 8> rref21(array<uint32_t, 8> G) {
    int rk = 0;
    for (int c = 20; c >= 0 && rk < 8; c--) {
        int pv = -1; for (int r = rk; r < 8; r++) if ((G[r] >> c) & 1u) { pv = r; break; }
        if (pv == -1) continue;
        swap(G[rk], G[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((G[r] >> c) & 1u)) G[r] ^= G[rk];
        rk++;
    }
    assert(rk == 8);
    return G;
}

int main(int argc, char **argv) {
    int NT = (argc >= 2) ? max(1, atoi(argv[1])) : 15;
    // [package note] LB22_QUICK=1 (env) = smoke-test mode added for the publication bundle: Part 3 skips the two
    // heavy codim-1 instances (#10_even, #12_even), Part 4 searches only the AG(2,3) self-pair plus a few cheap
    // pairs (the 15 cov2/cov3 exclusions are always run). Without LB22_QUICK the program is unchanged.
    const bool QUICK = getenv("LB22_QUICK") != nullptr;
    if (QUICK) cout << "*** LB22_QUICK: smoke-test mode (partial run; the full run is the proof) ***\n";
    auto T_START = chrono::steady_clock::now();
    cout << "=====================================================================\n";
    cout << "MASTER END-TO-END VERIFIER: R_{F_2}(D) >= 22 (threads=" << NT << ")\n";
    cout << "=====================================================================\n" << flush;

    // -------------------------------------------------------------------------
    // PART 1: Nonexistence of [18, 10, 5]_2 (=> B_1 > 0 eliminated)
    // -------------------------------------------------------------------------
    {
        auto t0 = chrono::steady_clock::now();
        long long n17 = 0, n18 = 0;
        bool ex17 = check_dual_d5_exists(17, n17);
        bool ex18 = check_dual_d5_exists(18, n18);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "\n[PART 1] Dual d>=5 nonexistence check (" << dt << "s):\n";
        cout << "  Positive control [17, 9, 5]_2 exists: " << (ex17 ? "YES" : "NO") << " (nodes=" << n17 << ")\n";
        cout << "  Target           [18, 10, 5]_2 exists: " << (ex18 ? "YES" : "NO") << " (nodes=" << n18 << ")\n";
        assert(ex17 && !ex18);
        cout << "  => [20, 12, 5]_2 does NOT exist. PASS!\n" << flush;
    }

    // -------------------------------------------------------------------------
    // PART 2: From-scratch classification of all [13,7,>=4]_2 & [21,8,>=8]_2 codes
    // -------------------------------------------------------------------------
    auto t2 = chrono::steady_clock::now();
    long long n13 = 0, raw13 = 0, n21 = 0, raw21 = 0;
    auto all13 = classify_all_13_7_4(n13, raw13);
    assert(all13.size() == 47);
    auto all21 = classify_all_21_8_8(all13, n21, raw21);
    assert(all21.size() == 13);

    int b1_id = -1;
    vector<int> active_ids, odd_ids;
    for (auto &C : all21) {
        if (C.B[1] > 0) {
            assert(b1_id == -1 && C.B[1] == 1 && C.c20_punct_pts.size() == 1);
            b1_id = C.id;
            // Directly verify Universal 4-Set Covering Lemma for C_20 (all 4,845 4-sets covered by W8)!
            int zc = C.c20_punct_pts[0];
            assert(C.cols[zc] == 0);
            vector<uint8_t> cov4(1u << 20, 0);
            for (uint32_t u : C.w8) {
                uint32_t v20 = (u & ((1u << zc) - 1u)) | ((u >> (zc + 1)) << zc);
                int b[8], nb = 0; for (int k = 0; k < 20; k++) if ((v20 >> k) & 1u) b[nb++] = k;
                assert(nb == 8);
                for (int a = 0; a < 8; a++)
                for (int bb = a + 1; bb < 8; bb++)
                for (int cc = bb + 1; cc < 8; cc++)
                for (int dd = cc + 1; dd < 8; dd++)
                    cov4[(1u << b[a]) | (1u << b[bb]) | (1u << b[cc]) | (1u << b[dd])] = 1;
            }
            int tot4 = 0;
            for (int a = 0; a < 20; a++)
            for (int b = a + 1; b < 20; b++)
            for (int c = b + 1; c < 20; c++)
            for (int d = c + 1; d < 20; d++)
                if (cov4[(1u << a) | (1u << b) | (1u << c) | (1u << d)]) tot4++;
            assert(tot4 == 4845);
        } else {
            compute_and_verify_aut21(C);
            active_ids.push_back(C.id);
            if (C.is_odd) { assert(!C.c20_punct_pts.empty()); odd_ids.push_back(C.id); }
        }
    }
    assert(b1_id != -1 && active_ids.size() == 12 && odd_ids.size() == 4);
    double dt2 = chrono::duration<double>(chrono::steady_clock::now() - t2).count();
    cout << "\n[PART 2] Exhaustive from-scratch classification (" << dt2 << "s):\n";
    cout << "  [13, 7, >= 4]_2: " << all13.size() << " inequivalent codes (nodes=" << n13 << ", raw=" << raw13 << ")\n";
    cout << "  [21, 8, >= 8]_2: " << all21.size() << " inequivalent codes (nodes=" << n21 << ", raw=" << raw21
         << "; 1 with B1=1 [C_20+0, 4845/4845 4-sets covered], 8 even B1=0, 4 odd C_20+1)\n";
    for (const auto &C : all21) {
        cout << "    #" << C.id << " (" << (C.B[1] ? "B1=1 C20+0" : (C.is_odd ? "odd  C20+1" : "even B1=0 "))
             << "): W8=" << C.wd[8] << " B1..4=[" << C.B[1] << "," << C.B[2] << "," << C.B[3] << "," << C.B[4] << "]";
        if (C.B[1] == 0) cout << " |Aut|=" << C.auts.size() << " (100% verified)";
        cout << "\n";
    }
    cout << flush;

    // -------------------------------------------------------------------------
    // PART 3: C_20 Codim-1 Non-Intersection Lemma (all 4 odd codes' even subcodes)
    // -------------------------------------------------------------------------
    auto t3 = chrono::steady_clock::now();
    cout << "\n[PART 3] C_20 Codim-1 Non-Intersection Lemma (|Aut(C_20)| = 23,040, 100% verified):\n" << flush;
    // Verify 255 functional orbits on first odd code's C_20
    vector<OddCode20> odd20s;
    for (int oid : odd_ids) odd20s.push_back(extract_odd_code20(all21[oid], all21[oid].c20_punct_pts[0]));
    {
        const auto &O0 = odd20s[0];
        unordered_map<uint32_t, int> cw2m;
        uint32_t cw[256] = {};
        for (int m = 1; m < 256; m++) { int b = __builtin_ctz(m); cw[m] = cw[m ^ (1 << b)] ^ O0.G20[b]; cw2m[cw[m]] = m; }
        vector<array<uint8_t, 8>> MTs(O0.aut_c20.size());
        for (size_t idx = 0; idx < O0.aut_c20.size(); idx++) {
            const auto &p = O0.aut_c20[idx];
            for (int r = 0; r < 8; r++) {
                uint32_t v = O0.G20[r], pv = 0;
                while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << p[j]); }
                MTs[idx][r] = (uint8_t)cw2m[pv];
            }
        }
        vector<bool> vis(256, false); vector<int> osz;
        for (int f = 1; f < 256; f++) {
            if (vis[f]) continue;
            int sz = 0;
            for (const auto &mr : MTs) {
                int f2 = 0; for (int r = 0; r < 8; r++) if (__builtin_parity(mr[r] & f)) f2 |= (1 << r);
                if (!vis[f2]) { vis[f2] = true; sz++; }
            }
            osz.push_back(sz);
        }
        sort(osz.begin(), osz.end());
        assert((osz == vector<int>{15, 20, 60, 160}));
        cout << "  Orbit partition of all 255 codim-1 subcodes of C_20: 15 + 20 + 60 + 160 = 255. PASS!\n";
    }
    // Positive control on relaxed dim-7 (C_20, E_rel)
    {
        OddCode20 Orel = odd20s[0];
        Orel.w8_c20.resize(20); Orel.w8_ev.resize(15);
        for (int c = 0; c < 20; c++) { Orel.w8_c20_of[c].clear(); Orel.w8_ev_of[c].clear(); }
        for (size_t k = 0; k < Orel.w8_c20.size(); k++) for (int c = 0; c < 20; c++) if ((Orel.w8_c20[k] >> c) & 1u) Orel.w8_c20_of[c].push_back((int)k);
        for (size_t k = 0; k < Orel.w8_ev.size(); k++) for (int c = 0; c < 20; c++) if ((Orel.w8_ev[k] >> c) & 1u) Orel.w8_ev_of[c].push_back((int)k);
        Orel.c20_nz = Orel.w8_c20; Orel.ev_nz = Orel.w8_ev;
        Perm20 idp; for (int k = 0; k < 20; k++) idp[k] = k;
        Orel.aut_c20 = {idp};
        long long pnodes = 0;
        bool pok = solve_c20_codim1(Orel, NT, pnodes);
        assert(pok);
        cout << "  Positive control (relaxed dim-7 C_20 vs E_rel): SAT (nodes=" << pnodes << "). PASS!\n" << flush;
    }
    for (const auto &O : odd20s) {
        if (QUICK && O.w8_ev.size() <= 64) { cout << "  (C_20, #" << O.orig_id << "_even): SKIPPED (LB22_QUICK)\n"; continue; }
        auto ts = chrono::steady_clock::now();
        long long nds = 0;
        bool sat = solve_c20_codim1(O, NT, nds);
        double ds = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        cout << "  (C_20, #" << O.orig_id << "_even [|W8|=" << O.w8_ev.size() << "]): "
             << (sat ? "SAT!!" : "EXACT UNSAT") << " | nodes=" << nds << " (" << ds << "s)\n" << flush;
        assert(!sat);
    }
    double dt3 = chrono::duration<double>(chrono::steady_clock::now() - t3).count();
    cout << "  All 4 codim-1 subcodes of C_20 proved EXACT UNSAT in " << dt3 << "s! PASS!\n" << flush;

    // -------------------------------------------------------------------------
    // PART 4: All 78 unordered pairs of the 12 B_1 = 0 codes
    // -------------------------------------------------------------------------
    auto t4 = chrono::steady_clock::now();
    cout << "\n[PART 4] Exhaustive 2-mode check of ALL 78 pairs of the 12 B_1 = 0 codes:\n" << flush;
    int cnt_cov = 0, cnt_unsat = 0, cnt_sat = 0, cnt_skip = 0;
    int sat_id = -1;
    vector<Perm21> sat_leaves;

    for (size_t ai = 0; ai < active_ids.size(); ai++) {
        for (size_t bi = ai; bi < active_ids.size(); bi++) {
            int id1 = active_ids[ai], id2 = active_ids[bi];
            // Put larger |Aut| on LEFT as A
            int a_id = id1, b_id = id2;
            if (all21[b_id].auts.size() > all21[a_id].auts.size()) swap(a_id, b_id);
            const Code21 &A = all21[a_id], &B = all21[b_id];

            // Fast exact W8-covering check (cov2 / cov3)
            if ((A.cov2 == 210 && B.B[2] > 0) || (B.cov2 == 210 && A.B[2] > 0)) {
                cnt_cov++;
                continue;
            }
            if ((1330 - A.cov3 < B.B[3]) || (1330 - B.cov3 < A.B[3])) {
                cnt_cov++;
                continue;
            }

            bool is_self_ag23 = (a_id == b_id && A.B[3] == 4 && A.wd[8] == 102 && A.wd[12] == 144);
            if (QUICK && !is_self_ag23) {
                static const int QP[][2] = {{4,6},{6,6},{4,4},{6,12},{1,4},{2,12}};
                bool ok = false; for (auto &q : QP) if (q[0] == id1 && q[1] == id2) ok = true;
                if (!ok) { cnt_skip++; continue; }
            }
            auto tp = chrono::steady_clock::now();
            long long nds = 0;
            vector<Perm21> sols;

            // If BOTH A and B are odd C_20+1 codes and A has a unique fixed C_20 puncture point c_A:
            // split inv[c_A] into Aut(B)-orbits and exclude any j0 in B.c20_punct_pts by Part 3!
            if (A.is_odd && B.is_odd && A.c20_punct_pts.size() == 1 &&
                find(A.fixed_pts.begin(), A.fixed_pts.end(), A.c20_punct_pts[0]) != A.fixed_pts.end()) {
                int cA = A.c20_punct_pts[0];
                auto repsB = orbits_21(B.auts);
                for (int j0 : repsB) {
                    if (find(B.c20_punct_pts.begin(), B.c20_punct_pts.end(), j0) != B.c20_punct_pts.end()) continue; // Eliminated by Part 3!
                    long long bnds = 0;
                    auto bsols = solve_21_core(A, B, j0, cA, false, NT, bnds);
                    nds += bnds;
                    if (!bsols.empty()) { sols = bsols; break; }
                }
            } else {
                sols = solve_21_core(A, B, -1, -1, is_self_ag23, NT, nds);
            }
            double dp = chrono::duration<double>(chrono::steady_clock::now() - tp).count();
            if (!sols.empty()) {
                cnt_sat++;
                assert(is_self_ag23); // Must be ONLY the doubly-even AG(2,3) self-pair!
                sat_id = a_id;
                sat_leaves = std::move(sols);
                cout << "  (#" << id1 << ", #" << id2 << "): SAT [POSITIVE CONTROL & UNIQUE SURVIVOR!] leaves="
                     << sat_leaves.size() << " | nodes=" << nds << " (" << dp << "s)\n" << flush;
            } else {
                cnt_unsat++;
                if (dp >= 0.5 || (A.is_odd && B.is_odd)) {
                    cout << "  (#" << id1 << ", #" << id2 << "): EXACT UNSAT | nodes=" << nds << " (" << dp << "s)\n" << flush;
                }
            }
        }
    }
    double dt4 = chrono::duration<double>(chrono::steady_clock::now() - t4).count();
    cout << "  PART 4 SUMMARY (" << dt4 << "s): cov2/3 UNSAT=" << cnt_cov
         << ", search UNSAT=" << cnt_unsat << ", SAT=" << cnt_sat
         << " (total=" << (cnt_cov + cnt_unsat + cnt_sat) << "/78)\n" << flush;
    if (QUICK) {
        cout << "  LB22_QUICK: searched " << (cnt_unsat + cnt_sat) << " pairs, skipped " << cnt_skip << "\n";
        assert(cnt_cov == 15 && cnt_cov + cnt_unsat + cnt_sat + cnt_skip == 78 && cnt_sat == 1 && sat_id != -1);
    } else
    assert(cnt_cov + cnt_unsat == 77 && cnt_sat == 1 && sat_id != -1);

    // -------------------------------------------------------------------------
    // PART 5: Exhaustive 3-mode exclusion of the unique 2-mode survivor (#sat_id)
    // -------------------------------------------------------------------------
    auto t5 = chrono::steady_clock::now();
    const Code21 &AG = all21[sat_id];
    assert(AG.auts.size() == 432 && sat_leaves.size() == 7776);

    // Expand all leaves under Aut(AG) to recover ALL distinct mutually intersecting copies C_2
    // AND canonical Aut(AG)-orbit representatives!
    set<array<uint32_t, 8>> all_copies_set, orb_reps_set;
    for (const auto &pi : sat_leaves) {
        array<uint32_t, 8> Gp{};
        for (int r = 0; r < 8; r++) {
            uint32_t v = AG.G[r], pv = 0;
            while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << pi[j]); }
            Gp[r] = pv;
        }
        array<uint32_t, 8> best = rref21(Gp);
        all_copies_set.insert(best);
        for (const auto &g : AG.auts) {
            array<uint32_t, 8> Gq{};
            for (int r = 0; r < 8; r++) {
                uint32_t v = Gp[r], pv = 0;
                while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << g[j]); }
                Gq[r] = pv;
            }
            auto rk_g = rref21(Gq);
            all_copies_set.insert(rk_g);
            if (rk_g < best) best = rk_g;
        }
        orb_reps_set.insert(best);
    }
    assert(all_copies_set.size() == 7776 && orb_reps_set.size() == 22);

    // Build full codeword lists for all 7,776 copies and test ALL 22 x 7,776 pairs!
    vector<array<uint32_t, 255>> all_cws;
    all_cws.reserve(all_copies_set.size());
    for (const auto &G : all_copies_set) {
        array<uint32_t, 255> cws;
        uint32_t tmp[256] = {};
        for (int m = 1; m < 256; m++) {
            int b = __builtin_ctz(m); tmp[m] = tmp[m ^ (1 << b)] ^ G[b]; cws[m - 1] = tmp[m];
        }
        all_cws.push_back(cws);
    }
    vector<array<uint32_t, 255>> rep_cws;
    for (const auto &G : orb_reps_set) {
        array<uint32_t, 255> cws;
        uint32_t tmp[256] = {};
        for (int m = 1; m < 256; m++) {
            int b = __builtin_ctz(m); tmp[m] = tmp[m ^ (1 << b)] ^ G[b]; cws[m - 1] = tmp[m];
        }
        rep_cws.push_back(cws);
    }

    long long triples_found = 0;
    for (const auto &C2 : rep_cws) {
        for (const auto &C3 : all_cws) {
            bool disj = false;
            for (int i = 0; i < 255 && !disj; i++) {
                uint32_t u = C2[i];
                for (int j = 0; j < 255; j++) {
                    if ((u & C3[j]) == 0) { disj = true; break; }
                }
            }
            if (!disj) triples_found++;
        }
    }
    double dt5 = chrono::duration<double>(chrono::steady_clock::now() - t5).count();
    cout << "\n[PART 5] Exact 3-mode exclusion of unique 2-mode survivor (#" << sat_id << ", #" << sat_id << ", #" << sat_id << ") (" << dt5 << "s):\n";
    cout << "  Distinct mutually intersecting copies C_2: " << all_copies_set.size()
         << " (across " << orb_reps_set.size() << " Aut-orbits)\n";
    cout << "  Exhaustive 3-mode test (" << rep_cws.size() << " reps x " << all_cws.size()
         << " copies): surviving triples = " << triples_found << "\n";
    assert(triples_found == 0);

    double T_TOT = chrono::duration<double>(chrono::steady_clock::now() - T_START).count();
    if (QUICK) {
        cout << "\nLB22_QUICK SMOKE TEST COMPLETE IN " << T_TOT << "s: all assertions of the partial run passed (not the full proof).\n";
        return 0;
    }
    cout << "\n=====================================================================\n";
    cout << "VERIFICATION COMPLETE IN " << T_TOT << "s — ALL ASSERTIONS PASSED!\n";
    cout << "THEOREM VERIFIED: ZERO pairwise mutually intersecting triples of\n";
    cout << "binary linear [21, 8, >= 8]_2 codes exist => R_{F_2}(D) >= 22 for\n";
    cout << "every 8-dimensional division algebra D / F_2 (including F_{2^8})!\n";
    cout << "=====================================================================\n";
    return 0;
}
