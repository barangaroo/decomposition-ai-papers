// Exhaustive from-scratch classification of ALL inequivalent binary linear [21, 8, >= 8]_2 codes!
// Step A: Re-derive all 47 inequivalent [13, 7, >= 4]_2 residual codes (13-caps in PG(5, 2)).
// Step B: For EVERY one of the 47 residual codes R, exhaustively find ALL [21, 8, >= 8]_2 codes
//         having c_0 = (1^8, 0^13) and Res(C, c_0) = R (using 100% lossless S_7 symmetry breaking
//         on the first 3 left-half rows a_0, a_1, a_2!).
// Step C: Deduplicate ALL found [21, 8, 8]_2 codes up to EXACT permutation equivalence (S_21)
//         and save the complete list to track_b_lb22/all_21_8_8_codes.txt!
// [package note] Absolute paths of the original run replaced by F28_DATA (default: data/f2_8,
// relative to the package root); override with -DF28_DATA=\"...\" at compile time.
#ifndef F28_DATA
#define F28_DATA "data/f2_8"
#endif
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <map>
#include <set>
#include <functional>
#include <cassert>
using namespace std;

// ==================== PART A: All 47 [13, 7, >= 4]_2 codes ====================
using Cap13 = array<uint8_t, 13>;
vector<Cap13> raw_caps;
uint8_t cap_chosen[7];

void dfs_cap(int depth, int min_v, uint64_t avail) {
    if (depth == 7) {
        Cap13 cap;
        for (int i = 0; i < 6; i++) cap[i] = (1u << i);
        for (int i = 0; i < 7; i++) cap[6 + i] = cap_chosen[i];
        raw_caps.push_back(cap);
        return;
    }
    int need = 7 - depth;
    uint64_t mask = avail & (~0ULL << min_v);
    if (__builtin_popcountll(mask) < need) return;
    while (mask) {
        int x = __builtin_ctzll(mask);
        mask &= mask - 1;
        if (__builtin_popcountll(mask) < need - 1) break;
        uint64_t next_avail = avail;
        next_avail &= ~(1ULL << x);
        for (int b = 0; b < 6; b++) next_avail &= ~(1ULL << (x ^ (1 << b)));
        for (int i = 0; i < depth; i++) next_avail &= ~(1ULL << (x ^ cap_chosen[i]));
        cap_chosen[depth] = x;
        dfs_cap(depth + 1, x + 1, next_avail);
    }
}

array<uint32_t, 7> nullspace_13(const Cap13 &cols) {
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

Code13 build_code13(const Cap13 &cap) {
    Code13 C;
    C.cap = cap;
    C.cap_mask = 0;
    for (uint8_t v : cap) C.cap_mask |= (1ULL << v);
    C.G = nullspace_13(cap);
    C.cw[0] = 0;
    C.wd.fill(0);
    for (int c = 0; c < 13; c++) C.col_sig[c] = {0, 0, 0};
    for (int m = 1; m < 128; m++) {
        int b = __builtin_ctz(m);
        C.cw[m] = C.cw[m ^ (1 << b)] ^ C.G[b];
        int w = __builtin_popcount(C.cw[m]);
        assert(w >= 4);
        C.wd[w]++;
        if (w >= 4 && w <= 6) {
            for (int c = 0; c < 13; c++) if ((C.cw[m] >> c) & 1) C.col_sig[c][w - 4]++;
        }
    }
    for (int i = 0; i < 14; i++) C.inv.push_back(C.wd[i]);
    for (int j = 0; j < 3; j++) {
        vector<int> s(13);
        for (int c = 0; c < 13; c++) s[c] = C.col_sig[c][j];
        sort(s.begin(), s.end());
        for (int x : s) C.inv.push_back(x);
    }
    return C;
}

bool caps_equivalent(const Code13 &A, const Code13 &B) {
    if (A.inv != B.inv) return false;
    vector<uint8_t> check_at[6];
    for (int j = 6; j < 13; j++) {
        int hi = 31 - __builtin_clz(A.cap[j]);
        check_at[hi].push_back(A.cap[j]);
    }
    uint8_t img[6], span_piv[6] = {};
    uint64_t usedB = 0;
    function<bool(int)> dfs_iso = [&](int k) -> bool {
        if (k == 6) return true;
        for (int b = 0; b < 13; b++) {
            if ((usedB >> b) & 1ULL) continue;
            if (B.col_sig[b] != A.col_sig[k]) continue;
            uint8_t v = B.cap[b], x = v;
            int new_p = -1;
            for (int bit = 5; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (span_piv[bit]) x ^= span_piv[bit];
                else { new_p = bit; break; }
            }
            if (new_p == -1) continue;
            img[k] = v;
            bool ok = true;
            for (uint8_t comb : check_at[k]) {
                uint8_t mapped = 0;
                for (int i = 0; i <= k; i++) if ((comb >> i) & 1) mapped ^= img[i];
                if (!((B.cap_mask >> mapped) & 1ULL)) { ok = false; break; }
            }
            if (!ok) continue;
            span_piv[new_p] = x; usedB |= (1ULL << b);
            if (dfs_iso(k + 1)) return true;
            usedB &= ~(1ULL << b); span_piv[new_p] = 0;
        }
        return false;
    };
    return dfs_iso(0);
}

// ==================== PART B & C: [21, 8, 8]_2 codes & exact S_21 equivalence ====================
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
    array<uint32_t, 8> G; // 8 rows (21-bit masks)
    array<uint8_t, 21> cols; // 21 columns (8-bit masks)
    array<uint32_t, 256> cw;
    array<int, 22> wd;
    array<int, 6> B;
    array<array<int, 6>, 21> col_sig; // per-coord count in W8, W9, W10, W12, W13, W14
    vector<int> inv;
    // Systematic info set for fast isomorphism test:
    array<int, 8> info_idx; // 8 column indices forming an invertible 8x8 matrix
    array<uint8_t, 21> sys_cols; // columns after multiplying G on left by M^{-1}, so sys_cols[info_idx[i]] = 1<<i
    array<int, 21> col_mult; // multiplicity of each column value in cols (or lookup)
};

Code21 build_code21(const array<uint32_t, 8> &G) {
    Code21 C;
    C.G = G;
    C.cw[0] = 0;
    C.wd.fill(0);
    for (int c = 0; c < 21; c++) {
        uint8_t col = 0;
        for (int r = 0; r < 8; r++) if ((G[r] >> c) & 1) col |= (1u << r);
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
        for (int wi = 0; wi < 6; wi++) {
            if (w == wmap[wi]) {
                for (int c = 0; c < 21; c++) if ((C.cw[m] >> c) & 1) C.col_sig[c][wi]++;
            }
        }
    }
    for (int k = 0; k <= 5; k++) {
        long long val = krawtchouk(21, k, 0);
        for (int w = 8; w <= 21; w++) if (C.wd[w]) val += (long long)C.wd[w] * krawtchouk(21, k, w);
        assert(val % 256 == 0);
        C.B[k] = val / 256;
    }
    for (int w = 8; w <= 21; w++) C.inv.push_back(C.wd[w]);
    for (int k = 1; k <= 5; k++) C.inv.push_back(C.B[k]);
    // Sorted col_sigs
    vector<array<int, 6>> sorted_sigs(C.col_sig.begin(), C.col_sig.end());
    sort(sorted_sigs.begin(), sorted_sigs.end());
    for (auto &s : sorted_sigs) for (int x : s) C.inv.push_back(x);

    // Choose 8 linearly independent columns prioritizing RARE col_sigs for ultra-fast isomorphism!
    map<array<int, 6>, int> sig_freq;
    for (int c = 0; c < 21; c++) sig_freq[C.col_sig[c]]++;
    vector<int> order(21);
    for (int c = 0; c < 21; c++) order[c] = c;
    sort(order.begin(), order.end(), [&](int a, int b) {
        if (sig_freq[C.col_sig[a]] != sig_freq[C.col_sig[b]])
            return sig_freq[C.col_sig[a]] < sig_freq[C.col_sig[b]];
        return C.col_sig[a] < C.col_sig[b];
    });
    // Pick 8 independent columns in `order`, and transform G so those 8 columns become I_8!
    uint32_t R[8];
    for (int r = 0; r < 8; r++) R[r] = G[r];
    int rk = 0;
    for (int c : order) {
        if (rk == 8) break;
        int pv = -1;
        for (int r = rk; r < 8; r++) if ((R[r] >> c) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> c) & 1)) R[r] ^= R[rk];
        C.info_idx[rk++] = c;
    }
    assert(rk == 8);
    for (int c = 0; c < 21; c++) {
        uint8_t col = 0;
        for (int r = 0; r < 8; r++) if ((R[r] >> c) & 1) col |= (1u << r);
        C.sys_cols[c] = col;
    }
    return C;
}

// Exact permutation equivalence between two [21, 8, 8]_2 codes (handles repeated/zero columns properly!)
bool codes21_equivalent(const Code21 &A, const Code21 &B) {
    if (A.inv != B.inv) return false;
    // Map A.info_idx[0..7] to 8 linearly independent columns of B with matching col_sig!
    // Precompute B's column multiset (counting multiplicity of each 8-bit value, AND per-sig!).
    int cntB[256] = {};
    for (int c = 0; c < 21; c++) cntB[B.cols[c]]++;

    // Precompute non-info columns of A grouped by their highest bit in sys_cols!
    vector<pair<uint8_t, int>> check_at[8]; // (sys_col_mask, col_idx_in_A)
    bool is_info[21] = {};
    for (int i = 0; i < 8; i++) is_info[A.info_idx[i]] = true;
    int zero_cols_A = 0;
    for (int c = 0; c < 21; c++) {
        if (is_info[c]) continue;
        uint8_t sc = A.sys_cols[c];
        if (sc == 0) { zero_cols_A++; continue; }
        int hi = 31 - __builtin_clz(sc);
        check_at[hi].push_back({sc, c});
    }
    if (cntB[0] != zero_cols_A) return false;

    uint8_t img[8], span_piv[8] = {};
    uint32_t usedB = 0; // bitmask of B column indices used for info set
    // Also track multiplicity check at each depth!
    int used_val[256] = {};

    function<bool(int)> dfs_iso = [&](int k) -> bool {
        if (k == 8) return true;
        int ca = A.info_idx[k];
        for (int b = 0; b < 21; b++) {
            if ((usedB >> b) & 1u) continue;
            if (B.col_sig[b] != A.col_sig[ca]) continue;
            uint8_t v = B.cols[b];
            // Avoid trying identical column value twice at same depth? Careful if repeated cols have same sig,
            // wait: trying first available of a given value v is enough since identical cols in B are interchangeable!
            bool dup_val = false;
            for (int b2 = 0; b2 < b; b2++) {
                if (!((usedB >> b2) & 1u) && B.cols[b2] == v && B.col_sig[b2] == A.col_sig[ca]) { dup_val = true; break; }
            }
            if (dup_val) continue;

            uint8_t x = v;
            int new_p = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (span_piv[bit]) x ^= span_piv[bit];
                else { new_p = bit; break; }
            }
            if (new_p == -1) continue;
            img[k] = v;
            used_val[v]++;
            if (used_val[v] > cntB[v]) { used_val[v]--; continue; }

            // Check all check_at[k]
            vector<uint8_t> added;
            bool ok = true;
            for (auto &[sc, ac] : check_at[k]) {
                uint8_t mapped = 0;
                for (int i = 0; i <= k; i++) if ((sc >> i) & 1) mapped ^= img[i];
                if (used_val[mapped] + 1 > cntB[mapped]) { ok = false; break; }
                used_val[mapped]++;
                added.push_back(mapped);
            }
            if (!ok) {
                for (uint8_t m : added) used_val[m]--;
                used_val[v]--;
                continue;
            }
            span_piv[new_p] = x;
            usedB |= (1u << b);
            if (dfs_iso(k + 1)) return true;
            usedB &= ~(1u << b);
            span_piv[new_p] = 0;
            for (uint8_t m : added) used_val[m]--;
            used_val[v]--;
        }
        return false;
    };
    return dfs_iso(0);
}

// Choose an optimal basis of Code13 (maximizing weight-4 codewords early!)
array<uint32_t, 7> good_basis_13(const Code13 &R) {
    // Collect all nonzero codewords sorted by weight
    vector<uint32_t> cws;
    for (int m = 1; m < 128; m++) cws.push_back(R.cw[m]);
    sort(cws.begin(), cws.end(), [](uint32_t a, uint32_t b) {
        return __builtin_popcount(a) < __builtin_popcount(b);
    });
    array<uint32_t, 7> basis;
    uint32_t span[128] = {0};
    int rk = 0;
    // Greedy: at step rk, pick a codeword not in span of minimum weight (and breaking ties by max # of weight-4 words in new span!)
    while (rk < 7) {
        int best_w = 100, best_w4 = -1;
        uint32_t best_v = 0;
        int cur_sz = 1 << rk;
        for (uint32_t v : cws) {
            bool in_span = false;
            for (int m = 0; m < cur_sz; m++) if (span[m] == v) { in_span = true; break; }
            if (in_span) continue;
            int w = __builtin_popcount(v);
            if (w > best_w) break; // cws sorted by weight!
            int w4 = 0;
            for (int m = 0; m < cur_sz; m++) {
                int nw = __builtin_popcount(span[m] ^ v);
                if (nw == 4) w4 += 10;
                else if (nw == 5) w4 += 2;
            }
            if (w < best_w || (w == best_w && w4 > best_w4)) {
                best_w = w; best_w4 = w4; best_v = v;
            }
        }
        basis[rk] = best_v;
        for (int m = 0; m < cur_sz; m++) span[cur_sz | m] = span[m] ^ best_v;
        rk++;
    }
    return basis;
}

int main() {
    // Step A: Classify all [13, 7, >= 4]_2 codes
    for (int w0 = 3; w0 <= 6; w0++) {
        uint8_t c0 = (1u << w0) - 1;
        uint64_t avail0 = 0;
        for (int v = 1; v < 64; v++) {
            if (__builtin_popcount(v) >= w0 && __builtin_popcount(v ^ c0) >= 2) avail0 |= (1ULL << v);
        }
        cap_chosen[0] = c0;
        for (int lo = 0; lo <= w0; lo++) {
            for (int hi = 0; hi <= 6 - w0; hi++) {
                if (lo + hi < w0 || (w0 - lo) + hi < 2) continue;
                uint8_t c1 = ((1u << lo) - 1) | (((1u << hi) - 1) << w0);
                uint64_t av1 = avail0;
                av1 &= ~(1ULL << c1);
                for (int b = 0; b < 6; b++) av1 &= ~(1ULL << (c1 ^ (1 << b)));
                av1 &= ~(1ULL << (c0 ^ c1));
                for (int v = 1; v < 64; v++) {
                    if (!((av1 >> v) & 1ULL)) continue;
                    int vlo = __builtin_popcount(v & c0), vhi = __builtin_popcount(v >> w0);
                    if (vlo < lo || (vlo == lo && vhi < hi)) av1 &= ~(1ULL << v);
                }
                cap_chosen[1] = c1;
                dfs_cap(2, 1, av1);
            }
        }
    }
    map<vector<int>, vector<Code13>> buckets13;
    vector<Code13> all13;
    for (const auto &cap : raw_caps) {
        Code13 C = build_code13(cap);
        auto &vec = buckets13[C.inv];
        bool dup = false;
        for (const auto &ex : vec) if (caps_equivalent(C, ex)) { dup = true; break; }
        if (!dup) { vec.push_back(C); all13.push_back(C); }
    }
    cout << "Step A: Found " << all13.size() << " inequivalent [13, 7, >= 4]_2 codes.\n" << flush;
    assert(all13.size() == 47);

    // Step B: Exhaustively extend EACH of the 47 residual codes to [21, 8, 8]_2!
    map<vector<int>, vector<Code21>> buckets21;
    vector<Code21> all21;
    long long total_raw21 = 0, total_bt_nodes = 0;

    for (size_t ri = 0; ri < all13.size(); ri++) {
        auto b7 = good_basis_13(all13[ri]);
        // Precompute right codewords cw_r[0..127] and weights wr[0..127]
        uint32_t cw_r[128] = {};
        uint8_t wr[128] = {};
        for (int m = 1; m < 128; m++) {
            int b = __builtin_ctz(m);
            cw_r[m] = cw_r[m ^ (1 << b)] ^ b7[b];
            wr[m] = __builtin_popcount(cw_r[m]);
        }
        // Check weight of b7[0] (must be 4!)
        assert(wr[1] == 4);

        uint8_t cw_l[128] = {};
        array<uint32_t, 8> curG;
        curG[0] = 0xFFu;
        long long local_nodes = 0, local_sols = 0;

        // Symmetry breaking on bits 0..6 (S_7, since bit 7 = 0 is fixed):
        // Row 0 of left (a_0): wr[1] = 4 => wt(a_0) = 4 => WLOG a_0 = 0x0F (bits 0,1,2,3)!
        // Row 1 of left (a_1): stabilizer of a_0 in S_7 is S_4({0..3}) x S_3({4..6}),
        //   so WLOG a_1 = ((1<<lo)-1) | (((1<<hi)-1)<<4) for each valid (lo, hi)!
        // Row 2 of left (a_2): stabilizer of (a_0, a_1) in S_7 is S_lo x S_{4-lo} x S_hi x S_{3-hi},
        //   so WLOG within each of the 4 blocks, 1s are packed at the lowest bit indices of that block!
        auto canonical_row2 = [&](int lo1, int hi1) {
            // 4 blocks: [0, lo1), [lo1, 4), [4, 4+hi1), [4+hi1, 7)
            int sz[4] = {lo1, 4 - lo1, hi1, 3 - hi1};
            int st[4] = {0, lo1, 4, 4 + hi1};
            vector<uint8_t> reps;
            for (int c0 = 0; c0 <= sz[0]; c0++)
            for (int c1 = 0; c1 <= sz[1]; c1++)
            for (int c2 = 0; c2 <= sz[2]; c2++)
            for (int c3 = 0; c3 <= sz[3]; c3++) {
                uint8_t v = 0;
                int cs[4] = {c0, c1, c2, c3};
                for (int b = 0; b < 4; b++)
                    for (int t = 0; t < cs[b]; t++) v |= (1u << (st[b] + t));
                reps.push_back(v);
            }
            return reps;
        };

        auto is_valid_lv = [&](int r, uint8_t lv) -> bool {
            int prev = 1 << r;
            for (int m = 0; m < prev; m++) {
                int w_r = wr[prev | m];
                if (w_r >= 8) continue; // wl + wr >= 8 and (8-wl) + wr >= 8 automatically!
                int wl = __builtin_popcount(cw_l[m] ^ lv);
                if (wl + w_r < 8 || (8 - wl) + w_r < 8) return false;
            }
            return true;
        };

        function<void(int)> bt_left = [&](int r) {
            local_nodes++;
            if (r == 7) {
                local_sols++;
                total_raw21++;
                Code21 C = build_code21(curG);
                auto &vec = buckets21[C.inv];
                bool dup = false;
                for (const auto &ex : vec) if (codes21_equivalent(C, ex)) { dup = true; break; }
                if (!dup) {
                    vec.push_back(C);
                    all21.push_back(C);
                }
                return;
            }
            int prev = 1 << r;
            for (int lv = 0; lv < 128; lv++) {
                if (!is_valid_lv(r, lv)) continue;
                for (int m = 0; m < prev; m++) cw_l[prev | m] = cw_l[m] ^ lv;
                curG[r + 1] = ((uint32_t)lv) | (b7[r] << 8);
                bt_left(r + 1);
            }
        };

        // Fix a_0 = 0x0F
        cw_l[1] = 0x0F;
        curG[1] = 0x0Fu | (b7[0] << 8);
        for (int lo1 = 0; lo1 <= 4; lo1++) {
            for (int hi1 = 0; hi1 <= 3; hi1++) {
                uint8_t a1 = ((1u << lo1) - 1) | (((1u << hi1) - 1) << 4);
                if (!is_valid_lv(1, a1)) continue;
                cw_l[2] = a1; cw_l[3] = 0x0F ^ a1;
                curG[2] = ((uint32_t)a1) | (b7[1] << 8);
                auto reps2 = canonical_row2(lo1, hi1);
                for (uint8_t a2 : reps2) {
                    if (!is_valid_lv(2, a2)) continue;
                    for (int m = 0; m < 4; m++) cw_l[4 | m] = cw_l[m] ^ a2;
                    curG[3] = ((uint32_t)a2) | (b7[2] << 8);
                    bt_left(3);
                }
            }
        }
        total_bt_nodes += local_nodes;
        cout << "  Res #" << ri << " (W4=" << all13[ri].wd[4] << "): nodes=" << local_nodes
             << ", raw_sols=" << local_sols << ", unique_21_so_far=" << all21.size() << "\n" << flush;
    }

    cout << "\n===================================================================\n";
    cout << "EXHAUSTIVE CLASSIFICATION COMPLETE!\n";
    cout << "Total backtrack nodes: " << total_bt_nodes << "\n";
    cout << "Total raw [21, 8, 8]_2 extensions found: " << total_raw21 << "\n";
    cout << "EXACT NUMBER OF INEQUIVALENT [21, 8, >= 8]_2 CODES: " << all21.size()
         << " (across " << buckets21.size() << " invariant buckets)\n";
    cout << "===================================================================\n";

    ofstream fout(F28_DATA "/all_21_8_8_codes.txt");
    fout << all21.size() << "\n";
    for (size_t i = 0; i < all21.size(); i++) {
        auto &C = all21[i];
        cout << "  Code #" << i << ": B1..5=[" << C.B[1] << "," << C.B[2] << "," << C.B[3] << "," << C.B[4] << "," << C.B[5] << "] | A={";
        bool f = true;
        for (int w = 8; w <= 21; w++) if (C.wd[w]) { if (!f) cout << ","; f = false; cout << w << ":" << C.wd[w]; }
        cout << "}\n";
        for (int r = 0; r < 8; r++) fout << C.G[r] << (r < 7 ? " " : "\n");
    }
    fout.close();
    return 0;
}
