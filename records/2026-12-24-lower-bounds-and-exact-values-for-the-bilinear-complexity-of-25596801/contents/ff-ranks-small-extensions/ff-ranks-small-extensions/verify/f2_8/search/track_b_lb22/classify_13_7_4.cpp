// Exhaustive from-scratch classification of ALL inequivalent binary linear [13, 7, >= 4]_2 codes.
// Method: A [13, 7, >=4]_2 code has parity-check matrix H (6 x 13) of full rank 6,
// whose 13 columns are distinct nonzero vectors in F_2^6 with no 3 summing to 0 (a 13-cap in PG(5, 2)).
// Wait: ANY two [13, 7, >=4]_2 codes are equivalent iff their 13-caps are GL(6, 2)-equivalent.
// Even better: in systematic form H = [I_6 | P] (P has 7 columns in F_2^6 of weight >= 3):
//   - No column of P has weight <= 2
//   - No 2 columns of P have distance <= 1 (i.e. distinct & sum has weight >= 2)
//   - No 3 columns of P sum to 0!
// Since H has 13 columns and rank 6, we can ALWAYS choose 6 linearly independent columns as I_6.
// In fact, to guarantee 100% completeness without missing ANY equivalence class, we only need:
//   - Fix I_6 = {e_0..e_5}
//   - Break symmetry by permuting the 6 rows of I_6 (S_6):
//     * col 0 of P has MINIMUM weight w0 among the 7 cols of P, normalized to (1<<w0)-1 (w0 in {3,4,5,6})
//     * col 1 of P minimizes (lo, hi) = (popcnt(v & c0), popcnt(v >> w0)) among remaining 6 cols, normalized to canonical rep
//     * remaining 5 cols in increasing integer order, with (lo, hi) >= (lo1, hi1) and wt >= w0!
// Then deduplicate all found 13-caps under GL(6, 2) using exact code invariants + exact isomorphism test.
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <map>
#include <set>
#include <cassert>
using namespace std;

using Cap13 = array<uint8_t, 13>;

vector<Cap13> raw_caps;
long long bt_nodes = 0;

uint8_t chosen[7];

void dfs(int depth, int min_v, uint64_t avail, int w0, int lo1, int hi1) {
    bt_nodes++;
    if (depth == 7) {
        Cap13 cap;
        for (int i = 0; i < 6; i++) cap[i] = (1u << i);
        for (int i = 0; i < 7; i++) cap[6 + i] = chosen[i];
        raw_caps.push_back(cap);
        return;
    }
    int need = 7 - depth;
    // Count available >= min_v
    uint64_t mask = avail & (~0ULL << min_v);
    if (__builtin_popcountll(mask) < need) return;
    while (mask) {
        int x = __builtin_ctzll(mask);
        mask &= mask - 1;
        if (__builtin_popcountll(mask) < need - 1) break;
        // Forbid x, all x^e_i (distance 1 from x), and all x^chosen[i] (3-col sum = 0)
        uint64_t next_avail = avail;
        next_avail &= ~(1ULL << x);
        for (int b = 0; b < 6; b++) next_avail &= ~(1ULL << (x ^ (1 << b)));
        for (int i = 0; i < depth; i++) next_avail &= ~(1ULL << (x ^ chosen[i]));
        chosen[depth] = x;
        dfs(depth + 1, x + 1, next_avail, w0, lo1, hi1);
    }
}

// Compute the dual code (the [13, 7, 4]_2 code itself.) from H columns
array<uint32_t, 7> nullspace_13(const Cap13 &cols) {
    uint32_t H[6] = {};
    for (int r = 0; r < 6; r++)
        for (int c = 0; c < 13; c++)
            if ((cols[c] >> r) & 1) H[r] |= (1u << c);
    int piv_col[6];
    int rk = 0;
    bool is_piv[13] = {};
    for (int c = 0; c < 13 && rk < 6; c++) {
        int pv = -1;
        for (int r = rk; r < 6; r++) if ((H[r] >> c) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(H[rk], H[pv]);
        for (int r = 0; r < 6; r++) if (r != rk && ((H[r] >> c) & 1)) H[r] ^= H[rk];
        piv_col[rk] = c;
        is_piv[c] = true;
        rk++;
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

// Fine invariant for [13, 7, 4]_2:
// 1. Weight distribution (14 ints)
// 2. Sorted per-coordinate weight-4 incidence counts (13 ints)
// 3. Sorted per-coordinate weight-5 incidence counts (13 ints)
struct Code13 {
    Cap13 cap;
    array<uint32_t, 7> G;
    array<uint32_t, 128> cw;
    array<int, 14> wd;
    vector<int> inv;
    uint64_t cap_mask;
};

Code13 build_code13(const Cap13 &cap) {
    Code13 C;
    C.cap = cap;
    C.cap_mask = 0;
    for (uint8_t v : cap) C.cap_mask |= (1ULL << v);
    C.G = nullspace_13(cap);
    C.cw[0] = 0;
    C.wd.fill(0);
    int inc4[13] = {}, inc5[13] = {}, inc6[13] = {};
    for (int m = 1; m < 128; m++) {
        int b = __builtin_ctz(m);
        C.cw[m] = C.cw[m ^ (1 << b)] ^ C.G[b];
        int w = __builtin_popcount(C.cw[m]);
        assert(w >= 4);
        C.wd[w]++;
        if (w == 4) for (int c = 0; c < 13; c++) if ((C.cw[m] >> c) & 1) inc4[c]++;
        if (w == 5) for (int c = 0; c < 13; c++) if ((C.cw[m] >> c) & 1) inc5[c]++;
        if (w == 6) for (int c = 0; c < 13; c++) if ((C.cw[m] >> c) & 1) inc6[c]++;
    }
    vector<int> s4(inc4, inc4 + 13), s5(inc5, inc5 + 13), s6(inc6, inc6 + 13);
    sort(s4.begin(), s4.end()); sort(s5.begin(), s5.end()); sort(s6.begin(), s6.end());
    for (int i = 0; i < 14; i++) C.inv.push_back(C.wd[i]);
    for (int x : s4) C.inv.push_back(x);
    for (int x : s5) C.inv.push_back(x);
    for (int x : s6) C.inv.push_back(x);
    return C;
}

// Exact GL(6, 2) isomorphism test between two 13-caps.
// Map e_0..e_5 (first 6 cols of A) to ANY ordered 6-tuple of linearly independent cols of B.
// Wait: 13*12*11*10*9*8 is too big; instead backtrack over col i=0..5 of A mapped to cap_B,
// checking linearly independent AND checking that every partial linear combination in A's cap maps into B's cap.
// Wait: A's first 6 cols are I_6, and A's remaining 7 cols are combinations of I_6!
// Let's reorder A's basis? Even faster: map the 6 basis vectors of A (0..5) to 6 linearly independent vectors of B,
// pruning as soon as any col of A supported on {0..depth} fails to map into B.cap_mask.
bool caps_equivalent(const Code13 &A, const Code13 &B) {
    if (A.inv != B.inv) return false;
    // Reorder A's columns so first 6 are basis I_6? They already are.
    // Precompute which cols of A (6..12) have max bit == k
    vector<uint8_t> check_at[6];
    for (int j = 6; j < 13; j++) {
        int hi = 31 - __builtin_clz(A.cap[j]);
        check_at[hi].push_back(A.cap[j]);
    }
    // Also precompute per-coordinate signature (inc4, inc5, inc6) for A and B to prune heavily.
    auto col_sigs = [](const Code13 &C) {
        array<array<int, 3>, 13> sig{};
        for (int m = 1; m < 128; m++) {
            int w = __builtin_popcount(C.cw[m]);
            if (w >= 4 && w <= 6) {
                for (int c = 0; c < 13; c++) if ((C.cw[m] >> c) & 1) sig[c][w - 4]++;
            }
        }
        return sig;
    };
    auto sigA = col_sigs(A);
    auto sigB = col_sigs(B);

    uint8_t img[6];
    uint64_t usedB = 0;
    uint8_t span_piv[6] = {};
    function<bool(int)> dfs_iso = [&](int k) -> bool {
        if (k == 6) {
            // Verify ALL 13 cols of A map into B.cap_mask (already checked.)
            return true;
        }
        for (int b = 0; b < 13; b++) {
            if ((usedB >> b) & 1ULL) continue;
            if (sigB[b] != sigA[k]) continue;
            uint8_t v = B.cap[b];
            // Check linear independence from img[0..k-1]
            uint8_t x = v;
            int new_p = -1;
            for (int bit = 5; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (span_piv[bit]) x ^= span_piv[bit];
                else { new_p = bit; break; }
            }
            if (new_p == -1) continue;
            img[k] = v;
            // Check all check_at[k]
            bool ok = true;
            for (uint8_t comb : check_at[k]) {
                uint8_t mapped = 0;
                for (int i = 0; i <= k; i++) if ((comb >> i) & 1) mapped ^= img[i];
                if (!((B.cap_mask >> mapped) & 1ULL)) { ok = false; break; }
            }
            if (!ok) continue;
            span_piv[new_p] = x;
            usedB |= (1ULL << b);
            if (dfs_iso(k + 1)) return true;
            usedB &= ~(1ULL << b);
            span_piv[new_p] = 0;
        }
        return false;
    };
    return dfs_iso(0);
}

int main() {
    for (int w0 = 3; w0 <= 6; w0++) {
        uint8_t c0 = (1u << w0) - 1;
        uint64_t avail0 = 0;
        for (int v = 1; v < 64; v++) {
            if (__builtin_popcount(v) >= w0 && __builtin_popcount(v ^ c0) >= 2) {
                avail0 |= (1ULL << v);
            }
        }
        chosen[0] = c0;
        for (int lo = 0; lo <= w0; lo++) {
            for (int hi = 0; hi <= 6 - w0; hi++) {
                if (lo + hi < w0) continue;
                int dist0 = (w0 - lo) + hi;
                if (dist0 < 2) continue;
                uint8_t c1 = ((1u << lo) - 1) | (((1u << hi) - 1) << w0);
                uint64_t av1 = avail0;
                av1 &= ~(1ULL << c1);
                for (int b = 0; b < 6; b++) av1 &= ~(1ULL << (c1 ^ (1 << b)));
                av1 &= ~(1ULL << (c0 ^ c1));
                for (int v = 1; v < 64; v++) {
                    if (!((av1 >> v) & 1ULL)) continue;
                    int vlo = __builtin_popcount(v & c0);
                    int vhi = __builtin_popcount(v >> w0);
                    if (vlo < lo || (vlo == lo && vhi < hi)) av1 &= ~(1ULL << v);
                }
                chosen[1] = c1;
                dfs(2, 1, av1, w0, lo, hi);
            }
        }
    }
    cout << "Backtrack complete. nodes=" << bt_nodes << ", raw systematic 13-caps=" << raw_caps.size() << "\n" << flush;

    // Deduplicate up to exact GL(6, 2) equivalence.
    map<vector<int>, vector<Code13>> buckets;
    int unique_cnt = 0;
    for (const auto &cap : raw_caps) {
        Code13 C = build_code13(cap);
        auto &vec = buckets[C.inv];
        bool dup = false;
        for (const auto &ex : vec) {
            if (caps_equivalent(C, ex)) { dup = true; break; }
        }
        if (!dup) {
            vec.push_back(C);
            unique_cnt++;
        }
    }
    cout << "EXACT number of inequivalent [13, 7, >= 4]_2 codes = " << unique_cnt
         << " (across " << buckets.size() << " invariant buckets)\n";
    int idx = 0;
    for (auto &[inv, vec] : buckets) {
        for (auto &C : vec) {
            cout << "  #" << idx++ << ": W={";
            bool f = true;
            for (int w = 4; w <= 13; w++) if (C.wd[w]) { if (!f) cout << ","; f = false; cout << w << ":" << C.wd[w]; }
            cout << "} cols=[";
            for (int c = 0; c < 13; c++) cout << (int)C.cap[c] << (c<12?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
