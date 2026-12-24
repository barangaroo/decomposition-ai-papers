// Fast C++20 checker:
// 1. Exhaustively check if a binary [20, 12, 5]_2 code exists (actually check [18, 10, 5]_2!).
//    Wait: [n, n-8, 5]_2 <=> n-8 columns in F_2^8 (besides I_8) such that:
//      - each col has weight >= 4
//      - sum of any 2 cols has weight >= 3
//      - sum of any 3 cols has weight >= 2
//      - sum of any 4 cols is nonzero (weight >= 1)
//    We check exact max n for r=8, d=5! (Known: [17, 9, 5]_2 exists, [18, 10, 5]_2 does NOT.)
//    If [18, 10, 5]_2 does NOT exist, then [20, 12, 5]_2 CANNOT exist (shortening twice gives [18, 10, 5]_2).
//    Wait: even simpler, let's prove [18, 10, 5]_2 does not exist directly (and verify [17, 9, 5]_2 exists as positive control).
#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cassert>
using namespace std;

// Actually, wait: for [18, 10, 5]_2, we have 10 columns in F_2^8 added to I_8.
// Even better: check if a [n, n-8, 5]_2 exists using exact clique / backtracking with symmetry.
// Wait: ANY [n, n-8, 5]_2 code has at least one codeword of weight 5 (otherwise d>=6, and for r=8, d=6 even max n is smaller.).
// If there is a codeword of weight 5, WLOG its support is {0,1,2,3,4}, and we can put {0,1,2,3,5,6,7,8}? No, put 4 of its coords in I_8 and 1 in P,
// so the FIRST column of P is 0b00001111 (weight 4, i.e., 0x0F).
// Wait: what if d >= 6? Then every column of P has weight >= 5! Let's check BOTH cases (min col wt of P is 4 vs >= 5).

uint8_t cand_cols[256];
int n_cand = 0;

// Precomputed pairwise compatibility: a ^ b has popcount >= 3
bool compat2[256][256];

int target_k; // number of columns in P (n - 8)
uint8_t chosen[20];
bool found_sol = false;
long long nodes = 0;

// Check if adding x preserves no weight-3 or weight-4 dependencies with I_8 and chosen[0..cnt-1]:
// - popcount(x) >= 4 (already filtered)
// - for all i: popcount(x ^ chosen[i]) >= 3 (filtered via compat2)
// - for all i < j: popcount(x ^ chosen[i] ^ chosen[j]) >= 2
// - for all i < j < l: (x ^ chosen[i] ^ chosen[j] ^ chosen[l]) != 0
// Note: we can maintain a 256-bit forbidden bitset.
// When we add a column c:
//   - forbids all y with popcount(y ^ c) < 3 (distance <= 2 from c)
//   - for each old a: forbids all y with popcount(y ^ a ^ c) < 2 (distance <= 1 from a^c)
//   - for each old a < b: forbids y = a ^ b ^ c (distance 0 from a^b^c)
struct Bit256 {
    uint64_t w[4] = {0,0,0,0};
    void set(int i) { w[i>>6] |= (1ULL << (i&63)); }
    bool test(int i) const { return (w[i>>6] >> (i&63)) & 1; }
    int count_from(int start) const {
        int c = 0;
        for (int i = start; i < 256; i++) if (test(i)) c++;
        return c;
    }
};

// Precompute masks of vectors at distance <= 2 and distance <= 1 from each v in 0..255
Bit256 ball2[256], ball1[256];

inline void or_not(Bit256 &avail, const Bit256 &forb) {
    for (int i = 0; i < 4; i++) avail.w[i] &= ~forb.w[i];
}

int popcnt256(const Bit256 &b) {
    return __builtin_popcountll(b.w[0]) + __builtin_popcountll(b.w[1]) +
           __builtin_popcountll(b.w[2]) + __builtin_popcountll(b.w[3]);
}

void dfs(int depth, int min_v, Bit256 avail) {
    if (found_sol) return;
    nodes++;
    if (depth == target_k) {
        found_sol = true;
        return;
    }
    int need = target_k - depth;
    // Quick upper bound: count available >= min_v
    int rem = 0;
    uint8_t list[256];
    for (int i = min_v; i < 256; i++) {
        if (avail.test(i)) list[rem++] = i;
    }
    if (rem < need) return;
    // Also: each chosen vector covers at most 1 + 8 + ... no, better: pairwise balls of radius 1 around chosen are disjoint?
    // Wait: just iterate.
    for (int idx = 0; idx <= rem - need; idx++) {
        uint8_t x = list[idx];
        Bit256 next_avail = avail;
        // Remove <= x
        for (int b = 0; b < 4; b++) {
            int lo = b * 64, hi = lo + 63;
            if (hi <= x) next_avail.w[b] = 0;
            else if (lo <= x) next_avail.w[b] &= ~((x - lo == 63) ? ~0ULL : ((1ULL << (x - lo + 1)) - 1));
        }
        or_not(next_avail, ball2[x]);
        for (int i = 0; i < depth; i++) {
            or_not(next_avail, ball1[x ^ chosen[i]]);
        }
        for (int i = 0; i < depth; i++) {
            for (int j = i + 1; j < depth; j++) {
                int f = x ^ chosen[i] ^ chosen[j];
                next_avail.w[f >> 6] &= ~(1ULL << (f & 63));
            }
        }
        chosen[depth] = x;
        dfs(depth + 1, x + 1, next_avail);
        if (found_sol) return;
    }
}

bool check_exists(int n) {
    // Check if [n, n-8, 5]_2 exists.
    // Symmetry breaking on first column chosen[0]:
    // By permuting the 8 rows of I_8, the minimum-weight column of P can be normalized to:
    //   wt 4: 0x0F (0b00001111)
    //   wt 5: 0x1F (0b00011111)
    //   wt 6: 0x3F
    //   wt 7: 0x7F
    //   wt 8: 0xFF
    // And in each case, all remaining columns have weight >= wt(chosen[0]).
    // Even better: when chosen[0] = 0x0F, permuting {0..3} and {4..7} independently normalizes chosen[1] to (a, b) = (wt in low 4, wt in high 4).
    target_k = n - 8;
    found_sol = false;
    nodes = 0;
    for (int w0 = 4; w0 <= 8; w0++) {
        uint8_t c0 = (1 << w0) - 1;
        Bit256 avail;
        for (int v = 0; v < 256; v++) {
            if (__builtin_popcount(v) >= w0 && __builtin_popcount(v ^ c0) >= 3) {
                avail.set(v);
            }
        }
        chosen[0] = c0;
        // Normalize chosen[1] by permuting bits 0..w0-1 and w0..7 independently.
        // A vector v is characterized up to S_{w0} x S_{8-w0} by (lo_wt, hi_wt) where lo_wt = popcnt(v & c0), hi_wt = popcnt(v >> w0).
        // Pick canonical representative: lowest lo_wt bits of low block, lowest hi_wt bits of high block.
        for (int lo = 0; lo <= w0; lo++) {
            for (int hi = 0; hi <= 8 - w0; hi++) {
                if (lo + hi < w0) continue;
                int dist0 = (w0 - lo) + hi;
                if (dist0 < 3) continue;
                uint8_t c1 = ((1 << lo) - 1) | (((1 << hi) - 1) << w0);
                // Restrict remaining columns to weight >= w0 AND lex >= something? Wait: we only break symmetry on c1,
                // so remaining columns can be ANY valid column in avail (not just > c1).
                // Wait: to avoid duplicate search, we can require remaining columns to have (lo', hi') >= (lo, hi).
                Bit256 av2 = avail;
                or_not(av2, ball2[c1]);
                or_not(av2, ball1[c0 ^ c1]);
                for (int v = 0; v < 256; v++) {
                    if (!av2.test(v)) continue;
                    int vlo = __builtin_popcount(v & c0);
                    int vhi = __builtin_popcount(v >> w0);
                    if (vlo < lo || (vlo == lo && vhi < hi)) av2.w[v>>6] &= ~(1ULL << (v&63));
                }
                chosen[1] = c1;
                dfs(2, 0, av2);
                if (found_sol) return true;
            }
        }
    }
    return false;
}

int main() {
    for (int v = 0; v < 256; v++) {
        for (int u = 0; u < 256; u++) {
            int d = __builtin_popcount(u ^ v);
            if (d <= 2) ball2[v].set(u);
            if (d <= 1) ball1[v].set(u);
        }
    }
    for (int n : {17, 18}) {
        bool ex = check_exists(n);
        cout << "[" << n << ", " << (n-8) << ", 5]_2 exists: " << (ex ? "YES" : "NO")
             << " (nodes=" << nodes << ")\n";
        if (ex) {
            cout << "  P cols: ";
            for (int i = 0; i < n-8; i++) cout << (int)chosen[i] << " ";
            cout << "\n";
        }
    }
    return 0;
}
