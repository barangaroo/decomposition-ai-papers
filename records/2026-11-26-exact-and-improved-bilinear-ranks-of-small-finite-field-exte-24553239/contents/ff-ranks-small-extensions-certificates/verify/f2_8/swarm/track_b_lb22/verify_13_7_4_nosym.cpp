// Independent cross-check of Step A: verify ALL [13, 7, >= 4]_2 codes WITHOUT the c1 symmetry break!
// Only break S_6 on the single minimum-weight column c0 of P (100% trivial symmetry break: w0 in {3,4,5,6}, c0 = (1<<w0)-1).
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <map>
#include <set>
#include <functional>
#include <cassert>
using namespace std;

using Cap13 = array<uint8_t, 13>;
vector<Cap13> raw_caps;
uint8_t chosen[7];
long long nodes = 0;

void dfs(int depth, int min_v, uint64_t avail) {
    nodes++;
    if (depth == 7) {
        Cap13 cap;
        for (int i = 0; i < 6; i++) cap[i] = (1u << i);
        for (int i = 0; i < 7; i++) cap[6 + i] = chosen[i];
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
        uint64_t na = avail;
        na &= ~(1ULL << x);
        for (int b = 0; b < 6; b++) na &= ~(1ULL << (x ^ (1 << b)));
        for (int i = 0; i < depth; i++) na &= ~(1ULL << (x ^ chosen[i]));
        chosen[depth] = x;
        dfs(depth + 1, x + 1, na);
    }
}

int main() {
    for (int w0 = 3; w0 <= 6; w0++) {
        uint8_t c0 = (1u << w0) - 1;
        uint64_t avail0 = 0;
        for (int v = 1; v < 64; v++)
            if (__builtin_popcount(v) >= w0 && __builtin_popcount(v ^ c0) >= 2) avail0 |= (1ULL << v);
        chosen[0] = c0;
        dfs(1, 1, avail0);
    }
    cout << "No-c1-symbreak check: nodes=" << nodes << ", raw_caps=" << raw_caps.size() << "\n";
    // Compute invariant bucket count (weight dist + sorted col_sig)!
    set<vector<int>> invs;
    for (const auto &cap : raw_caps) {
        uint32_t H[6] = {};
        for (int r = 0; r < 6; r++) for (int c = 0; c < 13; c++) if ((cap[c] >> r) & 1) H[r] |= (1u << c);
        int piv[6], rk = 0; bool isp[13] = {};
        for (int c = 0; c < 13 && rk < 6; c++) {
            int pv = -1; for (int r = rk; r < 6; r++) if ((H[r] >> c) & 1) { pv = r; break; }
            if (pv == -1) continue;
            swap(H[rk], H[pv]);
            for (int r = 0; r < 6; r++) if (r != rk && ((H[r] >> c) & 1)) H[r] ^= H[rk];
            piv[rk++] = c; isp[c] = true;
        }
        uint32_t G[7]; int bi = 0;
        for (int c = 0; c < 13; c++) if (!isp[c]) {
            uint32_t v = 1u << c; for (int r = 0; r < 6; r++) if ((H[r] >> c) & 1) v |= (1u << piv[r]);
            G[bi++] = v;
        }
        uint32_t cw[128] = {};
        int wd[14] = {}, cs[13][3] = {};
        for (int m = 1; m < 128; m++) {
            int b = __builtin_ctz(m); cw[m] = cw[m ^ (1 << b)] ^ G[b];
            int w = __builtin_popcount(cw[m]); wd[w]++;
            if (w >= 4 && w <= 6) for (int c = 0; c < 13; c++) if ((cw[m] >> c) & 1) cs[c][w - 4]++;
        }
        vector<int> inv(wd, wd + 14);
        for (int j = 0; j < 3; j++) {
            vector<int> s(13); for (int c = 0; c < 13; c++) s[c] = cs[c][j];
            sort(s.begin(), s.end());
            inv.insert(inv.end(), s.begin(), s.end());
        }
        invs.insert(inv);
    }
    cout << "Distinct invariant buckets (expected 46): " << invs.size() << "\n";
    return 0;
}
