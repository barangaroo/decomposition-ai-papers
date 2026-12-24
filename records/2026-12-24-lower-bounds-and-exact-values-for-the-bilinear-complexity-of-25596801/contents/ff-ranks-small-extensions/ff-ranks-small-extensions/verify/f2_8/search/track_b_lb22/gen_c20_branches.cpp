// Generate exact Aut(C_20) (order 23,040) and output the exact lossless stabilizer-chain branches
// (fixing 4 points of B -> |Stab| <= 2!) for:
//   - Code #6_even: j_order = (13, 15, 11, 16)  [4 of the 5 pts of sub2_5 {11,13,15,16,17}!]
//   - Code #8_even: j_order = (0, 3, 4, 7)      [tetrad O_1 of #8, plus 11!]
// Note: we use the exact C_20 from Code #6 (coords 0..19) and verify |Aut(C_20)| == 23040!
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

using Perm20 = array<int, 20>;
using Key8 = array<uint32_t, 8>;

inline uint32_t perm20(uint32_t v, const Perm20 &p) {
    uint32_t r = 0; while (v) { int j = __builtin_ctz(v); v &= v - 1; r |= (1u << p[j]); } return r;
}
Key8 rref8(array<uint32_t, 8> G) {
    int rk = 0;
    for (int col = 19; col >= 0 && rk < 8; col--) {
        int pv = -1; for (int r = rk; r < 8; r++) if ((G[r] >> col) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(G[rk], G[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((G[r] >> col) & 1)) G[r] ^= G[rk];
        rk++;
    }
    assert(rk == 8);
    return G;
}

vector<Perm20> compute_aut_c20(array<uint32_t, 8> G) {
    // Drop bit 20
    for (int r = 0; r < 8; r++) G[r] &= ((1u << 20) - 1);
    Key8 k0 = rref8(G);
    array<uint8_t, 20> cols{};
    for (int r = 0; r < 8; r++) for (int c = 0; c < 20; c++) if ((G[r] >> c) & 1) cols[c] |= (1u << r);
    // Pick info set of 8 cols
    uint32_t R[8]; for (int r = 0; r < 8; r++) R[r] = G[r];
    int info[8], rk = 0; bool is_info[20] = {};
    for (int c = 0; c < 20 && rk < 8; c++) {
        int pv = -1; for (int r = rk; r < 8; r++) if ((R[r] >> c) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> c) & 1)) R[r] ^= R[rk];
        info[rk++] = c; is_info[c] = true;
    }
    array<uint8_t, 20> sys{};
    for (int c = 0; c < 20; c++) { uint8_t v = 0; for (int r = 0; r < 8; r++) if ((R[r]>>c)&1) v |= (1u<<r); sys[c] = v; }
    int val_to_idx[256]; fill(val_to_idx, val_to_idx + 256, -1);
    for (int c = 0; c < 20; c++) { assert(val_to_idx[cols[c]] == -1); val_to_idx[cols[c]] = c; }
    vector<pair<uint8_t, int>> chk[8];
    for (int c = 0; c < 20; c++) if (!is_info[c]) chk[31 - __builtin_clz(sys[c])].push_back({sys[c], c});

    uint8_t img[8], piv[8] = {};
    uint32_t used = 0;
    vector<Perm20> auts;
    function<void(int)> dfs = [&](int k) {
        if (k == 8) {
            Perm20 p;
            for (int c = 0; c < 20; c++) {
                uint8_t sc = sys[c], m = 0;
                for (int i = 0; i < 8; i++) if ((sc >> i) & 1) m ^= img[i];
                p[c] = val_to_idx[m];
            }
            auts.push_back(p);
            return;
        }
        for (int b = 0; b < 20; b++) {
            if ((used >> b) & 1u) continue;
            uint8_t v = cols[b], x = v; int np = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (piv[bit]) x ^= piv[bit]; else { np = bit; break; }
            }
            if (np == -1) continue;
            img[k] = v;
            bool ok = true;
            for (auto &[sc, ac] : chk[k]) {
                uint8_t m = 0; for (int i = 0; i <= k; i++) if ((sc >> i) & 1) m ^= img[i];
                if (val_to_idx[m] == -1) { ok = false; break; }
            }
            if (!ok) continue;
            piv[np] = x; used |= (1u << b);
            dfs(k + 1);
            used &= ~(1u << b); piv[np] = 0;
        }
    };
    dfs(0);
    assert(auts.size() == 23040);
    // Spot check
    for (int t = 0; t < 100; t++) {
        array<uint32_t, 8> Gp; for (int r = 0; r < 8; r++) Gp[r] = perm20(G[r], auts[t * 230]);
        assert(rref8(Gp) == k0);
    }
    return auts;
}

int main() {
    ifstream fin(F28_DATA "/all_21_8_8_codes.txt");
    int N; fin >> N;
    array<uint32_t, 8> G6, G8;
    for (int i = 0; i < N; i++) {
        array<uint32_t, 8> tmp; for (int r = 0; r < 8; r++) fin >> tmp[r];
        if (i == 6) G6 = tmp;
        if (i == 8) G8 = tmp;
    }
    for (auto [cid, G] : vector<pair<int, array<uint32_t, 8>>>{{6, G6}, {8, G8}}) {
        auto auts = compute_aut_c20(G);
        // Compute exact 4-point stabilizer-chain orbit reps of Aut(C_20).
        vector<array<int, 4>> branches;
        auto orbs = [](const vector<Perm20> &grp, uint32_t used) {
            bool seen[20] = {}; vector<int> reps;
            for (int i = 0; i < 20; i++) {
                if (((used >> i) & 1u) || seen[i]) continue;
                int mn = 20; for (const auto &g : grp) { seen[g[i]] = true; mn = min(mn, g[i]); }
                reps.push_back(mn);
            }
            return reps;
        };
        for (int i0 : orbs(auts, 0)) {
            vector<Perm20> g1; for (auto &g : auts) if (g[i0] == i0) g1.push_back(g);
            for (int i1 : orbs(g1, 1u << i0)) {
                vector<Perm20> g2; for (auto &g : g1) if (g[i1] == i1) g2.push_back(g);
                for (int i2 : orbs(g2, (1u<<i0)|(1u<<i1))) {
                    vector<Perm20> g3; for (auto &g : g2) if (g[i2] == i2) g3.push_back(g);
                    for (int i3 : orbs(g3, (1u<<i0)|(1u<<i1)|(1u<<i2))) {
                        branches.push_back({i0, i1, i2, i3});
                    }
                }
            }
        }
        cout << "Code #" << cid << " C_20 (|Aut|=23040): exact 4-point branches = " << branches.size() << "\n";
        ofstream fout(F28_DATA "/c20_branches_" + to_string(cid) + ".txt");
        for (auto &b : branches) fout << b[0] << " " << b[1] << " " << b[2] << " " << b[3] << "\n";
    }
    return 0;
}
