// Dump exact full automorphism groups Aut(C_i) for all 12 B1=0 [21, 8, 8]_2 codes to aut_groups.txt.
// Verify every single emitted permutation preserves the exact RREF subspace key of C_i.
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

using Perm = array<int, 21>;
using SubspaceKey = array<uint32_t, 8>;

inline uint32_t perm_mask(uint32_t v, const Perm &pi) {
    uint32_t r = 0;
    while (v) { int j = __builtin_ctz(v); v &= v - 1; r |= (1u << pi[j]); }
    return r;
}

SubspaceKey rref_key(const array<uint32_t, 8> &G) {
    SubspaceKey R = G;
    int rk = 0;
    for (int col = 20; col >= 0 && rk < 8; col--) {
        int pv = -1;
        for (int r = rk; r < 8; r++) if ((R[r] >> col) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> col) & 1)) R[r] ^= R[rk];
        rk++;
    }
    assert(rk == 8);
    return R;
}

vector<Perm> compute_full_aut(const array<uint32_t, 8> &G) {
    SubspaceKey key0 = rref_key(G);
    uint32_t cw[256] = {};
    array<array<int, 6>, 21> sig{};
    const int wmap[6] = {8, 9, 10, 12, 13, 14};
    for (int m = 1; m < 256; m++) {
        int b = __builtin_ctz(m);
        cw[m] = cw[m ^ (1 << b)] ^ G[b];
        int w = __builtin_popcount(cw[m]);
        for (int wi = 0; wi < 6; wi++) if (w == wmap[wi])
            for (int c = 0; c < 21; c++) if ((cw[m] >> c) & 1) sig[c][wi]++;
    }
    array<uint8_t, 21> cols{};
    for (int r = 0; r < 8; r++)
        for (int c = 0; c < 21; c++) if ((G[r] >> c) & 1) cols[c] |= (1u << r);

    map<array<int, 6>, int> freq;
    for (int c = 0; c < 21; c++) freq[sig[c]]++;
    vector<int> order(21);
    for (int c = 0; c < 21; c++) order[c] = c;
    sort(order.begin(), order.end(), [&](int a, int b) {
        if (freq[sig[a]] != freq[sig[b]]) return freq[sig[a]] < freq[sig[b]];
        return sig[a] < sig[b];
    });
    uint32_t R[8]; for (int r = 0; r < 8; r++) R[r] = G[r];
    int info_idx[8], rk = 0;
    for (int c : order) {
        if (rk == 8) break;
        int pv = -1;
        for (int r = rk; r < 8; r++) if ((R[r] >> c) & 1) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> c) & 1)) R[r] ^= R[rk];
        info_idx[rk++] = c;
    }
    assert(rk == 8);
    array<uint8_t, 21> sys_cols{};
    for (int c = 0; c < 21; c++) {
        uint8_t col = 0;
        for (int r = 0; r < 8; r++) if ((R[r] >> c) & 1) col |= (1u << r);
        sys_cols[c] = col;
    }
    vector<int> val_to_idx[256];
    int cntB[256] = {};
    for (int c = 0; c < 21; c++) { val_to_idx[cols[c]].push_back(c); cntB[cols[c]]++; }

    bool is_info[21] = {};
    for (int i = 0; i < 8; i++) is_info[info_idx[i]] = true;
    vector<pair<uint8_t, int>> check_at[8];
    for (int c = 0; c < 21; c++) {
        if (is_info[c]) continue;
        uint8_t sc = sys_cols[c];
        if (sc == 0) continue;
        check_at[31 - __builtin_clz(sc)].push_back({sc, c});
    }

    uint8_t img[8], span_piv[8] = {};
    uint32_t usedB = 0;
    int used_val[256] = {};
    set<Perm> aut_set;

    function<void(int)> dfs = [&](int k) {
        if (k == 8) {
            // Reconstruct ALL coordinate permutations realizing this linear map.
            // Group source cols by their mapped value:
            map<uint8_t, vector<int>> src_by_val;
            for (int c = 0; c < 21; c++) {
                uint8_t sc = sys_cols[c], mapped = 0;
                for (int i = 0; i < 8; i++) if ((sc >> i) & 1) mapped ^= img[i];
                src_by_val[mapped].push_back(c);
            }
            // Generate product of permutations over values with multiplicity > 1 (at most 2! = 2 for B1=0 codes.)
            vector<uint8_t> vals;
            for (auto &[v, vec] : src_by_val) vals.push_back(v);
            Perm p; p.fill(-1);
            function<void(size_t)> emit = [&](size_t vi) {
                if (vi == vals.size()) {
                    // Verify p preserves G.
                    array<uint32_t, 8> Gp;
                    for (int r = 0; r < 8; r++) Gp[r] = perm_mask(G[r], p);
                    assert(rref_key(Gp) == key0);
                    aut_set.insert(p);
                    return;
                }
                uint8_t v = vals[vi];
                auto &srcs = src_by_val[v];
                auto dsts = val_to_idx[v];
                assert(srcs.size() == dsts.size());
                sort(dsts.begin(), dsts.end());
                do {
                    for (size_t i = 0; i < srcs.size(); i++) p[srcs[i]] = dsts[i];
                    emit(vi + 1);
                } while (next_permutation(dsts.begin(), dsts.end()));
            };
            emit(0);
            return;
        }
        int ca = info_idx[k];
        for (int b = 0; b < 21; b++) {
            if ((usedB >> b) & 1u) continue;
            if (sig[b] != sig[ca]) continue;
            uint8_t v = cols[b];
            bool dup_val = false;
            for (int b2 = 0; b2 < b; b2++)
                if (!((usedB >> b2) & 1u) && cols[b2] == v && sig[b2] == sig[ca]) { dup_val = true; break; }
            if (dup_val) continue;
            uint8_t x = v; int new_p = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (span_piv[bit]) x ^= span_piv[bit];
                else { new_p = bit; break; }
            }
            if (new_p == -1) continue;
            img[k] = v; used_val[v]++;
            if (used_val[v] > cntB[v]) { used_val[v]--; continue; }
            vector<uint8_t> added; bool ok = true;
            for (auto &[sc, ac] : check_at[k]) {
                uint8_t mapped = 0;
                for (int i = 0; i <= k; i++) if ((sc >> i) & 1) mapped ^= img[i];
                if (used_val[mapped] + 1 > cntB[mapped]) { ok = false; break; }
                used_val[mapped]++; added.push_back(mapped);
            }
            if (!ok) { for (uint8_t m : added) used_val[m]--; used_val[v]--; continue; }
            span_piv[new_p] = x; usedB |= (1u << b);
            dfs(k + 1);
            usedB &= ~(1u << b); span_piv[new_p] = 0;
            for (uint8_t m : added) used_val[m]--; used_val[v]--;
        }
    };
    dfs(0);
    return vector<Perm>(aut_set.begin(), aut_set.end());
}

int main() {
    ifstream fin(F28_DATA "/all_21_8_8_codes.txt");
    int N; fin >> N;
    ofstream fout(F28_DATA "/aut_groups.txt");
    for (int i = 0; i < N; i++) {
        array<uint32_t, 8> G;
        for (int r = 0; r < 8; r++) fin >> G[r];
        if (i == 11) { fout << i << " 0\n"; continue; } // B1=1 already excluded
        auto auts = compute_full_aut(G);
        cout << "Code #" << i << ": verified |Aut| = " << auts.size() << "\n";
        fout << i << " " << auts.size() << "\n";
        for (auto &p : auts) {
            for (int k = 0; k < 21; k++) fout << p[k] << (k < 20 ? " " : "\n");
        }
    }
    return 0;
}
