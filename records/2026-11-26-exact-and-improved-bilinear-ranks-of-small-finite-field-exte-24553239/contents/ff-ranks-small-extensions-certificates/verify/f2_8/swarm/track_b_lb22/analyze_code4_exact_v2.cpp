// Fast exact analysis of Code #4 (AG(2,3) projective doubly-even [21,8,8]_2):
// 1. Find ALL 2-mode pairs (#4, pi(#4)) modulo Aut(#4) on left AND right (double cosets)!
// 2. Count TOTAL distinct 2-mode copies C2 = pi(#4) intersecting #4!
// 3. Exhaustively test ALL 3-mode pairwise-intersecting triples (#4, C2, C3) (all 3 copies of #4)!
// 4. Exhaustively test FULL Schur-product condition (ii) on ALL 3-mode (#4, #4, #4) triples!
// 5. Also report S(#4, C2) wt-1..4 coverage for EVERY double coset!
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
#include <unordered_set>
#include <cassert>
using namespace std;

using Perm = array<int, 21>;

inline uint32_t perm_mask(uint32_t v, const Perm &pi) {
    uint32_t r = 0;
    while (v) { int j = __builtin_ctz(v); v &= v - 1; r |= (1u << pi[j]); }
    return r;
}

inline Perm compose(const Perm &a, const Perm &b) {
    Perm r; for (int i = 0; i < 21; i++) r[i] = a[b[i]]; return r;
}
inline Perm invert(const Perm &a) {
    Perm r; for (int i = 0; i < 21; i++) r[a[i]] = i; return r;
}

// Fast canonical signature of a copy pi(#4):
// Notice #4 is UNIQUELY determined by its 12 weight-4 dual words (each = 3-pt line in N9 + 1 pt in T12)
// Wait: let's verify! Do two copies of #4 with the same 12 weight-4 dual words have to be the SAME code?
// Even simpler: compute sorted array of 12 weight-4 dual words? No, what if two different copies share d4?
// Compute 128-bit hash (two 64-bit hashes) of the sorted 255 codewords AND verify no hash collisions by storing sorted G in RREF (ONLY 8 uint32_t = 32 bytes!!)!
// GENIUS!! RREF of G (8 rows, unique canonical basis of any 8-dim subspace!) is EXACT and ONLY 32 bytes!!
using SubspaceKey = array<uint32_t, 8>;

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

SubspaceKey perm_code_key(const array<uint32_t, 8> &G, const Perm &pi) {
    array<uint32_t, 8> Gp;
    for (int r = 0; r < 8; r++) Gp[r] = perm_mask(G[r], pi);
    return rref_key(Gp);
}

int main() {
    ifstream fin(F28_DATA "/all_21_8_8_codes.txt");
    int N; fin >> N;
    array<uint32_t, 8> G4;
    for (int i = 0; i < N; i++) {
        array<uint32_t, 8> tmp;
        for (int r = 0; r < 8; r++) fin >> tmp[r];
        if (i == 4) G4 = tmp;
    }
    SubspaceKey key0 = rref_key(G4);
    array<uint32_t, 256> cw4; cw4[0] = 0;
    vector<uint32_t> w8, w12, min_cw;
    for (int m = 1; m < 256; m++) {
        int b = __builtin_ctz(m);
        cw4[m] = cw4[m ^ (1 << b)] ^ G4[b];
        int w = __builtin_popcount(cw4[m]);
        if (w == 8) { w8.push_back(cw4[m]); min_cw.push_back(cw4[m]); }
        else if (w == 12) { w12.push_back(cw4[m]); min_cw.push_back(cw4[m]); }
    }
    uint8_t cols[21] = {};
    for (int r = 0; r < 8; r++)
        for (int c = 0; c < 21; c++) if ((G4[r] >> c) & 1) cols[c] |= (1u << r);

    vector<array<int, 3>> d3;
    vector<array<int, 4>> d4;
    for (int a = 0; a < 21; a++)
        for (int b = a + 1; b < 21; b++)
            for (int c = b + 1; c < 21; c++) {
                if ((cols[a] ^ cols[b] ^ cols[c]) == 0) d3.push_back({a, b, c});
                for (int d = c + 1; d < 21; d++)
                    if ((cols[a] ^ cols[b] ^ cols[c] ^ cols[d]) == 0) d4.push_back({a, b, c, d});
            }
    bool inT[21] = {};
    for (auto &t : d3) for (int x : t) inT[x] = true;
    vector<int> N9, T12;
    for (int i = 0; i < 21; i++) { if (inT[i]) T12.push_back(i); else N9.push_back(i); }

    int line_mask[21] = {};
    map<int, int> line_to_t;
    set<int> line_set;
    for (auto &q : d4) {
        int tp = -1, lmask = 0;
        for (int x : q) { if (inT[x]) tp = x; else lmask |= (1 << x); }
        line_mask[tp] = lmask;
        line_to_t[lmask] = tp;
        line_set.insert(lmask);
    }

    // Build all 432 elements of Aut(#4)
    int lm0 = line_mask[T12[0]];
    vector<int> L0;
    for (int x : N9) if ((lm0 >> x) & 1) L0.push_back(x);
    int p_out = -1;
    for (int x : N9) if (!((lm0 >> x) & 1)) { p_out = x; break; }
    array<int, 3> src3 = {L0[0], L0[1], p_out};

    vector<Perm> auts;
    for (int i0 = 0; i0 < 9; i0++)
    for (int i1 = 0; i1 < 9; i1++) if (i1 != i0)
    for (int i2 = 0; i2 < 9; i2++) if (i2 != i0 && i2 != i1) {
        int a0 = N9[i0], a1 = N9[i1], a2 = N9[i2];
        if (line_set.count((1<<a0)|(1<<a1)|(1<<a2))) continue;
        auto third = [&](int u, int v) {
            for (int lm : line_set) if (((lm>>u)&1) && ((lm>>v)&1)) return __builtin_ctz(lm ^ (1<<u) ^ (1<<v));
            assert(false); return -1;
        };
        Perm g; g.fill(-1);
        g[src3[0]] = a0; g[src3[1]] = a1; g[src3[2]] = a2;
        for (int it = 0; it < 4; it++)
            for (int u : N9) if (g[u] != -1)
                for (int v : N9) if (v > u && g[v] != -1) {
                    int w = third(u, v);
                    if (g[w] == -1) g[w] = third(g[u], g[v]);
                }
        for (int t : T12) {
            int lm = line_mask[t], ml = 0;
            while (lm) { int j = __builtin_ctz(lm); lm &= lm - 1; ml |= (1 << g[j]); }
            g[t] = line_to_t[ml];
        }
        assert(perm_code_key(G4, g) == key0);
        auts.push_back(g);
    }
    assert(auts.size() == 432);

    // Precompute cov4
    static uint8_t cov4[1 << 21];
    memset(cov4, 0, sizeof(cov4));
    for (uint32_t u : w8) {
        int b[8], nb = 0;
        for (int i = 0; i < 21; i++) if ((u >> i) & 1) b[nb++] = i;
        for (int i0 = 0; i0 < 8; i0++)
        for (int i1 = i0+1; i1 < 8; i1++)
        for (int i2 = i1+1; i2 < 8; i2++)
        for (int i3 = i2+1; i3 < 8; i3++)
            cov4[(1<<b[i0])|(1<<b[i1])|(1<<b[i2])|(1<<b[i3])] = 1;
    }

    // Find all valid pi modulo left-action of Aut(#4) on src3 (2 orbits: collinear vs non-collinear)
    vector<array<int, 3>> dst_orbits = {{L0[0], L0[1], L0[2]}, {L0[0], L0[1], p_out}};
    vector<int> rem_src;
    for (int x : N9) if (x != src3[0] && x != src3[1] && x != src3[2]) rem_src.push_back(x);

    // Deduplicate valid copies C2 = pi(#4) into Aut(#4)-orbits (double cosets!) using exact SubspaceKey!
    map<SubspaceKey, Perm> raw_copies;
    for (int orb = 0; orb < 2; orb++) {
        vector<int> rem_dst;
        for (int x : N9) if (x != dst_orbits[orb][0] && x != dst_orbits[orb][1] && x != dst_orbits[orb][2]) rem_dst.push_back(x);
        sort(rem_dst.begin(), rem_dst.end());
        do {
            Perm pi; pi.fill(-1);
            for (int k = 0; k < 3; k++) pi[src3[k]] = dst_orbits[orb][k];
            for (int k = 0; k < 6; k++) pi[rem_src[k]] = rem_dst[k];
            int mline[21];
            for (int t : T12) {
                int ml = 0, lm = line_mask[t];
                while (lm) { int j = __builtin_ctz(lm); lm &= lm - 1; ml |= (1 << pi[j]); }
                mline[t] = ml;
            }
            vector<array<int, 3>> ok_bij[4][4];
            bool dead = false;
            for (int a = 0; a < 4; a++) {
                bool has = false;
                for (int b = 0; b < 4; b++) {
                    array<int, 3> p3 = d3[b]; sort(p3.begin(), p3.end());
                    do {
                        bool ok = true;
                        for (int k = 0; k < 3; k++) if (cov4[mline[d3[a][k]] | (1 << p3[k])]) { ok = false; break; }
                        if (ok) { ok_bij[a][b].push_back(p3); has = true; }
                    } while (next_permutation(p3.begin(), p3.end()));
                }
                if (!has) { dead = true; break; }
            }
            if (dead) continue;
            array<int, 4> pt = {0, 1, 2, 3};
            do {
                if (ok_bij[0][pt[0]].empty() || ok_bij[1][pt[1]].empty() ||
                    ok_bij[2][pt[2]].empty() || ok_bij[3][pt[3]].empty()) continue;
                for (auto &b0 : ok_bij[0][pt[0]])
                for (auto &b1 : ok_bij[1][pt[1]])
                for (auto &b2 : ok_bij[2][pt[2]])
                for (auto &b3 : ok_bij[3][pt[3]]) {
                    for (int k = 0; k < 3; k++) {
                        pi[d3[0][k]] = b0[k]; pi[d3[1][k]] = b1[k];
                        pi[d3[2][k]] = b2[k]; pi[d3[3][k]] = b3[k];
                    }
                    // Full 2-mode check!
                    uint32_t p2[246];
                    for (size_t i = 0; i < min_cw.size(); i++) p2[i] = perm_mask(min_cw[i], pi);
                    bool ok_all = true;
                    for (size_t i = 0; i < min_cw.size() && ok_all; i++) {
                        uint32_t u = min_cw[i];
                        for (size_t j = 0; j < min_cw.size(); j++)
                            if ((u & p2[j]) == 0) { ok_all = false; break; }
                    }
                    if (ok_all) {
                        SubspaceKey key = perm_code_key(G4, pi);
                        raw_copies.try_emplace(key, pi);
                    }
                }
            } while (next_permutation(pt.begin(), pt.end()));
        } while (next_permutation(rem_dst.begin(), rem_dst.end()));
    }
    cout << "Raw distinct C2 copies from orbit reps: " << raw_copies.size() << "\n" << flush;

    // Group into Aut(#4)-orbits and count TOTAL distinct C2 copies!
    set<SubspaceKey> visited;
    vector<Perm> orbit_reps;
    vector<int> orbit_sizes;
    vector<SubspaceKey> all_C2_keys;
    vector<Perm> all_C2_pis;

    for (auto &[key, pi] : raw_copies) {
        if (visited.count(key)) continue;
        orbit_reps.push_back(pi);
        int sz = 0;
        for (const auto &g : auts) {
            Perm gp = compose(g, pi);
            SubspaceKey gk = perm_code_key(G4, gp);
            if (visited.insert(gk).second) {
                sz++;
                all_C2_keys.push_back(gk);
                all_C2_pis.push_back(gp);
            }
        }
        orbit_sizes.push_back(sz);
    }
    cout << "EXACT Aut(#4)-orbits of 2-mode copies C2 = pi(#4): " << orbit_reps.size() << "\n";
    cout << "TOTAL distinct copies C2 = pi(#4) mutually intersecting with #4: " << all_C2_pis.size() << "\n";
    for (size_t oi = 0; oi < orbit_reps.size(); oi++) {
        // Compute S(#4, C2) stats!
        static uint8_t hit[1 << 21];
        memset(hit, 0, sizeof(hit));
        array<uint32_t, 256> c2; c2[0] = 0;
        for (int m = 1; m < 256; m++) c2[m] = perm_mask(cw4[m], orbit_reps[oi]);
        for (int i = 1; i < 256; i++)
            for (int j = 1; j < 256; j++)
                hit[cw4[i] & c2[j]] = 1;
        int w1=0, w2=0, w3=0, w4=0, tot=0;
        for (uint32_t z = 1; z < (1u << 21); z++) if (hit[z]) {
            tot++;
            int w = __builtin_popcount(z);
            if (w==1) w1++; else if (w==2) w2++; else if (w==3) w3++; else if (w==4) w4++;
        }
        cout << "  Orbit #" << oi << " (size=" << orbit_sizes[oi] << "): |S|=" << tot
             << " wt1=" << w1 << "/21 wt2=" << w2 << "/210 wt3=" << w3 << "/1330 wt4=" << w4 << "/5985\n";
    }
    cout << flush;

    // Now test ALL 3-mode (#4, orbit_rep, C3) for C3 in all_C2_pis!
    // Precompute W8 and min_cw for all_C2_pis? Wait: how many all_C2_pis? Let's print first and test fast!
    // Speedup: FIRST check W8(C2) x D4(C3) (only 12 weight-4 dual words of C3!!)!
    int total_3mode = 0, total_schur_surv = 0;
    vector<array<uint32_t, 12>> all_C3_d4(all_C2_pis.size());
    for (size_t cj = 0; cj < all_C2_pis.size(); cj++) {
        for (int k = 0; k < 12; k++) {
            uint32_t m = 0;
            for (int x : d4[k]) m |= (1u << all_C2_pis[cj][x]);
            all_C3_d4[cj][k] = m;
        }
    }

    for (size_t oi = 0; oi < orbit_reps.size(); oi++) {
        // Precompute cov4 of C2 = orbit_reps[oi](#4)!
        static uint8_t cov4_2[1 << 21];
        memset(cov4_2, 0, sizeof(cov4_2));
        vector<uint32_t> mc2;
        for (uint32_t u : min_cw) mc2.push_back(perm_mask(u, orbit_reps[oi]));
        for (uint32_t u : w8) {
            uint32_t pu = perm_mask(u, orbit_reps[oi]);
            int b[8], nb = 0;
            for (int i = 0; i < 21; i++) if ((pu >> i) & 1) b[nb++] = i;
            for (int i0 = 0; i0 < 8; i0++)
            for (int i1 = i0+1; i1 < 8; i1++)
            for (int i2 = i1+1; i2 < 8; i2++)
            for (int i3 = i2+1; i3 < 8; i3++)
                cov4_2[(1<<b[i0])|(1<<b[i1])|(1<<b[i2])|(1<<b[i3])] = 1;
        }
        // Also precompute S(#4, C2) for instant Schur-product dual check!
        static uint8_t inS[1 << 21];
        memset(inS, 0, sizeof(inS));
        array<uint32_t, 256> c2; c2[0] = 0;
        for (int m = 1; m < 256; m++) c2[m] = perm_mask(cw4[m], orbit_reps[oi]);
        for (int i = 1; i < 256; i++)
            for (int j = 1; j < 256; j++)
                inS[cw4[i] & c2[j]] = 1;

        int o_3m = 0, o_d4_schur = 0, o_full_schur = 0;
        for (size_t cj = 0; cj < all_C2_pis.size(); cj++) {
            // 1. Check W8(C2) x D4(C3) first!
            bool ok = true;
            for (int k = 0; k < 12; k++) if (cov4_2[all_C3_d4[cj][k]]) { ok = false; break; }
            if (!ok) continue;
            // 2. Full 2-mode check between C2 and C3
            uint32_t p3[246];
            for (size_t i = 0; i < min_cw.size(); i++) p3[i] = perm_mask(min_cw[i], all_C2_pis[cj]);
            for (size_t i = 0; i < min_cw.size() && ok; i++) {
                uint32_t u = mc2[i];
                for (size_t j = 0; j < min_cw.size(); j++)
                    if ((u & p3[j]) == 0) { ok = false; break; }
            }
            if (!ok) continue;
            o_3m++;
            // 3. Check if ANY weight-4 dual word of C3 is in S(#4, C2)!
            bool schur_dead = false;
            for (int k = 0; k < 12; k++) if (inS[all_C3_d4[cj][k]]) { schur_dead = true; break; }
            if (!schur_dead) {
                o_d4_schur++;
                // Full Schur check against G3!
                array<uint32_t, 8> G3;
                for (int r = 0; r < 8; r++) G3[r] = perm_mask(G4[r], all_C2_pis[cj]);
                for (int i = 1; i < 256 && !schur_dead; i++) {
                    for (int j = 1; j < 256; j++) {
                        uint32_t z = cw4[i] & c2[j];
                        bool in_d = true;
                        for (int r = 0; r < 8; r++) if (__builtin_parity(z & G3[r])) { in_d = false; break; }
                        if (in_d) { schur_dead = true; break; }
                    }
                }
                if (!schur_dead) o_full_schur++;
            }
        }
        total_3mode += o_3m;
        total_schur_surv += o_full_schur;
        cout << "  Orbit #" << oi << " 3-mode (#4,#4,#4): pairwise=" << o_3m
             << ", survive_D4_in_S=" << o_d4_schur << ", survive_FULL_Schur=" << o_full_schur << "\n" << flush;
    }
    cout << "TOTAL (#4, #4, #4) 3-mode triples (mod Aut): " << total_3mode
         << " | FULL SCHUR SURVIVORS: " << total_schur_surv << "\n";
    return 0;
}
