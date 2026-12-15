#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <set>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

// ============================================================================
// Self-Certifying Exhaustive Verifier for Target B:
//   Proves R_{Z/4Z}((Z/4Z)[y]/(y^5 - 2 f(y))) >= 12 (and R_Z >= 12) for
//   every Eisenstein / odd-constant-term deformation (and classifies all 32
//   mod-4 deformations f in F_2[y]/(y^5)!).
//
// Features:
//   1. Exact zero-float integer / F_2 / Z/4Z arithmetic only.
//   2. Strict 4-thread cap.
//   3. Extracts and INDEPENDENTLY VERIFIES an explicit Farkas dual tensor
//      certificate A in F_2^{5x5x5} (all 165 orthogonality checks + <A,RHS>=1)
//      for EVERY SINGLE rank-11 decomposition across:
//        (a) All 658 H_lift-orbits (15,434 bases) — for all 32 rings f in F_2[y]/(y^5)
//        (b) ALL 146,944 subspaces of S_11(T_5/F_2) with ZERO mod-4 symmetry
//            reduction (~3.5M rank-11 decompositions!) for (Z/4Z)[y]/(y^5 - 2)!
//   4. Saves orbit representatives to orbits_128_stab.txt and orbits_658_hlift.txt
//      for independent Python verification.
//   5. Also inspects the minimal Farkas witnesses A in Im(L)^perp!
// ============================================================================

static constexpr int NTHREADS = 4;

static inline int64_t elapsed_ms(chrono::steady_clock::time_point t0) {
    return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
}

static inline uint32_t outer_prod(uint8_t u, uint8_t v) {
    uint32_t m = 0;
    if (u & 1) m |= uint32_t(v);
    if (u & 2) m |= uint32_t(v) << 5;
    if (u & 4) m |= uint32_t(v) << 10;
    if (u & 8) m |= uint32_t(v) << 15;
    if (u & 16) m |= uint32_t(v) << 20;
    return m;
}

static inline uint32_t mul5(uint32_t a, uint32_t b) {
    uint8_t b0 = b & 31u, b1 = (b >> 5) & 31u, b2 = (b >> 10) & 31u,
            b3 = (b >> 15) & 31u, b4 = (b >> 20) & 31u;
    uint32_t out = 0;
    for (int i = 0; i < 5; i++) {
        uint8_t ar = (a >> (5 * i)) & 31u;
        uint8_t cr = 0;
        if (ar & 1) cr ^= b0;
        if (ar & 2) cr ^= b1;
        if (ar & 4) cr ^= b2;
        if (ar & 8) cr ^= b3;
        if (ar & 16) cr ^= b4;
        out |= uint32_t(cr) << (5 * i);
    }
    return out;
}

static inline uint32_t transpose5(uint32_t m) {
    uint32_t t = 0;
    for (int i = 0; i < 5; i++) {
        uint8_t row = (m >> (5 * i)) & 31u;
        for (int j = 0; j < 5; j++) if ((row >> j) & 1) t |= (1u << (5 * j + i));
    }
    return t;
}

static inline int mat_rank5(uint32_t m) {
    uint8_t rows[5] = {
        uint8_t(m & 31u), uint8_t((m >> 5) & 31u), uint8_t((m >> 10) & 31u),
        uint8_t((m >> 15) & 31u), uint8_t((m >> 20) & 31u)
    };
    int rk = 0;
    for (int c = 0; c < 5; c++) {
        int piv = -1;
        for (int r = rk; r < 5; r++) if ((rows[r] >> c) & 1) { piv = r; break; }
        if (piv == -1) continue;
        swap(rows[rk], rows[piv]);
        for (int r = rk + 1; r < 5; r++) if ((rows[r] >> c) & 1) rows[r] ^= rows[rk];
        rk++;
    }
    return rk;
}

static inline pair<uint8_t, uint8_t> rank4_kernels(uint32_t m) {
    auto get_rker = [](uint32_t mat) -> uint8_t {
        uint8_t rows[5];
        for (int i = 0; i < 5; i++) rows[i] = (mat >> (5 * i)) & 31u;
        int piv_col[5]; int rk = 0; uint8_t is_piv = 0;
        for (int c = 0; c < 5; c++) {
            int piv = -1;
            for (int r = rk; r < 5; r++) if ((rows[r] >> c) & 1) { piv = r; break; }
            if (piv == -1) continue;
            swap(rows[rk], rows[piv]);
            for (int r = 0; r < 5; r++) if (r != rk && ((rows[r] >> c) & 1)) rows[r] ^= rows[rk];
            piv_col[rk++] = c; is_piv |= (1u << c);
        }
        assert(rk == 4);
        int free_c = __builtin_ctz((~is_piv) & 31u);
        uint8_t v = (1u << free_c);
        for (int r = 0; r < 4; r++) if ((rows[r] >> free_c) & 1) v |= (1u << piv_col[r]);
        return v;
    };
    return {get_rker(transpose5(m)), get_rker(m)};
}

static inline uint32_t inv5(uint32_t m) {
    uint8_t L[5], R[5];
    for (int i = 0; i < 5; i++) { L[i] = (m >> (5 * i)) & 31u; R[i] = (1u << i); }
    for (int c = 0; c < 5; c++) {
        int piv = -1;
        for (int r = c; r < 5; r++) if ((L[r] >> c) & 1) { piv = r; break; }
        assert(piv != -1);
        swap(L[c], L[piv]); swap(R[c], R[piv]);
        for (int r = 0; r < 5; r++) if (r != c && ((L[r] >> c) & 1)) { L[r] ^= L[c]; R[r] ^= R[c]; }
    }
    uint32_t out = 0;
    for (int i = 0; i < 5; i++) out |= uint32_t(R[i]) << (5 * i);
    return out;
}

static inline uint8_t mat_vec5(uint32_t m, uint8_t x) {
    uint8_t out = 0;
    for (int i = 0; i < 5; i++) if (__builtin_parity(((m >> (5 * i)) & 31u) & x)) out |= (1u << i);
    return out;
}

static inline uint8_t apply_vec5(const array<uint8_t, 5> &Pcol, uint8_t u) {
    uint8_t res = 0;
    if (u & 1) res ^= Pcol[0];
    if (u & 2) res ^= Pcol[1];
    if (u & 4) res ^= Pcol[2];
    if (u & 8) res ^= Pcol[3];
    if (u & 16) res ^= Pcol[4];
    return res;
}

static inline uint32_t apply_mat5(const array<uint8_t, 5> &Pcol, const array<uint8_t, 5> &Qcol, uint32_t m) {
    uint32_t out = 0;
    for (int i = 0; i < 5; i++) {
        uint8_t r = (m >> (5 * i)) & 31u;
        if (r) out ^= outer_prod(Pcol[i], apply_vec5(Qcol, r));
    }
    return out;
}

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

using VecU32 = vector<uint32_t>;

static VecU32 rref(const VecU32 &gens) {
    VecU32 b; b.reserve(gens.size());
    for (uint32_t v : gens) {
        for (uint32_t x : b) { int px = 31 - __builtin_clz(x); if ((v >> px) & 1) v ^= x; }
        if (v) {
            int pv = 31 - __builtin_clz(v);
            for (uint32_t &x : b) if ((x >> pv) & 1) x ^= v;
            b.push_back(v);
            sort(b.begin(), b.end(), greater<uint32_t>());
        }
    }
    return b;
}

static bool has_rank1_basis_fast(const VecU32 &V_rref) {
    int dim = (int)V_rref.size();
    uint32_t piv_mask = 0; int piv[16];
    for (int i = 0; i < dim; i++) { piv[i] = 31 - __builtin_clz(V_rref[i]); piv_mask |= (1u << piv[i]); }
    uint32_t syn[25]; int codim = 0;
    for (int p = 0; p < 25; p++) syn[p] = (!((piv_mask >> p) & 1)) ? (1u << codim++) : 0;
    for (int i = 0; i < dim; i++) {
        uint32_t s = 0, rem = V_rref[i] ^ (1u << piv[i]);
        while (rem) { int q = __builtin_ctz(rem); rem &= rem - 1; s ^= syn[q]; }
        syn[piv[i]] = s;
    }
    uint32_t c_row[5][5];
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) c_row[i][j] = syn[5 * i + j];
    uint32_t r1_basis[16]; int r1_piv[16]; int r1_rk = 0; uint32_t cols[5];
    for (int u = 1; u < 32; u++) {
        for (int j = 0; j < 5; j++) cols[j] = 0;
        int uu = u;
        while (uu) { int i = __builtin_ctz(uu); uu &= uu - 1; for (int j = 0; j < 5; j++) cols[j] ^= c_row[i][j]; }
        uint32_t cb[5]; uint8_t comb[5]; int cpiv[5]; int crk = 0;
        uint8_t ker_basis[5]; int ker_dim = 0;
        for (int j = 0; j < 5; j++) {
            uint32_t vec = cols[j]; uint8_t c = (1u << j);
            for (int k = 0; k < crk; k++) if ((vec >> cpiv[k]) & 1) { vec ^= cb[k]; c ^= comb[k]; }
            if (vec) { cb[crk] = vec; comb[crk] = c; cpiv[crk] = 31 - __builtin_clz(vec); crk++; }
            else ker_basis[ker_dim++] = c;
        }
        for (int t = 0; t < ker_dim; t++) {
            uint32_t g = outer_prod(uint8_t(u), ker_basis[t]);
            for (int k = 0; k < r1_rk; k++) if ((g >> r1_piv[k]) & 1) g ^= r1_basis[k];
            if (g) {
                r1_basis[r1_rk] = g; r1_piv[r1_rk] = 31 - __builtin_clz(g); r1_rk++;
                if (r1_rk == dim) return true;
            }
        }
    }
    return false;
}

// Subspace for S_{5,5,d} / ((GL_5 x GL_5) x| <tr >)
struct Subspace {
    int dim = 0;
    array<uint32_t, 8> basis{};
    array<int, 8> piv{};
    array<uint32_t, 32> maskL{}, maskR{};
    uint32_t activeU = 0, activeV = 0;
    int rkU = 0, rkV = 0, n_r1 = 0;
    array<int, 6> rk_hist{};
    array<uint64_t, 32> sigU{}, sigV{};
    uint64_t inv_hash = 0;
};

static inline uint32_t reduce_vec(const Subspace &W, uint32_t v) {
    for (int i = 0; i < W.dim; i++) if ((v >> W.piv[i]) & 1) v ^= W.basis[i];
    return v;
}

static int vec_mask_rank5(uint32_t mask) {
    uint8_t b[5]; int rk = 0;
    for (int x = 1; x < 32; x++) {
        if (!((mask >> x) & 1)) continue;
        uint8_t v = uint8_t(x);
        for (int i = 0; i < rk; i++) { int p = 31 - __builtin_clz(b[i]); if ((v >> p) & 1) v ^= b[i]; }
        if (v) { b[rk++] = v; if (rk == 5) return 5; }
    }
    return rk;
}

static Subspace build_subspace(const VecU32 &gens) {
    Subspace W;
    auto b = rref(gens);
    W.dim = (int)b.size();
    for (int i = 0; i < W.dim; i++) { W.basis[i] = b[i]; W.piv[i] = 31 - __builtin_clz(b[i]); }
    uint32_t piv_mask = 0;
    for (int i = 0; i < W.dim; i++) piv_mask |= (1u << W.piv[i]);
    uint32_t syn[25]; int codim = 0;
    for (int p = 0; p < 25; p++) syn[p] = (!((piv_mask >> p) & 1)) ? (1u << codim++) : 0;
    for (int i = 0; i < W.dim; i++) {
        uint32_t s = 0, rem = W.basis[i] ^ (1u << W.piv[i]);
        while (rem) { int q = __builtin_ctz(rem); rem &= rem - 1; s ^= syn[q]; }
        syn[W.piv[i]] = s;
    }
    uint32_t row_syn[5][32];
    for (int i = 0; i < 5; i++) {
        row_syn[i][0] = 0;
        for (int v = 1; v < 32; v++) {
            int lsb = __builtin_ctz(v);
            row_syn[i][v] = row_syn[i][v ^ (1 << lsb)] ^ syn[5 * i + lsb];
        }
    }
    uint32_t u_syn[32]; W.n_r1 = 0;
    for (int u = 1; u < 32; u++) {
        int first = __builtin_ctz(u);
        for (int v = 0; v < 32; v++) u_syn[v] = row_syn[first][v];
        int rem = u ^ (1 << first);
        while (rem) { int i = __builtin_ctz(rem); rem &= rem - 1; for (int v = 1; v < 32; v++) u_syn[v] ^= row_syn[i][v]; }
        uint32_t mL = 0;
        for (int v = 1; v < 32; v++) if (u_syn[v] == 0) { mL |= (1u << v); W.maskR[v] |= (1u << u); W.n_r1++; }
        W.maskL[u] = mL; if (mL) W.activeU |= (1u << u);
    }
    for (int v = 1; v < 32; v++) if (W.maskR[v]) W.activeV |= (1u << v);
    W.rkU = vec_mask_rank5(W.activeU); W.rkV = vec_mask_rank5(W.activeV);

    int nmat = 1 << W.dim;
    uint32_t mats[256]; mats[0] = 0; W.rk_hist.fill(0); W.rk_hist[0] = 1;
    for (int mask = 1; mask < nmat; mask++) {
        int lsb = __builtin_ctz(mask);
        mats[mask] = mats[mask ^ (1 << lsb)] ^ W.basis[lsb];
        W.rk_hist[mat_rank5(mats[mask])]++;
    }

    array<uint64_t, 32> cU{}, cV{};
    for (int u = 1; u < 32; u++) cU[u] = splitmix64(1000ULL + __builtin_popcount(W.maskL[u]));
    for (int v = 1; v < 32; v++) cV[v] = splitmix64(1000ULL + __builtin_popcount(W.maskR[v]));
    for (int round = 0; round < 2; round++) {
        array<uint64_t, 32> nU{}, nV{};
        for (int u = 1; u < 32; u++) {
            uint64_t acc_bip = 0, acc_xor = 0;
            uint32_t m = W.maskL[u];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; acc_bip += splitmix64(cV[v] ^ 0x123456789abcdef0ULL); }
            uint32_t au = W.activeU;
            while (au) {
                int u2 = __builtin_ctz(au); au &= au - 1;
                if (u2 == u) continue;
                acc_xor += splitmix64(cU[u2] ^ (cU[u ^ u2] * 0x9e3779b97f4a7c15ULL) ^
                                      (uint64_t(__builtin_popcount(W.maskL[u] & W.maskL[u2])) << 32));
            }
            nU[u] = splitmix64(cU[u] ^ (acc_bip * 0x517cc1b727220a95ULL) ^ (acc_xor * 0x94d049bb133111ebULL));
        }
        for (int v = 1; v < 32; v++) {
            uint64_t acc_bip = 0, acc_xor = 0;
            uint32_t m = W.maskR[v];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; acc_bip += splitmix64(cU[u] ^ 0x123456789abcdef0ULL); }
            uint32_t av = W.activeV;
            while (av) {
                int v2 = __builtin_ctz(av); av &= av - 1;
                if (v2 == v) continue;
                acc_xor += splitmix64(cV[v2] ^ (cV[v ^ v2] * 0x9e3779b97f4a7c15ULL) ^
                                      (uint64_t(__builtin_popcount(W.maskR[v] & W.maskR[v2])) << 32));
            }
            nV[v] = splitmix64(cV[v] ^ (acc_bip * 0x517cc1b727220a95ULL) ^ (acc_xor * 0x94d049bb133111ebULL));
        }
        cU = nU; cV = nV;
    }
    W.sigU = cU; W.sigV = cV;

    uint64_t hU = 0, hV = 0;
    for (int u = 1; u < 32; u++) hU += splitmix64(cU[u]);
    for (int v = 1; v < 32; v++) hV += splitmix64(cV[v]);
    uint64_t h = splitmix64(W.dim);
    for (int r = 0; r <= 5; r++) h = splitmix64(h ^ (uint64_t(W.rk_hist[r]) + 31ULL * r));
    h = splitmix64(h ^ uint64_t(W.n_r1));
    uint64_t a = splitmix64(hU ^ uint64_t(W.rkU));
    uint64_t b_h = splitmix64(hV ^ uint64_t(W.rkV));
    h = splitmix64(h ^ (a + b_h) ^ (a ^ b_h));
    h = splitmix64(h ^ (min(a, b_h) * 0x9e3779b97f4a7c15ULL + max(a, b_h)));
    W.inv_hash = h;
    return W;
}

static bool is_iso_direct(const Subspace &W1, const Subspace &W2) {
    if (W1.dim != W2.dim || W1.n_r1 != W2.n_r1 || W1.rkU != W2.rkU || W1.rkV != W2.rkV) return false;
    if (W1.rk_hist != W2.rk_hist) return false;
    auto pick_basis = [&](uint32_t active1, const array<uint64_t, 32> &s1,
                          uint32_t active2, const array<uint64_t, 32> &s2,
                          int rk, vector<uint8_t> &b1, vector<vector<uint8_t>> &cands) -> bool {
        unordered_map<uint64_t, vector<uint8_t>> by_sig2;
        for (int x = 1; x < 32; x++) if ((active2 >> x) & 1) by_sig2[s2[x]].push_back(uint8_t(x));
        vector<pair<int, uint8_t>> order;
        for (int x = 1; x < 32; x++) {
            if ((active1 >> x) & 1) {
                auto it = by_sig2.find(s1[x]);
                if (it == by_sig2.end()) return false;
                order.push_back({(int)it->second.size(), uint8_t(x)});
            }
        }
        sort(order.begin(), order.end());
        uint8_t rb[5]; int cur = 0;
        for (const auto &pr : order) {
            uint8_t x = pr.second, v = x;
            for (int i = 0; i < cur; i++) { int p = 31 - __builtin_clz(rb[i]); if ((v >> p) & 1) v ^= rb[i]; }
            if (v) { rb[cur++] = v; b1.push_back(x); cands.push_back(by_sig2[s1[x]]); if (cur == rk) break; }
        }
        return cur == rk;
    };
    vector<uint8_t> bU, bV; vector<vector<uint8_t>> candU, candV;
    if (!pick_basis(W1.activeU, W1.sigU, W2.activeU, W2.sigU, W1.rkU, bU, candU)) return false;
    if (!pick_basis(W1.activeV, W1.sigV, W2.activeV, W2.sigV, W1.rkV, bV, candV)) return false;
    uint64_t prodU = 1, prodV = 1;
    for (const auto &c : candU) prodU *= max<uint64_t>(1, c.size());
    for (const auto &c : candV) prodV *= max<uint64_t>(1, c.size());

    auto search_order = [&](const vector<uint8_t> &bA, const vector<vector<uint8_t>> &cA,
                            const array<uint32_t, 32> &mA1, const array<uint32_t, 32> &mA2,
                            const array<uint64_t, 32> &sA1, const array<uint64_t, 32> &sA2,
                            const vector<uint8_t> &bB, const vector<vector<uint8_t>> &cB,
                            const array<uint32_t, 32> &mB1, const array<uint32_t, 32> &mB2,
                            const array<uint64_t, 32> &sB1, const array<uint64_t, 32> &sB2) -> bool {
        int rkA = (int)bA.size(), rkB = (int)bB.size(), nA = 1 << rkA, nB = 1 << rkB;
        uint8_t srcA[32]{}, mapA[32]{}, srcB[32]{}, mapB[32]{};
        for (int m = 1; m < nA; m++) { int l = __builtin_ctz(m); srcA[m] = srcA[m ^ (1 << l)] ^ bA[l]; }
        for (int m = 1; m < nB; m++) { int l = __builtin_ctz(m); srcB[m] = srcB[m ^ (1 << l)] ^ bB[l]; }
        array<uint8_t, 32> fullMapA{};
        auto dfsB = [&](auto &selfB, int depth, uint32_t usedB) -> bool {
            if (depth == rkB) return true;
            int half = 1 << depth;
            for (uint8_t y : cB[depth]) {
                if ((usedB >> y) & 1) continue;
                bool ok = true; uint32_t nu = usedB;
                for (int m = 0; m < half; m++) {
                    uint8_t x1 = srcB[m] ^ bB[depth], x2 = mapB[m] ^ y;
                    mapB[m | half] = x2; nu |= (1u << x2);
                    if (sB1[x1] != sB2[x2]) { ok = false; break; }
                    uint32_t adj1 = mB1[x1], adj2 = mB2[x2];
                    if (__builtin_popcount(adj1) != __builtin_popcount(adj2)) { ok = false; break; }
                    uint32_t mapped = 0;
                    while (adj1) { int a1 = __builtin_ctz(adj1); adj1 &= adj1 - 1; mapped |= (1u << fullMapA[a1]); }
                    if (mapped != adj2) { ok = false; break; }
                }
                if (ok && selfB(selfB, depth + 1, nu)) return true;
            }
            return false;
        };
        auto dfsA = [&](auto &selfA, int depth, uint32_t usedA) -> bool {
            if (depth == rkA) {
                fullMapA.fill(0);
                for (int m = 1; m < nA; m++) fullMapA[srcA[m]] = mapA[m];
                return dfsB(dfsB, 0, 1u);
            }
            int half = 1 << depth;
            for (uint8_t y : cA[depth]) {
                if ((usedA >> y) & 1) continue;
                bool ok = true; uint32_t nu = usedA;
                for (int m = 0; m < half; m++) {
                    uint8_t x1 = srcA[m] ^ bA[depth], x2 = mapA[m] ^ y;
                    mapA[m | half] = x2; nu |= (1u << x2);
                    if (sA1[x1] != sA2[x2]) { ok = false; break; }
                    if (__builtin_popcount(mA1[x1]) != __builtin_popcount(mA2[x2])) { ok = false; break; }
                }
                if (!ok) continue;
                for (int m1 = half; m1 < 2 * half && ok; m1++) {
                    uint32_t a1 = mA1[srcA[m1]], a2 = mA2[mapA[m1]];
                    if (!a1) continue;
                    for (int m0 = 1; m0 < half; m0++)
                        if (__builtin_popcount(a1 & mA1[srcA[m0]]) != __builtin_popcount(a2 & mA2[mapA[m0]])) { ok = false; break; }
                }
                if (ok && selfA(selfA, depth + 1, nu)) return true;
            }
            return false;
        };
        return dfsA(dfsA, 0, 1u);
    };
    if (prodU <= prodV)
        return search_order(bU, candU, W1.maskL, W2.maskL, W1.sigU, W2.sigU,
                            bV, candV, W1.maskR, W2.maskR, W1.sigV, W2.sigV);
    else
        return search_order(bV, candV, W1.maskR, W2.maskR, W1.sigV, W2.sigV,
                            bU, candU, W1.maskL, W2.maskL, W1.sigU, W2.sigU);
}

static Subspace transpose_subspace(const Subspace &W) {
    VecU32 gens(W.dim);
    for (int i = 0; i < W.dim; i++) gens[i] = transpose5(W.basis[i]);
    return build_subspace(gens);
}

static bool is_iso_tr(const Subspace &W1, const Subspace &W2) {
    if (W1.inv_hash != W2.inv_hash) return false;
    if (is_iso_direct(W1, W2)) return true;
    Subspace W1t = transpose_subspace(W1);
    return is_iso_direct(W1t, W2);
}

struct Autom { array<uint8_t, 5> Pcol, Qcol; bool tr; };

static vector<Autom> find_some_automs(const Subspace &W, int max_automs = 128) {
    vector<Autom> res;
    auto complete_basis = [&](const vector<uint8_t> &b, vector<uint8_t> &full_src) {
        full_src = b; uint8_t rb[5]; int cur = 0;
        for (uint8_t x : b) {
            uint8_t v = x;
            for (int i = 0; i < cur; i++) { int p = 31 - __builtin_clz(rb[i]); if ((v >> p) & 1) v ^= rb[i]; }
            rb[cur++] = v;
        }
        for (int e = 0; e < 5 && cur < 5; e++) {
            uint8_t x = (1u << e), v = x;
            for (int i = 0; i < cur; i++) { int p = 31 - __builtin_clz(rb[i]); if ((v >> p) & 1) v ^= rb[i]; }
            if (v) { rb[cur++] = v; full_src.push_back(x); }
        }
    };
    auto build_col_mat = [&](const vector<uint8_t> &src, const vector<uint8_t> &dst) -> array<uint8_t, 5> {
        array<uint8_t, 5> S{}, D{};
        for (int i = 0; i < 5; i++) { S[i] = src[i]; D[i] = dst[i]; }
        for (int col = 0; col < 5; col++) {
            int piv = -1;
            for (int r = col; r < 5; r++) if ((S[r] >> col) & 1) { piv = r; break; }
            assert(piv != -1);
            swap(S[col], S[piv]); swap(D[col], D[piv]);
            for (int r = 0; r < 5; r++) if (r != col && ((S[r] >> col) & 1)) { S[r] ^= S[col]; D[r] ^= D[col]; }
        }
        return D;
    };
    auto collect = [&](const Subspace &W1, const Subspace &W2, bool tr_flag) {
        if (W1.rkU != W2.rkU || W1.rkV != W2.rkV) return;
        auto pick_b = [&](uint32_t active1, const array<uint64_t, 32> &s1,
                          uint32_t active2, const array<uint64_t, 32> &s2,
                          int rk, vector<uint8_t> &b1, vector<vector<uint8_t>> &cands) -> bool {
            unordered_map<uint64_t, vector<uint8_t>> by_sig2;
            for (int x = 1; x < 32; x++) if ((active2 >> x) & 1) by_sig2[s2[x]].push_back(uint8_t(x));
            vector<pair<int, uint8_t>> order;
            for (int x = 1; x < 32; x++) {
                if ((active1 >> x) & 1) {
                    auto it = by_sig2.find(s1[x]);
                    if (it == by_sig2.end()) return false;
                    order.push_back({(int)it->second.size(), uint8_t(x)});
                }
            }
            sort(order.begin(), order.end());
            uint8_t rb[5]; int cur = 0;
            for (const auto &pr : order) {
                uint8_t x = pr.second, v = x;
                for (int i = 0; i < cur; i++) { int p = 31 - __builtin_clz(rb[i]); if ((v >> p) & 1) v ^= rb[i]; }
                if (v) { rb[cur++] = v; b1.push_back(x); cands.push_back(by_sig2[s1[x]]); if (cur == rk) break; }
            }
            return cur == rk;
        };
        vector<uint8_t> bU, bV; vector<vector<uint8_t>> candU, candV;
        if (!pick_b(W1.activeU, W1.sigU, W2.activeU, W2.sigU, W1.rkU, bU, candU)) return;
        if (!pick_b(W1.activeV, W1.sigV, W2.activeV, W2.sigV, W1.rkV, bV, candV)) return;
        vector<uint8_t> fullU, fullV;
        complete_basis(bU, fullU); complete_basis(bV, fullV);
        int rkU = W1.rkU, rkV = W1.rkV, nU = 1 << rkU, nV = 1 << rkV;
        uint8_t srcU[32]{}, mapU[32]{}, srcV[32]{}, mapV[32]{};
        for (int m = 1; m < nU; m++) { int l = __builtin_ctz(m); srcU[m] = srcU[m ^ (1 << l)] ^ bU[l]; }
        for (int m = 1; m < nV; m++) { int l = __builtin_ctz(m); srcV[m] = srcV[m ^ (1 << l)] ^ bV[l]; }
        array<uint8_t, 32> fullMapU{}; vector<uint8_t> dstU(rkU), dstV(rkV);
        auto dfsV = [&](auto &selfV, int depth, uint32_t usedV) -> void {
            if ((int)res.size() >= max_automs) return;
            if (depth == rkV) {
                vector<uint8_t> fdU, fdV;
                complete_basis(dstU, fdU); complete_basis(dstV, fdV);
                Autom aut{build_col_mat(fullU, fdU), build_col_mat(fullV, fdV), tr_flag};
                for (int k = 0; k < W.dim; k++) {
                    uint32_t img = aut.tr ? transpose5(W.basis[k]) : W.basis[k];
                    assert(reduce_vec(W, apply_mat5(aut.Pcol, aut.Qcol, img)) == 0);
                }
                res.push_back(aut);
                return;
            }
            int half = 1 << depth;
            for (uint8_t y : candV[depth]) {
                if ((int)res.size() >= max_automs) return;
                if ((usedV >> y) & 1) continue;
                bool ok = true; uint32_t nu = usedV;
                for (int m = 0; m < half; m++) {
                    uint8_t x1 = srcV[m] ^ bV[depth], x2 = mapV[m] ^ y;
                    mapV[m | half] = x2; nu |= (1u << x2);
                    if (W1.sigV[x1] != W2.sigV[x2]) { ok = false; break; }
                    uint32_t adj1 = W1.maskR[x1], adj2 = W2.maskR[x2];
                    if (__builtin_popcount(adj1) != __builtin_popcount(adj2)) { ok = false; break; }
                    uint32_t mapped = 0;
                    while (adj1) { int a1 = __builtin_ctz(adj1); adj1 &= adj1 - 1; mapped |= (1u << fullMapU[a1]); }
                    if (mapped != adj2) { ok = false; break; }
                }
                if (ok) { dstV[depth] = y; selfV(selfV, depth + 1, nu); }
            }
        };
        auto dfsU = [&](auto &selfU, int depth, uint32_t usedU) -> void {
            if ((int)res.size() >= max_automs) return;
            if (depth == rkU) {
                fullMapU.fill(0);
                for (int m = 1; m < nU; m++) fullMapU[srcU[m]] = mapU[m];
                dfsV(dfsV, 0, 1u);
                return;
            }
            int half = 1 << depth;
            for (uint8_t y : candU[depth]) {
                if ((int)res.size() >= max_automs) return;
                if ((usedU >> y) & 1) continue;
                bool ok = true; uint32_t nu = usedU;
                for (int m = 0; m < half; m++) {
                    uint8_t x1 = srcU[m] ^ bU[depth], x2 = mapU[m] ^ y;
                    mapU[m | half] = x2; nu |= (1u << x2);
                    if (W1.sigU[x1] != W2.sigU[x2]) { ok = false; break; }
                    if (__builtin_popcount(W1.maskL[x1]) != __builtin_popcount(W2.maskL[x2])) { ok = false; break; }
                }
                if (!ok) continue;
                for (int m1 = half; m1 < 2 * half && ok; m1++) {
                    uint32_t a1 = W1.maskL[srcU[m1]], a2 = W2.maskL[mapU[m1]];
                    if (!a1) continue;
                    for (int m0 = 1; m0 < half; m0++)
                        if (__builtin_popcount(a1 & W1.maskL[srcU[m0]]) != __builtin_popcount(a2 & W2.maskL[mapU[m0]])) { ok = false; break; }
                }
                if (ok) { dstU[depth] = y; selfU(selfU, depth + 1, nu); }
            }
        };
        dfsU(dfsU, 0, 1u);
    };
    collect(W, W, false);
    if ((int)res.size() < max_automs) {
        Subspace Wt = transpose_subspace(W);
        collect(Wt, W, true);
    }
    return res;
}

// ============================================================================
// Self-Certifying Farkas Dual Basis Computation for Im(L)^perp
//
// Given (U, V, W) in F_2^{5x11}:
//   Compute a basis of Im(L)^perp inside F_2^{125} by row-reducing the 125 x 165
//   matrix L while tracking row operations in a 125 x 125 identity matrix!
//   Every zero row of RREF(L) gives an EXPLICIT dual vector A in F_2^{125}
//   satisfying A * L = 0!
//   We INDEPENDENTLY VERIFY A * L = 0 directly on (U, V, W) without trusting RREF!
//   Then for ANY deformation f_mask in 0..31 (representing y^5 = 2 * sum_{r} f_r y^r mod 4):
//   A lift exists IFF <A, RHS(f)> == 0 for ALL A in basis(Im(L)^perp)!
//   Whenever non-liftable, the FIRST A with <A, RHS(f)> == 1 is an EXPLICIT,
//   INDEPENDENTLY VERIFIED Farkas proof of non-liftability!
// ============================================================================
struct TangentDual {
    int im_dim;
    int codim;
    vector<array<uint64_t, 2>> dual_basis; // each A in F_2^{125} stored in 2 uint64_t (bits 0..124)
    array<uint64_t, 2> carry_S{};          // bit eq = (floor(S[eq]/2) & 1)
};

// Precompute the 5 basis carry tensors Delta_r (r=0..4) for y^5 = 2 y^r mod 4:
// In (Z/4Z)[y]/(y^5 - 2 f(y)), for i + j >= 5:
//   y^i * y^j = y^{i+j-5} * 2 f(y) = 2 * sum_{r=0}^4 f_r y^{(i+j-5)+r} mod 4!
// Since 2 * y^5 = 4 = 0 mod 4, terms with (i+j-5) + r >= 5 vanish mod 4!
// So Delta_r has 1 at (i, j, m) iff i + j >= 5 and (i + j - 5) + r == m (equivalently i + j == m + 5 - r and i + j >= 5)!
static array<array<uint64_t, 2>, 5> build_delta_basis() {
    array<array<uint64_t, 2>, 5> D{};
    for (int r = 0; r < 5; r++) {
        for (int i = 0; i < 5; i++) {
            for (int j = 0; j < 5; j++) {
                if (i + j >= 5) {
                    int m = (i + j - 5) + r;
                    if (m < 5) {
                        int eq = (i * 5 + j) * 5 + m;
                        D[r][eq >> 6] |= (1ULL << (eq & 63));
                    }
                }
            }
        }
    }
    return D;
}

static inline int dot125(const array<uint64_t, 2> &a, const array<uint64_t, 2> &b) {
    return (__builtin_parityll(a[0] & b[0]) ^ __builtin_parityll(a[1] & b[1]));
}

static inline int popcount125(const array<uint64_t, 2> &a) {
    return __builtin_popcountll(a[0]) + __builtin_popcountll(a[1]);
}

// Independently verify A is strictly orthogonal to ALL 165 columns of L(U, V, W)!
static bool verify_dual_orthogonal(
    const array<uint64_t, 2> &A,
    const array<uint8_t, 11> &Ucols,
    const array<uint8_t, 11> &Vcols,
    const array<uint8_t, 11> &Wcols
) {
    // Unpack A[i][j][m] into 25 uint8_t masks (m in bits 0..4)
    uint8_t Am[5][5]{};
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++)
            for (int m = 0; m < 5; m++) {
                int eq = (i * 5 + j) * 5 + m;
                if ((A[eq >> 6] >> (eq & 63)) & 1ULL) Am[i][j] |= (1u << m);
            }
    for (int k = 0; k < 11; k++) {
        uint8_t uk = Ucols[k], vk = Vcols[k], wk = Wcols[k];
        // 1) For each i: sum_{j,m} A[i,j,m] v_{j,k} w_{m,k} == 0
        for (int i = 0; i < 5; i++) {
            int acc = 0;
            for (int j = 0; j < 5; j++) if ((vk >> j) & 1) acc ^= __builtin_parity(Am[i][j] & wk);
            if (acc) return false;
        }
        // 2) For each j: sum_{i,m} A[i,j,m] u_{i,k} w_{m,k} == 0
        for (int j = 0; j < 5; j++) {
            int acc = 0;
            for (int i = 0; i < 5; i++) if ((uk >> i) & 1) acc ^= __builtin_parity(Am[i][j] & wk);
            if (acc) return false;
        }
        // 3) For each m: sum_{i,j} A[i,j,m] u_{i,k} v_{j,k} == 0
        uint8_t sum_m = 0;
        for (int i = 0; i < 5; i++)
            if ((uk >> i) & 1)
                for (int j = 0; j < 5; j++)
                    if ((vk >> j) & 1) sum_m ^= Am[i][j];
        if (sum_m != 0) return false;
    }
    return true;
}

static TangentDual compute_tangent_dual(
    const array<uint8_t, 11> &Ucols,
    const array<uint8_t, 11> &Vcols,
    const array<uint8_t, 11> &Wcols,
    bool verify_all_dual_vecs
) {
    constexpr int NEQ = 125;
    constexpr int NVARS = 165;
    array<array<uint64_t, 3>, NEQ> L{};
    array<array<uint64_t, 2>, NEQ> T_op{};
    TangentDual res;

    for (int eq = 0; eq < NEQ; eq++) T_op[eq][eq >> 6] = (1ULL << (eq & 63));

    for (int i = 0; i < 5; i++) {
        for (int j = 0; j < 5; j++) {
            for (int m = 0; m < 5; m++) {
                int eq = (i * 5 + j) * 5 + m;
                int sum = 0;
                for (int k = 0; k < 11; k++) {
                    int ui = (Ucols[k] >> i) & 1;
                    int vj = (Vcols[k] >> j) & 1;
                    int wm = (Wcols[k] >> m) & 1;
                    if (ui & vj & wm) sum++;
                    if (vj & wm) { int c = k * 5 + i; L[eq][c >> 6] ^= (1ULL << (c & 63)); }
                    if (ui & wm) { int c = 55 + k * 5 + j; L[eq][c >> 6] ^= (1ULL << (c & 63)); }
                    if (ui & vj) { int c = 110 + k * 5 + m; L[eq][c >> 6] ^= (1ULL << (c & 63)); }
                }
                assert((sum & 1) == ((i + j == m) ? 1 : 0));
                if ((sum >> 1) & 1) res.carry_S[eq >> 6] |= (1ULL << (eq & 63));
            }
        }
    }

    int row = 0;
    for (int col = 0; col < NVARS && row < NEQ; col++) {
        int w = col >> 6; uint64_t mask = 1ULL << (col & 63);
        int piv = -1;
        for (int rr = row; rr < NEQ; rr++) if (L[rr][w] & mask) { piv = rr; break; }
        if (piv == -1) continue;
        swap(L[row], L[piv]);
        swap(T_op[row], T_op[piv]);
        for (int rr = row + 1; rr < NEQ; rr++) {
            if (L[rr][w] & mask) {
                L[rr][0] ^= L[row][0]; L[rr][1] ^= L[row][1]; L[rr][2] ^= L[row][2];
                T_op[rr][0] ^= T_op[row][0]; T_op[rr][1] ^= T_op[row][1];
            }
        }
        row++;
    }

    res.im_dim = row;
    res.codim = NEQ - row;
    res.dual_basis.reserve(res.codim);
    for (int rr = row; rr < NEQ; rr++) {
        assert(L[rr][0] == 0 && L[rr][1] == 0 && L[rr][2] == 0);
        if (verify_all_dual_vecs) {
            assert(verify_dual_orthogonal(T_op[rr], Ucols, Vcols, Wcols));
        }
        res.dual_basis.push_back(T_op[rr]);
    }
    return res;
}

// ============================================================================
// Group Actions & Sub11Key
// ============================================================================
struct StabElem { uint32_t P, Q; bool tr_J; };

static array<uint32_t, 5> T_toep_basis() {
    array<uint32_t, 5> B{};
    for (int k = 0; k < 5; k++) {
        uint32_t m = 0;
        for (int i = 0; i + k < 5; i++) m |= (1u << (5 * i + (i + k)));
        B[k] = m;
    }
    return B;
}

static array<uint32_t, 5> T_std_basis() {
    array<uint32_t, 5> B{};
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++)
            if (i + j < 5) B[i + j] |= (1u << (5 * i + j));
    return B;
}

static uint32_t make_J5() {
    uint32_t J = 0;
    for (int i = 0; i < 5; i++) J |= (1u << (5 * i + (4 - i)));
    return J;
}

static vector<StabElem> build_stab_toep(bool with_tr) {
    auto T = T_toep_basis();
    unordered_set<uint32_t> Tspan;
    for (int mask = 0; mask < 32; mask++) {
        uint32_t v = 0;
        for (int k = 0; k < 5; k++) if ((mask >> k) & 1) v ^= T[k];
        Tspan.insert(v);
    }
    vector<uint32_t> upper;
    for (int mask = 0; mask < 1024; mask++) {
        uint32_t U = 0; int b = 0;
        for (int i = 0; i < 5; i++) {
            U |= (1u << (5 * i + i));
            for (int j = i + 1; j < 5; j++) if ((mask >> b++) & 1) U |= (1u << (5 * i + j));
        }
        upper.push_back(U);
    }
    vector<StabElem> res;
    for (uint32_t P : upper) {
        for (uint32_t Q : upper) {
            bool ok = true;
            for (int k = 0; k < 5; k++) if (!Tspan.count(mul5(mul5(P, T[k]), Q))) { ok = false; break; }
            if (!ok) continue;
            res.push_back({P, Q, false});
            if (with_tr) res.push_back({P, Q, true});
        }
    }
    return res;
}

static vector<StabElem> build_H_lift_toep(bool with_tr) {
    auto T = T_toep_basis();
    vector<uint32_t> units_toep;
    for (int mask = 0; mask < 16; mask++) {
        uint32_t U = T[0];
        for (int k = 1; k < 5; k++) if ((mask >> (k - 1)) & 1) U ^= T[k];
        units_toep.push_back(U);
    }
    vector<StabElem> H;
    for (uint32_t P : units_toep) {
        for (uint32_t Q : units_toep) {
            H.push_back({P, Q, false});
            if (with_tr) H.push_back({P, Q, true});
        }
    }
    return H;
}

struct Sub11Key {
    array<uint32_t, 11> b{};
    bool operator==(const Sub11Key &o) const { return b == o.b; }
    bool operator<(const Sub11Key &o) const { return b < o.b; }
};

struct Sub11Hash {
    size_t operator()(const Sub11Key &k) const {
        uint64_t h = 0x123456789abcdef0ULL;
        for (int i = 0; i < 11; i++) h = splitmix64(h ^ k.b[i]);
        return (size_t)h;
    }
};

static inline Sub11Key rref11_key(const VecU32 &gens) {
    auto b = rref(gens);
    assert(b.size() == 11);
    Sub11Key k;
    for (int i = 0; i < 11; i++) k.b[i] = b[i];
    return k;
}

static inline Sub11Key act_sub11(const StabElem &g, const Sub11Key &V, uint32_t J) {
    VecU32 out(11);
    for (int i = 0; i < 11; i++) {
        uint32_t m = g.tr_J ? mul5(mul5(J, transpose5(V.b[i])), J) : V.b[i];
        out[i] = mul5(mul5(g.P, m), g.Q);
    }
    return rref11_key(out);
}

int main(int argc, char **argv) {
    string out_dir = (argc > 1) ? string(argv[1]) : string(".");
    auto T_start = chrono::steady_clock::now();
    cout << "=== Quintic Eisenstein Self-Certifying Exhaustive Verifier ===\n" << flush;

    // 1. Enumerate S_{5,5,d} / G_{5,5} for d = 1..7 and d = 8 (rk5)
    vector<uint32_t> G; vector<uint8_t> G_u, G_v;
    for (int u = 1; u < 32; u++)
        for (int v = 1; v < 32; v++) {
            G.push_back(outer_prod(uint8_t(u), uint8_t(v)));
            G_u.push_back(uint8_t(u));
            G_v.push_back(uint8_t(v));
        }

    vector<Subspace> cur;
    cur.push_back(build_subspace({outer_prod(1, 1)}));
    for (int d = 2; d <= 7; d++) {
        constexpr int NSHARDS = 64;
        array<unordered_map<uint64_t, vector<Subspace>>, NSHARDS> shards;
        array<mutex, NSHARDS> mtx;
        atomic<size_t> next_idx{0};
        auto worker = [&]() {
            while (true) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= cur.size()) break;
                const auto &W = cur[idx];
                auto auts = find_some_automs(W, 128);
                vector<uint32_t> red, orig; unordered_set<uint32_t> seen;
                for (uint32_t g : G) { uint32_t r = reduce_vec(W, g); if (r && seen.insert(r).second) { red.push_back(r); orig.push_back(g); } }
                unordered_set<uint32_t> vis;
                for (size_t i = 0; i < red.size(); i++) {
                    if (vis.count(red[i])) continue;
                    uint32_t g = orig[i];
                    for (const auto &a : auts) {
                        uint32_t img = a.tr ? transpose5(g) : g;
                        uint32_t r2 = reduce_vec(W, apply_mat5(a.Pcol, a.Qcol, img));
                        if (r2) vis.insert(r2);
                    }
                    VecU32 gens(W.dim + 1);
                    for (int k = 0; k < W.dim; k++) gens[k] = W.basis[k];
                    gens[W.dim] = g;
                    Subspace W2 = build_subspace(gens);
                    int sh = int(W2.inv_hash & (NSHARDS - 1));
                    lock_guard<mutex> lk(mtx[sh]);
                    auto &bkt = shards[sh][W2.inv_hash];
                    bool dup = false;
                    for (const auto &ex : bkt) if (is_iso_tr(ex, W2)) { dup = true; break; }
                    if (!dup) bkt.push_back(std::move(W2));
                }
            }
        };
        vector<thread> ths; for (int t = 0; t < NTHREADS; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
        vector<Subspace> nxt;
        for (int sh = 0; sh < NSHARDS; sh++) for (auto &kv : shards[sh]) for (auto &w : kv.second) nxt.push_back(std::move(w));
        cur = std::move(nxt);
    }
    assert(cur.size() == 4825);
    cout << "[1] S_{5,5,7}/G = " << cur.size() << " (" << elapsed_ms(T_start) << " ms)\n" << flush;

    // 1b. From-scratch proof that S_10(T_5/F_2) = empty => R_{F_2}(T_5) >= 11
    auto T_toep = T_toep_basis();
    uint32_t Nmat = T_toep[1];
    uint32_t diag_mask = 0;
    for (int i = 0; i < 5; i++) diag_mask |= (1u << (5 * i + i));
    {
        auto t1b = chrono::steady_clock::now();
        uint64_t nilp10 = 0, sols10 = 0;
        for (const auto &W : cur) {
            if (W.rk_hist[5] == 0 || W.rk_hist[4] == 0) continue;
            uint32_t mats[128]; mats[0] = 0;
            vector<int> inv_m, rk4_m;
            for (int mask = 1; mask < 128; mask++) {
                int l = __builtin_ctz(mask);
                mats[mask] = mats[mask ^ (1 << l)] ^ W.basis[l];
                int rk = mat_rank5(mats[mask]);
                if (rk == 5) inv_m.push_back(mask);
                else if (rk == 4) rk4_m.push_back(mask);
            }
            uint32_t B1[7], W1[128];
            for (int im : inv_m) {
                uint32_t pinv = inv5(mats[im]);
                for (int k = 0; k < 7; k++) B1[k] = mul5(pinv, W.basis[k]);
                W1[0] = 0;
                for (int mask = 1; mask < 128; mask++) { int l = __builtin_ctz(mask); W1[mask] = W1[mask ^ (1 << l)] ^ B1[l]; }
                for (int nm : rk4_m) {
                    uint32_t A = W1[nm];
                    if (__builtin_parity(A & diag_mask)) continue;
                    uint32_t A2 = mul5(A, A), A4 = mul5(A2, A2);
                    if (A4 == 0 || mul5(A4, A) != 0) continue;
                    nilp10++;
                    uint8_t cols[5];
                    for (int e = 0; e < 5; e++) {
                        uint8_t v = (1u << e);
                        if (mat_vec5(A4, v) != 0) {
                            cols[4] = v;
                            for (int c = 3; c >= 0; c--) cols[c] = mat_vec5(A, cols[c + 1]);
                            break;
                        }
                    }
                    uint32_t P = 0;
                    for (int c = 0; c < 5; c++) for (int r = 0; r < 5; r++) if ((cols[c] >> r) & 1) P |= (1u << (5 * r + c));
                    uint32_t Pinv = inv5(P);
                    assert(mul5(mul5(Pinv, A), P) == Nmat);
                    VecU32 gens; gens.reserve(12);
                    for (int k = 0; k < 5; k++) gens.push_back(T_toep[k]);
                    for (int k = 0; k < 7; k++) gens.push_back(mul5(mul5(Pinv, B1[k]), P));
                    auto V = rref(gens);
                    if ((int)V.size() <= 10 && has_rank1_basis_fast(V)) sols10++;
                }
            }
        }
        assert(sols10 == 0);
        cout << "[1b] S_10(T_5/F_2) = 0 (nilp_pairs=" << nilp10 << ", time=" << elapsed_ms(t1b) << " ms) => R_{F_2}(T_5) >= 11\n" << flush;
    }

    // 1c. Explicitly verify ONLY identity algebra automorphism of F_2[y]/(y^5) lifts to (Z/4Z)[y]/(y^5 - 2)
    {
        auto mul_A4 = [](const array<int, 5> &x, const array<int, 5> &y) {
            array<int, 5> z{};
            for (int i = 0; i < 5; i++)
                for (int j = 0; j < 5; j++) {
                    int idx = i + j, val = x[i] * y[j];
                    if (idx < 5) z[idx] = (z[idx] + val) & 3;
                    else z[idx - 5] = (z[idx - 5] + 2 * val) & 3;
                }
            return z;
        };
        int lifted_alg_auts = 0;
        for (int pm = 0; pm < 8; pm++) {
            bool lifts = false;
            for (int lm = 0; lm < 32; lm++) {
                array<int, 5> z{};
                z[0] = ((lm >> 0) & 1) ? 2 : 0;
                z[1] = 1 + (((lm >> 1) & 1) ? 2 : 0);
                for (int k = 2; k < 5; k++) z[k] = ((pm >> (k - 2)) & 1) + (((lm >> k) & 1) ? 2 : 0);
                array<int, 5> p{1, 0, 0, 0, 0};
                for (int e = 0; e < 5; e++) p = mul_A4(p, z);
                if (p[0] == 2 && p[1] == 0 && p[2] == 0 && p[3] == 0 && p[4] == 0) { lifts = true; break; }
            }
            if (lifts) { assert(pm == 0); lifted_alg_auts++; }
        }
        assert(lifted_alg_auts == 1);
        cout << "[1c] Verified mod-4 lifting of Aut_alg(F_2[y]/(y^5)): " << lifted_alg_auts << "/8 => |H_lift|=512 (index 8 in |Stab|=4096)\n" << flush;
    }

    // 2. Extend to d = 8 (rk5)
    vector<Subspace> d8_classes;
    {
        vector<size_t> parents;
        for (size_t i = 0; i < cur.size(); i++) if (cur[i].rk_hist[5] > 0 || cur[i].rk_hist[4] > 0) parents.push_back(i);
        constexpr int NSHARDS = 64;
        array<unordered_map<uint64_t, vector<Subspace>>, NSHARDS> shards;
        array<mutex, NSHARDS> mtx;
        atomic<size_t> next_p{0};
        uint32_t odd_mask[32];
        for (int k = 1; k < 32; k++) {
            uint32_t m = 0;
            for (int x = 1; x < 32; x++) if (__builtin_parity(k & x)) m |= (1u << x);
            odd_mask[k] = m;
        }
        auto worker = [&]() {
            while (true) {
                size_t pi = next_p.fetch_add(1);
                if (pi >= parents.size()) break;
                const auto &W = cur[parents[pi]];
                bool already_rk5 = (W.rk_hist[5] > 0);
                array<uint32_t, 32> can_rk5{};
                if (!already_rk5) {
                    uint32_t mats[128]; mats[0] = 0;
                    for (int mask = 1; mask < 128; mask++) {
                        int l = __builtin_ctz(mask);
                        mats[mask] = mats[mask ^ (1 << l)] ^ W.basis[l];
                        if (mat_rank5(mats[mask]) == 4) {
                            auto pr = rank4_kernels(mats[mask]);
                            uint32_t um = odd_mask[pr.first], vm = odd_mask[pr.second];
                            while (um) { int u = __builtin_ctz(um); um &= um - 1; can_rk5[u] |= vm; }
                        }
                    }
                }
                auto auts = find_some_automs(W, 128);
                vector<uint32_t> red, orig; vector<uint8_t> orig_u, orig_v; unordered_set<uint32_t> seen;
                for (size_t gi = 0; gi < G.size(); gi++) {
                    uint32_t r = reduce_vec(W, G[gi]);
                    if (r && seen.insert(r).second) { red.push_back(r); orig.push_back(G[gi]); orig_u.push_back(G_u[gi]); orig_v.push_back(G_v[gi]); }
                }
                unordered_set<uint32_t> vis;
                for (size_t i = 0; i < red.size(); i++) {
                    if (vis.count(red[i])) continue;
                    uint32_t g = orig[i];
                    for (const auto &a : auts) {
                        uint32_t img = a.tr ? transpose5(g) : g;
                        uint32_t r2 = reduce_vec(W, apply_mat5(a.Pcol, a.Qcol, img));
                        if (r2) vis.insert(r2);
                    }
                    if (!already_rk5 && !((can_rk5[orig_u[i]] >> orig_v[i]) & 1)) continue;
                    VecU32 gens(8);
                    for (int k = 0; k < 7; k++) gens[k] = W.basis[k];
                    gens[7] = g;
                    Subspace W2 = build_subspace(gens);
                    int sh = int(W2.inv_hash & (NSHARDS - 1));
                    lock_guard<mutex> lk(mtx[sh]);
                    auto &bkt = shards[sh][W2.inv_hash];
                    bool dup = false;
                    for (const auto &ex : bkt) if (is_iso_tr(ex, W2)) { dup = true; break; }
                    if (!dup) bkt.push_back(std::move(W2));
                }
            }
        };
        vector<thread> ths; for (int t = 0; t < NTHREADS; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
        for (int sh = 0; sh < NSHARDS; sh++) for (auto &kv : shards[sh]) for (auto &w : kv.second) d8_classes.push_back(std::move(w));
    }
    cout << "[2] S_{5,5,8}^{rk5}/G = " << d8_classes.size() << " (" << elapsed_ms(T_start) << " ms)\n" << flush;

    // 3. Covanov Algorithm 6 -> raw solutions -> expand to all 146,944
    unordered_set<Sub11Key, Sub11Hash> raw_sols;
    {
        atomic<size_t> next_w{0}; mutex sol_mtx;
        auto worker = [&]() {
            unordered_set<Sub11Key, Sub11Hash> local;
            uint32_t mats[256], W1[256], B1[8];
            while (true) {
                size_t wi = next_w.fetch_add(1);
                if (wi >= d8_classes.size()) break;
                const auto &W = d8_classes[wi];
                if (W.rk_hist[5] == 0 || W.rk_hist[4] == 0) continue;
                mats[0] = 0;
                vector<int> inv_m, rk4_m;
                for (int mask = 1; mask < 256; mask++) {
                    int l = __builtin_ctz(mask);
                    mats[mask] = mats[mask ^ (1 << l)] ^ W.basis[l];
                    int rk = mat_rank5(mats[mask]);
                    if (rk == 5) inv_m.push_back(mask);
                    else if (rk == 4) rk4_m.push_back(mask);
                }
                auto auts = find_some_automs(W, 64);
                vector<int> rep_inv;
                if (auts.size() > 1) {
                    unordered_set<uint32_t> vis_m;
                    for (int im : inv_m) {
                        uint32_t m = mats[im];
                        if (vis_m.count(m)) continue;
                        rep_inv.push_back(im);
                        for (const auto &a : auts) {
                            uint32_t img = a.tr ? transpose5(m) : m;
                            vis_m.insert(apply_mat5(a.Pcol, a.Qcol, img));
                        }
                    }
                } else rep_inv = inv_m;
                for (int im : rep_inv) {
                    uint32_t pinv = inv5(mats[im]);
                    for (int k = 0; k < 8; k++) B1[k] = mul5(pinv, W.basis[k]);
                    W1[0] = 0;
                    for (int mask = 1; mask < 256; mask++) { int l = __builtin_ctz(mask); W1[mask] = W1[mask ^ (1 << l)] ^ B1[l]; }
                    for (int nm : rk4_m) {
                        uint32_t A = W1[nm];
                        if (__builtin_parity(A & diag_mask)) continue;
                        uint32_t A2 = mul5(A, A), A4 = mul5(A2, A2);
                        if (A4 == 0 || mul5(A4, A) != 0) continue;
                        uint8_t cols[5];
                        for (int e = 0; e < 5; e++) {
                            uint8_t v = (1u << e);
                            if (mat_vec5(A4, v) != 0) {
                                cols[4] = v;
                                for (int c = 3; c >= 0; c--) cols[c] = mat_vec5(A, cols[c + 1]);
                                break;
                            }
                        }
                        uint32_t P = 0;
                        for (int c = 0; c < 5; c++) for (int r = 0; r < 5; r++) if ((cols[c] >> r) & 1) P |= (1u << (5 * r + c));
                        uint32_t Pinv = inv5(P);
                        assert(mul5(mul5(Pinv, A), P) == Nmat);
                        VecU32 gens; gens.reserve(13);
                        for (int k = 0; k < 5; k++) gens.push_back(T_toep[k]);
                        for (int k = 0; k < 8; k++) gens.push_back(mul5(mul5(Pinv, B1[k]), P));
                        auto V = rref(gens);
                        if ((int)V.size() == 11 && has_rank1_basis_fast(V)) {
                            Sub11Key key; for (int k = 0; k < 11; k++) key.b[k] = V[k];
                            local.insert(key);
                        }
                    }
                }
            }
            lock_guard<mutex> lk(sol_mtx);
            for (const auto &k : local) raw_sols.insert(k);
        };
        vector<thread> ths; for (int t = 0; t < NTHREADS; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }

    auto stab_tr = build_stab_toep(true);
    auto H_tr = build_H_lift_toep(true);
    uint32_t J5 = make_J5();

    vector<Sub11Key> orbs_stab_tr;
    unordered_set<Sub11Key, Sub11Hash> all_sols_set;
    all_sols_set.reserve(200000);
    for (const auto &V : raw_sols) {
        if (all_sols_set.count(V)) continue;
        orbs_stab_tr.push_back(V);
        for (const auto &g : stab_tr) all_sols_set.insert(act_sub11(g, V, J5));
    }
    assert(all_sols_set.size() == 146944);
    assert(orbs_stab_tr.size() == 128);

    // Extract H_lift orbits (512) and sort canonically
    vector<Sub11Key> all_sols_vec(all_sols_set.begin(), all_sols_set.end());
    sort(all_sols_vec.begin(), all_sols_vec.end());

    vector<Sub11Key> orbs_H_tr;
    vector<int> orb_H_sizes;
    {
        unordered_set<Sub11Key, Sub11Hash> vis;
        vis.reserve(300000);
        for (const auto &V : all_sols_vec) {
            if (vis.count(V)) continue;
            orbs_H_tr.push_back(V);
            int sz = 0;
            for (const auto &g : H_tr) if (vis.insert(act_sub11(g, V, J5)).second) sz++;
            orb_H_sizes.push_back(sz);
        }
    }
    assert(orbs_H_tr.size() == 658);
    int sum_orb_sz = 0;
    for (int s : orb_H_sizes) sum_orb_sz += s;
    assert(sum_orb_sz == 146944);

    // Also check orbit count under Stab(T) cap Stab(Span(I,N)) (order 32) and one-sided units (order 16)
    {
        auto stab_no_tr = build_stab_toep(false);
        vector<StabElem> stab_span_IN, stab_left_u, stab_right_u;
        uint32_t T0 = T_toep[0], T1 = T_toep[1], T01 = T0 ^ T1;
        for (const auto &g : stab_no_tr) {
            uint32_t i0 = mul5(mul5(g.P, T0), g.Q), i1 = mul5(mul5(g.P, T1), g.Q);
            if ((i0 == T0 || i0 == T1 || i0 == T01) && (i1 == T0 || i1 == T1 || i1 == T01))
                stab_span_IN.push_back(g);
            if (g.P == T0) stab_right_u.push_back(g);
            if (g.Q == T0) stab_left_u.push_back(g);
        }
        auto cnt_o = [&](const vector<StabElem> &grp) {
            unordered_set<Sub11Key, Sub11Hash> vis; vis.reserve(300000); int c = 0;
            for (const auto &V : all_sols_vec) {
                if (vis.count(V)) continue; c++;
                for (const auto &g : grp) vis.insert(act_sub11(g, V, J5));
            }
            return c;
        };
        cout << "[3] Subgroup orbit audit (comparing Covanov Table 6 = 11424):\n"
             << "    |Stab(Span(I,N))|=" << stab_span_IN.size() << " -> orbits=" << cnt_o(stab_span_IN) << "\n"
             << "    |P=I subgroup|   =" << stab_right_u.size() << " -> orbits=" << cnt_o(stab_right_u) << "\n"
             << "    |Q=I subgroup|   =" << stab_left_u.size() << " -> orbits=" << cnt_o(stab_left_u) << "\n" << flush;
    }

    // Save 128 Stab(T_5) orbits and 658 H_lift orbits (in STANDARD coordinates!) for Python verifier
    auto save_orbits_std = [&](const string &path, const vector<Sub11Key> &orbs, const vector<int> &sizes) {
        ofstream fout(path);
        fout << orbs.size() << "\n";
        for (size_t i = 0; i < orbs.size(); i++) {
            VecU32 gens_std(11);
            for (int k = 0; k < 11; k++) gens_std[k] = mul5(orbs[i].b[k], J5);
            auto V_std = rref(gens_std);
            fout << (sizes.empty() ? 0 : sizes[i]);
            for (int k = 0; k < 11; k++) fout << " " << hex << V_std[k] << dec;
            fout << "\n";
        }
    };
    save_orbits_std(out_dir + "/orbits_128_stab.txt", orbs_stab_tr, {});
    save_orbits_std(out_dir + "/orbits_658_hlift.txt", orbs_H_tr, orb_H_sizes);

    // ------------------------------------------------------------------------
    // 4. Farkas-Certified Test on ALL 658 H_lift Orbits for ALL 32 Deformations
    //    (Z/4Z)[y]/(y^5 - 2 f(y)), f in F_2[y]/(y^5)!
    // ------------------------------------------------------------------------
    auto T_std = T_std_basis();
    auto D_basis = build_delta_basis();
    array<array<uint64_t, 2>, 32> D_all{};
    for (int f = 0; f < 32; f++) {
        for (int r = 0; r < 5; r++) if ((f >> r) & 1) {
            D_all[f][0] ^= D_basis[r][0];
            D_all[f][1] ^= D_basis[r][1];
        }
    }

    {
        auto t4 = chrono::steady_clock::now();
        array<atomic<uint64_t>, 32> lift_cnt{};
        array<atomic<uint64_t>, 32> farkas_cert_cnt{};
        atomic<uint64_t> tot_bases{0}, dual_vecs_verified{0};
        atomic<int> min_farkas_wt_f1{999};
        array<uint64_t, 2> best_farkas_A{};
        mutex best_mtx;

        // Also check: does there exist a SINGLE fixed tensor A0 that works for many bases?
        // Track histogram of dual vectors of minimal weight that kill Delta_0!
        atomic<size_t> next_o{0};
        auto worker = [&]() {
            while (true) {
                size_t oi = next_o.fetch_add(1);
                if (oi >= orbs_H_tr.size()) break;
                VecU32 gens_std(11);
                for (int k = 0; k < 11; k++) gens_std[k] = mul5(orbs_H_tr[oi].b[k], J5);
                auto V_std = rref(gens_std);
                auto in_V = [&](uint32_t v) {
                    for (uint32_t b : V_std) { int pb = 31 - __builtin_clz(b); if ((v >> pb) & 1) v ^= b; }
                    return v == 0;
                };
                vector<uint32_t> r1; vector<uint8_t> r1_u, r1_v;
                for (size_t gi = 0; gi < G.size(); gi++) if (in_V(G[gi])) { r1.push_back(G[gi]); r1_u.push_back(G_u[gi]); r1_v.push_back(G_v[gi]); }
                int nr1 = (int)r1.size();
                int chosen[11]; uint32_t cur_b[11]; int cur_p[11];

                auto dfs = [&](auto &self, int idx, int depth) -> void {
                    if (depth == 11) {
                        tot_bases.fetch_add(1);
                        uint32_t vec[11], comb[11]; int pbit[11];
                        for (int k = 0; k < 11; k++) {
                            uint32_t v = r1[chosen[k]], c = (1u << k);
                            for (int p = 0; p < k; p++) if ((v >> pbit[p]) & 1) { v ^= vec[p]; c ^= comb[p]; }
                            int pb = 31 - __builtin_clz(v);
                            for (int p = 0; p < k; p++) if ((vec[p] >> pb) & 1) { vec[p] ^= v; comb[p] ^= c; }
                            vec[k] = v; comb[k] = c; pbit[k] = pb;
                        }
                        array<uint8_t, 11> Ucols{}, Vcols{}, Wcols{};
                        for (int k = 0; k < 11; k++) { Ucols[k] = r1_u[chosen[k]]; Vcols[k] = r1_v[chosen[k]]; }
                        for (int out = 0; out < 5; out++) {
                            uint32_t v = T_std[out], c = 0;
                            for (int k = 0; k < 11; k++) if ((v >> pbit[k]) & 1) { v ^= vec[k]; c ^= comb[k]; }
                            assert(v == 0);
                            for (int k = 0; k < 11; k++) if ((c >> k) & 1) Wcols[k] |= (1u << out);
                        }
                        auto td = compute_tangent_dual(Ucols, Vcols, Wcols, true);
                        dual_vecs_verified.fetch_add(td.dual_basis.size());

                        for (int f = 0; f < 32; f++) {
                            array<uint64_t, 2> rhs = {td.carry_S[0] ^ D_all[f][0], td.carry_S[1] ^ D_all[f][1]};
                            bool killed = false;
                            for (const auto &A : td.dual_basis) {
                                if (dot125(A, rhs)) {
                                    killed = true;
                                    if (f == 1) {
                                        int wt = popcount125(A);
                                        if (wt < min_farkas_wt_f1.load()) {
                                            lock_guard<mutex> lk(best_mtx);
                                            if (wt < min_farkas_wt_f1.load()) {
                                                min_farkas_wt_f1.store(wt);
                                                best_farkas_A = A;
                                            }
                                        }
                                    }
                                    break;
                                }
                            }
                            if (killed) farkas_cert_cnt[f].fetch_add(1);
                            else lift_cnt[f].fetch_add(1);
                        }
                        return;
                    }
                    if (idx == nr1 || depth + (nr1 - idx) < 11) return;
                    uint32_t v = r1[idx];
                    for (int k = 0; k < depth; k++) if ((v >> cur_p[k]) & 1) v ^= cur_b[k];
                    if (v) { chosen[depth] = idx; cur_b[depth] = v; cur_p[depth] = 31 - __builtin_clz(v); self(self, idx + 1, depth + 1); }
                    self(self, idx + 1, depth);
                };
                dfs(dfs, 0, 0);
            }
        };
        vector<thread> ths; for (int t = 0; t < NTHREADS; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();

        cout << "\n[4] ALL 32 MOD-4 RINGS (Z/4Z)[y]/(y^5 - 2*f(y)) across ALL 658 H_lift orbits ("
             << tot_bases.load() << " bases, " << dual_vecs_verified.load()
             << " dual Farkas vectors independently verified in " << elapsed_ms(t4) << " ms):\n";
        for (int f = 0; f < 32; f++) {
            uint64_t lc = lift_cnt[f].load(), fc = farkas_cert_cnt[f].load();
            assert(lc + fc == tot_bases.load());
            cout << "    f=0x" << hex << setw(2) << setfill('0') << f << dec
                 << " (f=" << ((f&1)?"1":"0") << "+" << ((f&2)?"y":"0") << "+" << ((f&4)?"y^2":"0")
                 << "+" << ((f&8)?"y^3":"0") << "+" << ((f&16)?"y^4":"0") << "): "
                 << "lifted=" << lc << " / " << tot_bases.load()
                 << "  (Farkas-certified UNSAT=" << fc << ")\n";
        }
        cout << "    Smallest Farkas dual witness weight found for y^5-2: " << min_farkas_wt_f1.load() << "\n" << flush;
        cout << "    Witness support (i,j,m):";
        for (int eq = 0; eq < 125; eq++) {
            if ((best_farkas_A[eq >> 6] >> (eq & 63)) & 1ULL) {
                int i = eq / 25, j = (eq / 5) % 5, m = eq % 5;
                cout << " (" << i << "," << j << "," << m << ")";
            }
        }
        cout << "\n" << flush;
    }

    // ------------------------------------------------------------------------
    // 5. ZERO-SYMMETRY-REDUCTION EXHAUSTION OVER ALL 146,944 SUBSPACES!!
    //    Independently verifies a Farkas certificate for EVERY SINGLE rank-11
    //    decomposition of T_5/F_2 (for y^5 - 2)!
    // ------------------------------------------------------------------------
    {
        auto t5 = chrono::steady_clock::now();
        atomic<size_t> next_s{0};
        atomic<uint64_t> all_bases{0}, all_lifted_f1{0}, all_farkas_f1{0}, all_lifted_f0{0};
        auto worker = [&]() {
            while (true) {
                size_t si = next_s.fetch_add(1);
                if (si >= all_sols_vec.size()) break;
                VecU32 gens_std(11);
                for (int k = 0; k < 11; k++) gens_std[k] = mul5(all_sols_vec[si].b[k], J5);
                auto V_std = rref(gens_std);
                auto in_V = [&](uint32_t v) {
                    for (uint32_t b : V_std) { int pb = 31 - __builtin_clz(b); if ((v >> pb) & 1) v ^= b; }
                    return v == 0;
                };
                vector<uint32_t> r1; vector<uint8_t> r1_u, r1_v;
                for (size_t gi = 0; gi < G.size(); gi++) if (in_V(G[gi])) { r1.push_back(G[gi]); r1_u.push_back(G_u[gi]); r1_v.push_back(G_v[gi]); }
                int nr1 = (int)r1.size();
                int chosen[11]; uint32_t cur_b[11]; int cur_p[11];
                uint64_t loc_bases = 0, loc_lift1 = 0, loc_fark1 = 0, loc_lift0 = 0;

                auto dfs = [&](auto &self, int idx, int depth) -> void {
                    if (depth == 11) {
                        loc_bases++;
                        uint32_t vec[11], comb[11]; int pbit[11];
                        for (int k = 0; k < 11; k++) {
                            uint32_t v = r1[chosen[k]], c = (1u << k);
                            for (int p = 0; p < k; p++) if ((v >> pbit[p]) & 1) { v ^= vec[p]; c ^= comb[p]; }
                            int pb = 31 - __builtin_clz(v);
                            for (int p = 0; p < k; p++) if ((vec[p] >> pb) & 1) { vec[p] ^= v; comb[p] ^= c; }
                            vec[k] = v; comb[k] = c; pbit[k] = pb;
                        }
                        array<uint8_t, 11> Ucols{}, Vcols{}, Wcols{};
                        for (int k = 0; k < 11; k++) { Ucols[k] = r1_u[chosen[k]]; Vcols[k] = r1_v[chosen[k]]; }
                        for (int out = 0; out < 5; out++) {
                            uint32_t v = T_std[out], c = 0;
                            for (int k = 0; k < 11; k++) if ((v >> pbit[k]) & 1) { v ^= vec[k]; c ^= comb[k]; }
                            assert(v == 0);
                            for (int k = 0; k < 11; k++) if ((c >> k) & 1) Wcols[k] |= (1u << out);
                        }
                        auto td = compute_tangent_dual(Ucols, Vcols, Wcols, false);
                        // Check f=1 (y^5 - 2) with explicit independent verification of the killing Farkas vector!
                        array<uint64_t, 2> rhs1 = {td.carry_S[0] ^ D_all[1][0], td.carry_S[1] ^ D_all[1][1]};
                        bool killed1 = false;
                        for (const auto &A : td.dual_basis) {
                            if (dot125(A, rhs1)) {
                                assert(verify_dual_orthogonal(A, Ucols, Vcols, Wcols));
                                killed1 = true;
                                break;
                            }
                        }
                        if (killed1) loc_fark1++; else loc_lift1++;

                        // Check f=0 (y^5)
                        bool killed0 = false;
                        for (const auto &A : td.dual_basis) {
                            if (dot125(A, td.carry_S)) { killed0 = true; break; }
                        }
                        if (!killed0) loc_lift0++;
                        return;
                    }
                    if (idx == nr1 || depth + (nr1 - idx) < 11) return;
                    uint32_t v = r1[idx];
                    for (int k = 0; k < depth; k++) if ((v >> cur_p[k]) & 1) v ^= cur_b[k];
                    if (v) { chosen[depth] = idx; cur_b[depth] = v; cur_p[depth] = 31 - __builtin_clz(v); self(self, idx + 1, depth + 1); }
                    self(self, idx + 1, depth);
                };
                dfs(dfs, 0, 0);
                all_bases.fetch_add(loc_bases);
                all_lifted_f1.fetch_add(loc_lift1);
                all_farkas_f1.fetch_add(loc_fark1);
                all_lifted_f0.fetch_add(loc_lift0);
            }
        };
        vector<thread> ths; for (int t = 0; t < NTHREADS; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();

        cout << "\n[5] ZERO-SYMMETRY-REDUCTION EXHAUSTION OVER ALL 146,944 SUBSPACES (" << elapsed_ms(t5) << " ms):\n"
             << "    Total rank-11 F_2 decompositions of T_5/F_2 = " << all_bases.load() << "\n"
             << "    Lifted to (Z/4Z)[y]/(y^5 - 2)               = " << all_lifted_f1.load() << "\n"
             << "    Independently Farkas-certified UNSAT (y^5-2)= " << all_farkas_f1.load() << "\n"
             << "    Lifted to (Z/4Z)[y]/(y^5) [no carry]        = " << all_lifted_f0.load() << "\n"
             << "    TOTAL WALL TIME                             = " << elapsed_ms(T_start) << " ms\n" << flush;
        assert(all_lifted_f1.load() == 0);
        assert(all_farkas_f1.load() == all_bases.load());
    }
    return 0;
}
