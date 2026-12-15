// 1. Test ALL 7 nontrivial mod-4 classes (f0=0, f1=0, (f2,f3,f4)!=0) with +4*h(y) at mod 8
//    across ALL 658 H_lift-orbits (= ALL 15,434 bases = ALL 1,707,520 rank-11 decomps of F2[y]/(y^5))!
//    (Recall H_lift = left units x right units x transpose, which is a symmetry of EVERY commutative lift!)
// 2. Also test ALL 8 f1=1 mod-4 classes with +4*h(y) at mod 8!
// 3. Also print the 1,379 surviving bases for y^5 - 4 and probe their MOD-16 liftability!
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <thread>
#include <vector>

using namespace std;

struct Vec128 {
    uint64_t lo = 0, hi = 0;
    inline bool get(int idx) const { return idx < 64 ? ((lo >> idx) & 1) : ((hi >> (idx - 64)) & 1); }
    inline void set(int idx) { if (idx < 64) lo |= (1ULL << idx); else hi |= (1ULL << (idx - 64)); }
    inline void flip(int idx) { if (idx < 64) lo ^= (1ULL << idx); else hi ^= (1ULL << (idx - 64)); }
    inline bool nonzero() const { return (lo | hi) != 0; }
    inline int msb() const { return hi ? (64 + 63 - __builtin_clzll(hi)) : (63 - __builtin_clzll(lo)); }
    inline int pop_and(const Vec128& o) const {
        return __builtin_popcountll(lo & o.lo) + __builtin_popcountll(hi & o.hi);
    }
    inline Vec128 operator^(const Vec128& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    inline Vec128& operator^=(const Vec128& o) { lo ^= o.lo; hi ^= o.hi; return *this; }
};

struct Vec192 {
    uint64_t w[3] = {0, 0, 0};
    inline bool get(int idx) const { return (w[idx >> 6] >> (idx & 63)) & 1; }
    inline void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    inline Vec192 operator^(const Vec192& o) const { return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2]}}; }
    inline Vec192& operator^=(const Vec192& o) { w[0] ^= o.w[0]; w[1] ^= o.w[1]; w[2] ^= o.w[2]; return *this; }
};

static uint32_t R1_mat[961];
static uint8_t R1_a[961], R1_b[961];
static int nr1 = 0;
static inline int eq_idx(int i, int j, int k) { return (i * 5 + j) * 5 + k; }

struct Tensor5 { int64_t t[5][5][5]; };

static Tensor5 poly_tensor5(array<int64_t, 5> red) {
    Tensor5 T{};
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j) {
            int64_t v[10] = {0}; v[i + j] = 1;
            for (int d = 9; d >= 5; --d)
                if (v[d]) {
                    int64_t c = v[d]; v[d] = 0;
                    for (int k = 0; k < 5; ++k) v[d - 5 + k] += c * red[k];
                }
            for (int k = 0; k < 5; ++k) T.t[i][j][k] = v[k];
        }
    return T;
}

static bool in_span25(const vector<uint32_t>& rref_b, uint32_t v) {
    for (uint32_t b : rref_b) {
        int pb = 31 - __builtin_clz(b);
        if ((v >> pb) & 1) v ^= b;
    }
    return v == 0;
}

static void enum_bases_11(const vector<int>& cand, int start, int depth,
                          uint32_t piv[25], array<int, 11>& cur, vector<array<int, 11>>& out) {
    if (depth == 11) { out.push_back(cur); return; }
    int n = (int)cand.size();
    for (int i = start; i <= n - (11 - depth); ++i) {
        uint32_t v = R1_mat[cand[i]];
        int pb = -1;
        for (int b = 24; b >= 0; --b) {
            if (!((v >> b) & 1)) continue;
            if (piv[b]) v ^= piv[b];
            else { pb = b; break; }
        }
        if (pb < 0) continue;
        piv[pb] = v; cur[depth] = cand[i];
        enum_bases_11(cand, i + 1, depth + 1, piv, cur, out);
        piv[pb] = 0;
    }
}

static array<uint8_t, 11> solve_c_y5(const array<int, 11>& dec) {
    uint32_t slice[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            if (i + j < 5) slice[i + j] |= (1u << (i * 5 + j));
    uint32_t rows[25];
    for (int e = 0; e < 25; ++e) {
        uint32_t row = 0;
        for (int r = 0; r < 11; ++r) if ((R1_mat[dec[r]] >> e) & 1) row |= (1u << r);
        for (int k = 0; k < 5; ++k) if ((slice[k] >> e) & 1) row |= (1u << (11 + k));
        rows[e] = row;
    }
    int ri = 0;
    for (int col = 0; col < 11; ++col) {
        int p = -1;
        for (int r = ri; r < 25; ++r) if ((rows[r] >> col) & 1) { p = r; break; }
        swap(rows[ri], rows[p]);
        for (int r = 0; r < 25; ++r) if (r != ri && ((rows[r] >> col) & 1)) rows[r] ^= rows[ri];
        ri++;
    }
    array<uint8_t, 11> C{};
    for (int r = 0; r < 11; ++r) C[r] = (rows[r] >> 11) & 0x1F;
    return C;
}

struct Decomp5 {
    array<uint8_t, 11> A, B, C;
    Vec128 cols[165];
    int rankJ;
    vector<Vec128> coker;
    vector<Vec192> ker;
    int piv_bit[125];
    Vec128 piv_vec[125];
    Vec192 piv_comb[125];
    vector<Vec192> vw;
};

static Decomp5 analyze_J5(const array<int, 11>& dec) {
    Decomp5 D;
    D.C = solve_c_y5(dec);
    for (int r = 0; r < 11; ++r) { D.A[r] = R1_a[dec[r]]; D.B[r] = R1_b[dec[r]]; }
    for (int r = 0; r < 11; ++r) {
        int base = 15 * r;
        uint8_t a = D.A[r], b = D.B[r], c = D.C[r];
        for (int t = 0; t < 5; ++t) {
            Vec128 col;
            for (int j = 0; j < 5; ++j) if ((b >> j) & 1)
                for (int k = 0; k < 5; ++k) if ((c >> k) & 1) col.flip(eq_idx(t, j, k));
            D.cols[base + t] = col;
        }
        for (int t = 0; t < 5; ++t) {
            Vec128 col;
            for (int i = 0; i < 5; ++i) if ((a >> i) & 1)
                for (int k = 0; k < 5; ++k) if ((c >> k) & 1) col.flip(eq_idx(i, t, k));
            D.cols[base + 5 + t] = col;
        }
        for (int t = 0; t < 5; ++t) {
            Vec128 col;
            for (int i = 0; i < 5; ++i) if ((a >> i) & 1)
                for (int j = 0; j < 5; ++j) if ((b >> j) & 1) col.flip(eq_idx(i, j, t));
            D.cols[base + 10 + t] = col;
        }
    }
    for (int b = 0; b < 125; ++b) { D.piv_bit[b] = -1; D.piv_vec[b] = {}; D.piv_comb[b] = {}; }
    D.rankJ = 0;
    for (int v = 0; v < 165; ++v) {
        Vec128 cur = D.cols[v]; Vec192 comb; comb.set(v); bool ins = false;
        while (cur.nonzero()) {
            int h = cur.msb();
            if (D.piv_bit[h] >= 0) { cur ^= D.piv_vec[h]; comb ^= D.piv_comb[h]; }
            else { D.piv_bit[h] = v; D.piv_vec[h] = cur; D.piv_comb[h] = comb; D.rankJ++; ins = true; break; }
        }
        if (!ins) D.ker.push_back(comb);
    }
    Vec128 rref[125];
    for (int b = 0; b < 125; ++b) rref[b] = D.piv_vec[b];
    for (int b = 0; b < 125; ++b) if (D.piv_bit[b] >= 0)
        for (int b2 = b + 1; b2 < 125; ++b2)
            if (D.piv_bit[b2] >= 0 && rref[b2].get(b)) rref[b2] ^= rref[b];
    for (int f = 0; f < 125; ++f) {
        if (D.piv_bit[f] >= 0) continue;
        Vec128 w; w.set(f);
        for (int b = 0; b < 125; ++b) if (D.piv_bit[b] >= 0 && rref[b].get(f)) w.set(b);
        D.coker.push_back(w);
        Vec192 vw;
        for (int v = 0; v < 165; ++v) if ((w.pop_and(D.cols[v]) >> 1) & 1) vw.set(v);
        D.vw.push_back(vw);
    }
    return D;
}

static void eval_F5(const Decomp5& D, const Vec192& X1, const Vec192& X2, const Tensor5& T, int64_t out[125]) {
    memset(out, 0, 125 * sizeof(int64_t));
    for (int r = 0; r < 11; ++r) {
        int base = 15 * r;
        int64_t a[5], b[5], c[5];
        for (int t = 0; t < 5; ++t) {
            a[t] = ((D.A[r] >> t) & 1) + 2 * (int)X1.get(base + t) + 4 * (int)X2.get(base + t);
            b[t] = ((D.B[r] >> t) & 1) + 2 * (int)X1.get(base + 5 + t) + 4 * (int)X2.get(base + 5 + t);
            c[t] = ((D.C[r] >> t) & 1) + 2 * (int)X1.get(base + 10 + t) + 4 * (int)X2.get(base + 10 + t);
        }
        for (int i = 0; i < 5; ++i) if (a[i])
            for (int j = 0; j < 5; ++j) if (b[j])
                for (int k = 0; k < 5; ++k) if (c[k])
                    out[eq_idx(i, j, k)] += a[i] * b[j] * c[k];
    }
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            for (int k = 0; k < 5; ++k)
                out[eq_idx(i, j, k)] -= T.t[i][j][k];
}

static bool solve_J5(const Decomp5& D, const Vec128& rhs, Vec192& sol) {
    Vec128 cur = rhs; sol = {};
    while (cur.nonzero()) {
        int h = cur.msb();
        if (D.piv_bit[h] >= 0) { cur ^= D.piv_vec[h]; sol ^= D.piv_comb[h]; }
        else return false;
    }
    return true;
}

static vector<vector<Vec128>> compute_polar5(const Decomp5& D) {
    int m = (int)D.coker.size(), d = (int)D.ker.size();
    assert(m <= 31 && d <= 128);
    vector<vector<Vec128>> B(m, vector<Vec128>(d));
    vector<array<uint8_t, 11>> ka(d), kb(d), kc(d);
    for (int t = 0; t < d; ++t)
        for (int r = 0; r < 11; ++r) {
            int base = 15 * r;
            uint8_t a = 0, b = 0, c = 0;
            for (int x = 0; x < 5; ++x) {
                if (D.ker[t].get(base + x)) a |= (1u << x);
                if (D.ker[t].get(base + 5 + x)) b |= (1u << x);
                if (D.ker[t].get(base + 10 + x)) c |= (1u << x);
            }
            ka[t][r] = a; kb[t][r] = b; kc[t][r] = c;
        }
    for (int wi = 0; wi < m; ++wi) {
        const Vec128& w = D.coker[wi];
        uint8_t M1[11][5], M2[11][5], M3[11][5];
        for (int r = 0; r < 11; ++r) {
            uint8_t a0 = D.A[r], b0 = D.B[r], c0 = D.C[r];
            for (int x = 0; x < 5; ++x) M1[r][x] = M2[r][x] = M3[r][x] = 0;
            for (int i = 0; i < 5; ++i)
                for (int j = 0; j < 5; ++j)
                    for (int k = 0; k < 5; ++k)
                        if (w.get(eq_idx(i, j, k))) {
                            if ((a0 >> i) & 1) M1[r][j] ^= (1u << k);
                            if ((b0 >> j) & 1) M2[r][i] ^= (1u << k);
                            if ((c0 >> k) & 1) M3[r][i] ^= (1u << j);
                        }
        }
        auto eval_mat = [](const uint8_t M[5], uint8_t u, uint8_t v) -> int {
            uint8_t acc = 0;
            for (int i = 0; i < 5; ++i) if ((u >> i) & 1) acc ^= M[i];
            return __builtin_popcount(acc & v) & 1;
        };
        for (int t = 0; t < d; ++t)
            for (int u = t + 1; u < d; ++u) {
                int s = 0;
                for (int r = 0; r < 11; ++r) {
                    s ^= eval_mat(M1[r], kb[t][r], kc[u][r]) ^ eval_mat(M1[r], kb[u][r], kc[t][r]);
                    s ^= eval_mat(M2[r], ka[t][r], kc[u][r]) ^ eval_mat(M2[r], ka[u][r], kc[t][r]);
                    s ^= eval_mat(M3[r], ka[t][r], kb[u][r]) ^ eval_mat(M3[r], ka[u][r], kb[t][r]);
                }
                if (s) { B[wi][t].set(u); B[wi][u].set(t); }
            }
    }
    return B;
}

int main(int argc, char** argv) {
    const char* data_path = (argc >= 2) ? argv[1] : "verify/data/orbits_658_hlift.txt";
    for (unsigned a = 1; a < 32; ++a)
        for (unsigned b = 1; b < 32; ++b) {
            uint32_t m = 0;
            for (int i = 0; i < 5; ++i) if ((a >> i) & 1)
                for (int j = 0; j < 5; ++j) if ((b >> j) & 1)
                    m |= (1u << (i * 5 + j));
            R1_mat[nr1] = m; R1_a[nr1] = a; R1_b[nr1] = b; nr1++;
        }

    ifstream fin(data_path);
    assert(fin.good());
    int norb; fin >> norb;
    vector<array<int, 11>> all_bases;
    for (int oi = 0; oi < norb; ++oi) {
        int osz; fin >> osz;
        vector<uint32_t> V(11);
        for (int k = 0; k < 11; ++k) fin >> hex >> V[k] >> dec;
        vector<int> cand;
        for (int i = 0; i < nr1; ++i) if (in_span25(V, R1_mat[i])) cand.push_back(i);
        uint32_t piv[25] = {0}; array<int, 11> cur;
        enum_bases_11(cand, 0, 0, piv, cur, all_bases);
    }
    assert(all_bases.size() == 15434);

    // Build ALL 16 mod-4-liftable classes f = (0, f1, f2, f3, f4) and for each test ALL 32 h in {0..31}!
    // That's ALL 512 mod-4-liftable mod-8 quintics!
    Tensor5 T4_base[16], T4_eisen[16];
    Vec128 Delta_fh[16][32];
    for (int f = 0; f < 16; ++f) {
        int f1 = (f>>0)&1, f2 = (f>>1)&1, f3 = (f>>2)&1, f4 = (f>>3)&1;
        T4_base[f] = poly_tensor5({0, 2*f1, 2*f2, 2*f3, 2*f4});
        T4_eisen[f] = poly_tensor5({2, 2*f1, 2*f2, 2*f3, 2*f4});
        for (int h = 0; h < 32; ++h) {
            int h0=(h>>0)&1, h1=(h>>1)&1, h2=(h>>2)&1, h3=(h>>3)&1, h4=(h>>4)&1;
            Tensor5 Tfh = poly_tensor5({4*h0, 2*f1+4*h1, 2*f2+4*h2, 2*f3+4*h3, 2*f4+4*h4});
            Vec128 del;
            for (int i = 0; i < 5; ++i)
                for (int j = 0; j < 5; ++j)
                    for (int k = 0; k < 5; ++k) {
                        int64_t diff = Tfh.t[i][j][k] - T4_base[f].t[i][j][k];
                        assert((diff & 3) == 0);
                        if ((diff >> 2) & 1) del.set(eq_idx(i, j, k));
                    }
            Delta_fh[f][h] = del;
        }
    }

    int sat_cnt[16][32] = {}, unsat_cnt[16][32] = {}, unk_cnt[16][32] = {};
    int eisen_mod4_sat[16] = {};
    mutex mtx;
    atomic<size_t> next_idx(0);

    // Note: testing ALL 16 f-classes per base computes B once! Takes ~60-80s on 4 threads.
    // To make it lightning fast (stop Gray code as soon as all 32 h for that f are decided!),
    // AND print progress every 3000 bases!
    auto worker = [&]() {
        int ls[16][32] = {}, lu[16][32] = {}, lunk[16][32] = {}, le[16] = {};
        Vec192 zero;
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= all_bases.size()) break;
            Decomp5 D = analyze_J5(all_bases[idx]);
            // Also verify 0/15,434 mod-4 lifts for all 16 2-Eisenstein mod-4 quintics (f0=1):
            for (int f = 0; f < 16; ++f) {
                int64_t F0e[125]; eval_F5(D, zero, zero, T4_eisen[f], F0e);
                Vec128 rhs4e;
                for (int e = 0; e < 125; ++e) if ((F0e[e] >> 1) & 1) rhs4e.set(e);
                Vec192 X1e;
                if (solve_J5(D, rhs4e, X1e)) le[f]++;
            }
            int m = (int)D.coker.size(), d = (int)D.ker.size();
            assert(m <= 31 && d <= 128);
            auto B = compute_polar5(D);

            Vec128 row_piv[128]; int dim_veff = 0;
            for (int wi = 0; wi < m; ++wi)
                for (int t = 0; t < d; ++t) {
                    Vec128 v = B[wi][t];
                    while (v.nonzero()) {
                        int h = v.msb();
                        if (row_piv[h].nonzero()) v ^= row_piv[h];
                        else { row_piv[h] = v; dim_veff++; break; }
                    }
                }
            Vec128 rref_row[128];
            for (int b = 0; b < d; ++b) rref_row[b] = row_piv[b];
            for (int b = 0; b < d; ++b) if (rref_row[b].nonzero())
                for (int b2 = b + 1; b2 < d; ++b2)
                    if (rref_row[b2].nonzero() && rref_row[b2].get(b)) rref_row[b2] ^= rref_row[b];
            vector<Vec128> rad_basis; vector<int> eff_col;
            for (int b = 0; b < d; ++b) {
                if (rref_row[b].nonzero()) eff_col.push_back(b);
                else {
                    Vec128 v; v.set(b);
                    for (int p = 0; p < d; ++p)
                        if (rref_row[p].nonzero() && rref_row[p].get(b)) v.set(p);
                    rad_basis.push_back(v);
                }
            }
            assert((int)eff_col.size() == dim_veff && dim_veff <= 18);
            // Precompute Vec192 Rv for rad_basis!
            vector<Vec192> rad_Rv(rad_basis.size());
            for (size_t ri = 0; ri < rad_basis.size(); ++ri)
                for (int t = 0; t < d; ++t) if (rad_basis[ri].get(t)) rad_Rv[ri] ^= D.ker[t];

            for (int f = 0; f < 16; ++f) {
                // Solve mod 4 for T4_base[f]
                int64_t F0[125]; eval_F5(D, zero, zero, T4_base[f], F0);
                Vec128 rhs4;
                for (int e = 0; e < 125; ++e) if ((F0[e] >> 1) & 1) rhs4.set(e);
                Vec192 X1;
                if (!solve_J5(D, rhs4, X1)) {
                    for (int h = 0; h < 32; ++h) lu[f][h]++;
                    continue;
                }
                auto eval_E2 = [&](const Vec192& x1) -> Vec128 {
                    int64_t F[125]; eval_F5(D, x1, zero, T4_base[f], F);
                    Vec128 E2;
                    for (int e = 0; e < 125; ++e) if ((F[e] >> 2) & 1) E2.set(e);
                    return E2;
                };
                Vec128 E2_0 = eval_E2(X1);
                uint32_t c0_mask = 0;
                for (int wi = 0; wi < m; ++wi) if (D.coker[wi].pop_and(E2_0) & 1) c0_mask |= (1u << wi);

                uint32_t slin_piv[32] = {0};
                for (const Vec192& Rv : rad_Rv) {
                    Vec128 diff = E2_0 ^ eval_E2(X1 ^ Rv);
                    uint32_t img_v = 0;
                    for (int wi = 0; wi < m; ++wi) if (D.coker[wi].pop_and(diff) & 1) img_v |= (1u << wi);
                    while (img_v) {
                        int hb = 31 - __builtin_clz(img_v);
                        if (slin_piv[hb]) img_v ^= slin_piv[hb];
                        else { slin_piv[hb] = img_v; break; }
                    }
                }
                uint32_t slin_rref[32]; memcpy(slin_rref, slin_piv, sizeof slin_rref);
                for (int b = 0; b < m; ++b) if (slin_rref[b])
                    for (int b2 = b + 1; b2 < m; ++b2)
                        if (slin_rref[b2] && ((slin_rref[b2] >> b) & 1)) slin_rref[b2] ^= slin_rref[b];
                auto canon_mod_slin = [&](uint32_t v) -> uint32_t {
                    for (int b = m - 1; b >= 0; --b) if (slin_rref[b] && ((v >> b) & 1)) v ^= slin_rref[b];
                    return v;
                };

                assert(m <= 31 && dim_veff <= 32);
                uint32_t lin_eff[32] = {0}, quad_eff[32][32] = {};
                for (int a = 0; a < dim_veff; ++a) {
                    int ca = eff_col[a];
                    Vec128 diff = E2_0 ^ eval_E2(X1 ^ D.ker[ca]);
                    uint32_t lm = 0;
                    for (int wi = 0; wi < m; ++wi) if (D.coker[wi].pop_and(diff) & 1) lm |= (1u << wi);
                    lin_eff[a] = canon_mod_slin(lm);
                    for (int b = 0; b < dim_veff; ++b) {
                        if (a == b) continue;
                        int cb = eff_col[b]; uint32_t qm = 0;
                        for (int wi = 0; wi < m; ++wi) if (B[wi][ca].get(cb)) qm |= (1u << wi);
                        quad_eff[a][b] = canon_mod_slin(qm);
                    }
                }
                uint32_t span_piv[32] = {0};
                auto add_span = [&](uint32_t v) {
                    while (v) {
                        int hb = 31 - __builtin_clz(v);
                        if (span_piv[hb]) v ^= span_piv[hb];
                        else { span_piv[hb] = v; break; }
                    }
                };
                for (int a = 0; a < dim_veff; ++a) {
                    add_span(lin_eff[a]);
                    for (int b = a + 1; b < dim_veff; ++b) add_span(quad_eff[a][b]);
                }
                auto in_span32 = [&](uint32_t v) -> bool {
                    while (v) {
                        int hb = 31 - __builtin_clz(v);
                        if (span_piv[hb]) v ^= span_piv[hb];
                        else return false;
                    }
                    return true;
                };

                uint32_t c0_can = canon_mod_slin(c0_mask);
                uint32_t targ_h[32]; bool dead_lin[32] = {}; int rem_hits = 0;
                for (int h = 0; h < 32; ++h) {
                    uint32_t dh = 0;
                    for (int wi = 0; wi < m; ++wi) if (D.coker[wi].pop_and(Delta_fh[f][h]) & 1) dh |= (1u << wi);
                    targ_h[h] = canon_mod_slin(dh);
                    if (!in_span32(targ_h[h] ^ c0_can)) { dead_lin[h] = true; lu[f][h]++; }
                    else rem_hits++;
                }
                if (rem_hits > 0) {
                    if (dim_veff <= 18) {
                        bool hit[32] = {};
                        uint32_t cur_x = 0, cur_val = c0_can;
                        for (int h = 0; h < 32; ++h)
                            if (!dead_lin[h] && !hit[h] && cur_val == targ_h[h]) { hit[h] = true; rem_hits--; }
                        uint32_t total = (1u << dim_veff);
                        for (uint32_t step = 1; step < total && rem_hits > 0; ++step) {
                            int bit = __builtin_ctz(step);
                            uint32_t delta = lin_eff[bit], mask = cur_x;
                            while (mask) { int b = __builtin_ctz(mask); delta ^= quad_eff[bit][b]; mask &= mask - 1; }
                            cur_x ^= (1u << bit); cur_val ^= delta;
                            for (int h = 0; h < 32; ++h)
                                if (!dead_lin[h] && !hit[h] && cur_val == targ_h[h]) { hit[h] = true; rem_hits--; }
                        }
                        for (int h = 0; h < 32; ++h) {
                            if (dead_lin[h]) continue;
                            if (hit[h]) ls[f][h]++; else lu[f][h]++;
                        }
                    } else {
                        for (int h = 0; h < 32; ++h) if (!dead_lin[h]) lunk[f][h]++;
                    }
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int f = 0; f < 16; ++f) {
            eisen_mod4_sat[f] += le[f];
            for (int h = 0; h < 32; ++h) {
                sat_cnt[f][h] += ls[f][h]; unsat_cnt[f][h] += lu[f][h]; unk_cnt[f][h] += lunk[f][h];
            }
        }
    };

    vector<thread> threads;
    for (int t = 0; t < 4; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    int total_eisen_lifts = 0;
    for (int f = 0; f < 16; ++f) total_eisen_lifts += eisen_mod4_sat[f];
    assert(total_eisen_lifts == 0);
    printf("2-EISENSTEIN MOD-4 QUINTICS (16 classes, f0=1): %d / %d rank-11 lifts (assert == 0 PASS)\n",
           total_eisen_lifts, 16 * (int)all_bases.size());

    map<tuple<int,int,int>, int> summary;
    int zero_total = 0;
    for (int f = 0; f < 16; ++f)
        for (int h = 0; h < 32; ++h) {
            summary[{sat_cnt[f][h], unsat_cnt[f][h], unk_cnt[f][h]}]++;
            if (sat_cnt[f][h] == 0 && unk_cnt[f][h] == 0) zero_total++;
        }
    printf("=== COMPLETE SUMMARY ACROSS ALL 512 MOD-4-LIFTABLE MOD-8 QUINTICS ===\n");
    for (auto& [k, cnt] : summary) {
        auto [s, u, unk] = k;
        printf("  (SAT=%5d, UNSAT=%5d, UNK=%5d) : %3d classes\n", s, u, unk, cnt);
    }
    printf("\nTOTAL MOD-8 RANK-JUMP CLASSES (SAT=0, UNK=0): %d / 512\n", zero_total);
    assert(zero_total == 0);
    assert(summary.size() == 6);
    assert((summary[{1379, 14055, 0}] == 64));
    assert((summary[{5379, 10055, 0}] == 64));
    assert((summary[{5427, 10007, 0}] == 256));
    assert((summary[{13951, 1483, 0}] == 16));
    assert((summary[{14858, 576, 0}] == 16));
    assert((summary[{15434, 0, 0}] == 96));
    if (zero_total > 0) {
        printf("\n=== FIRST 30 PROVABLY MOD-8 RANK-JUMPING QUINTICS (R_{Z/4}=11 < 12 <= R_{Z/8}!!) ===\n");
        int shown = 0;
        for (int f = 0; f < 16; ++f)
            for (int h = 0; h < 32; ++h)
                if (sat_cnt[f][h] == 0 && unk_cnt[f][h] == 0 && shown < 30) {
                    printf("  f=(0,%d,%d,%d,%d) h=(%d,%d,%d,%d,%d): SAT=0 UNSAT=15434\n",
                           (f>>0)&1,(f>>1)&1,(f>>2)&1,(f>>3)&1,
                           (h>>0)&1,(h>>1)&1,(h>>2)&1,(h>>3)&1,(h>>4)&1);
                    shown++;
                }
    }
    return 0;
}
