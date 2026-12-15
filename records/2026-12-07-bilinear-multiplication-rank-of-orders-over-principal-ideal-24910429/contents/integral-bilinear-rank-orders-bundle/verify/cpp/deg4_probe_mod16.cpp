// Probe mod-16 liftability for key pure & general quartics across ALL 9,248 F2[y]/(y^4) decompositions!
// For each surviving mod-8 solution X1 = X1_base ^ x ^ y, checks exact mod-16 solvability:
//   E3(X1, X2*(X1)) in im(J) + im(L_{X1})  <=>  forall w in (im L_{X1})^perp, w^T E3(X1, X2*(X1)) == 0 (mod 2).
// Also inspects the exact polynomial dependence of w^T E3 on y in ker(L|_{V_rad})!
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <vector>

using namespace std;

static uint16_t R1_mat[225];
static uint8_t R1_a[225], R1_b[225];
static int nr1 = 0;

struct Tensor4 { int64_t t[4][4][4]; };

static Tensor4 poly_tensor(array<int64_t, 4> red) {
    Tensor4 T{};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            int64_t v[8] = {0};
            v[i + j] = 1;
            for (int d = 7; d >= 4; --d) {
                if (v[d]) {
                    int64_t c = v[d]; v[d] = 0;
                    for (int k = 0; k < 4; ++k) v[d - 4 + k] += c * red[k];
                }
            }
            for (int k = 0; k < 4; ++k) T.t[i][j][k] = v[k];
        }
    }
    return T;
}

static inline int eq_idx(int i, int j, int k) { return (i * 4 + j) * 4 + k; }

static array<uint8_t, 8> solve_c_y4(const array<int, 8>& dec) {
    uint16_t slice[4] = {0, 0, 0, 0};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i + j < 4) slice[i + j] |= (1u << (i * 4 + j));
    uint16_t rows[16];
    for (int e = 0; e < 16; ++e) {
        uint16_t row = 0;
        for (int r = 0; r < 8; ++r)
            if ((R1_mat[dec[r]] >> e) & 1) row |= (1u << r);
        for (int k = 0; k < 4; ++k)
            if ((slice[k] >> e) & 1) row |= (1u << (8 + k));
        rows[e] = row;
    }
    int ri = 0;
    for (int col = 0; col < 8; ++col) {
        int p = -1;
        for (int r = ri; r < 16; ++r) if ((rows[r] >> col) & 1) { p = r; break; }
        assert(p >= 0);
        swap(rows[ri], rows[p]);
        for (int r = 0; r < 16; ++r)
            if (r != ri && ((rows[r] >> col) & 1)) rows[r] ^= rows[ri];
        ri++;
    }
    array<uint8_t, 8> C{};
    for (int r = 0; r < 8; ++r) C[r] = (rows[r] >> 8) & 0xF;
    return C;
}

struct Vec96 {
    uint64_t lo = 0, hi = 0;
    bool get(int idx) const { return idx < 64 ? ((lo >> idx) & 1) : ((hi >> (idx - 64)) & 1); }
    void set(int idx) { if (idx < 64) lo |= (1ULL << idx); else hi |= (1ULL << (idx - 64)); }
    Vec96 operator^(const Vec96& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    Vec96& operator^=(const Vec96& o) { lo ^= o.lo; hi ^= o.hi; return *this; }
};

struct DecompAnalysis {
    array<uint8_t, 8> A, B, C;
    uint64_t cols[96];
    int rankJ;
    vector<uint64_t> coker;
    vector<Vec96> ker;
    int piv_bit[64];
    uint64_t piv_vec[64];
    Vec96 piv_comb[64];
    vector<Vec96> vw;
};

static DecompAnalysis analyze_jacobian(const array<int, 8>& dec) {
    DecompAnalysis D;
    D.C = solve_c_y4(dec);
    for (int r = 0; r < 8; ++r) { D.A[r] = R1_a[dec[r]]; D.B[r] = R1_b[dec[r]]; }
    for (int r = 0; r < 8; ++r) {
        int base = 12 * r;
        uint8_t a = D.A[r], b = D.B[r], c = D.C[r];
        for (int t = 0; t < 4; ++t) {
            uint64_t col = 0;
            for (int j = 0; j < 4; ++j) if ((b >> j) & 1)
                for (int k = 0; k < 4; ++k) if ((c >> k) & 1)
                    col ^= (1ULL << eq_idx(t, j, k));
            D.cols[base + t] = col;
        }
        for (int t = 0; t < 4; ++t) {
            uint64_t col = 0;
            for (int i = 0; i < 4; ++i) if ((a >> i) & 1)
                for (int k = 0; k < 4; ++k) if ((c >> k) & 1)
                    col ^= (1ULL << eq_idx(i, t, k));
            D.cols[base + 4 + t] = col;
        }
        for (int t = 0; t < 4; ++t) {
            uint64_t col = 0;
            for (int i = 0; i < 4; ++i) if ((a >> i) & 1)
                for (int j = 0; j < 4; ++j) if ((b >> j) & 1)
                    col ^= (1ULL << eq_idx(i, j, t));
            D.cols[base + 8 + t] = col;
        }
    }
    for (int b = 0; b < 64; ++b) { D.piv_bit[b] = -1; D.piv_vec[b] = 0; D.piv_comb[b] = {}; }
    D.rankJ = 0;
    for (int v = 0; v < 96; ++v) {
        uint64_t cur = D.cols[v];
        Vec96 comb; comb.set(v);
        bool inserted = false;
        while (cur) {
            int h = 63 - __builtin_clzll(cur);
            if (D.piv_bit[h] >= 0) { cur ^= D.piv_vec[h]; comb ^= D.piv_comb[h]; }
            else { D.piv_bit[h] = v; D.piv_vec[h] = cur; D.piv_comb[h] = comb; D.rankJ++; inserted = true; break; }
        }
        if (!inserted) D.ker.push_back(comb);
    }
    uint64_t rref[64];
    for (int b = 0; b < 64; ++b) rref[b] = D.piv_vec[b];
    for (int b = 0; b < 64; ++b) if (D.piv_bit[b] >= 0)
        for (int b2 = b + 1; b2 < 64; ++b2)
            if (D.piv_bit[b2] >= 0 && ((rref[b2] >> b) & 1)) rref[b2] ^= rref[b];
    for (int f = 0; f < 64; ++f) {
        if (D.piv_bit[f] >= 0) continue;
        uint64_t w = (1ULL << f);
        for (int b = 0; b < 64; ++b)
            if (D.piv_bit[b] >= 0 && ((rref[b] >> f) & 1)) w |= (1ULL << b);
        D.coker.push_back(w);
        Vec96 vw;
        for (int v = 0; v < 96; ++v) {
            int dot = __builtin_popcountll(w & D.cols[v]);
            if ((dot >> 1) & 1) vw.set(v);
        }
        D.vw.push_back(vw);
    }
    return D;
}

static void eval_F_mod(const DecompAnalysis& D, const Vec96& X1, const Vec96& X2, const Tensor4& T, int64_t out[64]) {
    memset(out, 0, 64 * sizeof(int64_t));
    for (int r = 0; r < 8; ++r) {
        int base = 12 * r;
        int64_t a[4], b[4], c[4];
        for (int t = 0; t < 4; ++t) {
            a[t] = ((D.A[r] >> t) & 1) + 2 * (int)X1.get(base + t) + 4 * (int)X2.get(base + t);
            b[t] = ((D.B[r] >> t) & 1) + 2 * (int)X1.get(base + 4 + t) + 4 * (int)X2.get(base + 4 + t);
            c[t] = ((D.C[r] >> t) & 1) + 2 * (int)X1.get(base + 8 + t) + 4 * (int)X2.get(base + 8 + t);
        }
        for (int i = 0; i < 4; ++i) if (a[i])
            for (int j = 0; j < 4; ++j) if (b[j])
                for (int k = 0; k < 4; ++k) if (c[k])
                    out[eq_idx(i, j, k)] += a[i] * b[j] * c[k];
    }
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                out[eq_idx(i, j, k)] -= T.t[i][j][k];
}

static bool solve_J(const DecompAnalysis& D, uint64_t rhs, Vec96& sol) {
    uint64_t cur = rhs;
    sol = {};
    while (cur) {
        int h = 63 - __builtin_clzll(cur);
        if (D.piv_bit[h] >= 0) { cur ^= D.piv_vec[h]; sol ^= D.piv_comb[h]; }
        else return false;
    }
    return true;
}

static vector<vector<uint64_t>> compute_polar(const DecompAnalysis& D) {
    int m = (int)D.coker.size();
    int d = (int)D.ker.size();
    vector<vector<uint64_t>> B(m, vector<uint64_t>(d, 0));
    uint8_t ka[48][8], kb[48][8], kc[48][8];
    for (int t = 0; t < d; ++t)
        for (int r = 0; r < 8; ++r) {
            int base = 12 * r;
            uint8_t a = 0, b = 0, c = 0;
            for (int x = 0; x < 4; ++x) {
                if (D.ker[t].get(base + x)) a |= (1u << x);
                if (D.ker[t].get(base + 4 + x)) b |= (1u << x);
                if (D.ker[t].get(base + 8 + x)) c |= (1u << x);
            }
            ka[t][r] = a; kb[t][r] = b; kc[t][r] = c;
        }
    for (int wi = 0; wi < m; ++wi) {
        uint64_t w = D.coker[wi];
        uint8_t M1[8][4], M2[8][4], M3[8][4];
        for (int r = 0; r < 8; ++r) {
            uint8_t a0 = D.A[r], b0 = D.B[r], c0 = D.C[r];
            for (int x = 0; x < 4; ++x) M1[r][x] = M2[r][x] = M3[r][x] = 0;
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    for (int k = 0; k < 4; ++k)
                        if ((w >> eq_idx(i, j, k)) & 1) {
                            if ((a0 >> i) & 1) M1[r][j] ^= (1u << k);
                            if ((b0 >> j) & 1) M2[r][i] ^= (1u << k);
                            if ((c0 >> k) & 1) M3[r][i] ^= (1u << j);
                        }
        }
        auto eval_mat = [](const uint8_t M[4], uint8_t u, uint8_t v) -> int {
            uint8_t acc = 0;
            for (int i = 0; i < 4; ++i) if ((u >> i) & 1) acc ^= M[i];
            return __builtin_popcount(acc & v) & 1;
        };
        for (int t = 0; t < d; ++t)
            for (int u = t + 1; u < d; ++u) {
                int s = 0;
                for (int r = 0; r < 8; ++r) {
                    s ^= eval_mat(M1[r], kb[t][r], kc[u][r]) ^ eval_mat(M1[r], kb[u][r], kc[t][r]);
                    s ^= eval_mat(M2[r], ka[t][r], kc[u][r]) ^ eval_mat(M2[r], ka[u][r], kc[t][r]);
                    s ^= eval_mat(M3[r], ka[t][r], kb[u][r]) ^ eval_mat(M3[r], ka[u][r], kb[t][r]);
                }
                if (s) { B[wi][t] |= (1ULL << u); B[wi][u] |= (1ULL << t); }
            }
    }
    return B;
}

static void compute_L_base(const DecompAnalysis& D, const Vec96& X1, uint64_t Lmat[16]) {
    int m = (int)D.coker.size();
    int d = (int)D.ker.size();
    uint8_t x1a[8], x1b[8], x1c[8];
    for (int r = 0; r < 8; ++r) {
        int base = 12 * r;
        uint8_t a = 0, b = 0, c = 0;
        for (int x = 0; x < 4; ++x) {
            if (X1.get(base + x)) a |= (1u << x);
            if (X1.get(base + 4 + x)) b |= (1u << x);
            if (X1.get(base + 8 + x)) c |= (1u << x);
        }
        x1a[r] = a; x1b[r] = b; x1c[r] = c;
    }
    uint8_t ka[48][8], kb[48][8], kc[48][8];
    for (int t = 0; t < d; ++t)
        for (int r = 0; r < 8; ++r) {
            int base = 12 * r;
            uint8_t a = 0, b = 0, c = 0;
            for (int x = 0; x < 4; ++x) {
                if (D.ker[t].get(base + x)) a |= (1u << x);
                if (D.ker[t].get(base + 4 + x)) b |= (1u << x);
                if (D.ker[t].get(base + 8 + x)) c |= (1u << x);
            }
            ka[t][r] = a; kb[t][r] = b; kc[t][r] = c;
        }
    for (int wi = 0; wi < m; ++wi) {
        uint64_t w = D.coker[wi];
        uint8_t M1[8][4], M2[8][4], M3[8][4];
        for (int r = 0; r < 8; ++r) {
            uint8_t a0 = D.A[r], b0 = D.B[r], c0 = D.C[r];
            for (int x = 0; x < 4; ++x) M1[r][x] = M2[r][x] = M3[r][x] = 0;
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    for (int k = 0; k < 4; ++k)
                        if ((w >> eq_idx(i, j, k)) & 1) {
                            if ((a0 >> i) & 1) M1[r][j] ^= (1u << k);
                            if ((b0 >> j) & 1) M2[r][i] ^= (1u << k);
                            if ((c0 >> k) & 1) M3[r][i] ^= (1u << j);
                        }
        }
        auto eval_mat = [](const uint8_t M[4], uint8_t u, uint8_t v) -> int {
            uint8_t acc = 0;
            for (int i = 0; i < 4; ++i) if ((u >> i) & 1) acc ^= M[i];
            return __builtin_popcount(acc & v) & 1;
        };
        uint64_t row = 0;
        for (int t = 0; t < d; ++t) {
            int s = (__builtin_popcountll(D.vw[wi].lo & D.ker[t].lo) + __builtin_popcountll(D.vw[wi].hi & D.ker[t].hi)) & 1;
            for (int r = 0; r < 8; ++r) {
                s ^= eval_mat(M1[r], x1b[r], kc[t][r]) ^ eval_mat(M1[r], kb[t][r], x1c[r]);
                s ^= eval_mat(M2[r], x1a[r], kc[t][r]) ^ eval_mat(M2[r], ka[t][r], x1c[r]);
                s ^= eval_mat(M3[r], x1a[r], kb[t][r]) ^ eval_mat(M3[r], ka[t][r], x1b[r]);
            }
            if (s) row |= (1ULL << t);
        }
        Lmat[wi] = row;
    }
}

// Given X1 solving mod 8 for T, check if (X1, some X2, some X3) solves mod 16!
// If yes, return true and fill X2_sol, X3_sol (and verify 64/64 mod 16!).
// Also return the exact left-kernel (im L_{X1})^perp basis (as bitmasks over coker) and defect bitmask!
static bool check_mod16_for_X1(
    const DecompAnalysis& D, const Vec96& X1, const uint64_t Lmat[16], const Tensor4& T,
    Vec96& X2_out, Vec96& X3_out, uint32_t& defect_out, int& n_leftker
) {
    int m = (int)D.coker.size();
    int d = (int)D.ker.size();
    Vec96 zero;
    int64_t F[64];
    eval_F_mod(D, X1, zero, T, F);
    uint64_t E2 = 0;
    for (int e = 0; e < 64; ++e) { assert((F[e] & 3) == 0); if ((F[e] >> 2) & 1) E2 |= (1ULL << e); }
    Vec96 X2_base;
    bool ok8 = solve_J(D, E2, X2_base);
    assert(ok8);

    eval_F_mod(D, X1, X2_base, T, F);
    uint64_t E3 = 0;
    for (int e = 0; e < 64; ++e) { assert((F[e] & 7) == 0); if ((F[e] >> 3) & 1) E3 |= (1ULL << e); }

    uint32_t targ = 0;
    for (int wi = 0; wi < m; ++wi)
        if (__builtin_popcountll(D.coker[wi] & E3) & 1) targ |= (1u << wi);

    // Check if targ is in column space of Lmat (columns t=0..d-1, vectors in F2^m)!
    uint32_t col_piv[16] = {0};
    uint64_t col_comb[16] = {0};
    int rk = 0;
    for (int t = 0; t < d; ++t) {
        uint32_t c = 0;
        for (int wi = 0; wi < m; ++wi) if ((Lmat[wi] >> t) & 1) c |= (1u << wi);
        uint64_t comb = (1ULL << t);
        while (c) {
            int h = 31 - __builtin_clz(c);
            if (col_piv[h]) { c ^= col_piv[h]; comb ^= col_comb[h]; }
            else { col_piv[h] = c; col_comb[h] = comb; rk++; break; }
        }
    }
    n_leftker = m - rk;

    uint32_t rem = targ;
    uint64_t zmask = 0;
    for (int h = m - 1; h >= 0; --h) {
        if (col_piv[h] && ((rem >> h) & 1)) { rem ^= col_piv[h]; zmask ^= col_comb[h]; }
    }
    defect_out = rem;
    if (rem != 0) return false;

    // Reconstruct X2 = X2_base ^ Z2 and X3!
    Vec96 X2 = X2_base;
    for (int t = 0; t < d; ++t) if ((zmask >> t) & 1) X2 ^= D.ker[t];
    eval_F_mod(D, X1, X2, T, F);
    uint64_t E3b = 0;
    for (int e = 0; e < 64; ++e) { assert((F[e] & 7) == 0); if ((F[e] >> 3) & 1) E3b |= (1ULL << e); }
    Vec96 X3;
    bool ok16 = solve_J(D, E3b, X3);
    assert(ok16);
    // Double-check mod 16 directly!
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k) {
                int64_t sum = 0;
                for (int r = 0; r < 8; ++r) {
                    int base = 12 * r;
                    int64_t a = ((D.A[r]>>i)&1) + 2*X1.get(base+i) + 4*X2.get(base+i) + 8*X3.get(base+i);
                    int64_t b = ((D.B[r]>>j)&1) + 2*X1.get(base+4+j) + 4*X2.get(base+4+j) + 8*X3.get(base+4+j);
                    int64_t c = ((D.C[r]>>k)&1) + 2*X1.get(base+8+k) + 4*X2.get(base+8+k) + 8*X3.get(base+8+k);
                    sum += a * b * c;
                }
                assert(((sum - T.t[i][j][k]) & 15) == 0);
            }
    X2_out = X2; X3_out = X3;
    return true;
}

int main(int argc, char** argv) {
    const char* data_path = (argc >= 2) ? argv[1] : "verify/data/y4_K8.txt";
    for (unsigned a = 1; a < 16; ++a)
        for (unsigned b = 1; b < 16; ++b) {
            uint16_t m = 0;
            for (int i = 0; i < 4; ++i) if ((a >> i) & 1)
                for (int j = 0; j < 4; ++j) if ((b >> j) & 1)
                    m |= (1u << (i * 4 + j));
            R1_mat[nr1] = m; R1_a[nr1] = a; R1_b[nr1] = b; nr1++;
        }

    vector<array<int, 8>> decomps;
    {
        ifstream fin(data_path);
        assert(fin.good());
        array<int, 8> arr;
        while (fin >> arr[0] >> arr[1] >> arr[2] >> arr[3] >> arr[4] >> arr[5] >> arr[6] >> arr[7])
            decomps.push_back(arr);
    }

    // Target list: pure quartics y^4 - m (m mod 16) + key general quartics!
    // Remember for odd m: y = z+1 => (z+1)^4 - m = z^4 + 4z^3 + 6z^2 + 4z + (1-m) = 0
    // => z^4 = (m-1) - 4z - 6z^2 - 4z^3 (mod 16) = (m-1) + 12z + 10z^2 + 12z^3 (mod 16)!
    struct Target { string name; array<int64_t, 4> red; };
    vector<Target> targets = {
        {"y^4 = 0 (control)",      {0, 0, 0, 0}},
        {"y^4 = 4",                {4, 0, 0, 0}},
        {"y^4 = 8",                {8, 0, 0, 0}},
        {"y^4 = 12",               {12, 0, 0, 0}},
        {"y^4 = 1 (shifted)",      {0, 12, 10, 12}},
        {"y^4 = 5 (shifted)",      {4, 12, 10, 12}},
        {"y^4 = 9 (shifted)",      {8, 12, 10, 12}},
        {"y^4 = 13 (shifted)",     {12, 12, 10, 12}},
        {"y^4 = 2y",               {0, 2, 0, 0}},
        {"y^4 = 2y + 4",           {4, 2, 0, 0}},
        {"y^4 = 2y + 8",           {8, 2, 0, 0}},
        {"y^4 = 2y^2",             {0, 0, 2, 0}},
        {"y^4 = 2y^2 + 4",         {4, 0, 2, 0}},
        {"y^4 = 2y^2 + 8",         {8, 0, 2, 0}},
        {"y^4 = 2y^3 + 4",         {4, 0, 0, 2}},
    };

    // Wait: let's test BOTH:
    // 1. Sampling random x in mod-8 solutions AND random y in ker(L|_{V_rad}) across ALL 9,248 decomps (or first 500 -> then ALL 9248 if 0 found!)
    mt19937_64 rng(42);

    for (auto& tgt : targets) {
        Tensor4 T = poly_tensor(tgt.red);
        int found_decomps = 0;
        int checked_decomps = 0;
        int mod8_sat_decomps = 0;
        int first_found_idx = -1;
        int total_mod8_samples_tested = 0;

        for (size_t idx = 0; idx < decomps.size(); ++idx) {
            DecompAnalysis D = analyze_jacobian(decomps[idx]);
            int m = (int)D.coker.size();
            int d = (int)D.ker.size();
            Vec96 X1_base;
            Vec96 zero;
            int64_t F0[64];
            eval_F_mod(D, zero, zero, T, F0);
            uint64_t rhs4 = 0;
            for (int e = 0; e < 64; ++e) if ((F0[e] >> 1) & 1) rhs4 |= (1ULL << e);
            if (!solve_J(D, rhs4, X1_base)) continue;

            auto B = compute_polar(D);
            uint64_t row_piv[64] = {0};
            int dim_veff = 0;
            for (int wi = 0; wi < m; ++wi)
                for (int t = 0; t < d; ++t) {
                    uint64_t v = B[wi][t];
                    while (v) {
                        int h = 63 - __builtin_clzll(v);
                        if (row_piv[h]) v ^= row_piv[h];
                        else { row_piv[h] = v; dim_veff++; break; }
                    }
                }
            uint64_t rref_row[64];
            memcpy(rref_row, row_piv, sizeof rref_row);
            for (int b = 0; b < d; ++b) if (rref_row[b])
                for (int b2 = b + 1; b2 < d; ++b2)
                    if (rref_row[b2] && ((rref_row[b2] >> b) & 1)) rref_row[b2] ^= rref_row[b];
            vector<uint64_t> rad_basis;
            vector<int> eff_col;
            for (int b = 0; b < d; ++b) {
                if (rref_row[b]) eff_col.push_back(b);
                else {
                    uint64_t v = (1ULL << b);
                    for (int p = 0; p < d; ++p)
                        if (rref_row[p] && ((rref_row[p] >> b) & 1)) v |= (1ULL << p);
                    rad_basis.push_back(v);
                }
            }

            auto eval_E2 = [&](const Vec96& x1) -> uint64_t {
                int64_t F[64];
                eval_F_mod(D, x1, zero, T, F);
                uint64_t E2 = 0;
                for (int e = 0; e < 64; ++e) if ((F[e] >> 2) & 1) E2 |= (1ULL << e);
                return E2;
            };
            uint64_t E2_0 = eval_E2(X1_base);
            uint32_t c0_mask = 0;
            for (int wi = 0; wi < m; ++wi)
                if (__builtin_popcountll(D.coker[wi] & E2_0) & 1) c0_mask |= (1u << wi);
            uint64_t L_mask[16] = {0};
            for (int t = 0; t < d; ++t) {
                uint64_t E2_t = eval_E2(X1_base ^ D.ker[t]);
                uint64_t diff = E2_0 ^ E2_t;
                for (int wi = 0; wi < m; ++wi)
                    if (__builtin_popcountll(D.coker[wi] & diff) & 1) L_mask[wi] |= (1ULL << t);
            }

            // Compute S_lin and kernel of L|_{V_rad} directly via eval_E2(X1_base ^ Rv)!
            uint32_t slin_piv[16] = {0};
            uint64_t slin_comb[16] = {0};
            vector<uint64_t> rad_ker;
            for (uint64_t rv : rad_basis) {
                Vec96 Rv;
                for (int t = 0; t < d; ++t) if ((rv >> t) & 1) Rv ^= D.ker[t];
                uint64_t E2_rv = eval_E2(X1_base ^ Rv);
                uint64_t diff = E2_0 ^ E2_rv;
                uint32_t img_v = 0;
                for (int wi = 0; wi < m; ++wi)
                    if (__builtin_popcountll(D.coker[wi] & diff) & 1) img_v |= (1u << wi);
                uint64_t comb = rv;
                bool ins = false;
                while (img_v) {
                    int hb = 31 - __builtin_clz(img_v);
                    if (slin_piv[hb]) { img_v ^= slin_piv[hb]; comb ^= slin_comb[hb]; }
                    else { slin_piv[hb] = img_v; slin_comb[hb] = comb; ins = true; break; }
                }
                if (!ins) rad_ker.push_back(comb);
            }
            uint32_t slin_rref[16];
            memcpy(slin_rref, slin_piv, sizeof slin_rref);
            for (int b = 0; b < m; ++b) if (slin_rref[b])
                for (int b2 = b + 1; b2 < m; ++b2)
                    if (slin_rref[b2] && ((slin_rref[b2] >> b) & 1)) slin_rref[b2] ^= slin_rref[b];
            auto canon_mod_slin = [&](uint32_t v) -> uint32_t {
                for (int b = m - 1; b >= 0; --b)
                    if (slin_rref[b] && ((v >> b) & 1)) v ^= slin_rref[b];
                return v;
            };
            auto solve_slin = [&](uint32_t v) -> uint64_t {
                uint64_t comb = 0;
                for (int b = m - 1; b >= 0; --b)
                    if (slin_piv[b] && ((v >> b) & 1)) { v ^= slin_piv[b]; comb ^= slin_comb[b]; }
                assert(v == 0);
                return comb;
            };

            uint32_t lin_eff[20] = {0}, lin_eff_raw[20] = {0};
            uint32_t quad_eff[20][20] = {}, quad_eff_raw[20][20] = {};
            for (int a = 0; a < dim_veff; ++a) {
                int ca = eff_col[a];
                uint32_t lm = 0;
                for (int wi = 0; wi < m; ++wi) if ((L_mask[wi] >> ca) & 1) lm |= (1u << wi);
                lin_eff_raw[a] = lm;
                lin_eff[a] = canon_mod_slin(lm);
                for (int b = 0; b < dim_veff; ++b) {
                    if (a == b) continue;
                    int cb = eff_col[b];
                    uint32_t qm = 0;
                    for (int wi = 0; wi < m; ++wi) if ((B[wi][ca] >> cb) & 1) qm |= (1u << wi);
                    quad_eff_raw[a][b] = qm;
                    quad_eff[a][b] = canon_mod_slin(qm);
                }
            }

            uint64_t cur_L[16];
            compute_L_base(D, X1_base, cur_L);
            uint64_t B_eff[20][16];
            for (int a = 0; a < dim_veff; ++a)
                for (int wi = 0; wi < m; ++wi)
                    B_eff[a][wi] = B[wi][eff_col[a]];

            uint32_t cur_x = 0, cur_val = canon_mod_slin(c0_mask), cur_raw = c0_mask;
            bool dec_sat8 = false;
            bool dec_sat16 = false;
            int x_tested = 0;

            auto try_current_x = [&]() {
                if (cur_val != 0) return;
                dec_sat8 = true;
                if (dec_sat16 || x_tested >= 16) return;
                x_tested++;
                uint64_t zrad = solve_slin(cur_raw);
                uint64_t zbase = zrad;
                for (int a = 0; a < dim_veff; ++a) if ((cur_x >> a) & 1) zbase ^= (1ULL << eff_col[a]);
                // Test y=0 and 15 random shifts in rad_ker!
                int rk_sz = (int)rad_ker.size();
                for (int tr = 0; tr < 16 && !dec_sat16; ++tr) {
                    uint64_t zfull = zbase;
                    if (tr > 0 && rk_sz > 0) {
                        uint64_t rbits = rng();
                        for (int j = 0; j < rk_sz; ++j) if ((rbits >> (j & 63)) & 1) zfull ^= rad_ker[j];
                    }
                    Vec96 X1_sol = X1_base;
                    for (int t = 0; t < d; ++t) if ((zfull >> t) & 1) X1_sol ^= D.ker[t];
                    Vec96 X2, X3;
                    uint32_t def;
                    int nlk;
                    total_mod8_samples_tested++;
                    if (check_mod16_for_X1(D, X1_sol, cur_L, T, X2, X3, def, nlk)) {
                        dec_sat16 = true;
                    }
                }
            };

            try_current_x();
            uint32_t total = (1u << dim_veff);
            for (uint32_t step = 1; step < total; ++step) {
                int bit = __builtin_ctz(step);
                uint32_t delta = lin_eff[bit], delta_raw = lin_eff_raw[bit];
                uint32_t mask = cur_x;
                while (mask) {
                    int b = __builtin_ctz(mask);
                    delta ^= quad_eff[bit][b];
                    delta_raw ^= quad_eff_raw[bit][b];
                    mask &= mask - 1;
                }
                cur_x ^= (1u << bit);
                cur_val ^= delta;
                cur_raw ^= delta_raw;
                for (int wi = 0; wi < m; ++wi) cur_L[wi] ^= B_eff[bit][wi];
                if (!dec_sat16 && x_tested < 16) try_current_x();
                else if (!dec_sat8 && cur_val == 0) dec_sat8 = true;
            }
            if (dec_sat8) mod8_sat_decomps++;
            if (dec_sat16) {
                found_decomps++;
                if (first_found_idx < 0) first_found_idx = (int)idx;
            }
            checked_decomps++;
            // Stop early if we already found a verified mod-16 witness? Wait: no, let's check first 300 if found, or ALL 9248 if NOT found!
            if (found_decomps >= 5) break;
        }
        printf("  %-22s: checked=%4d  mod8_sat=%4d  mod16_FOUND=%4d (first=%d, samples=%d)\n",
               tgt.name.c_str(), checked_decomps, mod8_sat_decomps, found_decomps, first_found_idx, total_mod8_samples_tested);
        fflush(stdout);
        assert(found_decomps == 5);
    }
    return 0;
}
