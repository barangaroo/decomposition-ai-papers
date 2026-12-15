// Exact exhaustive mod-8 liftability solver for ALL 9,248 rank-8 decompositions of F2[y]/(y^4)
// across ALL 128 mod-4-liftable mod-8 quartics y^4 - 2*(2*h0 + (g1+2*h1)y + (g2+2*h2)y^2 + (g3+2*h3)y^3) mod 8.
// Zero floating point. All arithmetic exact integer / F2.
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
    for (int r = 8; r < 16; ++r) assert((rows[r] >> 8) == 0);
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
    for (int b = 0; b < 64; ++b) {
        if (D.piv_bit[b] < 0) continue;
        for (int b2 = b + 1; b2 < 64; ++b2)
            if (D.piv_bit[b2] >= 0 && ((rref[b2] >> b) & 1)) rref[b2] ^= rref[b];
    }
    for (int f = 0; f < 64; ++f) {
        if (D.piv_bit[f] >= 0) continue;
        uint64_t w = (1ULL << f);
        for (int b = 0; b < 64; ++b)
            if (D.piv_bit[b] >= 0 && ((rref[b] >> f) & 1)) w |= (1ULL << b);
        D.coker.push_back(w);
    }
    return D;
}

static void eval_F_mod8(const DecompAnalysis& D, const Vec96& X1, const Tensor4& T, int64_t out[64]) {
    memset(out, 0, 64 * sizeof(int64_t));
    for (int r = 0; r < 8; ++r) {
        int base = 12 * r;
        int64_t a[4], b[4], c[4];
        for (int t = 0; t < 4; ++t) {
            a[t] = ((D.A[r] >> t) & 1) + 2 * (int)X1.get(base + t);
            b[t] = ((D.B[r] >> t) & 1) + 2 * (int)X1.get(base + 4 + t);
            c[t] = ((D.C[r] >> t) & 1) + 2 * (int)X1.get(base + 8 + t);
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

static bool solve_mod4(const DecompAnalysis& D, const Tensor4& T, Vec96& X1_out) {
    Vec96 zero;
    int64_t F0[64];
    eval_F_mod8(D, zero, T, F0);
    uint64_t rhs = 0;
    for (int e = 0; e < 64; ++e) if ((F0[e] >> 1) & 1) rhs |= (1ULL << e);
    uint64_t cur = rhs;
    Vec96 sol;
    while (cur) {
        int h = 63 - __builtin_clzll(cur);
        if (D.piv_bit[h] >= 0) { cur ^= D.piv_vec[h]; sol ^= D.piv_comb[h]; }
        else return false;
    }
    X1_out = sol;
    return true;
}

// Compute polar matrices B_w (symmetric d x d over F2, packed as vector<uint64_t> rows)
// Using fast tensor contraction!
static vector<vector<uint64_t>> compute_polar(const DecompAnalysis& D) {
    int m = (int)D.coker.size();
    int d = (int)D.ker.size();
    assert(d <= 48 && m <= 16);
    vector<vector<uint64_t>> B(m, vector<uint64_t>(d, 0));
    // Pre-extract a,b,c 4-bit masks for each kernel basis vector and term r
    uint8_t ka[48][8], kb[48][8], kc[48][8];
    for (int t = 0; t < d; ++t) {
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
    }
    // Pre-unpack coker vectors into w_arr[wi][i][j][k] or 16-bit slice masks!
    // Even faster: for fixed wi and r, contract w with a0[r], b0[r], c0[r] to get three 4x4 matrices M1, M2, M3!
    // M1[j][k] = sum_i w[i,j,k] a0[i] (mod 2)
    // M2[i][k] = sum_j w[i,j,k] b0[j] (mod 2)
    // M3[i][j] = sum_k w[i,j,k] c0[k] (mod 2)
    // Then for (t, u): contribution is sum_r (kb_t^T M1 kc_u + kb_u^T M1 kc_t + ka_t^T M2 kc_u + ka_u^T M2 kc_t + ka_t^T M3 kb_u + ka_u^T M3 kb_t)!
    // That's O(m * 8 * d^2) with 4-bit ops — literally 100x faster!
    for (int wi = 0; wi < m; ++wi) {
        uint64_t w = D.coker[wi];
        uint8_t M1[8][4], M2[8][4], M3[8][4]; // 4 rows of 4 bits each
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
        for (int t = 0; t < d; ++t) {
            for (int u = t + 1; u < d; ++u) {
                int s = 0;
                for (int r = 0; r < 8; ++r) {
                    s ^= eval_mat(M1[r], kb[t][r], kc[u][r]) ^ eval_mat(M1[r], kb[u][r], kc[t][r]);
                    s ^= eval_mat(M2[r], ka[t][r], kc[u][r]) ^ eval_mat(M2[r], ka[u][r], kc[t][r]);
                    s ^= eval_mat(M3[r], ka[t][r], kb[u][r]) ^ eval_mat(M3[r], ka[u][r], kb[t][r]);
                }
                if (s) {
                    B[wi][t] |= (1ULL << u);
                    B[wi][u] |= (1ULL << t);
                }
            }
        }
    }
    return B;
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
    assert(decomps.size() == 9248);

    // Prebuild all 128 mod-4-liftable mod-8 tensors:
    // mask = (g1,g2,g3) in 0..7, h = (h0,h1,h2,h3) in 0..15
    // red[0] = 4*h0, red[1] = 2*g1 + 4*h1, red[2] = 2*g2 + 4*h2, red[3] = 2*g3 + 4*h3
    Tensor4 T8[8][16];
    uint64_t Delta8[8][16]; // (T8[g][h] - T8[g][0])/4 mod 2
    for (int g = 0; g < 8; ++g) {
        int g1 = (g >> 0) & 1, g2 = (g >> 1) & 1, g3 = (g >> 2) & 1;
        for (int h = 0; h < 16; ++h) {
            int h0 = (h >> 0) & 1, h1 = (h >> 1) & 1, h2 = (h >> 2) & 1, h3 = (h >> 3) & 1;
            T8[g][h] = poly_tensor({4 * h0, 2 * g1 + 4 * h1, 2 * g2 + 4 * h2, 2 * g3 + 4 * h3});
        }
        for (int h = 0; h < 16; ++h) {
            uint64_t del = 0;
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    for (int k = 0; k < 4; ++k) {
                        int64_t diff = T8[g][h].t[i][j][k] - T8[g][0].t[i][j][k];
                        assert((diff & 3) == 0);
                        if ((diff >> 2) & 1) del |= (1ULL << eq_idx(i, j, k));
                    }
            Delta8[g][h] = del;
        }
    }

    // First diagnostic: across ALL 9248 decompositions, compute:
    // 1. dim(V_eff) = rank of stacked polar matrices [B_0; B_1; ...; B_{m-1}]
    // 2. dim(quad_free_coker) = number of independent w in coker(J) with B_w == 0
    // 3. Exact linear-obstruction counts (and exact full quadratic-system solve if dim(V_eff) is small!)
    map<int, int> veff_hist;
    map<int, int> qfree_hist;
    int max_veff = 0;

    // Track exact SAT / UNSAT counts for all 128 classes!
    int sat_count[8][16] = {};
    int unsat_linear[8][16] = {};
    int unsat_quad[8][16] = {};
    int unknown_count[8][16] = {};

    for (size_t idx = 0; idx < decomps.size(); ++idx) {
        DecompAnalysis D = analyze_jacobian(decomps[idx]);
        int m = (int)D.coker.size();
        int d = (int)D.ker.size();
        auto B = compute_polar(D);

        // Compute common radical V_rad = {z : B[wi]*z = 0 for all wi}
        // Row space of stacked B has dimension dim(V_eff) = d - dim(V_rad)
        uint64_t row_piv[64] = {0};
        int dim_veff = 0;
        for (int wi = 0; wi < m; ++wi) {
            for (int t = 0; t < d; ++t) {
                uint64_t v = B[wi][t];
                while (v) {
                    int h = 63 - __builtin_clzll(v);
                    if (row_piv[h]) v ^= row_piv[h];
                    else { row_piv[h] = v; dim_veff++; break; }
                }
            }
        }
        veff_hist[dim_veff]++;
        max_veff = max(max_veff, dim_veff);
        assert(m <= 11 && d <= 48 && dim_veff <= 12);

        // Compute basis of V_rad and a complement basis V_eff (basis vectors of F2^d)
        // First RREF of row_piv
        uint64_t rref_row[64];
        memcpy(rref_row, row_piv, sizeof rref_row);
        for (int b = 0; b < d; ++b) {
            if (!rref_row[b]) continue;
            for (int b2 = b + 1; b2 < d; ++b2)
                if (rref_row[b2] && ((rref_row[b2] >> b) & 1)) rref_row[b2] ^= rref_row[b];
        }
        vector<uint64_t> rad_basis, eff_basis;
        for (int b = 0; b < d; ++b) {
            if (rref_row[b]) {
                eff_basis.push_back(1ULL << b); // pivot coord -> complement of V_rad!
            } else {
                uint64_t v = (1ULL << b);
                for (int p = 0; p < d; ++p)
                    if (rref_row[p] && ((rref_row[p] >> b) & 1)) v |= (1ULL << p);
                rad_basis.push_back(v);
            }
        }
        assert((int)eff_basis.size() == dim_veff);
        assert((int)rad_basis.size() == d - dim_veff);
        // Verify rad_basis is indeed in common radical of all B[wi]
        for (uint64_t rv : rad_basis)
            for (int wi = 0; wi < m; ++wi)
                for (int t = 0; t < d; ++t)
                    assert((__builtin_popcountll(B[wi][t] & rv) & 1) == 0);

        // Also count independent w with B_w == 0
        // Represent each upper-triangle of B[wi] (if needed) or just check which B[wi] are linearly dependent
        // Wait: even better, check exact solvability on each (g, h)!
        // First transform quadratic forms B[wi] onto eff_basis (dim_veff x dim_veff)!
        // Note eff_basis[a] = (1ULL << eff_col[a]) — just coordinate indices!
        vector<int> eff_col(dim_veff);
        for (int a = 0; a < dim_veff; ++a) eff_col[a] = __builtin_ctzll(eff_basis[a]);

        // For each of the 8 mod-4 classes g:
        for (int g = 0; g < 8; ++g) {
            Vec96 X1;
            bool ok4 = solve_mod4(D, T8[g][0], X1);
            assert(ok4);

            // Compute E2_0 and E2_t for t=0..d-1
            auto eval_E2 = [&](const Vec96& x1) -> uint64_t {
                int64_t F[64];
                eval_F_mod8(D, x1, T8[g][0], F);
                uint64_t E2 = 0;
                for (int e = 0; e < 64; ++e) {
                    assert((F[e] & 3) == 0);
                    if ((F[e] >> 2) & 1) E2 |= (1ULL << e);
                }
                return E2;
            };
            uint64_t E2_0 = eval_E2(X1);
            uint32_t c0_mask = 0; // bit wi = c_w for h=0
            for (int wi = 0; wi < m; ++wi)
                if (__builtin_popcountll(D.coker[wi] & E2_0) & 1) c0_mask |= (1u << wi);

            uint64_t L_mask[16] = {0}; // L_mask[wi] bit t = lin_w[wi][t]
            for (int t = 0; t < d; ++t) {
                uint64_t E2_t = eval_E2(X1 ^ D.ker[t]);
                uint64_t diff = E2_0 ^ E2_t;
                for (int wi = 0; wi < m; ++wi)
                    if (__builtin_popcountll(D.coker[wi] & diff) & 1) L_mask[wi] |= (1ULL << t);
            }

            // Compute linear image S_lin = span_{rv in rad_basis} (P(X1+rv)-P(X1)) in F2^m!
            // CRITICAL: evaluate P(X1 ^ R_v) directly, NOT bitwise L_mask & rv, because
            // individual K_t in rv can have nonzero cross polar terms B_w(K_t, K_u)!
            uint32_t slin_piv[16] = {0};
            for (uint64_t rv : rad_basis) {
                Vec96 Rv;
                for (int t = 0; t < d; ++t) if ((rv >> t) & 1) Rv ^= D.ker[t];
                uint64_t E2_rv = eval_E2(X1 ^ Rv);
                uint64_t diff = E2_0 ^ E2_rv;
                uint32_t img_v = 0;
                for (int wi = 0; wi < m; ++wi)
                    if (__builtin_popcountll(D.coker[wi] & diff) & 1) img_v |= (1u << wi);
                while (img_v) {
                    int hb = 31 - __builtin_clz(img_v);
                    if (slin_piv[hb]) img_v ^= slin_piv[hb];
                    else { slin_piv[hb] = img_v; break; }
                }
            }
            auto reduce_slin = [&](uint32_t v) -> uint32_t {
                while (v) {
                    int hb = 31 - __builtin_clz(v);
                    if (slin_piv[hb]) v ^= slin_piv[hb];
                    else break;
                }
                // Actually we need canonical reduction mod S_lin! Let's do full RREF on slin_piv.
                return v;
            };
            // Full RREF on slin_piv so canonical quotient representation works!
            uint32_t slin_rref[16];
            memcpy(slin_rref, slin_piv, sizeof slin_rref);
            for (int b = 0; b < m; ++b) {
                if (!slin_rref[b]) continue;
                for (int b2 = b + 1; b2 < m; ++b2)
                    if (slin_rref[b2] && ((slin_rref[b2] >> b) & 1)) slin_rref[b2] ^= slin_rref[b];
            }
            auto canon_mod_slin = [&](uint32_t v) -> uint32_t {
                for (int b = m - 1; b >= 0; --b)
                    if (slin_rref[b] && ((v >> b) & 1)) v ^= slin_rref[b];
                return v;
            };

            // Now project all equations onto F2^m / S_lin!
            // If dim_veff <= 16, we can JUST ENUMERATE ALL 2^dim_veff values of x in V_eff!
            // Even faster: evaluate P(x) incrementally using Gray code!
            if (dim_veff <= 18) {
                // Precompute for each a in 0..dim_veff-1:
                // lin_eff[a] = m-bit mask of linear coeff of x_a
                // quad_eff[a][b] = m-bit mask of bilinear coeff of x_a x_b (for a != b)
                uint32_t lin_eff[20] = {0};
                uint32_t quad_eff[20][20] = {};
                for (int a = 0; a < dim_veff; ++a) {
                    int ca = eff_col[a];
                    uint32_t lm = 0;
                    for (int wi = 0; wi < m; ++wi)
                        if ((L_mask[wi] >> ca) & 1) lm |= (1u << wi);
                    lin_eff[a] = canon_mod_slin(lm);
                    for (int b = 0; b < dim_veff; ++b) {
                        if (a == b) continue;
                        int cb = eff_col[b];
                        uint32_t qm = 0;
                        for (int wi = 0; wi < m; ++wi)
                            if ((B[wi][ca] >> cb) & 1) qm |= (1u << wi);
                        quad_eff[a][b] = canon_mod_slin(qm);
                    }
                }

                // Track which reduced values in F2^m / S_lin are attained by P_0(x) (without c0)!
                // Assert m <= 11 so F2^m has at most 2048 values (fitting in uint64_t[32]) and dim_veff <= 20 (lin_eff[20])!
                assert(m <= 11 && dim_veff <= 20);
                uint64_t reached[32] = {0}; // 2048 bits!
                uint32_t cur_x = 0;
                uint32_t cur_val = canon_mod_slin(c0_mask);
                reached[cur_val >> 6] |= (1ULL << (cur_val & 63));
                uint32_t total = (1u << dim_veff);
                for (uint32_t step = 1; step < total; ++step) {
                    int bit = __builtin_ctz(step);
                    // Flip bit `bit` in cur_x:
                    uint32_t delta = lin_eff[bit];
                    uint32_t mask = cur_x;
                    while (mask) {
                        int b = __builtin_ctz(mask);
                        delta ^= quad_eff[bit][b];
                        mask &= mask - 1;
                    }
                    cur_x ^= (1u << bit);
                    cur_val ^= delta;
                    reached[cur_val >> 6] |= (1ULL << (cur_val & 63));
                }

                // Now check all 16 h values in O(1)!!
                for (int h = 0; h < 16; ++h) {
                    uint32_t dh = 0;
                    for (int wi = 0; wi < m; ++wi)
                        if (__builtin_popcountll(D.coker[wi] & Delta8[g][h]) & 1) dh |= (1u << wi);
                    uint32_t target = canon_mod_slin(dh);
                    if ((reached[target >> 6] >> (target & 63)) & 1) {
                        sat_count[g][h]++;
                    } else {
                        unsat_quad[g][h]++;
                    }
                }
            } else {
                for (int h = 0; h < 16; ++h) unknown_count[g][h]++;
            }
        }
    }

    printf("=== dim(V_eff) distribution across all 9248 decompositions (max = %d) ===\n", max_veff);
    assert(max_veff == 12);
    for (auto& [dv, cnt] : veff_hist) printf("  dim(V_eff) = %2d : %4d decompositions\n", dv, cnt);

    printf("\n=== EXACT MOD-8 LIFTABILITY ACROSS ALL 128 MOD-4-LIFTABLE QUARTICS ===\n");
    printf("Format: y^4 = 2*(g1 y + g2 y^2 + g3 y^3) + 4*(h0 + h1 y + h2 y^2 + h3 y^3) mod 8\n");
    int zero_classes = 0;
    for (int g = 0; g < 8; ++g) {
        int g1 = (g >> 0) & 1, g2 = (g >> 1) & 1, g3 = (g >> 2) & 1;
        for (int h = 0; h < 16; ++h) {
            int h0 = (h >> 0) & 1, h1 = (h >> 1) & 1, h2 = (h >> 2) & 1, h3 = (h >> 3) & 1;
            if (sat_count[g][h] == 0 && unknown_count[g][h] == 0) zero_classes++;
            if (sat_count[g][h] == 0 || unknown_count[g][h] > 0 || (g == 0 && (h == 0 || h == 1)) || (g == 2 && (h == 10 || h == 11))) {
                printf("  g=(0,%d,%d,%d) h=(%d,%d,%d,%d): SAT=%4d  UNSAT=%4d  UNK=%4d\n",
                       g1, g2, g3, h0, h1, h2, h3, sat_count[g][h], unsat_quad[g][h], unknown_count[g][h]);
            }
        }
    }
    printf("\nSUMMARY OF ALL 128 CLASSES:\n");
    map<tuple<int,int,int>, int> summary;
    for (int g = 0; g < 8; ++g)
        for (int h = 0; h < 16; ++h)
            summary[{sat_count[g][h], unsat_quad[g][h], unknown_count[g][h]}]++;
    for (auto& [k, cnt] : summary) {
        auto [s, u, unk] = k;
        printf("  (SAT=%4d, UNSAT=%4d, UNK=%4d) : %3d classes\n", s, u, unk, cnt);
    }
    printf("Total classes with SAT=0 and UNK=0 (PROVABLY MOD-8 RANK JUMP!): %d / 128\n", zero_classes);
    assert(zero_classes == 0);
    assert(summary.size() == 2);
    assert((summary[{5664, 3584, 0}] == 32));
    assert((summary[{9248, 0, 0}] == 96));
    for (int g = 0; g < 8; ++g) {
        int g1 = (g >> 0) & 1;
        for (int h = 0; h < 16; ++h) {
            int h0 = (h >> 0) & 1;
            assert(unknown_count[g][h] == 0);
            if (g1 == 0 && h0 == 1) {
                assert(sat_count[g][h] == 5664 && unsat_quad[g][h] == 3584);
            } else {
                assert(sat_count[g][h] == 9248 && unsat_quad[g][h] == 0);
            }
        }
    }

    // Specifically print ALL pure quartics y^4 - m mod 8!
    printf("\n=== PURE QUARTICS y^4 - m (mod 8) ===\n");
    // Even m = 0, 4: g=(0,0,0,0), h=(0,0,0,0) and h=(1,0,0,0)
    printf("  m=0 (y^4 = 0 mod 8): SAT=%d UNSAT=%d UNK=%d\n", sat_count[0][0], unsat_quad[0][0], unknown_count[0][0]);
    printf("  m=4 (y^4 = 4 mod 8): SAT=%d UNSAT=%d UNK=%d\n", sat_count[0][1], unsat_quad[0][1], unknown_count[0][1]);
    // Odd m = 1: (z+1)^4 - 1 = z^4 + 4z^3 + 6z^2 + 4z = 0 => z^4 = 4z + 2z^2 + 4z^3 (mod 8) -> g=(0,0,1,0) [g=2], h=(0,1,0,1) [h=10]
    printf("  m=1 (y^4 = 1 mod 8, shifted z^4=4z+2z^2+4z^3): SAT=%d UNSAT=%d UNK=%d\n", sat_count[2][10], unsat_quad[2][10], unknown_count[2][10]);
    // Odd m = 5: (z+1)^4 - 5 = z^4 + 4z^3 + 6z^2 + 4z - 4 = 0 => z^4 = 4 + 4z + 2z^2 + 4z^3 (mod 8) -> g=(0,0,1,0) [g=2], h=(1,1,0,1) [h=11]
    printf("  m=5 (y^4 = 5 mod 8, shifted z^4=4+4z+2z^2+4z^3): SAT=%d UNSAT=%d UNK=%d\n", sat_count[2][11], unsat_quad[2][11], unknown_count[2][11]);
    return 0;
}
