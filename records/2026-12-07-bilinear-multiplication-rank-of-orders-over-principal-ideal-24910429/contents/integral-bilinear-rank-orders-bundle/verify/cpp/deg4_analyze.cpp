// Exact exhaustive F2 -> Z/4 -> Z/8 lifting analysis for degree-4 2-local algebras
// y^4 - 2(g0 + g1 y + g2 y^2 + g3 y^3).
// Zero floating point. All arithmetic is exact integer / F2 bitset.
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
#include <set>
#include <vector>

using namespace std;

// 16-bit mask for 4x4 matrix over F2: bit (i*4 + j) = entry (i,j)
static uint16_t R1_mat[225];
static uint8_t R1_a[225], R1_b[225];
static int nr1 = 0;

// Enumerator for K=7 and K=8 decompositions of F2[y]/(y^4)
static uint16_t Wpiv[16];
static int dW = 0;
static uint16_t img[225];

static int insert16(uint16_t* piv, uint16_t v) {
    for (int b = 15; b >= 0; --b) {
        if (!((v >> b) & 1)) continue;
        if (piv[b]) v ^= piv[b];
        else { piv[b] = v; return b; }
    }
    return -1;
}

static uint16_t redW(uint16_t m) {
    for (int b = 15; b >= 0; --b)
        if (((m >> b) & 1) && Wpiv[b]) m ^= Wpiv[b];
    return m;
}

static int pick[8];
static vector<array<int, 8>> decomps8;
static long long count7 = 0;

static void dfs7(int start, int depth, const uint16_t* pN, const uint16_t* pP, int dP) {
    if (depth == 7) {
        if (dP == 7 - dW) count7++;
        return;
    }
    for (int j = start; j < nr1; ++j) {
        if (nr1 - j < 7 - depth) break;
        uint16_t N2[16];
        memcpy(N2, pN, sizeof N2);
        if (insert16(N2, R1_mat[j]) < 0) continue;
        uint16_t P2[16];
        memcpy(P2, pP, sizeof P2);
        int bp = insert16(P2, img[j]);
        int nd = dP + (bp >= 0);
        if (nd > 7 - dW) continue;
        dfs7(j + 1, depth + 1, N2, P2, nd);
    }
}

static void dfs8(int start, int depth, const uint16_t* pN, const uint16_t* pP, int dP) {
    if (depth == 8) {
        if (dP == 8 - dW) {
            array<int, 8> arr;
            for (int i = 0; i < 8; ++i) arr[i] = pick[i];
            decomps8.push_back(arr);
        }
        return;
    }
    for (int j = start; j < nr1; ++j) {
        if (nr1 - j < 8 - depth) break;
        uint16_t N2[16];
        memcpy(N2, pN, sizeof N2);
        if (insert16(N2, R1_mat[j]) < 0) continue;
        uint16_t P2[16];
        memcpy(P2, pP, sizeof P2);
        int bp = insert16(P2, img[j]);
        int nd = dP + (bp >= 0);
        if (nd > 8 - dW) continue;
        pick[depth] = j;
        dfs8(j + 1, depth + 1, N2, P2, nd);
    }
}

// Compute exact integer multiplication tensor T[i][j][k] for Z[y]/(y^4 - sum red[t] y^t)
struct Tensor4 {
    int64_t t[4][4][4];
};

static Tensor4 poly_tensor(array<int64_t, 4> red) {
    Tensor4 T{};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            int64_t v[8] = {0};
            v[i + j] = 1;
            for (int d = 7; d >= 4; --d) {
                if (v[d]) {
                    int64_t c = v[d];
                    v[d] = 0;
                    for (int k = 0; k < 4; ++k) v[d - 4 + k] += c * red[k];
                }
            }
            for (int k = 0; k < 4; ++k) T.t[i][j][k] = v[k];
        }
    }
    return T;
}

static inline int eq_idx(int i, int j, int k) { return (i * 4 + j) * 4 + k; }

// Solve unique c_r (in F2^4) for 8 linearly independent rank-1 matrices AB covering F2[y]/(y^4)
static array<uint8_t, 8> solve_c_y4(const array<int, 8>& dec) {
    // 16 x 8 matrix over F2: row e = i*4+j, col r = R1_mat[dec[r]] bit e
    // Augmented with 4 RHS columns for k=0,1,2,3 (the 4 slices of y^4)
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
        for (int r = ri; r < 16; ++r) {
            if ((rows[r] >> col) & 1) { p = r; break; }
        }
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

// 96-bit vector stored as {lo (64 bits), hi (32 bits)}
struct Vec96 {
    uint64_t lo = 0, hi = 0;
    bool get(int idx) const { return idx < 64 ? ((lo >> idx) & 1) : ((hi >> (idx - 64)) & 1); }
    void set(int idx) { if (idx < 64) lo |= (1ULL << idx); else hi |= (1ULL << (idx - 64)); }
    void flip(int idx) { if (idx < 64) lo ^= (1ULL << idx); else hi ^= (1ULL << (idx - 64)); }
    Vec96 operator^(const Vec96& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    Vec96& operator^=(const Vec96& o) { lo ^= o.lo; hi ^= o.hi; return *this; }
};

struct DecompAnalysis {
    array<uint8_t, 8> A, B, C;
    uint64_t cols[96]; // Jacobian columns (64 equations)
    int rankJ;
    vector<uint64_t> coker; // basis of {w in F2^64 : w^T J = 0}
    vector<Vec96> ker;      // basis of {z in F2^96 : J z = 0}
    // Pivot structure to solve J x = rhs quickly
    int piv_bit[64];        // equation bit -> pivot col index (or -1)
    uint64_t piv_vec[64];   // echelon column for equation bit
    Vec96 piv_comb[64];     // linear combo of original cols producing piv_vec
};

static DecompAnalysis analyze_jacobian(const array<int, 8>& dec) {
    DecompAnalysis D;
    D.C = solve_c_y4(dec);
    for (int r = 0; r < 8; ++r) {
        D.A[r] = R1_a[dec[r]];
        D.B[r] = R1_b[dec[r]];
    }
    // Variable ordering: for r=0..7: a[r][0..3] (4), b[r][0..3] (4), c[r][0..3] (4) -> 12*r + ...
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

    // Column reduction to get rankJ, ker(J), and solve capability
    for (int b = 0; b < 64; ++b) { D.piv_bit[b] = -1; D.piv_vec[b] = 0; D.piv_comb[b] = {}; }
    D.rankJ = 0;
    for (int v = 0; v < 96; ++v) {
        uint64_t cur = D.cols[v];
        Vec96 comb; comb.set(v);
        while (cur) {
            int h = 63 - __builtin_clzll(cur);
            if (D.piv_bit[h] >= 0) {
                cur ^= D.piv_vec[h];
                comb ^= D.piv_comb[h];
            } else {
                D.piv_bit[h] = v;
                D.piv_vec[h] = cur;
                D.piv_comb[h] = comb;
                D.rankJ++;
                cur = 0;
                break;
            }
        }
        if (cur == 0 && D.piv_bit[63 - __builtin_clzll(D.cols[v] ? D.cols[v] : 1ULL)] != v) {
            // Wait: careful! If cur became 0 without inserting, comb is in ker(J)!
        }
    }
    // Re-do cleanly without the subtle branch above:
    for (int b = 0; b < 64; ++b) { D.piv_bit[b] = -1; D.piv_vec[b] = 0; D.piv_comb[b] = {}; }
    D.rankJ = 0;
    D.ker.clear();
    for (int v = 0; v < 96; ++v) {
        uint64_t cur = D.cols[v];
        Vec96 comb; comb.set(v);
        bool inserted = false;
        while (cur) {
            int h = 63 - __builtin_clzll(cur);
            if (D.piv_bit[h] >= 0) {
                cur ^= D.piv_vec[h];
                comb ^= D.piv_comb[h];
            } else {
                D.piv_bit[h] = v;
                D.piv_vec[h] = cur;
                D.piv_comb[h] = comb;
                D.rankJ++;
                inserted = true;
                break;
            }
        }
        if (!inserted) {
            D.ker.push_back(comb);
        }
    }
    assert(D.rankJ + (int)D.ker.size() == 96);

    // Compute basis of coker(J) = {w in F2^64 : w^T J = 0}
    // Build reduced row echelon form of piv_vec (which is a basis of colspace(J))
    uint64_t rref[64];
    for (int b = 0; b < 64; ++b) rref[b] = D.piv_vec[b];
    for (int b = 0; b < 64; ++b) {
        if (D.piv_bit[b] < 0) continue;
        for (int b2 = b + 1; b2 < 64; ++b2) {
            if (D.piv_bit[b2] >= 0 && ((rref[b2] >> b) & 1)) {
                rref[b2] ^= rref[b];
            }
        }
    }
    D.coker.clear();
    for (int f = 0; f < 64; ++f) {
        if (D.piv_bit[f] >= 0) continue;
        // Free bit f: w has bit f set, and for each pivot bit b, bit b set iff (rref[b] >> f) & 1
        uint64_t w = (1ULL << f);
        for (int b = 0; b < 64; ++b) {
            if (D.piv_bit[b] >= 0 && ((rref[b] >> f) & 1)) w |= (1ULL << b);
        }
        // Assert w^T J == 0
        for (int v = 0; v < 96; ++v) assert((__builtin_popcountll(w & D.cols[v]) & 1) == 0);
        D.coker.push_back(w);
    }
    assert(D.rankJ + (int)D.coker.size() == 64);
    return D;
}

// Evaluate integer F(X0 + 2*X1) = sum_r (a0+2a1)(b0+2b1)(c0+2c1) - T
static void eval_F_mod8(const DecompAnalysis& D, const Vec96& X1, const Tensor4& T, int64_t out[64]) {
    for (int e = 0; e < 64; ++e) out[e] = 0;
    for (int r = 0; r < 8; ++r) {
        int base = 12 * r;
        int64_t a[4], b[4], c[4];
        for (int t = 0; t < 4; ++t) {
            a[t] = ((D.A[r] >> t) & 1) + 2 * (int)X1.get(base + t);
            b[t] = ((D.B[r] >> t) & 1) + 2 * (int)X1.get(base + 4 + t);
            c[t] = ((D.C[r] >> t) & 1) + 2 * (int)X1.get(base + 8 + t);
        }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                for (int k = 0; k < 4; ++k)
                    out[eq_idx(i, j, k)] += a[i] * b[j] * c[k];
    }
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                out[eq_idx(i, j, k)] -= T.t[i][j][k];
}

// Compute E1 = (sum a0 b0 c0 - T)/2 mod 2, and solve J X1 = E1 over F2.
static bool solve_mod4(const DecompAnalysis& D, const Tensor4& T, Vec96& X1_out) {
    Vec96 zero;
    int64_t F0[64];
    eval_F_mod8(D, zero, T, F0);
    uint64_t rhs = 0;
    for (int e = 0; e < 64; ++e) {
        assert((F0[e] & 1) == 0);
        if ((F0[e] >> 1) & 1) rhs |= (1ULL << e);
    }
    uint64_t cur = rhs;
    Vec96 sol;
    while (cur) {
        int h = 63 - __builtin_clzll(cur);
        if (D.piv_bit[h] >= 0) {
            cur ^= D.piv_vec[h];
            sol ^= D.piv_comb[h];
        } else {
            return false;
        }
    }
    // Verify mod 4!
    int64_t F1[64];
    eval_F_mod8(D, sol, T, F1);
    for (int e = 0; e < 64; ++e) assert((F1[e] & 3) == 0);
    X1_out = sol;
    return true;
}

// Compute the quadratic form Q_w(z) = c_w + sum_t L_t z_t + sum_{t<u} B_{tu} z_t z_u (mod 2)
// for a given w in coker(J), where z in F2^d parametrizes ker(J).
// Actually we can compute Q_w(z) for ALL w simultaneously!
static void compute_mod8_system(
    const DecompAnalysis& D, const Vec96& X1, const Tensor4& T,
    vector<int>& const_w,
    vector<vector<int>>& lin_w,
    vector<vector<vector<int>>>& quad_w // symmetric, 0 on diag
) {
    int m = (int)D.coker.size();
    int d = (int)D.ker.size();
    const_w.assign(m, 0);
    lin_w.assign(m, vector<int>(d, 0));
    quad_w.assign(m, vector<vector<int>>(d, vector<int>(d, 0)));

    auto eval_E2 = [&](const Vec96& x1) -> uint64_t {
        int64_t F[64];
        eval_F_mod8(D, x1, T, F);
        uint64_t E2 = 0;
        for (int e = 0; e < 64; ++e) {
            assert((F[e] & 3) == 0);
            if ((F[e] >> 2) & 1) E2 |= (1ULL << e);
        }
        return E2;
    };

    uint64_t E2_0 = eval_E2(X1);
    vector<uint64_t> E2_t(d);
    for (int t = 0; t < d; ++t) E2_t[t] = eval_E2(X1 ^ D.ker[t]);

    for (int wi = 0; wi < m; ++wi) {
        uint64_t w = D.coker[wi];
        const_w[wi] = __builtin_popcountll(w & E2_0) & 1;
        for (int t = 0; t < d; ++t) {
            int val_t = __builtin_popcountll(w & E2_t[t]) & 1;
            lin_w[wi][t] = const_w[wi] ^ val_t;
        }
    }

    // Polar form B_w(K_t, K_u) = w^T Q_polar(X0; K_t, K_u) mod 2!
    // Notice this DOES NOT EVEN DEPEND ON T or X1!
    // Let's compute directly via polar of Q(X0; Z) = sum_r (a0 zb zc + za b0 zc + za zb c0)
    // Wait: polar(K_t, K_u) at term r, eq (i,j,k):
    // a0[i]*(kb_t[j]*kc_u[k] + kb_u[j]*kc_t[k]) + b0[j]*(ka_t[i]*kc_u[k] + ka_u[i]*kc_t[k]) + c0[k]*(ka_t[i]*kb_u[j] + ka_u[i]*kb_t[j])
    // Let's compute this fast!
    for (int t = 0; t < d; ++t) {
        for (int u = t + 1; u < d; ++u) {
            uint64_t pol = 0;
            for (int r = 0; r < 8; ++r) {
                int base = 12 * r;
                uint8_t a0 = D.A[r], b0 = D.B[r], c0 = D.C[r];
                uint8_t at = 0, bt = 0, ct = 0, au = 0, bu = 0, cu = 0;
                for (int x = 0; x < 4; ++x) {
                    if (D.ker[t].get(base + x)) at |= (1u << x);
                    if (D.ker[t].get(base + 4 + x)) bt |= (1u << x);
                    if (D.ker[t].get(base + 8 + x)) ct |= (1u << x);
                    if (D.ker[u].get(base + x)) au |= (1u << x);
                    if (D.ker[u].get(base + 4 + x)) bu |= (1u << x);
                    if (D.ker[u].get(base + 8 + x)) cu |= (1u << x);
                }
                for (int i = 0; i < 4; ++i) {
                    int a0i = (a0 >> i) & 1, ati = (at >> i) & 1, aui = (au >> i) & 1;
                    for (int j = 0; j < 4; ++j) {
                        int b0j = (b0 >> j) & 1, btj = (bt >> j) & 1, buj = (bu >> j) & 1;
                        int term_ab = (ati & buj) ^ (aui & btj);
                        for (int k = 0; k < 4; ++k) {
                            int c0k = (c0 >> k) & 1, ctk = (ct >> k) & 1, cuk = (cu >> k) & 1;
                            int bit = (a0i & ((btj & cuk) ^ (buj & ctk)))
                                    ^ (b0j & ((ati & cuk) ^ (aui & ctk)))
                                    ^ (c0k & term_ab);
                            if (bit) pol ^= (1ULL << eq_idx(i, j, k));
                        }
                    }
                }
            }
            for (int wi = 0; wi < m; ++wi) {
                int bval = __builtin_popcountll(D.coker[wi] & pol) & 1;
                quad_w[wi][t][u] = quad_w[wi][u][t] = bval;
            }
        }
    }
}

int main(int argc, char** argv) {
    const char* out_path = (argc >= 2) ? argv[1] : "verify/data/y4_K8.txt";
    // Build rank-1 matrices over F2 (4x4)
    for (unsigned a = 1; a < 16; ++a) {
        for (unsigned b = 1; b < 16; ++b) {
            uint16_t m = 0;
            for (int i = 0; i < 4; ++i)
                if ((a >> i) & 1)
                    for (int j = 0; j < 4; ++j)
                        if ((b >> j) & 1)
                            m |= (1u << (i * 4 + j));
            R1_mat[nr1] = m;
            R1_a[nr1] = (uint8_t)a;
            R1_b[nr1] = (uint8_t)b;
            nr1++;
        }
    }
    assert(nr1 == 225);

    // Slices of F2[y]/(y^4)
    uint16_t slices[4] = {0, 0, 0, 0};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i + j < 4) slices[i + j] |= (1u << (i * 4 + j));
    memset(Wpiv, 0, sizeof Wpiv);
    dW = 0;
    for (int k = 0; k < 4; ++k) if (insert16(Wpiv, slices[k]) >= 0) dW++;
    assert(dW == 4);
    for (int i = 0; i < nr1; ++i) img[i] = redW(R1_mat[i]);

    uint16_t pN[16] = {0}, pP[16] = {0};
    dfs7(0, 0, pN, pP, 0);
    printf("F2[y]/(y^4) rank-7 count = %lld\n", count7);
    assert(count7 == 0);

    dfs8(0, 0, pN, pP, 0);
    printf("F2[y]/(y^4) rank-8 count = %zu\n", decomps8.size());
    assert(decomps8.size() == 9248);

    // Count & assert exact number of distinct 8-dimensional subspaces spanned (1,440)
    set<array<uint16_t, 8>> subspaces8;
    for (const auto& d : decomps8) {
        uint16_t piv[16] = {0};
        for (int i = 0; i < 8; ++i) {
            uint16_t x = R1_mat[d[i]];
            for (int b = 15; b >= 0; --b) {
                if (!((x >> b) & 1)) continue;
                if (piv[b]) x ^= piv[b];
                else {
                    for (int b2 = b - 1; b2 >= 0; --b2) if (piv[b2] && ((x >> b2) & 1)) x ^= piv[b2];
                    for (int b2 = b + 1; b2 < 16; ++b2) if ((piv[b2] >> b) & 1) piv[b2] ^= x;
                    piv[b] = x;
                    break;
                }
            }
        }
        array<uint16_t, 8> canon{};
        int cnt = 0;
        for (int b = 15; b >= 0; --b) if (piv[b]) canon[cnt++] = piv[b];
        assert(cnt == 8);
        subspaces8.insert(canon);
    }
    printf("F2[y]/(y^4) distinct 8D subspaces = %zu\n", subspaces8.size());
    assert(subspaces8.size() == 1440);

    // Save decomps8 if an output path is given (or verify against existing data file)
    if (out_path[0] != '\0') {
        ofstream fout(out_path);
        assert(fout.good());
        for (auto& d : decomps8) {
            for (int i = 0; i < 8; ++i) fout << d[i] << (i == 7 ? '\n' : ' ');
        }
    }

    // Analyze Jacobians and mod-4 liftability across ALL 16 mod-4 quartics
    // y^4 - 2*(g0 + g1 y + g2 y^2 + g3 y^3) mod 4
    map<int, int> coker_hist;
    int lift4_count[16] = {0};
    vector<Tensor4> T4(16);
    for (int g = 0; g < 16; ++g) {
        array<int64_t, 4> red = {2 * ((g >> 0) & 1), 2 * ((g >> 1) & 1), 2 * ((g >> 2) & 1), 2 * ((g >> 3) & 1)};
        T4[g] = poly_tensor(red);
    }

    // Also inspect quadratic form structure on a sample and across all 9248
    int zero_quad_coker_count = 0;
    map<pair<int,int>, int> coker_and_lin_hist;

    for (size_t idx = 0; idx < decomps8.size(); ++idx) {
        DecompAnalysis D = analyze_jacobian(decomps8[idx]);
        coker_hist[(int)D.coker.size()]++;
        for (int g = 0; g < 16; ++g) {
            Vec96 X1;
            if (solve_mod4(D, T4[g], X1)) lift4_count[g]++;
        }
    }

    printf("\n=== dim(coker J) distribution across all 9248 rank-8 F2[y]/(y^4) decomps ===\n");
    for (auto& [dim, cnt] : coker_hist) {
        printf("  dim(coker J) = %d : %d decompositions\n", dim, cnt);
    }

    printf("\n=== Mod-4 lift counts across all 16 classes y^4 = 2*(g0 + g1 y + g2 y^2 + g3 y^3) (mod 4) ===\n");
    for (int g = 0; g < 16; ++g) {
        printf("  g=(%d,%d,%d,%d) [mask %2d]: %4d / 9248 lift to Z/4\n",
               (g>>0)&1, (g>>1)&1, (g>>2)&1, (g>>3)&1, g, lift4_count[g]);
        if (g & 1) assert(lift4_count[g] == 0);
        else assert(lift4_count[g] == 9248);
    }

    // Spot-check mod-8 quadratic system structure for first 20 decomps on y^4 = 4 (mod 8) and y^4 - 5 (shifted: (z+1)^4 - 5 = z^4 + 4z^3 + 6z^2 + 4z - 4 -> z^4 = 4 - 4z - 6z^2 - 4z^3 = 4 + 4z + 2z^2 + 4z^3 mod 8)
    printf("\n=== Inspecting mod-8 quadratic form structure on first 10 decomps (for y^4 = 4 mod 8) ===\n");
    Tensor4 T_y4m4 = poly_tensor({4, 0, 0, 0});
    for (int idx = 0; idx < 10; ++idx) {
        DecompAnalysis D = analyze_jacobian(decomps8[idx]);
        Vec96 X1;
        bool ok4 = solve_mod4(D, T_y4m4, X1);
        assert(ok4);
        vector<int> cw;
        vector<vector<int>> lw;
        vector<vector<vector<int>>> qw;
        compute_mod8_system(D, X1, T_y4m4, cw, lw, qw);
        // Verify quadratic formula matches direct evaluation on 10 random combos of ker basis!
        int d = (int)D.ker.size();
        int m = (int)D.coker.size();
        for (int trial = 0; trial < 10; ++trial) {
            Vec96 Z;
            vector<int> zbits(d, 0);
            for (int t = 0; t < d; ++t) {
                if ((trial * 37 + t * 13 + idx) % 3 == 0) {
                    zbits[t] = 1;
                    Z ^= D.ker[t];
                }
            }
            int64_t F[64];
            eval_F_mod8(D, X1 ^ Z, T_y4m4, F);
            uint64_t E2 = 0;
            for (int e = 0; e < 64; ++e) { assert((F[e]&3)==0); if ((F[e]>>2)&1) E2 |= (1ULL<<e); }
            for (int wi = 0; wi < m; ++wi) {
                int actual = __builtin_popcountll(D.coker[wi] & E2) & 1;
                int pred = cw[wi];
                for (int t = 0; t < d; ++t) if (zbits[t]) pred ^= lw[wi][t];
                for (int t = 0; t < d; ++t) if (zbits[t])
                    for (int u = t + 1; u < d; ++u) if (zbits[u]) pred ^= qw[wi][t][u];
                assert(actual == pred);
            }
        }
        // Compute rank of polar matrix for each w in coker
        printf("  dec %2d: dim(coker)=%d, dim(ker)=%d | polar ranks:", idx, m, d);
        for (int wi = 0; wi < m; ++wi) {
            // Rank of d x d matrix qw[wi] over F2
            vector<uint64_t> rows(d, 0);
            for (int t = 0; t < d; ++t)
                for (int u = 0; u < d; ++u)
                    if (qw[wi][t][u]) rows[t] |= (1ULL << u);
            int rk = 0;
            for (int col = 0; col < d; ++col) {
                int p = -1;
                for (int r = rk; r < d; ++r) if ((rows[r] >> col) & 1) { p = r; break; }
                if (p < 0) continue;
                swap(rows[rk], rows[p]);
                for (int r = 0; r < d; ++r) if (r != rk && ((rows[r] >> col) & 1)) rows[r] ^= rows[rk];
                rk++;
            }
            int lnz = 0;
            for (int t = 0; t < d; ++t) lnz += lw[wi][t];
            printf(" [c=%d,l=%d,rk=%d]", cw[wi], lnz, rk);
        }
        printf("\n");
    }
    return 0;
}
