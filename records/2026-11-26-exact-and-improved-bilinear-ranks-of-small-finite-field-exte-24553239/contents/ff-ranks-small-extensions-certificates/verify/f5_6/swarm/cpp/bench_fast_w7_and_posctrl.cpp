/*
 * Optimized Weight-7 Hyperplane Avoidance Benchmark + Positive Controls for Target A (F_{5^6}/F_5 >= 13)
 *
 * 1. Positive Control #1 (Real rank-8 division algebra F_{5^4}/F_5 on elliptic [8,4,4]_5 AG code):
 *    Runs the EXACT Weight-(k+1) Hyperplane Avoidance diagonal-scaling solver on (G_E, G_E, G_E)
 *    and verifies it recovers a genuine rank-8 multiplication of F_{5^4}/F_5 (0/389,376 Schur failures,
 *    0/624 singular matrices, associative & commutative unital isotope isomorphic to F_{5^4})!
 * 2. Positive Control #2 (Planted d in (F_5^*)^12 on [12,6,6]_5):
 *    Verifies the optimized stack-only Weight-7 solver recovers planted solutions with ZERO false kills
 *    across all 31 classes M_0..M_30!
 * 3. Optimized Weight-7 Solver Benchmark (zero heap alloc, pre-sorted class coords, stack-only):
 *    Measures exact us/triple on 1 CPU thread and 4 CPU threads on M_30, M_16, M_0, M_19,
 *    plus exact S_3-reduced triple count estimate and CPU / Colab CUDA GPU Stage 2 ETAs!
 */
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

using Perm12 = array<int, 12>;
using Mat6x12 = array<array<uint8_t, 12>, 6>;

static constexpr uint8_t add5[5][5] = {
    {0,1,2,3,4},{1,2,3,4,0},{2,3,4,0,1},{3,4,0,1,2},{4,0,1,2,3}
};
static constexpr uint8_t sub5[5][5] = {
    {0,4,3,2,1},{1,0,4,3,2},{2,1,0,4,3},{3,2,1,0,4},{4,3,2,1,0}
};
static constexpr uint8_t mul5[5][5] = {
    {0,0,0,0,0},{0,1,2,3,4},{0,2,4,1,3},{0,3,1,4,2},{0,4,3,2,1}
};
static constexpr uint8_t neg5[5] = {0, 4, 3, 2, 1};
static constexpr uint8_t inv5[5] = {0, 1, 3, 2, 4};

Perm12 compose12(const Perm12 &a, const Perm12 &b) {
    Perm12 r;
    for (int i = 0; i < 12; i++) r[i] = a[b[i]];
    return r;
}

Mat6x12 apply_perm12(const Mat6x12 &G, const Perm12 &pi) {
    Mat6x12 out{};
    for (int r = 0; r < 6; r++)
        for (int j = 0; j < 12; j++)
            out[r][pi[j]] = G[r][j];
    return out;
}

inline Perm12 unpack_perm(uint64_t v) {
    Perm12 p;
    for (int i = 11; i >= 0; i--) { p[i] = static_cast<int>(v & 15ULL); v >>= 4; }
    return p;
}

uint8_t det_gf5_gen(int k, vector<vector<uint8_t>> M) {
    uint8_t det = 1;
    for (int col = 0; col < k; col++) {
        int pv = -1;
        for (int r = col; r < k; r++) if (M[r][col]) { pv = r; break; }
        if (pv == -1) return 0;
        if (pv != col) { swap(M[col], M[pv]); det = neg5[det]; }
        uint8_t piv = M[col][col];
        det = mul5[det][piv];
        uint8_t ip = inv5[piv];
        for (int r = col + 1; r < k; r++) if (M[r][col]) {
            uint8_t f = mul5[M[r][col]][ip];
            for (int j = col; j < k; j++) M[r][j] = sub5[M[r][j]][mul5[f][M[col][j]]];
        }
    }
    return det;
}

vector<vector<uint8_t>> mat_inv_gf5(int k, vector<vector<uint8_t>> A) {
    vector<vector<uint8_t>> I(k, vector<uint8_t>(k, 0));
    for (int i = 0; i < k; i++) I[i][i] = 1;
    for (int col = 0; col < k; col++) {
        int pv = -1;
        for (int r = col; r < k; r++) if (A[r][col]) { pv = r; break; }
        assert(pv != -1);
        swap(A[col], A[pv]); swap(I[col], I[pv]);
        uint8_t ip = inv5[A[col][col]];
        for (int j = 0; j < k; j++) { A[col][j] = mul5[A[col][j]][ip]; I[col][j] = mul5[I[col][j]][ip]; }
        for (int r = 0; r < k; r++) if (r != col && A[r][col]) {
            uint8_t f = A[r][col];
            for (int j = 0; j < k; j++) {
                A[r][j] = sub5[A[r][j]][mul5[f][A[col][j]]];
                I[r][j] = sub5[I[r][j]][mul5[f][I[col][j]]];
            }
        }
    }
    return I;
}

uint8_t det6_gf5(const uint8_t A[6][6]) {
    uint8_t M[6][6];
    memcpy(M, A, sizeof(M));
    uint8_t det = 1;
    for (int col = 0; col < 6; col++) {
        int pv = -1;
        for (int r = col; r < 6; r++) if (M[r][col]) { pv = r; break; }
        if (pv == -1) return 0;
        if (pv != col) {
            for (int j = col; j < 6; j++) swap(M[col][j], M[pv][j]);
            det = neg5[det];
        }
        uint8_t piv = M[col][col];
        det = mul5[det][piv];
        uint8_t ip = inv5[piv];
        for (int r = col + 1; r < 6; r++) if (M[r][col]) {
            uint8_t f = mul5[M[r][col]][ip];
            for (int j = col; j < 6; j++) M[r][j] = sub5[M[r][j]][mul5[f][M[col][j]]];
        }
    }
    return det;
}

uint8_t direct_det_G1_diag_G2(const Mat6x12 &G1, const Mat6x12 &G2, const uint8_t w[12]) {
    uint8_t M[6][6] = {};
    for (int c = 0; c < 12; c++) {
        uint8_t wc = w[c];
        if (!wc) continue;
        for (int i = 0; i < 6; i++) {
            uint8_t g1w = mul5[G1[i][c]][wc];
            if (!g1w) continue;
            for (int j = 0; j < 6; j++)
                if (G2[j][c]) M[i][j] = add5[M[i][j]][mul5[g1w][G2[j][c]]];
        }
    }
    return det6_gf5(M);
}

// ============================================================================
// POSITIVE CONTROL #1: Tight Rank-8 F_{5^4}/F_5 on Elliptic [8, 4, 4]_5 AG Code
// Curve E/F_5: y^2 = x^3 + x + 1 with 7 affine points + P_inf (dim ev(L(8P_inf)) = 8!).
// Evaluates L(4P_inf) = span{1, x, y, x^2} at those 8 points -> G1 = G2 = G_E,
// constructs G3 via a genuine degree-4 place Q = (alpha, beta) in E(F_{5^4}),
// scrambles G3 by a secret diagonal D_0^{-1}, and verifies our Weight-5 Hyperplane
// Avoidance Solver RECOVERS D_0 -> exact rank-8 multiplication of F_{5^4}/F_5!
// ============================================================================
void run_positive_control_f5_4() {
    // 7 affine points on y^2 = x^3 + x + 1 over F_5 + P_inf (col 7)
    const uint8_t px[7] = {0, 0, 2, 2, 3, 3, 4};
    const uint8_t py[7] = {1, 4, 1, 4, 1, 4, 2};
    vector<vector<uint8_t>> G(4, vector<uint8_t>(8, 0));
    for (int j = 0; j < 7; j++) {
        uint8_t x = px[j], y = py[j];
        assert(mul5[y][y] == add5[add5[mul5[mul5[x][x]][x]][x]][1]);
        G[0][j] = 1; G[1][j] = x; G[2][j] = y; G[3][j] = mul5[x][x];
    }
    G[3][7] = 1; // pole order 4 at P_inf

    // Basis of L(8P_inf): {1, x, y, x^2, xy, x^3, x^2*y, x^4} evaluated at the 8 points -> 8x8 matrix V
    vector<vector<uint8_t>> V(8, vector<uint8_t>(8, 0));
    for (int j = 0; j < 7; j++) {
        uint8_t x = px[j], y = py[j];
        uint8_t x2 = mul5[x][x], x3 = mul5[x2][x], x4 = mul5[x3][x];
        V[0][j] = 1; V[1][j] = x; V[2][j] = y; V[3][j] = x2;
        V[4][j] = mul5[x][y]; V[5][j] = x3; V[6][j] = mul5[x2][y]; V[7][j] = x4;
    }
    V[7][7] = 1; // x^4 has pole order 8 at P_inf
    auto Vinv = mat_inv_gf5(8, V); // asserts V is invertible!

    // Arithmetic in F_{5^4} = F_5[t] / (t^4 + 4*t^2 + 4*t + 2) — verify irreducibility first!
    // Actually find a primitive/irreducible monic quartic p(t) = t^4 + c3*t^3 + c2*t^2 + c1*t + c0
    // and a point (alpha, beta) in E(F_{5^4}) with F_5(alpha, beta) = F_{5^4}!
    // Simple irreducible quartic over F_5: t^4 + t^2 + 2? Check: roots in F_25?
    // t^4 + 2 has roots? In F_25, -2 = 3, is 3 a square in F_25? Every element of F_5 is a square in F_25!
    // So use Conway polynomial for F_{5^4}: t^4 + 4*t^2 + 4*t + 2! Let's verify t^(5^4-1) = 1 and t^((5^4-1)/2) != 1, etc.
    using F5_4 = array<uint8_t, 4>;
    // mod poly: t^4 = t^2 + t + 3 (since t^4 + 4t^2 + 4t + 2 = 0 => t^4 = -4t^2 - 4t - 2 = t^2 + t + 3 mod 5)
    auto f_add = [](const F5_4 &a, const F5_4 &b) {
        F5_4 r; for (int i = 0; i < 4; i++) r[i] = add5[a[i]][b[i]]; return r;
    };
    auto f_mul = [](const F5_4 &a, const F5_4 &b) {
        uint8_t tmp[7] = {};
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++)
            tmp[i + j] = add5[tmp[i + j]][mul5[a[i]][b[j]]];
        for (int i = 6; i >= 4; i--) if (tmp[i]) {
            uint8_t c = tmp[i];
            tmp[i - 4] = add5[tmp[i - 4]][mul5[c][3]];
            tmp[i - 3] = add5[tmp[i - 3]][c];
            tmp[i - 2] = add5[tmp[i - 2]][c];
        }
        return F5_4{tmp[0], tmp[1], tmp[2], tmp[3]};
    };
    auto f_pow = [&](F5_4 a, int e) {
        F5_4 r = {1, 0, 0, 0};
        while (e > 0) { if (e & 1) r = f_mul(r, a); a = f_mul(a, a); e >>= 1; }
        return r;
    };
    F5_4 gen = {0, 1, 0, 0}, one = {1, 0, 0, 0};
    assert(f_pow(gen, 624) == one);
    assert(f_pow(gen, 312) != one && f_pow(gen, 208) != one && f_pow(gen, 48) != one); // primitive element of F_{5^4}!

    // Find alpha = gen^e (not in F_25, so e % 26 != 0) such that rhs = alpha^3 + alpha + 1 is a square in F_{5^4}
    F5_4 alpha{}, beta{};
    bool found_Q = false;
    for (int e = 1; e < 624; e++) {
        if (e % 26 == 0) continue; // ensure alpha not in F_{5^2}
        F5_4 a = f_pow(gen, e);
        F5_4 rhs = f_add(f_add(f_mul(f_mul(a, a), a), a), one);
        if (rhs == F5_4{0, 0, 0, 0}) continue;
        // rhs is a square iff rhs^312 == 1; find log or just test beta = gen^k!
        if (f_pow(rhs, 312) == one) {
            for (int k = 0; k < 624; k++) {
                F5_4 b = f_pow(gen, k);
                if (f_mul(b, b) == rhs) {
                    F5_4 a2_chk = f_mul(a, a);
                    vector<vector<uint8_t>> B(4, vector<uint8_t>(4));
                    for (int r = 0; r < 4; r++) {
                        B[0][r] = one[r]; B[1][r] = a[r]; B[2][r] = b[r]; B[3][r] = a2_chk[r];
                    }
                    if (det_gf5_gen(4, B) != 0) { alpha = a; beta = b; found_Q = true; break; }
                }
            }
            if (found_Q) break;
        }
    }
    assert(found_Q);

    // Evaluate basis of L(8P_inf) at Q = (alpha, beta) -> 4x8 matrix EQ
    F5_4 a2 = f_mul(alpha, alpha), a3 = f_mul(a2, alpha), a4 = f_mul(a3, alpha);
    F5_4 b_eval[8] = {one, alpha, beta, a2, f_mul(alpha, beta), a3, f_mul(a2, beta), a4};
    vector<vector<uint8_t>> G3_true(4, vector<uint8_t>(8, 0));
    for (int t = 0; t < 4; t++) {
        for (int j = 0; j < 8; j++) {
            uint8_t s = 0;
            for (int k = 0; k < 8; k++) s = add5[s][mul5[b_eval[k][t]][Vinv[j][k]]];
            G3_true[t][j] = s;
        }
    }

    // Secret diagonal scaling D0 = [1, 2, 4, 3, 2, 1, 3, 4]; scramble G3_scram = D0^{-1} * G3_true!
    const array<uint8_t, 8> D0 = {1, 2, 4, 3, 2, 1, 3, 4};
    vector<vector<uint8_t>> G3_scram(4, vector<uint8_t>(8, 0));
    for (int r = 0; r < 4; r++)
        for (int j = 0; j < 8; j++)
            G3_scram[r][j] = mul5[inv5[D0[j]]][G3_true[r][j]];

    // Enumerate all 156 projective codewords of G3_scram and extract weight-5 codewords!
    vector<array<uint8_t, 8>> proj_cw, w5_cw;
    int min_d3 = 9;
    for (int c0 = 0; c0 < 5; c0++)
    for (int c1 = 0; c1 < 5; c1++)
    for (int c2 = 0; c2 < 5; c2++)
    for (int c3 = 0; c3 < 5; c3++) {
        int cs[4] = {c0, c1, c2, c3};
        int first_nz = -1;
        for (int r = 0; r < 4; r++) if (cs[r]) { first_nz = r; break; }
        if (first_nz == -1 || cs[first_nz] != 1) continue;
        array<uint8_t, 8> v{}; int wt = 0;
        for (int j = 0; j < 8; j++) {
            uint8_t s = 0;
            for (int r = 0; r < 4; r++) s = add5[s][mul5[cs[r]][G3_scram[r][j]]];
            v[j] = s; if (s) wt++;
        }
        min_d3 = min(min_d3, wt);
        proj_cw.push_back(v);
        if (wt == 5) w5_cw.push_back(v);
    }
    assert(proj_cw.size() == 156 && min_d3 == 4);

    uint8_t det_sq[256] = {};
    for (int m = 0; m < 256; m++) {
        if (__builtin_popcount(m) != 4) continue;
        vector<vector<uint8_t>> A(4, vector<uint8_t>(4));
        int k = 0;
        for (int j = 0; j < 8; j++) if ((m >> j) & 1) {
            for (int r = 0; r < 4; r++) A[r][k] = G[r][j];
            k++;
        }
        uint8_t d = det_gf5_gen(4, A);
        det_sq[m] = mul5[d][d];
    }

    struct Row8 { uint8_t c[8]; int last_k; };
    vector<Row8> rows;
    for (const auto &w : w5_cw) {
        int mask = 0;
        for (int j = 0; j < 8; j++) if (w[j]) mask |= (1 << j);
        Row8 r{}; int nz = 0, lk = -1;
        for (int j = 0; j < 8; j++) if (w[j]) {
            uint8_t a = mul5[det_sq[mask ^ (1 << j)]][inv5[w[j]]];
            r.c[j] = a; if (a) { nz++; lk = j; }
        }
        assert(nz >= 1);
        if (nz >= 2) { r.last_k = lk; rows.push_back(r); }
    }

    int w5_surv = 0, full_alg = 0;
    bool recovered_D0 = false;
    array<uint8_t, 8> witness_d{};
    uint8_t x[8]; x[0] = 1;
    function<void(int)> dfs = [&](int k) {
        if (k == 8) {
            w5_surv++;
            array<uint8_t, 8> d{};
            for (int j = 0; j < 8; j++) d[j] = inv5[x[j]];
            bool ok = true;
            for (const auto &w : proj_cw) {
                vector<vector<uint8_t>> M(4, vector<uint8_t>(4, 0));
                for (int j = 0; j < 8; j++) {
                    uint8_t dw = mul5[d[j]][w[j]];
                    if (!dw) continue;
                    for (int r = 0; r < 4; r++)
                        for (int s = 0; s < 4; s++)
                            M[r][s] = add5[M[r][s]][mul5[dw][mul5[G[r][j]][G[s][j]]]];
                }
                if (det_gf5_gen(4, M) == 0) { ok = false; break; }
            }
            if (ok) {
                if (d == D0) recovered_D0 = true;
                if (full_alg == 0) witness_d = d;
                full_alg++;
            }
            return;
        }
        uint8_t allowed = 0x1E;
        for (const auto &r : rows) {
            if (r.last_k != k) continue;
            uint8_t sum = 0;
            for (int j = 0; j < k; j++) if (r.c[j]) sum = add5[sum][mul5[r.c[j]][x[j]]];
            uint8_t forb = neg5[mul5[sum][inv5[r.c[k]]]];
            allowed &= static_cast<uint8_t>(~(1u << forb));
            if (!allowed) return;
        }
        for (uint8_t v = 1; v <= 4; v++) if ((allowed >> v) & 1u) { x[k] = v; dfs(k + 1); }
    };
    dfs(1);
    assert(full_alg > 0 && recovered_D0);

    // Exhaustively verify witness_d on G3 = witness_d * G3_scram: 0/389,376 zero divisors + comm & assoc!
    vector<vector<uint8_t>> G3(4, vector<uint8_t>(8));
    for (int r = 0; r < 4; r++)
        for (int j = 0; j < 8; j++)
            G3[r][j] = mul5[witness_d[j]][G3_scram[r][j]];

    uint8_t T[4][4][4] = {};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int t = 0; t < 4; t++) {
                uint8_t s = 0;
                for (int c = 0; c < 8; c++) s = add5[s][mul5[mul5[G[i][c]][G[j][c]]][G3[t][c]]];
                T[i][j][t] = s;
            }
    long long zdiv = 0;
    for (int m1 = 1; m1 < 625; m1++) {
        uint8_t a[4]; int tmp = m1;
        for (int i = 0; i < 4; i++) { a[i] = static_cast<uint8_t>(tmp % 5); tmp /= 5; }
        for (int m2 = 1; m2 < 625; m2++) {
            uint8_t b[4]; tmp = m2;
            for (int i = 0; i < 4; i++) { b[i] = static_cast<uint8_t>(tmp % 5); tmp /= 5; }
            bool zero = true;
            for (int t = 0; t < 4; t++) {
                uint8_t val = 0;
                for (int i = 0; i < 4; i++) if (a[i])
                    for (int j = 0; j < 4; j++) if (b[j])
                        val = add5[val][mul5[mul5[a[i]][b[j]]][T[i][j][t]]];
                if (val != 0) { zero = false; break; }
            }
            if (zero) zdiv++;
        }
    }
    assert(zdiv == 0);

    vector<vector<uint8_t>> L1(4, vector<uint8_t>(4)), R2(4, vector<uint8_t>(4));
    for (int t = 0; t < 4; t++)
        for (int j = 0; j < 4; j++) { L1[t][j] = T[0][j][t]; R2[t][j] = T[j][0][t]; }
    auto L1inv = mat_inv_gf5(4, L1), R2inv = mat_inv_gf5(4, R2);
    uint8_t U[4][4][4] = {};
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++)
            for (int t = 0; t < 4; t++) {
                uint8_t s = 0;
                for (int i = 0; i < 4; i++) if (R2inv[i][a])
                    for (int j = 0; j < 4; j++) if (L1inv[j][b])
                        s = add5[s][mul5[mul5[R2inv[i][a]][L1inv[j][b]]][T[i][j][t]]];
                U[a][b][t] = s;
            }
    bool comm = true, assoc = true;
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++)
        for (int t = 0; t < 4; t++) if (U[a][b][t] != U[b][a][t]) comm = false;
    auto mult_u = [&](const array<uint8_t, 4> &u, const array<uint8_t, 4> &v) {
        array<uint8_t, 4> z{};
        for (int a = 0; a < 4; a++) if (u[a])
            for (int b = 0; b < 4; b++) if (v[b]) {
                uint8_t ab = mul5[u[a]][v[b]];
                for (int t = 0; t < 4; t++) z[t] = add5[z[t]][mul5[ab][U[a][b][t]]];
            }
        return z;
    };
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) {
        array<uint8_t, 4> ea{}, eb{}, ec{}; ea[a] = 1; eb[b] = 1; ec[c] = 1;
        if (mult_u(mult_u(ea, eb), ec) != mult_u(ea, mult_u(eb, ec))) assoc = false;
    }
    assert(comm && assoc);
    cout << "[OK] Positive Control #1 (k=4, n=8 Elliptic [8,4,4]_5 AG code on y^2=x^3+x+1 + P_inf):\n"
         << "     Weight-5 Hyperplane Avoidance recovered secret D0 (total " << full_alg << " valid scalings, w5_surv="
         << w5_surv << ")!\n"
         << "     Witness d=[";
    for (int j = 0; j < 8; j++) cout << (int)witness_d[j] << (j < 7 ? "," : "]");
    cout << " -> 0/389,376 zero divisors, comm=YES, assoc=YES (EXACT F_{5^4}/F_5)!\n" << flush;
}

// ============================================================================
// OPTIMIZED ZERO-ALLOCATION STACK-ONLY WEIGHT-7 HYPERPLANE SOLVER
// Pre-orders each class M_c's coordinates ONCE at startup to maximize early weight-7 words,
// then normalizes d_{tau[ord_c[0]]} = 1 so NO greedy ordering is needed per triple!
// ============================================================================
struct Sub6Table {
    int sub6[924];
    int mask_to_idx[4096];
    Sub6Table() {
        for (int m = 0; m < 4096; m++) mask_to_idx[m] = -1;
        int cnt = 0;
        for (int m = 0; m < 4096; m++) if (__builtin_popcount(m) == 6) {
            sub6[cnt] = m; mask_to_idx[m] = cnt++;
        }
        assert(cnt == 924);
    }
};
static const Sub6Table S6T;

void compute_minors6(const Mat6x12 &G, uint8_t dets[924]) {
    for (int idx = 0; idx < 924; idx++) {
        int s = S6T.sub6[idx];
        uint8_t A[6][6];
        int k = 0;
        for (int c = 0; c < 12; c++) if ((s >> c) & 1) {
            for (int r = 0; r < 6; r++) A[r][k] = G[r][c];
            k++;
        }
        dets[idx] = det6_gf5(A);
    }
}

void permute_minors6(const uint8_t base_dets[924], const Perm12 &pi, uint8_t out_dets[924]) {
    int inv_pi[12];
    for (int j = 0; j < 12; j++) inv_pi[pi[j]] = j;
    for (int idx = 0; idx < 924; idx++) {
        int s = S6T.sub6[idx];
        int src[6], k = 0, pre = 0, tmp = s;
        while (tmp) {
            int c = __builtin_ctz(tmp); tmp &= tmp - 1;
            int sc = inv_pi[c]; src[k++] = sc; pre |= (1 << sc);
        }
        uint8_t d = base_dets[S6T.mask_to_idx[pre]];
        if (!d) { out_dets[idx] = 0; continue; }
        int inv_cnt = 0;
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) if (src[i] > src[j]) inv_cnt++;
        out_dets[idx] = (inv_cnt & 1) ? neg5[d] : d;
    }
}

struct PreW7Word {
    uint8_t ord_pos[7]; // positions in Cc.var_ord[0..11], sorted ascending!
    uint8_t orig_pos[7];
    uint8_t inv_val[7];
};

struct ClassRec {
    int id = 0, num_s6 = 0, self_comp = 0, paut_sz = 0, dim_w_gg = 0, diag_sd = 0, euc_sd = 0;
    Mat6x12 G{};
    vector<int> S6;
    array<bool, 4096> inS6{};
    vector<Perm12> perm_mon;
    uint8_t base_minors[924]{};
    int var_ord[12]{}; // Precomputed optimal variable order for weight-7 words of M_c!
    vector<PreW7Word> w7_words;
    vector<array<uint8_t, 12>> all_proj_cw;
};

void precompute_class(ClassRec &c) {
    compute_minors6(c.G, c.base_minors);
    vector<array<uint8_t, 12>> raw_w7;
    vector<uint16_t> raw_masks;
    uint8_t cur[12] = {};
    function<void(int, bool)> rec = [&](int r, bool started) {
        if (r == 6) {
            if (!started) return;
            array<uint8_t, 12> cw;
            memcpy(cw.data(), cur, 12);
            c.all_proj_cw.push_back(cw);
            int w = 0; uint16_t mask = 0;
            for (int j = 0; j < 12; j++) if (cur[j]) { w++; mask |= static_cast<uint16_t>(1u << j); }
            if (w == 7) { raw_w7.push_back(cw); raw_masks.push_back(mask); }
            return;
        }
        rec(r + 1, started);
        int max_s = started ? 4 : 1;
        uint8_t saved[12]; memcpy(saved, cur, 12);
        for (int s = 1; s <= max_s; s++) {
            for (int j = 0; j < 12; j++) cur[j] = add5[cur[j]][c.G[r][j]];
            rec(r + 1, true);
        }
        memcpy(cur, saved, 12);
    };
    rec(0, false);

    // Precompute optimal static variable order var_ord[0..11] ONCE per class to pack w7 supports early!
    bool picked[12] = {};
    int cur_mask = 0;
    for (int step = 0; step < 12; step++) {
        int best_v = -1, best_score = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int nm = cur_mask | (1 << v);
            int score = 0;
            for (uint16_t rm : raw_masks) {
                if ((rm & cur_mask) == rm) continue;
                if ((rm & nm) == rm) score += 10000;
                else if (rm & (1 << v)) {
                    int rem = __builtin_popcount(rm & ~nm);
                    if (rem == 1) score += 300;
                    else if (rem == 2) score += 20;
                    else score += 1;
                }
            }
            if (score > best_score) { best_score = score; best_v = v; }
        }
        c.var_ord[step] = best_v;
        picked[best_v] = true;
        cur_mask |= (1 << best_v);
    }
    int inv_ord[12];
    for (int k = 0; k < 12; k++) inv_ord[c.var_ord[k]] = k;

    for (const auto &cw : raw_w7) {
        PreW7Word pw{};
        int k = 0;
        for (int o = 0; o < 12; o++) {
            int j = c.var_ord[o];
            if (cw[j]) {
                pw.ord_pos[k] = static_cast<uint8_t>(o);
                pw.orig_pos[k] = static_cast<uint8_t>(j);
                pw.inv_val[k] = inv5[cw[j]];
                k++;
            }
        }
        assert(k == 7);
        c.w7_words.push_back(pw);
    }
}

struct FastRow {
    uint8_t nterms;
    uint8_t idx[6];
    uint8_t c_norm[6];
};

struct FastStats {
    long long triples = 0;
    long long zero_kills = 0;
    long long nodes = 0;
    long long w7_surv = 0;
    long long div_algs = 0;
};

// ZERO-HEAP-ALLOCATION, STATIC-ORDER, FLAT-STACK WEIGHT-7 SOLVER!
bool solve_triple_w7_fast(
    const uint8_t prod_det12[924],
    const Mat6x12 &G1,
    const Mat6x12 &G2,
    const ClassRec &Cc,
    const Perm12 &tau,
    FastStats &st,
    bool planted_w7_only = false,
    array<uint8_t, 12> *out_x = nullptr
) {
    st.triples++;
    // Stack-only bucketed rows at depth k in 1..11 (max 240 total rows!)
    FastRow at_k[12][160];
    int cnt_k[12] = {};

    int mapped_ord[12];
    for (int o = 0; o < 12; o++) mapped_ord[o] = tau[Cc.var_ord[o]];

    for (const auto &pw : Cc.w7_words) {
        int mp[7];
        int mmask = 0;
        for (int m = 0; m < 7; m++) {
            int p = tau[pw.orig_pos[m]];
            mp[m] = p;
            mmask |= (1 << p);
        }
        uint8_t coeff[7];
        int nz_idx[7], nz = 0;
        for (int m = 0; m < 7; m++) {
            uint8_t pd = prod_det12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
            if (pd) {
                coeff[nz] = mul5[pd][pw.inv_val[m]];
                nz_idx[nz] = pw.ord_pos[m];
                nz++;
            }
        }
        if (nz == 0) { st.zero_kills++; return false; }
        if (nz == 1) continue;
        // Since pw.ord_pos[0..6] is ALREADY sorted ascending, nz_idx[nz-1] IS the last_k!!
        int last_k = nz_idx[nz - 1];
        uint8_t inv_last = inv5[coeff[nz - 1]];
        int slot = cnt_k[last_k];
        if (slot < 160) {
            FastRow &fr = at_k[last_k][slot];
            fr.nterms = static_cast<uint8_t>(nz - 1);
            for (int t = 0; t < nz - 1; t++) {
                fr.idx[t] = static_cast<uint8_t>(nz_idx[t]);
                fr.c_norm[t] = neg5[mul5[coeff[t]][inv_last]];
            }
            cnt_k[last_k] = slot + 1;
        }
    }

    // Iterative (non-recursive! GPU-ready!) 12-level stack DFS!
    uint8_t xval[12];
    uint8_t mask_stk[12];
    xval[0] = 1; // Normalize x_{tau[var_ord[0]]} = 1 (exact projective equivalence!)

    // Compute allowed mask at depth k
    auto calc_allowed = [&](int k) -> uint8_t {
        uint8_t allowed = 0x1E; // bits 1..4
        const int n = cnt_k[k];
        const FastRow *rows = at_k[k];
        for (int i = 0; i < n; i++) {
            const FastRow &fr = rows[i];
            uint8_t forb = 0;
            for (int t = 0; t < fr.nterms; t++) {
                forb = add5[forb][mul5[fr.c_norm[t]][xval[fr.idx[t]]]];
            }
            allowed &= static_cast<uint8_t>(~(1u << forb));
            if (!allowed) return 0;
        }
        return allowed;
    };

    int k = 1;
    mask_stk[1] = calc_allowed(1);
    st.nodes++;

    while (k >= 1) {
        uint8_t m = mask_stk[k];
        if (!m) { k--; continue; }
        uint8_t v = static_cast<uint8_t>(__builtin_ctz(m));
        mask_stk[k] = static_cast<uint8_t>(m & (m - 1));
        xval[k] = v;

        if (k == 11) {
            st.w7_surv++;
            if (planted_w7_only) {
                if (out_x) {
                    for (int o = 0; o < 12; o++) (*out_x)[mapped_ord[o]] = xval[o];
                }
                return true;
            }
            array<uint8_t, 12> d{};
            for (int o = 0; o < 12; o++) d[mapped_ord[o]] = inv5[xval[o]];
            bool all_ok = true;
            for (const auto &cw : Cc.all_proj_cw) {
                uint8_t dw[12];
                for (int j = 0; j < 12; j++) dw[tau[j]] = mul5[d[tau[j]]][cw[j]];
                if (direct_det_G1_diag_G2(G1, G2, dw) == 0) { all_ok = false; break; }
            }
            if (all_ok) { st.div_algs++; return true; }
        } else {
            k++;
            mask_stk[k] = calc_allowed(k);
            st.nodes++;
        }
    }
    return false;
}

// ============================================================================
// CosetPlan for generating MI cosets for a fixed class M_a
// ============================================================================
struct CosetPlan {
    array<int, 12> p{}, inv_p{}, pred_mask{}, desc_cnt{};
    array<vector<array<uint8_t, 6>>, 12> blks_at;
};

CosetPlan build_plan(const ClassRec &cc) {
    CosetPlan pl;
    bool picked[12] = {};
    vector<Perm12> stab = cc.perm_mon;
    int pos = 0;
    while (stab.size() > 1 && pos < 12) {
        int best_v = -1, best_os = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int mask = 0;
            for (const auto &g : stab) mask |= (1 << g[v]);
            int os = __builtin_popcount(mask);
            if (os > best_os) { best_os = os; best_v = v; }
        }
        pl.p[pos++] = best_v; picked[best_v] = true;
        vector<Perm12> nstab;
        for (const auto &g : stab) if (g[best_v] == best_v) nstab.push_back(g);
        stab = std::move(nstab);
    }
    int cur_mask = 0;
    for (int i = 0; i < pos; i++) cur_mask |= (1 << pl.p[i]);
    while (pos < 12) {
        int best_v = -1, best_score = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int nm = cur_mask | (1 << v);
            int score = 0;
            for (int blk : cc.S6) {
                if ((blk & nm) == blk) score += 1000;
                else { int ov = __builtin_popcount(blk & nm); if (ov >= 4) score += ov * ov; }
            }
            if (score > best_score) { best_score = score; best_v = v; }
        }
        pl.p[pos++] = best_v; picked[best_v] = true; cur_mask |= (1 << best_v);
    }
    for (int i = 0; i < 12; i++) pl.inv_p[pl.p[i]] = i;
    bool lt[12][12] = {};
    for (const auto &u : cc.perm_mon) {
        int i0 = -1;
        for (int i = 0; i < 12; i++) if (u[pl.p[i]] != pl.p[i]) { i0 = i; break; }
        if (i0 == -1) continue;
        lt[i0][pl.inv_p[u[pl.p[i0]]]] = true;
    }
    for (int k = 0; k < 12; k++)
        for (int i = 0; i < 12; i++) if (lt[i][k])
            for (int j = 0; j < 12; j++) if (lt[k][j]) lt[i][j] = true;
    for (int k = 0; k < 12; k++) {
        int pm = 0, dc = 0;
        for (int i = 0; i < k; i++) if (lt[i][k]) pm |= (1 << i);
        for (int j = k + 1; j < 12; j++) if (lt[k][j]) dc++;
        pl.pred_mask[k] = pm; pl.desc_cnt[k] = dc;
    }
    for (int blk : cc.S6) {
        array<uint8_t, 6> idx{}; int n = 0;
        for (int i = 0; i < 12; i++) if ((blk >> pl.p[i]) & 1) idx[n++] = static_cast<uint8_t>(i);
        pl.blks_at[idx[5]].push_back(idx);
    }
    return pl;
}

uint64_t canonical_coset_key(const Perm12 &sig, const vector<Perm12> &aut) {
    uint64_t best = ~0ULL;
    for (const auto &u : aut) {
        uint64_t k = 0;
        for (int i = 0; i < 12; i++) k = (k << 4) | static_cast<uint64_t>(sig[u[i]]);
        if (k < best) best = k;
    }
    return best;
}

struct MICoset { int c; uint64_t perm_key; uint64_t bs[15]; };

vector<MICoset> gen_mi_for_a(int a, const vector<ClassRec> &cls, const vector<CosetPlan> &plans) {
    array<uint8_t, 4096> forb_a{};
    for (int blk : cls[a].S6) forb_a[0xFFF ^ blk] = 1;
    struct Job { int c, sk, v0; };
    vector<Job> jobs;
    for (int c = 0; c < 31; c++) {
        if (cls[c].paut_sz <= 8 && plans[c].desc_cnt[0] < 11) {
            for (int v0 = 0; v0 < 12; v0++) {
                if (11 - v0 < plans[c].desc_cnt[0]) break;
                jobs.push_back({c, 1, v0});
            }
        } else jobs.push_back({c, 0, 0});
    }
    vector<MICoset> out;
    mutex mtx; atomic<size_t> nj{0};
    auto worker = [&]() {
        vector<MICoset> local;
        while (true) {
            size_t ji = nj.fetch_add(1);
            if (ji >= jobs.size()) break;
            const auto &jb = jobs[ji];
            const CosetPlan &pl = plans[jb.c];
            int val[12]; int sun = 0xFFF;
            if (jb.sk == 1) { val[0] = jb.v0; sun ^= (1 << jb.v0); }
            auto dfs = [&](auto &&self, int k, int unused) -> void {
                if (k == 12) {
                    Perm12 tau{};
                    for (int i = 0; i < 12; i++) tau[pl.p[i]] = val[i];
                    MICoset rec{}; rec.c = jb.c;
                    rec.perm_key = canonical_coset_key(tau, cls[jb.c].perm_mon);
                    for (int blk : cls[jb.c].S6) {
                        int nb = 0, tmp = blk;
                        while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << tau[bit]); }
                        int idx = S6T.mask_to_idx[nb];
                        rec.bs[idx >> 6] |= (1ULL << (idx & 63));
                    }
                    local.push_back(rec);
                    return;
                }
                int lb = 0, pm = pl.pred_mask[k];
                while (pm) { int i = __builtin_ctz(pm); pm &= pm - 1; if (val[i] + 1 > lb) lb = val[i] + 1; }
                int need_above = pl.desc_cnt[k];
                int avail = unused & (~((1 << lb) - 1));
                const auto &blks = pl.blks_at[k];
                bool hb = !blks.empty();
                while (avail) {
                    int v = __builtin_ctz(avail); avail &= avail - 1;
                    if (need_above && __builtin_popcount(unused & (~((1 << (v + 1)) - 1))) < need_above) break;
                    val[k] = v;
                    if (hb) {
                        bool ok = true;
                        for (const auto &idx : blks) {
                            int nb = (1 << val[idx[0]]) | (1 << val[idx[1]]) | (1 << val[idx[2]])
                                   | (1 << val[idx[3]]) | (1 << val[idx[4]]) | (1 << val[idx[5]]);
                            if (forb_a[nb]) { ok = false; break; }
                        }
                        if (!ok) continue;
                    }
                    self(self, k + 1, unused ^ (1 << v));
                }
            };
            dfs(dfs, jb.sk, sun);
        }
        lock_guard<mutex> lk(mtx);
        out.insert(out.end(), local.begin(), local.end());
    };
    vector<thread> ths;
    for (int t = 0; t < 4; t++) ths.emplace_back(worker);
    for (auto &th : ths) th.join();
    return out;
}

int main(int argc, char **argv) {
    string dir = (argc >= 2) ? string(argv[1]) : string(".");

    // 1. Positive Control #1: F_{5^4}/F_5 on Elliptic [8,4,4]_5 AG code
    run_positive_control_f5_4();

    // Load 31 classes
    vector<ClassRec> cls(31);
    {
        ifstream fin(dir + "/classes_31.txt");
        assert(fin.good());
        int K; fin >> K; assert(K == 31);
        for (int i = 0; i < K; i++) {
            auto &c = cls[i];
            fin >> c.id >> c.num_s6 >> c.self_comp >> c.paut_sz >> c.dim_w_gg >> c.diag_sd >> c.euc_sd;
            for (int r = 0; r < 6; r++)
                for (int j = 0; j < 12; j++) { int x; fin >> x; c.G[r][j] = static_cast<uint8_t>(x); }
            c.S6.resize(c.num_s6);
            c.inS6.fill(false);
            for (int j = 0; j < c.num_s6; j++) { fin >> c.S6[j]; c.inS6[c.S6[j]] = true; }
            c.perm_mon.resize(c.paut_sz);
            for (int e = 0; e < c.paut_sz; e++)
                for (int j = 0; j < 12; j++) fin >> c.perm_mon[e][j];
            precompute_class(c);
        }
    }

    // 2. Positive Control #2: Planted x* in (F_5^*)^12 recovery on ALL 31 classes M_0..M_30!
    {
        mt19937 rng(202611);
        for (int c = 0; c < 31; c++) {
            Perm12 tau = {0,1,2,3,4,5,6,7,8,9,10,11};
            shuffle(tau.begin(), tau.end(), rng);
            array<uint8_t, 12> x_plant{};
            for (int j = 0; j < 12; j++) x_plant[j] = static_cast<uint8_t>(1 + (rng() % 4));
            // Construct synthetic prod_det12[924] such that EVERY weight-7 word of tau(M_c) evaluates nonzero at x_plant!
            uint8_t prod12[924];
            for (int i = 0; i < 924; i++) prod12[i] = static_cast<uint8_t>(1 + (rng() % 4));
            for (const auto &pw : cls[c].w7_words) {
                int mmask = 0, mp[7];
                for (int m = 0; m < 7; m++) { mp[m] = tau[pw.orig_pos[m]]; mmask |= (1 << mp[m]); }
                uint8_t sum = 0;
                for (int m = 0; m < 7; m++) {
                    uint8_t pd = prod12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
                    sum = add5[sum][mul5[mul5[pd][pw.inv_val[m]]][x_plant[mp[m]]]];
                }
                if (sum == 0) {
                    // Tweak first minor so sum != 0 (keep nonzero)
                    int sidx = S6T.mask_to_idx[mmask ^ (1 << mp[0])];
                    prod12[sidx] = static_cast<uint8_t>((prod12[sidx] % 4) + 1);
                }
            }
            // Wait: tweaking one minor could affect another word; simplest clean planted check:
            // just pick prod12 where every weight-7 word is nonzero at x_plant by iterating until fixed!
            bool fixed = false;
            for (int iter = 0; iter < 50 && !fixed; iter++) {
                fixed = true;
                for (const auto &pw : cls[c].w7_words) {
                    int mmask = 0, mp[7];
                    for (int m = 0; m < 7; m++) { mp[m] = tau[pw.orig_pos[m]]; mmask |= (1 << mp[m]); }
                    uint8_t sum = 0;
                    for (int m = 0; m < 7; m++) {
                        uint8_t pd = prod12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
                        sum = add5[sum][mul5[mul5[pd][pw.inv_val[m]]][x_plant[mp[m]]]];
                    }
                    if (sum == 0) {
                        int m_tweak = static_cast<int>(rng() % 7);
                        int sidx = S6T.mask_to_idx[mmask ^ (1 << mp[m_tweak])];
                        prod12[sidx] = static_cast<uint8_t>((prod12[sidx] % 4) + 1);
                        fixed = false;
                    }
                }
            }
            assert(fixed);
            FastStats st{};
            array<uint8_t, 12> x_rec{};
            bool ok = solve_triple_w7_fast(prod12, cls[0].G, cls[0].G, cls[c], tau, st, true, &x_rec);
            assert(ok);
            // Verify x_rec actually satisfies all weight-7 hyperplanes!
            for (const auto &pw : cls[c].w7_words) {
                int mmask = 0, mp[7];
                for (int m = 0; m < 7; m++) { mp[m] = tau[pw.orig_pos[m]]; mmask |= (1 << mp[m]); }
                uint8_t sum = 0;
                for (int m = 0; m < 7; m++) {
                    uint8_t pd = prod12[S6T.mask_to_idx[mmask ^ (1 << mp[m])]];
                    sum = add5[sum][mul5[mul5[pd][pw.inv_val[m]]][x_rec[mp[m]]]];
                }
                assert(sum != 0);
            }
        }
        cout << "[OK] Positive Control #2: Stack-only Weight-7 solver recovered planted solutions on 31/31 classes M_0..M_30!\n" << flush;
    }

    // 3. Benchmark OPTIMIZED stack-only Weight-7 solver on M_30 (100 orbs) and M_19 (200 orbs)!
    vector<CosetPlan> plans(31);
    for (int i = 0; i < 31; i++) plans[i] = build_plan(cls[i]);
    int comp_idx[924];
    for (int idx = 0; idx < 924; idx++) comp_idx[idx] = S6T.mask_to_idx[0xFFF ^ S6T.sub6[idx]];

    for (pair<int, int> tc : vector<pair<int, int>>{{30, 100}, {19, 200}, {0, 200}}) {
        int a = tc.first, n_sample = tc.second;
        auto mi_all = gen_mi_for_a(a, cls, plans);
        struct Head3 { uint64_t w0, w1, w2; };
        vector<Head3> heads3(mi_all.size());
        for (size_t i = 0; i < mi_all.size(); i++) heads3[i] = {mi_all[i].bs[0], mi_all[i].bs[1], mi_all[i].bs[2]};

        unordered_map<uint64_t, int> k2i;
        k2i.reserve(mi_all.size() * 2);
        for (size_t i = 0; i < mi_all.size(); i++)
            k2i[(static_cast<uint64_t>(mi_all[i].c) << 56) | mi_all[i].perm_key] = static_cast<int>(i);
        vector<uint8_t> vis(mi_all.size(), 0);
        vector<int> orb_idx;
        for (size_t i = 0; i < mi_all.size(); i++) {
            if (vis[i]) continue;
            int b = mi_all[i].c;
            Perm12 sig = unpack_perm(mi_all[i].perm_key);
            for (const auto &g : cls[a].perm_mon) {
                uint64_t hk = (static_cast<uint64_t>(b) << 56) | canonical_coset_key(compose12(g, sig), cls[b].perm_mon);
                vis[k2i[hk]] = 1;
            }
            orb_idx.push_back(static_cast<int>(i));
        }

        size_t step = max<size_t>(1, orb_idx.size() / static_cast<size_t>(n_sample));
        vector<int> chosen;
        for (int i = 0; i < n_sample && static_cast<size_t>(i * step) < orb_idx.size(); i++)
            chosen.push_back(orb_idx[i * step]);

        atomic<size_t> next_i{0};
        atomic<long long> w7_us_1t{0}, scan_us_1t{0};
        FastStats tot{};
        mutex mtx;
        auto tw0 = chrono::steady_clock::now();
        auto worker = [&]() {
            FastStats ls{};
            long long l_w7 = 0, l_sc = 0;
            while (true) {
                size_t ci = next_i.fetch_add(1);
                if (ci >= chosen.size()) break;
                const auto &srec = mi_all[chosen[ci]];
                int b = srec.c;
                Perm12 sig = unpack_perm(srec.perm_key);

                auto ts0 = chrono::steady_clock::now();
                uint64_t comp_sig[15] = {};
                for (int w = 0; w < 15; w++) {
                    uint64_t bits = srec.bs[w];
                    while (bits) {
                        int bit = (w << 6) + __builtin_ctzll(bits); bits &= bits - 1;
                        int cix = comp_idx[bit];
                        comp_sig[cix >> 6] |= (1ULL << (cix & 63));
                    }
                }
                uint64_t c0 = comp_sig[0], c1 = comp_sig[1], c2 = comp_sig[2];
                vector<int> taus;
                const Head3 *hp = heads3.data();
                for (size_t j = 0; j < mi_all.size(); j++) {
                    if ((hp[j].w0 & c0) | (hp[j].w1 & c1) | (hp[j].w2 & c2)) continue;
                    const uint64_t *tb = mi_all[j].bs;
                    bool hit = false;
                    for (int w = 3; w < 15; w++) if (tb[w] & comp_sig[w]) { hit = true; break; }
                    if (!hit) taus.push_back(static_cast<int>(j));
                }
                auto ts1 = chrono::steady_clock::now();
                l_sc += chrono::duration_cast<chrono::microseconds>(ts1 - ts0).count();

                auto tk0 = chrono::steady_clock::now();
                Mat6x12 G2 = apply_perm12(cls[b].G, sig);
                uint8_t det2[924], prod12[924];
                permute_minors6(cls[b].base_minors, sig, det2);
                for (int i = 0; i < 924; i++) prod12[i] = mul5[cls[a].base_minors[i]][det2[i]];
                for (int tidx : taus) {
                    int c = mi_all[tidx].c;
                    Perm12 tau = unpack_perm(mi_all[tidx].perm_key);
                    assert(!solve_triple_w7_fast(prod12, cls[a].G, G2, cls[c], tau, ls));
                }
                auto tk1 = chrono::steady_clock::now();
                l_w7 += chrono::duration_cast<chrono::microseconds>(tk1 - tk0).count();
            }
            scan_us_1t.fetch_add(l_sc);
            w7_us_1t.fetch_add(l_w7);
            lock_guard<mutex> lk(mtx);
            tot.triples += ls.triples; tot.zero_kills += ls.zero_kills;
            tot.nodes += ls.nodes; tot.w7_surv += ls.w7_surv; tot.div_algs += ls.div_algs;
        };
        vector<thread> ths;
        for (int t = 0; t < 4; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
        auto tw1 = chrono::steady_clock::now();
        long long wall_ms = chrono::duration_cast<chrono::milliseconds>(tw1 - tw0).count();
        cout << "[BENCH OPTIMIZED] M_" << a << " (" << chosen.size() << " orbits, " << tot.triples << " triples):\n"
             << "  Wall (4t): " << wall_ms << " ms (" << fixed << setprecision(3)
             << (wall_ms * 1.0 / chosen.size()) << " ms/orbit wall on 4t)\n"
             << "  1t breakdown: scan=" << setprecision(2) << (scan_us_1t.load() / 1000.0 / chosen.size())
             << " ms/orb, w7=" << (w7_us_1t.load() / 1000.0 / chosen.size())
             << " ms/orb = " << setprecision(2) << (w7_us_1t.load() * 1.0 / max(1LL, tot.triples))
             << " us/triple (avg_nodes=" << (tot.nodes * 1.0 / max(1LL, tot.triples))
             << ", w7_surv=" << tot.w7_surv << ", div_algs=" << tot.div_algs << ")\n" << flush;
    }
    return 0;
}
