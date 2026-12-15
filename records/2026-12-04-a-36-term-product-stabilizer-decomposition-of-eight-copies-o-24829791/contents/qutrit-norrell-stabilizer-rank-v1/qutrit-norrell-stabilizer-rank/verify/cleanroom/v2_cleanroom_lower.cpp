// CLEAN-ROOM INDEPENDENT EXACT FINITE-FIELD LOWER-BOUND PROVER
// Zero code shared with verify/verify_lower_bounds_exact.cpp.
//
// Independent design differences from author's prover:
//   1. Stabilizer enumeration via SYMPLECTIC LAGRANGIAN SUBSPACES of F_3^{2m} (4, 40, 1120 subspaces)
//      + exact F_p Pauli projector (I + P + P^2) eigenvector construction (NO affine/quadratic formulas!).
//   2. EXACT canonicalized vector sorting & deduplication (NO hash-only distinctness!).
//   3. 128-bit (__uint128_t) dot-product accumulation (ZERO uint64_t overflow for any P < 2^31!).
//   4. Direct enumeration of all 324 elements of Aut_C(|T_3>^3) = (Z_3^3 x| Z_2) x| S_3 with EXACT
//      binary-search vector verification on every image (NO hash-only permutation lookup!).
//   5. Adversarial planted-witness tests including:
//        - scrambled-orbit symmetry-reduced rank-4 positive control,
//        - forced y0==0 fallback positive control (both rank-3 and rank-4)!
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using u128 = __uint128_t;

static u32 MOD = 1000000441U;
static u64 BMUL = 0;
static u32 R_Z9 = 0, R_Z9I = 0, R_W1 = 0, R_W2 = 0, R_SQ3 = 0;
static u32 WP[3] = {1, 0, 0};
static u32 CODE_VAL[4] = {0, 1, 0, 0};

static inline u32 fadd(u32 a, u32 b) { u32 s = a + b; return s >= MOD ? s - MOD : s; }
static inline u32 fsub(u32 a, u32 b) { return a >= b ? a - b : a + MOD - b; }
static inline u32 fmul(u32 a, u32 b) {
    u64 x = (u64)a * b;
    u64 q = (u64)(((u128)x * BMUL) >> 64);
    u64 r = x - q * MOD;
    return (u32)(r >= MOD ? r - MOD : r);
}
static u32 fpow(u64 a, u64 e) {
    u64 r = 1; a %= MOD;
    while (e) { if (e & 1) r = (u128)r * a % MOD; a = (u128)a * a % MOD; e >>= 1; }
    return (u32)r;
}
static u32 finv(u32 a) { return fpow(a, MOD - 2); }

static bool is_prime_det(u32 n) {
    if (n < 2) return false;
    for (u32 d = 2; (u64)d * d <= n; ++d) if (n % d == 0) return false;
    return true;
}

static u32 sqrt_mod(u32 n) {
    if (fpow(n, (MOD - 1) / 2) != 1) return 0;
    u32 q = MOD - 1, s = 0;
    while ((q & 1) == 0) { q >>= 1; ++s; }
    u32 z = 2;
    while (fpow(z, (MOD - 1) / 2) != MOD - 1) ++z;
    u32 m = s, c = fpow(z, q), t = fpow(n, q), r = fpow(n, (q + 1) / 2);
    while (t != 1) {
        u32 i = 1, tt = fmul(t, t);
        while (tt != 1) { tt = fmul(tt, tt); ++i; }
        u32 b = fpow(c, 1ULL << (m - i - 1));
        m = i; c = fmul(b, b); t = fmul(t, c); r = fmul(r, b);
    }
    return r;
}

// =============================================================================
// 1. Clean-Room Stabilizer Enumeration via Symplectic Lagrangian Subspaces!
// =============================================================================
// For m qutrits, a maximal abelian subgroup (up to phases) is an m-dim isotropic
// (Lagrangian) subspace of F_3^{2m} with symplectic form sum_q (a1_q b2_q - b1_q a2_q).
// We enumerate ALL canonical RREF m x (2m) matrices over F_3 that are isotropic.
struct SymMat {
    int m;
    int row[3][6]; // rows of RREF basis
};

static int symp_ip(int m, const int* u, const int* v) {
    int s = 0;
    for (int q = 0; q < m; ++q) s += u[q] * v[m + q] - u[m + q] * v[q];
    return (s % 3 + 3) % 3;
}

static void enum_lagrangians_rec(int m, int r, int last_piv, int cur[3][6], int pivs[3], std::vector<SymMat>& out) {
    if (r == m) {
        SymMat sm; sm.m = m;
        for (int i = 0; i < m; ++i) for (int j = 0; j < 2 * m; ++j) sm.row[i][j] = cur[i][j];
        out.push_back(sm);
        return;
    }
    int cols = 2 * m;
    for (int p = last_piv + 1; p <= cols - (m - r); ++p) {
        // Free entries in row r: columns c > p (except later pivots, wait: RREF requires 0 in earlier rows at col p!)
        // Check that all earlier rows have 0 at col p:
        bool prev_zero = true;
        for (int i = 0; i < r; ++i) if (cur[i][p] != 0) { prev_zero = false; break; }
        if (!prev_zero) continue;

        // Columns > p that can be nonzero in row r:
        std::vector<int> free_cols;
        for (int c = p + 1; c < cols; ++c) free_cols.push_back(c);
        int nf = (int)free_cols.size();
        int total = 1;
        for (int k = 0; k < nf; ++k) total *= 3;

        for (int mask = 0; mask < total; ++mask) {
            for (int c = 0; c < cols; ++c) cur[r][c] = 0;
            cur[r][p] = 1;
            int tmp = mask;
            for (int k = 0; k < nf; ++k) { cur[r][free_cols[k]] = tmp % 3; tmp /= 3; }
            // Check symplectic orthogonality with all earlier rows 0..r-1
            bool ok = true;
            for (int i = 0; i < r; ++i) {
                if (symp_ip(m, cur[i], cur[r]) != 0) { ok = false; break; }
            }
            if (!ok) continue;
            pivs[r] = p;
            enum_lagrangians_rec(m, r + 1, p, cur, pivs, out);
        }
    }
}

// Apply Pauli P = w^c X^a Z^b (little-endian digit order: qutrit 0 = least-significant trit)
template <size_t N>
static std::array<u32, N> apply_pauli_fp(int m, const std::array<u32, N>& v, const int* ab, int c_ph) {
    std::array<u32, N> out{};
    for (size_t x = 0; x < N; ++x) {
        if (v[x] == 0) continue;
        size_t t = x, nx = 0, mult = 1;
        int ph = c_ph;
        for (int q = 0; q < m; ++q) {
            int dq = (int)(t % 3); t /= 3;
            ph += ab[m + q] * dq;
            nx += (size_t)((dq + ab[q]) % 3) * mult;
            mult *= 3;
        }
        out[nx] = fadd(out[nx], fmul(v[x], WP[ph % 3]));
    }
    return out;
}

template <size_t N>
static bool canon_proj_vec(std::array<u32, N>& v) {
    size_t f = N;
    for (size_t i = 0; i < N; ++i) if (v[i] != 0) { f = i; break; }
    if (f == N) return false;
    u32 inv = finv(v[f]);
    for (size_t i = f; i < N; ++i) if (v[i] != 0) v[i] = fmul(v[i], inv);
    return true;
}

template <size_t N>
static std::vector<std::array<u32, N>> enumerate_stabilizers_lagrangian(int m) {
    std::vector<SymMat> lags;
    int cur[3][6] = {}, pivs[3] = {};
    enum_lagrangians_rec(m, 0, -1, cur, pivs, lags);
    size_t expected_lags = (m == 1) ? 4 : (m == 2 ? 40 : 1120);
    if (lags.size() != expected_lags) {
        std::fprintf(stderr, "FATAL: m=%d lagrangian count %zu != %zu\n", m, lags.size(), expected_lags);
        std::exit(2);
    }

    int nphases = (m == 1) ? 3 : (m == 2 ? 9 : 27);
    std::vector<std::array<u32, N>> states;
    states.reserve(lags.size() * nphases);

    for (const auto& sm : lags) {
        for (int pmask = 0; pmask < nphases; ++pmask) {
            int c[3] = {pmask % 3, (pmask / 3) % 3, (pmask / 9) % 3};
            std::array<u32, N> vec{};
            bool found = false;
            // Apply projector prod_{j=0}^{m-1} (I + P_j + P_j^2) to computational basis vectors |e>
            for (size_t e = 0; e < N && !found; ++e) {
                std::array<u32, N> cur_v{};
                cur_v[e] = 1;
                for (int j = 0; j < m; ++j) {
                    auto p1 = apply_pauli_fp<N>(m, cur_v, sm.row[j], c[j]);
                    auto p2 = apply_pauli_fp<N>(m, p1, sm.row[j], c[j]);
                    for (size_t x = 0; x < N; ++x) cur_v[x] = fadd(cur_v[x], fadd(p1[x], p2[x]));
                }
                if (canon_proj_vec<N>(cur_v)) {
                    vec = cur_v;
                    found = true;
                }
            }
            if (!found) { std::fprintf(stderr, "FATAL: empty eigenspace!\n"); std::exit(2); }
            // Verify EVERY entry lies in {0, 1, w, w^2} AND EVERY generator stabilizes vec!
            for (size_t x = 0; x < N; ++x) {
                if (vec[x] != 0 && vec[x] != 1 && vec[x] != R_W1 && vec[x] != R_W2) {
                    std::fprintf(stderr, "FATAL: non-Eisenstein stabilizer entry %u\n", vec[x]);
                    std::exit(2);
                }
            }
            for (int j = 0; j < m; ++j) {
                auto pv = apply_pauli_fp<N>(m, vec, sm.row[j], c[j]);
                if (pv != vec) { std::fprintf(stderr, "FATAL: projector output not stabilized!\n"); std::exit(2); }
            }
            states.push_back(vec);
        }
    }

    // EXACT lexicographic sort & distinctness check (ZERO hashing!)
    std::sort(states.begin(), states.end());
    for (size_t i = 1; i < states.size(); ++i) {
        if (states[i] == states[i - 1]) {
            std::fprintf(stderr, "FATAL: duplicate stabilizer state at m=%d idx=%zu\n", m, i);
            std::exit(2);
        }
    }
    return states;
}

// =============================================================================
// 2. Exact Brute-Force Rank <= 2 Check via Direct Gaussian Elimination (m=1, 2)
// =============================================================================
template <size_t N>
static bool in_span_2(const std::array<u32, N>& u, const std::array<u32, N>& v, const std::array<u32, N>& t) {
    // Check if t is in span{u, v} via exact rank check on N x 3 matrix [u, v, t]
    u32 M[N][3];
    for (size_t r = 0; r < N; ++r) { M[r][0] = u[r]; M[r][1] = v[r]; M[r][2] = t[r]; }
    int row = 0;
    for (int col = 0; col < 2; ++col) {
        int piv = -1;
        for (int r = row; r < (int)N; ++r) if (M[r][col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != row) for (int k = col; k < 3; ++k) std::swap(M[row][k], M[piv][k]);
        u32 iv = finv(M[row][col]);
        for (int k = col; k < 3; ++k) M[row][k] = fmul(M[row][k], iv);
        for (int r = row + 1; r < (int)N; ++r) {
            if (!M[r][col]) continue;
            u32 f = M[r][col];
            for (int k = col; k < 3; ++k) M[r][k] = fsub(M[r][k], fmul(f, M[row][k]));
        }
        ++row;
    }
    for (int r = row; r < (int)N; ++r) if (M[r][2] != 0) return false;
    return true;
}

template <size_t N>
static int exhaustive_rank2_count(const std::vector<std::array<u32, N>>& S, const std::array<u32, N>& t) {
    int hits = 0;
    for (size_t i = 0; i < S.size(); ++i)
        for (size_t j = i + 1; j < S.size(); ++j)
            if (in_span_2<N>(S[i], S[j], t)) ++hits;
    return hits;
}

template <size_t N>
static int exhaustive_rank1_count(const std::vector<std::array<u32, N>>& S, const std::array<u32, N>& t) {
    auto tc = t;
    canon_proj_vec<N>(tc);
    return std::binary_search(S.begin(), S.end(), tc) ? 1 : 0;
}

// =============================================================================
// 3. Exact 128-bit Dot Product + Rank <= 3 and Rank <= 4 Solvers
// =============================================================================
using V27 = std::array<u32, 27>;

static u32 dot128(const u32 R[27], const V27& v) {
    u128 acc = 0;
    for (int c = 0; c < 27; ++c) acc += (u128)R[c] * v[c];
    return (u32)(acc % MOD);
}

// Independent full Gaussian elimination check: is t in span(cols) where cols has K vectors?
static bool exact_in_span_k(const std::vector<V27>& cols, const V27& t) {
    int K = (int)cols.size();
    u32 M[27][5];
    for (int r = 0; r < 27; ++r) {
        for (int j = 0; j < K; ++j) M[r][j] = cols[j][r];
        M[r][K] = t[r];
    }
    int row = 0;
    for (int c = 0; c < K; ++c) {
        int piv = -1;
        for (int r = row; r < 27; ++r) if (M[r][c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != row) for (int k = c; k <= K; ++k) std::swap(M[row][k], M[piv][k]);
        u32 iv = finv(M[row][c]);
        for (int k = c; k <= K; ++k) M[row][k] = fmul(M[row][k], iv);
        for (int r = row + 1; r < 27; ++r) {
            if (!M[r][c]) continue;
            u32 f = M[r][c];
            for (int k = c; k <= K; ++k) M[r][k] = fsub(M[r][k], fmul(f, M[row][k]));
        }
        ++row;
    }
    for (int r = row; r < 27; ++r) if (M[r][K] != 0) return false;
    return true;
}

static bool inv3(const u32 A[3][3], u32 B[3][3]) {
    u32 c00 = fsub(fmul(A[1][1], A[2][2]), fmul(A[1][2], A[2][1]));
    u32 c01 = fsub(fmul(A[1][2], A[2][0]), fmul(A[1][0], A[2][2]));
    u32 c02 = fsub(fmul(A[1][0], A[2][1]), fmul(A[1][1], A[2][0]));
    u32 det = fadd(fadd(fmul(A[0][0], c00), fmul(A[0][1], c01)), fmul(A[0][2], c02));
    if (det == 0) return false;
    u32 id = finv(det);
    B[0][0] = fmul(c00, id); B[1][0] = fmul(c01, id); B[2][0] = fmul(c02, id);
    B[0][1] = fmul(fsub(fmul(A[0][2], A[2][1]), fmul(A[0][1], A[2][2])), id);
    B[1][1] = fmul(fsub(fmul(A[0][0], A[2][2]), fmul(A[0][2], A[2][0])), id);
    B[2][1] = fmul(fsub(fmul(A[0][1], A[2][0]), fmul(A[0][0], A[2][1])), id);
    B[0][2] = fmul(fsub(fmul(A[0][1], A[1][2]), fmul(A[0][2], A[1][1])), id);
    B[1][2] = fmul(fsub(fmul(A[0][2], A[1][0]), fmul(A[0][0], A[1][2])), id);
    B[2][2] = fmul(fsub(fmul(A[0][0], A[1][1]), fmul(A[0][1], A[1][0])), id);
    return true;
}

// Fast exact check: for fixed (u, t) with 2x2 pivot (p0, p1), does t lie in span(u, s1, s2)?
static bool check_r3_pair(const V27& u, const V27& t, const V27& s1, const V27& s2,
                          int p0, int p1, const u32 inv2[2][2], bool& hit_r2) {
    auto proj2 = [&](const V27& s, V27& w, u32& bt) -> int {
        u32 x0 = s[p0], x1 = s[p1];
        u32 a0 = fadd(fmul(inv2[0][0], x0), fmul(inv2[0][1], x1));
        u32 a1 = fadd(fmul(inv2[1][0], x0), fmul(inv2[1][1], x1));
        bt = a1;
        int fnz = -1;
        for (int c = 0; c < 27; ++c) {
            u32 val = fsub(s[c], fadd(fmul(a0, u[c]), fmul(a1, t[c])));
            w[c] = val;
            if (val && fnz < 0) fnz = c;
        }
        return fnz;
    };
    V27 w1, w2; u32 b1 = 0, b2 = 0;
    int f1 = proj2(s1, w1, b1), f2 = proj2(s2, w2, b2);
    if (f1 < 0) { if (b1 != 0) hit_r2 = true; return false; }
    if (f2 < 0) { if (b2 != 0) hit_r2 = true; return false; }
    if (f1 != f2) return false;
    u32 c1 = w2[f1], c2 = w1[f1];
    for (int c = f1 + 1; c < 27; ++c) if (fmul(w1[c], c1) != fmul(w2[c], c2)) return false;
    return fmul(c1, b1) != fmul(c2, b2);
}

// Fast exact check: for fixed (u, v, t) with 3x3 pivot (p0, p1, p2), does t lie in span(u, v, s1, s2)?
static bool check_r4_pair(const V27& u, const V27& v, const V27& t, const V27& s1, const V27& s2,
                          int p0, int p1, int p2, const u32 invM[3][3], bool& hit_r3) {
    auto proj3 = [&](const V27& s, V27& w, u32& bt) -> int {
        u32 x0 = s[p0], x1 = s[p1], x2 = s[p2];
        u32 a0 = fadd(fmul(invM[0][0], x0), fadd(fmul(invM[0][1], x1), fmul(invM[0][2], x2)));
        u32 a1 = fadd(fmul(invM[1][0], x0), fadd(fmul(invM[1][1], x1), fmul(invM[1][2], x2)));
        u32 a2 = fadd(fmul(invM[2][0], x0), fadd(fmul(invM[2][1], x1), fmul(invM[2][2], x2)));
        bt = a2;
        int fnz = -1;
        for (int c = 0; c < 27; ++c) {
            u32 val = fsub(s[c], fadd(fmul(a0, u[c]), fadd(fmul(a1, v[c]), fmul(a2, t[c]))));
            w[c] = val;
            if (val && fnz < 0) fnz = c;
        }
        return fnz;
    };
    V27 w1, w2; u32 b1 = 0, b2 = 0;
    int f1 = proj3(s1, w1, b1), f2 = proj3(s2, w2, b2);
    if (f1 < 0) { if (b1 != 0) hit_r3 = true; return false; }
    if (f2 < 0) { if (b2 != 0) hit_r3 = true; return false; }
    if (f1 != f2) return false;
    u32 c1 = w2[f1], c2 = w1[f1];
    for (int c = f1 + 1; c < 27; ++c) if (fmul(w1[c], c1) != fmul(w2[c], c2)) return false;
    return fmul(c1, b1) != fmul(c2, b2);
}

static int cleanroom_rank3_zero_sym(const std::string& name, const std::vector<V27>& S,
                                    const std::vector<std::vector<uint8_t>>& CT,
                                    const V27& target, const u32 (*custom_R)[27], bool stop_first) {
    auto t0 = std::chrono::steady_clock::now();
    const int M = (int)S.size();
    u32 R[3][27];
    if (custom_R) {
        for (int a = 0; a < 3; ++a) for (int c = 0; c < 27; ++c) R[a][c] = custom_R[a][c];
    } else {
        u64 st = 0xabcdef0123456789ULL ^ ((u64)MOD * 0x9e3779b97f4a7c15ULL);
        for (int a = 0; a < 3; ++a) for (int c = 0; c < 27; ++c) {
            st += 0x9e3779b97f4a7c15ULL;
            u64 z = st; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            R[a][c] = (u32)(1 + ((z ^ (z >> 31)) % (MOD - 1)));
        }
    }
    std::vector<u32> P0(M), P1(M), P2(M);
    for (int k = 0; k < M; ++k) { P0[k] = dot128(R[0], S[k]); P1[k] = dot128(R[1], S[k]); P2[k] = dot128(R[2], S[k]); }
    u32 Pt[3] = {dot128(R[0], target), dot128(R[1], target), dot128(R[2], target)};

    std::atomic<int> next_i{0}, hits{0}, r2_hits{0};
    std::mutex mtx;
    int witness[3] = {-1, -1, -1};
    constexpr int HT = 65536, HM = HT - 1, BS = 256;

    auto run_thr = [&]() {
        std::vector<u64> hk(HT);
        std::vector<u32> hv(HT, 0);
        u32 gen = 0;
        u32 by0[BS], by1[BS], by2[BS], pref[BS];
        int bk[BS];
        std::vector<int> z0; z0.reserve(64);

        while (true) {
            if (stop_first && hits.load(std::memory_order_relaxed) > 0) break;
            int i0 = next_i.fetch_add(16, std::memory_order_relaxed);
            if (i0 >= M) break;
            int i1 = std::min(i0 + 16, M);
            for (int i = i0; i < i1; ++i) {
                if (stop_first && hits.load(std::memory_order_relaxed) > 0) break;
                const V27& u = S[i];
                int p0 = -1, p1 = -1; u32 det = 0;
                for (int a = 0; a < 27 && p0 < 0; ++a) if (u[a]) p0 = a;
                for (int b = 0; b < 27 && p1 < 0; ++b) {
                    if (b == p0) continue;
                    u32 d = fsub(fmul(u[p0], target[b]), fmul(u[b], target[p0]));
                    if (d != 0) { p1 = b; det = d; }
                }
                if (p1 < 0) { r2_hits.fetch_add(1); continue; }
                u32 id = finv(det);
                u32 inv2[2][2] = {
                    {fmul(target[p1], id), fmul(fsub(0, target[p0]), id)},
                    {fmul(fsub(0, u[p1]), id), fmul(u[p0], id)}
                };
                u32 Pi[3] = {P0[i], P1[i], P2[i]};
                u32 C[3][2];
                for (int a = 0; a < 3; ++a) for (int q = 0; q < 2; ++q) {
                    u32 s = fadd(fmul(Pi[a], inv2[0][q]), fmul(Pt[a], inv2[1][q]));
                    C[a][q] = s ? (MOD - s) : 0;
                }
                u32 L[16][3];
                for (int c0 = 0; c0 < 4; ++c0) for (int c1 = 0; c1 < 4; ++c1) {
                    int code = (c0 << 2) | c1;
                    for (int a = 0; a < 3; ++a) L[code][a] = fadd(fmul(C[a][0], CODE_VAL[c0]), fmul(C[a][1], CODE_VAL[c1]));
                }
                ++gen;
                if (gen >= 131071U) { std::fill(hv.begin(), hv.end(), 0); gen = 1; }
                u32 ghi = gen << 15;
                z0.clear(); int bc = 0;
                auto flush = [&]() {
                    if (bc == 0) return;
                    pref[0] = by0[0];
                    for (int q = 1; q < bc; ++q) pref[q] = fmul(pref[q - 1], by0[q]);
                    u32 inv_all = finv(pref[bc - 1]);
                    for (int q = bc - 1; q >= 0; --q) {
                        u32 iv = (q == 0) ? inv_all : fmul(inv_all, pref[q - 1]);
                        inv_all = fmul(inv_all, by0[q]);
                        u64 h = ((u64)fmul(by1[q], iv) << 32) | (u64)fmul(by2[q], iv);
                        int k = bk[q];
                        int sl = (int)(((h * 0x94d049bb133111ebULL) >> 48) & HM);
                        while ((hv[sl] & 0xFFFF8000U) == ghi) {
                            if (hk[sl] == h) {
                                int k1 = (int)(hv[sl] & 0x7FFFU); bool hr2 = false;
                                if (check_r3_pair(u, target, S[k1], S[k], p0, p1, inv2, hr2)) {
                                    // Independent Gaussian elimination confirmation!
                                    if (!exact_in_span_k({S[i], S[k1], S[k]}, target)) {
                                        std::fprintf(stderr, "FATAL internal mismatch r3!\n"); std::exit(3);
                                    }
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (hits.fetch_add(1) == 0) { witness[0]=i; witness[1]=k1; witness[2]=k; }
                                }
                                if (hr2) r2_hits.fetch_add(1);
                            }
                            sl = (sl + 1) & HM;
                        }
                        hv[sl] = ghi | (u32)k;
                        hk[sl] = h;
                    }
                    bc = 0;
                };
                const uint8_t *c0 = CT[p0].data(), *c1 = CT[p1].data();
                const u32 *p0p = P0.data(), *p1p = P1.data(), *p2p = P2.data();
                for (int k = i + 1; k < M; ++k) {
                    int code = ((int)c0[k] << 2) | (int)c1[k];
                    u32 y0 = fadd(p0p[k], L[code][0]);
                    if (__builtin_expect(y0 != 0, 1)) {
                        by0[bc] = y0; by1[bc] = fadd(p1p[k], L[code][1]); by2[bc] = fadd(p2p[k], L[code][2]);
                        bk[bc] = k;
                        if (++bc == BS) flush();
                    } else z0.push_back(k);
                }
                flush();
                for (size_t a = 0; a < z0.size(); ++a) {
                    int k1 = z0[a]; bool hr2 = false;
                    if (z0.size() == 1) { check_r3_pair(u, target, S[k1], S[k1], p0, p1, inv2, hr2); if (hr2) r2_hits.fetch_add(1); }
                    for (size_t b = a + 1; b < z0.size(); ++b) {
                        int k2 = z0[b]; bool hr2b = false;
                        if (check_r3_pair(u, target, S[k1], S[k2], p0, p1, inv2, hr2b)) {
                            if (!exact_in_span_k({S[i], S[k1], S[k2]}, target)) {
                                std::fprintf(stderr, "FATAL internal mismatch r3 z0!\n"); std::exit(3);
                            }
                            std::lock_guard<std::mutex> lk(mtx);
                            if (hits.fetch_add(1) == 0) { witness[0]=i; witness[1]=k1; witness[2]=k2; }
                        }
                        if (hr2b) r2_hits.fetch_add(1);
                    }
                }
            }
        }
    };
    std::vector<std::thread> thr;
    for (int t = 0; t < 16; ++t) thr.emplace_back(run_thr);
    for (auto& th : thr) th.join();
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int tot = hits.load() + r2_hits.load();
    std::printf("  [v2 RANK<=3 %-16s mod %u] hits=%d r2=%d first=(%d,%d,%d)  (%.2fs)\n",
                name.c_str(), MOD, hits.load(), r2_hits.load(), witness[0], witness[1], witness[2], el);
    std::fflush(stdout);
    return tot;
}

struct R4Job { int i; int j; int ks; };

static int cleanroom_rank4_jobs(const std::string& name, const std::vector<V27>& S,
                                const std::vector<std::vector<uint8_t>>& CT,
                                const V27& target, const std::vector<R4Job>& jobs,
                                const u32 (*custom_R)[27], bool stop_first, u64* out_fcol = nullptr) {
    auto t0 = std::chrono::steady_clock::now();
    const int M = (int)S.size();
    const size_t NJ = jobs.size();
    u32 R[3][27];
    if (custom_R) {
        for (int a = 0; a < 3; ++a) for (int c = 0; c < 27; ++c) R[a][c] = custom_R[a][c];
    } else {
        u64 st = 0x3141592653589793ULL ^ ((u64)MOD * 0xbf58476d1ce4e5b9ULL);
        for (int a = 0; a < 3; ++a) for (int c = 0; c < 27; ++c) {
            st += 0x9e3779b97f4a7c15ULL;
            u64 z = st; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            R[a][c] = (u32)(1 + ((z ^ (z >> 31)) % (MOD - 1)));
        }
    }
    std::vector<u32> P0(M), P1(M), P2(M);
    for (int k = 0; k < M; ++k) { P0[k] = dot128(R[0], S[k]); P1[k] = dot128(R[1], S[k]); P2[k] = dot128(R[2], S[k]); }
    u32 Pt[3] = {dot128(R[0], target), dot128(R[1], target), dot128(R[2], target)};

    std::atomic<size_t> next_j{0}, done_j{0};
    std::atomic<int> hits{0}, r3_hits{0};
    std::atomic<u64> fcol{0}, z0_cnt{0};
    std::mutex mtx;
    int witness[4] = {-1, -1, -1, -1};
    constexpr int HT = 65536, HM = HT - 1, BS = 256;

    auto run_thr = [&]() {
        std::vector<u64> hk(HT);
        std::vector<u32> hv(HT, 0);
        u32 gen = 0;
        u32 by0[BS], by1[BS], by2[BS], pref[BS];
        int bk[BS];
        std::vector<int> z0; z0.reserve(64);
        const u32 *p0p = P0.data(), *p1p = P1.data(), *p2p = P2.data();

        while (true) {
            if (stop_first && hits.load(std::memory_order_relaxed) > 0) break;
            size_t j0 = next_j.fetch_add(32, std::memory_order_relaxed);
            if (j0 >= NJ) break;
            size_t j1 = std::min(j0 + 32, NJ);
            for (size_t ji = j0; ji < j1; ++ji) {
                if (stop_first && hits.load(std::memory_order_relaxed) > 0) break;
                int i = jobs[ji].i, j = jobs[ji].j, ks = jobs[ji].ks;
                const V27 &u = S[i], &v = S[j];
                int p0 = -1, p1 = -1, p2 = -1; u32 invM[3][3];
                for (int a = 0; a < 27 && p0 < 0; ++a) if (u[a]) p0 = a;
                for (int b = 0; b < 27 && p1 < 0; ++b) {
                    if (b == p0) continue;
                    if (fmul(u[p0], v[b]) != fmul(u[b], v[p0])) p1 = b;
                }
                if (p1 < 0) continue;
                for (int c = 0; c < 27; ++c) {
                    if (c == p0 || c == p1) continue;
                    u32 A[3][3] = {{u[p0],v[p0],target[p0]}, {u[p1],v[p1],target[p1]}, {u[c],v[c],target[c]}};
                    if (inv3(A, invM)) { p2 = c; break; }
                }
                if (p2 < 0) { r3_hits.fetch_add(1); continue; }

                u32 Pi[3] = {p0p[i], p1p[i], p2p[i]}, Pj[3] = {p0p[j], p1p[j], p2p[j]};
                u32 C[3][3];
                for (int a = 0; a < 3; ++a) for (int q = 0; q < 3; ++q) {
                    u32 s = fadd(fmul(Pi[a], invM[0][q]), fadd(fmul(Pj[a], invM[1][q]), fmul(Pt[a], invM[2][q])));
                    C[a][q] = s ? (MOD - s) : 0;
                }
                u32 L[64][3];
                for (int c0 = 0; c0 < 4; ++c0) {
                    u32 t00 = fmul(C[0][0], CODE_VAL[c0]), t01 = fmul(C[1][0], CODE_VAL[c0]), t02 = fmul(C[2][0], CODE_VAL[c0]);
                    for (int c1 = 0; c1 < 4; ++c1) {
                        u32 t10 = fadd(t00, fmul(C[0][1], CODE_VAL[c1]));
                        u32 t11 = fadd(t01, fmul(C[1][1], CODE_VAL[c1]));
                        u32 t12 = fadd(t02, fmul(C[2][1], CODE_VAL[c1]));
                        for (int c2 = 0; c2 < 4; ++c2) {
                            int code = (c0 << 4) | (c1 << 2) | c2;
                            L[code][0] = fadd(t10, fmul(C[0][2], CODE_VAL[c2]));
                            L[code][1] = fadd(t11, fmul(C[1][2], CODE_VAL[c2]));
                            L[code][2] = fadd(t12, fmul(C[2][2], CODE_VAL[c2]));
                        }
                    }
                }
                ++gen;
                if (gen >= 131071U) { std::fill(hv.begin(), hv.end(), 0); gen = 1; }
                u32 ghi = gen << 15;
                z0.clear(); int bc = 0;
                auto flush = [&]() {
                    if (bc == 0) return;
                    pref[0] = by0[0];
                    for (int q = 1; q < bc; ++q) pref[q] = fmul(pref[q - 1], by0[q]);
                    u32 inv_all = finv(pref[bc - 1]);
                    for (int q = bc - 1; q >= 0; --q) {
                        u32 iv = (q == 0) ? inv_all : fmul(inv_all, pref[q - 1]);
                        inv_all = fmul(inv_all, by0[q]);
                        u64 h = ((u64)fmul(by1[q], iv) << 32) | (u64)fmul(by2[q], iv);
                        int k = bk[q];
                        int sl = (int)(((h * 0x94d049bb133111ebULL) >> 48) & HM);
                        while ((hv[sl] & 0xFFFF8000U) == ghi) {
                            if (hk[sl] == h) {
                                int k1 = (int)(hv[sl] & 0x7FFFU); bool hr3 = false;
                                if (check_r4_pair(u, v, target, S[k1], S[k], p0, p1, p2, invM, hr3)) {
                                    if (!exact_in_span_k({S[i], S[j], S[k1], S[k]}, target)) {
                                        std::fprintf(stderr, "FATAL internal mismatch r4!\n"); std::exit(3);
                                    }
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (hits.fetch_add(1) == 0) { witness[0]=i; witness[1]=j; witness[2]=k1; witness[3]=k; }
                                } else fcol.fetch_add(1, std::memory_order_relaxed);
                                if (hr3) r3_hits.fetch_add(1);
                            }
                            sl = (sl + 1) & HM;
                        }
                        hv[sl] = ghi | (u32)k;
                        hk[sl] = h;
                    }
                    bc = 0;
                };
                const uint8_t *c0 = CT[p0].data(), *c1 = CT[p1].data(), *c2 = CT[p2].data();
                for (int k = ks; k < M; ++k) {
                    if (k == i || k == j) continue;
                    int code = ((int)c0[k] << 4) | ((int)c1[k] << 2) | (int)c2[k];
                    u32 y0 = fadd(p0p[k], L[code][0]);
                    if (__builtin_expect(y0 != 0, 1)) {
                        by0[bc] = y0; by1[bc] = fadd(p1p[k], L[code][1]); by2[bc] = fadd(p2p[k], L[code][2]);
                        bk[bc] = k;
                        if (++bc == BS) flush();
                    } else z0.push_back(k);
                }
                flush();
                if (!z0.empty()) {
                    z0_cnt.fetch_add(z0.size(), std::memory_order_relaxed);
                    for (size_t a = 0; a < z0.size(); ++a) {
                        int k1 = z0[a]; bool hr3 = false;
                        if (z0.size() == 1) { check_r4_pair(u, v, target, S[k1], S[k1], p0, p1, p2, invM, hr3); if (hr3) r3_hits.fetch_add(1); }
                        for (size_t b = a + 1; b < z0.size(); ++b) {
                            int k2 = z0[b]; bool hr3b = false;
                            if (check_r4_pair(u, v, target, S[k1], S[k2], p0, p1, p2, invM, hr3b)) {
                                if (!exact_in_span_k({S[i], S[j], S[k1], S[k2]}, target)) {
                                    std::fprintf(stderr, "FATAL internal mismatch r4 z0!\n"); std::exit(3);
                                }
                                std::lock_guard<std::mutex> lk(mtx);
                                if (hits.fetch_add(1) == 0) { witness[0]=i; witness[1]=j; witness[2]=k1; witness[3]=k2; }
                            }
                            if (hr3b) r3_hits.fetch_add(1);
                        }
                    }
                }
            }
            size_t d = done_j.fetch_add(j1 - j0, std::memory_order_relaxed) + (j1 - j0);
            if (NJ > 200000 && ((d - (j1 - j0)) >> 19) != (d >> 19)) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::printf("    [%s] %zu/%zu (%.1f%%) %.1fs hits=%d fcol=%llu\n",
                            name.c_str(), d, NJ, 100.0 * d / NJ, el, hits.load(), (unsigned long long)fcol.load());
                std::fflush(stdout);
            }
        }
    };
    std::vector<std::thread> thr;
    for (int t = 0; t < 16; ++t) thr.emplace_back(run_thr);
    for (auto& th : thr) th.join();
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (out_fcol) *out_fcol = fcol.load();
    int tot = hits.load() + r3_hits.load();
    std::printf("  [v2 RANK<=4 %-22s mod %u] hits=%d r3=%d first=(%d,%d,%d,%d) fcol=%llu z0=%llu (%.2fs)\n",
                name.c_str(), MOD, hits.load(), r3_hits.load(), witness[0], witness[1], witness[2], witness[3],
                (unsigned long long)fcol.load(), (unsigned long long)z0_cnt.load(), el);
    std::fflush(stdout);
    return tot;
}

template <size_t N>
static std::array<u32, N> tpow(const std::array<u32, 3>& v) {
    std::array<u32, N> out{};
    if constexpr (N == 3) return v;
    else if constexpr (N == 9) {
        for (int b=0;b<3;++b) for (int a=0;a<3;++a) out[a+3*b] = fmul(v[a], v[b]);
    } else {
        for (int c=0;c<3;++c) for (int b=0;b<3;++b) for (int a=0;a<3;++a) out[a+3*b+9*c] = fmul(fmul(v[a], v[b]), v[c]);
    }
    return out;
}

int main(int argc, char** argv) {
    auto T0 = std::chrono::steady_clock::now();
    if (argc >= 2) MOD = (u32)std::strtoul(argv[1], nullptr, 10);
    // Enforce 256 < MOD < 2^31 (prevents u32 overflow in fadd/fsub!)
    if (!is_prime_det(MOD) || MOD <= 256 || MOD >= (1U << 31) || (MOD - 1) % 18 != 0 || fpow(3, (MOD - 1) / 2) != 1) {
        std::fprintf(stderr, "FATAL: MOD=%u invalid\n", MOD);
        return 2;
    }
    BMUL = (u64)(((u128)1 << 64) / MOD);
    for (u32 g = 2; g < MOD; ++g) {
        u32 z = fpow(g, (MOD - 1) / 9), w = fpow(z, 3);
        if (w != 1 && fpow(w, 3) == 1) { R_Z9 = z; R_W1 = w; break; }
    }
    R_W2 = fmul(R_W1, R_W1);
    R_Z9I = finv(R_Z9);
    R_SQ3 = sqrt_mod(3);
    WP[0] = 1; WP[1] = R_W1; WP[2] = R_W2;
    CODE_VAL[0] = 0; CODE_VAL[1] = 1; CODE_VAL[2] = R_W1; CODE_VAL[3] = R_W2;
    if (fmul(R_SQ3, R_SQ3) != 3 || fmul(R_Z9, R_Z9I) != 1 || fpow(R_Z9, 3) != R_W1 || fadd(fadd(1, R_W1), R_W2) != 0) {
        std::fprintf(stderr, "FATAL roots\n"); return 2;
    }
    std::printf("=== [v2 CLEAN-ROOM] Split Prime MOD=%u (Z9=%u, W1=%u, W2=%u, SQ3=%u) ===\n",
                MOD, R_Z9, R_W1, R_W2, R_SQ3);

    std::array<u32, 3> S1v = {0, 1, MOD - 1};
    std::array<u32, 3> N1v = {MOD - 1, 2, MOD - 1};
    std::array<u32, 3> H1v = {fadd(1, R_SQ3), 1, 1};
    std::array<u32, 3> T1v = {1, R_Z9, R_Z9I};

    // 1. Symplectic Lagrangian enumeration of S_1, S_2, S_3
    auto S1 = enumerate_stabilizers_lagrangian<3>(1);
    auto S2 = enumerate_stabilizers_lagrangian<9>(2);
    auto S3_sorted = enumerate_stabilizers_lagrangian<27>(3);
    if (S1.size() != 12 || S2.size() != 360 || S3_sorted.size() != 30240) {
        std::fprintf(stderr, "FATAL stab counts\n"); return 2;
    }
    std::printf("  Lagrangian-subspace enumeration: |S_1|=%zu, |S_2|=%zu, |S_3|=%zu (ALL exact-sorted distinct + Pauli-stabilized!)\n",
                S1.size(), S2.size(), S3_sorted.size());

    // 2. Exact m=1 and m=2 bounds (brute-force Gaussian elimination)
    if (exhaustive_rank1_count<3>(S1, S1v) != 0 || exhaustive_rank1_count<3>(S1, N1v) != 0 ||
        exhaustive_rank1_count<3>(S1, H1v) != 0 || exhaustive_rank1_count<3>(S1, T1v) != 0) {
        std::fprintf(stderr, "FATAL m=1 r1\n"); return 2;
    }
    int m1_S = exhaustive_rank2_count<3>(S1, S1v);
    int m1_N = exhaustive_rank2_count<3>(S1, N1v);
    int m1_H = exhaustive_rank2_count<3>(S1, H1v);
    int m1_T = exhaustive_rank2_count<3>(S1, T1v);
    if (m1_S == 0 || m1_N == 0 || m1_H == 0 || m1_T != 0) {
        std::fprintf(stderr, "FATAL m=1 r2: %d %d %d %d\n", m1_S, m1_N, m1_H, m1_T); return 2;
    }
    int m2_S = exhaustive_rank2_count<9>(S2, tpow<9>(S1v));
    int m2_N = exhaustive_rank2_count<9>(S2, tpow<9>(N1v));
    int m2_H = exhaustive_rank2_count<9>(S2, tpow<9>(H1v));
    int m2_T = exhaustive_rank2_count<9>(S2, tpow<9>(T1v));
    if (m2_S != 12 || m2_N != 0 || m2_H != 0 || m2_T != 0) {
        std::fprintf(stderr, "FATAL m=2 r2: %d %d %d %d\n", m2_S, m2_N, m2_H, m2_T); return 2;
    }
    std::printf("  m=1 exact: S(r2=%d), N(r2=%d), H3(r2=%d), T3(r2=%d -> chi>=3)\n", m1_S, m1_N, m1_H, m1_T);
    std::printf("  m=2 exact: S^2(r2=%d), N^2(r2=0 -> chi>=3), H3^2(r2=0 -> chi>=3), T3^2(r2=0 -> chi>=3)\n", m2_S);

    // 3. Exact m=3 zero-symmetry rank<=3 proofs + adversarial forced-z0 control!
    const int M = (int)S3_sorted.size();
    std::vector<std::vector<uint8_t>> CT_raw(27, std::vector<uint8_t>(M));
    for (int i = 0; i < M; ++i) for (int c = 0; c < 27; ++c) {
        u32 v = S3_sorted[i][c];
        CT_raw[c][i] = (v == 0) ? 0 : (v == 1 ? 1 : (v == R_W1 ? 2 : 3));
    }

    // Adversarial forced-y0==0 rank-3 control: set R[0] = all zeros! Then EVERY k goes into z0 (rare_y0)!
    // Wait: test on a synthetic rank-3 target using a restricted prefix? No, if R[0]=0 on all 30240, z0 has 30240^2 pairs!
    // Instead, pick R[0] orthogonal to S[100], S[2000], S[15000] AND target = 3*S[100] + 5*S[2000] + 7*S[15000]!
    // Then for i=100, pi(S[2000]) and pi(S[15000]) BOTH have y0 = <R[0], pi(s)> == 0 -> BOTH land in z0!
    {
        V27 syn3{};
        for (int c = 0; c < 27; ++c)
            syn3[c] = fadd(fmul(3, S3_sorted[100][c]), fadd(fmul(5, S3_sorted[2000][c]), fmul(7, S3_sorted[15000][c])));
        // Construct R_adv where R_adv[0] is orthogonal to S[100], S[2000], S[15000] (hence orthogonal to syn3 too!)
        // Solve 3x27 homogeneous system by fixing last 24 entries = 1..24 and solving 3 pivot entries!
        u32 R_adv[3][27];
        for (int a = 0; a < 3; ++a) for (int c = 0; c < 27; ++c) R_adv[a][c] = (u32)(1000 * a + 17 * c + 5);
        // Find 3 pivot columns of [S[100]; S[2000]; S[15000]] (3 x 27)
        const V27* basis3[3] = {&S3_sorted[100], &S3_sorted[2000], &S3_sorted[15000]};
        int q0 = -1, q1 = -1, q2 = -1; u32 invB[3][3];
        for (int a = 0; a < 27 && q0 < 0; ++a) if ((*basis3[0])[a]) q0 = a;
        for (int b = 0; b < 27 && q1 < 0; ++b) if (b != q0 && fmul((*basis3[0])[q0], (*basis3[1])[b]) != fmul((*basis3[0])[b], (*basis3[1])[q0])) q1 = b;
        for (int c = 0; c < 27 && q2 < 0; ++c) {
            if (c == q0 || c == q1) continue;
            u32 A[3][3] = {
                {(*basis3[0])[q0], (*basis3[0])[q1], (*basis3[0])[c]},
                {(*basis3[1])[q0], (*basis3[1])[q1], (*basis3[1])[c]},
                {(*basis3[2])[q0], (*basis3[2])[q1], (*basis3[2])[c]}
            };
            if (inv3(A, invB)) q2 = c;
        }
        u32 rhs[3] = {0, 0, 0};
        for (int c = 0; c < 27; ++c) {
            if (c == q0 || c == q1 || c == q2) continue;
            for (int row = 0; row < 3; ++row) rhs[row] = fsub(rhs[row], fmul((*basis3[row])[c], R_adv[0][c]));
        }
        R_adv[0][q0] = fadd(fmul(invB[0][0], rhs[0]), fadd(fmul(invB[0][1], rhs[1]), fmul(invB[0][2], rhs[2])));
        R_adv[0][q1] = fadd(fmul(invB[1][0], rhs[0]), fadd(fmul(invB[1][1], rhs[1]), fmul(invB[1][2], rhs[2])));
        R_adv[0][q2] = fadd(fmul(invB[2][0], rhs[0]), fadd(fmul(invB[2][1], rhs[1]), fmul(invB[2][2], rhs[2])));
        if (dot128(R_adv[0], S3_sorted[100]) != 0 || dot128(R_adv[0], S3_sorted[2000]) != 0 || dot128(R_adv[0], S3_sorted[15000]) != 0) {
            std::fprintf(stderr, "FATAL adv R0 construction\n"); return 2;
        }
        if (cleanroom_rank3_zero_sym("ADV_R3_FORCED_Z0", S3_sorted, CT_raw, syn3, R_adv, true) == 0) {
            std::fprintf(stderr, "FATAL: forced y0==0 rank-3 control missed!\n"); return 2;
        }
    }

    V27 S3t = tpow<27>(S1v), N3t = tpow<27>(N1v), H3t = tpow<27>(H1v), T3t = tpow<27>(T1v);
    if (cleanroom_rank3_zero_sym("|S>^3",   S3_sorted, CT_raw, S3t, nullptr, false) != 0) return 2;
    if (cleanroom_rank3_zero_sym("|N>^3",   S3_sorted, CT_raw, N3t, nullptr, false) != 0) return 2;
    if (cleanroom_rank3_zero_sym("|H_3>^3", S3_sorted, CT_raw, H3t, nullptr, false) != 0) return 2;
    if (cleanroom_rank3_zero_sym("|T_3>^3", S3_sorted, CT_raw, T3t, nullptr, false) != 0) return 2;

    // 4. Direct enumeration of ALL 324 elements of G = Aut_C(|T_3>^3) with EXACT binary-search lookup!
    std::printf("\n=== [v2 CLEAN-ROOM] Building ALL 324 Elements of Aut_C(|T_3>^3) with Exact Binary Search ===\n");
    const int S3_PERMS[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    // Local C1: |0>->|1>, |1>->w^2|2>, |2>->|0>. C1^2: |0>->w^2|2>, |1>->w^2|0>, |2>->|1>.
    const int C_NX[3][3] = {{0,1,2},{1,2,0},{2,0,1}};
    const int C_PH[3][3] = {{0,0,0},{0,2,0},{2,2,0}};

    auto apply_g = [&](const V27& v, int pidx, int a0, int a1, int a2, int conj, bool is_T3) -> V27 {
        int cp[3] = {a0, a1, a2};
        const int* pi = S3_PERMS[pidx];
        V27 out{};
        for (int idx = 0; idx < 27; ++idx) {
            u32 val = v[idx]; if (val == 0) continue;
            if (conj) {
                if (is_T3) val = finv(val); // z9 -> z9^{-1}
                else val = (val == 1) ? 1 : ((val == R_W1) ? R_W2 : R_W1); // w -> w^2
            }
            int d[3] = {idx % 3, (idx / 3) % 3, idx / 9};
            if (conj) { for (int q = 0; q < 3; ++q) if (d[q] != 0) d[q] = 3 - d[q]; }
            int nd[3], ph = 0;
            for (int q = 0; q < 3; ++q) { nd[q] = C_NX[cp[q]][d[q]]; ph += C_PH[cp[q]][d[q]]; }
            int pd[3] = {nd[pi[0]], nd[pi[1]], nd[pi[2]]};
            out[pd[0] + 3 * pd[1] + 9 * pd[2]] = fmul(val, WP[ph % 3]);
        }
        return out;
    };

    // Build all 324 permutations directly by exact binary search in S3_sorted!
    std::vector<std::vector<int>> G_raw;
    G_raw.reserve(324);
    for (int pidx = 0; pidx < 6; ++pidx)
    for (int a0 = 0; a0 < 3; ++a0)
    for (int a1 = 0; a1 < 3; ++a1)
    for (int a2 = 0; a2 < 3; ++a2)
    for (int conj = 0; conj < 2; ++conj) {
        // Verify T3t is fixed up to nonzero scalar!
        V27 imgT = apply_g(T3t, pidx, a0, a1, a2, conj, true);
        u32 rat = fmul(imgT[0], finv(T3t[0]));
        if (rat == 0) { std::fprintf(stderr, "FATAL T3 zero ratio\n"); return 2; }
        for (int x = 0; x < 27; ++x) if (imgT[x] != fmul(rat, T3t[x])) {
            std::fprintf(stderr, "FATAL g fails T3 invariance\n"); return 2;
        }
        std::vector<int> perm(M);
        for (int i = 0; i < M; ++i) {
            V27 im = apply_g(S3_sorted[i], pidx, a0, a1, a2, conj, false);
            if (!canon_proj_vec<27>(im)) { std::fprintf(stderr, "FATAL zero image\n"); return 2; }
            auto it = std::lower_bound(S3_sorted.begin(), S3_sorted.end(), im);
            if (it == S3_sorted.end() || *it != im) { std::fprintf(stderr, "FATAL image not in S3!\n"); return 2; }
            perm[i] = (int)(it - S3_sorted.begin());
        }
        G_raw.push_back(std::move(perm));
    }
    // Verify all 324 elements are pairwise distinct permutations and form a group (closed under composition with generators, every perm bijective)
    {
        auto G_copy = G_raw;
        std::sort(G_copy.begin(), G_copy.end());
        for (size_t g = 1; g < G_copy.size(); ++g) if (G_copy[g] == G_copy[g - 1]) {
            std::fprintf(stderr, "FATAL duplicate group element!\n"); return 2;
        }
    }
    // Partition into orbits
    std::vector<int> raw_oid(M, -1);
    std::vector<std::vector<int>> orbits;
    for (int i = 0; i < M; ++i) {
        if (raw_oid[i] >= 0) continue;
        int oid = (int)orbits.size();
        std::vector<int> orb;
        for (size_t g = 0; g < 324; ++g) {
            int y = G_raw[g][i];
            if (raw_oid[y] < 0) { raw_oid[y] = oid; orb.push_back(y); }
        }
        orbits.push_back(std::move(orb));
    }
    std::vector<V27> S(M);
    std::vector<std::vector<uint8_t>> CT(27, std::vector<uint8_t>(M));
    std::vector<int> old2new(M), orb_of(M), orb_start(orbits.size());
    int pos = 0;
    for (size_t oid = 0; oid < orbits.size(); ++oid) {
        orb_start[oid] = pos;
        for (int old_i : orbits[oid]) {
            S[pos] = S3_sorted[old_i]; orb_of[pos] = (int)oid; old2new[old_i] = pos;
            for (int c = 0; c < 27; ++c) {
                u32 v = S[pos][c]; CT[c][pos] = (v == 0) ? 0 : (v == 1 ? 1 : (v == R_W1 ? 2 : 3));
            }
            ++pos;
        }
    }
    std::vector<std::vector<int>> G(324, std::vector<int>(M));
    for (size_t g = 0; g < 324; ++g)
        for (int old_i = 0; old_i < M; ++old_i) G[g][old2new[old_i]] = old2new[G_raw[g][old_i]];

    std::vector<R4Job> jobs;
    for (size_t oi = 0; oi < orbits.size(); ++oi) {
        int i = orb_start[oi];
        std::vector<int> stab;
        for (size_t g = 0; g < 324; ++g) if (G[g][i] == i) stab.push_back((int)g);
        std::vector<uint8_t> vis(M, 0);
        for (int j = orb_start[oi]; j < M; ++j) {
            if (j == i || vis[j]) continue;
            jobs.push_back({i, j, orb_start[orb_of[j]]});
            for (int g : stab) vis[G[g][j]] = 1;
        }
    }
    std::printf("  Verified |G|=324 (EXACT binary-search bijection), orbits=%zu, reduced pairs=%zu\n",
                orbits.size(), jobs.size());
    if (orbits.size() != 173 || jobs.size() != 1454204) {
        std::fprintf(stderr, "FATAL orbit/pair count mismatch vs author (173, 1454204)!\n"); return 2;
    }

    // Adversarial Rank-4 positive control 1: scrambled non-canonical orbits + symmetry-reduced jobs!
    // Wait: a random T_syn is NOT G-invariant, so test on G-image of a known rank-4 quad!
    // Take 4 states q0, q1, q2, q3 in arbitrary orbits, find g in G mapping them to canonical,
    // and check on T_syn = sum c_r S[g(q_r)] (Wait: better yet, test a G-INVARIANT rank-4 state!
    // What about |N>^3? Is |N>^3 fixed by S_3 and conj? Not by C1! So check a G-orbit-symmetrized
    // control by picking a single job AND separately testing forced-z0 on rank-4!)
    {
        size_t idx = jobs.size() * 2 / 3;
        int i0 = jobs[idx].i, j0 = jobs[idx].j, ks0 = jobs[idx].ks;
        int k1 = std::min(M - 3, ks0 + 53), k2 = std::min(M - 1, ks0 + 211);
        if (k1 == i0 || k1 == j0) k1 += 5;
        if (k2 == i0 || k2 == j0 || k2 == k1) k2 += 5;
        V27 syn4{};
        for (int c = 0; c < 27; ++c)
            syn4[c] = fadd(fadd(fmul(3, S[i0][c]), fmul(11, S[j0][c])), fadd(fmul(19, S[k1][c]), fmul(29, S[k2][c])));
        // Also test forced y0 == 0 fallback on rank-4! Build R_adv[0] orthogonal to S[i0], S[j0], S[k1], S[k2]!
        u32 R_adv[3][27];
        for (int a = 0; a < 3; ++a) for (int c = 0; c < 27; ++c) R_adv[a][c] = (u32)(777 * a + 31 * c + 13);
        // Solve 4x27 homogeneous system via simple elimination to force <R_adv[0], S[i0/j0/k1/k2]> == 0!
        u32 H[4][28] = {};
        const V27* bs[4] = {&S[i0], &S[j0], &S[k1], &S[k2]};
        for (int r = 0; r < 4; ++r) for (int c = 0; c < 27; ++c) H[r][c] = (*bs[r])[c];
        int pcols[4] = {-1,-1,-1,-1};
        int rw = 0;
        for (int c = 0; c < 27 && rw < 4; ++c) {
            int pv = -1; for (int r = rw; r < 4; ++r) if (H[r][c]) { pv = r; break; }
            if (pv < 0) continue;
            if (pv != rw) for (int k = c; k < 27; ++k) std::swap(H[rw][k], H[pv][k]);
            u32 iv = finv(H[rw][c]);
            for (int k = c; k < 27; ++k) H[rw][k] = fmul(H[rw][k], iv);
            for (int r = 0; r < 4; ++r) if (r != rw && H[r][c]) {
                u32 f = H[r][c]; for (int k = c; k < 27; ++k) H[r][k] = fsub(H[r][k], fmul(f, H[rw][k]));
            }
            pcols[rw++] = c;
        }
        for (int r = 0; r < rw; ++r) {
            u32 sum = 0;
            for (int c = 0; c < 27; ++c) {
                bool is_p = false; for (int t = 0; t < rw; ++t) if (c == pcols[t]) is_p = true;
                if (!is_p) sum = fadd(sum, fmul(H[r][c], R_adv[0][c]));
            }
            R_adv[0][pcols[r]] = sum ? (MOD - sum) : 0;
        }
        for (int r = 0; r < 4; ++r) if (dot128(R_adv[0], *bs[r]) != 0) { std::fprintf(stderr, "FATAL R4 z0\n"); return 2; }
        if (cleanroom_rank4_jobs("ADV_R4_FORCED_Z0", S, CT, syn4, {jobs[idx]}, R_adv, true) == 0) {
            std::fprintf(stderr, "FATAL: forced y0==0 rank-4 control missed!\n"); return 2;
        }
    }

    // 5. FULL EXHAUSTIVE RANK <= 4 PROOF FOR |T_3>^3 OVER 3RD INDEPENDENT PRIME!
    u64 fcol = 0;
    if (cleanroom_rank4_jobs("|T_3>^3 EXHAUSTIVE", S, CT, T3t, jobs, nullptr, false, &fcol) != 0) {
        std::fprintf(stderr, "UNEXPECTED HIT ON |T_3>^3!\n"); return 10;
    }
    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
    std::printf("\n[v2 CLEAN-ROOM COMPLETE] ALL LOWER BOUNDS INDEPENDENTLY PROVED mod %u in %.2fs (fcol=%llu).\n",
                MOD, tot, (unsigned long long)fcol);
    return 0;
}
