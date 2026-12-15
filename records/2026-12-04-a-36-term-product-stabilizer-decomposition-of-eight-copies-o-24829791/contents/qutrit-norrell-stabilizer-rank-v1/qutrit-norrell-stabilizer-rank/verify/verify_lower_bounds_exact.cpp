// UNIFIED ZERO-FLOAT EXACT FINITE-FIELD LOWER-BOUND PROVER FOR 1-, 2-, AND 3-QUTRIT MAGIC STATES
//
// Proves with ZERO floating-point arithmetic over any split prime P > 256 with 18 | (P-1) and (3/P) = +1
// (e.g. P = 1000000009 and P = 1000000297):
//   - Complete Pauli-stabilizer certification of ALL |S_1|=12, |S_2|=360, |S_3|=30,240 qutrit stabilizer states.
//   - m = 1 exact lower bounds: chi(|S>)>=2, chi(|N>)>=2, chi(|H_3>)>=2, chi(|T_3>)>=3.
//   - m = 2 exact lower bounds: chi(|S>^2)>=2 (HIT r=2), chi(|N>^2)>=3, chi(|H_3>^2)>=3, chi(|T_3>^2)>=3.
//   - m = 3 ZERO-SYMMETRY exhaustive rank-<=3 proofs across ALL C(30240, 3) = 4,608,409,085,280 triples:
//       chi(|S>^3) >= 4 (hence exact chi(|S>^3) = chi(|S>^4) = 4!),
//       chi(|N>^3) >= 4 (hence exact chi(|N>^3) = 4!),
//       chi(|H_3>^3) >= 4 (hence exact chi(|H_3>^3) = 4!),
//       chi(|T_3>^3) >= 4.
//   - m = 3 exhaustive rank-<=4 proof for |T_3>^3 across ALL C(30240, 4) = 34,836,116,377,902,840 quadruples:
//       chi(|T_3>^3) >= 5 (strictly separating |T_3> from |S>, |N>, |H_3> at m = 3!).
//
// Soundness (Hadamard minor norm bound):
//   Unnormalized stabilizer states have entries in {0, 1, w, w^2} \subset Z[w].
//   Any nonzero r x r minor D (r <= 4) of a stabilizer matrix satisfies |D| <= r^{r/2} <= 16,
//   so N_{Q(w)/Q}(D) = |D|^2 <= 256 < P. Under the ring homomorphism O_K -> F_p (K = Q(z9, sqrt(3))),
//   every nonzero <=4 x <=4 stabilizer minor stays nonzero mod P, so no Cramer denominator vanishes mod P.
//   Hence ZERO rank-<=r decompositions over F_P implies chi_C >= r + 1 over C (EXACT, ZERO FLOATS).
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using u128 = __uint128_t;

static u32 P = 1000000009U;
static u64 BARRETT_M = 0;
static u32 Z9 = 0, Z9_INV = 0, W1 = 0, W2 = 0, SQRT3 = 0;
static u32 W4[4] = {0, 1, 0, 0};

static inline u32 addm(u32 a, u32 b) { u32 s = a + b; return s >= P ? s - P : s; }
static inline u32 subm(u32 a, u32 b) { return a >= b ? a - b : a + P - b; }
static inline u32 mulm(u32 a, u32 b) {
    u64 x = (u64)a * b;
    u64 q = (u64)(((u128)x * BARRETT_M) >> 64);
    u64 r = x - q * P;
    return (u32)(r >= P ? r - P : r);
}
static u32 modpow(u64 a, u64 e) {
    u64 r = 1; a %= P;
    while (e) { if (e & 1) r = r * a % P; a = a * a % P; e >>= 1; }
    return (u32)r;
}
static bool is_prime_u32(u32 n) {
    if (n < 2) return false;
    for (u32 d : {2U, 3U, 5U, 7U, 11U, 13U, 17U, 19U, 23U, 29U, 31U, 37U}) {
        if (n == d) return true;
        if (n % d == 0) return false;
    }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    auto powm = [&](u64 a, u64 e) {
        u64 r = 1; a %= n;
        while (e) { if (e & 1) r = (u128)r * a % n; a = (u128)a * a % n; e >>= 1; }
        return r;
    };
    for (u64 a : {2ULL, 7ULL, 61ULL}) {
        if (a % n == 0) continue;
        u64 x = powm(a, d);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) { x = (u128)x * x % n; if (x == n - 1) { comp = false; break; } }
        if (comp) return false;
    }
    return true;
}

// Tonelli-Shanks for exact sqrt(n) mod P
static u32 mod_sqrt(u32 n) {
    if (modpow(n, (P - 1) / 2) != 1) return 0;
    u32 q = P - 1, s = 0;
    while ((q & 1) == 0) { q >>= 1; ++s; }
    if (s == 1) return modpow(n, (P + 1) / 4);
    u32 z = 2;
    while (modpow(z, (P - 1) / 2) != P - 1) ++z;
    u32 m = s, c = modpow(z, q), t = modpow(n, q), r = modpow(n, (q + 1) / 2);
    while (t != 1) {
        u32 i = 1, tt = mulm(t, t);
        while (tt != 1) { tt = mulm(tt, tt); ++i; }
        u32 b = modpow(c, 1ULL << (m - i - 1));
        m = i; c = mulm(b, b); t = mulm(t, c); r = mulm(r, b);
    }
    return r;
}

using Vec27 = std::array<u32, 27>;

// =============================================================================
// Generic m-qutrit stabilizer verification (Pauli group certification!)
// =============================================================================
static int rank_mod3_mat(std::vector<std::vector<int>> mat) {
    int rows = (int)mat.size(), cols = (int)mat[0].size(), rk = 0;
    for (int c = 0; c < cols && rk < rows; ++c) {
        int piv = -1;
        for (int r = rk; r < rows; ++r) if (mat[r][c] % 3 != 0) { piv = r; break; }
        if (piv < 0) continue;
        std::swap(mat[rk], mat[piv]);
        int inv = (mat[rk][c] % 3 == 1) ? 1 : 2;
        for (int j = c; j < cols; ++j) mat[rk][j] = (mat[rk][j] * inv) % 3;
        for (int r = 0; r < rows; ++r) {
            if (r == rk || mat[r][c] % 3 == 0) continue;
            int f = mat[r][c] % 3;
            for (int j = c; j < cols; ++j) mat[r][j] = (mat[r][j] - f * mat[rk][j] + 9) % 3;
        }
        ++rk;
    }
    return rk;
}

// Verify an m-qutrit state `vec` (length 3^m) is stabilized by `m` explicit commuting independent Paulis!
// Each gen is {a[0..m-1], b[0..m-1], c} representing w^c X^a Z^b.
struct PauliGen { std::array<int, 3> a; std::array<int, 3> b; int c; };

static bool verify_pauli_stabilizer(int m, const u32* vec, const std::vector<PauliGen>& gens) {
    if ((int)gens.size() != m) return false;
    int N = (m == 1) ? 3 : (m == 2 ? 9 : 27);
    bool nz = false;
    for (int x = 0; x < N; ++x) if (vec[x]) { nz = true; break; }
    if (!nz) return false;
    // 1. Independence (rank m over F_3)
    std::vector<std::vector<int>> mat(m, std::vector<int>(2 * m));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) { mat[i][j] = gens[i].a[j] % 3; mat[i][m + j] = gens[i].b[j] % 3; }
    }
    if (rank_mod3_mat(mat) != m) return false;
    // 2. Pairwise commutation
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j) {
            int sip = 0;
            for (int q = 0; q < m; ++q) sip += gens[i].a[q] * gens[j].b[q] - gens[i].b[q] * gens[j].a[q];
            if ((sip % 3 + 3) % 3 != 0) return false;
        }
    // 3. Exact +1 eigenstate check for every generator
    u32 W[3] = {1, W1, W2};
    for (int i = 0; i < m; ++i) {
        for (int x = 0; x < N; ++x) {
            if (vec[x] == 0) continue;
            int t = x, nx = 0, mult = 1, ph = gens[i].c;
            for (int q = 0; q < m; ++q) {
                int dq = t % 3; t /= 3;
                ph += gens[i].b[q] * dq;
                nx += ((dq + gens[i].a[q]) % 3) * mult;
                mult *= 3;
            }
            if (mulm(vec[x], W[ph % 3]) != vec[nx]) return false;
        }
    }
    return true;
}

// =============================================================================
// Generate ALL m=1 (12), m=2 (360), m=3 (30,240) stabilizer states WITH Pauli certificates!
// =============================================================================
static void gen_m1_stab(std::vector<std::array<u32, 3>>& S1) {
    u32 W[3] = {1, W1, W2};
    S1.clear();
    for (int x0 = 0; x0 < 3; ++x0) {
        std::array<u32, 3> v{}; v[x0] = 1;
        std::vector<PauliGen> g = {{{0,0,0}, {1,0,0}, (3 - x0) % 3}};
        if (!verify_pauli_stabilizer(1, v.data(), g)) { std::fprintf(stderr, "FATAL S1 d=0\n"); std::exit(2); }
        S1.push_back(v);
    }
    for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) {
        std::array<u32, 3> v{};
        for (int x = 0; x < 3; ++x) v[x] = W[(a*x*x + b*x) % 3];
        // X Z^{2a} |x> = w^{2ax} |x+1>; Q(y-1) + 2a(y-1) = Q(y) - a - b => phase = (a + b) mod 3
        std::vector<PauliGen> g = {{{1,0,0}, {(2*a)%3,0,0}, (a + b) % 3}};
        if (!verify_pauli_stabilizer(1, v.data(), g)) { std::fprintf(stderr, "FATAL S1 d=1\n"); std::exit(2); }
        S1.push_back(v);
    }
}

static void gen_m2_stab(std::vector<std::array<u32, 9>>& S2) {
    u32 W[3] = {1, W1, W2};
    S2.clear();
    auto idx = [](int a, int b) { return a + 3 * b; };
    // d=0 (9)
    for (int y = 0; y < 3; ++y) for (int x = 0; x < 3; ++x) {
        std::array<u32, 9> v{}; v[idx(x, y)] = 1;
        std::vector<PauliGen> g = {
            {{0,0,0}, {1,0,0}, (3 - x) % 3},
            {{0,0,0}, {0,1,0}, (3 - y) % 3}
        };
        if (!verify_pauli_stabilizer(2, v.data(), g)) { std::fprintf(stderr, "FATAL S2 d=0\n"); std::exit(2); }
        S2.push_back(v);
    }
    // d=1 (4 directions x 3 cosets x 9 = 108)
    int dirs[4][2] = {{1,0}, {0,1}, {1,1}, {1,2}};
    int norms[4][2] = {{0,1}, {1,0}, {1,2}, {1,1}};
    for (int di = 0; di < 4; ++di) {
        int b1[2] = {dirs[di][0], dirs[di][1]};
        int n[2]  = {norms[di][0], norms[di][1]};
        for (int cval = 0; cval < 3; ++cval) {
            int x0[2] = {0, 0};
            for (int y = 0; y < 3; ++y) for (int x = 0; x < 3; ++x)
                if ((n[0]*x + n[1]*y) % 3 == cval) { x0[0] = x; x0[1] = y; }
            for (int qa = 0; qa < 3; ++qa) for (int lb = 0; lb < 3; ++lb) {
                std::array<u32, 9> v{};
                for (int t = 0; t < 3; ++t) v[idx((x0[0]+t*b1[0])%3, (x0[1]+t*b1[1])%3)] = W[(qa*t*t + lb*t) % 3];
                // Find z_vec with z_vec . b1 = 2*qa mod 3
                int zb[2] = {0, 0};
                if (b1[0] != 0) zb[0] = (2 * qa * b1[0]) % 3;
                else zb[1] = (2 * qa * b1[1]) % 3;
                // Check phase: (X^{b1} Z^{zb}) on t=0 (x0) gives w^{zb.x0} |x0+b1> which has target phase w^{qa+lb}
                int ph_need = ((qa + lb - (zb[0]*x0[0] + zb[1]*x0[1])) % 3 + 9) % 3;
                std::vector<PauliGen> g = {
                    {{0,0,0}, {n[0],n[1],0}, (3 - cval) % 3},
                    {{b1[0],b1[1],0}, {zb[0],zb[1],0}, ph_need}
                };
                if (!verify_pauli_stabilizer(2, v.data(), g)) { std::fprintf(stderr, "FATAL S2 d=1\n"); std::exit(2); }
                S2.push_back(v);
            }
        }
    }
    // d=2 (243)
    for (int q00=0;q00<3;++q00) for (int q01=0;q01<3;++q01) for (int q11=0;q11<3;++q11)
    for (int l0=0;l0<3;++l0) for (int l1=0;l1<3;++l1) {
        std::array<u32, 9> v{};
        for (int y=0;y<3;++y) for (int x=0;x<3;++x)
            v[idx(x, y)] = W[(q00*x*x + q01*x*y + q11*y*y + l0*x + l1*y) % 3];
        // Q(x-1,y) - Q(x,y) = -2*q00*x - q01*y + q00 - l0 => Z^{(2*q00, q01)}, phase = (q00 + l0) mod 3!
        //Wait: check X1 Z^{(2*q00, q01)} on |x,y>: gives w^{2*q00*x + q01*y} |x+1, y>.
        // At (x,y)=(0,0)->(1,0): phase 0 vs Q(1,0)=q00+l0 => c = (q00+l0)%3!
        // At (x,y)=(0,1)->(1,1): phase q01 + Q(0,1) + c = q01+q11+l1+q00+l0 = Q(1,1)! EXACT!
        std::vector<PauliGen> g = {
            {{1,0,0}, {(2*q00)%3, q01, 0}, (q00 + l0) % 3},
            {{0,1,0}, {q01, (2*q11)%3, 0}, (q11 + l1) % 3}
        };
        if (!verify_pauli_stabilizer(2, v.data(), g)) { std::fprintf(stderr, "FATAL S2 d=2\n"); std::exit(2); }
        S2.push_back(v);
    }
}

// Solve linear system B^T z = rhs (mod 3) where B has `d` linearly independent columns in F_3^3 (d=1 or 2)
static std::array<int, 3> solve_bt_z(const std::vector<std::array<int, 3>>& B, const std::vector<int>& rhs) {
    for (int z0 = 0; z0 < 3; ++z0)
        for (int z1 = 0; z1 < 3; ++z1)
            for (int z2 = 0; z2 < 3; ++z2) {
                bool ok = true;
                for (size_t i = 0; i < B.size(); ++i)
                    if ((B[i][0]*z0 + B[i][1]*z1 + B[i][2]*z2) % 3 != rhs[i] % 3) { ok = false; break; }
                if (ok) return {z0, z1, z2};
            }
    std::fprintf(stderr, "FATAL solve_bt_z\n"); std::exit(2);
}

static void gen_m3_stab_certified(std::vector<Vec27>& S) {
    u32 W[3] = {1, W1, W2};
    auto idx_of = [](int a, int b, int c) { return a + 3 * b + 9 * c; };
    std::vector<std::array<int, 3>> pts;
    for (int c = 0; c < 3; ++c) for (int b = 0; b < 3; ++b) for (int a = 0; a < 3; ++a) pts.push_back({a, b, c});
    std::vector<std::array<int, 3>> dirs;
    for (size_t i = 1; i < pts.size(); ++i) {
        auto v = pts[i];
        int sc = 1; for (int c : v) if (c != 0) { sc = (c == 1) ? 1 : 2; break; }
        std::array<int, 3> vc = {(v[0]*sc)%3, (v[1]*sc)%3, (v[2]*sc)%3};
        if (std::find(dirs.begin(), dirs.end(), vc) == dirs.end()) dirs.push_back(vc);
    }
    S.clear(); S.reserve(30240);

    // d = 0 (27 states)
    for (int i = 0; i < 27; ++i) {
        Vec27 v{}; v[i] = 1;
        auto p = pts[i];
        std::vector<PauliGen> g = {
            {{0,0,0}, {1,0,0}, (3 - p[0]) % 3},
            {{0,0,0}, {0,1,0}, (3 - p[1]) % 3},
            {{0,0,0}, {0,0,1}, (3 - p[2]) % 3}
        };
        if (!verify_pauli_stabilizer(3, v.data(), g)) { std::fprintf(stderr, "FATAL S3 d=0\n"); std::exit(2); }
        S.push_back(v);
    }

    // d = 1 (13 dirs x 9 cosets x 9 = 1053 states)
    for (auto b1 : dirs) {
        // Find 2 independent normals n1, n2 in b1^\perp
        std::vector<std::array<int, 3>> norms;
        for (auto u : dirs) {
            if ((u[0]*b1[0] + u[1]*b1[1] + u[2]*b1[2]) % 3 == 0) {
                if (norms.empty()) norms.push_back(u);
                else {
                    // Check linear independence with norms[0]
                    bool dep = false;
                    for (int k = 0; k < 3; ++k) if (u[0]==(k*norms[0][0])%3 && u[1]==(k*norms[0][1])%3 && u[2]==(k*norms[0][2])%3) dep = true;
                    if (!dep) { norms.push_back(u); break; }
                }
            }
        }
        bool seen[27] = {};
        for (auto x0 : pts) {
            int id0 = idx_of(x0[0], x0[1], x0[2]); if (seen[id0]) continue;
            int ids[3];
            for (int t = 0; t < 3; ++t) { ids[t] = idx_of((x0[0]+t*b1[0])%3, (x0[1]+t*b1[1])%3, (x0[2]+t*b1[2])%3); seen[ids[t]] = true; }
            int c1 = (norms[0][0]*x0[0] + norms[0][1]*x0[1] + norms[0][2]*x0[2]) % 3;
            int c2 = (norms[1][0]*x0[0] + norms[1][1]*x0[1] + norms[1][2]*x0[2]) % 3;
            for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) {
                Vec27 v{}; for (int t = 0; t < 3; ++t) v[ids[t]] = W[(a*t*t + b*t) % 3];
                auto zb = solve_bt_z({b1}, {(2 * a) % 3});
                int ph_c = ((a + b - (zb[0]*x0[0] + zb[1]*x0[1] + zb[2]*x0[2])) % 3 + 9) % 3;
                std::vector<PauliGen> g = {
                    {{0,0,0}, norms[0], (3 - c1) % 3},
                    {{0,0,0}, norms[1], (3 - c2) % 3},
                    {b1, zb, ph_c}
                };
                if (!verify_pauli_stabilizer(3, v.data(), g)) { std::fprintf(stderr, "FATAL S3 d=1\n"); std::exit(2); }
                S.push_back(v);
            }
        }
    }

    // d = 2 (13 normals x 3 cosets x 243 = 9477 states)
    for (auto n : dirs) {
        std::vector<std::array<int, 3>> ker;
        for (auto pt : pts) if ((n[0]*pt[0] + n[1]*pt[1] + n[2]*pt[2]) % 3 == 0) ker.push_back(pt);
        auto b1 = ker[1];
        std::array<int, 3> b2{};
        for (auto pt : ker) {
            bool dep = false;
            for (int k = 0; k < 3; ++k) if (pt[0]==(k*b1[0])%3 && pt[1]==(k*b1[1])%3 && pt[2]==(k*b1[2])%3) dep = true;
            if (!dep) { b2 = pt; break; }
        }
        for (int val = 0; val < 3; ++val) {
            std::array<int, 3> x0{};
            for (auto pt : pts) if ((n[0]*pt[0] + n[1]*pt[1] + n[2]*pt[2]) % 3 == val) { x0 = pt; break; }
            int ids[3][3];
            for (int t1 = 0; t1 < 3; ++t1) for (int t2 = 0; t2 < 3; ++t2)
                ids[t1][t2] = idx_of((x0[0]+t1*b1[0]+t2*b2[0])%3, (x0[1]+t1*b1[1]+t2*b2[1])%3, (x0[2]+t1*b1[2]+t2*b2[2])%3);
            for (int q11=0;q11<3;++q11) for (int q12=0;q12<3;++q12) for (int q22=0;q22<3;++q22)
            for (int l1=0;l1<3;++l1) for (int l2=0;l2<3;++l2) {
                Vec27 v{};
                for (int t1=0;t1<3;++t1) for (int t2=0;t2<3;++t2)
                    v[ids[t1][t2]] = W[(q11*t1*t1 + q12*t1*t2 + q22*t2*t2 + l1*t1 + l2*t2) % 3];
                auto z1 = solve_bt_z({b1, b2}, {(2 * q11) % 3, q12});
                auto z2 = solve_bt_z({b1, b2}, {q12, (2 * q22) % 3});
                int ph1 = ((q11 + l1 - (z1[0]*x0[0] + z1[1]*x0[1] + z1[2]*x0[2])) % 3 + 9) % 3;
                int ph2 = ((q22 + l2 - (z2[0]*x0[0] + z2[1]*x0[1] + z2[2]*x0[2])) % 3 + 9) % 3;
                std::vector<PauliGen> g = {
                    {{0,0,0}, n, (3 - val) % 3},
                    {b1, z1, ph1},
                    {b2, z2, ph2}
                };
                if (!verify_pauli_stabilizer(3, v.data(), g)) { std::fprintf(stderr, "FATAL S3 d=2\n"); std::exit(2); }
                S.push_back(v);
            }
        }
    }

    // d = 3 (19,683 states)
    int mons[27][9];
    for (int i = 0; i < 27; ++i) {
        int x0 = pts[i][0], x1 = pts[i][1], x2 = pts[i][2];
        int m[9] = {x0*x0, x1*x1, x2*x2, x0*x1, x0*x2, x1*x2, x0, x1, x2};
        for (int j = 0; j < 9; ++j) mons[i][j] = m[j] % 3;
    }
    for (int idx = 0; idx < 19683; ++idx) {
        int c[9], t = idx; for (int j = 0; j < 9; ++j) { c[j] = t % 3; t /= 3; }
        Vec27 v{};
        for (int i = 0; i < 27; ++i) { int ph = 0; for (int j = 0; j < 9; ++j) ph += c[j] * mons[i][j]; v[i] = W[ph % 3]; }
        // c = [q00, q11, q22, q01, q02, q12, l0, l1, l2]
        std::vector<PauliGen> g = {
            {{1,0,0}, {(2*c[0])%3, c[3], c[4]}, (c[0] + c[6]) % 3},
            {{0,1,0}, {c[3], (2*c[1])%3, c[5]}, (c[1] + c[7]) % 3},
            {{0,0,1}, {c[4], c[5], (2*c[2])%3}, (c[2] + c[8]) % 3}
        };
        if (!verify_pauli_stabilizer(3, v.data(), g)) { std::fprintf(stderr, "FATAL S3 d=3\n"); std::exit(2); }
        S.push_back(v);
    }
}

// =============================================================================
// Exact m=1 and m=2 exhaustive checks (rank <= 2)
// =============================================================================
template <size_t D>
static int count_rank2_exact(const std::vector<std::array<u32, D>>& S, const std::array<u32, D>& target) {
    int M = (int)S.size(), hits = 0;
    // Check rank 1
    for (int i = 0; i < M; ++i) {
        int f = -1;
        for (size_t c = 0; c < D; ++c) if (S[i][c]) { f = (int)c; break; }
        u32 a = target[f], b = S[i][f];
        bool eq = (a != 0);
        for (size_t c = 0; c < D && eq; ++c) if (mulm(S[i][c], a) != mulm(target[c], b)) eq = false;
        if (eq) ++hits;
    }
    // Check rank 2: all C(M, 2) pairs
    for (int i = 0; i < M; ++i) {
        for (int j = i + 1; j < M; ++j) {
            // Find 2x2 invertible submatrix of [S[i], S[j]]
            int p0 = -1, p1 = -1; u32 det = 0;
            for (size_t a = 0; a < D && p0 < 0; ++a) if (S[i][a]) p0 = (int)a;
            for (size_t b = 0; b < D && p1 < 0; ++b) {
                if ((int)b == p0) continue;
                u32 d = subm(mulm(S[i][p0], S[j][b]), mulm(S[i][b], S[j][p0]));
                if (d != 0) { p1 = (int)b; det = d; }
            }
            if (p1 < 0) continue;
            u32 idet = modpow(det, P - 2);
            u32 c0 = mulm(subm(mulm(S[j][p1], target[p0]), mulm(S[j][p0], target[p1])), idet);
            u32 c1 = mulm(subm(mulm(S[i][p0], target[p1]), mulm(S[i][p1], target[p0])), idet);
            bool ok = true;
            for (size_t c = 0; c < D; ++c) {
                if (addm(mulm(c0, S[i][c]), mulm(c1, S[j][c])) != target[c]) { ok = false; break; }
            }
            if (ok) ++hits;
        }
    }
    return hits;
}

// =============================================================================
// Exact m=3 ZERO-SYMMETRY exhaustive rank-<=3 prover (ALL C(30240, 3) = 4.61e12 triples!)
// Uses O(1) random projection + 16x3 L1 LUT (100% lossless, verified on all 27 coords on collision)
// =============================================================================
static bool verify_triple_exact(const Vec27& u, const Vec27& target,
                                const Vec27& s1, const Vec27& s2,
                                int p0, int p1, const u32 inv2[2][2], int& is_rank2) {
    auto proj = [&](const Vec27& s, Vec27& out, u32& b_targ) -> int {
        u32 sp0 = s[p0], sp1 = s[p1];
        u32 a0 = addm(mulm(inv2[0][0], sp0), mulm(inv2[0][1], sp1));
        u32 a1 = addm(mulm(inv2[1][0], sp0), mulm(inv2[1][1], sp1));
        b_targ = a1;
        int fnz = -1;
        for (int c = 0; c < 27; ++c) {
            u32 w = subm(s[c], addm(mulm(a0, u[c]), mulm(a1, target[c])));
            out[c] = w;
            if (w && fnz < 0) fnz = c;
        }
        return fnz;
    };
    Vec27 w1, w2; u32 b1 = 0, b2 = 0;
    int f1 = proj(s1, w1, b1), f2 = proj(s2, w2, b2);
    if (f1 < 0) { if (b1 != 0) is_rank2 = 1; return false; }
    if (f2 < 0) { if (b2 != 0) is_rank2 = 1; return false; }
    if (f1 != f2) return false;
    u32 a = w2[f1], b = w1[f1];
    for (int c = f1 + 1; c < 27; ++c) if (mulm(w1[c], a) != mulm(w2[c], b)) return false;
    return mulm(a, b1) != mulm(b, b2);
}

static int run_rank3_zero_sym(const std::string& label, const std::vector<Vec27>& S,
                              const std::vector<std::vector<uint8_t>>& SC_T,
                              const Vec27& target, bool stop_on_first) {
    auto t0 = std::chrono::steady_clock::now();
    const int M = (int)S.size();
    u32 R[3][27];
    {
        u64 rng = 0x13579bdf2468ace0ULL ^ ((u64)P << 13);
        for (int a = 0; a < 3; ++a)
            for (int c = 0; c < 27; ++c) { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; R[a][c] = (u32)(1 + (rng % (P - 1))); }
    }
    std::vector<u32> P0(M), P1(M), P2(M);
    auto dotR = [&](int a, const Vec27& v) { u128 s = 0; for (int c = 0; c < 27; ++c) s += (u128)R[a][c] * v[c]; return (u32)(s % P); };
    for (int k = 0; k < M; ++k) { P0[k] = dotR(0, S[k]); P1[k] = dotR(1, S[k]); P2[k] = dotR(2, S[k]); }
    const u32 Pt0 = dotR(0, target), Pt1 = dotR(1, target), Pt2 = dotR(2, target);

    std::atomic<int> next_i{0}, hits{0}, r2_hits{0};
    std::mutex mtx;
    int first_tr[3] = {-1, -1, -1};
    constexpr int HT_SZ = 65536, HT_MASK = HT_SZ - 1, BSZ = 256;

    auto worker = [&]() {
        std::vector<u64> ht_key(HT_SZ);
        std::vector<u32> ht_vg(HT_SZ, 0);
        u32 cur_gen = 0;
        u32 b_y0[BSZ], b_y1[BSZ], b_y2[BSZ], b_pref[BSZ];
        int b_k[BSZ];
        std::vector<int> rare_y0;
        rare_y0.reserve(64);
        const u32 w4[4] = {W4[0], W4[1], W4[2], W4[3]};
        const u32 *p0a = P0.data(), *p1a = P1.data(), *p2a = P2.data();

        while (true) {
            if (stop_on_first && hits.load(std::memory_order_relaxed) > 0) break;
            int i0 = next_i.fetch_add(16, std::memory_order_relaxed);
            if (i0 >= M) break;
            int i1 = std::min(i0 + 16, M);
            for (int i = i0; i < i1; ++i) {
                if (stop_on_first && hits.load(std::memory_order_relaxed) > 0) break;
                const Vec27& u = S[i];
                int p0 = -1, p1 = -1; u32 det = 0;
                for (int a = 0; a < 27 && p0 < 0; ++a) if (u[a]) p0 = a;
                for (int b = 0; b < 27 && p1 < 0; ++b) {
                    if (b == p0) continue;
                    u32 d = subm(mulm(u[p0], target[b]), mulm(u[b], target[p0]));
                    if (d != 0) { p1 = b; det = d; }
                }
                if (p1 < 0) { r2_hits.fetch_add(1); continue; }
                u32 idet = modpow(det, P - 2);
                u32 inv2[2][2] = {
                    {mulm(target[p1], idet), mulm(subm(0, target[p0]), idet)},
                    {mulm(subm(0, u[p1]), idet), mulm(u[p0], idet)}
                };
                u32 Pi[3] = {p0a[i], p1a[i], p2a[i]}, Pt[3] = {Pt0, Pt1, Pt2};
                u32 C[3][2];
                for (int a = 0; a < 3; ++a) for (int q = 0; q < 2; ++q) {
                    u32 s = addm(mulm(Pi[a], inv2[0][q]), mulm(Pt[a], inv2[1][q]));
                    C[a][q] = s ? (P - s) : 0;
                }
                u32 L[16][3];
                for (int c0 = 0; c0 < 4; ++c0) for (int c1 = 0; c1 < 4; ++c1) {
                    int code = (c0 << 2) | c1;
                    for (int a = 0; a < 3; ++a) L[code][a] = addm(mulm(C[a][0], w4[c0]), mulm(C[a][1], w4[c1]));
                }
                ++cur_gen;
                if (cur_gen >= 131071U) { std::fill(ht_vg.begin(), ht_vg.end(), 0); cur_gen = 1; }
                const u32 gen_hi = cur_gen << 15;
                rare_y0.clear(); int b_cnt = 0;

                auto flush_b = [&]() {
                    if (b_cnt == 0) return;
                    b_pref[0] = b_y0[0];
                    for (int q = 1; q < b_cnt; ++q) b_pref[q] = mulm(b_pref[q - 1], b_y0[q]);
                    u32 inv_all = modpow(b_pref[b_cnt - 1], P - 2);
                    for (int q = b_cnt - 1; q >= 0; --q) {
                        u32 inv_q = (q == 0) ? inv_all : mulm(inv_all, b_pref[q - 1]);
                        inv_all = mulm(inv_all, b_y0[q]);
                        u64 h = ((u64)mulm(b_y1[q], inv_q) << 32) | (u64)mulm(b_y2[q], inv_q);
                        int k = b_k[q];
                        int slot = (int)(((h * 0xbf58476d1ce4e5b9ULL) >> 48) & HT_MASK);
                        while ((ht_vg[slot] & 0xFFFF8000U) == gen_hi) {
                            if (ht_key[slot] == h) {
                                int k1 = (int)(ht_vg[slot] & 0x7FFFU); int r2 = 0;
                                if (verify_triple_exact(u, target, S[k1], S[k], p0, p1, inv2, r2)) {
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (hits.fetch_add(1) == 0) { first_tr[0]=i; first_tr[1]=k1; first_tr[2]=k; }
                                }
                                if (r2) r2_hits.fetch_add(1);
                            }
                            slot = (slot + 1) & HT_MASK;
                        }
                        ht_vg[slot] = gen_hi | (u32)k;
                        ht_key[slot] = h;
                    }
                    b_cnt = 0;
                };

                const uint8_t* col0 = SC_T[p0].data();
                const uint8_t* col1 = SC_T[p1].data();
                for (int k = i + 1; k < M; ++k) {
                    int code = ((int)col0[k] << 2) | (int)col1[k];
                    const u32* lc = L[code];
                    u32 y0 = addm(p0a[k], lc[0]);
                    if (__builtin_expect(y0 != 0, 1)) {
                        b_y0[b_cnt] = y0; b_y1[b_cnt] = addm(p1a[k], lc[1]); b_y2[b_cnt] = addm(p2a[k], lc[2]);
                        b_k[b_cnt] = k;
                        if (++b_cnt == BSZ) flush_b();
                    } else rare_y0.push_back(k);
                }
                flush_b();

                for (size_t a = 0; a < rare_y0.size(); ++a) {
                    int k1 = rare_y0[a], r2 = 0;
                    if (rare_y0.size() == 1) { verify_triple_exact(u, target, S[k1], S[k1], p0, p1, inv2, r2); if (r2) r2_hits.fetch_add(1); }
                    for (size_t b = a + 1; b < rare_y0.size(); ++b) {
                        int k2 = rare_y0[b], r2b = 0;
                        if (verify_triple_exact(u, target, S[k1], S[k2], p0, p1, inv2, r2b)) {
                            std::lock_guard<std::mutex> lk(mtx);
                            if (hits.fetch_add(1) == 0) { first_tr[0]=i; first_tr[1]=k1; first_tr[2]=k2; }
                        }
                        if (r2b) r2_hits.fetch_add(1);
                    }
                }
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < 16; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int tot = hits.load() + r2_hits.load();
    if (tot == 0)
        std::printf("  [RANK<=3 ZERO-SYM %-12s mod %u] 0 hits across all C(30240,3)=4.61e12 triples -> PROVED chi >= 4  (%.2fs)\n", label.c_str(), P, el);
    else
        std::printf("  [RANK<=3 ZERO-SYM %-12s mod %u] HIT count=%d r2=%d first=(%d,%d,%d)  (%.2fs)\n", label.c_str(), P, hits.load(), r2_hits.load(), first_tr[0], first_tr[1], first_tr[2], el);
    std::fflush(stdout);
    return tot;
}

// =============================================================================
// Exact m=3 exhaustive rank-<=4 prover for |T_3>^3 (ALL C(30240, 4) = 3.48e16 quads!)
// =============================================================================
static u64 vec_proj_key(const Vec27& v, const u64 rnd[27]) {
    int f = -1;
    for (int i = 0; i < 27; ++i) if (v[i]) { f = i; break; }
    if (f < 0) return 0;
    u32 inv = modpow(v[f], P - 2);
    u64 h = 0x9e3779b97f4a7c15ULL ^ (u64)f;
    for (int i = f; i < 27; ++i) h ^= (u64)mulm(v[i], inv) * rnd[i];
    return h;
}

static Vec27 apply_aut_t3(const Vec27& v, const int pi[3], const int cp[3], int do_conj) {
    static const int NX[3][3] = {{0,1,2}, {1,2,0}, {2,0,1}};
    static const int PH[3][3] = {{0,0,0}, {0,2,0}, {2,2,0}};
    u32 W[3] = {1, W1, W2};
    Vec27 out{};
    for (int idx = 0; idx < 27; ++idx) {
        u32 val = v[idx]; if (val == 0) continue;
        int p0 = (val == 1) ? 0 : ((val == W1) ? 1 : 2);
        if (do_conj) p0 = (3 - p0) % 3;
        int d[3] = {idx % 3, (idx / 3) % 3, idx / 9};
        if (do_conj) { for (int q = 0; q < 3; ++q) if (d[q] != 0) d[q] = 3 - d[q]; }
        int nd[3], ph = p0;
        for (int q = 0; q < 3; ++q) { nd[q] = NX[cp[q]][d[q]]; ph += PH[cp[q]][d[q]]; }
        int pd[3] = {nd[pi[0]], nd[pi[1]], nd[pi[2]]};
        out[pd[0] + 3 * pd[1] + 9 * pd[2]] = W[ph % 3];
    }
    return out;
}

static bool inv3x3(const u32 M[3][3], u32 I[3][3]) {
    u32 c00 = subm(mulm(M[1][1], M[2][2]), mulm(M[1][2], M[2][1]));
    u32 c01 = subm(mulm(M[1][2], M[2][0]), mulm(M[1][0], M[2][2]));
    u32 c02 = subm(mulm(M[1][0], M[2][1]), mulm(M[1][1], M[2][0]));
    u32 det = addm(addm(mulm(M[0][0], c00), mulm(M[0][1], c01)), mulm(M[0][2], c02));
    if (det == 0) return false;
    u32 idet = modpow(det, P - 2);
    I[0][0] = mulm(c00, idet); I[1][0] = mulm(c01, idet); I[2][0] = mulm(c02, idet);
    I[0][1] = mulm(subm(mulm(M[0][2], M[2][1]), mulm(M[0][1], M[2][2])), idet);
    I[1][1] = mulm(subm(mulm(M[0][0], M[2][2]), mulm(M[0][2], M[2][0])), idet);
    I[2][1] = mulm(subm(mulm(M[0][1], M[2][0]), mulm(M[0][0], M[2][1])), idet);
    I[0][2] = mulm(subm(mulm(M[0][1], M[1][2]), mulm(M[0][2], M[1][1])), idet);
    I[1][2] = mulm(subm(mulm(M[0][2], M[1][0]), mulm(M[0][0], M[1][2])), idet);
    I[2][2] = mulm(subm(mulm(M[0][0], M[1][1]), mulm(M[0][1], M[1][0])), idet);
    return true;
}

static bool verify_quad_exact(const Vec27& u, const Vec27& v, const Vec27& target,
                              const Vec27& s1, const Vec27& s2,
                              int p0, int p1, int p2, const u32 invM[3][3], int& is_rank3) {
    auto proj = [&](const Vec27& s, Vec27& out, u32& b_targ) -> int {
        u32 sp0 = s[p0], sp1 = s[p1], sp2 = s[p2];
        u32 a0 = addm(mulm(invM[0][0], sp0), addm(mulm(invM[0][1], sp1), mulm(invM[0][2], sp2)));
        u32 a1 = addm(mulm(invM[1][0], sp0), addm(mulm(invM[1][1], sp1), mulm(invM[1][2], sp2)));
        u32 a2 = addm(mulm(invM[2][0], sp0), addm(mulm(invM[2][1], sp1), mulm(invM[2][2], sp2)));
        b_targ = a2;
        int fnz = -1;
        for (int c = 0; c < 27; ++c) {
            u32 w = subm(s[c], addm(mulm(a0, u[c]), addm(mulm(a1, v[c]), mulm(a2, target[c]))));
            out[c] = w;
            if (w && fnz < 0) fnz = c;
        }
        return fnz;
    };
    Vec27 w1, w2; u32 b1 = 0, b2 = 0;
    int f1 = proj(s1, w1, b1), f2 = proj(s2, w2, b2);
    if (f1 < 0) { if (b1 != 0) is_rank3 = 1; return false; }
    if (f2 < 0) { if (b2 != 0) is_rank3 = 1; return false; }
    if (f1 != f2) return false;
    u32 a = w2[f1], b = w1[f1];
    for (int c = f1 + 1; c < 27; ++c) if (mulm(w1[c], a) != mulm(w2[c], b)) return false;
    return mulm(a, b1) != mulm(b, b2);
}

struct TaskPair { int i; int j; int k_start; };

static int run_rank4_proj(const std::string& label, const std::vector<Vec27>& S,
                          const std::vector<std::vector<uint8_t>>& SC_T,
                          const Vec27& target, const std::vector<TaskPair>& pairs,
                          bool stop_on_first) {
    auto t0 = std::chrono::steady_clock::now();
    const int M = (int)S.size();
    const size_t NP = pairs.size();
    u32 R[3][27];
    {
        u64 rng = 0x736f6d6570736575ULL ^ ((u64)P << 17);
        for (int a = 0; a < 3; ++a)
            for (int c = 0; c < 27; ++c) { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; R[a][c] = (u32)(1 + (rng % (P - 1))); }
    }
    std::vector<u32> P0(M), P1(M), P2(M);
    auto dotR = [&](int a, const Vec27& v) { u128 acc = 0; for (int c = 0; c < 27; ++c) acc += (u128)R[a][c] * v[c]; return (u32)(acc % P); };
    for (int k = 0; k < M; ++k) { P0[k] = dotR(0, S[k]); P1[k] = dotR(1, S[k]); P2[k] = dotR(2, S[k]); }
    const u32 Pt0 = dotR(0, target), Pt1 = dotR(1, target), Pt2 = dotR(2, target);

    std::atomic<size_t> next_p{0}, done_p{0};
    std::atomic<int> hits{0}, rank3_hits{0};
    std::atomic<u64> false_cols{0}, rare_total{0};
    std::mutex mtx;
    int first_quad[4] = {-1, -1, -1, -1};
    constexpr int HT_SZ = 65536, HT_MASK = HT_SZ - 1, BSZ = 256;

    auto worker = [&]() {
        std::vector<u64> ht_key(HT_SZ);
        std::vector<u32> ht_vg(HT_SZ, 0);
        u32 cur_gen = 0;
        u32 b_y0[BSZ], b_y1[BSZ], b_y2[BSZ], b_pref[BSZ];
        int b_k[BSZ];
        std::vector<int> rare_y0; rare_y0.reserve(64);
        const u32 *p0a = P0.data(), *p1a = P1.data(), *p2a = P2.data();
        const u32 w4[4] = {W4[0], W4[1], W4[2], W4[3]};

        while (true) {
            if (stop_on_first && hits.load(std::memory_order_relaxed) > 0) break;
            size_t pidx = next_p.fetch_add(32, std::memory_order_relaxed);
            if (pidx >= NP) break;
            size_t pend = std::min(pidx + 32, NP);
            for (size_t pi = pidx; pi < pend; ++pi) {
                if (stop_on_first && hits.load(std::memory_order_relaxed) > 0) break;
                int i = pairs[pi].i, j = pairs[pi].j, k_start = pairs[pi].k_start;
                const Vec27 &u = S[i], &v = S[j];
                int p0 = -1, p1 = -1, p2 = -1; u32 invM[3][3];
                for (int a = 0; a < 27 && p0 < 0; ++a) if (u[a]) p0 = a;
                for (int b = 0; b < 27 && p1 < 0; ++b) {
                    if (b == p0) continue;
                    if (mulm(u[p0], v[b]) != mulm(u[b], v[p0])) p1 = b;
                }
                if (p1 < 0) continue;
                for (int c = 0; c < 27; ++c) {
                    if (c == p0 || c == p1) continue;
                    u32 Mat[3][3] = {{u[p0],v[p0],target[p0]}, {u[p1],v[p1],target[p1]}, {u[c],v[c],target[c]}};
                    if (inv3x3(Mat, invM)) { p2 = c; break; }
                }
                if (p2 < 0) { rank3_hits.fetch_add(1); continue; }

                u32 Pi[3] = {p0a[i], p1a[i], p2a[i]}, Pj[3] = {p0a[j], p1a[j], p2a[j]}, Pt[3] = {Pt0, Pt1, Pt2};
                u32 C[3][3];
                for (int a = 0; a < 3; ++a) for (int q = 0; q < 3; ++q) {
                    u32 s = addm(mulm(Pi[a], invM[0][q]), addm(mulm(Pj[a], invM[1][q]), mulm(Pt[a], invM[2][q])));
                    C[a][q] = s ? (P - s) : 0;
                }
                u32 L[64][3];
                for (int c0 = 0; c0 < 4; ++c0) {
                    u32 x00 = mulm(C[0][0], w4[c0]), x01 = mulm(C[1][0], w4[c0]), x02 = mulm(C[2][0], w4[c0]);
                    for (int c1 = 0; c1 < 4; ++c1) {
                        u32 x10 = addm(x00, mulm(C[0][1], w4[c1])), x11 = addm(x01, mulm(C[1][1], w4[c1])), x12 = addm(x02, mulm(C[2][1], w4[c1]));
                        for (int c2 = 0; c2 < 4; ++c2) {
                            int code = (c0 << 4) | (c1 << 2) | c2;
                            L[code][0] = addm(x10, mulm(C[0][2], w4[c2]));
                            L[code][1] = addm(x11, mulm(C[1][2], w4[c2]));
                            L[code][2] = addm(x12, mulm(C[2][2], w4[c2]));
                        }
                    }
                }

                ++cur_gen;
                if (cur_gen >= 131071U) { std::fill(ht_vg.begin(), ht_vg.end(), 0); cur_gen = 1; }
                const u32 gen_hi = cur_gen << 15;
                rare_y0.clear(); int b_cnt = 0;

                auto flush_b = [&]() {
                    if (b_cnt == 0) return;
                    b_pref[0] = b_y0[0];
                    for (int q = 1; q < b_cnt; ++q) b_pref[q] = mulm(b_pref[q - 1], b_y0[q]);
                    u32 inv_all = modpow(b_pref[b_cnt - 1], P - 2);
                    for (int q = b_cnt - 1; q >= 0; --q) {
                        u32 inv_q = (q == 0) ? inv_all : mulm(inv_all, b_pref[q - 1]);
                        inv_all = mulm(inv_all, b_y0[q]);
                        u64 h = ((u64)mulm(b_y1[q], inv_q) << 32) | (u64)mulm(b_y2[q], inv_q);
                        int k = b_k[q];
                        int slot = (int)(((h * 0xbf58476d1ce4e5b9ULL) >> 48) & HT_MASK);
                        while ((ht_vg[slot] & 0xFFFF8000U) == gen_hi) {
                            if (ht_key[slot] == h) {
                                int k1 = (int)(ht_vg[slot] & 0x7FFFU); int r3 = 0;
                                if (verify_quad_exact(u, v, target, S[k1], S[k], p0, p1, p2, invM, r3)) {
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (hits.fetch_add(1) == 0) { first_quad[0]=i; first_quad[1]=j; first_quad[2]=k1; first_quad[3]=k; }
                                } else false_cols.fetch_add(1, std::memory_order_relaxed);
                                if (r3) rank3_hits.fetch_add(1);
                            }
                            slot = (slot + 1) & HT_MASK;
                        }
                        ht_vg[slot] = gen_hi | (u32)k;
                        ht_key[slot] = h;
                    }
                    b_cnt = 0;
                };

                const uint8_t *col0 = SC_T[p0].data(), *col1 = SC_T[p1].data(), *col2 = SC_T[p2].data();
                for (int k = k_start; k < M; ++k) {
                    if (k == i || k == j) continue;
                    int code = ((int)col0[k] << 4) | ((int)col1[k] << 2) | (int)col2[k];
                    const u32* lc = L[code];
                    u32 y0 = addm(p0a[k], lc[0]);
                    if (__builtin_expect(y0 != 0, 1)) {
                        b_y0[b_cnt] = y0; b_y1[b_cnt] = addm(p1a[k], lc[1]); b_y2[b_cnt] = addm(p2a[k], lc[2]);
                        b_k[b_cnt] = k;
                        if (++b_cnt == BSZ) flush_b();
                    } else rare_y0.push_back(k);
                }
                flush_b();

                if (!rare_y0.empty()) {
                    rare_total.fetch_add(rare_y0.size(), std::memory_order_relaxed);
                    for (size_t a = 0; a < rare_y0.size(); ++a) {
                        int k1 = rare_y0[a], r3 = 0;
                        if (rare_y0.size() == 1) { verify_quad_exact(u, v, target, S[k1], S[k1], p0, p1, p2, invM, r3); if (r3) rank3_hits.fetch_add(1); }
                        for (size_t b = a + 1; b < rare_y0.size(); ++b) {
                            int k2 = rare_y0[b], r3b = 0;
                            if (verify_quad_exact(u, v, target, S[k1], S[k2], p0, p1, p2, invM, r3b)) {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (hits.fetch_add(1) == 0) { first_quad[0]=i; first_quad[1]=j; first_quad[2]=k1; first_quad[3]=k2; }
                            }
                            if (r3b) rank3_hits.fetch_add(1);
                        }
                    }
                }
            }
            size_t d = done_p.fetch_add(pend - pidx, std::memory_order_relaxed) + (pend - pidx);
            if (NP > 200000 && ((d - (pend - pidx)) >> 18) != (d >> 18)) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::printf("    [%s] %zu / %zu (%.1f%%)  elapsed=%.1fs  hits=%d  fcol=%llu\n",
                            label.c_str(), d, NP, 100.0 * d / NP, el, hits.load(), (unsigned long long)false_cols.load());
                std::fflush(stdout);
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < 16; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int tot = hits.load() + rank3_hits.load();
    if (tot == 0)
        std::printf("  [RANK<=4 %-22s mod %u] 0 hits across %zu reduced pairs (all 3.48e16 quads) -> PROVED chi >= 5  (%.2fs, fcol=%llu)\n",
                    label.c_str(), P, NP, el, (unsigned long long)false_cols.load());
    else
        std::printf("  [RANK<=4 %-22s mod %u] HIT count=%d r3=%d first=(%d,%d,%d,%d)  (%.2fs)\n",
                    label.c_str(), P, hits.load(), rank3_hits.load(), first_quad[0], first_quad[1], first_quad[2], first_quad[3], el);
    std::fflush(stdout);
    return tot;
}

template <size_t D>
static std::array<u32, D> tensor_pow_3(const std::array<u32, 3>& v) {
    std::array<u32, D> out{};
    if constexpr (D == 3) return v;
    else if constexpr (D == 9) {
        for (int b=0;b<3;++b) for (int a=0;a<3;++a) out[a+3*b] = mulm(v[a], v[b]);
    } else {
        for (int c=0;c<3;++c) for (int b=0;b<3;++b) for (int a=0;a<3;++a) out[a+3*b+9*c] = mulm(mulm(v[a], v[b]), v[c]);
    }
    return out;
}

template <size_t D>
static std::array<u32, D> normalize_proj_vec(const std::array<u32, D>& v) {
    std::array<u32, D> out{};
    int f = -1;
    for (size_t c = 0; c < D; ++c) if (v[c]) { f = (int)c; break; }
    if (f < 0) return out;
    u32 inv = modpow(v[f], P - 2);
    for (size_t c = f; c < D; ++c) out[c] = mulm(v[c], inv);
    return out;
}

template <size_t D>
static bool vec_proj_equal(const std::array<u32, D>& a, const std::array<u32, D>& b) {
    int f1 = -1, f2 = -1;
    for (size_t c = 0; c < D; ++c) { if (a[c] && f1 < 0) f1 = (int)c; if (b[c] && f2 < 0) f2 = (int)c; }
    if (f1 < 0 || f1 != f2) return false;
    u32 af = a[f1], bf = b[f1];
    for (size_t c = f1 + 1; c < D; ++c) if (mulm(a[c], bf) != mulm(b[c], af)) return false;
    return true;
}

int main(int argc, char** argv) {
    auto T_ALL = std::chrono::steady_clock::now();
    if (argc >= 2) {
        char* endp = nullptr;
        unsigned long long p_in = std::strtoull(argv[1], &endp, 10);
        if (!endp || *endp != '\0' || p_in >= (1ULL << 31)) {
            std::fprintf(stderr, "FATAL: P=%s must be an integer < 2^31\n", argv[1]);
            return 2;
        }
        P = (u32)p_in;
    }
    if (!is_prime_u32(P) || P <= 256 || P >= (1U << 31) || (P - 1) % 18 != 0 || modpow(3, (P - 1) / 2) != 1) {
        std::fprintf(stderr, "FATAL: P=%u must be prime in (256, 2^31) with 18|(P-1) and (3/P)=+1\n", P);
        return 2;
    }
    BARRETT_M = (u64)(((u128)1 << 64) / P);
    for (u32 g = 2; g < P; ++g) {
        u32 z = modpow(g, (P - 1) / 9), w = modpow(z, 3);
        if (w != 1 && modpow(w, 3) == 1) { Z9 = z; W1 = w; break; }
    }
    W2 = mulm(W1, W1);
    Z9_INV = modpow(Z9, P - 2);
    SQRT3 = mod_sqrt(3);
    W4[0] = 0; W4[1] = 1; W4[2] = W1; W4[3] = W2;

    if (mulm(SQRT3, SQRT3) != 3 || mulm(Z9, Z9_INV) != 1 || mulm(mulm(Z9, Z9), Z9) != W1 ||
        W1 == 1 || mulm(W1, W2) != 1 || addm(addm(1, W1), W2) != 0) {
        std::fprintf(stderr, "FATAL field roots\n"); return 2;
    }
    // Barrett self-test
    {
        u64 rng = 0x123456789abcdef0ULL;
        for (int t = 0; t < 1000000; ++t) {
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; u32 a = (u32)(rng % P);
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; u32 b = (u32)(rng % P);
            if (mulm(a, b) != (u32)((u64)a * b % P)) { std::fprintf(stderr, "FATAL Barrett\n"); return 2; }
        }
    }
    std::printf("=== [0] Split Prime Field F_%u Certification ===\n", P);
    std::printf("  P=%u prime, P>256, 18|(P-1), Z9=%u, W1=%u, W2=%u, sqrt(3)=%u [Barrett 1M OK]\n",
                P, Z9, W1, W2, SQRT3);

    // Define the 4 single-qutrit magic-state orbits (unnormalized integers in O_K -> F_P)
    std::array<u32, 3> S_1  = {0, 1, P - 1};
    std::array<u32, 3> N_1  = {P - 1, 2, P - 1};
    std::array<u32, 3> H3_1 = {addm(1, SQRT3), 1, 1};
    std::array<u32, 3> T3_1 = {1, Z9, Z9_INV};

    // 1. Exact m=1 and m=2 checks
    std::printf("\n=== [1] Exact m=1 (|S_1|=12) and m=2 (|S_2|=360) Stabilizer Certification & Lower Bounds ===\n");
    std::vector<std::array<u32, 3>> S1;
    std::vector<std::array<u32, 9>> S2;
    gen_m1_stab(S1);
    gen_m2_stab(S2);
    if (S1.size() != 12 || S2.size() != 360) { std::fprintf(stderr, "FATAL S1/S2 count\n"); return 2; }
    // Verify exact pairwise projective distinctness of S1 (12) and S2 (360)
    for (size_t i = 0; i < S1.size(); ++i)
        for (size_t j = i + 1; j < S1.size(); ++j)
            if (vec_proj_equal<3>(S1[i], S1[j])) { std::fprintf(stderr, "FATAL duplicate in S1\n"); return 2; }
    for (size_t i = 0; i < S2.size(); ++i)
        for (size_t j = i + 1; j < S2.size(); ++j)
            if (vec_proj_equal<9>(S2[i], S2[j])) { std::fprintf(stderr, "FATAL duplicate in S2\n"); return 2; }
    std::printf("  Certified ALL 12 states of S_1 and ALL 360 states of S_2: pairwise projectively distinct + explicit commuting Pauli generators.\n");
    // m=1 rank<=2 (Wait: S, N, H3 have chi=2 so MUST hit at rank 2, NOT rank 1; T3 has chi=3 so 0 hits at rank<=2!)
    auto check_rank1 = [&](const std::array<u32, 3>& targ) {
        int h = 0;
        for (auto& s : S1) {
            int f = s[0] ? 0 : (s[1] ? 1 : 2);
            u32 a = targ[f], b = s[f];
            if (a && mulm(s[0], a)==mulm(targ[0], b) && mulm(s[1], a)==mulm(targ[1], b) && mulm(s[2], a)==mulm(targ[2], b)) ++h;
        }
        return h;
    };
    if (check_rank1(S_1) != 0 || check_rank1(N_1) != 0 || check_rank1(H3_1) != 0 || check_rank1(T3_1) != 0) {
        std::fprintf(stderr, "FATAL: magic state matched rank 1!\n"); return 2;
    }
    if (count_rank2_exact<3>(S1, T3_1) != 0) { std::fprintf(stderr, "FATAL: T3^1 hit rank<=2!\n"); return 2; }
    std::printf("  m=1 PROVED: chi(|S>)>=2, chi(|N>)>=2, chi(|H_3>)>=2, chi(|T_3>)>=3.\n");

    int r2_S2 = count_rank2_exact<9>(S2, tensor_pow_3<9>(S_1));
    int r2_N2 = count_rank2_exact<9>(S2, tensor_pow_3<9>(N_1));
    int r2_H2 = count_rank2_exact<9>(S2, tensor_pow_3<9>(H3_1));
    int r2_T2 = count_rank2_exact<9>(S2, tensor_pow_3<9>(T3_1));
    if (r2_S2 == 0 || r2_N2 != 0 || r2_H2 != 0 || r2_T2 != 0) {
        std::fprintf(stderr, "FATAL m=2 unexpected counts: S=%d N=%d H=%d T=%d\n", r2_S2, r2_N2, r2_H2, r2_T2); return 2;
    }
    std::printf("  m=2 PROVED: |S>^2 rank-2 HIT (count=%d); chi(|N>^2)>=3, chi(|H_3>^2)>=3, chi(|T_3>^2)>=3.\n", r2_S2);

    // 2. Exact m=3 Pauli certification of ALL 30,240 states!
    std::printf("\n=== [2] Exact m=3 (|S_3|=30,240) Stabilizer Certification ===\n");
    std::vector<Vec27> S_raw;
    gen_m3_stab_certified(S_raw);
    const int M = (int)S_raw.size();
    if (M != 30240) { std::fprintf(stderr, "FATAL M=%d\n", M); return 2; }

    // Exact (collision-free) projective distinctness of ALL 30,240 states in S_raw via sorted normalized vectors!
    {
        std::vector<Vec27> norm_S(M);
        for (int i = 0; i < M; ++i) norm_S[i] = normalize_proj_vec<27>(S_raw[i]);
        std::sort(norm_S.begin(), norm_S.end());
        for (int i = 1; i < M; ++i) {
            if (norm_S[i] == norm_S[i - 1]) { std::fprintf(stderr, "FATAL duplicate projective state in S_3\n"); return 2; }
        }
    }
    u64 rnd[27], seed = 0xfeedfacecafebabeULL;
    for (int i = 0; i < 27; ++i) { seed ^= seed >> 12; seed ^= seed << 25; seed ^= seed >> 27; rnd[i] = (seed * 0x2545F4914F6CDD1DULL) | 1ULL; }
    std::unordered_map<u64, std::vector<int>> key_to_idx;
    key_to_idx.reserve(65536);
    for (int i = 0; i < M; ++i) key_to_idx[vec_proj_key(S_raw[i], rnd)].push_back(i);
    std::printf("  Certified ALL 30,240 / 30,240 states of S_3: exact pairwise projectively distinct + 3 commuting Pauli stabilizers each!\n");

    // Transposed code table for S_raw (used in zero-symmetry rank-3 proof)
    std::vector<std::vector<uint8_t>> SC_raw_T(27, std::vector<uint8_t>(M));
    for (int i = 0; i < M; ++i) for (int c = 0; c < 27; ++c) {
        u32 v = S_raw[i][c];
        SC_raw_T[c][i] = (v == 0) ? 0 : (v == 1 ? 1 : (v == W1 ? 2 : 3));
    }

    // 3. Exact ZERO-SYMMETRY m=3 rank<=3 proofs across ALL 4 orbits + positive control!
    std::printf("\n=== [3] Exact m=3 ZERO-SYMMETRY Exhaustive Rank-<=3 Proofs (ALL C(30240,3) = 4.61e12 Triples) ===\n");
    {
        Vec27 syn3{};
        for (int c = 0; c < 27; ++c) syn3[c] = addm(S_raw[10][c], addm(mulm(2, S_raw[500][c]), mulm(5, S_raw[20000][c])));
        if (run_rank3_zero_sym("POS_CTRL_R3", S_raw, SC_raw_T, syn3, true) == 0) {
            std::fprintf(stderr, "FATAL: rank-3 positive control missed!\n"); return 2;
        }
    }
    Vec27 S_3  = tensor_pow_3<27>(S_1);
    Vec27 N_3  = tensor_pow_3<27>(N_1);
    Vec27 H3_3 = tensor_pow_3<27>(H3_1);
    Vec27 T3_3 = tensor_pow_3<27>(T3_1);
    if (run_rank3_zero_sym("|S>^3",   S_raw, SC_raw_T, S_3,  false) != 0) { std::fprintf(stderr, "FATAL S^3 r3\n"); return 2; }
    if (run_rank3_zero_sym("|N>^3",   S_raw, SC_raw_T, N_3,  false) != 0) { std::fprintf(stderr, "FATAL N^3 r3\n"); return 2; }
    if (run_rank3_zero_sym("|H_3>^3", S_raw, SC_raw_T, H3_3, false) != 0) { std::fprintf(stderr, "FATAL H3^3 r3\n"); return 2; }
    if (run_rank3_zero_sym("|T_3>^3", S_raw, SC_raw_T, T3_3, false) != 0) { std::fprintf(stderr, "FATAL T3^3 r3\n"); return 2; }

    // 4. Exact m=3 exhaustive rank<=4 proof for |T_3>^3 (ALL 3.48e16 quadruples!)
    std::printf("\n=== [4] Exact m=3 Exhaustive Rank-<=4 Proof for |T_3>^3 (ALL C(30240,4) = 3.48e16 Quadruples) ===\n");
    struct AutOp { int pi[3]; int cp[3]; int do_conj; };
    auto verify_fixes_T3 = [&](const AutOp& op) {
        static const int NX[3][3] = {{0,1,2}, {1,2,0}, {2,0,1}};
        static const int PH[3][3] = {{0,0,0}, {0,2,0}, {2,2,0}};
        u32 W[3] = {1, W1, W2};
        Vec27 out{};
        for (int c=0;c<3;++c) for (int b=0;b<3;++b) for (int a=0;a<3;++a) {
            int d[3] = {a, b, c}; u32 val = T3_3[a+3*b+9*c];
            if (op.do_conj) { val = modpow(val, P - 2); for (int q=0;q<3;++q) if (d[q]!=0) d[q]=3-d[q]; }
            int nd[3], ph = 0;
            for (int q=0;q<3;++q) { nd[q] = NX[op.cp[q]][d[q]]; ph += PH[op.cp[q]][d[q]]; }
            int pd[3] = {nd[op.pi[0]], nd[op.pi[1]], nd[op.pi[2]]};
            out[pd[0]+3*pd[1]+9*pd[2]] = mulm(val, W[ph % 3]);
        }
        u32 ratio = mulm(out[0], modpow(T3_3[0], P - 2));
        for (int x = 0; x < 27; ++x) if (out[x] != mulm(ratio, T3_3[x])) return false;
        return true;
    };
    std::vector<AutOp> gens = {{{1,0,2},{0,0,0},0}, {{1,2,0},{0,0,0},0}, {{0,1,2},{1,0,0},0}, {{0,1,2},{0,0,0},1}};
    std::vector<std::vector<int>> raw_gen_perm(gens.size(), std::vector<int>(M));
    for (size_t g = 0; g < gens.size(); ++g) {
        if (!verify_fixes_T3(gens[g])) { std::fprintf(stderr, "FATAL gen %zu T3 fix\n", g); return 2; }
        for (int i = 0; i < M; ++i) {
            Vec27 img = apply_aut_t3(S_raw[i], gens[g].pi, gens[g].cp, gens[g].do_conj);
            auto it = key_to_idx.find(vec_proj_key(img, rnd));
            int found = -1;
            if (it != key_to_idx.end()) {
                for (int cand : it->second) {
                    if (vec_proj_equal<27>(img, S_raw[cand])) { found = cand; break; }
                }
            }
            if (found < 0) { std::fprintf(stderr, "FATAL gen %zu S3 closure (exact)\n", g); return 2; }
            raw_gen_perm[g][i] = found;
        }
    }
    std::vector<int> raw_oid(M, -1);
    std::vector<std::vector<int>> orbits;
    for (int i = 0; i < M; ++i) {
        if (raw_oid[i] >= 0) continue;
        int oid = (int)orbits.size();
        std::vector<int> q = {i}; raw_oid[i] = oid;
        for (size_t qi = 0; qi < q.size(); ++qi)
            for (size_t g = 0; g < gens.size(); ++g) {
                int nxt = raw_gen_perm[g][q[qi]];
                if (raw_oid[nxt] < 0) { raw_oid[nxt] = oid; q.push_back(nxt); }
            }
        orbits.push_back(std::move(q));
    }
    std::vector<Vec27> S(M);
    std::vector<std::vector<uint8_t>> SC_T(27, std::vector<uint8_t>(M));
    std::vector<int> orb_id(M), old_to_new(M), orb_start(orbits.size());
    int pos = 0;
    for (size_t oid = 0; oid < orbits.size(); ++oid) {
        orb_start[oid] = pos;
        for (int old_i : orbits[oid]) {
            S[pos] = S_raw[old_i]; orb_id[pos] = (int)oid; old_to_new[old_i] = pos;
            for (int c = 0; c < 27; ++c) { u32 v = S[pos][c]; SC_T[c][pos] = (v==0)?0:(v==1?1:(v==W1?2:3)); }
            ++pos;
        }
    }
    std::vector<std::vector<int>> gen_perm(gens.size(), std::vector<int>(M));
    for (size_t g = 0; g < gens.size(); ++g)
        for (int old_i = 0; old_i < M; ++old_i) gen_perm[g][old_to_new[old_i]] = old_to_new[raw_gen_perm[g][old_i]];

    std::vector<std::vector<int>> all_G;
    {
        std::vector<int> id(M); for (int i = 0; i < M; ++i) id[i] = i;
        std::unordered_map<u64, std::vector<int>> sg;
        auto hp = [&](const std::vector<int>& p) { u64 h = 0; for (int i = 0; i < 64; ++i) h = h * 1315423911ULL + (u64)p[i * 400]; return h; };
        all_G.push_back(id); sg[hp(id)].push_back(0);
        for (size_t idx = 0; idx < all_G.size(); ++idx)
            for (size_t g = 0; g < gens.size(); ++g) {
                std::vector<int> np(M); for (int i = 0; i < M; ++i) np[i] = gen_perm[g][all_G[idx][i]];
                u64 h = hp(np);
                bool exists = false;
                auto it = sg.find(h);
                if (it != sg.end()) {
                    for (int prev : it->second) if (all_G[prev] == np) { exists = true; break; }
                }
                if (!exists) { sg[h].push_back((int)all_G.size()); all_G.push_back(std::move(np)); }
            }
    }
    if (all_G.size() != 324) { std::fprintf(stderr, "FATAL |G|=%zu\n", all_G.size()); return 2; }

    std::vector<TaskPair> reduced_pairs;
    std::unordered_map<u64, int> pair_lookup;
    pair_lookup.reserve(2500000);
    for (size_t oi = 0; oi < orbits.size(); ++oi) {
        int i = orb_start[oi];
        std::vector<int> stab_i;
        for (size_t g = 0; g < all_G.size(); ++g) if (all_G[g][i] == i) stab_i.push_back((int)g);
        std::vector<uint8_t> vis(M, 0);
        for (int j = orb_start[oi]; j < M; ++j) {
            if (j == i || vis[j]) continue;
            int ks = orb_start[orb_id[j]];
            reduced_pairs.push_back({i, j, ks});
            pair_lookup[((u64)i << 20) | (u64)j] = ks;
            for (int g : stab_i) vis[all_G[g][j]] = 1;
        }
    }
    std::printf("  Verified |Aut(|T_3>^3)| = %zu, %zu orbits, %zu lossless reduced (i, j) pairs.\n",
                all_G.size(), orbits.size(), reduced_pairs.size());

    // Self-test symmetry coverage on 50,000 random quadruples
    {
        u64 rng = 0xdeadbeef12345678ULL;
        auto nm = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (int)(rng % M); };
        for (int t = 0; t < 50000; ++t) {
            int q[4]; q[0] = nm();
            do { q[1] = nm(); } while (q[1] == q[0]);
            do { q[2] = nm(); } while (q[2] == q[0] || q[2] == q[1]);
            do { q[3] = nm(); } while (q[3] == q[0] || q[3] == q[1] || q[3] == q[2]);
            bool cov = false;
            for (size_t g = 0; g < all_G.size() && !cov; ++g) {
                int m[4] = {all_G[g][q[0]], all_G[g][q[1]], all_G[g][q[2]], all_G[g][q[3]]};
                for (int a = 0; a < 4 && !cov; ++a) for (int b = 0; b < 4 && !cov; ++b) {
                    if (a == b) continue;
                    auto it = pair_lookup.find(((u64)m[a] << 20) | (u64)m[b]);
                    if (it != pair_lookup.end()) {
                        bool ok = true; for (int c = 0; c < 4; ++c) if (c != a && c != b && m[c] < it->second) ok = false;
                        if (ok) cov = true;
                    }
                }
            }
            if (!cov) { std::fprintf(stderr, "FATAL sym cov %d\n", t); return 2; }
        }
        std::printf("  Symmetry coverage self-test (50,000 random quads): 50,000 / 50,000 covered.\n");
    }

    // Positive controls (must HIT!)
    {
        int plus3 = old_to_new[10557];
        std::vector<TaskPair> tp;
        for (int j = 0; j < 4000; ++j) if (j != plus3) tp.push_back({plus3, j, 0});
        if (run_rank4_proj("POS_CTRL_1 |N>^3", S, SC_T, N_3, tp, true) == 0) { std::fprintf(stderr, "FATAL pc1\n"); return 2; }
    }
    {
        size_t mid = reduced_pairs.size() / 2;
        int i0 = reduced_pairs[mid].i, j0 = reduced_pairs[mid].j, ks0 = reduced_pairs[mid].k_start;
        int k1_0 = std::min(M - 2, ks0 + 37), k2_0 = std::min(M - 1, ks0 + 109);
        if (k1_0 == i0 || k1_0 == j0) k1_0 += 3;
        if (k2_0 == i0 || k2_0 == j0 || k2_0 == k1_0) k2_0 += 3;
        Vec27 T_syn{};
        for (int x = 0; x < 27; ++x)
            T_syn[x] = addm(addm(mulm(7, S[i0][x]), mulm(11, S[j0][x])), addm(mulm(13, S[k1_0][x]), mulm(17, S[k2_0][x])));
        if (run_rank4_proj("POS_CTRL_2 SYNTH_R4", S, SC_T, T_syn, {reduced_pairs[mid]}, true) == 0) { std::fprintf(stderr, "FATAL pc2\n"); return 2; }
    }

    if (run_rank4_proj("|T_3>^3 EXHAUSTIVE", S, SC_T, T3_3, reduced_pairs, false) != 0) {
        std::fprintf(stderr, "UNEXPECTED HIT on |T_3>^3 rank<=4!\n"); return 10;
    }

    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - T_ALL).count();
    std::printf("\nALL EXACT ZERO-FLOAT LOWER-BOUND PROOFS COMPLETED mod %u in %.2fs.\n", P, tot_s);
    return 0;
}
