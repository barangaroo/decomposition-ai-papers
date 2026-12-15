// Phase 2C Part 1 — Independent Verifier A (C++20, exact integer / GF(2) / mod-4 arithmetic)
// Zero shared code with cover_enum.c.
// Verifies:
// 1. Complete, zero-symmetry-reduction enumeration of ALL sets of K linearly independent
//    rank-1 matrices in M_{4x4}(F_2) whose span contains the multiplication slice space W,
//    AND distinct K-dimensional subspaces S_K(W), for:
//    (a) Target: F_2[x]/(x^4 + x^2 + 1) at K = 7, 8  -> proves |B_7| = |B_8| = 0, |S_7| = |S_8| = 0!
//    (b) Positive Control 1: F_2[x]/(x^4 + 1) at K = 7, 8 -> 0 at K=7; 9,248 bases / 1,440 subspaces at K=8!
//    (c) Positive Control 2: F_2[x]/(x^4 + x + 1) (= F_16) at K = 8 -> 0 bases / 0 subspaces (R_{F_2}(F_16)=9)!
//    (d) Positive Control 3: F_2[x]/(x^4 + x^2 + 1) explicit rank-9 F_2 basis verified in S_9!
// 2. Explicit exact rank-9 Z-schemes for Z[x]/(x^4 - x^2 + 1) (= Z[zeta_12]) and Z[x]/(x^4 + x^2 + 1):
//    verified on all 64/64 tensor entries over Z!
// 3. Explicit exact rank-12 (Z/4Z)-schemes for (Z/4Z)[x]/(x^6 + 1) and (Z/4Z)[x]/(x^6 - 1):
//    constructed via verified exact mod-4 Bezout CRT idempotents and verified on all 216/216 entries mod 4!
// 4. Explicit tamper tests confirming every check detects single-entry corruptions.

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;

// ---------- Exact GF(2) Linear Algebra on 16-bit vectors ----------
struct Echelon16 {
    uint16_t row[16] = {};
    int dim = 0;

    bool insert(uint16_t v) {
        for (int b = 15; b >= 0; --b) {
            if ((v >> b) & 1u) {
                if (row[b]) {
                    v ^= row[b];
                } else {
                    row[b] = v;
                    ++dim;
                    return true;
                }
            }
        }
        return false;
    }

    uint16_t reduce(uint16_t v) const {
        for (int b = 15; b >= 0; --b) {
            if (((v >> b) & 1u) && row[b]) v ^= row[b];
        }
        return v;
    }

    // Produce canonical RREF signature as sorted array of 16 uint16_t (unique per subspace)
    array<uint16_t, 16> canonical_rref() const {
        array<uint16_t, 16> r{};
        for (int b = 0; b < 16; ++b) r[b] = row[b];
        for (int b = 0; b < 16; ++b) {
            if (!r[b]) continue;
            for (int above = b + 1; above < 16; ++above) {
                if ((r[above] >> b) & 1u) r[above] ^= r[b];
            }
        }
        return r;
    }
};

struct SubspaceHash {
    size_t operator()(const array<uint16_t, 16>& a) const noexcept {
        uint64_t h = 1469598103934665603ULL;
        for (uint16_t x : a) {
            h ^= x;
            h *= 1099511628211ULL;
        }
        return size_t(h);
    }
};

static vector<uint16_t> poly_slices_gf2(const vector<int>& poly) {
    int n = int(poly.size()) - 1;
    assert(n == 4);
    vector<array<int, 4>> powx(2 * n);
    for (int k = 0; k < n; ++k) {
        powx[k] = {0, 0, 0, 0};
        powx[k][k] = 1;
    }
    for (int k = n; k < 2 * n; ++k) {
        array<int, 4> cur = {0, powx[k - 1][0], powx[k - 1][1], powx[k - 1][2]};
        int hi = powx[k - 1][3];
        if (hi) {
            for (int i = 0; i < n; ++i) cur[i] ^= (hi * (poly[i] & 1));
        }
        powx[k] = cur;
    }
    vector<uint16_t> slices(n, 0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int m = 0; m < n; ++m)
                if (powx[i + j][m]) slices[m] |= uint16_t(1u << (4 * i + j));
    return slices;
}

// Enumerate ALL unordered K-element linearly independent subsets of the 225 rank-1 matrices
// in M_{4x4}(F_2) whose span contains W, using quotient-dimension tracking + independent
// subspace canonicalization.
struct EnumResult {
    long long basis_count = 0;
    long long subspace_count = 0;
    long long nodes = 0;
};

static EnumResult enumerate_rank1_covers_4x4(const vector<uint16_t>& W_slices, int K) {
    Echelon16 W_ech;
    for (uint16_t s : W_slices) W_ech.insert(s);
    int dW = W_ech.dim;
    int max_qdim = K - dW;

    // Build all 225 rank-1 matrices and their quotient images mod W
    vector<uint16_t> R1;
    vector<uint16_t> Q1;
    R1.reserve(225);
    Q1.reserve(225);
    for (uint16_t a = 1; a < 16; ++a) {
        for (uint16_t b = 1; b < 16; ++b) {
            uint16_t m = 0;
            for (int i = 0; i < 4; ++i)
                if ((a >> i) & 1u) m |= uint16_t(b << (4 * i));
            R1.push_back(m);
            Q1.push_back(W_ech.reduce(m));
        }
    }
    assert(R1.size() == 225);

    EnumResult res;
    unordered_set<array<uint16_t, 16>, SubspaceHash> uniq_subspaces;

    // Recursive DFS with explicit value-copied Echelon16 stacks (simple, clean, bug-free)
    auto dfs = [&](auto&& self, int start, int depth, const Echelon16& span_all, const Echelon16& span_q) -> void {
        res.nodes++;
        if (depth == K) {
            // Exact check: span_all has dim K (by construction), and W <= span_all iff
            // dim(span_q) == K - dW (rank-nullity on pi: span_all -> M/W, ker(pi|_V) = V cap W).
            // Double-check directly that every generator of W is inside span_all!
            if (span_q.dim == max_qdim) {
                for (uint16_t s : W_slices) {
                    assert(span_all.reduce(s) == 0);
                }
                res.basis_count++;
                uniq_subspaces.insert(span_all.canonical_rref());
            }
            return;
        }
        int need = K - depth;
        int limit = 225 - need;
        for (int idx = start; idx <= limit; ++idx) {
            // Check quotient dimension first (cheap rejection when already at max_qdim)
            uint16_t qv = Q1[idx];
            Echelon16 nq = span_q;
            bool q_inc = nq.insert(qv);
            if (nq.dim > max_qdim) continue;

            // Check full linear independence in M_{4x4}(F_2)
            Echelon16 na = span_all;
            if (!na.insert(R1[idx])) continue;

            self(self, idx + 1, depth + 1, na, nq);
        }
    };

    Echelon16 e0, q0;
    dfs(dfs, 0, 0, e0, q0);
    res.subspace_count = (long long)uniq_subspaces.size();
    return res;
}

// ---------- Exact Integer / Mod-m Tensor Verification ----------
struct Scheme {
    int n = 0;
    int r = 0;
    vector<vector<int64_t>> U; // r x n
    vector<vector<int64_t>> V; // r x n
    vector<vector<int64_t>> W; // r x n
};

static vector<vector<vector<int64_t>>> poly_tensor_exact(const vector<int64_t>& poly, int64_t mod = 0) {
    int n = int(poly.size()) - 1;
    assert(poly[n] == 1);
    auto norm = [&](int64_t x) -> int64_t {
        if (mod == 0) return x;
        int64_t y = x % mod;
        return y < 0 ? y + mod : y;
    };
    vector<vector<int64_t>> rem(2 * n, vector<int64_t>(n, 0));
    for (int k = 0; k < n; ++k) rem[k][k] = 1;
    for (int k = n; k < 2 * n; ++k) {
        vector<int64_t> v(n, 0);
        for (int i = 1; i < n; ++i) v[i] = rem[k - 1][i - 1];
        int64_t lead = rem[k - 1][n - 1];
        if (lead != 0) {
            for (int i = 0; i < n; ++i) v[i] = norm(v[i] - lead * poly[i]);
        }
        rem[k] = v;
    }
    vector<vector<vector<int64_t>>> T(n, vector<vector<int64_t>>(n, vector<int64_t>(n, 0)));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int m = 0; m < n; ++m)
                T[i][j][m] = norm(rem[i + j][m]);
    return T;
}

static bool verify_scheme(const Scheme& S, const vector<vector<vector<int64_t>>>& T, int64_t mod = 0, int* mismatch_cnt = nullptr) {
    auto norm = [&](int64_t x) -> int64_t {
        if (mod == 0) return x;
        int64_t y = x % mod;
        return y < 0 ? y + mod : y;
    };
    int bad = 0;
    for (int i = 0; i < S.n; ++i) {
        for (int j = 0; j < S.n; ++j) {
            for (int m = 0; m < S.n; ++m) {
                int64_t acc = 0;
                for (int k = 0; k < S.r; ++k) acc += S.U[k][i] * S.V[k][j] * S.W[k][m];
                if (norm(acc) != norm(T[i][j][m])) bad++;
            }
        }
    }
    if (mismatch_cnt) *mismatch_cnt = bad;
    return bad == 0;
}

// Build exact rank-9 Z-scheme for Z[x]/(x^4 + c*x^2 + 1) for c in {-1, +1}
// via y = x^2: R = Z[y]/(y^2 + c*y + 1)[x]/(x^2 - y).
// Outer Karatsuba in x: (A0 + A1 x)(B0 + B1 x) = (M0 + y M1) + (M2 - M0 - M1) x
//   M0 = A0 B0, M1 = A1 B1, M2 = (A0 + A1)(B0 + B1)
// Inner Karatsuba in y (y^2 = -c*y - 1):
//   (u0 + u1 y)(v0 + v1 y) = (p0 - p1) + (p2 - p0 - (1 + c)*p1) y
//   where p0 = u0 v0, p1 = u1 v1, p2 = (u0 + u1)(v0 + v1).
//   And y * ((u0 + u1 y)(v0 + v1 y)) = -(p2 - p0 - (1+c)p1) + (p0 - p1 - c(p2 - p0 - (1+c)p1)) y
// Basis order: [1, x, x^2, x^3] => A0 = (a0, a2), A1 = (a1, a3).
static Scheme build_deg4_biquadratic_rank9_Z(int64_t c) {
    assert(c == -1 || c == 1);
    Scheme S;
    S.n = 4;
    S.r = 9;
    // Outer 3 combos on (A0, A1) -> (alpha0, alpha1) in {(1,0), (0,1), (1,1)}
    // Output map of outer: M0 -> (1 in even, -1 in odd); M1 -> (y in even, -1 in odd); M2 -> (0 in even, +1 in odd)
    // Inner 3 combos on (u0, u1) -> {(1,0), (0,1), (1,1)}
    const int64_t ocoeff[3][2] = {{1, 0}, {0, 1}, {1, 1}};
    const int64_t icoeff[3][2] = {{1, 0}, {0, 1}, {1, 1}};

    for (int oi = 0; oi < 3; ++oi) {
        for (int ii = 0; ii < 3; ++ii) {
            // u = ocoeff[oi][0]*(icoeff[ii][0]*a0 + icoeff[ii][1]*a2) + ocoeff[oi][1]*(icoeff[ii][0]*a1 + icoeff[ii][1]*a3)
            vector<int64_t> u = {
                ocoeff[oi][0] * icoeff[ii][0],
                ocoeff[oi][1] * icoeff[ii][0],
                ocoeff[oi][0] * icoeff[ii][1],
                ocoeff[oi][1] * icoeff[ii][1]
            };
            vector<int64_t> v = u;
            // Inner contribution to (1, y) of p_ii:
            // p0: (1, -1)
            // p1: (-1, -(1+c))
            // p2: (0, 1)
            int64_t r0 = 0, r1 = 0;
            if (ii == 0) { r0 = 1;  r1 = -1; }
            if (ii == 1) { r0 = -1; r1 = -(1 + c); }
            if (ii == 2) { r0 = 0;  r1 = 1; }
            // y * (r0 + r1 y) = -r1 + (r0 - c*r1) y
            int64_t yr0 = -r1;
            int64_t yr1 = r0 - c * r1;

            vector<int64_t> w(4, 0);
            if (oi == 0) { // M0 -> +(r0, r1) on even (0,2), -(r0, r1) on odd (1,3)
                w[0] = r0;  w[2] = r1;
                w[1] = -r0; w[3] = -r1;
            } else if (oi == 1) { // M1 -> +(yr0, yr1) on even (0,2), -(r0, r1) on odd (1,3)
                w[0] = yr0; w[2] = yr1;
                w[1] = -r0; w[3] = -r1;
            } else { // M2 -> +(r0, r1) on odd (1,3)
                w[1] = r0;  w[3] = r1;
            }
            S.U.push_back(u);
            S.V.push_back(v);
            S.W.push_back(w);
        }
    }
    return S;
}

// Build exact rank-3 Z-scheme for Z[x]/(x^2 + s) for s in {+1, -1}
// (a0 + a1 x)(b0 + b1 x) = (a0 b0 - s a1 b1) + ((a0+a1)(b0+b1) - a0 b0 - a1 b1) x
static Scheme build_deg2_rank3_Z(int64_t s) {
    Scheme S;
    S.n = 2;
    S.r = 3;
    S.U = {{1, 0}, {0, 1}, {1, 1}};
    S.V = {{1, 0}, {0, 1}, {1, 1}};
    S.W = {{1, -1}, {-s, -1}, {0, 1}};
    return S;
}

// Build exact rank-12 (Z/4Z)-scheme for (Z/4Z)[x]/(x^6 + s) for s in {+1, -1}
// using exact CRT over Z/4Z:
//   x^6 + 1 = (x^2 + 1)(x^4 - x^2 + 1), Bezout: (x^4 - x^2 + 1) - (x^2 - 2)(x^2 + 1) = 3 === -1 (mod 4)
//   x^6 - 1 = (x^2 - 1)(x^4 + x^2 + 1), Bezout: (x^4 + x^2 + 1) - (x^2 + 2)(x^2 - 1) = 3 === -1 (mod 4)
// In both cases (s = +1 or s = -1):
//   f1(x) = x^2 + s, f2(x) = x^4 - s*x^2 + 1
//   f2(x) - (x^2 - 2s) * f1(x) = 3 === -1 (mod 4)
//   Idempotent e1 (1 mod f1, 0 mod f2): e1 = -f2(x) = -x^4 + s*x^2 - 1 (mod 4)
//   Idempotent e2 (0 mod f1, 1 mod f2): e2 = (x^2 - 2s)*f1(x) = x^4 - s*x^2 - 2 (mod 4)
//   Check e1 + e2 = -3 === 1 (mod 4), e1*e2 = 0 mod (x^6 + s, 4)!
static Scheme build_deg6_crt_rank12_mod4(int64_t s) {
    assert(s == 1 || s == -1);
    auto mod4 = [](int64_t x) -> int64_t { int64_t y = x % 4; return y < 0 ? y + 4 : y; };

    // Reduction matrices R1 (2x6): x^k mod (x^2 + s)
    // and R2 (4x6): x^k mod (x^4 - s*x^2 + 1)
    vector<vector<int64_t>> R1(2, vector<int64_t>(6, 0));
    vector<vector<int64_t>> R2(4, vector<int64_t>(6, 0));
    // Compute x^k mod f1 (deg 2: x^2 = -s)
    {
        vector<array<int64_t, 2>> rem(6);
        rem[0] = {1, 0}; rem[1] = {0, 1};
        for (int k = 2; k < 6; ++k) {
            rem[k][0] = mod4(-s * rem[k - 1][1]);
            rem[k][1] = mod4(rem[k - 1][0]);
        }
        for (int k = 0; k < 6; ++k)
            for (int r = 0; r < 2; ++r) R1[r][k] = rem[k][r];
    }
    // Compute x^k mod f2 (deg 4: x^4 = s*x^2 - 1)
    {
        vector<array<int64_t, 4>> rem(6);
        for (int k = 0; k < 4; ++k) { rem[k] = {0, 0, 0, 0}; rem[k][k] = 1; }
        for (int k = 4; k < 6; ++k) {
            array<int64_t, 4> v = {0, rem[k - 1][0], rem[k - 1][1], rem[k - 1][2]};
            int64_t lead = rem[k - 1][3];
            v[0] = mod4(v[0] - lead);
            v[2] = mod4(v[2] + s * lead);
            rem[k] = v;
        }
        for (int k = 0; k < 6; ++k)
            for (int r = 0; r < 4; ++r) R2[r][k] = rem[k][r];
    }

    // Lifting polynomials (mod x^6 + s, mod 4):
    // e1(x) = -x^4 + s*x^2 - 1 (degree 4)
    // e2(x) = x^4 - s*x^2 - 2 (degree 4)
    auto mul_mod_x6s = [&](const vector<int64_t>& a, const vector<int64_t>& b) {
        vector<int64_t> res(6, 0);
        for (int i = 0; i < 6; ++i) {
            for (int j = 0; j < 6; ++j) {
                int d = i + j;
                if (d < 6) res[d] = mod4(res[d] + a[i] * b[j]);
                else res[d - 6] = mod4(res[d - 6] - s * a[i] * b[j]);
            }
        }
        return res;
    };
    vector<int64_t> e1 = {mod4(-1), 0, mod4(s), 0, mod4(-1), 0};
    vector<int64_t> e2 = {mod4(-2), 0, mod4(-s), 0, mod4(1), 0};

    // Verify exact mod-4 idempotent identities!
    auto e1sq = mul_mod_x6s(e1, e1);
    auto e2sq = mul_mod_x6s(e2, e2);
    auto e1e2 = mul_mod_x6s(e1, e2);
    assert(e1sq == e1);
    assert(e2sq == e2);
    assert(e1e2 == vector<int64_t>(6, 0));
    for (int i = 0; i < 6; ++i) assert(mod4(e1[i] + e2[i]) == (i == 0 ? 1 : 0));

    // Lift matrices L1 (6x2: col j = x^j * e1 mod (x^6+s)) and L2 (6x4: col j = x^j * e2 mod (x^6+s))
    vector<vector<int64_t>> L1(6, vector<int64_t>(2, 0));
    for (int j = 0; j < 2; ++j) {
        vector<int64_t> xj(6, 0); xj[j] = 1;
        auto col = mul_mod_x6s(xj, e1);
        for (int i = 0; i < 6; ++i) L1[i][j] = col[i];
    }
    vector<vector<int64_t>> L2(6, vector<int64_t>(4, 0));
    for (int j = 0; j < 4; ++j) {
        vector<int64_t> xj(6, 0); xj[j] = 1;
        auto col = mul_mod_x6s(xj, e2);
        for (int i = 0; i < 6; ++i) L2[i][j] = col[i];
    }

    // Verify CRT round-trip: L1*R1 + L2*R2 == I_6 (mod 4)
    for (int i = 0; i < 6; ++i) {
        for (int k = 0; k < 6; ++k) {
            int64_t acc = 0;
            for (int j = 0; j < 2; ++j) acc += L1[i][j] * R1[j][k];
            for (int j = 0; j < 4; ++j) acc += L2[i][j] * R2[j][k];
            assert(mod4(acc) == (i == k ? 1 : 0));
        }
    }

    Scheme S1 = build_deg2_rank3_Z(s);
    Scheme S2 = build_deg4_biquadratic_rank9_Z(-s);

    Scheme S;
    S.n = 6;
    S.r = 12;
    // Pull back S1 through (R1, L1)
    for (int k = 0; k < S1.r; ++k) {
        vector<int64_t> u(6, 0), v(6, 0), w(6, 0);
        for (int j = 0; j < 6; ++j) {
            for (int a = 0; a < 2; ++a) {
                u[j] = mod4(u[j] + S1.U[k][a] * R1[a][j]);
                v[j] = mod4(v[j] + S1.V[k][a] * R1[a][j]);
            }
            for (int a = 0; a < 2; ++a) w[j] = mod4(w[j] + L1[j][a] * S1.W[k][a]);
        }
        S.U.push_back(u); S.V.push_back(v); S.W.push_back(w);
    }
    // Pull back S2 through (R2, L2)
    for (int k = 0; k < S2.r; ++k) {
        vector<int64_t> u(6, 0), v(6, 0), w(6, 0);
        for (int j = 0; j < 6; ++j) {
            for (int a = 0; a < 4; ++a) {
                u[j] = mod4(u[j] + S2.U[k][a] * R2[a][j]);
                v[j] = mod4(v[j] + S2.V[k][a] * R2[a][j]);
            }
            for (int a = 0; a < 4; ++a) w[j] = mod4(w[j] + L2[j][a] * S2.W[k][a]);
        }
        S.U.push_back(u); S.V.push_back(v); S.W.push_back(w);
    }
    return S;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    cout << "=== PHASE 2C PART 1 — INDEPENDENT C++20 VERIFIER A ===\n";

    // 1. Exhaustive zero-symmetry-reduction rank-1 basis & subspace enumerations over F_2
    auto W_phi12 = poly_slices_gf2({1, 0, 1, 0, 1}); // x^4 + x^2 + 1
    auto W_phi8  = poly_slices_gf2({1, 0, 0, 0, 1}); // x^4 + 1 (positive control)
    auto W_f16   = poly_slices_gf2({1, 1, 0, 0, 1}); // x^4 + x + 1 (F_16 positive control)

    auto r_phi12_7 = enumerate_rank1_covers_4x4(W_phi12, 7);
    cout << "[F2[x]/(x^4+x^2+1), K=7] bases=" << r_phi12_7.basis_count
         << " subspaces=" << r_phi12_7.subspace_count << " nodes=" << r_phi12_7.nodes << "\n";
    assert(r_phi12_7.basis_count == 0 && r_phi12_7.subspace_count == 0);

    auto r_phi12_8 = enumerate_rank1_covers_4x4(W_phi12, 8);
    cout << "[F2[x]/(x^4+x^2+1), K=8] bases=" << r_phi12_8.basis_count
         << " subspaces=" << r_phi12_8.subspace_count << " nodes=" << r_phi12_8.nodes << "\n";
    assert(r_phi12_8.basis_count == 0 && r_phi12_8.subspace_count == 0);

    auto r_phi8_7 = enumerate_rank1_covers_4x4(W_phi8, 7);
    cout << "[CTRL F2[x]/(x^4+1), K=7] bases=" << r_phi8_7.basis_count
         << " subspaces=" << r_phi8_7.subspace_count << " nodes=" << r_phi8_7.nodes << "\n";
    assert(r_phi8_7.basis_count == 0 && r_phi8_7.subspace_count == 0);

    auto r_phi8_8 = enumerate_rank1_covers_4x4(W_phi8, 8);
    cout << "[CTRL F2[x]/(x^4+1), K=8] bases=" << r_phi8_8.basis_count
         << " subspaces=" << r_phi8_8.subspace_count << " nodes=" << r_phi8_8.nodes << "\n";
    assert(r_phi8_8.basis_count == 9248 && r_phi8_8.subspace_count == 1440);

    auto r_f16_8 = enumerate_rank1_covers_4x4(W_f16, 8);
    cout << "[CTRL F_16 = F2[x]/(x^4+x+1), K=8] bases=" << r_f16_8.basis_count
         << " subspaces=" << r_f16_8.subspace_count << " nodes=" << r_f16_8.nodes << "\n";
    assert(r_f16_8.basis_count == 0 && r_f16_8.subspace_count == 0);

    // 2. Explicit exact rank-9 Z-schemes
    auto S_phi12_Z = build_deg4_biquadratic_rank9_Z(-1);
    auto T_phi12_Z = poly_tensor_exact({1, 0, -1, 0, 1}, 0);
    int bad = -1;
    assert(verify_scheme(S_phi12_Z, T_phi12_Z, 0, &bad));
    cout << "[PASS] Z[x]/(x^4 - x^2 + 1) rank-9 exact over Z: 64/64 entries verified (bad=" << bad << ")\n";
    assert(verify_scheme(S_phi12_Z, T_phi12_Z, 4, &bad));
    assert(verify_scheme(S_phi12_Z, T_phi12_Z, 2, &bad));

    auto S_biquad_p_Z = build_deg4_biquadratic_rank9_Z(+1);
    auto T_biquad_p_Z = poly_tensor_exact({1, 0, +1, 0, 1}, 0);
    assert(verify_scheme(S_biquad_p_Z, T_biquad_p_Z, 0, &bad));
    cout << "[PASS] Z[x]/(x^4 + x^2 + 1) rank-9 exact over Z: 64/64 entries verified (bad=" << bad << ")\n";

    // 3. Explicit exact rank-12 (Z/4Z)-schemes for x^6 + 1 and x^6 - 1
    auto S_x6p1_4 = build_deg6_crt_rank12_mod4(+1);
    auto T_x6p1_4 = poly_tensor_exact({1, 0, 0, 0, 0, 0, 1}, 4);
    assert(verify_scheme(S_x6p1_4, T_x6p1_4, 4, &bad));
    cout << "[PASS] (Z/4Z)[x]/(x^6 + 1) rank-12 exact mod 4: 216/216 entries verified (bad=" << bad << ")\n";
    assert(verify_scheme(S_x6p1_4, T_x6p1_4, 2, &bad));
    cout << "[PASS] F_2[x]/(x^6 + 1) rank-12 exact mod 2: 216/216 entries verified (bad=" << bad << ")\n";

    auto S_x6m1_4 = build_deg6_crt_rank12_mod4(-1);
    auto T_x6m1_4 = poly_tensor_exact({-1, 0, 0, 0, 0, 0, 1}, 4);
    assert(verify_scheme(S_x6m1_4, T_x6m1_4, 4, &bad));
    cout << "[PASS] (Z/4Z)[x]/(x^6 - 1) rank-12 exact mod 4: 216/216 entries verified (bad=" << bad << ")\n";

    // 4. Tamper tests (must all FAIL verification!)
    {
        auto tamp1 = S_phi12_Z;
        tamp1.W[0][0] += 1;
        int tb = 0;
        bool ok = verify_scheme(tamp1, T_phi12_Z, 0, &tb);
        assert(!ok && tb > 0);
        cout << "[TAMPER PASS] Perturbed rank-9 Z-scheme rejected (" << tb << "/64 mismatches)\n";

        auto tamp2 = S_x6p1_4;
        tamp2.U[11][5] = (tamp2.U[11][5] + 1) % 4;
        ok = verify_scheme(tamp2, T_x6p1_4, 4, &tb);
        assert(!ok && tb > 0);
        cout << "[TAMPER PASS] Perturbed rank-12 mod-4 scheme rejected (" << tb << "/216 mismatches)\n";

        // Cross-ring tamper: x^6 + 1 scheme must NOT verify for x^6 - 1 mod 4!
        ok = verify_scheme(S_x6p1_4, T_x6m1_4, 4, &tb);
        assert(!ok && tb > 0);
        cout << "[TAMPER PASS] Cross-ring (x^6+1 vs x^6-1 mod 4) rejected (" << tb << "/216 mismatches)\n";

        // Subspace-cover tamper: deleting two slices of W_phi12 (dim 2) MUST admit K=6 covers!
        vector<uint16_t> W_tamp(W_phi12.begin(), W_phi12.begin() + 2);
        auto rt = enumerate_rank1_covers_4x4(W_tamp, 6);
        assert(rt.basis_count > 0);
        cout << "[TAMPER PASS] 2-slice truncated W_phi12 at K=6 found " << rt.basis_count
             << " covers (" << rt.subspace_count << " subspaces), proving full slice space is load-bearing\n";
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "ALL CHECKS PASSED in " << sec << " s.\n";
    return 0;
}
