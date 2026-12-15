// Clean-room independent C++17 exhaustive verifier for 3x3x3 bilinear multiplication rank
// over F_2, Z/4Z, and Z/8Z.
//
// Zero floating point. Every lift and every dual non-liftability certificate is
// explicitly asserted against the target multiplication tensor.
//
// Compile: clang++ -O3 -std=c++17 -Wall -Wextra deg3_mod4_check.cpp -o deg3_mod4_check
// Usage:
//   ./deg3_mod4_check --self-test
//   ./deg3_mod4_check --pure <m>
//   ./deg3_mod4_check --monic <c0> <c1> <c2>        (y^3 + c2*y^2 + c1*y + c0 = 0)
//   ./deg3_mod4_check --df <a> <b> <c> <d>          (Delone-Faddeev normal basis)
//   ./deg3_mod4_check --tensor <27 ints mod 8>      (T[i][j][k] row-major)

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using Tensor3 = std::array<std::array<std::array<int, 3>, 3>, 3>;

inline int mod_pos(int x, int m) {
    int r = x % m;
    return r < 0 ? r + m : r;
}

Tensor3 make_monic_cubic(int c0, int c1, int c2, int mod) {
    // y^3 = -c0 - c1*y - c2*y^2
    // y^4 = y*y^3 = -c0*y - c1*y^2 - c2*y^3 = c0*c2 + (c1*c2 - c0)*y + (c2^2 - c1)*y^2
    int p0 = mod_pos(-c0, mod);
    int p1 = mod_pos(-c1, mod);
    int p2 = mod_pos(-c2, mod);

    int q0 = mod_pos(p2 * p0, mod);
    int q1 = mod_pos(p0 + p2 * p1, mod);
    int q2 = mod_pos(p1 + p2 * p2, mod);

    Tensor3 T{};
    // 1 * e_j = e_j, e_i * 1 = e_i
    for (int i = 0; i < 3; ++i) {
        T[0][i][i] = 1 % mod;
        T[i][0][i] = 1 % mod;
    }
    // y * y = y^2
    T[1][1][2] = 1 % mod;
    // y * y^2 = y^2 * y = y^3
    T[1][2] = {p0, p1, p2};
    T[2][1] = {p0, p1, p2};
    // y^2 * y^2 = y^4
    T[2][2] = {q0, q1, q2};
    return T;
}

Tensor3 make_delone_faddeev(int a, int b, int c, int d, int mod) {
    // Basis (1, omega, theta):
    // omega^2 = -ac + b*omega - a*theta
    // omega*theta = -ad
    // theta^2 = -bd + d*omega - c*theta
    Tensor3 T{};
    for (int i = 0; i < 3; ++i) {
        T[0][i][i] = 1 % mod;
        T[i][0][i] = 1 % mod;
    }
    T[1][1] = {mod_pos(-a * c, mod), mod_pos(b, mod), mod_pos(-a, mod)};
    T[1][2] = {mod_pos(-a * d, mod), 0, 0};
    T[2][1] = {mod_pos(-a * d, mod), 0, 0};
    T[2][2] = {mod_pos(-b * d, mod), mod_pos(d, mod), mod_pos(-c, mod)};
    return T;
}

// Check associativity mod m
bool is_associative(const Tensor3& T, int mod) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 3; ++k)
                for (int l = 0; l < 3; ++l) {
                    int lhs = 0, rhs = 0;
                    for (int m = 0; m < 3; ++m) {
                        lhs += T[i][j][m] * T[m][k][l];
                        rhs += T[j][k][m] * T[i][m][l];
                    }
                    if (mod_pos(lhs - rhs, mod) != 0) return false;
                }
    return true;
}

// Pack a 3x3 F_2 matrix into a 9-bit integer: bit (3*i + j) is entry (i,j).
inline uint16_t rank1_mask(int u, int v) {
    uint16_t m = 0;
    for (int i = 0; i < 3; ++i) {
        if ((u >> i) & 1) {
            for (int j = 0; j < 3; ++j) {
                if ((v >> j) & 1) m |= static_cast<uint16_t>(1u << (3 * i + j));
            }
        }
    }
    return m;
}

struct DecompF2 {
    int R = 0;
    std::vector<int> u; // 3-bit masks in [1..7]
    std::vector<int> v; // 3-bit masks in [1..7]
    std::vector<int> w; // 3-bit masks in [1..7]
};

struct DecompMod {
    int R = 0;
    std::vector<std::array<int, 3>> u, v, w;
};

bool verify_decomp_mod(const Tensor3& T, const DecompMod& D, int mod) {
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            for (int k = 0; k < 3; ++k) {
                int s = 0;
                for (int r = 0; r < D.R; ++r) {
                    s += D.u[r][i] * D.v[r][j] * D.w[r][k];
                }
                if (mod_pos(s - T[i][j][k], mod) != 0) return false;
            }
        }
    }
    return true;
}

bool verify_decomp_f2(const Tensor3& T, const DecompF2& D) {
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            for (int k = 0; k < 3; ++k) {
                int s = 0;
                for (int r = 0; r < D.R; ++r) {
                    s ^= (((D.u[r] >> i) & 1) & ((D.v[r] >> j) & 1) & ((D.w[r] >> k) & 1));
                }
                if (s != (T[i][j][k] & 1)) return false;
            }
        }
    }
    return true;
}

// Compute unique w_r given linearly independent E[0..R-1] whose span contains slices S[0..2].
// Returns false if any slice is NOT in span(E) or if any w_r == 0.
bool solve_w_from_basis(const uint16_t* E, int R, const uint16_t S[3], std::vector<int>& w_out) {
    // Gauss-Jordan over F_2 on 9 x (R + 3) augmented matrix.
    // Represent each of the 9 rows as a uint16_t: bits [0..R-1] for E, bits [R..R+2] for S.
    uint16_t rows[9];
    for (int bit = 0; bit < 9; ++bit) {
        uint16_t row = 0;
        for (int r = 0; r < R; ++r) {
            if ((E[r] >> bit) & 1) row |= static_cast<uint16_t>(1u << r);
        }
        for (int k = 0; k < 3; ++k) {
            if ((S[k] >> bit) & 1) row |= static_cast<uint16_t>(1u << (R + k));
        }
        rows[bit] = row;
    }

    int piv_row = 0;
    for (int col = 0; col < R; ++col) {
        int found = -1;
        for (int r = piv_row; r < 9; ++r) {
            if ((rows[r] >> col) & 1) {
                found = r;
                break;
            }
        }
        if (found < 0) return false; // E's not linearly independent
        std::swap(rows[piv_row], rows[found]);
        for (int r = 0; r < 9; ++r) {
            if (r != piv_row && ((rows[r] >> col) & 1)) {
                rows[r] ^= rows[piv_row];
            }
        }
        ++piv_row;
    }
    // Check consistency on remaining rows
    const uint16_t rhs_mask = static_cast<uint16_t>(7u << R);
    for (int r = piv_row; r < 9; ++r) {
        if (rows[r] & rhs_mask) return false;
    }

    w_out.assign(R, 0);
    for (int r = 0; r < R; ++r) {
        int wr = (rows[r] >> R) & 7;
        if (wr == 0) return false; // redundant term -> rank < R
        w_out[r] = wr;
    }
    return true;
}

// Enumerate ALL linearly independent R-subsets of the 49 rank-1 matrices over F_2
// whose span contains the 3 output slices of T mod 2.
// Valid as an EXHAUSTIVE enumeration of all rank-R F_2 decompositions whenever rank_{F_2}(T) == R.
std::vector<DecompF2> enumerate_f2_decomps(const Tensor3& T, int R) {
    uint16_t S[3] = {0, 0, 0};
    for (int k = 0; k < 3; ++k) {
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                if (T[i][j][k] & 1) S[k] |= static_cast<uint16_t>(1u << (3 * i + j));
    }

    struct R1 {
        int u, v;
        uint16_t mask;
    };
    std::array<R1, 49> all{};
    int idx = 0;
    for (int u = 1; u <= 7; ++u) {
        for (int v = 1; v <= 7; ++v) {
            all[idx++] = {u, v, rank1_mask(u, v)};
        }
    }

    // Backtracking maintaining linear basis (Gaussian basis of size <= 9)
    // and pruning when remaining picks cannot possibly cover S[0..2].
    // Wait: we can compute dim(span(chosen) + span(S)) - dim(span(chosen)):
    // if that exceeds (R - depth), PRUNE! (100% exact!)
    std::vector<DecompF2> results;
    uint16_t basis[9];
    int chosen_idx[9];
    uint16_t chosen_E[9];

    auto insert_basis = [](uint16_t x, uint16_t* b, int sz) -> uint16_t {
        for (int i = 0; i < sz; ++i) {
            uint16_t piv = b[i];
            // highest bit of piv
            int hb = 31 - __builtin_clz(piv);
            if ((x >> hb) & 1) x ^= piv;
        }
        return x;
    };

    auto missing_dims = [&](int bsz) -> int {
        uint16_t tmp[12];
        for (int i = 0; i < bsz; ++i) tmp[i] = basis[i];
        int tsz = bsz;
        for (int k = 0; k < 3; ++k) {
            uint16_t x = S[k];
            for (int i = 0; i < tsz; ++i) {
                int hb = 31 - __builtin_clz(tmp[i]);
                if ((x >> hb) & 1) x ^= tmp[i];
            }
            if (x) tmp[tsz++] = x;
        }
        return tsz - bsz;
    };

    auto dfs = [&](auto&& self, int start, int depth) -> void {
        int rem = R - depth;
        int need = missing_dims(depth);
        if (need > rem) return; // exact algebraic bound: adding rem vectors increases dim by <= rem

        if (depth == R) {
            // need == 0 guaranteed, basis has size R => linearly independent & spans S[0..2]
            std::vector<int> w;
            if (solve_w_from_basis(chosen_E, R, S, w)) {
                DecompF2 d;
                d.R = R;
                d.u.resize(R);
                d.v.resize(R);
                d.w = std::move(w);
                for (int r = 0; r < R; ++r) {
                    d.u[r] = all[chosen_idx[r]].u;
                    d.v[r] = all[chosen_idx[r]].v;
                }
                assert(verify_decomp_f2(T, d));
                results.push_back(std::move(d));
            }
            return;
        }

        int limit = 49 - rem;
        for (int i = start; i <= limit; ++i) {
            uint16_t reduced = insert_basis(all[i].mask, basis, depth);
            if (reduced == 0) continue; // linearly dependent -> cannot be in optimal rank-R decomp
            basis[depth] = reduced;
            chosen_idx[depth] = i;
            chosen_E[depth] = all[i].mask;
            self(self, i + 1, depth + 1);
        }
    };

    dfs(dfs, 0, 0);
    return results;
}

// Find exact F_2 rank of a 3x3x3 tensor (searches R = 1, 2, 3, 4, 5, 6)
// and return ALL optimal decompositions at R = rank_{F_2}(T).
std::pair<int, std::vector<DecompF2>> find_optimal_f2(const Tensor3& T) {
    for (int R = 1; R <= 6; ++R) {
        auto decs = enumerate_f2_decomps(T, R);
        if (!decs.empty()) return {R, std::move(decs)};
    }
    throw std::runtime_error("3x3x3 tensor had F_2 rank > 6?!");
}

struct LiftAnalysis {
    bool lifts_mod4 = false;
    bool lifts_mod8 = false;
    int coker_dim = 0;
    int ker_dim = 0;
    int gauge_quot_dim = 0;
    DecompMod mod4_witness;
    DecompMod mod8_witness;
    uint32_t dual_cert_mask = 0; // 27-bit cokernel functional psi with psi^T J = 0, psi^T Delta = 1
};

// Analyze mod-4 and (optionally) mod-8 liftability of a single F_2 decomposition D
// for target tensor T (given mod 8).
LiftAnalysis analyze_lift(const Tensor3& T_mod8, const DecompF2& D, bool check_mod8) {
    LiftAnalysis out;
    const int R = D.R;
    const int nvars = 9 * R; // 3R for du, 3R for dv, 3R for dw (<= 54 for R <= 6)
    assert(nvars <= 60);

    // Build J: 27 rows, each row is uint64_t of nvars bits; plus rhs Delta (27-bit mask)
    // Var index:
    //   du[r][i] -> 0*3*R + 3*r + i
    //   dv[r][j] -> 1*3*R + 3*r + j
    //   dw[r][k] -> 2*3*R + 3*r + k
    std::array<uint64_t, 27> J{};
    uint32_t delta = 0;

    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            for (int k = 0; k < 3; ++k) {
                int row_id = 9 * i + 3 * j + k;
                int base_sum = 0;
                uint64_t row_mask = 0;
                for (int r = 0; r < R; ++r) {
                    int ui = (D.u[r] >> i) & 1;
                    int vj = (D.v[r] >> j) & 1;
                    int wk = (D.w[r] >> k) & 1;
                    base_sum += ui * vj * wk;
                    if (vj & wk) row_mask |= (1ULL << (3 * r + i));
                    if (ui & wk) row_mask |= (1ULL << (3 * R + 3 * r + j));
                    if (ui & vj) row_mask |= (1ULL << (6 * R + 3 * r + k));
                }
                int diff = T_mod8[i][j][k] - base_sum;
                assert((diff & 1) == 0);
                int dbit = ((diff >> 1) & 1);
                if (dbit) delta |= (1u << row_id);
                J[row_id] = row_mask;
            }
        }
    }

    // Track row operations with a 27x27 identity matrix M so M * J_orig = RREF(J).
    std::array<uint64_t, 27> A = J;
    std::array<uint32_t, 27> M{};
    for (int r = 0; r < 27; ++r) M[r] = (1u << r);

    std::vector<int> piv_col_for_row(27, -1);
    std::vector<int> piv_row_for_col(nvars, -1);
    int rank = 0;
    for (int col = 0; col < nvars && rank < 27; ++col) {
        int found = -1;
        for (int r = rank; r < 27; ++r) {
            if ((A[r] >> col) & 1ULL) {
                found = r;
                break;
            }
        }
        if (found < 0) continue;
        std::swap(A[rank], A[found]);
        std::swap(M[rank], M[found]);
        for (int r = 0; r < 27; ++r) {
            if (r != rank && ((A[r] >> col) & 1ULL)) {
                A[r] ^= A[rank];
                M[r] ^= M[rank];
            }
        }
        piv_col_for_row[rank] = col;
        piv_row_for_col[col] = rank;
        ++rank;
    }

    out.coker_dim = 27 - rank;
    out.ker_dim = nvars - rank;

    // Extract cokernel basis (rows rank..26 of M) and test M[r] . delta
    std::vector<uint32_t> coker_basis;
    for (int r = rank; r < 27; ++r) {
        uint32_t psi = M[r];
        // Assert psi^T * J == 0 independently against original J!
        uint64_t check_zero = 0;
        for (int b = 0; b < 27; ++b) {
            if ((psi >> b) & 1u) check_zero ^= J[b];
        }
        assert(check_zero == 0ULL);
        coker_basis.push_back(psi);
        int dot = __builtin_popcount(psi & delta) & 1;
        if (dot != 0 && out.dual_cert_mask == 0) {
            out.dual_cert_mask = psi;
        }
    }

    if (out.dual_cert_mask != 0) {
        // Provably NO mod-4 lift! Re-assert dual certificate independently.
        uint64_t check_j = 0;
        for (int b = 0; b < 27; ++b) {
            if ((out.dual_cert_mask >> b) & 1u) check_j ^= J[b];
        }
        assert(check_j == 0ULL);
        assert((__builtin_popcount(out.dual_cert_mask & delta) & 1) == 1);
        out.lifts_mod4 = false;
        out.lifts_mod8 = false;
        return out;
    }

    // Construct particular solution x0 (with all free variables = 0)
    uint64_t x0 = 0;
    for (int r = 0; r < rank; ++r) {
        int rhs_bit = __builtin_popcount(M[r] & delta) & 1;
        if (rhs_bit) x0 |= (1ULL << piv_col_for_row[r]);
    }

    // Build concrete mod-4 lift and independently assert it!
    auto build_mod4 = [&](uint64_t x) -> DecompMod {
        DecompMod dm;
        dm.R = R;
        dm.u.resize(R);
        dm.v.resize(R);
        dm.w.resize(R);
        for (int r = 0; r < R; ++r) {
            for (int i = 0; i < 3; ++i) {
                dm.u[r][i] = (((D.u[r] >> i) & 1) + 2 * static_cast<int>((x >> (3 * r + i)) & 1ULL)) & 3;
                dm.v[r][i] = (((D.v[r] >> i) & 1) + 2 * static_cast<int>((x >> (3 * R + 3 * r + i)) & 1ULL)) & 3;
                dm.w[r][i] = (((D.w[r] >> i) & 1) + 2 * static_cast<int>((x >> (6 * R + 3 * r + i)) & 1ULL)) & 3;
            }
        }
        return dm;
    };

    out.mod4_witness = build_mod4(x0);
    assert(verify_decomp_mod(T_mod8, out.mod4_witness, 4));
    out.lifts_mod4 = true;

    if (!check_mod8) return out;

    // Exact mod-8 lift check via quotienting ker(J) by the exact 2R-dim mod-8 gauge subspace G:
    //   g_{r,1} = (u_r, v_r, 0),  g_{r,2} = (u_r, 0, w_r)
    std::vector<uint64_t> ker_basis;
    for (int col = 0; col < nvars; ++col) {
        if (piv_row_for_col[col] != -1) continue;
        uint64_t v = (1ULL << col);
        for (int r = 0; r < rank; ++r) {
            if ((A[r] >> col) & 1ULL) {
                v |= (1ULL << piv_col_for_row[r]);
            }
        }
        // Assert J * v == 0
        for (int row = 0; row < 27; ++row) {
            assert((__builtin_popcountll(J[row] & v) & 1) == 0);
        }
        ker_basis.push_back(v);
    }
    assert(static_cast<int>(ker_basis.size()) == out.ker_dim);

    // Build Gaussian basis of gauge subspace G and verify G subset ker(J)
    std::vector<uint64_t> gauge_basis;
    auto add_to_basis = [](std::vector<uint64_t>& b, uint64_t x) -> bool {
        for (uint64_t bv : b) {
            int hb = 63 - __builtin_clzll(bv);
            if ((x >> hb) & 1ULL) x ^= bv;
        }
        if (x == 0) return false;
        b.push_back(x);
        return true;
    };
    for (int r = 0; r < R; ++r) {
        uint64_t g1 = 0, g2 = 0;
        for (int i = 0; i < 3; ++i) {
            if ((D.u[r] >> i) & 1) {
                g1 |= (1ULL << (3 * r + i));
                g2 |= (1ULL << (3 * r + i));
            }
            if ((D.v[r] >> i) & 1) g1 |= (1ULL << (3 * R + 3 * r + i));
            if ((D.w[r] >> i) & 1) g2 |= (1ULL << (6 * R + 3 * r + i));
        }
        // Verify g1, g2 in ker(J)
        for (int row = 0; row < 27; ++row) {
            assert((__builtin_popcountll(J[row] & g1) & 1) == 0);
            assert((__builtin_popcountll(J[row] & g2) & 1) == 0);
        }
        bool added1 = add_to_basis(gauge_basis, g1);
        bool added2 = add_to_basis(gauge_basis, g2);
        assert(added1 && added2);
    }

    // Extract complement basis of ker(J) / G
    std::vector<uint64_t> quot_basis;
    std::vector<uint64_t> combined_basis = gauge_basis;
    for (uint64_t kv : ker_basis) {
        if (add_to_basis(combined_basis, kv)) {
            quot_basis.push_back(kv);
        }
    }
    out.gauge_quot_dim = static_cast<int>(quot_basis.size());
    assert(out.gauge_quot_dim == out.ker_dim - 2 * R);

    // Search all 2^{gauge_quot_dim} coset representatives x = x0 ^ sum_{t} bit_t * quot_basis[t].
    // For each x, compute the mod-8 residual Q(x) = ((T_mod8 - sum (u+2du)(v+2dv)(w+2dw)) / 4) mod 2.
    // A mod-8 lift exists iff Q(x) in im(J) iff psi . Q(x) == 0 for all psi in coker_basis!
    assert(out.gauge_quot_dim <= 20); // sanity bound for brute force
    const uint64_t total_states = 1ULL << out.gauge_quot_dim;

    for (uint64_t mask = 0; mask < total_states; ++mask) {
        uint64_t x = x0;
        for (int t = 0; t < out.gauge_quot_dim; ++t) {
            if ((mask >> t) & 1ULL) x ^= quot_basis[t];
        }

        // Compute Q(x) as 27-bit vector
        uint32_t qmask = 0;
        // Pre-unpack u4, v4, w4 for speed
        int u4[6][3], v4[6][3], w4[6][3];
        for (int r = 0; r < R; ++r) {
            for (int i = 0; i < 3; ++i) {
                u4[r][i] = ((D.u[r] >> i) & 1) + 2 * static_cast<int>((x >> (3 * r + i)) & 1ULL);
                v4[r][i] = ((D.v[r] >> i) & 1) + 2 * static_cast<int>((x >> (3 * R + 3 * r + i)) & 1ULL);
                w4[r][i] = ((D.w[r] >> i) & 1) + 2 * static_cast<int>((x >> (6 * R + 3 * r + i)) & 1ULL);
            }
        }
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                for (int k = 0; k < 3; ++k) {
                    int s = 0;
                    for (int r = 0; r < R; ++r) s += u4[r][i] * v4[r][j] * w4[r][k];
                    int diff = T_mod8[i][j][k] - s;
                    assert((diff & 3) == 0);
                    if ((diff >> 2) & 1) qmask |= (1u << (9 * i + 3 * j + k));
                }
            }
        }

        bool ok = true;
        for (uint32_t psi : coker_basis) {
            if (__builtin_popcount(psi & qmask) & 1) {
                ok = false;
                break;
            }
        }
        if (ok) {
            // Solve J * eta = qmask over F_2 and explicitly verify mod 8!
            uint64_t eta = 0;
            for (int r = 0; r < rank; ++r) {
                int rhs_bit = __builtin_popcount(M[r] & qmask) & 1;
                if (rhs_bit) eta |= (1ULL << piv_col_for_row[r]);
            }
            DecompMod dm8;
            dm8.R = R;
            dm8.u.resize(R);
            dm8.v.resize(R);
            dm8.w.resize(R);
            for (int r = 0; r < R; ++r) {
                for (int i = 0; i < 3; ++i) {
                    dm8.u[r][i] = (u4[r][i] + 4 * static_cast<int>((eta >> (3 * r + i)) & 1ULL)) & 7;
                    dm8.v[r][i] = (v4[r][i] + 4 * static_cast<int>((eta >> (3 * R + 3 * r + i)) & 1ULL)) & 7;
                    dm8.w[r][i] = (w4[r][i] + 4 * static_cast<int>((eta >> (6 * R + 3 * r + i)) & 1ULL)) & 7;
                }
            }
            assert(verify_decomp_mod(T_mod8, dm8, 8));
            out.mod8_witness = std::move(dm8);
            out.lifts_mod8 = true;
            return out;
        }
    }

    out.lifts_mod8 = false;
    return out;
}

struct Summary {
    int rank_f2 = 0;
    int num_f2_decomps = 0;
    int num_mod4_lifts = 0;
    int num_mod8_lifts = 0;
};

Summary check_tensor_full(const Tensor3& T_mod8, bool check_mod8, bool verbose) {
    assert(is_associative(T_mod8, 8));
    auto [rf2, decs] = find_optimal_f2(T_mod8);
    Summary sum;
    sum.rank_f2 = rf2;
    sum.num_f2_decomps = static_cast<int>(decs.size());
    for (const auto& d : decs) {
        auto la = analyze_lift(T_mod8, d, check_mod8);
        if (la.lifts_mod4) ++sum.num_mod4_lifts;
        if (la.lifts_mod8) ++sum.num_mod8_lifts;
    }
    if (verbose) {
        std::cout << "rank_F2=" << sum.rank_f2
                  << " optimal_F2_decomps=" << sum.num_f2_decomps
                  << " mod4_lifts=" << sum.num_mod4_lifts << "/" << sum.num_f2_decomps;
        if (check_mod8) {
            std::cout << " mod8_lifts=" << sum.num_mod8_lifts << "/" << sum.num_f2_decomps;
        }
        std::cout << "\n";
    }
    return sum;
}

void run_self_test() {
    auto t0 = std::chrono::steady_clock::now();

    // 1. Check all 8 pure cubics y^3 - m mod 8
    for (int m = 0; m < 8; ++m) {
        Tensor3 T = make_monic_cubic(-m, 0, 0, 8);
        Summary s = check_tensor_full(T, /*check_mod8=*/true, /*verbose=*/false);
        if (m % 2 == 1) {
            assert(s.rank_f2 == 4);
            assert(s.num_mod4_lifts > 0);
            assert(s.num_mod8_lifts > 0);
        } else if (m % 4 == 2) {
            assert(s.rank_f2 == 5);
            assert(s.num_f2_decomps == 40);
            assert(s.num_mod4_lifts == 0);
            assert(s.num_mod8_lifts == 0);
        } else {
            assert(s.rank_f2 == 5);
            assert(s.num_f2_decomps == 40);
            assert(s.num_mod4_lifts == 40);
            assert(s.num_mod8_lifts > 0);
        }
        std::cout << "  pure y^3 - " << m << " (mod 8): rank_F2=" << s.rank_f2
                  << ", F2_decomps=" << s.num_f2_decomps
                  << ", mod4_lifts=" << s.num_mod4_lifts
                  << ", mod8_lifts=" << s.num_mod8_lifts << "\n";
    }

    // 2. Check all 8 monic lifts of y^3 mod 4: y^3 + 2(a y^2 + b y + c) mod 4
    for (int a = 0; a < 2; ++a) {
        for (int b = 0; b < 2; ++b) {
            for (int c = 0; c < 2; ++c) {
                Tensor3 T = make_monic_cubic(2 * c, 2 * b, 2 * a, 8);
                Summary s = check_tensor_full(T, /*check_mod8=*/false, /*verbose=*/false);
                assert(s.rank_f2 == 5 && s.num_f2_decomps == 40);
                if (c == 1) {
                    // 2-Eisenstein: MUST have 0/40 mod-4 lifts
                    assert(s.num_mod4_lifts == 0);
                } else {
                    // non-Eisenstein: ALL 40/40 lift mod 4
                    assert(s.num_mod4_lifts == 40);
                }
            }
        }
    }

    // 3. Mutation test: verify corrupted mod-4 and mod-8 lifts fail verification
    {
        Tensor3 T0 = make_monic_cubic(0, 0, 0, 8);
        auto [rf2, decs] = find_optimal_f2(T0);
        assert(rf2 == 5 && !decs.empty());
        auto la = analyze_lift(T0, decs[0], true);
        assert(la.lifts_mod4 && la.lifts_mod8);
        DecompMod bad4 = la.mod4_witness;
        bad4.u[0][0] = (bad4.u[0][0] + 1) & 3;
        assert(!verify_decomp_mod(T0, bad4, 4));
        DecompMod bad8 = la.mod8_witness;
        bad8.w[0][0] = (bad8.w[0][0] + 4) & 7;
        assert(!verify_decomp_mod(T0, bad8, 8));
        // Also check mod-4 lift of y^3 does NOT satisfy y^3 - 2 mod 4
        Tensor3 T2 = make_monic_cubic(-2, 0, 0, 8);
        assert(!verify_decomp_mod(T2, la.mod4_witness, 4));
    }

    // 4. Test Delone-Faddeev non-monogenic ring: Dedekind's cubic field x^3 - x^2 - 2x - 8 = 0
    // Wait: let's check a split binary cubic form mod 2, e.g., (a,b,c,d) = (0, 1, 1, 0) -> x*y*(x+y)
    // which corresponds to Z x Z x Z / F_2 x F_2 x F_2 (rank 3!)
    {
        Tensor3 T_split = make_delone_faddeev(0, 1, 1, 0, 8);
        Summary s = check_tensor_full(T_split, /*check_mod8=*/true, /*verbose=*/false);
        assert(s.rank_f2 == 3 && s.num_mod4_lifts > 0 && s.num_mod8_lifts > 0);
        std::cout << "  Delone-Faddeev (0,1,1,0) [split F_2^3]: rank_F2=" << s.rank_f2
                  << ", F2_decomps=" << s.num_f2_decomps
                  << ", mod4_lifts=" << s.num_mod4_lifts
                  << ", mod8_lifts=" << s.num_mod8_lifts << "\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "[PASS] deg3_df_mod4_mod8 self-test passed (all assertions & mutation tests) in "
              << secs << "s\n";
}

void run_all_df256() {
    auto t0 = std::chrono::steady_clock::now();
    // 1. Cache optimal F_2 decompositions (for R <= 5) across all 16 mod-2 binary cubic forms!
    std::array<int, 16> rf2_cache{};
    std::array<std::vector<DecompF2>, 16> decs_cache;
    int f2_hist[7] = {0};
    for (int mask = 0; mask < 16; ++mask) {
        int a2 = (mask >> 0) & 1, b2 = (mask >> 1) & 1, c2 = (mask >> 2) & 1, d2 = (mask >> 3) & 1;
        Tensor3 T2 = make_delone_faddeev(a2, b2, c2, d2, 8);
        assert(is_associative(T2, 8));
        int rf2 = 6;
        std::vector<DecompF2> decs;
        for (int R = 1; R <= 5; ++R) {
            auto d_try = enumerate_f2_decomps(T2, R);
            if (!d_try.empty()) {
                rf2 = R;
                decs = std::move(d_try);
                break;
            }
        }
        rf2_cache[mask] = rf2;
        decs_cache[mask] = std::move(decs);
        f2_hist[rf2]++;
    }
    assert(f2_hist[3] == 1 && f2_hist[4] == 9 && f2_hist[5] == 4 && f2_hist[6] == 2);

    // 2. Exhaustively verify ALL 256 Delone-Faddeev forms (a, b, c, d) in (Z/4Z)^4
    //    for exact mod-4 rank AND mod-8 liftability (mod-4 stabilization)!
    int mod4_hist[7] = {0};
    int eisen_zero_lifts = 0;
    int mod8_verified_all = 0;
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            for (int c = 0; c < 4; ++c)
                for (int d = 0; d < 4; ++d) {
                    int mask = (a & 1) | ((b & 1) << 1) | ((c & 1) << 2) | ((d & 1) << 3);
                    int rf2 = rf2_cache[mask];
                    if (rf2 == 6) {
                        mod4_hist[6]++;
                        continue;
                    }
                    Tensor3 T = make_delone_faddeev(a, b, c, d, 8);
                    assert(is_associative(T, 8));
                    bool is_2eis = (((a & 1) == 1 && (b & 1) == 0 && (c & 1) == 0 && (d & 1) == 0 && d == 2) ||
                                    ((a & 1) == 0 && (b & 1) == 0 && (c & 1) == 0 && (d & 1) == 1 && a == 2) ||
                                    ((a & 1) == 1 && (b & 1) == 1 && (c & 1) == 1 && (d & 1) == 1 && ((a + b + c + d) & 3) == 2));
                    int n_m4 = 0;
                    bool found_m8 = false;
                    for (const auto& dec : decs_cache[mask]) {
                        auto la = analyze_lift(T, dec, /*check_mod8=*/!found_m8);
                        if (la.lifts_mod4) {
                            ++n_m4;
                            if (la.lifts_mod8) {
                                found_m8 = true;
                                if (!is_2eis) break; // constructive verified mod-4 & mod-8 witness found!
                            }
                        }
                    }
                    if (is_2eis) {
                        assert(rf2 == 5 && decs_cache[mask].size() == 40);
                        assert(n_m4 == 0);
                        ++eisen_zero_lifts;
                        mod4_hist[6]++;
                    } else {
                        assert(n_m4 > 0 && found_m8);
                        ++mod8_verified_all;
                        mod4_hist[rf2]++;
                    }
                }
    assert(mod4_hist[3] == 16 && mod4_hist[4] == 144 && mod4_hist[5] == 40 && mod4_hist[6] == 56);
    assert(eisen_zero_lifts == 24 && mod8_verified_all == 200);
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "[PASS] deg3_df_mod4_mod8 --all-df256 verified all 256 Delone-Faddeev forms in "
              << secs << "s:\n"
              << "  R_{Z/4Z} histogram: rank3=" << mod4_hist[3]
              << ", rank4=" << mod4_hist[4]
              << ", rank5=" << mod4_hist[5]
              << ", rank6=" << mod4_hist[6]
              << " (32 irred mod 2 + 24 2-Eisenstein Farkas-certified 0/40 lifts)\n"
              << "  Mod-8 stabilization: " << mod8_verified_all << "/200 mod-4-liftable forms verified mod 8.\n";
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: deg3_df_mod4_mod8 --self-test | --all-df256 | --pure m | --monic c0 c1 c2 | --df a b c d | --tensor 27_ints\n";
        return 2;
    }
    std::string mode = argv[1];
    if (mode == "--self-test") {
        run_self_test();
        return 0;
    }
    if (mode == "--all-df256") {
        run_self_test();
        run_all_df256();
        return 0;
    }
    bool check_mod8 = true;
    Tensor3 T{};
    if (mode == "--pure" && argc >= 3) {
        int m = std::atoi(argv[2]);
        T = make_monic_cubic(-m, 0, 0, 8);
    } else if (mode == "--monic" && argc >= 5) {
        T = make_monic_cubic(std::atoi(argv[2]), std::atoi(argv[3]), std::atoi(argv[4]), 8);
    } else if (mode == "--df" && argc >= 6) {
        T = make_delone_faddeev(std::atoi(argv[2]), std::atoi(argv[3]), std::atoi(argv[4]), std::atoi(argv[5]), 8);
    } else if (mode == "--tensor" && argc >= 29) {
        int p = 2;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k < 3; ++k)
                    T[i][j][k] = mod_pos(std::atoi(argv[p++]), 8);
    } else {
        std::cerr << "Invalid arguments.\n";
        return 2;
    }
    check_tensor_full(T, check_mod8, /*verbose=*/true);
    return 0;
}
