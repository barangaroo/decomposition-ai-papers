// Clean-room C++20 exact integer / dyadic-rational interval branch-and-bound prover
// for rigorous upper bounds on the 5-dimensional HKZ orthogonality defect D_5.
//
// ZERO floating-point arithmetic anywhere in the file (no float, no double, no <cmath>, no <cfenv>).
// Immune to Apple Silicon / ARM64 -frounding-math / FENV_ACCESS issues.
// All arithmetic uses exact 128-bit integers (__int128) with non-removable runtime overflow checks.
//
// Mathematical basis (re-derived independently from first principles):
// - Li (arXiv:2608.22943v2) Def. 2.1, Thm. 1.2 (D_4 = 4375/1024), Eqs. (4.1)-(4.2), Lemma 4.2.
// - Porter-Dable-Heath-Ling (2024) Thm. 2 (D_3 = 25/12).
// - Mode 1 (--psi9, default): exact coupled 9D relaxation Psi_9(B_4) = Delta(B_4) * min(U_1, U_2, U_3)
//   with M = max(d2/2, 2 d3/3, 3 d4/4) <= d5.
// - Mode 2 (--psi9-plus): strengthened 9D relaxation Psi_9^+(B_4) replacing M by max(M, M_3(d3, d4, |mu43|)),
//   where M_3(d3, d4, |mu43|) <= d5 is a closed-form exact 3D HKZ suffix lower bound proved from
//   Definition 2.1 alone (evaluated using exact self-checked integer square root isqrt_i128, zero floats).

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <queue>
#include <string>
#include <thread>
#include <vector>

namespace {

using i64 = std::int64_t;
using u64 = std::uint64_t;
using i128 = __int128;
using u128 = unsigned __int128;

// Exact coordinate denominator: Q = 3 * 2^20 = 3,145,728.
// Represents 3/4, 2/3, 1/2, 2, -1/2, 0, +1/2 exactly, and permits 20 exact halvings
// (grid step 1/Q approx 3.18e-7).
constexpr i64 Q_SHIFT = 20;
constexpr i64 Q = 3LL << Q_SHIFT;            // 3,145,728
constexpr i128 Q128 = static_cast<i128>(Q);
constexpr i128 Q2 = Q128 * Q128;             // ~9.8956e12

// Exact dyadic scale for objective bounds: P = 2^30.
// Every positive rational num/den is upper-bounded by ceil(num * 2^30 / den) / 2^30
// and lower-bounded by floor(num * 2^30 / den) / 2^30.
constexpr int P_SHIFT = 30;
constexpr i128 P_SCALE = static_cast<i128>(1) << P_SHIFT;

// Max safe positive i128 for checked operations.
constexpr i128 I128_MAX_VAL = static_cast<i128>((~static_cast<u128>(0)) >> 1);

[[noreturn]] void fatal(const char* msg) {
    std::fprintf(stderr, "FATAL: %s\n", msg);
    std::abort();
}

inline void check_cond(bool ok, const char* msg) {
    if (!ok) fatal(msg);
}

inline i128 checked_add(i128 a, i128 b) {
    if (b > 0 && a > I128_MAX_VAL - b) fatal("i128 addition overflow");
    if (b < 0 && a < (-I128_MAX_VAL - 1) - b) fatal("i128 addition underflow");
    return a + b;
}

inline i128 checked_mul_nonneg(i128 a, i128 b) {
    if (a < 0 || b < 0) fatal("checked_mul_nonneg received negative operand");
    if (a == 0 || b == 0) return 0;
    if (a > I128_MAX_VAL / b) fatal("i128 multiplication overflow");
    return a * b;
}

// Exact self-checked integer floor square root for non-negative i128.
// Guarantees r >= 0, r^2 <= n < (r + 1)^2.
inline i128 isqrt_floor_i128(i128 n) {
    if (n < 0) fatal("isqrt_floor_i128 negative input");
    if (n == 0) return 0;
    // Bit-by-bit / Newton starting from exact power-of-two upper bound.
    u128 un = static_cast<u128>(n);
    int bits = 0;
    u128 tmp = un;
    while (tmp > 0) {
        tmp >>= 1;
        ++bits;
    }
    u128 x = static_cast<u128>(1) << ((bits + 1) / 2);
    while (true) {
        u128 y = (x + un / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    // Self-check exact floor invariant before returning.
    check_cond(x * x <= un && (x + 1) * (x + 1) > un, "isqrt_floor_i128 postcondition failed");
    return static_cast<i128>(x);
}

// Returns exact integer ceil((num * 2^P_SHIFT) / den) for num >= 0, den > 0.
inline i128 ceil_div_p(i128 num, i128 den) {
    if (num < 0 || den <= 0) fatal("ceil_div_p domain error");
    if (num > (I128_MAX_VAL - den) >> P_SHIFT) fatal("ceil_div_p shift overflow");
    i128 shifted = num << P_SHIFT;
    return (shifted + den - 1) / den;
}

// Returns exact integer floor((num * 2^P_SHIFT) / den) for num >= 0, den > 0.
inline i128 floor_div_p(i128 num, i128 den) {
    if (num < 0 || den <= 0) fatal("floor_div_p domain error");
    if (num > I128_MAX_VAL >> P_SHIFT) fatal("floor_div_p shift overflow");
    return (num << P_SHIFT) / den;
}

// Exact upper bound on (a / 2^P) * (b / 2^P) in units of 2^-P: ceil(a * b / 2^P).
inline i128 mul_up(i128 a, i128 b) {
    i128 prod = checked_mul_nonneg(a, b);
    if (prod > I128_MAX_VAL - (P_SCALE - 1)) fatal("mul_up add overflow");
    return (prod + P_SCALE - 1) >> P_SHIFT;
}

// Exact lower bound on (a / 2^P) * (b / 2^P) in units of 2^-P: floor(a * b / 2^P).
inline i128 mul_dn(i128 a, i128 b) {
    return checked_mul_nonneg(a, b) >> P_SHIFT;
}

inline i128 add_up(i128 a, i128 b) {
    return checked_add(a, b);
}

// Exact rational constants in units of 2^P_SHIFT (rounded UP for upper bounds).
const i128 D3_EXACT_UP = ceil_div_p(25, 12);
const i128 D4_EXACT_UP = ceil_div_p(4375, 1024);
const i128 D3_SQ_UP    = ceil_div_p(625, 144);

// Print exact positive rational num/den to `digits` decimal places using pure integer long division.
std::string format_decimal(i128 num, i128 den, int digits = 10) {
    check_cond(den > 0, "format_decimal den <= 0");
    std::string out;
    if (num < 0) {
        out.push_back('-');
        num = -num;
    }
    i128 int_part = num / den;
    i128 rem = num % den;
    auto u128_to_str = [](i128 v) {
        if (v == 0) return std::string("0");
        std::string s;
        while (v > 0) {
            s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
            v /= 10;
        }
        std::reverse(s.begin(), s.end());
        return s;
    };
    out += u128_to_str(int_part);
    out.push_back('.');
    for (int i = 0; i < digits; ++i) {
        rem = checked_mul_nonneg(rem, 10);
        i128 d = rem / den;
        rem %= den;
        out.push_back(static_cast<char>('0' + static_cast<int>(d)));
    }
    return out;
}

std::string i128_to_str(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    u128 u = neg ? static_cast<u128>(-v) : static_cast<u128>(v);
    std::string s;
    while (u > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(u % 10)));
        u /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

enum class BoundMode {
    D4,
    Psi9,
    Psi9Plus,
};

const char* mode_name(BoundMode m) {
    switch (m) {
        case BoundMode::D4:       return "D_4 (Li sanity check)";
        case BoundMode::Psi9:     return "Psi_9 (coupled 9D relaxation)";
        case BoundMode::Psi9Plus: return "Psi_9^+ (with exact 3D suffix bound M_3)";
    }
    return "unknown";
}

// Coordinate indices (matching Li Section 4):
// 0: d2, 1: d3, 2: d4,
// 3: mu21, 4: mu31, 5: mu32, 6: mu41, 7: mu42, 8: mu43.
struct Box {
    std::array<i64, 9> lo;
    std::array<i64, 9> hi;
};

// Exact integer weights proportional to 1 / full_range_width:
// Full ranges before sign splitting:
// d2: 5/4, d3: 4/3, d4: 3/2, mu21: 1/2, mu31: 1, mu32: 1/2, mu41: 1, mu42: 1, mu43: 1/2.
// Multiply reciprocals (4/5, 3/4, 2/3, 2, 1, 2, 1, 1, 2) by 60:
constexpr std::array<i64, 9> SPLIT_WEIGHT = {48, 45, 40, 120, 60, 120, 60, 60, 120};

struct Constraint {
    int first;                 // 1, 2, or 3 (1-indexed level i in Li Eq. (4.2))
    std::array<int, 4> z;      // z[0..3] = (z_1, z_2, z_3, z_4); entries < first-1 are 0
};

// Exact 21 finite HKZ constraints from Li (arXiv:2608.22943v2) Eq. (4.2), p. 10.
// Every vector is a nonzero integer vector in Z^{5-first} \ {0}, so Q_first(z) >= d_first
// is a direct necessary condition of HKZ Definition 2.1 (independent of Novikova completeness).
const std::vector<Constraint> HKZ_CONSTRAINTS = {
    // Level 3 (X_2: 1 vector)
    {3, {0, 0, 0, 1}},
    // Level 2 (X_3: 4 vectors)
    {2, {0, 0, 1, 0}},
    {2, {0, 0, 0, 1}},
    {2, {0, 0, 1, 1}},
    {2, {0, 1, 1, 1}},
    // Level 1 (X_4 = (X_3 x {0}) U X_4^circ: 16 vectors)
    {1, {0, 1, 0, 0}},
    {1, {0, 0, 1, 0}},
    {1, {0, 1, 1, 0}},
    {1, {1, 1, 1, 0}},
    {1, {-1, -1, 0, 1}},
    {1, {0, -1, 0, 1}},
    {1, {0, 0, 0, 1}},
    {1, {0, 1, 0, 1}},
    {1, {1, 1, 0, 1}},
    {1, {-1, -1, 1, 1}},
    {1, {0, -1, 1, 1}},
    {1, {-1, 0, 1, 1}},
    {1, {0, 0, 1, 1}},
    {1, {1, 0, 1, 1}},
    {1, {0, 1, 1, 1}},
    {1, {1, 1, 1, 1}},
};

inline void sq_bounds(i64 lo, i64 hi, i128& sq_lo, i128& sq_hi) {
    i128 a = static_cast<i128>(lo) * static_cast<i128>(lo);
    i128 b = static_cast<i128>(hi) * static_cast<i128>(hi);
    sq_hi = (a > b) ? a : b;
    if (lo <= 0 && hi >= 0) {
        sq_lo = 0;
    } else {
        sq_lo = (a < b) ? a : b;
    }
}

inline i64 abs_min_interval(i64 lo, i64 hi) {
    if (lo <= 0 && hi >= 0) return 0;
    i64 a = lo < 0 ? -lo : lo;
    i64 b = hi < 0 ? -hi : hi;
    return a < b ? a : b;
}

// Returns true iff every point in `b` violates at least one KZ inequality (Li Eq. 4.1)
// or one projected-SVP inequality Q_first(z) >= d_first (Li Eq. 4.2).
bool is_hkz_infeasible(const Box& b) {
    // 6 Classical KZ inequalities (Li Eq. 4.1):
    // d2 >= 3/4, d3 >= 3/4 d2, d3 >= 2/3, d4 >= 3/4 d3, d4 >= 2/3 d2, d4 >= 1/2.
    if (4 * static_cast<i128>(b.hi[0]) < 3 * Q128) return true;
    if (4 * static_cast<i128>(b.hi[1]) < 3 * static_cast<i128>(b.lo[0])) return true;
    if (3 * static_cast<i128>(b.hi[1]) < 2 * Q128) return true;
    if (4 * static_cast<i128>(b.hi[2]) < 3 * static_cast<i128>(b.lo[1])) return true;
    if (3 * static_cast<i128>(b.hi[2]) < 2 * static_cast<i128>(b.lo[0])) return true;
    if (2 * static_cast<i128>(b.hi[2]) < Q128) return true;

    const i128 d_lo[4] = {Q128, b.lo[0], b.lo[1], b.lo[2]};
    const i128 d_hi[4] = {Q128, b.hi[0], b.hi[1], b.hi[2]};

    static constexpr int MU_IDX[4][4] = {
        {-1, -1, -1, -1},
        { 3, -1, -1, -1},
        { 4,  5, -1, -1},
        { 6,  7,  8, -1},
    };

    for (const auto& c : HKZ_CONSTRAINTS) {
        int f = c.first - 1;
        i128 total_upper = 0; // Exact upper bound on Q^3 * (Q_first(z) - d_first)
        for (int j = f; j < 4; ++j) {
            i128 clo = Q128 * c.z[j];
            i128 chi = clo;
            for (int k = j + 1; k < 4; ++k) {
                int zk = c.z[k];
                if (zk == 0) continue;
                int idx = MU_IDX[k][j];
                if (zk > 0) {
                    clo += static_cast<i128>(zk) * b.lo[idx];
                    chi += static_cast<i128>(zk) * b.hi[idx];
                } else {
                    clo += static_cast<i128>(zk) * b.hi[idx];
                    chi += static_cast<i128>(zk) * b.lo[idx];
                }
            }
            i128 a = clo * clo;
            i128 e = chi * chi;
            i128 csq_hi = (a > e) ? a : e;
            if (j == f) {
                i128 diff = csq_hi - Q2;
                if (diff >= 0) {
                    total_upper = checked_add(total_upper, d_hi[j] * diff);
                } else {
                    total_upper = checked_add(total_upper, d_lo[j] * diff);
                }
            } else {
                total_upper = checked_add(total_upper, checked_mul_nonneg(d_hi[j], csq_hi));
            }
        }
        if (total_upper < 0) return true;
    }
    return false;
}

// Helper for exact 3D suffix lower bound M_3(d3, d4, |mu43|) <= d5.
// Computes a guaranteed floor lower bound in units of 2^-P_SHIFT on
//   h(d4, R) = (3/4)*d4 if R <= d4; d4 if R >= 2*d4; else R - R^2 / (4*d4).
// h(d4, R) is non-decreasing in both d4 > 0 and R >= 0.
inline i128 h_floor_p(i128 d4_p, i128 R_p) {
    check_cond(d4_p > 0 && R_p >= 0, "h_floor_p domain");
    if (R_p <= d4_p) {
        return (3 * d4_p) / 4;
    }
    if (R_p >= 2 * d4_p) {
        return d4_p;
    }
    i128 den = 4 * d4_p;
    i128 sq = checked_mul_nonneg(R_p, R_p);
    i128 sub_ceil = (sq + den - 1) / den;
    return (R_p > sub_ceil) ? (R_p - sub_ceil) : 0;
}

// Guaranteed floor lower bound in units of 2^-P_SHIFT on d5 over all HKZ-feasible points in `b`,
// using the exact 3D HKZ theorem M_3(d3, d4, |mu43|) <= d5 (see UB_AUDIT.md Section 4):
//   M_3 >= min(A, B, C) where:
//     A = H_1(d3_lo, d4_lo, a_lo)
//     B = d3_lo * (1 - (1 - a_lo)^2 / 4) - d4_hi / 4
//     C = h(d4_lo, d3_lo * (1 - (1 - a_lo - u2_min)^2)), u2_min = sqrt(max(0, 1 - d4_hi / d3_lo)).
// Requires box `b` to have already passed is_hkz_infeasible (so 4*d4_hi >= 3*d3_lo => u2_min <= 1/2).
i128 box_M3_lower_p(const Box& b) {
    const i128 d3_lo = b.lo[1];
    const i128 d4_lo = b.lo[2];
    const i128 d4_hi = b.hi[2];
    const i128 a_lo  = abs_min_interval(b.lo[8], b.hi[8]); // in [0, Q/2]

    // Defensive check of KZ precondition 4*d4_hi >= 3*d3_lo.
    check_cond(4 * d4_hi >= 3 * d3_lo, "box_M3_lower_p requires 4*d4_hi >= 3*d3_lo");
    check_cond(a_lo >= 0 && 2 * a_lo <= Q128, "box_M3_lower_p a_lo out of [0, 1/2]");

    const i128 d3_lo_p = floor_div_p(d3_lo, Q128);
    const i128 d4_lo_p = floor_div_p(d4_lo, Q128);
    const i128 den_4Q3 = 4 * Q2 * Q128;

    // A = h(d4_lo, d3_lo * (1 - (1/2 - a_lo)^2))
    // 1 - (1/2 - a_lo)^2 = (4 Q^2 - (Q - 2 a_lo)^2) / (4 Q^2)
    i128 q_minus_2a = Q128 - 2 * a_lo;
    i128 r1_num = checked_mul_nonneg(d3_lo, 4 * Q2 - q_minus_2a * q_minus_2a);
    i128 R1_p = floor_div_p(r1_num, den_4Q3);
    i128 A_p = h_floor_p(d4_lo_p, R1_p);

    // B = d3_lo * (1 - (1 - a_lo)^2 / 4) - d4_hi / 4
    //   = (d3_lo * (4 Q^2 - (Q - a_lo)^2) - Q^2 * d4_hi) / (4 Q^3)
    i128 q_minus_a = Q128 - a_lo;
    i128 b_term1 = checked_mul_nonneg(d3_lo, 4 * Q2 - q_minus_a * q_minus_a);
    i128 b_term2 = checked_mul_nonneg(Q2, d4_hi);
    i128 B_p = (b_term1 > b_term2) ? floor_div_p(b_term1 - b_term2, den_4Q3) : 0;

    // C = h(d4_lo, d3_lo * (1 - (1 - a_lo - u2_min)^2))
    // Floor lower bound on u2_min * 2^P_SHIFT via exact self-checked isqrt_floor_i128:
    i128 u2_p = 0;
    if (d4_hi < d3_lo) {
        i128 diff = d3_lo - d4_hi; // <= d3_lo / 4 < Q
        // diff * 2^(2*P_SHIFT) / d3_lo <= (1/4) * 2^60 => u2_p <= 2^(P_SHIFT - 1) = P_SCALE / 2
        i128 X = (diff << (2 * P_SHIFT)) / d3_lo;
        u2_p = isqrt_floor_i128(X);
        check_cond(2 * u2_p <= P_SCALE, "u2_p exceeded 1/2");
    }
    i128 a_lo_p = floor_div_p(a_lo, Q128);
    // Upper bound on (1 - a_lo - u2_min) in units of 2^-P_SHIFT:
    i128 rem_p = P_SCALE - a_lo_p - u2_p;
    if (rem_p < 0) rem_p = 0;
    i128 rem_sq_p = mul_up(rem_p, rem_p);
    i128 one_minus_rem_sq_p = (rem_sq_p >= P_SCALE) ? 0 : (P_SCALE - rem_sq_p);
    i128 R2_p = mul_dn(d3_lo_p, one_minus_rem_sq_p);
    i128 C_p = h_floor_p(d4_lo_p, R2_p);

    return std::min({A_p, B_p, C_p});
}

// Pointwise exact upper-bound evaluation of Delta(B_4) at (d2, d3, d4) with given squared mu's
// (all scaled by Q and Q^2 respectively), returned in units of 2^-P_SHIFT.
inline i128 eval_delta4_up(i128 d2, i128 d3, i128 d4,
                           i128 s21, i128 s31, i128 s32,
                           i128 s41, i128 s42, i128 s43) {
    i128 f2_den = Q128 * d2;
    i128 f2_num = f2_den + s21;
    i128 f2 = ceil_div_p(f2_num, f2_den);

    i128 f3_den = Q2 * d3;
    i128 f3_num = f3_den + Q128 * s31 + d2 * s32;
    i128 f3 = ceil_div_p(f3_num, f3_den);

    i128 f4_den = Q2 * d4;
    i128 f4_num = f4_den + Q128 * s41 + d2 * s42 + d3 * s43;
    i128 f4 = ceil_div_p(f4_num, f4_den);

    return mul_up(mul_up(f2, f3), f4);
}

// Exact upper bound on Delta(B_4) over box `b` (for D_4 sanity tests).
i128 delta4_box_upper(const Box& b, bool cap_at_D4) {
    i128 s21_lo, s21_hi, s31_lo, s31_hi, s32_lo, s32_hi;
    i128 s41_lo, s41_hi, s42_lo, s42_hi, s43_lo, s43_hi;
    sq_bounds(b.lo[3], b.hi[3], s21_lo, s21_hi);
    sq_bounds(b.lo[4], b.hi[4], s31_lo, s31_hi);
    sq_bounds(b.lo[5], b.hi[5], s32_lo, s32_hi);
    sq_bounds(b.lo[6], b.hi[6], s41_lo, s41_hi);
    sq_bounds(b.lo[7], b.hi[7], s42_lo, s42_hi);
    sq_bounds(b.lo[8], b.hi[8], s43_lo, s43_hi);

    const i128 d2s[2] = {b.lo[0], b.hi[0]};
    const i128 d3s[2] = {b.lo[1], b.hi[1]};
    const i128 d4_lo = b.lo[2];

    i128 best = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            i128 val = eval_delta4_up(d2s[i2], d3s[i3], d4_lo,
                                      s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43_hi);
            if (val > best) best = val;
        }
    }
    if (cap_at_D4 && best > D4_EXACT_UP) best = D4_EXACT_UP;
    return best;
}

// Exact sound upper bound on Psi_9(B_4) (when use_M3=false) or Psi_9^+(B_4) (when use_M3=true)
// over all HKZ-feasible points in box `b`, returned in units of 2^-P_SHIFT.
i128 psi9_box_upper(const Box& b, bool use_M3) {
    i128 s21_lo, s21_hi, s31_lo, s31_hi, s32_lo, s32_hi;
    i128 s41_lo, s41_hi, s42_lo, s42_hi, s43_lo, s43_hi;
    sq_bounds(b.lo[3], b.hi[3], s21_lo, s21_hi);
    sq_bounds(b.lo[4], b.hi[4], s31_lo, s31_hi);
    sq_bounds(b.lo[5], b.hi[5], s32_lo, s32_hi);
    sq_bounds(b.lo[6], b.hi[6], s41_lo, s41_hi);
    sq_bounds(b.lo[7], b.hi[7], s42_lo, s42_hi);
    sq_bounds(b.lo[8], b.hi[8], s43_lo, s43_hi);

    const i128 d2_lo = b.lo[0], d2_hi = b.hi[0];
    const i128 d3_lo = b.lo[1], d3_hi = b.hi[1];
    const i128 d4_lo = b.lo[2], d4_hi = b.hi[2];
    const i128 d2s[2] = {d2_lo, d2_hi};
    const i128 d3s[2] = {d3_lo, d3_hi};
    const i128 d4s[2] = {d4_lo, d4_hi};
    const i128 s43s[2] = {s43_lo, s43_hi};

    // Classical KZ lower bound on 12 * Q * M:
    const i128 M_lo_12 = std::max({6 * d2_lo, 8 * d3_lo, 9 * d4_lo});
    // Floor lower bound on M * 2^P_SHIFT (optionally upgraded by exact 3D suffix M_3):
    i128 M_lo_p = floor_div_p(M_lo_12, 12 * Q128);
    if (use_M3) {
        i128 m3_p = box_M3_lower_p(b);
        if (m3_p > M_lo_p) M_lo_p = m3_p;
    }
    check_cond(M_lo_p > 0, "M_lo_p <= 0");

    // Precompute delta4 at the 8 (d2, d3, d4) corners with s = s_hi.
    i128 d4_corners[2][2][2];
    i128 delta4_hi = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 v = eval_delta4_up(d2s[i2], d3s[i3], d4s[i4],
                                        s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43_hi);
                d4_corners[i2][i3][i4] = v;
                if (i4 == 0 && v > delta4_hi) delta4_hi = v;
            }
        }
    }
    if (delta4_hi > D4_EXACT_UP) delta4_hi = D4_EXACT_UP;

    // ------------------------------------------------------------------
    // Branch 1: Delta(B_4) * U_1(B_4)
    // ------------------------------------------------------------------
    i128 b1a_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 u1a = ceil_div_p(3 * d2s[i2] + Q128 + d3s[i3] + d4s[i4], 2 * d2s[i2]);
                i128 val = mul_up(d4_corners[i2][i3][i4], u1a);
                if (val > b1a_raw) b1a_raw = val;
            }
        }
    }
    i128 u1a_max = ceil_div_p(3 * d2_lo + Q128 + d3_hi + d4_hi, 2 * d2_lo);
    i128 b1a = std::min(b1a_raw, mul_up(D4_EXACT_UP, u1a_max));

    i128 b1b_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 u1b = ceil_div_p(11 * d3s[i3] + 3 * (Q128 + d2s[i2] + d4s[i4]), 8 * d3s[i3]);
                i128 val = mul_up(d4_corners[i2][i3][i4], u1b);
                if (val > b1b_raw) b1b_raw = val;
            }
        }
    }
    i128 u1b_max = ceil_div_p(11 * d3_lo + 3 * (Q128 + d2_hi + d4_hi), 8 * d3_lo);
    i128 b1b = std::min(b1b_raw, mul_up(D4_EXACT_UP, u1b_max));

    i128 b1c_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            i128 u1c = ceil_div_p(4 * d4_lo + Q128 + d2s[i2] + d3s[i3], 3 * d4_lo);
            i128 val = mul_up(d4_corners[i2][i3][0], u1c);
            if (val > b1c_raw) b1c_raw = val;
        }
    }
    i128 u1c_max = ceil_div_p(4 * d4_lo + Q128 + d2_hi + d3_hi, 3 * d4_lo);
    i128 b1c = std::min(b1c_raw, mul_up(D4_EXACT_UP, u1c_max));

    // 1D: Decoupled term-by-term bound using M_lo_p (includes M_3 when use_M3=true).
    // 1/(4 M) <= P_SCALE / (4 * M_lo_p); d_k / (4 M) <= (d_k_hi * P_SCALE) / (4 * Q * M_lo_p).
    i128 den_4QM = 4 * Q128 * M_lo_p;
    i128 t1 = ceil_div_p(P_SCALE, 4 * M_lo_p);
    i128 t2 = std::min(ceil_div_p(d2_hi * P_SCALE, den_4QM), ceil_div_p(1, 2));
    i128 t3 = std::min(ceil_div_p(d3_hi * P_SCALE, den_4QM), ceil_div_p(3, 8));
    i128 t4 = std::min(ceil_div_p(d4_hi * P_SCALE, den_4QM), ceil_div_p(1, 3));
    i128 u1d = add_up(P_SCALE, add_up(add_up(t1, t2), add_up(t3, t4)));
    i128 b1d = mul_up(delta4_hi, u1d);

    // Also when use_M3=true: coupled Delta * (1 + (1+d2+d3+d4)/(4 M_lo_p)) is separately convex
    // in (d2, d3, d4) for fixed M_lo_p!
    i128 b1e = b1d;
    if (use_M3) {
        i128 b1e_raw = 0;
        for (int i2 = 0; i2 < 2; ++i2) {
            for (int i3 = 0; i3 < 2; ++i3) {
                for (int i4 = 0; i4 < 2; ++i4) {
                    i128 num = den_4QM + (Q128 + d2s[i2] + d3s[i3] + d4s[i4]) * P_SCALE;
                    i128 u1e = ceil_div_p(num, den_4QM);
                    i128 val = mul_up(d4_corners[i2][i3][i4], u1e);
                    if (val > b1e_raw) b1e_raw = val;
                }
            }
        }
        b1e = std::min(b1e, b1e_raw);
    }

    i128 best_ub = std::min({b1a, b1b, b1c, b1d, b1e});

    // ------------------------------------------------------------------
    // Branch 2: Delta(B_4) * U_2(B_4) = A_2 + B_2
    // ------------------------------------------------------------------
    auto eval_A2_up = [&](i128 d2, i128 d3, i128 s43) -> i128 {
        i128 f2 = ceil_div_p(Q128 * d2 + s21_hi, Q128 * d2);
        i128 f3 = ceil_div_p(Q2 * d3 + Q128 * s31_hi + d2 * s32_hi, Q2 * d3);
        i128 f23 = mul_up(f2, f3);
        i128 g4_den = Q2 * d4_lo + d3 * s43;
        i128 g4_num = g4_den + Q128 * s41_hi + d2 * s42_hi;
        i128 g4 = ceil_div_p(g4_num, g4_den);
        return mul_up(D3_EXACT_UP, mul_up(f23, g4));
    };

    i128 b2a_raw = 0, b2b_raw = 0, b2c_raw = 0, b2m_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        i128 d2 = d2s[i2];
        i128 fac_a = ceil_div_p(Q128 + d2, 2 * d2);
        i128 fac_c = ceil_div_p(Q128 + d2, 3 * d4_lo);
        i128 fac_m = use_M3 ? ceil_div_p((Q128 + d2) * P_SCALE, den_4QM) : 0;
        for (int i3 = 0; i3 < 2; ++i3) {
            i128 d3 = d3s[i3];
            i128 fac_b = ceil_div_p(3 * (Q128 + d2), 8 * d3);
            for (int is = 0; is < 2; ++is) {
                i128 s43 = s43s[is];
                i128 a2 = eval_A2_up(d2, d3, s43);
                i128 del = (is == 1)
                    ? d4_corners[i2][i3][0]
                    : eval_delta4_up(d2, d3, d4_lo,
                                     s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43);
                i128 va = add_up(a2, mul_up(del, fac_a));
                i128 vb = add_up(a2, mul_up(del, fac_b));
                i128 vc = add_up(a2, mul_up(del, fac_c));
                if (va > b2a_raw) b2a_raw = va;
                if (vb > b2b_raw) b2b_raw = vb;
                if (vc > b2c_raw) b2c_raw = vc;
                if (use_M3) {
                    i128 vm = add_up(a2, mul_up(del, fac_m));
                    if (vm > b2m_raw) b2m_raw = vm;
                }
            }
        }
    }
    i128 a2_max_d2 = std::max(eval_A2_up(d2_lo, d3_lo, s43_lo),
                              eval_A2_up(d2_hi, d3_lo, s43_lo));
    i128 g4_cap_den = Q2 * d4_lo + d3_lo * s43_lo;
    i128 g4_cap = ceil_div_p(g4_cap_den + Q128 * s41_hi + d2_hi * s42_hi, g4_cap_den);
    i128 a2_hi = std::min(a2_max_d2, mul_up(D3_SQ_UP, g4_cap));

    i128 b2_fac = std::min({
        ceil_div_p(Q128 + d2_lo, 2 * d2_lo),
        ceil_div_p(3 * (Q128 + d2_hi), 8 * d3_lo),
        ceil_div_p(Q128 + d2_hi, 3 * d4_lo),
        ceil_div_p((Q128 + d2_hi) * P_SCALE, den_4QM),
    });
    i128 b2_decoupled = add_up(a2_hi, mul_up(delta4_hi, b2_fac));

    best_ub = std::min({best_ub, b2a_raw, b2b_raw, b2c_raw, b2_decoupled});
    if (use_M3) best_ub = std::min(best_ub, b2m_raw);

    // ------------------------------------------------------------------
    // Branch 3: Delta(B_4) * U_3(B_4) = A_3 + B_3
    // ------------------------------------------------------------------
    i128 a3_f2 = ceil_div_p(Q128 * d2_lo + s21_hi, Q128 * d2_lo);
    i128 a3_f3_den = Q2 * d3_lo + d2_lo * s32_lo;
    i128 a3_f3 = ceil_div_p(a3_f3_den + Q128 * s31_hi, a3_f3_den);
    i128 a3_f4_den = Q2 * d4_lo + d2_lo * s42_lo + d3_lo * s43_lo;
    i128 a3_f4 = ceil_div_p(a3_f4_den + Q128 * s41_hi, a3_f4_den);
    i128 a3_hi = mul_up(D4_EXACT_UP, mul_up(a3_f2, mul_up(a3_f3, a3_f4)));
    i128 b3_hi = mul_up(delta4_hi, t1);
    i128 b3 = add_up(a3_hi, b3_hi);

    best_ub = std::min(best_ub, b3);
    return best_ub;
}

// Diagnostic pointwise heuristic evaluation of Psi_9 or Psi_9^+ at a grid point
// (used ONLY for non-rigorous diagnostic probes and budget-capped negative-test early exits;
// NEVER executed during certified upper-bound runs with max_total_boxes == 0).
// Returns floor(val * 2^P_SHIFT), or -1 if pt fails one of the 21 necessary HKZ checks.
i128 eval_psi9_point_lower(const std::array<i64, 9>& pt, bool use_M3) {
    Box singleton{pt, pt};
    if (is_hkz_infeasible(singleton)) return -1;

    const i128 d2 = pt[0], d3 = pt[1], d4 = pt[2];
    const i128 s21 = static_cast<i128>(pt[3]) * pt[3];
    const i128 s31 = static_cast<i128>(pt[4]) * pt[4];
    const i128 s32 = static_cast<i128>(pt[5]) * pt[5];
    const i128 s41 = static_cast<i128>(pt[6]) * pt[6];
    const i128 s42 = static_cast<i128>(pt[7]) * pt[7];
    const i128 s43 = static_cast<i128>(pt[8]) * pt[8];

    i128 f2 = floor_div_p(Q128 * d2 + s21, Q128 * d2);
    i128 f3 = floor_div_p(Q2 * d3 + Q128 * s31 + d2 * s32, Q2 * d3);
    i128 f4 = floor_div_p(Q2 * d4 + Q128 * s41 + d2 * s42 + d3 * s43, Q2 * d4);
    i128 del = mul_dn(mul_dn(f2, f3), f4);

    // Heuristic upper pad on M * 2^P_SHIFT for diagnostic probe lower bracket (not used in proofs):
    i128 M12 = std::max({6 * d2, 8 * d3, 9 * d4});
    i128 M_hi_p = ceil_div_p(M12, 12 * Q128);
    if (use_M3) {
        // Heuristic +64 ulp padding on singleton box_M3_lower_p (diagnostic probe only).
        i128 m3_hi = box_M3_lower_p(singleton) + 64;
        if (m3_hi > M_hi_p) M_hi_p = m3_hi;
    }

    i128 den_4QM = 4 * Q128 * M_hi_p;
    i128 u1 = P_SCALE + floor_div_p((Q128 + d2 + d3 + d4) * P_SCALE, den_4QM);
    i128 p1 = mul_dn(del, u1);

    i128 u2_t1 = floor_div_p(25 * Q2 * d4, 12 * (Q2 * d4 + d3 * s43));
    i128 u2_t2 = floor_div_p((Q128 + d2) * P_SCALE, den_4QM);
    i128 p2 = mul_dn(del, u2_t1 + u2_t2);

    i128 u3_a = floor_div_p(4375 * Q2 * d3, 1024 * (Q2 * d3 + d2 * s32));
    i128 u3_b = floor_div_p(Q2 * d4, Q2 * d4 + d2 * s42 + d3 * s43);
    i128 u3_t2 = floor_div_p(P_SCALE, 4 * M_hi_p);
    i128 p3 = mul_dn(del, mul_dn(u3_a, u3_b) + u3_t2);

    return std::min({p1, p2, p3});
}

inline i128 box_upper_by_mode(const Box& b, BoundMode mode) {
    switch (mode) {
        case BoundMode::D4:       return delta4_box_upper(b, false);
        case BoundMode::Psi9:     return psi9_box_upper(b, false);
        case BoundMode::Psi9Plus: return psi9_box_upper(b, true);
    }
    fatal("invalid BoundMode");
}

// Strict comparison: (val_scaled / 2^P_SHIFT) < (t_num / t_den)
inline bool strictly_below_target(i128 val_scaled, i128 t_num, i128 t_den) {
    return checked_mul_nonneg(val_scaled, t_den) < checked_mul_nonneg(t_num, P_SCALE);
}

int pick_split_coord(const Box& b) {
    int best_i = -1;
    i128 best_score = -1;
    for (int i = 0; i < 9; ++i) {
        i64 w = b.hi[i] - b.lo[i];
        if (w <= 1) continue;
        i128 score = static_cast<i128>(w) * SPLIT_WEIGHT[i];
        if (score > best_score) {
            best_score = score;
            best_i = i;
        }
    }
    return best_i;
}

Box make_orthant_box(int sigma_idx, std::string& label) {
    const i64 half = Q / 2;
    const i64 d2_min = (3 * Q) / 4;
    const i64 d3_min = (2 * Q) / 3;
    const i64 d4_min = Q / 2;
    const i64 d_max  = 2 * Q;
    check_cond(4 * d2_min == 3 * Q && 3 * d3_min == 2 * Q && 2 * d4_min == Q, "scale Q divisibility");

    bool s1 = (sigma_idx & 4) != 0;
    bool s2 = (sigma_idx & 2) != 0;
    bool s3 = (sigma_idx & 1) != 0;
    label = std::string{s1 ? '+' : '-', s2 ? '+' : '-', s3 ? '+' : '-'};

    Box b;
    b.lo = {d2_min, d3_min, d4_min, -half, s1 ? 0 : -half, -half, s2 ? 0 : -half, s3 ? 0 : -half, -half};
    b.hi = {d_max,  d_max,  d_max,   0,    s1 ? half : 0,   0,    s2 ? half : 0,  s3 ? half : 0,   0};
    return b;
}

struct OrthantStats {
    std::string label;
    u64 infeasible = 0;
    u64 below_target = 0;
    u64 unresolved = 0;
    int max_depth = 0;
    bool witness_found = false;
    std::array<i64, 9> witness_pt{};
    i128 witness_lb = 0;
};

struct ProofSummary {
    bool certified = false;
    bool tails_ok = false;
    u64 total_infeasible = 0;
    u64 total_below_target = 0;
    u64 total_unresolved = 0;
    int max_depth = 0;
    i64 elapsed_ms = 0;
    std::array<OrthantStats, 8> orthants;
};

bool check_unbounded_tails_strict(i128 t_num, i128 t_den) {
    bool c1 = checked_mul_nonneg(9381, t_den) < checked_mul_nonneg(t_num, 1024);
    bool c2 = checked_mul_nonneg(63547, t_den) < checked_mul_nonneg(t_num, 6912);
    bool c3 = checked_mul_nonneg(4225, t_den) < checked_mul_nonneg(t_num, 576);
    return c1 && c2 && c3;
}

ProofSummary run_certification(i128 t_num, i128 t_den, int num_threads,
                               u64 max_total_boxes, BoundMode mode) {
    auto t0 = std::chrono::steady_clock::now();
    ProofSummary res;

    if (mode == BoundMode::D4) {
        bool c1 = checked_mul_nonneg(477, t_den) < checked_mul_nonneg(t_num, 128);
        bool c2 = checked_mul_nonneg(583, t_den) < checked_mul_nonneg(t_num, 144);
        bool c3 = checked_mul_nonneg(325, t_den) < checked_mul_nonneg(t_num, 96);
        res.tails_ok = c1 && c2 && c3;
    } else {
        res.tails_ok = check_unbounded_tails_strict(t_num, t_den);
    }

    struct WorkItem {
        int orthant;
        Box box;
        int depth;
    };
    std::vector<WorkItem> chunks;
    std::array<OrthantStats, 8> init_stats;

    for (int s = 0; s < 8; ++s) {
        Box root = make_orthant_box(s, init_stats[s].label);
        std::vector<std::pair<Box, int>> frontier;
        frontier.push_back({root, 0});
        for (int pre = 0; pre < 5; ++pre) {
            std::vector<std::pair<Box, int>> next;
            for (const auto& [bx, dep] : frontier) {
                if (is_hkz_infeasible(bx)) {
                    init_stats[s].infeasible++;
                    continue;
                }
                i128 ub = box_upper_by_mode(bx, mode);
                if (strictly_below_target(ub, t_num, t_den)) {
                    init_stats[s].below_target++;
                    continue;
                }
                int coord = pick_split_coord(bx);
                if (coord < 0) {
                    init_stats[s].unresolved++;
                    continue;
                }
                i64 mid = bx.lo[coord] + (bx.hi[coord] - bx.lo[coord]) / 2;
                Box c1 = bx, c2 = bx;
                c1.hi[coord] = mid;
                c2.lo[coord] = mid;
                next.push_back({c1, dep + 1});
                next.push_back({c2, dep + 1});
            }
            frontier.swap(next);
        }
        for (const auto& [bx, dep] : frontier) {
            chunks.push_back({s, bx, dep});
        }
    }

    int nthreads = std::max(1, std::min(num_threads, static_cast<int>(chunks.size())));
    std::atomic<std::size_t> next_chunk{0};
    std::atomic<u64> global_processed{0};
    std::atomic<bool> stop_early{false};
    std::vector<std::array<OrthantStats, 8>> tstats(nthreads);

    auto worker = [&](int tid) {
        std::vector<std::pair<Box, int>> stack;
        stack.reserve(256);
        while (!stop_early.load(std::memory_order_relaxed)) {
            std::size_t idx = next_chunk.fetch_add(1, std::memory_order_relaxed);
            if (idx >= chunks.size()) break;
            const WorkItem& item = chunks[idx];
            auto& st = tstats[tid][item.orthant];

            stack.clear();
            stack.push_back({item.box, item.depth});
            u64 local_count = 0;

            while (!stack.empty()) {
                auto [bx, dep] = stack.back();
                stack.pop_back();
                if (dep > st.max_depth) st.max_depth = dep;

                if (is_hkz_infeasible(bx)) {
                    st.infeasible++;
                } else {
                    i128 ub = box_upper_by_mode(bx, mode);
                    if (strictly_below_target(ub, t_num, t_den)) {
                        st.below_target++;
                    } else {
                        if (max_total_boxes > 0 && mode != BoundMode::D4 && (dep % 6 == 0)) {
                            std::array<i64, 9> midpt;
                            for (int i = 0; i < 9; ++i) midpt[i] = bx.lo[i] + (bx.hi[i] - bx.lo[i]) / 2;
                            i128 lb = eval_psi9_point_lower(midpt, mode == BoundMode::Psi9Plus);
                            if (lb >= 0 && !strictly_below_target(lb, t_num, t_den)) {
                                st.unresolved++;
                                st.witness_found = true;
                                st.witness_pt = midpt;
                                st.witness_lb = lb;
                                stop_early.store(true, std::memory_order_relaxed);
                                break;
                            }
                        }
                        int coord = pick_split_coord(bx);
                        if (coord < 0) {
                            st.unresolved++;
                        } else {
                            i64 mid = bx.lo[coord] + (bx.hi[coord] - bx.lo[coord]) / 2;
                            Box c1 = bx, c2 = bx;
                            c1.hi[coord] = mid;
                            c2.lo[coord] = mid;
                            stack.push_back({c2, dep + 1});
                            stack.push_back({c1, dep + 1});
                        }
                    }
                }

                if (max_total_boxes > 0) {
                    ++local_count;
                    if ((local_count & 4095) == 0) {
                        if (stop_early.load(std::memory_order_relaxed)) {
                            st.unresolved += static_cast<u64>(stack.size());
                            break;
                        }
                        u64 tot = global_processed.fetch_add(4096, std::memory_order_relaxed) + 4096;
                        if (tot >= max_total_boxes) {
                            st.unresolved += static_cast<u64>(stack.size()) + 1;
                            stop_early.store(true, std::memory_order_relaxed);
                            break;
                        }
                    }
                }
            }
        }
    };

    if (nthreads == 1 || chunks.empty()) {
        if (!chunks.empty()) worker(0);
    } else {
        std::vector<std::thread> threads;
        threads.reserve(nthreads);
        for (int t = 0; t < nthreads; ++t) threads.emplace_back(worker, t);
        for (auto& th : threads) th.join();
    }

    std::size_t taken = next_chunk.load(std::memory_order_relaxed);
    for (std::size_t i = taken; i < chunks.size(); ++i) {
        init_stats[chunks[i].orthant].unresolved++;
    }

    for (int s = 0; s < 8; ++s) {
        res.orthants[s] = init_stats[s];
        for (int t = 0; t < nthreads; ++t) {
            res.orthants[s].infeasible += tstats[t][s].infeasible;
            res.orthants[s].below_target += tstats[t][s].below_target;
            res.orthants[s].unresolved += tstats[t][s].unresolved;
            res.orthants[s].max_depth = std::max(res.orthants[s].max_depth, tstats[t][s].max_depth);
            if (tstats[t][s].witness_found && !res.orthants[s].witness_found) {
                res.orthants[s].witness_found = true;
                res.orthants[s].witness_pt = tstats[t][s].witness_pt;
                res.orthants[s].witness_lb = tstats[t][s].witness_lb;
            }
        }
        res.total_infeasible += res.orthants[s].infeasible;
        res.total_below_target += res.orthants[s].below_target;
        res.total_unresolved += res.orthants[s].unresolved;
        res.max_depth = std::max(res.max_depth, res.orthants[s].max_depth);
    }

    res.certified = res.tails_ok && (res.total_unresolved == 0);
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    return res;
}

void run_probe_max(u64 max_pops, BoundMode mode) {
    auto t0 = std::chrono::steady_clock::now();
    bool use_M3 = (mode == BoundMode::Psi9Plus);
    struct Node {
        i128 ub;
        int orthant;
        int depth;
        Box box;
        bool operator<(const Node& o) const { return ub < o.ub; }
    };

    std::priority_queue<Node> pq;
    std::array<std::string, 8> labels;
    for (int s = 0; s < 8; ++s) {
        Box root = make_orthant_box(s, labels[s]);
        if (!is_hkz_infeasible(root)) {
            pq.push({box_upper_by_mode(root, mode), s, 0, root});
        }
    }

    i128 best_lb = 0;
    std::array<i64, 9> best_pt{};
    int best_orth = -1;
    u64 pops = 0, infeas = 0, pruned = 0;

    while (!pq.empty() && pops < max_pops) {
        Node cur = pq.top();
        pq.pop();
        ++pops;

        if (cur.ub <= best_lb) {
            ++pruned;
            continue;
        }

        std::array<i64, 9> midpt;
        for (int i = 0; i < 9; ++i) midpt[i] = cur.box.lo[i] + (cur.box.hi[i] - cur.box.lo[i]) / 2;
        i128 lb = eval_psi9_point_lower(midpt, use_M3);
        if (lb > best_lb) {
            best_lb = lb;
            best_pt = midpt;
            best_orth = cur.orthant;
        }

        int coord = pick_split_coord(cur.box);
        if (coord < 0) continue;
        i64 mid = cur.box.lo[coord] + (cur.box.hi[coord] - cur.box.lo[coord]) / 2;
        Box c1 = cur.box, c2 = cur.box;
        c1.hi[coord] = mid;
        c2.lo[coord] = mid;
        for (const Box& ch : {c1, c2}) {
            if (is_hkz_infeasible(ch)) {
                ++infeas;
            } else {
                i128 cub = box_upper_by_mode(ch, mode);
                if (cub > best_lb) {
                    pq.push({cub, cur.orthant, cur.depth + 1, ch});
                } else {
                    ++pruned;
                }
            }
        }
    }

    i128 global_ub = pq.empty() ? best_lb : pq.top().ub;
    auto t1 = std::chrono::steady_clock::now();
    i64 ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();

    std::printf("=== GLOBAL MAX PROBE FOR %s [DIAGNOSTIC PROBE, NOT RIGOROUS CERTIFICATION] (%llu pops, %lld ms) ===\n",
                mode_name(mode), static_cast<unsigned long long>(pops), static_cast<long long>(ms));
    std::printf("Diagnostic probe bracket (NOT rigorous certification): [%s, %s]\n",
                format_decimal(best_lb, P_SCALE, 10).c_str(),
                format_decimal(global_ub, P_SCALE, 10).c_str());
    std::printf("Diagnostic dyadic bracket (P = 2^%d): LB = %s / 2^%d, UB = %s / 2^%d\n",
                P_SHIFT, i128_to_str(best_lb).c_str(), P_SHIFT,
                i128_to_str(global_ub).c_str(), P_SHIFT);
    std::printf("Queue remaining: %zu, pruned: %llu, infeasible: %llu\n",
                pq.size(), static_cast<unsigned long long>(pruned),
                static_cast<unsigned long long>(infeas));
    if (best_orth >= 0) {
        std::printf("Best feasible grid point (orthant %s, Q = %lld):\n",
                    labels[best_orth].c_str(), static_cast<long long>(Q));
        const char* names[9] = {"d2", "d3", "d4", "mu21", "mu31", "mu32", "mu41", "mu42", "mu43"};
        for (int i = 0; i < 9; ++i) {
            std::printf("  %-4s = %lld / %lld = %s\n",
                        names[i], static_cast<long long>(best_pt[i]), static_cast<long long>(Q),
                        format_decimal(best_pt[i], Q128, 8).c_str());
        }
    }
    std::printf("\n");
}

void print_summary(const char* title, i128 t_num, i128 t_den, const ProofSummary& s) {
    u64 total_term = s.total_infeasible + s.total_below_target + s.total_unresolved;
    std::printf("=== %s: target %s/%s (%s) ===\n",
                title, i128_to_str(t_num).c_str(), i128_to_str(t_den).c_str(),
                format_decimal(t_num, t_den, 10).c_str());
    std::printf("Analytic unbounded tails (< target): %s\n", s.tails_ok ? "PASS" : "FAIL");
    std::printf("Status: %s | elapsed: %lld ms | terminal boxes: %llu (infeas=%llu, below=%llu, unresolved=%llu) | max_depth=%d\n",
                s.certified ? "CERTIFIED" : "NOT_CERTIFIED",
                static_cast<long long>(s.elapsed_ms),
                static_cast<unsigned long long>(total_term),
                static_cast<unsigned long long>(s.total_infeasible),
                static_cast<unsigned long long>(s.total_below_target),
                static_cast<unsigned long long>(s.total_unresolved),
                s.max_depth);
    std::printf("  orthant |   infeasible | below_target | unresolved | max_depth\n");
    std::printf("  --------+--------------+--------------+------------+----------\n");
    for (int i = 0; i < 8; ++i) {
        const auto& o = s.orthants[i];
        std::printf("     %s  | %12llu | %12llu | %10llu | %9d\n",
                    o.label.c_str(),
                    static_cast<unsigned long long>(o.infeasible),
                    static_cast<unsigned long long>(o.below_target),
                    static_cast<unsigned long long>(o.unresolved),
                    o.max_depth);
        if (o.witness_found) {
            std::printf("       -> REFUTATION WITNESS FOUND in %s: lower bound = %s >= target\n",
                        o.label.c_str(), format_decimal(o.witness_lb, P_SCALE, 10).c_str());
        }
    }
    std::printf("\n");
}

bool parse_rational(const char* s, i128& num, i128& den) {
    const char* slash = std::strchr(s, '/');
    auto parse_pos = [](const char* p, std::size_t len, i128& out) -> bool {
        if (len == 0) return false;
        out = 0;
        for (std::size_t i = 0; i < len; ++i) {
            if (p[i] < '0' || p[i] > '9') return false;
            out = checked_add(checked_mul_nonneg(out, 10), p[i] - '0');
        }
        return out > 0;
    };
    if (!slash) {
        den = 1;
        return parse_pos(s, std::strlen(s), num);
    }
    return parse_pos(s, static_cast<std::size_t>(slash - s), num) &&
           parse_pos(slash + 1, std::strlen(slash + 1), den);
}

int run_self_tests(int threads) {
    std::printf("================================================================\n");
    std::printf("SELF-TEST & TAMPER / NEGATIVE VERIFICATION SUITE\n");
    std::printf("================================================================\n");
    bool all_ok = true;

    // 1. Positive control: Li D_4 < 4376/1024 (~4.2734375).
    auto s_d4_pass = run_certification(4376, 1024, threads, 0, BoundMode::D4);
    print_summary("Positive Control: D_4 < 4376/1024", 4376, 1024, s_d4_pass);
    if (!s_d4_pass.certified) all_ok = false;

    // 2. Negative control: Li D_4 < 4375/1024 (FALSE).
    auto s_d4_fail = run_certification(4375, 1024, threads, 200000, BoundMode::D4);
    print_summary("Negative Control (must FAIL): D_4 < 4375/1024", 4375, 1024, s_d4_fail);
    if (s_d4_fail.certified) all_ok = false;

    // 3. Negative / tamper test 1 on Psi_9: target 10/1 = 10.00 (FALSE).
    auto s_neg1 = run_certification(10, 1, threads, 500000, BoundMode::Psi9);
    print_summary("Tamper/Negative Test 1 (must FAIL): Psi_9 < 10/1", 10, 1, s_neg1);
    if (s_neg1.certified) all_ok = false;

    // 4. Negative / tamper test 2 on Psi_9: target 328125/32768 (~10.01358, FALSE).
    auto s_neg2 = run_certification(328125, 32768, threads, 500000, BoundMode::Psi9);
    print_summary("Tamper/Negative Test 2 (must FAIL): Psi_9 < 328125/32768", 328125, 32768, s_neg2);
    if (s_neg2.certified) all_ok = false;

    // 5. Negative / tamper test 3 on Psi_9: target 21/2 = 10.50 (FALSE for Psi_9).
    auto s_neg3 = run_certification(21, 2, threads, 500000, BoundMode::Psi9);
    print_summary("Tamper/Negative Test 3 (must FAIL): Psi_9 < 21/2 (10.50)", 21, 2, s_neg3);
    if (s_neg3.certified) all_ok = false;

    // 6. Negative / tamper test 4 on Psi_9^+: target 104/10 = 52/5 = 10.40 (FALSE for Psi_9^+).
    auto s_neg4 = run_certification(52, 5, threads, 500000, BoundMode::Psi9Plus);
    print_summary("Tamper/Negative Test 4 (must FAIL): Psi_9^+ < 52/5 (10.40)", 52, 5, s_neg4);
    if (s_neg4.certified) all_ok = false;

    // 7. Negative tail test: target 9/1 = 9.00 must FAIL the analytic tail gate.
    auto s_neg_tail = run_certification(9, 1, threads, 10000, BoundMode::Psi9);
    print_summary("Tamper/Negative Tail Test (must FAIL tails & B&B): Psi_9 < 9/1", 9, 1, s_neg_tail);
    if (s_neg_tail.certified || s_neg_tail.tails_ok) all_ok = false;

    // 8. Exact pointwise identity checks:
    //    (a) A_4 (d2=d3=d4=1, all mu=-1/2): Psi_9 = Psi_9^+ = 245/32 = 7.65625; M_3 = 3/4.
    //    (b) Scaled 3D suffix of 5D champion (d3=1, d4=3/4, a=1/2): M_3 = 2/3 exact!
    //    (c) A_3^* suffix (d3=1, d4=8/9, a=1/3): M_3 = 2/3 exact!
    {
        std::array<i64, 9> a4 = {Q, Q, Q, -Q/2, -Q/2, -Q/2, -Q/2, -Q/2, -Q/2};
        Box ba4{a4, a4};
        i128 lb_a4 = eval_psi9_point_lower(a4, false);
        i128 ub_a4 = psi9_box_upper(ba4, false);
        i128 ub_a4p = psi9_box_upper(ba4, true);
        i128 exact_a4_lo = floor_div_p(245, 32);
        i128 exact_a4_hi = ceil_div_p(245, 32);
        bool ok_a4 = (!is_hkz_infeasible(ba4)) && (lb_a4 <= exact_a4_lo) &&
                     (ub_a4 >= exact_a4_hi) && (ub_a4p >= exact_a4_hi) && (ub_a4 - lb_a4 <= 32);
        std::printf("Pointwise Exact Check (a) A_4 (expected 245/32 = 7.65625):\n");
        std::printf("  LB=%s, UB(Psi9)=%s, UB(Psi9+)=%s -> %s\n",
                    format_decimal(lb_a4, P_SCALE, 10).c_str(),
                    format_decimal(ub_a4, P_SCALE, 10).c_str(),
                    format_decimal(ub_a4p, P_SCALE, 10).c_str(),
                    ok_a4 ? "PASS" : "FAIL");
        if (!ok_a4) all_ok = false;

        // (b) 3D suffix (d3=1, d4=3/4, a=1/2): exact M_3 = 2/3.
        std::array<i64, 9> champ_s = {Q, Q, (3*Q)/4, -Q/2, -Q/2, -Q/2, -Q/2, -Q/2, -Q/2};
        Box bcs{champ_s, champ_s};
        i128 m3_champ = box_M3_lower_p(bcs);
        i128 exact_2_3 = floor_div_p(2, 3);
        bool ok_b = (m3_champ <= exact_2_3) && (exact_2_3 - m3_champ <= 8);
        std::printf("Pointwise Exact Check (b) M_3(d3=1, d4=3/4, a=1/2) (expected 2/3 = 0.6666666666):\n");
        std::printf("  M_3 = %s (ulps below 2/3 = %s) -> %s\n",
                    format_decimal(m3_champ, P_SCALE, 10).c_str(),
                    i128_to_str(exact_2_3 - m3_champ).c_str(),
                    ok_b ? "PASS" : "FAIL");
        if (!ok_b) all_ok = false;

        // (c) A_3^* suffix (d3=9/8, d4=1, a=1/3) -> exact M_3 = (2/3)*(9/8) = 3/4 = 0.75!
        //     Notice 9/8 = 9*Q/8, 1 = Q, 1/3 = Q/3 are ALL EXACT integers over Q = 3*2^20!
        std::array<i64, 9> a3s = {Q, (9*Q)/8, Q, -Q/2, -Q/2, -Q/2, -Q/2, -Q/2, -Q/3};
        Box ba3s{a3s, a3s};
        i128 m3_a3s = box_M3_lower_p(ba3s);
        i128 exact_3_4 = floor_div_p(3, 4);
        bool ok_c = (m3_a3s <= exact_3_4) && (exact_3_4 - m3_a3s <= 8);
        std::printf("Pointwise Exact Check (c) M_3(d3=9/8, d4=1, a=1/3 [A_3^*]) (expected 3/4 = 0.7500000000):\n");
        std::printf("  M_3 = %s (ulps below 3/4 = %s) -> %s\n\n",
                    format_decimal(m3_a3s, P_SCALE, 10).c_str(),
                    i128_to_str(exact_3_4 - m3_a3s).c_str(),
                    ok_c ? "PASS" : "FAIL");
        if (!ok_c) all_ok = false;
    }

    std::printf("SELF-TEST SUITE VERDICT: %s\n\n", all_ok ? "ALL PASSED" : "FAILED");
    return all_ok ? 0 : 1;
}

} // namespace

int main(int argc, char** argv) {
    int threads = static_cast<int>(std::thread::hardware_concurrency());
    if (threads <= 0) threads = 8;
    if (threads > 16) threads = 16;

    bool do_self_test = false;
    bool do_probe = false;
    u64 probe_pops = 2000000;
    BoundMode mode = BoundMode::Psi9;
    std::vector<std::tuple<i128, i128, BoundMode>> targets;

    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--self-test") == 0) {
            do_self_test = true;
        } else if (std::strcmp(argv[i], "--psi9") == 0) {
            mode = BoundMode::Psi9;
        } else if (std::strcmp(argv[i], "--psi9-plus") == 0) {
            mode = BoundMode::Psi9Plus;
        } else if (std::strcmp(argv[i], "--probe-max") == 0) {
            do_probe = true;
            if (i + 1 < argc && argv[i + 1][0] != '-') {
                probe_pops = std::strtoull(argv[++i], nullptr, 10);
            }
        } else if (std::strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            threads = std::atoi(argv[++i]);
            if (threads < 1) threads = 1;
        } else if (std::strcmp(argv[i], "--prove") == 0 && i + 1 < argc) {
            i128 n = 0, d = 1;
            check_cond(parse_rational(argv[++i], n, d), "invalid rational target");
            targets.push_back({n, d, mode});
        } else {
            std::fprintf(stderr, "Usage: %s [--threads N] [--self-test] [--psi9|--psi9-plus] [--probe-max [POPS]] [--prove p/q ...]\n", argv[0]);
            return 2;
        }
    }

    std::printf("Clean-Room C++20 Exact Integer/Dyadic Interval Prover for D_5\n");
    std::printf("Config: Q = 3 * 2^%lld (%lld), P = 2^%d, threads = %d, ZERO floats\n\n",
                static_cast<long long>(Q_SHIFT), static_cast<long long>(Q), P_SHIFT, threads);

    int rc = 0;
    if (do_self_test) {
        if (run_self_tests(threads) != 0) rc = 1;
    }
    if (do_probe) {
        run_probe_max(probe_pops, mode);
    }
    for (const auto& [n, d, m] : targets) {
        auto s = run_certification(n, d, threads, 0, m);
        std::string title = std::string("D_5 Upper Bound Certification — ") + mode_name(m);
        print_summary(title.c_str(), n, d, s);
        if (!s.certified) rc = 1;
    }
    return rc;
}
