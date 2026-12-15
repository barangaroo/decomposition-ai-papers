// Clean-room C++20 100% ZERO-FLOAT exact 9D -> 13D hierarchical branch-and-bound prover
// for exact global optimality D_5 = 328125 / 32768.
//
// ZERO floating-point arithmetic anywhere in this file:
//   - No float, no double, no long double, no <cmath>, no <cfenv>.
//   - All fast-path arithmetic uses exact checked __int128 dyadic rational intervals.
//   - Exact arbitrary-precision BigInt dyadic fallback handles any box deepening past Q grid.
//
// Mathematical Architecture:
//   Stage 0: Analytic compactification outside (d2,d3,d4) in [3/4,2] x [2/3,2] x [1/2,2]
//            (3 exact tail bounds <= 63547/6912 < 328125/32768), plus sign-flip gauge
//            mu21, mu32, mu43, mu54 in [-1/2, 0] and 8 prefix orthants of (mu31, mu41, mu42).
//   Stage A: Fast 9D prefix filter:
//            - Exact interval constraint propagation (ICP) on KZ + 21 4D HKZ constraints
//            - 4D HKZ infeasibility check (Li Eq. 4.1-4.2)
//            - Strengthened 9D coupled upper bound Psi_9^+(B_4) with M_3(d3,d4,|mu43|) <= d5
//            - Adaptive lift to 13D once 9D wrapping cannot kill the box
//   Stage B: 13D exact d5-elimination over (B_4, mu51, mu52, mu53, mu54):
//            - B0: 4D ICP + 4D infeasibility
//            - B1: mu5-tightened Psi_9^+ (exact s5j upper bounds in U1, U2, U3 + Q4(0,1))
//            - B2: Exact 5D projected-SVP lower bounds d5 >= (d_k - R_{k,z}) / z5^2 via
//                  static pool + exact integer midpoint Babai rounding oracle (z5 = 1, 2),
//                  paired with:
//                  (a) mu5-tightened U1/U2/U3 with upgraded d5_lb
//                  (b) Exact closed-form mu54-eliminated (P, R) coupled bound (quasiconvexity in b=-mu54)
//                  (c) Exact separate-convexity 8-corner coupled Phi_{k,z}(d2,d3,d4)
//            - B3: Exact 13D->14D local landing box absorption around all 8 unimodular copies p*_eta
//            - B4: Exact zero-float KKT Lagrangian Baumann optimal centered-form pruning H_eta < 0
//            - B5: Smart sensitivity-weighted 13D branching + exact BigInt fallback past Q grid
//
// Replayable proof-tree certificate emission (--emit-cert <dir>) writes every split and leaf witness
// so an independent clean-room verifier can replay the entire proof with zero search heuristics.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <limits>
#include <mutex>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

namespace {

using i64  = std::int64_t;
using u64  = std::uint64_t;
using u32  = std::uint32_t;
using i128 = __int128;
using u128 = unsigned __int128;

// Exact coordinate grid denominator: Q = 15 * 2^18 = 3,932,160.
// Represents 3/4, 2/3, 1/2, 2, 4/5, 3/5, 8/15, -1/2, -1/3, 0, +1/2, and 2^-k (k<=18) EXACTLY.
constexpr i64  Q_SHIFT = 18;
constexpr i64  Q       = 15LL << Q_SHIFT;       // 3,932,160 (< 2^22)
constexpr i128 Q128    = static_cast<i128>(Q);
constexpr i128 Q2      = Q128 * Q128;           // ~1.546e13 (< 2^44)

// Exact dyadic fixed-point scale: P = 2^30 = 1,073,741,824.
constexpr int  P_SHIFT = 30;
constexpr i128 P_SCALE = static_cast<i128>(1) << P_SHIFT;

// Exact target T5 = 328125 / 32768.
constexpr i128 T5_NUM = 328125;
constexpr i128 T5_DEN = 32768;

// Safe i128 bounds.
constexpr u128 U128_MAX_VAL = ~static_cast<u128>(0);
constexpr i128 I128_MAX_VAL = static_cast<i128>(U128_MAX_VAL >> 1);
constexpr i128 I128_MIN_VAL = -I128_MAX_VAL - 1;

[[noreturn]] void fatal(const char* msg) {
    std::fprintf(stderr, "FATAL: %s\n", msg);
    std::abort();
}

inline void check_cond(bool ok, const char* msg) {
    if (!ok) fatal(msg);
}

// ============================================================================
// Checked signed __int128 exact arithmetic
// ============================================================================

inline i128 checked_add(i128 a, i128 b) {
    if (b > 0 && a > I128_MAX_VAL - b) fatal("i128 add overflow");
    if (b < 0 && a < I128_MIN_VAL - b) fatal("i128 add underflow");
    return a + b;
}

inline i128 checked_sub(i128 a, i128 b) {
    if (b < 0 && a > I128_MAX_VAL + b) fatal("i128 sub overflow");
    if (b > 0 && a < I128_MIN_VAL + b) fatal("i128 sub underflow");
    return a - b;
}

inline i128 checked_neg(i128 a) {
    if (a == I128_MIN_VAL) fatal("i128 neg overflow");
    return -a;
}

inline i128 checked_mul_nonneg(i128 a, i128 b) {
    if (a < 0 || b < 0) fatal("checked_mul_nonneg negative");
    if (a == 0 || b == 0) return 0;
    if (a > I128_MAX_VAL / b) fatal("i128 mul_nonneg overflow");
    return a * b;
}

inline i128 checked_mul(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    if (a == I128_MIN_VAL || b == I128_MIN_VAL) fatal("i128 mul min boundary");
    bool neg = (a < 0) ^ (b < 0);
    u128 ua = static_cast<u128>(a < 0 ? -a : a);
    u128 ub = static_cast<u128>(b < 0 ? -b : b);
    u128 limit = static_cast<u128>(I128_MAX_VAL);
    if (ua > limit / ub) fatal("i128 mul overflow");
    i128 mag = static_cast<i128>(ua * ub);
    return neg ? -mag : mag;
}

// Exact mathematical floor(a / b) for any signed a and b > 0 (zero overflow).
inline i128 floor_div_i128(i128 a, i128 b) {
    if (b <= 0) fatal("floor_div_i128 b <= 0");
    i128 q = a / b;
    i128 r = a % b;
    return (r < 0) ? (q - 1) : q;
}

// Exact mathematical ceil(a / b) for any signed a and b > 0 (zero overflow).
inline i128 ceil_div_i128(i128 a, i128 b) {
    if (b <= 0) fatal("ceil_div_i128 b <= 0");
    i128 q = a / b;
    i128 r = a % b;
    return (r > 0) ? (q + 1) : q;
}

// Exact integer floor((num * 2^P_SHIFT) / den) for signed num, den > 0.
inline i128 floor_div_p(i128 num, i128 den) {
    if (den <= 0) fatal("floor_div_p den <= 0");
    return floor_div_i128(checked_mul(num, P_SCALE), den);
}

// Exact integer ceil((num * 2^P_SHIFT) / den) for signed num, den > 0.
inline i128 ceil_div_p(i128 num, i128 den) {
    if (den <= 0) fatal("ceil_div_p den <= 0");
    return ceil_div_i128(checked_mul(num, P_SCALE), den);
}

// Non-negative fast versions (still checked).
inline i128 mul_up_nonneg(i128 a, i128 b) {
    i128 prod = checked_mul_nonneg(a, b);
    if (prod > I128_MAX_VAL - (P_SCALE - 1)) fatal("mul_up_nonneg add overflow");
    return (prod + P_SCALE - 1) >> P_SHIFT;
}

inline i128 mul_dn_nonneg(i128 a, i128 b) {
    return checked_mul_nonneg(a, b) >> P_SHIFT;
}

// Exact self-checked integer floor square root for non-negative i128.
inline i128 isqrt_floor_i128(i128 n) {
    if (n < 0) fatal("isqrt_floor_i128 negative");
    if (n == 0) return 0;
    u128 un = static_cast<u128>(n);
    int bits = 0;
    u128 tmp = un;
    while (tmp > 0) { tmp >>= 1; ++bits; }
    u128 x = static_cast<u128>(1) << ((bits + 1) / 2);
    while (true) {
        u128 y = (x + un / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    check_cond(x * x <= un && (x + 1) * (x + 1) > un, "isqrt_floor_i128 postcondition failed");
    return static_cast<i128>(x);
}

// Exact rounding of signed rational (num / den) to nearest integer (den > 0).
inline int round_nearest_i128(i128 num, i128 den) {
    check_cond(den > 0, "round_nearest den <= 0");
    i128 num2 = checked_mul(num, 2);
    i128 q = floor_div_i128(checked_add(num2, den), checked_mul(den, 2));
    check_cond(q >= -1000 && q <= 1000, "round_nearest out of range");
    return static_cast<int>(q);
}

// ============================================================================
// Exact outward-rounded signed dyadic interval arithmetic (units of 2^-P_SHIFT)
// ============================================================================

struct Ival {
    i128 lo;
    i128 hi;
};

inline Ival iv_const(i128 num, i128 den) {
    return {floor_div_p(num, den), ceil_div_p(num, den)};
}

inline Ival iv_from_grid(i64 lo_q, i64 hi_q) {
    return {floor_div_p(lo_q, Q128), ceil_div_p(hi_q, Q128)};
}

inline Ival iv_point_grid(i64 x_q) {
    return {floor_div_p(x_q, Q128), ceil_div_p(x_q, Q128)};
}

inline Ival iv_add(Ival a, Ival b) {
    return {checked_add(a.lo, b.lo), checked_add(a.hi, b.hi)};
}

inline Ival iv_sub(Ival a, Ival b) {
    return {checked_sub(a.lo, b.hi), checked_sub(a.hi, b.lo)};
}

inline Ival iv_neg(Ival a) {
    return {checked_neg(a.hi), checked_neg(a.lo)};
}

inline Ival iv_scale_int(Ival a, i128 k) {
    if (k >= 0) return {checked_mul(a.lo, k), checked_mul(a.hi, k)};
    return {checked_mul(a.hi, k), checked_mul(a.lo, k)};
}

inline Ival iv_mul(Ival a, Ival b) {
    i128 p1 = checked_mul(a.lo, b.lo);
    i128 p2 = checked_mul(a.lo, b.hi);
    i128 p3 = checked_mul(a.hi, b.lo);
    i128 p4 = checked_mul(a.hi, b.hi);
    i128 mn = std::min({p1, p2, p3, p4});
    i128 mx = std::max({p1, p2, p3, p4});
    return {floor_div_i128(mn, P_SCALE), ceil_div_i128(mx, P_SCALE)};
}

inline Ival iv_sqr(Ival a) {
    i128 p1 = checked_mul(a.lo, a.lo);
    i128 p2 = checked_mul(a.hi, a.hi);
    i128 mx = (p1 > p2) ? p1 : p2;
    i128 mn = (a.lo <= 0 && a.hi >= 0) ? 0 : ((p1 < p2) ? p1 : p2);
    return {floor_div_i128(mn, P_SCALE), ceil_div_i128(mx, P_SCALE)};
}

// Exact outward-rounded division A / B requiring B.lo > 0.
inline Ival iv_div_pos(Ival a, Ival b) {
    check_cond(b.lo > 0, "iv_div_pos b.lo <= 0");
    i128 lo = (a.lo >= 0) ? floor_div_p(a.lo, b.hi) : floor_div_p(a.lo, b.lo);
    i128 hi = (a.hi >= 0) ? ceil_div_p(a.hi, b.lo)  : ceil_div_p(a.hi, b.hi);
    return {lo, hi};
}

// Exact rational constants at scale 2^P_SHIFT.
const i128 D3_EXACT_UP = ceil_div_p(25, 12);
const i128 D4_EXACT_UP = ceil_div_p(4375, 1024);
const i128 D3_SQ_UP    = ceil_div_p(625, 144);

// ============================================================================
// Pure-integer formatting & parsing
// ============================================================================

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

std::string format_decimal(i128 num, i128 den, int digits = 10) {
    check_cond(den > 0, "format_decimal den <= 0");
    std::string out;
    if (num < 0) {
        out.push_back('-');
        num = checked_neg(num);
    }
    i128 int_part = num / den;
    i128 rem = num % den;
    out += i128_to_str(int_part);
    out.push_back('.');
    for (int i = 0; i < digits; ++i) {
        rem = checked_mul_nonneg(rem, 10);
        i128 d = rem / den;
        rem %= den;
        out.push_back(static_cast<char>('0' + static_cast<int>(d)));
    }
    return out;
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

// ============================================================================
// Exact arbitrary-precision signed BigInt + exact BigRat (for deep fallback past Q grid)
// ============================================================================

struct BigInt {
    // Sign-magnitude base 2^30 (limbs in [0, 2^30 - 1], little-endian).
    static constexpr u32 BASE_BITS = 30;
    static constexpr u64 BASE = 1ULL << BASE_BITS;
    bool neg = false;
    std::vector<u32> d; // empty iff zero

    BigInt() = default;
    BigInt(i64 v) {
        if (v < 0) { neg = true; u64 u = static_cast<u64>(-(v + 1)) + 1ULL; from_u64(u); }
        else if (v > 0) { from_u64(static_cast<u64>(v)); }
    }
    static BigInt from_i128(i128 v) {
        BigInt r;
        if (v == 0) return r;
        u128 u;
        if (v < 0) { r.neg = true; u = static_cast<u128>(-(v + 1)) + 1; }
        else { u = static_cast<u128>(v); }
        while (u > 0) {
            r.d.push_back(static_cast<u32>(u & (BASE - 1)));
            u >>= BASE_BITS;
        }
        return r;
    }
    void from_u64(u64 u) {
        d.clear();
        while (u > 0) {
            d.push_back(static_cast<u32>(u & (BASE - 1)));
            u >>= BASE_BITS;
        }
        if (d.empty()) neg = false;
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) neg = false;
    }
    bool is_zero() const { return d.empty(); }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (std::size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.neg != b.neg) return a.neg ? -1 : 1;
        int c = cmp_abs(a, b);
        return a.neg ? -c : c;
    }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }
    bool operator==(const BigInt& o) const { return neg == o.neg && d == o.d; }
    BigInt operator-() const { BigInt r = *this; if (!r.is_zero()) r.neg = !r.neg; return r; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        std::size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        u64 carry = 0;
        for (std::size_t i = 0; i < n; ++i) {
            u64 s = carry + (i < a.d.size() ? a.d[i] : 0ULL) + (i < b.d.size() ? b.d[i] : 0ULL);
            r.d[i] = static_cast<u32>(s & (BASE - 1));
            carry = s >> BASE_BITS;
        }
        if (carry) r.d.push_back(static_cast<u32>(carry));
        r.trim();
        return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        // assumes |a| >= |b|
        BigInt r;
        r.d.resize(a.d.size(), 0);
        i64 borrow = 0;
        for (std::size_t i = 0; i < a.d.size(); ++i) {
            i64 s = static_cast<i64>(a.d[i]) - (i < b.d.size() ? static_cast<i64>(b.d[i]) : 0LL) - borrow;
            if (s < 0) { s += static_cast<i64>(BASE); borrow = 1; }
            else { borrow = 0; }
            r.d[i] = static_cast<u32>(s);
        }
        r.trim();
        return r;
    }
    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) { BigInt r = add_abs(*this, o); r.neg = neg; r.trim(); return r; }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) { BigInt r = sub_abs(*this, o); r.neg = neg; r.trim(); return r; }
        BigInt r = sub_abs(o, *this); r.neg = o.neg; r.trim(); return r;
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.neg = neg ^ o.neg;
        r.d.assign(d.size() + o.d.size(), 0);
        for (std::size_t i = 0; i < d.size(); ++i) {
            u64 carry = 0;
            u64 ai = d[i];
            for (std::size_t j = 0; j < o.d.size(); ++j) {
                u64 cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<u32>(cur & (BASE - 1));
                carry = cur >> BASE_BITS;
            }
            if (carry) r.d[i + o.d.size()] += static_cast<u32>(carry);
        }
        r.trim();
        return r;
    }
    BigInt shl(int bits) const {
        if (is_zero() || bits <= 0) return *this;
        int limb_shift = bits / static_cast<int>(BASE_BITS);
        int bit_shift  = bits % static_cast<int>(BASE_BITS);
        BigInt r;
        r.neg = neg;
        r.d.assign(static_cast<std::size_t>(limb_shift), 0);
        u64 carry = 0;
        for (u32 limb : d) {
            u64 cur = (static_cast<u64>(limb) << bit_shift) | carry;
            r.d.push_back(static_cast<u32>(cur & (BASE - 1)));
            carry = cur >> BASE_BITS;
        }
        if (carry) r.d.push_back(static_cast<u32>(carry));
        r.trim();
        return r;
    }
    BigInt shr_floor_nonneg(int bits) const {
        check_cond(!neg && bits >= 0, "shr_floor_nonneg domain");
        if (is_zero() || bits == 0) return *this;
        int limb_shift = bits / static_cast<int>(BASE_BITS);
        int bit_shift  = bits % static_cast<int>(BASE_BITS);
        if (static_cast<std::size_t>(limb_shift) >= d.size()) return BigInt(0);
        BigInt r;
        r.d.resize(d.size() - static_cast<std::size_t>(limb_shift), 0);
        for (std::size_t i = static_cast<std::size_t>(limb_shift); i < d.size(); ++i) {
            u64 cur = d[i] >> bit_shift;
            if (bit_shift > 0 && i + 1 < d.size()) {
                cur |= (static_cast<u64>(d[i + 1]) << (BASE_BITS - bit_shift)) & (BASE - 1);
            }
            r.d[i - static_cast<std::size_t>(limb_shift)] = static_cast<u32>(cur);
        }
        r.trim();
        return r;
    }
    static BigInt midpoint(const BigInt& lo, const BigInt& hi) {
        // Exact integer midpoint floor((lo + hi)/2) = lo + floor((hi - lo)/2) for lo <= hi.
        BigInt diff = hi - lo;
        check_cond(!diff.neg, "BigInt::midpoint hi < lo");
        return lo + diff.shr_floor_nonneg(1);
    }
};

// ============================================================================
// Coordinate definitions & HKZ constraint tables
// ============================================================================
// 13 variables:
//   0: d2,  1: d3,  2: d4
//   3: mu21, 4: mu31, 5: mu32, 6: mu41, 7: mu42, 8: mu43
//   9: mu51, 10: mu52, 11: mu53, 12: mu54

static constexpr const char* VAR_NAMES_13[13] = {
    "d2", "d3", "d4",
    "mu21", "mu31", "mu32", "mu41", "mu42", "mu43",
    "mu51", "mu52", "mu53", "mu54"
};

static constexpr int MU_IDX_5[5][5] = {
    {-1, -1, -1, -1, -1},
    { 3, -1, -1, -1, -1},
    { 4,  5, -1, -1, -1},
    { 6,  7,  8, -1, -1},
    { 9, 10, 11, 12, -1},
};

struct Box9 {
    std::array<i64, 9> lo;
    std::array<i64, 9> hi;
};

struct Box13 {
    std::array<i64, 13> lo;
    std::array<i64, 13> hi;
};

// Exact integer weights for 9D normalized bisection (same ratios as Li / prove_d5_ub.cpp).
constexpr std::array<i64, 9> SPLIT_WEIGHT_9 = {48, 45, 40, 120, 60, 120, 60, 60, 120};
// Base weights for 13D normalized bisection (mu54 lower because (P,R) eliminates it analytically).
constexpr std::array<i64, 13> SPLIT_WEIGHT_13 = {48, 45, 40, 120, 60, 120, 60, 60, 120, 90, 90, 90, 60};

struct Constraint4 {
    int first;                 // 1, 2, or 3
    std::array<int, 4> z;
};

// Exact 21 4D HKZ projected-SVP constraints (Li Eq. 4.2).
// Every vector is a concrete nonzero integer vector => direct necessary condition of HKZ Def. 2.1.
const std::vector<Constraint4> HKZ4_CONSTRAINTS = {
    // Level 3 (X_2: 1 vector)
    {3, {0, 0, 0, 1}},
    // Level 2 (X_3: 4 vectors)
    {2, {0, 0, 1, 0}},
    {2, {0, 0, 0, 1}},
    {2, {0, 0, 1, 1}},
    {2, {0, 1, 1, 1}},
    // Level 1 (X_4: 16 vectors)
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

struct Vec5 {
    int k;                    // level 1..4 (1-indexed)
    std::array<int, 5> z;     // z[0..4], entries < k-1 are 0, z[4] >= 1
};

// ============================================================================
// Local landing box specification (8 unimodular copies of B5*, or 4 Li D4 copies)
// ============================================================================

struct LocalBoxSpec {
    bool enabled = false;
    bool use_amp_boxes = false;       // true: use @local-amp certified B9_abs + B13_WideD/C/Iso20
    bool pre_certified_13d = false;   // true if custom rad13_q alone already certify all d5 > 0
    std::array<i64, 13> rad13_q{};    // exact grid radii on the 13 coords (in units of 1/Q)
    i64 rad_d5_q = 0;                 // radius on d5 in units of 1/Q (used when !pre_certified_13d)
};

// Exact grid helper: (num * Q) / den with runtime exactness check!
inline i64 exact_grid_rat(i64 num, i64 den) {
    i128 prod = static_cast<i128>(num) * Q128;
    check_cond(den > 0 && (prod % den == 0), "exact_grid_rat not exact on Q grid");
    return static_cast<i64>(prod / den);
}

// Check if 9D box (or 9D prefix of 13D box) is contained in @local-amp's certified
// B9_full_mu5_absorption box (exact_d5_theory/certified_boxes.json).
// Returns copy index 0..3 (bit1=eta3==+1, bit0=eta4==+1) or -1.
template <std::size_t N>
int check_b9_abs_absorption(const std::array<i64, N>& lo, const std::array<i64, N>& hi,
                            bool enabled, i128 t_num, i128 t_den) {
    if (!enabled) return -1;
    // CRITICAL SAFETY GATE: ONLY valid for target >= 328125/32768!
    if (checked_mul_nonneg(t_num, T5_DEN) < checked_mul_nonneg(T5_NUM, t_den)) return -1;
    // Exact endpoints (all exact integers on Q = 15 * 2^18):
    static const i64 d23_lo = exact_grid_rat(187, 240);
    static const i64 d23_hi = exact_grid_rat(197, 240);
    static const i64 d4_lo  = exact_grid_rat(139, 240);
    static const i64 d4_hi  = exact_grid_rat(149, 240);
    static const i64 m_neg_half = -Q / 2;
    static const i64 m_neg_qtr  = -Q / 4;
    static const i64 m_pos_qtr  =  Q / 4;
    static const i64 m_pos_half =  Q / 2;
    static const i64 m_neg_7_16 = exact_grid_rat(-7, 16);

    if (lo[0] < d23_lo || hi[0] > d23_hi) return -1;
    if (lo[1] < d23_lo || hi[1] > d23_hi) return -1;
    if (lo[2] < d4_lo  || hi[2] > d4_hi)  return -1;
    if (lo[3] < m_neg_half || hi[3] > m_neg_qtr) return -1;
    if (lo[5] < m_neg_half || hi[5] > m_neg_7_16) return -1;
    if (lo[7] < m_neg_half || hi[7] > m_neg_7_16) return -1;
    if (lo[8] < m_neg_half || hi[8] > m_neg_7_16) return -1;

    int eta3_bit = -1;
    if (lo[4] >= m_neg_half && hi[4] <= m_neg_qtr) eta3_bit = 0;
    else if (lo[4] >= m_pos_qtr && hi[4] <= m_pos_half) eta3_bit = 1;
    if (eta3_bit < 0) return -1;

    int eta4_bit = -1;
    if (lo[6] >= m_neg_half && hi[6] <= m_neg_qtr) eta4_bit = 0;
    else if (lo[6] >= m_pos_qtr && hi[6] <= m_pos_half) eta4_bit = 1;
    if (eta4_bit < 0) return -1;

    return (eta3_bit << 1) | eta4_bit;
}

// Check if 13D box is contained in ANY of @local-amp's certified wide 13D landing boxes
// (B13_WideD, B13_WideC, B13_Isotropic_1_20 from exact_d5_theory/certified_boxes.json).
// Returns box_id >= 0 if absorbed (0..7 = WideD, 8..15 = WideC, 16..23 = Iso20), else -1.
int check_b13_amp_absorption(const Box13& b, bool enabled, i128 t_num, i128 t_den) {
    if (!enabled) return -1;
    if (checked_mul_nonneg(t_num, T5_DEN) < checked_mul_nonneg(T5_NUM, t_den)) return -1;
    if (b.lo[7] > 0) return -1; // mu42 <= 0 required

    struct AmpBox13 {
        i64 d23_lo, d23_hi, d4_lo, d4_hi;
        i64 rad_m21, rad_m31, rad_m32, rad_m41, rad_m42, rad_m43, rad_m53;
        i64 m54_lo, m54_hi;
    };
    static const std::array<AmpBox13, 3> BOXES = {{
        // 0: B13_WideD
        { exact_grid_rat(91, 120), exact_grid_rat(101, 120),
          exact_grid_rat(67, 120), exact_grid_rat(77, 120),
          Q/4, Q/4, Q/16, Q/4, Q/16, Q/8, Q/8,
          exact_grid_rat(-19, 48), exact_grid_rat(-13, 48) },
        // 1: B13_WideC
        { exact_grid_rat(123, 160), exact_grid_rat(133, 160),
          exact_grid_rat(91, 160),  exact_grid_rat(101, 160),
          Q/4, Q/4, Q/16, Q/4, Q/16, Q/8, Q/4,
          exact_grid_rat(-19, 48), exact_grid_rat(-13, 48) },
        // 2: B13_Isotropic_1_20
        { exact_grid_rat(3, 4),   exact_grid_rat(17, 20),
          exact_grid_rat(11, 20), exact_grid_rat(13, 20),
          Q/20, Q/20, Q/20, Q/20, Q/20, Q/20, Q/20,
          exact_grid_rat(-23, 60), exact_grid_rat(-17, 60) },
    }};

    const i64 nh = -Q / 2;
    const i64 ph =  Q / 2;
    // mu51, mu52 are FULL [-1/2, 1/2], already guaranteed by box domain!
    for (int bi = 0; bi < 3; ++bi) {
        const auto& ab = BOXES[bi];
        if (b.lo[0] < ab.d23_lo || b.hi[0] > ab.d23_hi) continue;
        if (b.lo[1] < ab.d23_lo || b.hi[1] > ab.d23_hi) continue;
        if (b.lo[2] < ab.d4_lo  || b.hi[2] > ab.d4_hi)  continue;
        if (b.lo[3] < nh || b.hi[3] > nh + ab.rad_m21)  continue;
        if (b.lo[5] < nh || b.hi[5] > nh + ab.rad_m32)  continue;
        if (b.lo[7] < nh || b.hi[7] > nh + ab.rad_m42)  continue;
        if (b.lo[8] < nh || b.hi[8] > nh + ab.rad_m43)  continue;
        if (b.lo[12] < ab.m54_lo || b.hi[12] > ab.m54_hi) continue;

        int e3 = -1;
        if (b.lo[4] >= nh && b.hi[4] <= nh + ab.rad_m31) e3 = 0;
        else if (b.lo[4] >= ph - ab.rad_m31 && b.hi[4] <= ph) e3 = 1;
        if (e3 < 0) continue;

        int e4 = -1;
        if (b.lo[6] >= nh && b.hi[6] <= nh + ab.rad_m41) e4 = 0;
        else if (b.lo[6] >= ph - ab.rad_m41 && b.hi[6] <= ph) e4 = 1;
        if (e4 < 0) continue;

        int s53 = -1;
        if (b.lo[11] >= nh && b.hi[11] <= nh + ab.rad_m53) s53 = 0;
        else if (b.lo[11] >= ph - ab.rad_m53 && b.hi[11] <= ph) s53 = 1;
        if (s53 < 0) continue;

        return bi * 8 + (e3 << 2) + (e4 << 1) + s53;
    }
    return -1;
}

// Exact coordinates of copy eta_idx in 0..7:
// bit 2 = (eta3 == +1), bit 1 = (eta4 == +1), bit 0 = (eta5 == +1).
inline std::array<i64, 13> champion_copy_q(int eta_idx) {
    const i64 d2 = (4 * Q) / 5;
    const i64 d3 = (4 * Q) / 5;
    const i64 d4 = (3 * Q) / 5;
    const i64 h  = Q / 2;
    const i64 m3 = -Q / 3;
    i64 m31 = (eta_idx & 4) ? h : -h;
    i64 m41 = (eta_idx & 2) ? h : -h;
    i64 m51 = (eta_idx & 1) ? h : -h;
    return {d2, d3, d4, -h, m31, -h, m41, -h, -h, m51, -h, -h, m3};
}

// ============================================================================
// Helper bounds on intervals over Q grid
// ============================================================================

inline void sq_bounds(i64 lo, i64 hi, i128& sq_lo, i128& sq_hi) {
    i128 a = static_cast<i128>(lo) * static_cast<i128>(lo);
    i128 b = static_cast<i128>(hi) * static_cast<i128>(hi);
    sq_hi = (a > b) ? a : b;
    if (lo <= 0 && hi >= 0) sq_lo = 0;
    else sq_lo = (a < b) ? a : b;
}

inline i64 abs_min_interval(i64 lo, i64 hi) {
    if (lo <= 0 && hi >= 0) return 0;
    i64 a = lo < 0 ? -lo : lo;
    i64 b = hi < 0 ? -hi : hi;
    return a < b ? a : b;
}

inline bool strictly_below_target(i128 val_scaled, i128 t_num, i128 t_den) {
    return checked_mul_nonneg(val_scaled, t_den) < checked_mul_nonneg(t_num, P_SCALE);
}

// ============================================================================
// Stage A: 4D Infeasibility, ICP Domain Contraction, M_3, and Psi_9^+
// ============================================================================

// Exact sound 4D HKZ infeasibility check.
// If `do_icp` is true, also tightens lo[0..2], hi[0..2] sound-outwardly (every discarded slice is proved HKZ-infeasible).
// Returns true iff the box is proved 4D HKZ-infeasible; writes witness index in `out_witness` (-1=KZ, 0..20=HKZ4_CONSTRAINTS).
template <std::size_t N>
bool check_and_contract_4d(std::array<i64, N>& lo, std::array<i64, N>& hi,
                           bool do_icp, int& out_witness) {
    // 6 Classical KZ inequalities (Li Eq. 4.1) + sound ICP tightening.
    auto check_and_tighten_kz = [&]() -> bool {
        // d2 >= 3/4
        if (4 * static_cast<i128>(hi[0]) < 3 * Q128) return true;
        // d3 >= 2/3
        if (3 * static_cast<i128>(hi[1]) < 2 * Q128) return true;
        // d4 >= 1/2
        if (2 * static_cast<i128>(hi[2]) < Q128) return true;
        // d3 >= 3/4 d2
        if (4 * static_cast<i128>(hi[1]) < 3 * static_cast<i128>(lo[0])) return true;
        // d4 >= 3/4 d3
        if (4 * static_cast<i128>(hi[2]) < 3 * static_cast<i128>(lo[1])) return true;
        // d4 >= 2/3 d2
        if (3 * static_cast<i128>(hi[2]) < 2 * static_cast<i128>(lo[0])) return true;

        if (do_icp) {
            i64 l1 = static_cast<i64>(floor_div_i128(3 * static_cast<i128>(lo[0]), 4));
            if (l1 > lo[1]) lo[1] = l1;
            i64 l2a = static_cast<i64>(floor_div_i128(3 * static_cast<i128>(lo[1]), 4));
            i64 l2b = static_cast<i64>(floor_div_i128(2 * static_cast<i128>(lo[0]), 3));
            if (l2a > lo[2]) lo[2] = l2a;
            if (l2b > lo[2]) lo[2] = l2b;

            i64 u1 = static_cast<i64>(ceil_div_i128(4 * static_cast<i128>(hi[2]), 3));
            if (u1 < hi[1]) hi[1] = u1;
            i64 u0a = static_cast<i64>(ceil_div_i128(4 * static_cast<i128>(hi[1]), 3));
            i64 u0b = static_cast<i64>(ceil_div_i128(3 * static_cast<i128>(hi[2]), 2));
            if (u0a < hi[0]) hi[0] = u0a;
            if (u0b < hi[0]) hi[0] = u0b;

            if (lo[0] > hi[0] || lo[1] > hi[1] || lo[2] > hi[2]) return true;
            // Re-check strict KZ after tightening
            if (4 * static_cast<i128>(hi[1]) < 3 * static_cast<i128>(lo[0])) return true;
            if (4 * static_cast<i128>(hi[2]) < 3 * static_cast<i128>(lo[1])) return true;
            if (3 * static_cast<i128>(hi[2]) < 2 * static_cast<i128>(lo[0])) return true;
        }
        return false;
    };

    if (check_and_tighten_kz()) { out_witness = -1; return true; }

    int passes = do_icp ? 2 : 1;
    for (int pass = 0; pass < passes; ++pass) {
        bool changed = false;
        const i128 d_lo[4] = {Q128, lo[0], lo[1], lo[2]};
        const i128 d_hi[4] = {Q128, hi[0], hi[1], hi[2]};

        for (int ci = 0; ci < static_cast<int>(HKZ4_CONSTRAINTS.size()); ++ci) {
            const auto& c = HKZ4_CONSTRAINTS[ci];
            int f = c.first - 1;
            i128 csq_hi[4] = {0, 0, 0, 0};
            i128 total_upper = 0;
            for (int j = f; j < 4; ++j) {
                i128 clo = Q128 * c.z[j];
                i128 chi = clo;
                for (int k = j + 1; k < 4; ++k) {
                    int zk = c.z[k];
                    if (zk == 0) continue;
                    int idx = MU_IDX_5[k][j];
                    if (zk > 0) {
                        clo += static_cast<i128>(zk) * lo[idx];
                        chi += static_cast<i128>(zk) * hi[idx];
                    } else {
                        clo += static_cast<i128>(zk) * hi[idx];
                        chi += static_cast<i128>(zk) * lo[idx];
                    }
                }
                i128 a = clo * clo;
                i128 e = chi * chi;
                csq_hi[j] = (a > e) ? a : e;
                if (j == f) {
                    i128 diff = csq_hi[j] - Q2;
                    total_upper = checked_add(total_upper, (diff >= 0 ? d_hi[j] : d_lo[j]) * diff);
                } else {
                    total_upper = checked_add(total_upper, checked_mul_nonneg(d_hi[j], csq_hi[j]));
                }
            }
            if (total_upper < 0) {
                out_witness = ci;
                return true;
            }

            if (do_icp && csq_hi[f] < Q2) {
                // Constraint is: d_f * (Q^2 - csq_hi[f]) <= sum_{m>f} d_m * csq_hi[m]
                // 1) Upper bound on d_f (for f >= 1, i.e., coord f-1 in {0,1,2}):
                i128 denom_f = Q2 - csq_hi[f]; // > 0
                i128 rhs_sum = 0;
                for (int m = f + 1; m < 4; ++m) {
                    rhs_sum = checked_add(rhs_sum, checked_mul_nonneg(d_hi[m], csq_hi[m]));
                }
                if (f >= 1) {
                    if (d_lo[f] * denom_f > rhs_sum) { out_witness = ci; return true; }
                    i64 u_new = static_cast<i64>(ceil_div_i128(rhs_sum, denom_f));
                    if (u_new < hi[f - 1]) {
                        hi[f - 1] = u_new;
                        changed = true;
                        if (lo[f - 1] > hi[f - 1]) { out_witness = ci; return true; }
                    }
                }
                // 2) Lower bound on each d_j (j > f) with csq_hi[j] > 0:
                //    d_j * csq_hi[j] >= d_lo[f] * (Q^2 - csq_hi[f]) - sum_{m>f, m!=j} d_hi[m] * csq_hi[m]
                i128 lhs_min = checked_mul_nonneg(d_lo[f], denom_f);
                for (int j = f + 1; j < 4; ++j) {
                    if (csq_hi[j] == 0) continue;
                    i128 other = rhs_sum - checked_mul_nonneg(d_hi[j], csq_hi[j]);
                    if (lhs_min > other) {
                        i128 need = lhs_min - other;
                        if (d_hi[j] * csq_hi[j] < need) { out_witness = ci; return true; }
                        i64 l_new = static_cast<i64>(floor_div_i128(need, csq_hi[j]));
                        if (l_new > lo[j - 1]) {
                            lo[j - 1] = l_new;
                            changed = true;
                            if (lo[j - 1] > hi[j - 1]) { out_witness = ci; return true; }
                        }
                    }
                }
            }
        }
        if (do_icp && changed) {
            if (check_and_tighten_kz()) { out_witness = -1; return true; }
        } else {
            break;
        }
    }
    return false;
}

// Helper for exact 3D suffix lower bound M_3(d3, d4, |mu43|) <= d5.
inline i128 h_floor_p(i128 d4_p, i128 R_p) {
    check_cond(d4_p > 0 && R_p >= 0, "h_floor_p domain");
    if (R_p <= d4_p) return (3 * d4_p) / 4;
    if (R_p >= 2 * d4_p) return d4_p;
    i128 den = 4 * d4_p;
    i128 sq = checked_mul_nonneg(R_p, R_p);
    i128 sub_ceil = (sq + den - 1) / den;
    return (R_p > sub_ceil) ? (R_p - sub_ceil) : 0;
}

template <std::size_t N>
i128 box_M3_lower_p(const std::array<i64, N>& lo, const std::array<i64, N>& hi) {
    const i128 d3_lo = lo[1];
    const i128 d4_lo = lo[2];
    const i128 d4_hi = hi[2];
    const i128 a_lo  = abs_min_interval(lo[8], hi[8]);

    check_cond(4 * d4_hi >= 3 * d3_lo, "box_M3_lower_p KZ precondition");
    check_cond(a_lo >= 0 && 2 * a_lo <= Q128, "box_M3_lower_p a_lo range");

    const i128 d3_lo_p = floor_div_p(d3_lo, Q128);
    const i128 d4_lo_p = floor_div_p(d4_lo, Q128);
    const i128 den_4Q3 = 4 * Q2 * Q128;

    i128 q_minus_2a = Q128 - 2 * a_lo;
    i128 r1_num = checked_mul_nonneg(d3_lo, 4 * Q2 - q_minus_2a * q_minus_2a);
    i128 R1_p = floor_div_p(r1_num, den_4Q3);
    i128 A_p = h_floor_p(d4_lo_p, R1_p);

    i128 q_minus_a = Q128 - a_lo;
    i128 b_term1 = checked_mul_nonneg(d3_lo, 4 * Q2 - q_minus_a * q_minus_a);
    i128 b_term2 = checked_mul_nonneg(Q2, d4_hi);
    i128 B_p = (b_term1 > b_term2) ? floor_div_p(b_term1 - b_term2, den_4Q3) : 0;

    i128 u2_p = 0;
    if (d4_hi < d3_lo) {
        i128 diff = d3_lo - d4_hi;
        i128 X = checked_mul_nonneg(diff, P_SCALE * P_SCALE) / d3_lo;
        u2_p = isqrt_floor_i128(X);
        check_cond(2 * u2_p <= P_SCALE, "u2_p > 1/2");
    }
    i128 a_lo_p = floor_div_p(a_lo, Q128);
    i128 rem_p = P_SCALE - a_lo_p - u2_p;
    if (rem_p < 0) rem_p = 0;
    i128 rem_sq_p = mul_up_nonneg(rem_p, rem_p);
    i128 one_minus_rem_sq_p = (rem_sq_p >= P_SCALE) ? 0 : (P_SCALE - rem_sq_p);
    i128 R2_p = mul_dn_nonneg(d3_lo_p, one_minus_rem_sq_p);
    i128 C_p = h_floor_p(d4_lo_p, R2_p);

    return std::min({A_p, B_p, C_p});
}

inline i128 eval_delta4_up(i128 d2, i128 d3, i128 d4,
                           i128 s21, i128 s31, i128 s32,
                           i128 s41, i128 s42, i128 s43) {
    i128 f2_den = Q128 * d2;
    i128 f2 = ceil_div_p(f2_den + s21, f2_den);

    i128 f3_den = Q2 * d3;
    i128 f3 = ceil_div_p(f3_den + Q128 * s31 + d2 * s32, f3_den);

    i128 f4_den = Q2 * d4;
    i128 f4 = ceil_div_p(f4_den + Q128 * s41 + d2 * s42 + d3 * s43, f4_den);

    return mul_up_nonneg(mul_up_nonneg(f2, f3), f4);
}

// Exact upper bound on Delta(B_4) over a 9D box (for 4D Li calibration).
i128 delta4_box_upper(const Box9& b) {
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
    const i128 d4_lo  = b.lo[2];
    i128 best = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            i128 v = eval_delta4_up(d2s[i2], d3s[i3], d4_lo,
                                    s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43_hi);
            if (v > best) best = v;
        }
    }
    return best;
}

// Generalized exact sound coupled upper bound on Delta(B_5) given:
//   - 4D box (lo[0..8], hi[0..8])
//   - Upper bounds s51_hi, s52_hi, s53_hi, s54_hi on mu5j^2 * Q^2 (pass Q^2/4 for pure 9D!)
//   - Lower bound d5_extra_p on d5 * 2^P_SHIFT (pass 0 for pure 9D, or upgraded 13D d5_lb!)
// Also returns the 8 precomputed d4_corners and delta4_hi and M_lo_p via out-params if desired.
template <std::size_t N>
i128 coupled_psi_upper(const std::array<i64, N>& lo, const std::array<i64, N>& hi,
                       i128 s51_hi, i128 s52_hi, i128 s53_hi, i128 s54_hi,
                       i128 d5_extra_p,
                       i128* out_m_lo_p = nullptr,
                       i128* out_delta4_hi = nullptr,
                       i128 (*out_d4_corners)[2][2] = nullptr) {
    i128 s21_lo, s21_hi, s31_lo, s31_hi, s32_lo, s32_hi;
    i128 s41_lo, s41_hi, s42_lo, s42_hi, s43_lo, s43_hi;
    sq_bounds(lo[3], hi[3], s21_lo, s21_hi);
    sq_bounds(lo[4], hi[4], s31_lo, s31_hi);
    sq_bounds(lo[5], hi[5], s32_lo, s32_hi);
    sq_bounds(lo[6], hi[6], s41_lo, s41_hi);
    sq_bounds(lo[7], hi[7], s42_lo, s42_hi);
    sq_bounds(lo[8], hi[8], s43_lo, s43_hi);

    const i128 d2_lo = lo[0], d2_hi = hi[0];
    const i128 d3_lo = lo[1], d3_hi = hi[1];
    const i128 d4_lo = lo[2], d4_hi = hi[2];
    const i128 d2s[2] = {d2_lo, d2_hi};
    const i128 d3s[2] = {d3_lo, d3_hi};
    const i128 d4s[2] = {d4_lo, d4_hi};
    const i128 s43s[2] = {s43_lo, s43_hi};

    // Lower bound on d5 * 2^P_SHIFT: KZ, M_3, Q4(0,1), and d5_extra_p.
    const i128 M_lo_12 = std::max({6 * d2_lo, 8 * d3_lo, 9 * d4_lo});
    i128 M_lo_p = floor_div_p(M_lo_12, 12 * Q128);
    i128 m3_p = box_M3_lower_p(lo, hi);
    if (m3_p > M_lo_p) M_lo_p = m3_p;
    // Q4(0,1): d5 >= (1 - s54_hi / Q^2) * d4_lo
    if (s54_hi < Q2) {
        i128 q4_p = floor_div_p(checked_mul_nonneg(d4_lo, Q2 - s54_hi), Q2 * Q128);
        if (q4_p > M_lo_p) M_lo_p = q4_p;
    }
    if (d5_extra_p > M_lo_p) M_lo_p = d5_extra_p;
    check_cond(M_lo_p > 0, "M_lo_p <= 0");
    if (out_m_lo_p) *out_m_lo_p = M_lo_p;

    // Precompute delta4 at the 8 (d2, d3, d4) corners with s = s_hi.
    i128 d4_corners[2][2][2];
    i128 delta4_hi = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 v = eval_delta4_up(d2s[i2], d3s[i3], d4s[i4],
                                        s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43_hi);
                d4_corners[i2][i3][i4] = v;
                if (out_d4_corners) out_d4_corners[i2][i3][i4] = v;
                if (i4 == 0 && v > delta4_hi) delta4_hi = v;
            }
        }
    }
    if (delta4_hi > D4_EXACT_UP) delta4_hi = D4_EXACT_UP;
    if (out_delta4_hi) *out_delta4_hi = delta4_hi;

    // Helper: Q^2 * N5_hi(d2, d3, d4) scaled by Q:
    //   N5_hi(d2,d3,d4) = (Q * s51_hi + d2 * s52_hi + d3 * s53_hi + d4 * s54_hi) / Q^3.
    auto N5_q3 = [&](i128 d2, i128 d3, i128 d4) -> i128 {
        return Q128 * s51_hi + d2 * s52_hi + d3 * s53_hi + d4 * s54_hi;
    };
    const i128 Q3 = Q2 * Q128;

    // ------------------------------------------------------------------
    // Branch 1: Delta(B_4) * (1 + N5 / d5) using d5 >= d2/2, 2d3/3, (1-s54)d4, M_lo_p
    // ------------------------------------------------------------------
    // 1a: d5 >= d2 / 2
    i128 b1a_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 den = Q2 * d2s[i2];
                i128 num = den + 2 * N5_q3(d2s[i2], d3s[i3], d4s[i4]);
                i128 u1a = ceil_div_p(num, den);
                i128 val = mul_up_nonneg(d4_corners[i2][i3][i4], u1a);
                if (val > b1a_raw) b1a_raw = val;
            }
        }
    }
    // 1b: d5 >= 2 d3 / 3
    i128 b1b_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 den = 2 * Q2 * d3s[i3];
                i128 num = den + 3 * N5_q3(d2s[i2], d3s[i3], d4s[i4]);
                i128 u1b = ceil_div_p(num, den);
                i128 val = mul_up_nonneg(d4_corners[i2][i3][i4], u1b);
                if (val > b1b_raw) b1b_raw = val;
            }
        }
    }
    // 1c: d5 >= (1 - s54_hi/Q^2) d4 (dominates 3d4/4 since s54_hi <= Q^2/4!)
    //     Note: 1 + (N5_3 + d4*s54_hi)/((Q^2 - s54_hi)*d4) is strictly decreasing & convex in d4 => d4 = d4_lo!
    i128 b1c_raw = 0;
    {
        i128 c4_fac = Q2 - s54_hi; // >= 3 Q^2 / 4 > 0
        // denom = c4_fac * d4_lo * Q; num = denom + Q^2 * N5_q3(...) -> Wait: avoid Q^5!
        // Simplify: N5 / ((1 - s54/Q^2) d4) = (Q*s51 + d2*s52 + d3*s53 + d4*s54) / (Q * d4 * (Q^2 - s54))?
        // Check units: N5 = N5_q3 / Q^3.  (1 - s54/Q^2) d4 = ((Q^2 - s54) * d4) / Q^3.
        // So Q^3 cancels IDENTICALLY! Ratio is N5_q3 / ((Q^2 - s54_hi) * d4_lo)!
        i128 den = checked_mul_nonneg(c4_fac, d4_lo); // ~ 2^44 * 2^23 = 2^67
        for (int i2 = 0; i2 < 2; ++i2) {
            for (int i3 = 0; i3 < 2; ++i3) {
                i128 num = den + N5_q3(d2s[i2], d3s[i3], d4_lo);
                i128 u1c = ceil_div_p(num, den); // num * 2^30 ~ 2^98 << 2^127!
                i128 val = mul_up_nonneg(d4_corners[i2][i3][0], u1c);
                if (val > b1c_raw) b1c_raw = val;
            }
        }
    }
    // 1e: Coupled Delta * (1 + N5 / M_lo_p), separately convex in (d2, d3, d4)!
    //     N5 / M_lo = (N5_q3 / Q^3) / (M_lo_p / 2^P) = (N5_q3 * 2^P) / (Q^3 * M_lo_p).
    //     To keep denominator < 2^97 (so num * 2^P doesn't overflow i128!), compute N5_p first!
    //     N5_up_p = ceil(N5_q3 * 2^P / Q^3) -> N5_q3 <= 2^68, N5_q3 * 2^30 <= 2^98 << 2^127!
    //     Then u1e = P_SCALE + ceil(N5_up_p * 2^P / M_lo_p) -> N5_up_p <= 2^33, * 2^30 <= 2^63!
    i128 b1e_raw = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                i128 n5_p = ceil_div_p(N5_q3(d2s[i2], d3s[i3], d4s[i4]), Q3);
                i128 u1e = P_SCALE + ceil_div_p(n5_p, M_lo_p);
                i128 val = mul_up_nonneg(d4_corners[i2][i3][i4], u1e);
                if (val > b1e_raw) b1e_raw = val;
            }
        }
    }
    // 1d: Decoupled with D4_EXACT_UP cap
    i128 n5_hi_p = ceil_div_p(N5_q3(d2_hi, d3_hi, d4_hi), Q3);
    i128 u1d_p = P_SCALE + ceil_div_p(n5_hi_p, M_lo_p);
    i128 b1d = mul_up_nonneg(delta4_hi, u1d_p);

    i128 best_ub = std::min({b1a_raw, b1b_raw, b1c_raw, b1d, b1e_raw});

    // ------------------------------------------------------------------
    // Branch 2: Delta(B_4) * U_2(B_4, mu51, mu52) = A_2 + Delta(B_4) * (s51 + d2 s52) / d5
    // ------------------------------------------------------------------
    auto eval_A2_up = [&](i128 d2, i128 d3, i128 s43) -> i128 {
        i128 f2 = ceil_div_p(Q128 * d2 + s21_hi, Q128 * d2);
        i128 f3 = ceil_div_p(Q2 * d3 + Q128 * s31_hi + d2 * s32_hi, Q2 * d3);
        i128 f23 = mul_up_nonneg(f2, f3);
        i128 g4_den = Q2 * d4_lo + d3 * s43;
        i128 g4 = ceil_div_p(g4_den + Q128 * s41_hi + d2 * s42_hi, g4_den);
        return mul_up_nonneg(D3_EXACT_UP, mul_up_nonneg(f23, g4));
    };

    i128 b2a_raw = 0, b2b_raw = 0, b2c_raw = 0, b2m_raw = 0;
    i128 c4_fac = Q2 - s54_hi;
    for (int i2 = 0; i2 < 2; ++i2) {
        i128 d2 = d2s[i2];
        i128 s12_q3 = Q128 * s51_hi + d2 * s52_hi;
        i128 s12_p  = ceil_div_p(s12_q3, Q3);
        i128 fac_a  = ceil_div_p(2 * s12_q3, Q2 * d2);
        i128 fac_c  = ceil_div_p(s12_q3, checked_mul_nonneg(c4_fac, d4_lo));
        i128 fac_m  = ceil_div_p(s12_p, M_lo_p);
        for (int i3 = 0; i3 < 2; ++i3) {
            i128 d3 = d3s[i3];
            i128 fac_b = ceil_div_p(3 * s12_q3, 2 * Q2 * d3);
            for (int is = 0; is < 2; ++is) {
                i128 s43 = s43s[is];
                i128 a2 = eval_A2_up(d2, d3, s43);
                i128 del = (is == 1)
                    ? d4_corners[i2][i3][0]
                    : eval_delta4_up(d2, d3, d4_lo,
                                     s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43);
                i128 va = checked_add(a2, mul_up_nonneg(del, fac_a));
                i128 vb = checked_add(a2, mul_up_nonneg(del, fac_b));
                i128 vc = checked_add(a2, mul_up_nonneg(del, fac_c));
                i128 vm = checked_add(a2, mul_up_nonneg(del, fac_m));
                if (va > b2a_raw) b2a_raw = va;
                if (vb > b2b_raw) b2b_raw = vb;
                if (vc > b2c_raw) b2c_raw = vc;
                if (vm > b2m_raw) b2m_raw = vm;
            }
        }
    }
    i128 a2_max_d2 = std::max(eval_A2_up(d2_lo, d3_lo, s43_lo),
                              eval_A2_up(d2_hi, d3_lo, s43_lo));
    i128 g4_cap_den = Q2 * d4_lo + d3_lo * s43_lo;
    i128 g4_cap = ceil_div_p(g4_cap_den + Q128 * s41_hi + d2_hi * s42_hi, g4_cap_den);
    i128 a2_hi = std::min(a2_max_d2, mul_up_nonneg(D3_SQ_UP, g4_cap));
    i128 s12_hi_p = ceil_div_p(Q128 * s51_hi + d2_hi * s52_hi, Q3);
    i128 b2_dec = checked_add(a2_hi, mul_up_nonneg(delta4_hi, ceil_div_p(s12_hi_p, M_lo_p)));

    best_ub = std::min({best_ub, b2a_raw, b2b_raw, b2c_raw, b2m_raw, b2_dec});

    // ------------------------------------------------------------------
    // Branch 3: Delta(B_4) * U_3(B_4, mu51) = A_3 + Delta(B_4) * s51 / d5
    // ------------------------------------------------------------------
    i128 a3_f2 = ceil_div_p(Q128 * d2_lo + s21_hi, Q128 * d2_lo);
    i128 a3_f3_den = Q2 * d3_lo + d2_lo * s32_lo;
    i128 a3_f3 = ceil_div_p(a3_f3_den + Q128 * s31_hi, a3_f3_den);
    i128 a3_f4_den = Q2 * d4_lo + d2_lo * s42_lo + d3_lo * s43_lo;
    i128 a3_f4 = ceil_div_p(a3_f4_den + Q128 * s41_hi, a3_f4_den);
    i128 a3_hi = mul_up_nonneg(D4_EXACT_UP, mul_up_nonneg(a3_f2, mul_up_nonneg(a3_f3, a3_f4)));
    i128 s51_p = ceil_div_p(s51_hi, Q2);
    i128 b3 = checked_add(a3_hi, mul_up_nonneg(delta4_hi, ceil_div_p(s51_p, M_lo_p)));

    best_ub = std::min(best_ub, b3);
    return best_ub;
}

// Pure 9D Psi_9^+(B_4) wrapper.
inline i128 psi9plus_box_upper(const Box9& b) {
    const i128 q2_4 = Q2 / 4;
    return coupled_psi_upper(b.lo, b.hi, q2_4, q2_4, q2_4, q2_4, 0);
}

// Heuristic midpoint evaluation of Psi_9^+(mid) ONLY for deciding whether to split 9D or lift to 13D.
// NEVER used to prune!
i128 eval_psi9plus_midpoint_heuristic(const Box9& b) {
    std::array<i64, 9> pt;
    for (int i = 0; i < 9; ++i) pt[i] = b.lo[i] + (b.hi[i] - b.lo[i]) / 2;
    std::array<i64, 9> slo = pt, shi = pt;
    int dummy_w = 0;
    if (check_and_contract_4d(slo, shi, false, dummy_w)) return -1;
    const i128 q2_4 = Q2 / 4;
    return coupled_psi_upper(pt, pt, q2_4, q2_4, q2_4, q2_4, 0);
}

// ============================================================================
// Stage B2: Exact 5D Projected-SVP Vector Evaluation, Babai Midpoint Oracle,
//           (P, R) mu54-Elimination, and Separate-Convexity Phi_{k,z}
// ============================================================================

struct Vec5Eval {
    Vec5 v;
    std::array<i128, 5> csq_hi{}; // c_m^2 * Q^2 upper bound for m = k-1..3
    i128 d5_lb_p = 0;             // exact floor lower bound on d5 * 2^P_SHIFT
    i128 P_lb_p  = 0;             // for z5=1, z4=0, k<=3: floor LB on (d5 + b^2 d4) * 2^P_SHIFT
    i128 R_lb_p  = 0;             // for z5=1, z4=1, k<=3: floor LB on (d5 + (1-b)^2 d4) * 2^P_SHIFT
    bool valid_convex = false;    // D_min > 0 (valid for 8-corner separate convexity Phi_{k,z})
};

inline Vec5Eval eval_vec5_on_box(const Box13& b, const Vec5& v) {
    Vec5Eval res;
    res.v = v;
    const int f = v.k - 1; // 0..3
    const i128 z5_sq = static_cast<i128>(v.z[4]) * v.z[4];
    const i128 d_lo[4] = {Q128, b.lo[0], b.lo[1], b.lo[2]};
    const i128 d_hi[4] = {Q128, b.hi[0], b.hi[1], b.hi[2]};

    for (int m = f; m < 4; ++m) {
        i128 clo = Q128 * v.z[m];
        i128 chi = clo;
        for (int i = m + 1; i < 5; ++i) {
            int zi = v.z[i];
            if (zi == 0) continue;
            int idx = MU_IDX_5[i][m];
            if (zi > 0) {
                clo += static_cast<i128>(zi) * b.lo[idx];
                chi += static_cast<i128>(zi) * b.hi[idx];
            } else {
                clo += static_cast<i128>(zi) * b.hi[idx];
                chi += static_cast<i128>(zi) * b.lo[idx];
            }
        }
        i128 a = clo * clo;
        i128 e = chi * chi;
        res.csq_hi[m] = (a > e) ? a : e;
    }

    if (res.csq_hi[f] >= Q2) return res;

    // Exact numerator of Q^3 * D_min = d_lo[f]*(Q^2 - csq_hi[f]) - sum_{m=f+1}^3 d_hi[m]*csq_hi[m]
    const i128 Q3 = Q2 * Q128;
    i128 term_f = checked_mul_nonneg(d_lo[f], Q2 - res.csq_hi[f]);

    // First sum m = f+1 .. 2 (independent of d4 and mu54!)
    i128 sub_02 = 0;
    for (int m = f + 1; m < 3; ++m) {
        sub_02 = checked_add(sub_02, checked_mul_nonneg(d_hi[m], res.csq_hi[m]));
    }
    if (v.z[4] == 1 && f <= 2 && term_f > sub_02) {
        i128 pr_p = floor_div_p(term_f - sub_02, Q3);
        if (v.z[3] == 0) res.P_lb_p = pr_p;
        else if (v.z[3] == 1) res.R_lb_p = pr_p;
    }

    i128 sub_all = sub_02;
    if (f < 3) {
        sub_all = checked_add(sub_all, checked_mul_nonneg(d_hi[3], res.csq_hi[3]));
    }
    if (term_f > sub_all) {
        res.valid_convex = true;
        i128 d_min = term_f - sub_all;
        res.d5_lb_p = floor_div_p(d_min, checked_mul_nonneg(Q3, z5_sq));
    }
    return res;
}

// Exact separate-convexity 8-corner evaluation of Phi_{k,z}(d2, d3, d4) for a valid Vec5Eval (D_min > 0).
// Proved separately convex in each of d2, d3, d4 (Theorem in architecture notes).
inline i128 eval_phi_convex_8corners(const Box13& b, const Vec5Eval& ev,
                                     i128 s51_hi, i128 s52_hi, i128 s53_hi, i128 s54_hi,
                                     const i128 d4_corners[2][2][2]) {
    check_cond(ev.valid_convex, "eval_phi_convex_8corners requires valid_convex");
    const int f = ev.v.k - 1;
    const i128 z5_sq = static_cast<i128>(ev.v.z[4]) * ev.v.z[4];
    const i128 d2s[2] = {b.lo[0], b.hi[0]};
    const i128 d3s[2] = {b.lo[1], b.hi[1]};
    const i128 d4s[2] = {b.lo[2], b.hi[2]};
    const i128 one_minus_cf = Q2 - ev.csq_hi[f]; // > 0

    i128 max_val = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                const i128 ds[4] = {Q128, d2s[i2], d3s[i3], d4s[i4]};
                i128 D_q3 = checked_mul_nonneg(ds[f], one_minus_cf);
                for (int m = f + 1; m < 4; ++m) {
                    D_q3 -= checked_mul_nonneg(ds[m], ev.csq_hi[m]);
                }
                check_cond(D_q3 > 0, "Phi corner D_q3 <= 0");
                i128 N5_q3 = Q128 * s51_hi + d2s[i2] * s52_hi + d3s[i3] * s53_hi + d4s[i4] * s54_hi;
                // F5 = 1 + z5^2 * N5_q3 / D_q3
                // Check headroom: N5_q3 <= 2^68, z5^2 <= 4 => num <= 2^70; * 2^30 <= 2^100 << 2^127!
                i128 f5_p = P_SCALE + ceil_div_p(checked_mul_nonneg(z5_sq, N5_q3), D_q3);
                i128 val = mul_up_nonneg(d4_corners[i2][i3][i4], f5_p);
                if (val > max_val) max_val = val;
            }
        }
    }
    return max_val;
}

// Exact closed-form mu54-eliminated (P, R) coupled bound (quasiconvexity in b = -mu54 in [b_lo, b_hi]).
// Computes BOTH:
//   - out_d5_pr_lb_p : exact floor LB on d5 * 2^P_SHIFT over b in [b_lo, b_hi]
//   - return value   : exact upper bound on Delta(B_5) * 2^P_SHIFT over b in [b_lo, b_hi] (or I128_MAX_VAL if invalid)
inline i128 eval_pr_mu54_eliminated(const Box13& b, i128 P_in_p, i128 R_in_p,
                                    i128 s51_hi, i128 s52_hi, i128 s53_hi,
                                    const i128 d4_corners[2][2][2],
                                    i128& out_d5_pr_lb_p) {
    out_d5_pr_lb_p = 0;
    // b = -mu54 in [b_lo, b_hi] subset [0, 1/2]
    const i128 b_lo_q = -b.hi[12];
    const i128 b_hi_q = -b.lo[12];
    check_cond(b_lo_q >= 0 && 2 * b_hi_q <= Q128 && b_lo_q <= b_hi_q, "b=-mu54 range");

    // Exact free upgrade: (1 - b^2)*d4 >= (d4_lo + b_lo^2 * (d4_hi - d4_lo)) - b^2 * d4_hi.
    const i128 d4_lo = b.lo[2];
    const i128 d4_hi = b.hi[2];
    const i128 d4_diff = d4_hi - d4_lo;
    i128 P_q4_p = floor_div_p(d4_lo * Q2 + b_lo_q * b_lo_q * d4_diff, Q2 * Q128);
    i128 P_p = std::max(P_in_p, P_q4_p);
    i128 R_p = R_in_p;
    // Upper bound on d4 in units of 2^-P_SHIFT:
    i128 D4_hi_p = ceil_div_p(d4_hi, Q128);
    // Exact bounds on b_lo, b_hi in units of 2^-P_SHIFT:
    // Note b_lo_p <= b_lo <= b <= b_hi <= b_hi_p:
    i128 b_lo_dn_p = floor_div_p(b_lo_q, Q128);
    i128 b_hi_up_p = ceil_div_p(b_hi_q, Q128);

    // Wait: we want exact sound upper bound on max_{b in [b_lo, b_hi]} (S + D4 * b^2) / max(P - D4*b^2, R - D4*(1-b)^2),
    // where P_p / 2^P <= P, R_p / 2^P <= R, D4_hi_p / 2^P >= d4.
    // All quantities P_p, R_p, D4_hi_p, b_lo_dn_p, b_hi_up_p are fixed exact rationals (denominators 2^P)!
    // By monotonicity:
    //   S + d4 * b^2 <= S_ub + (D4_hi_p/2^P) * b^2
    //   P_true - d4 * b^2 >= (P_p/2^P) - (D4_hi_p/2^P) * b^2
    //   R_true - d4 * (1-b)^2 >= (R_p/2^P) - (D4_hi_p/2^P) * (1-b)^2
    //   [b_lo, b_hi] subset [b_lo_dn_p/2^P, b_hi_up_p/2^P].
    // So the EXACT quasiconvexity theorem applies DIRECTLY to the fixed rational constants (P_p, R_p, D4_hi_p)
    // on [b_lo_dn_p/2^P, b_hi_up_p/2^P]!!
    //
    // Crossing point: b* = (D4_hi_p + P_p - R_p) / (2 * D4_hi_p).
    i128 num_bstar = checked_add(D4_hi_p, checked_sub(P_p, R_p));
    i128 den_bstar = checked_mul_nonneg(2, D4_hi_p);

    // Determine whether b* <= b_lo, b* >= b_hi, or strictly inside.
    // Compare num_bstar / den_bstar against b_lo_dn_p / P_SCALE and b_hi_up_p / P_SCALE.
    bool le_blo = checked_mul(num_bstar, P_SCALE) <= checked_mul(b_lo_dn_p, den_bstar);
    bool ge_bhi = checked_mul(num_bstar, P_SCALE) >= checked_mul(b_hi_up_p, den_bstar);

    // Helper: evaluate exact lower bound on d5_PR(b_val_p) and upper bound on F5_PR(S_p, b_val_p) at an endpoint b_val_p.
    auto eval_endpoint_d5_dn = [&](i128 b_p) -> i128 {
        i128 bsq_up = mul_up_nonneg(b_p, b_p);
        i128 omb_p  = P_SCALE - b_p;
        i128 ombsq_up = mul_up_nonneg(omb_p, omb_p);
        i128 v1 = P_p - mul_up_nonneg(D4_hi_p, bsq_up);
        i128 v2 = R_p - mul_up_nonneg(D4_hi_p, ombsq_up);
        return std::max(v1, v2);
    };

    // Minimum of d5_PR(b) over [b_lo, b_hi] is attained at b_mid = clamp(b*, b_lo, b_hi)!
    i128 d5_mid_dn = 0;
    if (le_blo) {
        d5_mid_dn = eval_endpoint_d5_dn(b_lo_dn_p);
    } else if (ge_bhi) {
        d5_mid_dn = eval_endpoint_d5_dn(b_hi_up_p);
    } else {
        // Exact rational crossing value: d5* = (4 * D4 * P - (D4 + P - R)^2) / (4 * D4)
        // Here D4, P, R are scaled by 2^P, so numerator is scaled by 2^(2P), denominator by 2^P => result scaled by 2^P!
        i128 four_d4 = checked_mul_nonneg(4, D4_hi_p);
        i128 t1 = checked_mul_nonneg(four_d4, P_p);
        i128 t2 = checked_mul(num_bstar, num_bstar);
        if (t1 > t2) {
            d5_mid_dn = floor_div_i128(t1 - t2, four_d4);
        }
    }
    if (d5_mid_dn <= 0) return I128_MAX_VAL;
    out_d5_pr_lb_p = d5_mid_dn;

    // Now compute exact upper bound on max_{b in [b_lo, b_hi]} Delta_4 * (1 + (S(d2,d3) + D4 b^2) / d5_PR(b)).
    // For fixed b in {b_mid, b_hi}, Delta_4(d2,d3,d4_lo) * (1 + (S(d2,d3) + D4 b^2)/d5_PR(b)) is
    // separately convex in (d2, d3)! (Only 4 corners of (d2, d3)!)
    const i128 Q3 = Q2 * Q128;
    const i128 d2s[2] = {b.lo[0], b.hi[0]};
    const i128 d3s[2] = {b.lo[1], b.hi[1]};

    auto eval_ratio_up_at_endpoint = [&](i128 S_p, i128 b_p, i128 d5_dn) -> i128 {
        i128 bsq_up = mul_up_nonneg(b_p, b_p);
        i128 num_p = checked_add(S_p, mul_up_nonneg(D4_hi_p, bsq_up));
        return P_SCALE + ceil_div_p(num_p, d5_dn);
    };

    i128 d5_bhi_dn = eval_endpoint_d5_dn(b_hi_up_p);
    if (d5_bhi_dn <= 0) return I128_MAX_VAL;

    i128 best_4c = 0;
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            i128 S_q3 = Q128 * s51_hi + d2s[i2] * s52_hi + d3s[i3] * s53_hi;
            i128 S_p  = ceil_div_p(S_q3, Q3);

            // Candidate 1: b = b_hi
            i128 f5_hi = eval_ratio_up_at_endpoint(S_p, b_hi_up_p, d5_bhi_dn);

            // Candidate 2: b = b_mid
            i128 f5_mid = 0;
            if (le_blo) {
                f5_mid = eval_ratio_up_at_endpoint(S_p, b_lo_dn_p, d5_mid_dn);
            } else if (ge_bhi) {
                f5_mid = f5_hi;
            } else {
                // Exact crossing ratio: 1 + (4 D4 S + (D4 + P - R)^2) / (4 D4 P - (D4 + P - R)^2)
                i128 four_d4 = checked_mul_nonneg(4, D4_hi_p);
                i128 num_bstar_sq = checked_mul(num_bstar, num_bstar);
                i128 den_exact = checked_mul_nonneg(four_d4, P_p) - num_bstar_sq; // > 0 (since d5_mid_dn > 0)
                check_cond(den_exact > 0, "PR crossing den_exact <= 0");
                i128 num_exact = checked_add(checked_mul_nonneg(four_d4, S_p), num_bstar_sq);
                // Scale headroom: four_d4 ~ 2^33, S_p ~ 2^32 => num_exact ~ 2^65; * 2^30 ~ 2^95 << 2^127!
                f5_mid = P_SCALE + ceil_div_p(num_exact, den_exact);
            }

            i128 f5_max = (f5_mid > f5_hi) ? f5_mid : f5_hi;
            i128 val = mul_up_nonneg(d4_corners[i2][i3][0], f5_max);
            if (val > best_4c) best_4c = val;
        }
    }
    return best_4c;
}

// Exact unwrapped linear-in-(d2,d3,d4) monotonicity cut for any z5=1 vector (k,z) (from @local-amp):
// Given delta4_hi < T, let T_eff_dn <= T/delta4_hi - 1.
// Check if max_{d2,d3,d4} (N5 - T_eff_dn * L_{k,z}) < 0.
// Automatically guarantees L_{k,z} > 0 and Delta(B_5) < T with ZERO d_k wrapping!
inline bool eval_unwrapped_monotonicity_prunes(const Box13& b, const Vec5Eval& ev,
                                               i128 s51_hi, i128 s52_hi, i128 s53_hi, i128 s54_hi,
                                               i128 t_eff_dn_p) {
    if (ev.v.z[4] != 1 || t_eff_dn_p <= 0) return false;
    const int f = ev.v.k - 1; // 0..3
    // Compute exact upper bound on Q^3 * (N5 - T_eff * L_{k,z}) in units of 2^-P_SHIFT?
    // Even simpler and overflow-free: scale every term to 2^P_SHIFT using exact Ival/i128!
    // s5m_hi_p = ceil(s5m_hi * 2^P / Q^2)  (in [0, 2^28])
    // csq_hi_p = ceil(csq_hi[m] * 2^P / Q^2)
    // d_lo_p = floor(d_lo * 2^P / Q), d_hi_p = ceil(d_hi * 2^P / Q).
    // Wait: keep exact Q^2 denominators inside the coefficient!
    // Coeff of d_m (scaled by Q^2 * 2^P):
    //   m == 0 (d1=1): s51_hi * 2^P + (f==0 ? t_eff_dn_p * (csq_hi[0] - Q^2) : 0)
    //     WAIT: check rounding direction on t_eff_dn_p!
    //     We want an UPPER bound on N5 - T_eff_dn * L_{k,z}, where T_eff_dn <= T / Delta_4 - 1 is a FIXED
    //     exact rational constant (t_eff_dn_p / 2^P)!!
    //     Since T_eff_dn > 0 is FIXED and exact, N5 - T_eff_dn * L_{k,z} <= N5_hi - T_eff_dn * L_lo!
    //     In L_{k,z} = d_f*(1 - c_f^2) - sum_{m>f} d_m * c_m^2:
    //       -T_eff_dn * L_{k,z} = T_eff_dn * d_f * (c_f^2 - 1) + sum_{m>f} T_eff_dn * d_m * c_m^2
    //       <= T_eff_dn * d_f * (csq_hi[f] - 1) + sum_{m>f} T_eff_dn * d_m * csq_hi[m]!
    //     Every coefficient of csq_hi[m] is +T_eff_dn * d_m >= 0, so replacing c_m^2 by csq_hi[m] is 100% SOUND!
    //     Now group by d_m (m = 0..3, with d_0 = 1):
    //       C_m (exact integer scaled by Q^2 * 2^P!) = s5_{m+1}_hi * P_SCALE
    //         + (m == f ? t_eff_dn_p * (csq_hi[f] - Q2) : (m > f ? t_eff_dn_p * csq_hi[m] : 0))!
    //     Check bit width of C_m:
    //       s5_hi <= Q^2/4 ~ 2^42, * P_SCALE (2^30) ~ 2^72.
    //       t_eff_dn_p ~ 3 * 2^30 ~ 2^32, * csq_hi (~ 16 * Q^2 ~ 2^48) ~ 2^80!
    //       Then C_m * d_m (~ 2^23) ~ 2^103 << 2^127 (24 bits of headroom — ZERO OVERFLOW!!)!
    const i128 s5_arr[4] = {s51_hi, s52_hi, s53_hi, s54_hi};
    const i128 d_lo[4]   = {Q128, b.lo[0], b.lo[1], b.lo[2]};
    const i128 d_hi[4]   = {Q128, b.hi[0], b.hi[1], b.hi[2]};

    i128 total = 0; // Exact integer scaled by Q^3 * 2^P_SHIFT!
    for (int m = 0; m < 4; ++m) {
        i128 cm = checked_mul(s5_arr[m], P_SCALE);
        if (m == f) {
            cm = checked_add(cm, checked_mul(t_eff_dn_p, ev.csq_hi[f] - Q2));
        } else if (m > f) {
            cm = checked_add(cm, checked_mul(t_eff_dn_p, ev.csq_hi[m]));
        }
        i128 dm = (cm >= 0) ? d_hi[m] : d_lo[m];
        total = checked_add(total, checked_mul(cm, dm));
    }
    return total < 0;
}

// Curated 41-vector static z5=1 pool from @local-amp (union of active vectors across
// Ranks #1..#20 + all 8 copies of B5* + golden-ratio phantom).
// By the z5 >= 2 Dominance Lemma, ONLY z5 = 1 can ever beat KZ!
static const std::array<Vec5, 41> STATIC_VEC5_POOL = {{
    // L4 (2)
    {4, {0, 0, 0, 0, 1}}, {4, {0, 0, 0, 1, 1}},
    // L3 (5)
    {3, {0, 0, 1, 1, 1}}, {3, {0, 0, 0, 1, 1}}, {3, {0, 0, 0, 0, 1}},
    {3, {0, 0, 1, 0, 1}}, {3, {0, 0,-1, 0, 1}},
    // L2 (14)
    {2, {0, 1, 1, 0, 1}}, {2, {0,-1, 0, 1, 1}}, {2, {0,-1,-1, 0, 1}},
    {2, {0, 1, 0, 1, 1}}, {2, {0, 0,-1, 0, 1}}, {2, {0, 0, 0, 0, 1}},
    {2, {0, 0, 0, 1, 1}}, {2, {0, 0, 1, 0, 1}}, {2, {0, 0, 1, 1, 1}},
    {2, {0,-1, 0, 0, 1}}, {2, {0,-1, 1, 1, 1}}, {2, {0, 1, 0, 0, 1}},
    {2, {0, 1, 1, 1, 1}}, {2, {0, 2, 1, 1, 1}},
    // L1 (20, including L1_(1,0,1,0,1) for golden-ratio Psi9++ phantom)
    {1, { 1, 1, 1, 1, 1}}, {1, { 1, 0, 1, 0, 1}}, {1, { 0, 1, 0, 0, 1}},
    {1, { 1, 1, 0, 0, 1}}, {1, { 1, 0, 0, 1, 1}}, {1, { 0, 0, 0, 1, 1}},
    {1, { 0, 0, 1, 0, 1}}, {1, { 0, 1, 1, 1, 1}}, {1, {-1,-1, 0, 0, 1}},
    {1, {-1, 0,-1, 0, 1}}, {1, {-1, 1, 1, 1, 1}}, {1, { 0,-1, 0, 0, 1}},
    {1, { 1, 0,-1, 0, 1}}, {1, { 2, 1, 1, 1, 1}}, {1, {-2,-1, 0, 1, 1}},
    {1, {-1,-1, 0, 1, 1}}, {1, { 0,-1, 1, 1, 1}}, {1, { 0, 0,-1, 0, 1}},
    {1, { 1, 0, 1, 1, 1}}, {1, { 2, 0, 1, 1, 1}},
}};

// Generate candidate z5=1 5D vectors:
//   tier 0: fast curated 40-vector pool
//   tier 1: dynamic midpoint Babai rounding oracle (z5=1, z4 in {-1,0,1,2}, z3 in {-1,0,1}, Babai z2/z1)
void generate_vec5_candidates(const Box13& b, int tier, std::vector<Vec5>& out) {
    out.clear();
    if (tier == 0) {
        out.assign(STATIC_VEC5_POOL.begin(), STATIC_VEC5_POOL.end());
        return;
    }
    // Tier 1: dynamic midpoint Babai rounding oracle (z5=1 only; z5>=2 strictly dominated by KZ!)
    std::array<i128, 13> mid;
    for (int i = 0; i < 13; ++i) mid[i] = static_cast<i128>(b.lo[i]) + (b.hi[i] - b.lo[i]) / 2;
    auto mu = [&](int i, int j) -> i128 { return mid[MU_IDX_5[i][j]]; };

    for (int z4 = 0; z4 <= 1; ++z4) {
        for (int z3 = -1; z3 <= 1; ++z3) {
            i128 s2 = z3 * mu(2, 1) + z4 * mu(3, 1) + mu(4, 1);
            int z2_best = round_nearest_i128(-s2, Q128);
            out.push_back({2, {0, z2_best, z3, z4, 1}});
            for (int dz2 = -1; dz2 <= 1; ++dz2) {
                int z2 = z2_best + dz2;
                i128 s1 = z2 * mu(1, 0) + z3 * mu(2, 0) + z4 * mu(3, 0) + mu(4, 0);
                int z1 = round_nearest_i128(-s1, Q128);
                out.push_back({1, {z1, z2, z3, z4, 1}});
            }
        }
    }
}

// ============================================================================
// CERT_V1 Binary Preorder Certificate Writer (100% Zero-Search, Self-Contained)
// ============================================================================
// Internal opcodes:
//   0x01 + u8 coord                 : SPLIT_9D(coord) -> left, right (mid = lo + (hi - lo)/2)
//   0x02                            : LIFT_9D_TO_13D  -> single 13D child (mu5 in [-Q/2,Q/2]^3 x [-Q/2,0])
//   0x03 + u8 coord                 : SPLIT_13D(coord)-> left, right (mid = lo + (hi - lo)/2)
//   0x04 + u32_le shard_id          : SHARD_REF (in root_tree.bin only -> shard_XXXXX.bin)
// Leaf opcodes (all 1-shot algebraic checks with ZERO search):
//   0x10 + i8 witness_idx           : LEAF_INFEAS_4D (-1=KZ, 0..20=HKZ4_CONSTRAINTS[w]) [9D or 13D]
//   0x11                            : LEAF_PSI9PLUS [9D]
//   0x12                            : LEAF_PSI13_FAST [13D]
//   0x13 + u8 k + i8[5] z           : LEAF_OBJ_13D_UNWRAPPED (N5 - T_eff * L_{k,z} < 0) [13D]
//   0x14 + u8 k + i8[5] z           : LEAF_OBJ_13D_VEC_U (coupled_psi_upper with single vec d5_lb < T) [13D]
//   0x15 + u8 k + i8[5] z           : LEAF_OBJ_13D_CONVEX (8-corner separate-convexity Phi_{k,z} < T) [13D]
//   0x16 + vec5(vP) + vec5(vR)      : LEAF_OBJ_13D_PR (exact mu54-elim (P,R) OR U1/U2/U3 with d5_pr < T) [13D]
//   0x17 + u8 eta_idx               : LEAF_LAGRANGIAN_13D (Baumann centered form H_eta < 0) [13D]
//   0x18 + u8 copy4                 : LEAF_LOCAL_B9_ABS (in certified B9_full_mu5_absorption[copy4]) [9D or 13D]
//   0x19 + u8 box_id                : LEAF_LOCAL_B13_AMP (in certified WideD/WideC/Iso20[box_id]) [13D]

struct CertWriter {
    bool enabled = false;
    std::vector<std::uint8_t> buf;

    void emit_u8(std::uint8_t v) { if (enabled) buf.push_back(v); }
    void emit_i8(std::int8_t v)  { if (enabled) buf.push_back(static_cast<std::uint8_t>(v)); }
    void emit_u32_le(u32 v) {
        if (!enabled) return;
        buf.push_back(static_cast<std::uint8_t>(v & 0xFF));
        buf.push_back(static_cast<std::uint8_t>((v >> 8) & 0xFF));
        buf.push_back(static_cast<std::uint8_t>((v >> 16) & 0xFF));
        buf.push_back(static_cast<std::uint8_t>((v >> 24) & 0xFF));
    }
    void emit_vec5(const Vec5& v) {
        if (!enabled) return;
        emit_u8(static_cast<std::uint8_t>(v.k));
        for (int i = 0; i < 5; ++i) emit_i8(static_cast<std::int8_t>(v.z[i]));
    }
    void split9(int coord)  { emit_u8(0x01); emit_u8(static_cast<std::uint8_t>(coord)); }
    void lift13()           { emit_u8(0x02); }
    void split13(int coord) { emit_u8(0x03); emit_u8(static_cast<std::uint8_t>(coord)); }
    void shard_ref(u32 id)  { emit_u8(0x04); emit_u32_le(id); }

    void leaf_infeas4(int w)                         { emit_u8(0x10); emit_i8(static_cast<std::int8_t>(w)); }
    void leaf_psi9p()                                { emit_u8(0x11); }
    void leaf_psi13_fast()                           { emit_u8(0x12); }
    void leaf_unwrapped(const Vec5& v)               { emit_u8(0x13); emit_vec5(v); }
    void leaf_obj_vec_u(const Vec5& v)               { emit_u8(0x14); emit_vec5(v); }
    void leaf_obj_convex(const Vec5& v)              { emit_u8(0x15); emit_vec5(v); }
    void leaf_obj_pr(const Vec5& vp, const Vec5& vr) { emit_u8(0x16); emit_vec5(vp); emit_vec5(vr); }
    void leaf_lagrangian(int eta)                    { emit_u8(0x17); emit_u8(static_cast<std::uint8_t>(eta)); }
    void leaf_local_b9(int copy4)                    { emit_u8(0x18); emit_u8(static_cast<std::uint8_t>(copy4)); }
    void leaf_local_b13_amp(int id)                  { emit_u8(0x19); emit_u8(static_cast<std::uint8_t>(id)); }
};

// ============================================================================
// Stage A3: Psi_9^{++}(B_4) — Exact 9D + (mu53, mu54) Coupled Filter!
// ============================================================================
// When `out_cw` is enabled, expands EVERY pruned cell into explicit standard CERT_V1 opcodes:
//   0x02 (LIFT_9D_TO_13D) + 0x03 (SPLIT_13D 11/12) + standard 13D leaves (0x12, 0x14, 0x16)!
// So the clean-room verifier NEVER re-searches over (mu53, mu54)!
bool psi9pp_box_prunes(const Box9& b9, i128 t_num, i128 t_den, int max_cells = 32,
                       CertWriter* out_cw = nullptr) {
    Box13 b13;
    for (int i = 0; i < 9; ++i) { b13.lo[i] = b9.lo[i]; b13.hi[i] = b9.hi[i]; }
    const i64 h = Q / 2;
    b13.lo[9]  = -h; b13.hi[9]  = h;
    b13.lo[10] = -h; b13.hi[10] = h;
    b13.lo[11] = -h; b13.hi[11] = h;
    b13.lo[12] = -h; b13.hi[12] = 0;
    const i128 q2_4 = Q2 / 4;

    // Precompute d4_corners ONCE for the 9D box.
    i128 s21_lo, s21_hi, s31_lo, s31_hi, s32_lo, s32_hi;
    i128 s41_lo, s41_hi, s42_lo, s42_hi, s43_lo, s43_hi;
    sq_bounds(b9.lo[3], b9.hi[3], s21_lo, s21_hi);
    sq_bounds(b9.lo[4], b9.hi[4], s31_lo, s31_hi);
    sq_bounds(b9.lo[5], b9.hi[5], s32_lo, s32_hi);
    sq_bounds(b9.lo[6], b9.hi[6], s41_lo, s41_hi);
    sq_bounds(b9.lo[7], b9.hi[7], s42_lo, s42_hi);
    sq_bounds(b9.lo[8], b9.hi[8], s43_lo, s43_hi);

    const i128 d2s[2] = {b9.lo[0], b9.hi[0]};
    const i128 d3s[2] = {b9.lo[1], b9.hi[1]};
    const i128 d4s[2] = {b9.lo[2], b9.hi[2]};
    i128 d4_corners[2][2][2];
    for (int i2 = 0; i2 < 2; ++i2) {
        for (int i3 = 0; i3 < 2; ++i3) {
            for (int i4 = 0; i4 < 2; ++i4) {
                d4_corners[i2][i3][i4] = eval_delta4_up(
                    d2s[i2], d3s[i3], d4s[i4],
                    s21_hi, s31_hi, s32_hi, s41_hi, s42_hi, s43_hi);
            }
        }
    }

    static const std::array<Vec5, 6> CUTS_34 = {{
        {4, {0, 0, 0, 0, 1}},
        {3, {0, 0, 0, 0, 1}},
        {3, {0, 0, 1, 0, 1}},
        {3, {0, 0,-1, 0, 1}},
        {3, {0, 0, 0, 1, 1}},
        {3, {0, 0, 1, 1, 1}},
    }};

    CertWriter tmp;
    tmp.enabled = (out_cw && out_cw->enabled);
    if (tmp.enabled) tmp.buf.reserve(256);
    tmp.lift13();

    int used = 0;
    auto rec = [&](auto&& self, i64 m53_lo, i64 m53_hi, i64 m54_lo, i64 m54_hi, int dep) -> bool {
        // First 2 levels immediately bisect mu53 -> 4 quarters [-1/2,-1/4], [-1/4,0], [0,1/4], [1/4,1/2]
        if (dep < 2) {
            i64 mid = m53_lo + (m53_hi - m53_lo) / 2;
            tmp.split13(11);
            if (!self(self, m53_lo, mid, m54_lo, m54_hi, dep + 1)) return false;
            return self(self, mid, m53_hi, m54_lo, m54_hi, dep + 1);
        }
        if (used >= max_cells) return false;
        ++used;

        b13.lo[11] = m53_lo; b13.hi[11] = m53_hi;
        b13.lo[12] = m54_lo; b13.hi[12] = m54_hi;

        i128 s53_lo, s53_hi, s54_lo, s54_hi;
        sq_bounds(m53_lo, m53_hi, s53_lo, s53_hi);
        sq_bounds(m54_lo, m54_hi, s54_lo, s54_hi);

        // First try fast psi13 without any vector (kills inner quarters [-1/4,0], [0,1/4] in 1 byte!)
        i128 ub_fast = coupled_psi_upper(b13.lo, b13.hi, q2_4, q2_4, s53_hi, s54_hi, 0);
        if (strictly_below_target(ub_fast, t_num, t_den)) {
            tmp.leaf_psi13_fast();
            return true;
        }

        i128 best_P = 0, best_R = 0, best_d5_vec_p = 0;
        Vec5 best_P_v = {4, {0, 0, 0, 0, 1}};
        Vec5 best_R_v = {3, {0, 0, 1, 1, 1}};
        Vec5 best_d5_v = {4, {0, 0, 0, 0, 1}};
        for (const auto& v : CUTS_34) {
            Vec5Eval ev = eval_vec5_on_box(b13, v);
            if (ev.P_lb_p > best_P) { best_P = ev.P_lb_p; best_P_v = v; }
            if (ev.R_lb_p > best_R) { best_R = ev.R_lb_p; best_R_v = v; }
            if (ev.d5_lb_p > best_d5_vec_p) { best_d5_vec_p = ev.d5_lb_p; best_d5_v = v; }
        }

        // Exact mu54-eliminated (P, R) coupled bound + U1/U2/U3 with d5_pr
        if (best_R > 0) {
            i128 d5_pr = 0;
            i128 ub_pr = eval_pr_mu54_eliminated(b13, best_P, best_R, q2_4, q2_4, s53_hi, d4_corners, d5_pr);
            if (ub_pr < I128_MAX_VAL && strictly_below_target(ub_pr, t_num, t_den)) {
                tmp.leaf_obj_pr(best_P_v, best_R_v);
                return true;
            }
            if (d5_pr > 0) {
                i128 ub_pru = coupled_psi_upper(b13.lo, b13.hi, q2_4, q2_4, s53_hi, s54_hi, d5_pr);
                if (strictly_below_target(ub_pru, t_num, t_den)) {
                    tmp.leaf_obj_pr(best_P_v, best_R_v);
                    return true;
                }
            }
        }

        // Single-vector upgraded U1/U2/U3
        if (best_d5_vec_p > 0) {
            i128 ub_u = coupled_psi_upper(b13.lo, b13.hi, q2_4, q2_4, s53_hi, s54_hi, best_d5_vec_p);
            if (strictly_below_target(ub_u, t_num, t_den)) {
                tmp.leaf_obj_vec_u(best_d5_v);
                return true;
            }
        }

        if (dep >= 10) return false;
        i64 w53 = m53_hi - m53_lo;
        i64 w54 = m54_hi - m54_lo;
        if (w53 <= 1 && w54 <= 1) return false;
        if (w53 >= Q / 16 || w53 * 2 >= w54) {
            i64 mid = m53_lo + w53 / 2;
            tmp.split13(11);
            if (!self(self, m53_lo, mid, m54_lo, m54_hi, dep + 1)) return false;
            return self(self, mid, m53_hi, m54_lo, m54_hi, dep + 1);
        } else {
            i64 mid = m54_lo + w54 / 2;
            tmp.split13(12);
            if (!self(self, m53_lo, m53_hi, m54_lo, mid, dep + 1)) return false;
            return self(self, m53_lo, m53_hi, mid, m54_hi, dep + 1);
        }
    };

    if (!rec(rec, -h, h, -h, 0, 0)) return false;
    if (tmp.enabled) {
        out_cw->buf.insert(out_cw->buf.end(), tmp.buf.begin(), tmp.buf.end());
    }
    return true;
}

// ============================================================================
// Stage B4: Exact Zero-Float KKT Lagrangian Baumann Optimal Centered Form H_eta
// ============================================================================
//
// For any eta = (eta3, eta4, eta5) in {-1,+1}^3 (eta_idx in 0..7):
//   H_eta(x) = Delta_4(x) * (N_5(x) + A_eta(x)) - T * A_eta(x) - beta1 * g1_eta(x) - beta2 * g2_eta(x)
// where:
//   A_eta(x) = (32/903) * D_{1, z^(1)(eta5)}(x)
//            + (52/903) * D_{2, (0,1,1,0,1)}(x)
//            + (14/43)  * D_{3, (0,0,0,0,1)}(x)   [dominates D_{3,(0,0,1,0,1)} on mu53 in [-1/2,0]!]
//            + (25/43)  * D_{3, (0,0,1,1,1)}(x)
//   (Notice 32/903 + 52/903 + 14/43 + 25/43 = 84/903 + 39/43 = 4/43 + 39/43 = 1 EXACTLY!)
//   g1_eta(x) = Q_1(z^(2)(eta3)) - 1 >= 0,  beta1 = 4375 / 1024
//   g2_eta(x) = Q_2(0,1,1,1,0) - d2 >= 0,   beta2 = 39375 / 16384
//
// Soundness theorem:
//   For ANY HKZ-feasible B_5 = (B_4, d_5, mu_5) with Delta(B_4) <= T:
//   Since d_5 >= D_{k_j, z_j} for each j and sum alpha_j = 1 (alpha_j >= 0), d_5 >= A_eta.
//   Since T - Delta(B_4) >= 0 and g1_eta, g2_eta >= 0 with beta1, beta2 >= 0:
//     Delta(B_4) * N_5 - (T - Delta(B_4)) * d_5 <= H_eta(B_4, mu_5).
//   Hence H_eta < 0 everywhere on B_13 (plus Delta(B_4) <= T) implies Delta(B_5) < T!

struct LagrangianSpec {
    // 4 active 5D constraints with positive rational weights summing to 1:
    std::array<Vec5, 4> v5;
    std::array<Ival, 4> alpha;
    // 2 active 4D constraints with positive rational weights:
    std::array<Vec5, 2> v4; // z[4] = 0
    std::array<Ival, 2> beta;
};

LagrangianSpec make_champion_lagrangian(int eta_idx, bool use_dominant_q3001 = true) {
    int eta3 = (eta_idx & 4) ? 1 : -1;
    int eta5 = (eta_idx & 1) ? 1 : -1;
    int z1_5 = (1 - eta5) / 2; // 1 if eta5=-1, 0 if eta5=+1
    int z1_3 = (1 - eta3) / 2; // 1 if eta3=-1, 0 if eta3=+1

    LagrangianSpec L;
    L.v5[0] = {1, {z1_5, 1, 0, 0, 1}};
    L.v5[1] = {2, {0,    1, 1, 0, 1}};
    L.v5[2] = use_dominant_q3001 ? Vec5{3, {0, 0, 0, 0, 1}} : Vec5{3, {0, 0, 1, 0, 1}};
    L.v5[3] = {3, {0,    0, 1, 1, 1}};

    // Note: alpha_j sum to 1 exactly: 32/903 + 52/903 + 294/903 + 525/903 = 903/903 = 1!
    // Each alpha_j is enclosed by exact interval [floor(a*2^P), ceil(a*2^P)] so the true exact
    // rational sum is 1 and our interval evaluation contains the exact value of H_eta!
    L.alpha[0] = iv_const(32, 903);
    L.alpha[1] = iv_const(52, 903);
    L.alpha[2] = iv_const(14, 43);
    L.alpha[3] = iv_const(25, 43);

    L.v4[0] = {1, {z1_3, 1, 1, 0, 0}};
    L.v4[1] = {2, {0,    1, 1, 1, 0}};
    L.beta[0] = iv_const(4375, 1024);
    L.beta[1] = iv_const(39375, 16384);
    return L;
}

// Evaluate exact interval enclosure of H_eta(x) AND all 13 partial derivatives dH_eta/dx_i on interval vector X[0..12].
void eval_lagrangian_val_and_grad(const std::array<Ival, 13>& X,
                                  const LagrangianSpec& L,
                                  Ival T_iv,
                                  Ival& out_H,
                                  std::array<Ival, 13>& out_grad,
                                  bool need_grad) {
    const Ival ONE = {P_SCALE, P_SCALE};
    const Ival ZERO = {0, 0};

    const Ival d[4] = {ONE, X[0], X[1], X[2]};
    Ival s[13];
    for (int i = 3; i < 13; ++i) s[i] = iv_sqr(X[i]);

    // F2, F3, F4 and Delta4
    Ival n2 = s[3];                                                         // mu21^2
    Ival n3 = iv_add(s[4], iv_mul(d[1], s[5]));                             // mu31^2 + d2 mu32^2
    Ival n4 = iv_add(iv_add(s[6], iv_mul(d[1], s[7])), iv_mul(d[2], s[8])); // mu41^2 + d2 mu42^2 + d3 mu43^2

    Ival F2 = iv_add(ONE, iv_div_pos(n2, d[1]));
    Ival F3 = iv_add(ONE, iv_div_pos(n3, d[2]));
    Ival F4 = iv_add(ONE, iv_div_pos(n4, d[3]));
    Ival F23 = iv_mul(F2, F3);
    Ival F24 = iv_mul(F2, F4);
    Ival F34 = iv_mul(F3, F4);
    Ival Delta4 = iv_mul(F23, F4);

    // N5 = mu51^2 + d2 mu52^2 + d3 mu53^2 + d4 mu54^2
    Ival N5 = iv_add(iv_add(s[9], iv_mul(d[1], s[10])),
                     iv_add(iv_mul(d[2], s[11]), iv_mul(d[3], s[12])));

    // Helper: evaluate D_{k,z} = d_k*(1 - c_k^2) - sum_{m>k} d_m c_m^2 (and accumulate scaled gradient into grad_acc).
    auto eval_D_and_acc = [&](const Vec5& v, Ival weight, std::array<Ival, 13>& g_acc, bool do_grad) -> Ival {
        int f = v.k - 1;
        Ival cm[4];
        Ival csq[4];
        for (int m = f; m < 4; ++m) {
            Ival c = {static_cast<i128>(v.z[m]) * P_SCALE, static_cast<i128>(v.z[m]) * P_SCALE};
            for (int i = m + 1; i < 5; ++i) {
                int zi = v.z[i];
                if (zi == 0) continue;
                c = iv_add(c, iv_scale_int(X[MU_IDX_5[i][m]], zi));
            }
            cm[m] = c;
            csq[m] = iv_sqr(c);
        }
        Ival one_minus_cf = iv_sub(ONE, csq[f]);
        Ival D = iv_mul(d[f], one_minus_cf);
        for (int m = f + 1; m < 4; ++m) {
            D = iv_sub(D, iv_mul(d[m], csq[m]));
        }
        if (do_grad) {
            if (f >= 1) {
                g_acc[f - 1] = iv_add(g_acc[f - 1], iv_mul(weight, one_minus_cf));
            }
            for (int m = f + 1; m < 4; ++m) {
                g_acc[m - 1] = iv_sub(g_acc[m - 1], iv_mul(weight, csq[m]));
            }
            for (int m = f; m < 4; ++m) {
                // dD / dmu_{i,m} = -2 * d_m * c_m * z_i
                Ival base = iv_mul(weight, iv_scale_int(iv_mul(d[m], cm[m]), -2));
                for (int i = m + 1; i < 5; ++i) {
                    int zi = v.z[i];
                    if (zi == 0) continue;
                    int idx = MU_IDX_5[i][m];
                    g_acc[idx] = iv_add(g_acc[idx], iv_scale_int(base, zi));
                }
            }
        }
        return D;
    };

    std::array<Ival, 13> grad_A;
    std::array<Ival, 13> grad_bg;
    if (need_grad) {
        for (int i = 0; i < 13; ++i) { grad_A[i] = ZERO; grad_bg[i] = ZERO; }
    }

    // A = sum_j alpha_j * D_{k_j, z_j} (all z5 = 1 in our KKT basis!)
    Ival A = ZERO;
    for (int j = 0; j < 4; ++j) {
        check_cond(L.v5[j].z[4] == 1, "Lagrangian v5 expects z5=1");
        Ival Dj = eval_D_and_acc(L.v5[j], L.alpha[j], grad_A, need_grad);
        A = iv_add(A, iv_mul(L.alpha[j], Dj));
    }

    // +sum_a beta_a * g_a, where g_a = Q_{k_a}(z_a) - d_{k_a} = -D_{k_a, z_a}!
    // So +sum_a beta_a * g_a = -sum_a beta_a * D_{k_a, z_a}!
    Ival pos_bg = ZERO;
    for (int a = 0; a < 2; ++a) {
        check_cond(L.v4[a].z[4] == 0, "Lagrangian v4 expects z5=0");
        Ival Da = eval_D_and_acc(L.v4[a], iv_neg(L.beta[a]), grad_bg, need_grad);
        pos_bg = iv_sub(pos_bg, iv_mul(L.beta[a], Da));
    }

    // H = Delta4 * (N5 + A) - T * A + sum_a beta_a * g_a
    Ival N5_plus_A = iv_add(N5, A);
    out_H = iv_add(iv_sub(iv_mul(Delta4, N5_plus_A), iv_mul(T_iv, A)), pos_bg);

    if (!need_grad) return;

    // Gradient of Delta4:
    std::array<Ival, 13> gD4;
    for (int i = 0; i < 13; ++i) gD4[i] = ZERO;
    // d(Delta4)/dd2 = (-n2/d2^2)*F34 + (s32/d3)*F24 + (s42/d4)*F23
    Ival d2_sq = iv_sqr(d[1]);
    Ival d3_sq = iv_sqr(d[2]);
    Ival d4_sq = iv_sqr(d[3]);
    gD4[0] = iv_add(iv_sub(iv_mul(iv_div_pos(s[5], d[2]), F24), iv_mul(iv_div_pos(n2, d2_sq), F34)),
                    iv_mul(iv_div_pos(s[7], d[3]), F23));
    // d(Delta4)/dd3 = (-n3/d3^2)*F24 + (s43/d4)*F23
    gD4[1] = iv_sub(iv_mul(iv_div_pos(s[8], d[3]), F23), iv_mul(iv_div_pos(n3, d3_sq), F24));
    // d(Delta4)/dd4 = (-n4/d4^2)*F23
    gD4[2] = iv_neg(iv_mul(iv_div_pos(n4, d4_sq), F23));
    // d(Delta4)/dmu_{i,j} = 2 * mu_{i,j} * (d_j / d_i) * (Delta4 / F_i)
    gD4[3] = iv_scale_int(iv_mul(iv_div_pos(X[3], d[1]), F34), 2);
    gD4[4] = iv_scale_int(iv_mul(iv_div_pos(X[4], d[2]), F24), 2);
    gD4[5] = iv_scale_int(iv_mul(iv_div_pos(iv_mul(d[1], X[5]), d[2]), F24), 2);
    gD4[6] = iv_scale_int(iv_mul(iv_div_pos(X[6], d[3]), F23), 2);
    gD4[7] = iv_scale_int(iv_mul(iv_div_pos(iv_mul(d[1], X[7]), d[3]), F23), 2);
    gD4[8] = iv_scale_int(iv_mul(iv_div_pos(iv_mul(d[2], X[8]), d[3]), F23), 2);

    // Gradient of N5:
    std::array<Ival, 13> gN5;
    for (int i = 0; i < 13; ++i) gN5[i] = ZERO;
    gN5[0]  = s[10];
    gN5[1]  = s[11];
    gN5[2]  = s[12];
    gN5[9]  = iv_scale_int(X[9], 2);
    gN5[10] = iv_scale_int(iv_mul(d[1], X[10]), 2);
    gN5[11] = iv_scale_int(iv_mul(d[2], X[11]), 2);
    gN5[12] = iv_scale_int(iv_mul(d[3], X[12]), 2);

    // dH/dx_i = gD4[i]*(N5+A) + Delta4*gN5[i] - (T - Delta4)*grad_A[i] + grad_bg[i]
    Ival T_minus_D4 = iv_sub(T_iv, Delta4);
    for (int i = 0; i < 13; ++i) {
        Ival t1 = iv_mul(gD4[i], N5_plus_A);
        Ival t2 = iv_mul(Delta4, gN5[i]);
        Ival t3 = iv_mul(T_minus_D4, grad_A[i]);
        out_grad[i] = iv_add(iv_sub(iv_add(t1, t2), t3), grad_bg[i]);
    }
}

// Baumann optimal centered-form upper bound on H_eta over Box13.
// Returns an exact sound upper bound on max_{x in b} H_eta(x) (scaled by 2^P_SHIFT),
// plus per-coordinate wrapping scores for smart branching!
i128 eval_lagrangian_baumann_upper(const Box13& b, const LagrangianSpec& L,
                                   i128 t_num, i128 t_den,
                                   std::array<i128, 13>& out_sens) {
    // Soundness precondition: T - Delta4 >= 0 everywhere on b.
    // Note: caller ensures delta4_hi <= T (or D4_EXACT_UP < T).
    Ival T_iv = iv_const(t_num, t_den);

    std::array<Ival, 13> X_box;
    for (int i = 0; i < 13; ++i) X_box[i] = iv_from_grid(b.lo[i], b.hi[i]);

    Ival H_naive;
    std::array<Ival, 13> G;
    eval_lagrangian_val_and_grad(X_box, L, T_iv, H_naive, G, true);
    if (H_naive.hi < 0) {
        for (int i = 0; i < 13; ++i) out_sens[i] = 0;
        return H_naive.hi;
    }

    // Choose Baumann optimal expansion point x0 in b:
    //   - if G[i].lo >= 0 (monotone increasing): x0[i] = hi[i] (0 wrapping!)
    //   - if G[i].hi <= 0 (monotone decreasing): x0[i] = lo[i] (0 wrapping!)
    //   - else: x0[i] = midpoint lo[i] + (hi[i] - lo[i]) / 2
    std::array<i64, 13> x0_q;
    std::array<Ival, 13> X0;
    for (int i = 0; i < 13; ++i) {
        if (G[i].lo >= 0)      x0_q[i] = b.hi[i];
        else if (G[i].hi <= 0) x0_q[i] = b.lo[i];
        else                   x0_q[i] = b.lo[i] + (b.hi[i] - b.lo[i]) / 2;
        X0[i] = iv_point_grid(x0_q[i]);
    }

    Ival H_x0;
    std::array<Ival, 13> dummy_g;
    eval_lagrangian_val_and_grad(X0, L, T_iv, H_x0, dummy_g, false);

    // Add exact Baumann remainder sum_i max(G[i].hi * (hi[i]-x0[i])/Q, G[i].lo * (lo[i]-x0[i])/Q)
    // Note: when x0 = hi and G.lo >= 0, both terms <= 0 -> max with 0 is 0!
    //       when x0 = lo and G.hi <= 0, both terms <= 0 -> max with 0 is 0!
    //       when lo < x0 < hi and G.lo < 0 < G.hi:
    //         pos_dx = (hi - x0)/Q >= 0 => G.hi * pos_dx >= 0
    //         neg_dx = (x0 - lo)/Q >= 0 => (-G.lo) * neg_dx >= 0
    i128 total_hi = H_x0.hi;
    for (int i = 0; i < 13; ++i) {
        i64 dx_pos = b.hi[i] - x0_q[i]; // >= 0
        i64 dx_neg = x0_q[i] - b.lo[i]; // >= 0
        i128 rem_i = 0;
        if (dx_pos > 0 && G[i].hi > 0) {
            i128 t = ceil_div_i128(checked_mul_nonneg(G[i].hi, dx_pos), Q128);
            if (t > rem_i) rem_i = t;
        }
        if (dx_neg > 0 && G[i].lo < 0) {
            i128 t = ceil_div_i128(checked_mul_nonneg(checked_neg(G[i].lo), dx_neg), Q128);
            if (t > rem_i) rem_i = t;
        }
        total_hi = checked_add(total_hi, rem_i);

        // Sensitivity score for smart branching:
        // If rem_i > 0, use rem_i; otherwise use small fraction of (hi-lo)*|G| so we still split if H_x0 >= 0.
        i64 w = b.hi[i] - b.lo[i];
        i128 gmag = std::max(G[i].hi < 0 ? checked_neg(G[i].hi) : G[i].hi,
                             G[i].lo < 0 ? checked_neg(G[i].lo) : G[i].lo);
        i128 lin_s = (w > 1) ? ceil_div_i128(checked_mul_nonneg(gmag, w), Q128) : 0;
        out_sens[i] = (rem_i > 0) ? (rem_i * 8 + lin_s) : lin_s;
    }

    return std::min(H_naive.hi, total_hi);
}

// ============================================================================
// Exact BigInt Fallback (if a 13D box ever deepens past Q grid, i.e. hi-lo <= 1)
// ============================================================================
// Uses exact integer grid Q_fine = Q * 2^extra_bits and pure BigInt arithmetic.

struct BigBox13 {
    int extra_bits = 0;
    std::array<BigInt, 13> lo;
    std::array<BigInt, 13> hi;
};

// Pure BigInt exact check: is 4D-infeasible on BigBox13?
bool big_is_4d_infeasible(const BigBox13& b) {
    BigInt Qf = BigInt(Q).shl(b.extra_bits);
    BigInt Qf2 = Qf * Qf;
    if (BigInt(4) * b.hi[0] < BigInt(3) * Qf) return true;
    if (BigInt(3) * b.hi[1] < BigInt(2) * Qf) return true;
    if (BigInt(2) * b.hi[2] < Qf) return true;
    if (BigInt(4) * b.hi[1] < BigInt(3) * b.lo[0]) return true;
    if (BigInt(4) * b.hi[2] < BigInt(3) * b.lo[1]) return true;
    if (BigInt(3) * b.hi[2] < BigInt(2) * b.lo[0]) return true;

    const BigInt d_lo[4] = {Qf, b.lo[0], b.lo[1], b.lo[2]};
    const BigInt d_hi[4] = {Qf, b.hi[0], b.hi[1], b.hi[2]};
    for (const auto& c : HKZ4_CONSTRAINTS) {
        int f = c.first - 1;
        BigInt total(0);
        for (int j = f; j < 4; ++j) {
            BigInt clo = Qf * BigInt(c.z[j]);
            BigInt chi = clo;
            for (int k = j + 1; k < 4; ++k) {
                int zk = c.z[k];
                if (zk == 0) continue;
                int idx = MU_IDX_5[k][j];
                if (zk > 0) {
                    clo = clo + BigInt(zk) * b.lo[idx];
                    chi = chi + BigInt(zk) * b.hi[idx];
                } else {
                    clo = clo + BigInt(zk) * b.hi[idx];
                    chi = chi + BigInt(zk) * b.lo[idx];
                }
            }
            BigInt a = clo * clo, e = chi * chi;
            BigInt csq = (a > e) ? a : e;
            if (j == f) {
                BigInt diff = csq - Qf2;
                total = total + ((diff >= BigInt(0)) ? d_hi[j] : d_lo[j]) * diff;
            } else {
                total = total + d_hi[j] * csq;
            }
        }
        if (total < BigInt(0)) return true;
    }
    return false;
}

// Pure BigInt exact check: Delta_4 * (1 + z5^2 * N5 / D_{k,z}) < t_num / t_den using exact cross-multiplication!
bool big_vec5_prunes(const BigBox13& b, const Vec5& v, i128 t_num, i128 t_den) {
    BigInt Qf = BigInt(Q).shl(b.extra_bits);
    BigInt Qf2 = Qf * Qf;
    const BigInt d_lo[4] = {Qf, b.lo[0], b.lo[1], b.lo[2]};
    const BigInt d_hi[4] = {Qf, b.hi[0], b.hi[1], b.hi[2]};
    int f = v.k - 1;
    BigInt csq[4];
    for (int m = f; m < 4; ++m) {
        BigInt clo = Qf * BigInt(v.z[m]);
        BigInt chi = clo;
        for (int i = m + 1; i < 5; ++i) {
            int zi = v.z[i];
            if (zi == 0) continue;
            int idx = MU_IDX_5[i][m];
            if (zi > 0) {
                clo = clo + BigInt(zi) * b.lo[idx];
                chi = chi + BigInt(zi) * b.hi[idx];
            } else {
                clo = clo + BigInt(zi) * b.hi[idx];
                chi = chi + BigInt(zi) * b.lo[idx];
            }
        }
        BigInt a = clo * clo, e = chi * chi;
        csq[m] = (a > e) ? a : e;
    }
    if (csq[f] >= Qf2) return false;
    BigInt D_min = d_lo[f] * (Qf2 - csq[f]);
    for (int m = f + 1; m < 4; ++m) D_min = D_min - d_hi[m] * csq[m];
    if (D_min <= BigInt(0)) return false;

    auto big_sq_hi = [](const BigInt& lo, const BigInt& hi) {
        BigInt a = lo * lo, e = hi * hi;
        return (a > e) ? a : e;
    };
    BigInt s[13];
    for (int i = 3; i < 13; ++i) s[i] = big_sq_hi(b.lo[i], b.hi[i]);

    // Upper bound on Delta_4 = (f2_n/f2_d)*(f3_n/f3_d)*(f4_n/f4_d) using box endpoints:
    BigInt f2_d = Qf * b.lo[0];
    BigInt f2_n = f2_d + s[3];
    BigInt f3_d = Qf2 * b.lo[1];
    BigInt f3_n = f3_d + Qf * s[4] + b.hi[0] * s[5];
    BigInt f4_d = Qf2 * b.lo[2];
    BigInt f4_n = f4_d + Qf * s[6] + b.hi[0] * s[7] + b.hi[1] * s[8];

    BigInt z5_sq = BigInt(v.z[4] * v.z[4]);
    BigInt N5_q3 = Qf * s[9] + b.hi[0] * s[10] + b.hi[1] * s[11] + b.hi[2] * s[12];
    BigInt f5_n = D_min + z5_sq * N5_q3;
    BigInt f5_d = D_min;

    BigInt lhs = f2_n * f3_n * f4_n * f5_n * BigInt::from_i128(t_den);
    BigInt rhs = f2_d * f3_d * f4_d * f5_d * BigInt::from_i128(t_num);
    return lhs < rhs;
}

// Refine a deep Box13 in exact BigInt dyadic arithmetic up to `max_extra_bits`.
// Returns true iff 100% pruned (0 unresolved subboxes).
bool run_bigint_fallback(const Box13& root, i128 t_num, i128 t_den,
                         int max_extra_bits, u64 max_big_nodes,
                         u64& out_nodes,
                         const std::atomic<bool>* stop_early = nullptr) {
    BigBox13 init;
    init.extra_bits = 0;
    for (int i = 0; i < 13; ++i) {
        init.lo[i] = BigInt(root.lo[i]);
        init.hi[i] = BigInt(root.hi[i]);
    }
    // Prepare midpoint Vec5 candidates from root
    std::vector<Vec5> cands;
    generate_vec5_candidates(root, 0, cands);
    std::vector<Vec5> cands1;
    generate_vec5_candidates(root, 1, cands1);
    cands.insert(cands.end(), cands1.begin(), cands1.end());

    std::vector<BigBox13> st;
    st.push_back(init);
    while (!st.empty()) {
        if (out_nodes >= max_big_nodes) return false;
        if (stop_early && stop_early->load(std::memory_order_relaxed)) return false;
        BigBox13 cur = std::move(st.back());
        st.pop_back();
        ++out_nodes;

        if (big_is_4d_infeasible(cur)) continue;
        bool pruned = false;
        for (const auto& v : cands) {
            if (big_vec5_prunes(cur, v, t_num, t_den)) { pruned = true; break; }
        }
        if (pruned) continue;

        // Find widest coord; if all widths <= 1, double resolution (+1 extra_bit)
        int best_i = -1;
        BigInt best_w(0);
        for (int i = 0; i < 13; ++i) {
            BigInt w = cur.hi[i] - cur.lo[i];
            if (w > best_w) { best_w = w; best_i = i; }
        }
        if (best_w <= BigInt(1)) {
            if (cur.extra_bits >= max_extra_bits) return false;
            cur.extra_bits += 1;
            for (int i = 0; i < 13; ++i) {
                cur.lo[i] = cur.lo[i].shl(1);
                cur.hi[i] = cur.hi[i].shl(1);
            }
            best_i = 0;
        }
        BigInt mid = BigInt::midpoint(cur.lo[best_i], cur.hi[best_i]);
        BigBox13 c1 = cur, c2 = cur;
        c1.hi[best_i] = mid;
        c2.lo[best_i] = mid;
        st.push_back(std::move(c2));
        st.push_back(std::move(c1));
    }
    return true;
}

// ============================================================================
// Prover Configuration, Stats, and Recursive / Stack Solver
// ============================================================================

enum class ProverMode {
    D4_Li,    // 4D Li calibration (D_4 <= 4375/1024 outside 4 Li corners)
    D5_Exact  // Full 9D -> 13D exact D_5 prover
};

struct ProverConfig {
    ProverMode mode = ProverMode::D5_Exact;
    i128 t_num = T5_NUM;
    i128 t_den = T5_DEN;
    int threads = 16;
    bool use_icp = true;
    bool use_psi9pp = true;           // 9D+(mu53,mu54) exact filter (ceiling 10.03115!)
    int psi9pp_min_depth = 8;         // start running Psi_9^{++} once 9D depth >= this
    bool use_lagrangian = true;
    bool use_pr_elim = true;
    bool use_bigint_fallback = true;
    int lift_min_depth = 14;          // minimum 9D depth before lifting
    int lift_alpha_num = 1;           // lift when (ub - mid) <= (alpha_num/alpha_den)*(mid - T)
    int lift_alpha_den = 1;
    int lift_max_depth = 34;          // always lift if 9D depth reaches this
    int pre_split_depth = 7;          // initial 9D pre-split depth for parallel shard queue
    u64 max_total_boxes = 0;          // 0 = unlimited (certified run)
    int print_unresolved_limit = 5;   // print coordinates of first N unresolved/hard boxes
    LocalBoxSpec local_spec;          // champion landing boxes (only active when target >= 328125/32768)
    std::string cert_dir;             // empty = no certificate emission
};

struct OrthantStats {
    std::string label;
    u64 infeas_4d = 0;
    u64 psi9_pruned = 0;
    u64 psi9pp_pruned = 0;
    u64 local_b9_absorbed = 0;
    u64 lifted_to_13d = 0;
    u64 psi13_fast = 0;
    u64 obj13_mono = 0;
    u64 obj13_vec = 0;
    u64 obj13_pr = 0;
    u64 obj13_convex = 0;
    u64 lagrangian_13d = 0;
    u64 local_absorbed = 0;
    u64 bigint_pruned = 0;
    u64 unresolved = 0;
    int max_depth_9d = 0;
    int max_depth_13d = 0;
    std::vector<Box13> sample_unresolved;
};

struct ProofSummary {
    bool certified = false;
    bool tails_ok = false;
    i64 elapsed_ms = 0;
    std::array<OrthantStats, 8> orthants;
    OrthantStats total;
};

// Analytic unbounded tail gate (exact cross-multiplication).
bool check_tails_5d(i128 t_num, i128 t_den) {
    bool c1 = checked_mul_nonneg(9381,  t_den) < checked_mul_nonneg(t_num, 1024);
    bool c2 = checked_mul_nonneg(63547, t_den) < checked_mul_nonneg(t_num, 6912);
    bool c3 = checked_mul_nonneg(4225,  t_den) < checked_mul_nonneg(t_num, 576);
    return c1 && c2 && c3;
}

bool check_tails_4d(i128 t_num, i128 t_den) {
    bool c1 = checked_mul_nonneg(477, t_den) < checked_mul_nonneg(t_num, 128);
    bool c2 = checked_mul_nonneg(583, t_den) < checked_mul_nonneg(t_num, 144);
    bool c3 = checked_mul_nonneg(325, t_den) < checked_mul_nonneg(t_num, 96);
    return c1 && c2 && c3;
}

Box9 make_orthant_box9(int sigma_idx, std::string& label) {
    const i64 half = Q / 2;
    const i64 d2_min = (3 * Q) / 4;
    const i64 d3_min = (2 * Q) / 3;
    const i64 d4_min = Q / 2;
    const i64 d_max  = 2 * Q;
    bool s1 = (sigma_idx & 4) != 0;
    bool s2 = (sigma_idx & 2) != 0;
    bool s3 = (sigma_idx & 1) != 0;
    label = std::string{s1 ? '+' : '-', s2 ? '+' : '-', s3 ? '+' : '-'};
    Box9 b;
    b.lo = {d2_min, d3_min, d4_min, -half, s1 ? 0 : -half, -half, s2 ? 0 : -half, s3 ? 0 : -half, -half};
    b.hi = {d_max,  d_max,  d_max,   0,    s1 ? half : 0,   0,    s2 ? half : 0,  s3 ? half : 0,   0};
    return b;
}

inline int pick_split_coord_9(const Box9& b) {
    int best_i = -1;
    i128 best_score = -1;
    for (int i = 0; i < 9; ++i) {
        i64 w = b.hi[i] - b.lo[i];
        if (w <= 1) continue;
        i128 score = static_cast<i128>(w) * SPLIT_WEIGHT_9[i];
        if (score > best_score) { best_score = score; best_i = i; }
    }
    return best_i;
}

inline int pick_split_coord_13(const Box13& b, bool have_sens, const std::array<i128, 13>& sens) {
    // Priority 1: If any of mu51, mu52, mu53 straddles 0 with width >= Q/2, split at 0 first!
    for (int i = 9; i <= 11; ++i) {
        if (b.lo[i] < 0 && b.hi[i] > 0) return i;
    }
    // Priority 2: If any of mu51, mu52, mu53 still has full half-width Q/2 (e.g. [-1/2, 0] or [0, 1/2]),
    // bisecting it once splits into outer [-1/2, -1/4] and inner [-1/4, 0] (which dies instantly!).
    for (int i = 9; i <= 11; ++i) {
        if (b.hi[i] - b.lo[i] >= Q / 2) return i;
    }
    if (have_sens) {
        int best_i = -1;
        i128 best_s = -1;
        for (int i = 0; i < 13; ++i) {
            if (b.hi[i] - b.lo[i] <= 1) continue;
            if (sens[i] > best_s) { best_s = sens[i]; best_i = i; }
        }
        if (best_i >= 0 && best_s > 0) return best_i;
    }
    int best_i = -1;
    i128 best_score = -1;
    for (int i = 0; i < 13; ++i) {
        i64 w = b.hi[i] - b.lo[i];
        if (w <= 1) continue;
        i128 score = static_cast<i128>(w) * SPLIT_WEIGHT_13[i];
        if (score > best_score) { best_score = score; best_i = i; }
    }
    return best_i;
}

// Check if Box9 is strictly inside one of Li's 4D local boxes (radius 1/1024 around 4 Li corners).
bool in_li_4d_local_box(const Box9& b) {
    const i64 rad = Q / 1024;
    const i64 d2 = (4 * Q) / 5, d3 = (4 * Q) / 5, d4 = (3 * Q) / 5, h = Q / 2;
    for (int mask = 0; mask < 4; ++mask) {
        i64 c[9] = {d2, d3, d4, -h, (mask & 2) ? h : -h, -h, (mask & 1) ? h : -h, -h, -h};
        bool inside = true;
        for (int i = 0; i < 9; ++i) {
            if (b.lo[i] < c[i] - rad || b.hi[i] > c[i] + rad) { inside = false; break; }
        }
        if (inside) return true;
    }
    return false;
}

// Check if Box13 is absorbed into one of the 8 certified 5D local landing boxes.
// Returns eta_idx in 0..7 if absorbed, else -1.
int check_5d_local_absorption(const Box13& b, const ProverConfig& cfg,
                              i128 d5_lb_p, i128 s51_hi, i128 s52_hi, i128 s53_hi, i128 s54_hi,
                              const i128 d4_corners[2][2][2]) {
    if (!cfg.local_spec.enabled) return -1;
    // CRITICAL SAFETY GATE: NEVER absorb local boxes if target < 328125/32768!
    if (checked_mul_nonneg(cfg.t_num, T5_DEN) < checked_mul_nonneg(T5_NUM, cfg.t_den)) return -1;

    // Quick reject: champion only exists in mu42 <= 0!
    if (b.lo[7] > 0) return -1;

    for (int eta = 0; eta < 8; ++eta) {
        auto center = champion_copy_q(eta);
        bool in13 = true;
        for (int i = 0; i < 13; ++i) {
            if (b.lo[i] < center[i] - cfg.local_spec.rad13_q[i] ||
                b.hi[i] > center[i] + cfg.local_spec.rad13_q[i]) {
                in13 = false;
                break;
            }
        }
        if (!in13) continue;

        if (cfg.local_spec.pre_certified_13d) {
            return eta;
        }

        // Dynamic 13D -> 14D Landing Lemma verification:
        //   (1) d5_lb >= 8/15 - rad_d5  (eliminates d5 < d5* - eps_d5)
        //   (2) max_{8 corners} Delta_4 * (1 + N5 / (8/15 + rad_d5)) < T  (eliminates d5 > d5* + eps_d5)
        const i64 d5_star_q = (8 * Q) / 15;
        const i64 d5_lo_req_q = d5_star_q - cfg.local_spec.rad_d5_q;
        const i64 d5_hi_req_q = d5_star_q + cfg.local_spec.rad_d5_q;
        if (d5_lo_req_q <= 0) continue;

        // Require d5_lb_p >= ceil((d5_lo_req_q * 2^P) / Q) so d5_lb_p / 2^P >= d5_lo_req_q / Q!
        if (d5_lb_p < ceil_div_p(d5_lo_req_q, Q128)) continue;

        // Check condition (2) at all 8 corners of (d2, d3, d4) with fixed denominator d5_hi_req_q / Q:
        const i128 d2s[2] = {b.lo[0], b.hi[0]};
        const i128 d3s[2] = {b.lo[1], b.hi[1]};
        const i128 d4s[2] = {b.lo[2], b.hi[2]};
        const i128 den = checked_mul_nonneg(Q2, d5_hi_req_q);
        bool cond2_ok = true;
        for (int i2 = 0; i2 < 2 && cond2_ok; ++i2) {
            for (int i3 = 0; i3 < 2 && cond2_ok; ++i3) {
                for (int i4 = 0; i4 < 2 && cond2_ok; ++i4) {
                    i128 n5_q3 = Q128 * s51_hi + d2s[i2] * s52_hi + d3s[i3] * s53_hi + d4s[i4] * s54_hi;
                    i128 f5_p = P_SCALE + ceil_div_p(n5_q3, den);
                    i128 ub = mul_up_nonneg(d4_corners[i2][i3][i4], f5_p);
                    if (!strictly_below_target(ub, cfg.t_num, cfg.t_den)) cond2_ok = false;
                }
            }
        }
        if (cond2_ok) return eta;
    }
    return -1;
}

// ============================================================================
// Core Iterative Heap-Stack 9D & 13D Solvers (preorder matches recursion 1:1!)
// ============================================================================

struct WorkerContext {
    const ProverConfig& cfg;
    const std::array<LagrangianSpec, 8>& lags;
    std::atomic<u64>& global_processed;
    std::atomic<bool>& stop_early;
    u64 local_tick = 0;
    std::vector<Vec5> vec_buf;

    struct Frame9  { Box9  b; int dep; };
    struct Frame13 { Box13 b; int dep; };
    std::vector<Frame9>  stk9;
    std::vector<Frame13> stk13;

    bool check_budget() {
        if (cfg.max_total_boxes == 0) return false;
        ++local_tick;
        if ((local_tick & 1023) == 0) {
            if (stop_early.load(std::memory_order_relaxed)) return true;
            u64 tot = global_processed.fetch_add(1024, std::memory_order_relaxed) + 1024;
            if (tot >= cfg.max_total_boxes) {
                stop_early.store(true, std::memory_order_relaxed);
                return true;
            }
        }
        return false;
    }

    void solve_13d(const Box13& root13, OrthantStats& st, CertWriter& cw) {
        stk13.clear();
        stk13.push_back({root13, 0});

        while (!stk13.empty()) {
            Box13 b = stk13.back().b;
            int dep13 = stk13.back().dep;
            stk13.pop_back();

            if (dep13 > st.max_depth_13d) st.max_depth_13d = dep13;
            if (check_budget()) {
                st.unresolved += static_cast<u64>(stk13.size()) + 1;
                stk13.clear();
                return;
            }

            // B0: 4D ICP + 4D infeasibility
            int w4 = 0;
            if (check_and_contract_4d(b.lo, b.hi, cfg.use_icp && !cw.enabled, w4)) {
                st.infeas_4d++;
                cw.leaf_infeas4(w4);
                continue;
            }

            // B0b: Fast 9D B9_abs & 13D wide landing box absorption (@local-amp)
            if (cfg.local_spec.enabled && cfg.local_spec.use_amp_boxes) {
                int b9_c = check_b9_abs_absorption(b.lo, b.hi, true, cfg.t_num, cfg.t_den);
                if (b9_c >= 0) {
                    st.local_b9_absorbed++;
                    cw.leaf_local_b9(b9_c);
                    continue;
                }
                int amp13_id = check_b13_amp_absorption(b, true, cfg.t_num, cfg.t_den);
                if (amp13_id >= 0) {
                    st.local_absorbed++;
                    cw.leaf_local_b13_amp(amp13_id);
                    continue;
                }
            }

            // B1: Fast mu5-tightened Psi_9^+ (exact s5j upper bounds in U1, U2, U3 + Q4(0,1))
            i128 s51_lo, s51_hi, s52_lo, s52_hi, s53_lo, s53_hi, s54_lo, s54_hi;
            sq_bounds(b.lo[9],  b.hi[9],  s51_lo, s51_hi);
            sq_bounds(b.lo[10], b.hi[10], s52_lo, s52_hi);
            sq_bounds(b.lo[11], b.hi[11], s53_lo, s53_hi);
            sq_bounds(b.lo[12], b.hi[12], s54_lo, s54_hi);

            i128 m_lo_p = 0, delta4_hi = 0;
            i128 d4_corners[2][2][2];
            i128 ub_fast = coupled_psi_upper(b.lo, b.hi, s51_hi, s52_hi, s53_hi, s54_hi, 0,
                                             &m_lo_p, &delta4_hi, d4_corners);
            if (strictly_below_target(ub_fast, cfg.t_num, cfg.t_den)) {
                st.psi13_fast++;
                cw.leaf_psi13_fast();
                continue;
            }

            // Compute exact T_eff_dn = floor((T / delta4_hi - 1) * 2^P) for unwrapped monotonicity cut!
            i128 t_eff_dn_p = 0;
            if (delta4_hi > 0 && strictly_below_target(delta4_hi, cfg.t_num, cfg.t_den)) {
                i128 num_e = checked_mul_nonneg(checked_mul_nonneg(cfg.t_num, P_SCALE), P_SCALE);
                i128 den_e = checked_mul_nonneg(cfg.t_den, delta4_hi);
                i128 q_e = num_e / den_e;
                if (q_e > P_SCALE) t_eff_dn_p = q_e - P_SCALE;
            }

            // B2: Exact 5D projected-SVP cuts (Tier 0: curated 41 z5=1 pool; Tier 1: Babai oracle)
            i128 best_d5_vec_p = m_lo_p;
            Vec5 best_d5_vec = {4, {0, 0, 0, 0, 1}};
            bool have_d5_vec = false;
            i128 best_d5_any_p = m_lo_p;
            i128 best_P_p = 0, best_R_p = 0;
            Vec5 best_P_vec = {4, {0, 0, 0, 0, 1}};
            Vec5 best_R_vec = {3, {0, 0, 1, 1, 1}};

            std::array<Vec5Eval, 3> top_conv;
            int n_top_conv = 0;

            auto run_tier = [&](int tier) -> bool {
                generate_vec5_candidates(b, tier, vec_buf);
                for (const auto& v : vec_buf) {
                    Vec5Eval ev = eval_vec5_on_box(b, v);
                    // Immediate ultra-fast unwrapped linear monotonicity cut!
                    if (t_eff_dn_p > 0 &&
                        eval_unwrapped_monotonicity_prunes(b, ev, s51_hi, s52_hi, s53_hi, s54_hi, t_eff_dn_p)) {
                        st.obj13_mono++;
                        cw.leaf_unwrapped(v);
                        return true;
                    }
                    if (ev.P_lb_p > best_P_p) { best_P_p = ev.P_lb_p; best_P_vec = v; }
                    if (ev.R_lb_p > best_R_p) { best_R_p = ev.R_lb_p; best_R_vec = v; }
                    if (ev.d5_lb_p > best_d5_vec_p) {
                        best_d5_vec_p = ev.d5_lb_p;
                        best_d5_vec = v;
                        have_d5_vec = true;
                        if (best_d5_vec_p > best_d5_any_p) best_d5_any_p = best_d5_vec_p;
                    }
                    if (ev.valid_convex && ev.d5_lb_p > 0) {
                        if (n_top_conv < 3) {
                            top_conv[n_top_conv++] = ev;
                        } else {
                            int min_idx = 0;
                            for (int j = 1; j < 3; ++j) {
                                if (top_conv[j].d5_lb_p < top_conv[min_idx].d5_lb_p) min_idx = j;
                            }
                            if (ev.d5_lb_p > top_conv[min_idx].d5_lb_p) top_conv[min_idx] = ev;
                        }
                    }
                }

                // (2b) Exact mu54-eliminated (P, R) bound + U1/U2/U3 with d5_pr_p
                if (cfg.use_pr_elim && best_R_p > 0) {
                    i128 d5_pr_p = 0;
                    i128 ub_pr = eval_pr_mu54_eliminated(b, best_P_p, best_R_p,
                                                         s51_hi, s52_hi, s53_hi,
                                                         d4_corners, d5_pr_p);
                    if (d5_pr_p > best_d5_any_p) best_d5_any_p = d5_pr_p;
                    if (ub_pr < I128_MAX_VAL && strictly_below_target(ub_pr, cfg.t_num, cfg.t_den)) {
                        st.obj13_pr++;
                        cw.leaf_obj_pr(best_P_vec, best_R_vec);
                        return true;
                    }
                    if (d5_pr_p > m_lo_p) {
                        i128 ub_pru = coupled_psi_upper(b.lo, b.hi, s51_hi, s52_hi, s53_hi, s54_hi, d5_pr_p);
                        if (strictly_below_target(ub_pru, cfg.t_num, cfg.t_den)) {
                            st.obj13_pr++;
                            cw.leaf_obj_pr(best_P_vec, best_R_vec);
                            return true;
                        }
                    }
                }

                // (2a) Upgraded U1/U2/U3 with single-vector best_d5_vec_p
                if (have_d5_vec && best_d5_vec_p > m_lo_p) {
                    i128 ub_up = coupled_psi_upper(b.lo, b.hi, s51_hi, s52_hi, s53_hi, s54_hi, best_d5_vec_p);
                    if (strictly_below_target(ub_up, cfg.t_num, cfg.t_den)) {
                        st.obj13_vec++;
                        cw.leaf_obj_vec_u(best_d5_vec);
                        return true;
                    }
                }

                // (2c) Exact Separate-Convexity 8-corner Phi_{k,z}(d2,d3,d4) on top 3 vectors
                for (int j = 0; j < n_top_conv; ++j) {
                    i128 ub_c = eval_phi_convex_8corners(b, top_conv[j],
                                                         s51_hi, s52_hi, s53_hi, s54_hi, d4_corners);
                    if (strictly_below_target(ub_c, cfg.t_num, cfg.t_den)) {
                        st.obj13_convex++;
                        cw.leaf_obj_convex(top_conv[j].v);
                        return true;
                    }
                }
                return false;
            };

            if (run_tier(0)) continue;

            // B3: Dynamic 13D -> 14D Local-Box Absorption around the 8 copies of B5* (for custom --local-iso/aniso; not used in CERT_V1)
            if (!cfg.local_spec.use_amp_boxes && !cw.enabled) {
                int eta_abs = check_5d_local_absorption(b, cfg, best_d5_any_p,
                                                        s51_hi, s52_hi, s53_hi, s54_hi, d4_corners);
                if (eta_abs >= 0) {
                    st.local_absorbed++;
                    continue;
                }
            }

            // B4: Exact Zero-Float KKT Lagrangian Baumann Optimal Centered Form H_eta < 0!
            bool have_sens = false;
            std::array<i128, 13> sens{};
            if (cfg.use_lagrangian && b.lo[7] <= 0 && strictly_below_target(delta4_hi, cfg.t_num, cfg.t_den)) {
                i64 m31 = b.lo[4] + (b.hi[4] - b.lo[4]) / 2;
                i64 m41 = b.lo[6] + (b.hi[6] - b.lo[6]) / 2;
                i64 m51 = b.lo[9] + (b.hi[9] - b.lo[9]) / 2;
                int eta = ((m31 >= 0) ? 4 : 0) | ((m41 >= 0) ? 2 : 0) | ((m51 >= 0) ? 1 : 0);
                auto center = champion_copy_q(eta);
                i64 max_dist = 0;
                for (int i = 0; i < 13; ++i) {
                    i64 mid_i = b.lo[i] + (b.hi[i] - b.lo[i]) / 2;
                    i64 dist = mid_i > center[i] ? (mid_i - center[i]) : (center[i] - mid_i);
                    if (dist > max_dist) max_dist = dist;
                }
                if (max_dist <= (7 * Q) / 20) {
                    i128 h_ub = eval_lagrangian_baumann_upper(b, lags[eta], cfg.t_num, cfg.t_den, sens);
                    have_sens = true;
                    if (h_ub < 0) {
                        st.lagrangian_13d++;
                        cw.leaf_lagrangian(eta);
                        continue;
                    }
                }
            }

            // B2 Tier 1 (dynamic Babai midpoint oracle for z5 = 1)
            if (run_tier(1)) continue;

            // B5: Select split coordinate and push right then left (preorder DFS!)
            int coord = pick_split_coord_13(b, have_sens, sens);
            if (coord < 0) {
                if (cfg.use_bigint_fallback && !cw.enabled && cfg.max_total_boxes == 0) {
                    u64 bnodes = 0;
                    if (run_bigint_fallback(b, cfg.t_num, cfg.t_den, 24, 50000, bnodes, &stop_early)) {
                        st.bigint_pruned++;
                        continue;
                    }
                }
                st.unresolved++;
                if (static_cast<int>(st.sample_unresolved.size()) < cfg.print_unresolved_limit) {
                    st.sample_unresolved.push_back(b);
                }
                continue;
            }

            // Uniform exact midpoint bisection (note: for [-Q/2, +Q/2], lo + (hi-lo)/2 == 0 identically!)
            i64 mid = b.lo[coord] + (b.hi[coord] - b.lo[coord]) / 2;
            Box13 c1 = b, c2 = b;
            c1.hi[coord] = mid;
            c2.lo[coord] = mid;
            cw.split13(coord);
            stk13.push_back({c2, dep13 + 1});
            stk13.push_back({c1, dep13 + 1});
        }
    }

    void solve_9d(const Box9& root9, int init_dep, OrthantStats& st, CertWriter& cw) {
        stk9.clear();
        stk9.push_back({root9, init_dep});

        while (!stk9.empty()) {
            Box9 b = stk9.back().b;
            int dep9 = stk9.back().dep;
            stk9.pop_back();

            if (dep9 > st.max_depth_9d) st.max_depth_9d = dep9;
            if (check_budget()) {
                st.unresolved += static_cast<u64>(stk9.size()) + 1;
                stk9.clear();
                return;
            }

            int w4 = 0;
            if (check_and_contract_4d(b.lo, b.hi, cfg.use_icp && !cw.enabled, w4)) {
                st.infeas_4d++;
                cw.leaf_infeas4(w4);
                continue;
            }

            if (cfg.mode == ProverMode::D4_Li) {
                i128 ub4 = delta4_box_upper(b);
                if (strictly_below_target(ub4, cfg.t_num, cfg.t_den)) {
                    st.psi9_pruned++;
                    cw.leaf_psi9p();
                    continue;
                }
                if (cfg.local_spec.enabled &&
                    checked_mul_nonneg(cfg.t_num, 1024) >= checked_mul_nonneg(4375, cfg.t_den) &&
                    in_li_4d_local_box(b)) {
                    st.local_absorbed++;
                    continue;
                }
                int coord = pick_split_coord_9(b);
                if (coord < 0) { st.unresolved++; continue; }
                i64 mid = b.lo[coord] + (b.hi[coord] - b.lo[coord]) / 2;
                Box9 c1 = b, c2 = b;
                c1.hi[coord] = mid;
                c2.lo[coord] = mid;
                stk9.push_back({c2, dep9 + 1});
                stk9.push_back({c1, dep9 + 1});
                continue;
            }

            // Stage A1: 9D Full-mu5 Absorption Box B9_abs (ZERO 13D lifting near B4*!)
            int b9_copy = check_b9_abs_absorption(
                b.lo, b.hi, cfg.local_spec.enabled && cfg.local_spec.use_amp_boxes, cfg.t_num, cfg.t_den);
            if (b9_copy >= 0) {
                st.local_b9_absorbed++;
                cw.leaf_local_b9(b9_copy);
                continue;
            }

            // Stage A2: Fast Psi_9^+ filter
            i128 ub9 = psi9plus_box_upper(b);
            if (strictly_below_target(ub9, cfg.t_num, cfg.t_den)) {
                st.psi9_pruned++;
                cw.leaf_psi9p();
                continue;
            }

            // Stage A3: Nuclear Psi_9^{++} filter (emits explicit standard 13D subtree into cw when enabled!)
            if (cfg.use_psi9pp && dep9 >= cfg.psi9pp_min_depth) {
                if (psi9pp_box_prunes(b, cfg.t_num, cfg.t_den, 32, cw.enabled ? &cw : nullptr)) {
                    st.psi9pp_pruned++;
                    continue;
                }
            }

            bool should_lift = false;
            if (dep9 >= cfg.lift_max_depth) {
                should_lift = true;
            } else if (dep9 >= cfg.lift_min_depth) {
                i128 mid9 = eval_psi9plus_midpoint_heuristic(b);
                if (mid9 >= 0 && !strictly_below_target(mid9, cfg.t_num, cfg.t_den)) {
                    i128 t_p = floor_div_p(cfg.t_num, cfg.t_den);
                    i128 exc = (mid9 > t_p) ? (mid9 - t_p) : 0;
                    i128 wrap = (ub9 > mid9) ? (ub9 - mid9) : 0;
                    if (checked_mul_nonneg(wrap, cfg.lift_alpha_den) <=
                        checked_mul_nonneg(exc, cfg.lift_alpha_num)) {
                        should_lift = true;
                    }
                }
            }

            int coord = pick_split_coord_9(b);
            if (coord < 0) should_lift = true;

            if (should_lift) {
                st.lifted_to_13d++;
                Box13 b13;
                for (int i = 0; i < 9; ++i) { b13.lo[i] = b.lo[i]; b13.hi[i] = b.hi[i]; }
                const i64 h = Q / 2;
                b13.lo[9] = -h; b13.hi[9] =  h;
                b13.lo[10]= -h; b13.hi[10]=  h;
                b13.lo[11]= -h; b13.hi[11]=  h;
                b13.lo[12]= -h; b13.hi[12]=  0;
                cw.lift13();
                solve_13d(b13, st, cw);
                if (cfg.max_total_boxes > 0 && stop_early.load(std::memory_order_relaxed)) {
                    st.unresolved += static_cast<u64>(stk9.size());
                    stk9.clear();
                    return;
                }
                continue;
            }

            i64 mid = b.lo[coord] + (b.hi[coord] - b.lo[coord]) / 2;
            Box9 c1 = b, c2 = b;
            c1.hi[coord] = mid;
            c2.lo[coord] = mid;
            cw.split9(coord);
            stk9.push_back({c2, dep9 + 1});
            stk9.push_back({c1, dep9 + 1});
        }
    }
};

ProofSummary run_prover(const ProverConfig& cfg) {
    auto t0 = std::chrono::steady_clock::now();
    ProofSummary res;
    res.tails_ok = (cfg.mode == ProverMode::D4_Li)
                   ? check_tails_4d(cfg.t_num, cfg.t_den)
                   : check_tails_5d(cfg.t_num, cfg.t_den);

    std::array<LagrangianSpec, 8> lags;
    for (int eta = 0; eta < 8; ++eta) lags[eta] = make_champion_lagrangian(eta, true);

    const bool emit_cert = !cfg.cert_dir.empty();
    if (emit_cert) {
        std::filesystem::create_directories(cfg.cert_dir);
    }

    struct WorkItem {
        int orthant;
        int shard_id;
        Box9 box;
        int depth;
    };
    std::vector<WorkItem> chunks;
    std::array<OrthantStats, 8> init_stats;

    CertWriter root_cw;
    root_cw.enabled = emit_cert;
    if (emit_cert) {
        // Remove stale shards if directory already existed
        for (const auto& entry : std::filesystem::directory_iterator(cfg.cert_dir)) {
            if (entry.is_regular_file()) std::filesystem::remove(entry.path());
        }
        root_cw.buf.reserve(4096);
    }

    auto presplit_rec = [&](auto&& self, int s, Box9 bx, int dep) -> void {
        int w4 = 0;
        if (check_and_contract_4d(bx.lo, bx.hi, cfg.use_icp && !emit_cert, w4)) {
            init_stats[s].infeas_4d++;
            root_cw.leaf_infeas4(w4);
            return;
        }
        if (cfg.mode == ProverMode::D5_Exact) {
            int b9_c = check_b9_abs_absorption(
                bx.lo, bx.hi, cfg.local_spec.enabled && cfg.local_spec.use_amp_boxes, cfg.t_num, cfg.t_den);
            if (b9_c >= 0) {
                init_stats[s].local_b9_absorbed++;
                root_cw.leaf_local_b9(b9_c);
                return;
            }
        }
        i128 ub = (cfg.mode == ProverMode::D4_Li)
                  ? delta4_box_upper(bx)
                  : psi9plus_box_upper(bx);
        if (strictly_below_target(ub, cfg.t_num, cfg.t_den)) {
            init_stats[s].psi9_pruned++;
            root_cw.leaf_psi9p();
            return;
        }
        int coord = pick_split_coord_9(bx);
        if (dep >= cfg.pre_split_depth || coord < 0) {
            int sid = static_cast<int>(chunks.size());
            chunks.push_back({s, sid, bx, dep});
            root_cw.shard_ref(static_cast<u32>(sid));
            return;
        }
        i64 mid = bx.lo[coord] + (bx.hi[coord] - bx.lo[coord]) / 2;
        Box9 c1 = bx, c2 = bx;
        c1.hi[coord] = mid;
        c2.lo[coord] = mid;
        root_cw.split9(coord);
        self(self, s, c1, dep + 1);
        self(self, s, c2, dep + 1);
    };

    for (int s = 0; s < 8; ++s) {
        Box9 root = make_orthant_box9(s, init_stats[s].label);
        presplit_rec(presplit_rec, s, root, 0);
    }

    // Write root_tree.bin and manifest.txt if emitting certificate
    if (emit_cert) {
        {
            std::ofstream rf(cfg.cert_dir + "/root_tree.bin", std::ios::binary);
            rf.write(reinterpret_cast<const char*>(root_cw.buf.data()),
                     static_cast<std::streamsize>(root_cw.buf.size()));
            check_cond(rf.good(), "failed writing root_tree.bin");
        }
        std::ofstream mf(cfg.cert_dir + "/manifest.txt");
        mf << "EXACT_D5_CERT_V1\n";
        mf << "Q " << Q << "\n";
        mf << "P_SHIFT " << P_SHIFT << "\n";
        mf << "TARGET " << i128_to_str(cfg.t_num) << "/" << i128_to_str(cfg.t_den) << "\n";
        mf << "LOCAL_AMP " << ((cfg.local_spec.enabled && cfg.local_spec.use_amp_boxes) ? 1 : 0) << "\n";
        mf << "PRE_SPLIT_DEPTH " << cfg.pre_split_depth << "\n";
        mf << "ROOT_TREE_BYTES " << root_cw.buf.size() << "\n";
        mf << "SHARDS " << chunks.size() << "\n";
        for (const auto& ch : chunks) {
            mf << "SHARD " << ch.shard_id << " ORTH " << ch.orthant << " DEP " << ch.depth;
            for (int i = 0; i < 9; ++i) mf << " " << ch.box.lo[i] << " " << ch.box.hi[i];
            mf << "\n";
        }
        check_cond(mf.good(), "failed writing manifest.txt");
    }

    int nthreads = std::max(1, std::min(cfg.threads, std::max(1, static_cast<int>(chunks.size()))));
    std::atomic<std::size_t> next_chunk{0};
    std::atomic<u64> global_processed{0};
    std::atomic<bool> stop_early{false};
    std::vector<std::array<OrthantStats, 8>> tstats(nthreads);

    auto worker = [&](int tid) {
        WorkerContext ctx{cfg, lags, global_processed, stop_early, 0, {}, {}, {}};
        ctx.vec_buf.reserve(64);
        ctx.stk9.reserve(256);
        ctx.stk13.reserve(512);
        CertWriter cw;
        cw.enabled = emit_cert;

        while (!(cfg.max_total_boxes > 0 && stop_early.load(std::memory_order_relaxed))) {
            std::size_t idx = next_chunk.fetch_add(1, std::memory_order_relaxed);
            if (idx >= chunks.size()) break;
            const WorkItem& item = chunks[idx];
            cw.buf.clear();
            ctx.solve_9d(item.box, item.depth, tstats[tid][item.orthant], cw);
            if (emit_cert) {
                char fname[64];
                std::snprintf(fname, sizeof(fname), "/shard_%05d.bin", item.shard_id);
                std::ofstream sf(cfg.cert_dir + fname, std::ios::binary);
                sf.write(reinterpret_cast<const char*>(cw.buf.data()),
                         static_cast<std::streamsize>(cw.buf.size()));
            }
        }
    };

    if (nthreads == 1 || chunks.empty()) {
        if (!chunks.empty()) worker(0);
    } else {
        std::vector<std::thread> ths;
        ths.reserve(nthreads);
        for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker, t);
        for (auto& th : ths) th.join();
    }

    std::size_t taken = next_chunk.load(std::memory_order_relaxed);
    for (std::size_t i = taken; i < chunks.size(); ++i) {
        init_stats[chunks[i].orthant].unresolved++;
    }

    auto add_stats = [](OrthantStats& dst, const OrthantStats& src) {
        dst.infeas_4d         += src.infeas_4d;
        dst.psi9_pruned       += src.psi9_pruned;
        dst.psi9pp_pruned     += src.psi9pp_pruned;
        dst.local_b9_absorbed += src.local_b9_absorbed;
        dst.lifted_to_13d     += src.lifted_to_13d;
        dst.psi13_fast        += src.psi13_fast;
        dst.obj13_mono        += src.obj13_mono;
        dst.obj13_vec         += src.obj13_vec;
        dst.obj13_pr          += src.obj13_pr;
        dst.obj13_convex      += src.obj13_convex;
        dst.lagrangian_13d    += src.lagrangian_13d;
        dst.local_absorbed    += src.local_absorbed;
        dst.bigint_pruned     += src.bigint_pruned;
        dst.unresolved        += src.unresolved;
        dst.max_depth_9d       = std::max(dst.max_depth_9d, src.max_depth_9d);
        dst.max_depth_13d      = std::max(dst.max_depth_13d, src.max_depth_13d);
        for (const auto& u : src.sample_unresolved) {
            if (dst.sample_unresolved.size() < 5) dst.sample_unresolved.push_back(u);
        }
    };

    for (int s = 0; s < 8; ++s) {
        res.orthants[s] = init_stats[s];
        for (int t = 0; t < nthreads; ++t) {
            add_stats(res.orthants[s], tstats[t][s]);
        }
        add_stats(res.total, res.orthants[s]);
    }

    res.certified = res.tails_ok && (res.total.unresolved == 0);
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    return res;
}

void print_summary(const char* title, const ProverConfig& cfg, const ProofSummary& s) {
    const auto& T = s.total;
    u64 total_leaves = T.infeas_4d + T.psi9_pruned + T.psi9pp_pruned + T.local_b9_absorbed +
                       T.psi13_fast + T.obj13_mono + T.obj13_vec +
                       T.obj13_pr + T.obj13_convex + T.lagrangian_13d + T.local_absorbed +
                       T.bigint_pruned + T.unresolved;
    std::printf("=== %s: target %s/%s (%s) ===\n",
                title, i128_to_str(cfg.t_num).c_str(), i128_to_str(cfg.t_den).c_str(),
                format_decimal(cfg.t_num, cfg.t_den, 10).c_str());
    std::printf("Tails (< target): %s | Status: %s | elapsed: %lld ms | leaves: %llu | unresolved: %llu\n",
                s.tails_ok ? "PASS" : "FAIL",
                s.certified ? "CERTIFIED" : "NOT_CERTIFIED",
                static_cast<long long>(s.elapsed_ms),
                static_cast<unsigned long long>(total_leaves),
                static_cast<unsigned long long>(T.unresolved));
    std::printf("9D: infeas4=%llu, psi9+=%llu, psi9++=%llu, loc9=%llu, lifted13=%llu | maxD=(%d,%d)\n",
                static_cast<unsigned long long>(T.infeas_4d),
                static_cast<unsigned long long>(T.psi9_pruned),
                static_cast<unsigned long long>(T.psi9pp_pruned),
                static_cast<unsigned long long>(T.local_b9_absorbed),
                static_cast<unsigned long long>(T.lifted_to_13d),
                T.max_depth_9d, T.max_depth_13d);
    std::printf("13D: psi13=%llu, mono=%llu, vec=%llu, PR=%llu, conv=%llu, lag=%llu, loc13=%llu, big=%llu\n",
                static_cast<unsigned long long>(T.psi13_fast),
                static_cast<unsigned long long>(T.obj13_mono),
                static_cast<unsigned long long>(T.obj13_vec),
                static_cast<unsigned long long>(T.obj13_pr),
                static_cast<unsigned long long>(T.obj13_convex),
                static_cast<unsigned long long>(T.lagrangian_13d),
                static_cast<unsigned long long>(T.local_absorbed),
                static_cast<unsigned long long>(T.bigint_pruned));
    std::printf("  orth |   infeas4 |    psi9++ |      loc9 |  lifted13 |   13d_obj |   lag_13d |     loc13 | unres | maxD\n");
    std::printf("  -----+-----------+-----------+-----------+-----------+-----------+-----------+-----------+-------+------\n");
    for (int i = 0; i < 8; ++i) {
        const auto& o = s.orthants[i];
        u64 o13 = o.psi13_fast + o.obj13_mono + o.obj13_vec + o.obj13_pr + o.obj13_convex + o.bigint_pruned;
        std::printf("   %s | %9llu | %9llu | %9llu | %9llu | %9llu | %9llu | %9llu | %5llu | %2d/%2d\n",
                    o.label.c_str(),
                    static_cast<unsigned long long>(o.infeas_4d),
                    static_cast<unsigned long long>(o.psi9pp_pruned),
                    static_cast<unsigned long long>(o.local_b9_absorbed),
                    static_cast<unsigned long long>(o.lifted_to_13d),
                    static_cast<unsigned long long>(o13),
                    static_cast<unsigned long long>(o.lagrangian_13d),
                    static_cast<unsigned long long>(o.local_absorbed),
                    static_cast<unsigned long long>(o.unresolved),
                    o.max_depth_9d, o.max_depth_13d);
    }
    if (!T.sample_unresolved.empty()) {
        std::printf("  Sample unresolved 13D boxes (first %zu):\n", T.sample_unresolved.size());
        for (std::size_t idx = 0; idx < T.sample_unresolved.size(); ++idx) {
            const auto& u = T.sample_unresolved[idx];
            std::printf("    [%zu]:", idx);
            for (int c = 0; c < 13; ++c) {
                std::printf(" %s=[%s,%s]", VAR_NAMES_13[c],
                            format_decimal(u.lo[c], Q128, 5).c_str(),
                            format_decimal(u.hi[c], Q128, 5).c_str());
            }
            std::printf("\n");
        }
    }
    std::printf("\n");
}

// ============================================================================
// Built-in 100% Zero-Search CERT_V1 Parallel Certificate Replayer
// ============================================================================
// Replays root_tree.bin + all shard_XXXXX.bin starting from the 8 exact root orthants,
// checking ONLY the explicit witness stored at each leaf (ZERO search heuristics, ZERO ICP).

struct CertVerifyStats {
    bool ok = false;
    std::string error;
    u64 total_nodes = 0;
    u64 total_leaves = 0;
    std::array<u64, 16> leaf_counts{}; // indexed by (opcode - 0x10)
    u64 total_bytes = 0;
    i64 elapsed_ms = 0;
};

template <std::size_t N>
bool verify_single_infeas4(const std::array<i64, N>& lo, const std::array<i64, N>& hi, int w) {
    if (w == -1) {
        if (4 * static_cast<i128>(hi[0]) < 3 * Q128) return true;
        if (3 * static_cast<i128>(hi[1]) < 2 * Q128) return true;
        if (2 * static_cast<i128>(hi[2]) < Q128) return true;
        if (4 * static_cast<i128>(hi[1]) < 3 * static_cast<i128>(lo[0])) return true;
        if (4 * static_cast<i128>(hi[2]) < 3 * static_cast<i128>(lo[1])) return true;
        if (3 * static_cast<i128>(hi[2]) < 2 * static_cast<i128>(lo[0])) return true;
        return false;
    }
    if (w < 0 || w >= static_cast<int>(HKZ4_CONSTRAINTS.size())) return false;
    const auto& c = HKZ4_CONSTRAINTS[w];
    const i128 d_lo[4] = {Q128, lo[0], lo[1], lo[2]};
    const i128 d_hi[4] = {Q128, hi[0], hi[1], hi[2]};
    int f = c.first - 1;
    i128 total_upper = 0;
    for (int j = f; j < 4; ++j) {
        i128 clo = Q128 * c.z[j];
        i128 chi = clo;
        for (int k = j + 1; k < 4; ++k) {
            int zk = c.z[k];
            if (zk == 0) continue;
            int idx = MU_IDX_5[k][j];
            if (zk > 0) {
                clo += static_cast<i128>(zk) * lo[idx];
                chi += static_cast<i128>(zk) * hi[idx];
            } else {
                clo += static_cast<i128>(zk) * hi[idx];
                chi += static_cast<i128>(zk) * lo[idx];
            }
        }
        i128 a = clo * clo, e = chi * chi;
        i128 csq = (a > e) ? a : e;
        if (j == f) {
            i128 diff = csq - Q2;
            total_upper = checked_add(total_upper, (diff >= 0 ? d_hi[j] : d_lo[j]) * diff);
        } else {
            total_upper = checked_add(total_upper, checked_mul_nonneg(d_hi[j], csq));
        }
    }
    return total_upper < 0;
}

CertVerifyStats verify_cert_dir(const std::string& dir, i128 override_t_num, i128 override_t_den,
                                int num_threads, bool allow_local_override = true) {
    auto t0 = std::chrono::steady_clock::now();
    CertVerifyStats res;

    // 1. Parse manifest.txt
    std::ifstream mf(dir + "/manifest.txt");
    if (!mf.good()) { res.error = "cannot open manifest.txt"; return res; }
    std::string magic;
    if (!std::getline(mf, magic) || magic != "EXACT_D5_CERT_V1") {
        res.error = "bad manifest magic"; return res;
    }
    i64 m_Q = 0;
    int m_P = 0, m_local = 0;
    i128 t_num = 0, t_den = 1;
    std::size_t n_shards = 0;
    std::string key;
    while (mf >> key) {
        if (key == "Q") mf >> m_Q;
        else if (key == "P_SHIFT") mf >> m_P;
        else if (key == "TARGET") {
            std::string ts; mf >> ts;
            if (!parse_rational(ts.c_str(), t_num, t_den)) { res.error = "bad TARGET"; return res; }
        } else if (key == "LOCAL_AMP") mf >> m_local;
        else if (key == "SHARDS") mf >> n_shards;
        else { std::string rest; std::getline(mf, rest); }
    }
    if (m_Q != Q || m_P != P_SHIFT) { res.error = "Q or P_SHIFT mismatch"; return res; }
    if (override_t_num > 0) { t_num = override_t_num; t_den = override_t_den; }
    bool local_ok = allow_local_override && (m_local != 0);

    // 2. Verify analytic unbounded tails
    if (!check_tails_5d(t_num, t_den)) { res.error = "analytic tails FAILED for target"; return res; }

    // 3. Load root_tree.bin
    auto read_bin = [](const std::string& path, std::vector<std::uint8_t>& out) -> bool {
        std::ifstream f(path, std::ios::binary | std::ios::ate);
        if (!f.good()) return false;
        auto sz = f.tellg();
        if (sz < 0) return false;
        out.resize(static_cast<std::size_t>(sz));
        f.seekg(0);
        if (sz > 0) f.read(reinterpret_cast<char*>(out.data()), sz);
        return f.good();
    };
    std::vector<std::uint8_t> root_buf;
    if (!read_bin(dir + "/root_tree.bin", root_buf)) { res.error = "cannot read root_tree.bin"; return res; }
    res.total_bytes += root_buf.size();

    // 4. Replay root_tree.bin across all 8 exact root orthants -> collects exact (shard_id, Box9)!
    struct ShardJob { u32 shard_id; Box9 box; };
    std::vector<ShardJob> jobs;
    jobs.reserve(n_shards);
    std::vector<bool> shard_seen(n_shards, false);

    std::size_t rpos = 0;
    auto read_u8 = [](const std::vector<std::uint8_t>& buf, std::size_t& pos, std::uint8_t& v) -> bool {
        if (pos >= buf.size()) return false;
        v = buf[pos++];
        return true;
    };
    auto read_u32_le = [](const std::vector<std::uint8_t>& buf, std::size_t& pos, u32& v) -> bool {
        if (pos + 4 > buf.size()) return false;
        v = static_cast<u32>(buf[pos]) | (static_cast<u32>(buf[pos + 1]) << 8) |
            (static_cast<u32>(buf[pos + 2]) << 16) | (static_cast<u32>(buf[pos + 3]) << 24);
        pos += 4;
        return true;
    };
    auto read_vec5 = [&](const std::vector<std::uint8_t>& buf, std::size_t& pos, Vec5& v) -> bool {
        if (pos + 6 > buf.size()) return false;
        v.k = static_cast<int>(buf[pos++]);
        for (int i = 0; i < 5; ++i) v.z[i] = static_cast<int>(static_cast<std::int8_t>(buf[pos++]));
        return (v.k >= 1 && v.k <= 4 && v.z[4] >= 1);
    };

    struct Frame9V { Box9 b; };
    std::vector<Frame9V> rstk;
    for (int s = 0; s < 8; ++s) {
        std::string lbl;
        Box9 root = make_orthant_box9(s, lbl);
        rstk.clear();
        rstk.push_back({root});
        while (!rstk.empty()) {
            Box9 bx = rstk.back().b;
            rstk.pop_back();
            std::uint8_t op = 0;
            if (!read_u8(root_buf, rpos, op)) { res.error = "root_tree truncated"; return res; }
            res.total_nodes++;
            if (op == 0x01) {
                std::uint8_t coord = 0;
                if (!read_u8(root_buf, rpos, coord) || coord >= 9) { res.error = "bad split9 coord"; return res; }
                i64 w = bx.hi[coord] - bx.lo[coord];
                if (w <= 1) { res.error = "root split9 on unit box"; return res; }
                i64 mid = bx.lo[coord] + w / 2;
                Box9 c1 = bx, c2 = bx;
                c1.hi[coord] = mid; c2.lo[coord] = mid;
                rstk.push_back({c2});
                rstk.push_back({c1});
            } else if (op == 0x04) {
                u32 sid = 0;
                if (!read_u32_le(root_buf, rpos, sid) || sid >= n_shards || shard_seen[sid]) {
                    res.error = "bad or duplicate shard_id in root_tree"; return res;
                }
                shard_seen[sid] = true;
                jobs.push_back({sid, bx});
            } else if (op == 0x10) {
                std::uint8_t wb = 0;
                if (!read_u8(root_buf, rpos, wb)) { res.error = "root infeas4 truncated"; return res; }
                int w = static_cast<int>(static_cast<std::int8_t>(wb));
                if (!verify_single_infeas4(bx.lo, bx.hi, w)) { res.error = "root infeas4 FAILED"; return res; }
                res.total_leaves++; res.leaf_counts[0]++;
            } else if (op == 0x11) {
                if (!strictly_below_target(psi9plus_box_upper(bx), t_num, t_den)) {
                    res.error = "root psi9+ FAILED"; return res;
                }
                res.total_leaves++; res.leaf_counts[1]++;
            } else if (op == 0x18) {
                std::uint8_t c4 = 0;
                if (!read_u8(root_buf, rpos, c4)) { res.error = "root loc9 truncated"; return res; }
                if (check_b9_abs_absorption(bx.lo, bx.hi, local_ok, t_num, t_den) != static_cast<int>(c4)) {
                    res.error = "root local_b9 FAILED"; return res;
                }
                res.total_leaves++; res.leaf_counts[8]++;
            } else {
                res.error = "unexpected opcode in root_tree"; return res;
            }
        }
    }
    if (rpos != root_buf.size()) { res.error = "trailing bytes in root_tree.bin"; return res; }
    if (jobs.size() != n_shards) { res.error = "not all shards referenced in root_tree.bin"; return res; }

    // 5. Replay all shards in parallel!
    std::array<LagrangianSpec, 8> lags;
    for (int eta = 0; eta < 8; ++eta) lags[eta] = make_champion_lagrangian(eta, true);

    int nthreads = std::max(1, std::min(num_threads, std::max(1, static_cast<int>(jobs.size()))));
    std::atomic<std::size_t> next_job{0};
    std::atomic<bool> failed{false};
    std::mutex err_mtx;
    std::string first_err;
    std::vector<CertVerifyStats> tstats(nthreads);

    auto replay_worker = [&](int tid) {
        auto& st = tstats[tid];
        struct FrameV { bool is13; Box9 b9; Box13 b13; };
        std::vector<FrameV> stk;
        stk.reserve(512);
        std::vector<std::uint8_t> sbuf;

        auto fail = [&](const std::string& msg) {
            failed.store(true, std::memory_order_relaxed);
            std::lock_guard<std::mutex> lk(err_mtx);
            if (first_err.empty()) first_err = msg;
        };

        while (!failed.load(std::memory_order_relaxed)) {
            std::size_t ji = next_job.fetch_add(1, std::memory_order_relaxed);
            if (ji >= jobs.size()) break;
            const auto& job = jobs[ji];
            char fname[64];
            std::snprintf(fname, sizeof(fname), "/shard_%05u.bin", job.shard_id);
            if (!read_bin(dir + fname, sbuf)) { fail(std::string("cannot read ") + fname); return; }
            st.total_bytes += sbuf.size();

            std::size_t pos = 0;
            stk.clear();
            stk.push_back({false, job.box, {}});

            while (!stk.empty()) {
                FrameV cur = stk.back();
                stk.pop_back();
                std::uint8_t op = 0;
                if (!read_u8(sbuf, pos, op)) { fail(std::string("truncated ") + fname); return; }
                st.total_nodes++;

                if (!cur.is13) {
                    const Box9& b9 = cur.b9;
                    if (op == 0x01) {
                        std::uint8_t c = 0;
                        if (!read_u8(sbuf, pos, c) || c >= 9) { fail("bad split9"); return; }
                        i64 w = b9.hi[c] - b9.lo[c];
                        if (w <= 1) { fail("split9 unit"); return; }
                        i64 mid = b9.lo[c] + w / 2;
                        Box9 c1 = b9, c2 = b9;
                        c1.hi[c] = mid; c2.lo[c] = mid;
                        stk.push_back({false, c2, {}});
                        stk.push_back({false, c1, {}});
                    } else if (op == 0x02) {
                        Box13 b13;
                        for (int i = 0; i < 9; ++i) { b13.lo[i] = b9.lo[i]; b13.hi[i] = b9.hi[i]; }
                        const i64 h = Q / 2;
                        b13.lo[9] = -h; b13.hi[9] = h;
                        b13.lo[10]= -h; b13.hi[10]= h;
                        b13.lo[11]= -h; b13.hi[11]= h;
                        b13.lo[12]= -h; b13.hi[12]= 0;
                        stk.push_back({true, {}, b13});
                    } else if (op == 0x10) {
                        std::uint8_t wb = 0;
                        if (!read_u8(sbuf, pos, wb)) { fail("trunc infeas4"); return; }
                        if (!verify_single_infeas4(b9.lo, b9.hi, static_cast<int>(static_cast<std::int8_t>(wb)))) {
                            fail("9D infeas4 check FAILED"); return;
                        }
                        st.total_leaves++; st.leaf_counts[0]++;
                    } else if (op == 0x11) {
                        if (!strictly_below_target(psi9plus_box_upper(b9), t_num, t_den)) {
                            fail("9D psi9+ check FAILED"); return;
                        }
                        st.total_leaves++; st.leaf_counts[1]++;
                    } else if (op == 0x18) {
                        std::uint8_t c4 = 0;
                        if (!read_u8(sbuf, pos, c4)) { fail("trunc loc9"); return; }
                        if (check_b9_abs_absorption(b9.lo, b9.hi, local_ok, t_num, t_den) != static_cast<int>(c4)) {
                            fail("9D local_b9 check FAILED"); return;
                        }
                        st.total_leaves++; st.leaf_counts[8]++;
                    } else {
                        fail("illegal 9D opcode"); return;
                    }
                } else {
                    const Box13& b13 = cur.b13;
                    if (op == 0x03) {
                        std::uint8_t c = 0;
                        if (!read_u8(sbuf, pos, c) || c >= 13) { fail("bad split13"); return; }
                        i64 w = b13.hi[c] - b13.lo[c];
                        if (w <= 1) { fail("split13 unit"); return; }
                        i64 mid = b13.lo[c] + w / 2;
                        Box13 c1 = b13, c2 = b13;
                        c1.hi[c] = mid; c2.lo[c] = mid;
                        stk.push_back({true, {}, c2});
                        stk.push_back({true, {}, c1});
                    } else if (op == 0x10) {
                        std::uint8_t wb = 0;
                        if (!read_u8(sbuf, pos, wb)) { fail("trunc 13D infeas4"); return; }
                        if (!verify_single_infeas4(b13.lo, b13.hi, static_cast<int>(static_cast<std::int8_t>(wb)))) {
                            fail("13D infeas4 check FAILED"); return;
                        }
                        st.total_leaves++; st.leaf_counts[0]++;
                    } else if (op == 0x18) {
                        std::uint8_t c4 = 0;
                        if (!read_u8(sbuf, pos, c4)) { fail("trunc 13D loc9"); return; }
                        if (check_b9_abs_absorption(b13.lo, b13.hi, local_ok, t_num, t_den) != static_cast<int>(c4)) {
                            fail("13D local_b9 check FAILED"); return;
                        }
                        st.total_leaves++; st.leaf_counts[8]++;
                    } else if (op == 0x19) {
                        std::uint8_t bid = 0;
                        if (!read_u8(sbuf, pos, bid)) { fail("trunc loc13"); return; }
                        if (check_b13_amp_absorption(b13, local_ok, t_num, t_den) != static_cast<int>(bid)) {
                            fail("13D local_b13_amp check FAILED"); return;
                        }
                        st.total_leaves++; st.leaf_counts[9]++;
                    } else if (op >= 0x12 && op <= 0x17) {
                        // Common 13D s5 bounds & 4D corners
                        i128 s51_lo, s51_hi, s52_lo, s52_hi, s53_lo, s53_hi, s54_lo, s54_hi;
                        sq_bounds(b13.lo[9],  b13.hi[9],  s51_lo, s51_hi);
                        sq_bounds(b13.lo[10], b13.hi[10], s52_lo, s52_hi);
                        sq_bounds(b13.lo[11], b13.hi[11], s53_lo, s53_hi);
                        sq_bounds(b13.lo[12], b13.hi[12], s54_lo, s54_hi);

                        if (op == 0x12) {
                            i128 ub = coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, 0);
                            if (!strictly_below_target(ub, t_num, t_den)) { fail("psi13_fast FAILED"); return; }
                            st.total_leaves++; st.leaf_counts[2]++;
                        } else if (op == 0x13) {
                            Vec5 v;
                            if (!read_vec5(sbuf, pos, v) || v.z[4] != 1) { fail("bad mono vec"); return; }
                            i128 m_lo = 0, d4hi = 0;
                            coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, 0, &m_lo, &d4hi, nullptr);
                            if (!(d4hi > 0 && strictly_below_target(d4hi, t_num, t_den))) { fail("mono d4hi"); return; }
                            i128 num_e = checked_mul_nonneg(checked_mul_nonneg(t_num, P_SCALE), P_SCALE);
                            i128 den_e = checked_mul_nonneg(t_den, d4hi);
                            i128 q_e = num_e / den_e;
                            i128 t_eff = (q_e > P_SCALE) ? (q_e - P_SCALE) : 0;
                            Vec5Eval ev = eval_vec5_on_box(b13, v);
                            if (!eval_unwrapped_monotonicity_prunes(b13, ev, s51_hi, s52_hi, s53_hi, s54_hi, t_eff)) {
                                fail("unwrapped mono check FAILED"); return;
                            }
                            st.total_leaves++; st.leaf_counts[3]++;
                        } else if (op == 0x14) {
                            Vec5 v;
                            if (!read_vec5(sbuf, pos, v)) { fail("bad vec_u"); return; }
                            Vec5Eval ev = eval_vec5_on_box(b13, v);
                            if (ev.d5_lb_p <= 0) { fail("vec_u d5_lb <= 0"); return; }
                            i128 ub = coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, ev.d5_lb_p);
                            if (!strictly_below_target(ub, t_num, t_den)) { fail("vec_u check FAILED"); return; }
                            st.total_leaves++; st.leaf_counts[4]++;
                        } else if (op == 0x15) {
                            Vec5 v;
                            if (!read_vec5(sbuf, pos, v)) { fail("bad conv vec"); return; }
                            i128 d4c[2][2][2];
                            coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, 0, nullptr, nullptr, d4c);
                            Vec5Eval ev = eval_vec5_on_box(b13, v);
                            if (!ev.valid_convex) { fail("conv invalid"); return; }
                            i128 ub = eval_phi_convex_8corners(b13, ev, s51_hi, s52_hi, s53_hi, s54_hi, d4c);
                            if (!strictly_below_target(ub, t_num, t_den)) { fail("conv check FAILED"); return; }
                            st.total_leaves++; st.leaf_counts[5]++;
                        } else if (op == 0x16) {
                            Vec5 vP, vR;
                            if (!read_vec5(sbuf, pos, vP) || !read_vec5(sbuf, pos, vR)) { fail("bad PR vecs"); return; }
                            if (vP.z[4] != 1 || vP.z[3] != 0 || vR.z[4] != 1 || vR.z[3] != 1 || vR.k > 3) {
                                fail("bad PR z4/z5"); return;
                            }
                            i128 d4c[2][2][2];
                            coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, 0, nullptr, nullptr, d4c);
                            Vec5Eval evP = eval_vec5_on_box(b13, vP);
                            Vec5Eval evR = eval_vec5_on_box(b13, vR);
                            if (evR.R_lb_p <= 0) { fail("PR R_lb <= 0"); return; }
                            i128 d5_pr = 0;
                            i128 ub_pr = eval_pr_mu54_eliminated(b13, evP.P_lb_p, evR.R_lb_p,
                                                                 s51_hi, s52_hi, s53_hi, d4c, d5_pr);
                            bool ok_pr = (ub_pr < I128_MAX_VAL && strictly_below_target(ub_pr, t_num, t_den));
                            if (!ok_pr && d5_pr > 0) {
                                i128 ub_u = coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, d5_pr);
                                ok_pr = strictly_below_target(ub_u, t_num, t_den);
                            }
                            if (!ok_pr) { fail("PR check FAILED"); return; }
                            st.total_leaves++; st.leaf_counts[6]++;
                        } else if (op == 0x17) {
                            std::uint8_t eta = 0;
                            if (!read_u8(sbuf, pos, eta) || eta >= 8) { fail("bad lag eta"); return; }
                            i128 d4hi = 0;
                            coupled_psi_upper(b13.lo, b13.hi, s51_hi, s52_hi, s53_hi, s54_hi, 0, nullptr, &d4hi, nullptr);
                            if (!strictly_below_target(d4hi, t_num, t_den)) { fail("lag d4hi >= T"); return; }
                            std::array<i128, 13> sens{};
                            i128 h_ub = eval_lagrangian_baumann_upper(b13, lags[eta], t_num, t_den, sens);
                            if (!(h_ub < 0)) { fail("lag H_eta >= 0 FAILED"); return; }
                            st.total_leaves++; st.leaf_counts[7]++;
                        }
                    } else {
                        fail("illegal 13D opcode"); return;
                    }
                }
            }
            if (pos != sbuf.size()) { fail(std::string("trailing bytes in ") + fname); return; }
        }
    };

    if (nthreads == 1) {
        replay_worker(0);
    } else {
        std::vector<std::thread> ths;
        ths.reserve(nthreads);
        for (int t = 0; t < nthreads; ++t) ths.emplace_back(replay_worker, t);
        for (auto& th : ths) th.join();
    }

    for (int t = 0; t < nthreads; ++t) {
        res.total_nodes  += tstats[t].total_nodes;
        res.total_leaves += tstats[t].total_leaves;
        res.total_bytes  += tstats[t].total_bytes;
        for (int k = 0; k < 16; ++k) res.leaf_counts[k] += tstats[t].leaf_counts[k];
    }
    res.ok = !failed.load(std::memory_order_relaxed);
    res.error = first_err;
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    return res;
}

// ============================================================================
// Comprehensive Self-Test & Mathematical Soundness Verification Suite
// ============================================================================

int run_self_tests(int threads) {
    std::printf("================================================================\n");
    std::printf("EXACT 9D->13D PROVER SELF-TEST & TAMPER VERIFICATION SUITE\n");
    std::printf("================================================================\n");
    bool all_ok = true;

    // 0. Grid divisibility & signed division checks
    check_cond(4 * ((3 * Q) / 4) == 3 * Q, "Q div 4");
    check_cond(3 * ((2 * Q) / 3) == 2 * Q, "Q div 3");
    check_cond(5 * ((4 * Q) / 5) == 4 * Q, "Q div 5");
    check_cond(15 * ((8 * Q) / 15) == 8 * Q, "Q div 15");
    check_cond(2048 * (Q / 2048) == Q, "Q div 2048");
    check_cond(floor_div_i128(-1, 2) == -1 && ceil_div_i128(-1, 2) == 0, "signed div -1/2");
    check_cond(floor_div_i128(-3, 2) == -2 && ceil_div_i128(-3, 2) == -1, "signed div -3/2");
    check_cond(floor_div_i128(-4, 2) == -2 && ceil_div_i128(-4, 2) == -2, "signed div -4/2");
    check_cond(floor_div_i128(3, 2) == 1 && ceil_div_i128(3, 2) == 2, "signed div 3/2");
    std::printf("[PASS] 0. Exact grid divisibility & signed floor/ceil division\n");

    // 1. Exact KKT Lagrangian stationarity & sign check at ALL 8 champion copies p*_eta!
    {
        bool kkt_ok = true;
        Ival T_iv = iv_const(T5_NUM, T5_DEN);
        for (int eta = 0; eta < 8; ++eta) {
            auto p_q = champion_copy_q(eta);
            std::array<Ival, 13> X;
            for (int i = 0; i < 13; ++i) X[i] = iv_point_grid(p_q[i]);

            // (a) Original KKT basis (Q3(1,0,1)) -> H = 0, interior grads = 0, boundary grads strictly inward
            auto L_orig = make_champion_lagrangian(eta, false);
            Ival H_val;
            std::array<Ival, 13> G;
            eval_lagrangian_val_and_grad(X, L_orig, T_iv, H_val, G, true);
            if (!(H_val.lo <= 0 && H_val.hi >= 0 && H_val.hi - H_val.lo <= 1024)) kkt_ok = false;
            // Interior/redundant coords: 0(d2), 1(d3), 2(d4), 5(mu32), 12(mu54) must bracket 0
            for (int c : {0, 1, 2, 5, 12}) {
                if (!(G[c].lo <= 0 && G[c].hi >= 0 && G[c].hi - G[c].lo <= 4096)) kkt_ok = false;
            }
            // Boundary-active coords: 3(m21-), 4(m31 eta3), 6(m41 eta4), 7(m42-), 8(m43-), 9(m51 eta5), 10(m52-), 11(m53-)
            int eta3 = (eta & 4) ? 1 : -1;
            int eta4 = (eta & 2) ? 1 : -1;
            int eta5 = (eta & 1) ? 1 : -1;
            int expected_sign[13] = {0, 0, 0, -1, eta3, 0, eta4, -1, -1, eta5, -1, -1, 0};
            for (int c = 0; c < 13; ++c) {
                if (expected_sign[c] < 0 && !(G[c].hi < 0)) kkt_ok = false;
                if (expected_sign[c] > 0 && !(G[c].lo > 0)) kkt_ok = false;
            }

            // (b) Dominant Q3(0,0,1) Lagrangian -> H = 0, same 5 zero grads, even steeper mu53 < 0
            auto L_dom = make_champion_lagrangian(eta, true);
            eval_lagrangian_val_and_grad(X, L_dom, T_iv, H_val, G, true);
            if (!(H_val.lo <= 0 && H_val.hi >= 0 && H_val.hi - H_val.lo <= 1024)) kkt_ok = false;
            for (int c : {0, 1, 2, 5, 12}) {
                if (!(G[c].lo <= 0 && G[c].hi >= 0 && G[c].hi - G[c].lo <= 4096)) kkt_ok = false;
            }
            for (int c = 0; c < 13; ++c) {
                if (expected_sign[c] < 0 && !(G[c].hi < 0)) kkt_ok = false;
                if (expected_sign[c] > 0 && !(G[c].lo > 0)) kkt_ok = false;
            }
        }
        std::printf("[%s] 1. Exact KKT Lagrangian stationarity & signs across all 8 copies\n",
                    kkt_ok ? "PASS" : "FAIL");
        if (!kkt_ok) all_ok = false;
    }

    // 2. Exact (P, R) mu54-elimination tightness check on champion (unsplit mu54 in [-1/2, 0]!)
    {
        auto p_q = champion_copy_q(0);
        Box13 b{p_q, p_q};
        b.lo[12] = -Q / 2;
        b.hi[12] = 0; // FULL UNSPLIT INTERVAL [-1/2, 0]!
        i128 s51 = static_cast<i128>(p_q[9]) * p_q[9];
        i128 s52 = static_cast<i128>(p_q[10]) * p_q[10];
        i128 s53 = static_cast<i128>(p_q[11]) * p_q[11];
        i128 d4c[2][2][2];
        i128 m_lo = 0, d4hi = 0;
        coupled_psi_upper(b.lo, b.hi, s51, s52, s53, Q2 / 4, 0, &m_lo, &d4hi, d4c);
        Vec5Eval evP = eval_vec5_on_box(b, {3, {0, 0, 0, 0, 1}});
        Vec5Eval evR = eval_vec5_on_box(b, {3, {0, 0, 1, 1, 1}});
        i128 d5_pr = 0;
        i128 ub_pr = eval_pr_mu54_eliminated(b, evP.P_lb_p, evR.R_lb_p, s51, s52, s53, d4c, d5_pr);
        i128 exact_t5 = ceil_div_p(T5_NUM, T5_DEN);
        i128 exact_d5 = floor_div_p(8, 15);
        bool ok_pr = (d5_pr <= exact_d5) && (exact_d5 - d5_pr <= 8) &&
                     (ub_pr >= exact_t5) && (ub_pr - exact_t5 <= 32);
        std::printf("[%s] 2. Exact (P,R) mu54-elimination on champion (unsplit [-1/2,0]): d5=%s, UB=%s\n",
                    ok_pr ? "PASS" : "FAIL",
                    format_decimal(d5_pr, P_SCALE, 10).c_str(),
                    format_decimal(ub_pr, P_SCALE, 10).c_str());
        if (!ok_pr) all_ok = false;
    }

    // 3. Exact BigInt fallback positive & negative unit check
    {
        // At A_5 prefix (d2=d3=d4=1, all mu=-1/2), d5 is eliminated down to d5 >= 3/4,
        // giving exact max Delta = (105/32)*(7/3) = 245/32 = 7.65625!
        // So target 8/1 MUST prune, and target 7/1 MUST NOT prune!
        Box13 ba5;
        for (int i = 0; i < 3; ++i) ba5.lo[i] = ba5.hi[i] = Q;
        for (int i = 3; i < 13; ++i) ba5.lo[i] = ba5.hi[i] = -Q / 2;
        u64 n1 = 0, n1b = 0;
        bool ok_p  =  run_bigint_fallback(ba5, 8, 1, 4, 100, n1);
        bool ok_n0 = !run_bigint_fallback(ba5, 7, 1, 2, 100, n1b);
        // Negative: champion point with target 10/1 (< 10.01358) must NOT prune!
        auto cp = champion_copy_q(0);
        Box13 bc{cp, cp};
        u64 n2 = 0;
        bool ok_n = !run_bigint_fallback(bc, 10, 1, 2, 200, n2);
        bool ok_big = ok_p && ok_n0 && ok_n;
        std::printf("[%s] 3. Exact BigInt fallback (A5<8: %s [%llu], A5<7: %s [%llu], champ<10: %s [%llu])\n",
                    ok_big ? "PASS" : "FAIL",
                    ok_p ? "PRUNED" : "FAIL", static_cast<unsigned long long>(n1),
                    ok_n0 ? "REJECTED" : "FAIL", static_cast<unsigned long long>(n1b),
                    ok_n ? "REJECTED" : "FAIL", static_cast<unsigned long long>(n2));
        if (!ok_big) all_ok = false;
    }

    // 4. Li 4D Calibration: exact D_4 <= 4375/1024 outside the 4 Li local boxes (radius 1/1024)!
    {
        ProverConfig cfg;
        cfg.mode = ProverMode::D4_Li;
        cfg.t_num = 4375; cfg.t_den = 1024;
        cfg.threads = threads;
        cfg.pre_split_depth = 5;
        cfg.local_spec.enabled = true;
        auto s4 = run_prover(cfg);
        print_summary("4. Li 4D Exact Calibration (D_4 <= 4375/1024 outside 4 Li boxes)", cfg, s4);
        if (!s4.certified) all_ok = false;

        // Negative 4D tamper: disable local boxes -> MUST fail!
        cfg.local_spec.enabled = false;
        cfg.max_total_boxes = 150000;
        auto s4_neg = run_prover(cfg);
        print_summary("5. Li 4D Tamper (local boxes DISABLED -> must FAIL)", cfg, s4_neg);
        if (s4_neg.certified) all_ok = false;
    }

    // 6. Negative 5D Tamper: target 328125/32768 - 10^-6 (10013579/1000000) -> MUST FAIL even with local boxes enabled!
    {
        ProverConfig cfg;
        cfg.mode = ProverMode::D5_Exact;
        cfg.t_num = 10013579; cfg.t_den = 1000000;
        cfg.threads = threads;
        cfg.max_total_boxes = 200000;
        cfg.local_spec.enabled = true;
        cfg.local_spec.rad13_q.fill(Q / 2048);
        cfg.local_spec.rad_d5_q = Q / 2048;
        auto s5_neg = run_prover(cfg);
        print_summary("6. 5D Tamper (target < 328125/32768 -> must FAIL)", cfg, s5_neg);
        if (s5_neg.certified) all_ok = false;
    }

    // 6b. Negative 5D Local-Disabled Tamper: exact 328125/32768 with local boxes DISABLED -> MUST FAIL!
    {
        ProverConfig cfg;
        cfg.mode = ProverMode::D5_Exact;
        cfg.t_num = T5_NUM; cfg.t_den = T5_DEN;
        cfg.threads = threads;
        cfg.max_total_boxes = 150000;
        cfg.local_spec.enabled = false;
        auto s5_noloc = run_prover(cfg);
        print_summary("6b. 5D Tamper (exact 328125/32768, local boxes DISABLED -> must FAIL)", cfg, s5_noloc);
        if (s5_noloc.certified) all_ok = false;
    }

    // 7. Negative 5D Tail Tamper: target 9/1 -> MUST fail tails!
    {
        ProverConfig cfg;
        cfg.mode = ProverMode::D5_Exact;
        cfg.t_num = 9; cfg.t_den = 1;
        cfg.threads = threads;
        cfg.max_total_boxes = 10000;
        auto s5_tail = run_prover(cfg);
        print_summary("7. 5D Tail Tamper (target 9/1 -> must FAIL tails & B&B)", cfg, s5_tail);
        if (s5_tail.certified || s5_tail.tails_ok) all_ok = false;
    }

    std::printf("SELF-TEST SUITE VERDICT: %s\n\n", all_ok ? "ALL PASSED" : "FAILED");
    return all_ok ? 0 : 1;
}

} // namespace

int main(int argc, char** argv) {
    ProverConfig cfg;
    int hw = static_cast<int>(std::thread::hardware_concurrency());
    cfg.threads = (hw > 0) ? hw : 16;

    bool do_self_test = false;
    std::string verify_dir;
    i128 verify_t_num = 0, verify_t_den = 1;
    bool verify_disable_local = false;
    std::vector<std::pair<i128, i128>> targets;

    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--self-test") == 0) {
            do_self_test = true;
        } else if (std::strcmp(argv[i], "--verify-cert") == 0 && i + 1 < argc) {
            verify_dir = argv[++i];
        } else if (std::strcmp(argv[i], "--verify-target") == 0 && i + 1 < argc) {
            check_cond(parse_rational(argv[++i], verify_t_num, verify_t_den), "invalid --verify-target");
        } else if (std::strcmp(argv[i], "--verify-no-local") == 0) {
            verify_disable_local = true;
        } else if (std::strcmp(argv[i], "--d4") == 0) {
            cfg.mode = ProverMode::D4_Li;
        } else if (std::strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            cfg.threads = std::max(1, std::atoi(argv[++i]));
        } else if (std::strcmp(argv[i], "--no-icp") == 0) {
            cfg.use_icp = false;
        } else if (std::strcmp(argv[i], "--no-psi9pp") == 0) {
            cfg.use_psi9pp = false;
        } else if (std::strcmp(argv[i], "--psi9pp-min-depth") == 0 && i + 1 < argc) {
            cfg.psi9pp_min_depth = std::atoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--no-lag") == 0) {
            cfg.use_lagrangian = false;
        } else if (std::strcmp(argv[i], "--no-pr") == 0) {
            cfg.use_pr_elim = false;
        } else if (std::strcmp(argv[i], "--local-amp") == 0) {
            cfg.local_spec.enabled = true;
            cfg.local_spec.use_amp_boxes = true;
        } else if (std::strcmp(argv[i], "--lift-min-depth") == 0 && i + 1 < argc) {
            cfg.lift_min_depth = std::atoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--lift-max-depth") == 0 && i + 1 < argc) {
            cfg.lift_max_depth = std::atoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--lift-alpha") == 0 && i + 1 < argc) {
            i128 an = 1, ad = 1;
            check_cond(parse_rational(argv[++i], an, ad), "invalid --lift-alpha");
            cfg.lift_alpha_num = static_cast<int>(an);
            cfg.lift_alpha_den = static_cast<int>(ad);
        } else if (std::strcmp(argv[i], "--pre-split") == 0 && i + 1 < argc) {
            cfg.pre_split_depth = std::atoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--max-boxes") == 0 && i + 1 < argc) {
            cfg.max_total_boxes = std::strtoull(argv[++i], nullptr, 10);
        } else if (std::strcmp(argv[i], "--local-iso") == 0 && i + 1 < argc) {
            // Isotropic 14D local box radius p/q (e.g. 1/2048)
            i128 rn = 1, rd = 2048;
            check_cond(parse_rational(argv[++i], rn, rd), "invalid --local-iso");
            i64 rq = static_cast<i64>(floor_div_i128(checked_mul_nonneg(rn, Q128), rd));
            check_cond(rq > 0, "local-iso radius too small for Q");
            cfg.local_spec.enabled = true;
            cfg.local_spec.pre_certified_13d = false;
            cfg.local_spec.rad13_q.fill(rq);
            cfg.local_spec.rad_d5_q = rq;
        } else if (std::strcmp(argv[i], "--local-aniso-14") == 0 && i + 14 < argc) {
            // 14 exact rational radii (13 coords + d5)
            cfg.local_spec.enabled = true;
            cfg.local_spec.pre_certified_13d = false;
            for (int c = 0; c < 13; ++c) {
                i128 rn = 0, rd = 1;
                check_cond(parse_rational(argv[++i], rn, rd), "invalid --local-aniso-14 coord");
                cfg.local_spec.rad13_q[c] = static_cast<i64>(floor_div_i128(checked_mul_nonneg(rn, Q128), rd));
            }
            i128 dn = 0, dd = 1;
            check_cond(parse_rational(argv[++i], dn, dd), "invalid --local-aniso-14 d5");
            cfg.local_spec.rad_d5_q = static_cast<i64>(floor_div_i128(checked_mul_nonneg(dn, Q128), dd));
        } else if (std::strcmp(argv[i], "--local-13d") == 0 && i + 13 < argc) {
            // 13 exact rational radii of a pre-certified 13D landing box
            cfg.local_spec.enabled = true;
            cfg.local_spec.pre_certified_13d = true;
            for (int c = 0; c < 13; ++c) {
                i128 rn = 0, rd = 1;
                check_cond(parse_rational(argv[++i], rn, rd), "invalid --local-13d coord");
                cfg.local_spec.rad13_q[c] = static_cast<i64>(floor_div_i128(checked_mul_nonneg(rn, Q128), rd));
            }
        } else if (std::strcmp(argv[i], "--emit-cert") == 0 && i + 1 < argc) {
            cfg.cert_dir = argv[++i];
        } else if (std::strcmp(argv[i], "--prove") == 0 && i + 1 < argc) {
            i128 n = 0, d = 1;
            check_cond(parse_rational(argv[++i], n, d), "invalid --prove target");
            targets.push_back({n, d});
        } else {
            std::fprintf(stderr,
                "Usage: %s [--threads N] [--self-test] [--d4] [--no-icp] [--no-lag] [--no-pr]\n"
                "          [--lift-min-depth D] [--lift-max-depth D] [--lift-alpha p/q] [--pre-split D]\n"
                "          [--max-boxes N] [--local-iso p/q] [--local-aniso-14 r0..r12 rd5]\n"
                "          [--local-13d r0..r12] [--emit-cert DIR] [--prove p/q ...]\n", argv[0]);
            return 2;
        }
    }

    std::printf("C++20 Exact Zero-Float 9D->13D Hierarchical B&B Prover for D_5\n");
    std::printf("Config: Q = 15 * 2^%lld (%lld), P = 2^%d, threads = %d, icp=%d, pr=%d, lag=%d, ZERO floats\n\n",
                static_cast<long long>(Q_SHIFT), static_cast<long long>(Q), P_SHIFT,
                cfg.threads, cfg.use_icp ? 1 : 0, cfg.use_pr_elim ? 1 : 0, cfg.use_lagrangian ? 1 : 0);

    int rc = 0;
    if (do_self_test) {
        if (run_self_tests(cfg.threads) != 0) rc = 1;
    }
    for (const auto& [tn, td] : targets) {
        cfg.t_num = tn;
        cfg.t_den = td;
        auto s = run_prover(cfg);
        const char* title = (cfg.mode == ProverMode::D4_Li)
                            ? "D_4 Li Exact Certification"
                            : "D_5 Exact 9D->13D Certification";
        print_summary(title, cfg, s);
        if (!s.certified) rc = 1;
    }
    if (!verify_dir.empty()) {
        auto vs = verify_cert_dir(verify_dir, verify_t_num, verify_t_den, cfg.threads, !verify_disable_local);
        std::printf("=== ZERO-SEARCH CERT_V1 REPLAY: %s ===\n", verify_dir.c_str());
        std::printf("Verdict: %s | elapsed: %lld ms | nodes: %llu | leaves: %llu | bytes: %llu\n",
                    vs.ok ? "VERIFIED_PASS" : "VERIFICATION_FAILED",
                    static_cast<long long>(vs.elapsed_ms),
                    static_cast<unsigned long long>(vs.total_nodes),
                    static_cast<unsigned long long>(vs.total_leaves),
                    static_cast<unsigned long long>(vs.total_bytes));
        std::printf("Leaf opcodes: infeas4=%llu, psi9+=%llu, psi13=%llu, mono=%llu, vecU=%llu, conv=%llu, PR=%llu, lag=%llu, loc9=%llu, loc13=%llu\n",
                    static_cast<unsigned long long>(vs.leaf_counts[0]),
                    static_cast<unsigned long long>(vs.leaf_counts[1]),
                    static_cast<unsigned long long>(vs.leaf_counts[2]),
                    static_cast<unsigned long long>(vs.leaf_counts[3]),
                    static_cast<unsigned long long>(vs.leaf_counts[4]),
                    static_cast<unsigned long long>(vs.leaf_counts[5]),
                    static_cast<unsigned long long>(vs.leaf_counts[6]),
                    static_cast<unsigned long long>(vs.leaf_counts[7]),
                    static_cast<unsigned long long>(vs.leaf_counts[8]),
                    static_cast<unsigned long long>(vs.leaf_counts[9]));
        if (!vs.ok) {
            std::printf("Error: %s\n", vs.error.c_str());
            rc = 1;
        }
        std::printf("\n");
    }
    return rc;
}
