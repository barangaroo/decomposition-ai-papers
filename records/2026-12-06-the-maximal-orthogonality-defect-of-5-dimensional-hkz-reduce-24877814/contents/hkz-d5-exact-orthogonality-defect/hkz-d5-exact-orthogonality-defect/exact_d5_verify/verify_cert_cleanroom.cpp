// Clean-Room Zero-Float C++20 Exact Certificate Verifier for D_5 = 328125/32768
// ==============================================================================
// Written 100% from scratch solely from exact_d5_cpp/CERT_FORMAT.md.
//
// Strict guarantees:
//   - ZERO IEEE-754 binary/decimal arithmetic types or math/fenv headers.
//   - Independent exact arithmetic:
//       * Exact __int128 rational arithmetic over Q^3 for 0x10 (infeas4).
//       * Exact integer grid containment for 0x18 (loc9) and 0x19 (loc13).
//       * Independent 2^44 outward-rounded dyadic interval arithmetic backed by
//         exact unsigned 256-bit arithmetic (U256) with checked __int128 bounds
//         and verified exact U256 integer square roots (r^2 <= n < (r+1)^2).
//       * Exact forward-mode interval AD (Jet13) for 0x17 (lag).
//   - Built-in FIPS 180-4 SHA-256 digests for manifest, root_tree, and all shards.
//   - Complete partition cover check: 8 exact root orthants, exact bisection
//     midpoints, exact 9D->13D lift, every shard referenced exactly once, exact
//     match with manifest boxes, exact tree leaf invariant, zero trailing bytes.
//   - Explicit verification of EVERY precondition on EVERY leaf.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

using I128 = __int128;
using U128 = unsigned __int128;

// =============================================================================
// 1. BUILT-IN FIPS 180-4 SHA-256 (ZERO EXTERNAL DEPENDENCIES)
// =============================================================================

struct Sha256 {
    uint32_t h[8];
    uint8_t buf[64];
    size_t buf_len;
    uint64_t total_bits;

    static constexpr uint32_t K[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
        0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
        0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
        0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
        0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
        0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
        0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
        0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
        0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u,
    };

    static inline uint32_t rotr(uint32_t x, uint32_t n) {
        return (x >> n) | (x << (32u - n));
    }

    Sha256() { reset(); }

    void reset() {
        h[0] = 0x6a09e667u; h[1] = 0xbb67ae85u;
        h[2] = 0x3c6ef372u; h[3] = 0xa54ff53au;
        h[4] = 0x510e527fu; h[5] = 0x9b05688cu;
        h[6] = 0x1f83d9abu; h[7] = 0x5be0cd19u;
        buf_len = 0;
        total_bits = 0;
    }

    void compress(const uint8_t block[64]) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(block[4 * i]) << 24)
                 | (static_cast<uint32_t>(block[4 * i + 1]) << 16)
                 | (static_cast<uint32_t>(block[4 * i + 2]) << 8)
                 | static_cast<uint32_t>(block[4 * i + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t temp1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t temp2 = S0 + maj;
            hh = g; g = f; f = e; e = d + temp1;
            d = c; c = b; b = a; a = temp1 + temp2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }

    void update(const uint8_t* data, size_t len) {
        total_bits += static_cast<uint64_t>(len) * 8u;
        size_t i = 0;
        if (buf_len > 0) {
            while (i < len && buf_len < 64) {
                buf[buf_len++] = data[i++];
            }
            if (buf_len == 64) {
                compress(buf);
                buf_len = 0;
            }
        }
        while (i + 64 <= len) {
            compress(data + i);
            i += 64;
        }
        while (i < len) {
            buf[buf_len++] = data[i++];
        }
    }

    std::string final_hex() {
        uint8_t pad = 0x80u;
        uint64_t bits = total_bits;
        buf[buf_len++] = pad;
        if (buf_len > 56) {
            while (buf_len < 64) buf[buf_len++] = 0;
            compress(buf);
            buf_len = 0;
        }
        while (buf_len < 56) buf[buf_len++] = 0;
        for (int i = 7; i >= 0; --i) {
            buf[buf_len++] = static_cast<uint8_t>((bits >> (i * 8)) & 0xffu);
        }
        compress(buf);
        static const char hex[] = "0123456789abcdef";
        std::string out(64, '0');
        for (int i = 0; i < 8; ++i) {
            for (int j = 0; j < 8; ++j) {
                out[8 * i + j] = hex[(h[i] >> (28 - 4 * j)) & 0xfu];
            }
        }
        return out;
    }

    static std::string hash_bytes(const std::vector<uint8_t>& v) {
        Sha256 s;
        if (!v.empty()) s.update(v.data(), v.size());
        return s.final_hex();
    }
};

// =============================================================================
// 2. EXACT UNSIGNED 256-BIT ARITHMETIC & CHECKED 2^44 OUTWARD-ROUNDED DYADICS
// =============================================================================

[[noreturn]] void fatal(const std::string& msg) {
    std::cerr << "[FATAL] " << msg << "\n";
    std::exit(2);
}

struct U256 {
    U128 lo;
    U128 hi;
};

static inline bool u256_is_zero(U256 a) { return a.lo == 0 && a.hi == 0; }

static inline bool u256_lt(U256 a, U256 b) {
    return (a.hi < b.hi) || (a.hi == b.hi && a.lo < b.lo);
}

static inline bool u256_le(U256 a, U256 b) {
    return (a.hi < b.hi) || (a.hi == b.hi && a.lo <= b.lo);
}

static inline U256 u256_sub(U256 a, U256 b) {
    U128 borrow = (a.lo < b.lo) ? U128(1) : U128(0);
    return {a.lo - b.lo, a.hi - b.hi - borrow};
}

static inline U256 u256_mul_u128(U128 a, U128 b) {
    uint64_t a0 = static_cast<uint64_t>(a);
    uint64_t a1 = static_cast<uint64_t>(a >> 64);
    uint64_t b0 = static_cast<uint64_t>(b);
    uint64_t b1 = static_cast<uint64_t>(b >> 64);

    U128 p00 = static_cast<U128>(a0) * b0;
    U128 p01 = static_cast<U128>(a0) * b1;
    U128 p10 = static_cast<U128>(a1) * b0;
    U128 p11 = static_cast<U128>(a1) * b1;

    U128 mid = (p00 >> 64) + static_cast<uint64_t>(p01) + static_cast<uint64_t>(p10);
    U128 lo = (p00 & static_cast<uint64_t>(-1)) | (mid << 64);
    U128 hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    return {lo, hi};
}

static inline U256 u256_shl(U256 a, unsigned s) {
    if (s == 0) return a;
    if (s >= 256) return {0, 0};
    if (s >= 128) return {0, a.lo << (s - 128)};
    return {a.lo << s, (a.hi << s) | (a.lo >> (128 - s))};
}

static inline int u256_msb(U256 a) {
    if (a.hi != 0) {
        uint64_t h1 = static_cast<uint64_t>(a.hi >> 64);
        if (h1 != 0) return 255 - __builtin_clzll(h1);
        return 191 - __builtin_clzll(static_cast<uint64_t>(a.hi));
    }
    if (a.lo != 0) {
        uint64_t l1 = static_cast<uint64_t>(a.lo >> 64);
        if (l1 != 0) return 127 - __builtin_clzll(l1);
        return 63 - __builtin_clzll(static_cast<uint64_t>(a.lo));
    }
    return -1;
}

static inline void u256_divmod_u128(U256 num, U128 den, U256& q_out, U128& r_out) {
    if (den == 0) fatal("u256_divmod_u128: division by zero");
    if (num.hi == 0) {
        q_out = {num.lo / den, 0};
        r_out = num.lo % den;
        return;
    }
    U256 q{0, 0};
    U256 rem{0, 0};
    U256 d256{den, 0};
    int top = u256_msb(num);
    for (int i = top; i >= 0; --i) {
        // rem = (rem << 1) | bit_i(num)
        U128 bit = (i >= 128) ? ((num.hi >> (i - 128)) & U128(1))
                              : ((num.lo >> i) & U128(1));
        rem.hi = (rem.hi << 1) | (rem.lo >> 127);
        rem.lo = (rem.lo << 1) | bit;
        if (!u256_lt(rem, d256)) {
            rem = u256_sub(rem, d256);
            if (i >= 128) q.hi |= (U128(1) << (i - 128));
            else q.lo |= (U128(1) << i);
        }
    }
    q_out = q;
    r_out = rem.lo;
}

static inline U128 u256_isqrt(U256 n) {
    if (u256_is_zero(n)) return 0;
    int top = u256_msb(n);
    int bit_pos = top / 2;
    U128 res = 0;
    for (int b = bit_pos; b >= 0; --b) {
        U128 cand = res | (U128(1) << b);
        if (u256_le(u256_mul_u128(cand, cand), n)) {
            res = cand;
        }
    }
    // Runtime exactness assertion: res^2 <= n < (res+1)^2
    if (!u256_le(u256_mul_u128(res, res), n)) fatal("u256_isqrt lower bound failed");
    U128 res1 = res + 1;
    if (res1 != 0 && u256_le(u256_mul_u128(res1, res1), n)) fatal("u256_isqrt upper bound failed");
    return res;
}

// Independent dyadic precision: S = 2^44 (16,384x finer than producer's 2^30)
static constexpr unsigned D_SHIFT = 44;
static constexpr I128 D_ONE = (I128(1) << D_SHIFT);
static constexpr I128 I128_SAFE_LIM = (I128(1) << 116);

static inline U128 abs_u128(I128 x) {
    return (x < 0) ? static_cast<U128>(-x) : static_cast<U128>(x);
}

static inline I128 chk_range(I128 x) {
    if (x > I128_SAFE_LIM || x < -I128_SAFE_LIM) fatal("I128 range overflow");
    return x;
}

static inline I128 chk_add(I128 a, I128 b) { return chk_range(a + b); }
static inline I128 chk_sub(I128 a, I128 b) { return chk_range(a - b); }

static inline I128 mul_floor(I128 a, I128 b) {
    if (a == 0 || b == 0) return 0;
    bool neg = (a < 0) != (b < 0);
    U256 p = u256_mul_u128(abs_u128(a), abs_u128(b));
    U128 mask = (U128(1) << D_SHIFT) - 1;
    bool rem = (p.lo & mask) != 0;
    U128 q_hi = p.hi >> D_SHIFT;
    if (q_hi != 0) fatal("mul_floor overflow above 128 bits");
    U128 q = (p.lo >> D_SHIFT) | (p.hi << (128 - D_SHIFT));
    if (q > static_cast<U128>(I128_SAFE_LIM)) fatal("mul_floor overflow");
    if (!neg) return static_cast<I128>(q);
    return -static_cast<I128>(q + (rem ? 1 : 0));
}

static inline I128 mul_ceil(I128 a, I128 b) {
    return -mul_floor(-a, b);
}

static inline I128 div_floor(I128 a, I128 b) {
    if (b == 0) fatal("div_floor by zero");
    if (b < 0) { a = -a; b = -b; }
    if (a == 0) return 0;
    bool neg = (a < 0);
    U256 num = u256_shl({abs_u128(a), 0}, D_SHIFT);
    U256 q;
    U128 r;
    u256_divmod_u128(num, static_cast<U128>(b), q, r);
    if (q.hi != 0 || q.lo > static_cast<U128>(I128_SAFE_LIM)) fatal("div_floor overflow");
    if (!neg) return static_cast<I128>(q.lo);
    return -static_cast<I128>(q.lo + (r != 0 ? 1 : 0));
}

static inline I128 div_ceil(I128 a, I128 b) {
    return -div_floor(-a, b);
}

static inline I128 frac_floor(I128 num, I128 den) {
    return div_floor(num, den);
}

static inline I128 frac_ceil(I128 num, I128 den) {
    return div_ceil(num, den);
}

static inline I128 sqrt_floor(I128 a) {
    if (a <= 0) return 0;
    U256 scaled = u256_shl({static_cast<U128>(a), 0}, D_SHIFT);
    U128 r = u256_isqrt(scaled);
    if (r > static_cast<U128>(I128_SAFE_LIM)) fatal("sqrt_floor overflow");
    return static_cast<I128>(r);
}

// Rigorous closed dyadic interval [lo / 2^44, hi / 2^44]
struct Iv {
    I128 lo;
    I128 hi;

    static inline Iv exact_int(I128 k) {
        I128 v = chk_range(k * D_ONE);
        return {v, v};
    }
    static inline Iv from_frac(I128 num, I128 den) {
        return {frac_floor(num, den), frac_ceil(num, den)};
    }
    static inline Iv from_grid(int64_t lo_g, int64_t hi_g, int64_t Q) {
        return {frac_floor(lo_g, Q), frac_ceil(hi_g, Q)};
    }
    static inline Iv from_grid_pt(int64_t g, int64_t Q) {
        return {frac_floor(g, Q), frac_ceil(g, Q)};
    }
};

static inline Iv iv_add(Iv a, Iv b) { return {chk_add(a.lo, b.lo), chk_add(a.hi, b.hi)}; }
static inline Iv iv_sub(Iv a, Iv b) { return {chk_sub(a.lo, b.hi), chk_sub(a.hi, b.lo)}; }

static inline Iv iv_mul(Iv a, Iv b) {
    I128 f1 = mul_floor(a.lo, b.lo);
    I128 f2 = mul_floor(a.lo, b.hi);
    I128 f3 = mul_floor(a.hi, b.lo);
    I128 f4 = mul_floor(a.hi, b.hi);
    I128 c1 = mul_ceil(a.lo, b.lo);
    I128 c2 = mul_ceil(a.lo, b.hi);
    I128 c3 = mul_ceil(a.hi, b.lo);
    I128 c4 = mul_ceil(a.hi, b.hi);
    I128 lo = std::min(std::min(f1, f2), std::min(f3, f4));
    I128 hi = std::max(std::max(c1, c2), std::max(c3, c4));
    return {lo, hi};
}

static inline Iv iv_sq(Iv a) {
    I128 lo;
    if (a.lo <= 0 && a.hi >= 0) {
        lo = 0;
    } else {
        lo = std::min(mul_floor(a.lo, a.lo), mul_floor(a.hi, a.hi));
    }
    I128 hi = std::max(mul_ceil(a.lo, a.lo), mul_ceil(a.hi, a.hi));
    return {lo, hi};
}

static inline Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0 && b.hi >= 0) fatal("iv_div by interval containing zero");
    I128 f1 = div_floor(a.lo, b.lo);
    I128 f2 = div_floor(a.lo, b.hi);
    I128 f3 = div_floor(a.hi, b.lo);
    I128 f4 = div_floor(a.hi, b.hi);
    I128 c1 = div_ceil(a.lo, b.lo);
    I128 c2 = div_ceil(a.lo, b.hi);
    I128 c3 = div_ceil(a.hi, b.lo);
    I128 c4 = div_ceil(a.hi, b.hi);
    I128 lo = std::min(std::min(f1, f2), std::min(f3, f4));
    I128 hi = std::max(std::max(c1, c2), std::max(c3, c4));
    return {lo, hi};
}

// Exact test: (x / 2^D_SHIFT) < (t_num / t_den)
static inline bool dyadic_lt_target(I128 x, I128 t_num, I128 t_den) {
    if (x <= 0) return t_num > 0;
    U256 lhs = u256_mul_u128(static_cast<U128>(x), static_cast<U128>(t_den));
    U256 rhs = u256_shl({static_cast<U128>(t_num), 0}, D_SHIFT);
    return u256_lt(lhs, rhs);
}

// =============================================================================
// 3. EXACT FORWARD-MODE INTERVAL AD (Jet13) FOR OPCODE 0x17
// =============================================================================

struct Jet13 {
    Iv v;
    std::array<Iv, 13> g;

    static Jet13 constant(Iv c) {
        Jet13 r;
        r.v = c;
        for (int i = 0; i < 13; ++i) r.g[i] = {0, 0};
        return r;
    }
    static Jet13 variable(Iv iv, int idx) {
        Jet13 r = constant(iv);
        r.g[idx] = {D_ONE, D_ONE};
        return r;
    }
};

static inline Jet13 jet_add(const Jet13& a, const Jet13& b) {
    Jet13 r;
    r.v = iv_add(a.v, b.v);
    for (int i = 0; i < 13; ++i) r.g[i] = iv_add(a.g[i], b.g[i]);
    return r;
}
static inline Jet13 jet_add_c(const Jet13& a, Iv c) {
    Jet13 r = a;
    r.v = iv_add(a.v, c);
    return r;
}
static inline Jet13 jet_sub(const Jet13& a, const Jet13& b) {
    Jet13 r;
    r.v = iv_sub(a.v, b.v);
    for (int i = 0; i < 13; ++i) r.g[i] = iv_sub(a.g[i], b.g[i]);
    return r;
}
static inline Jet13 jet_sub_c(const Jet13& a, Iv c) {
    Jet13 r = a;
    r.v = iv_sub(a.v, c);
    return r;
}
static inline Jet13 jet_mul(const Jet13& a, const Jet13& b) {
    Jet13 r;
    r.v = iv_mul(a.v, b.v);
    for (int i = 0; i < 13; ++i) {
        r.g[i] = iv_add(iv_mul(a.v, b.g[i]), iv_mul(b.v, a.g[i]));
    }
    return r;
}
static inline Jet13 jet_mul_c(const Jet13& a, Iv c) {
    Jet13 r;
    r.v = iv_mul(a.v, c);
    for (int i = 0; i < 13; ++i) r.g[i] = iv_mul(a.g[i], c);
    return r;
}
static inline Jet13 jet_sq(const Jet13& a) {
    Jet13 r;
    r.v = iv_sq(a.v);
    Iv two_v = iv_add(a.v, a.v);
    for (int i = 0; i < 13; ++i) r.g[i] = iv_mul(two_v, a.g[i]);
    return r;
}
static inline Jet13 jet_div_var(const Jet13& num, const Jet13& den_var, int den_idx) {
    // den_var is a single coordinate variable d_j (so only g[den_idx] == 1)
    Jet13 r;
    Iv inv_d = iv_div({D_ONE, D_ONE}, den_var.v);
    Iv inv_d2 = iv_div({D_ONE, D_ONE}, iv_sq(den_var.v));
    r.v = iv_mul(num.v, inv_d);
    for (int i = 0; i < 13; ++i) {
        Iv term = iv_mul(num.g[i], inv_d);
        if (i == den_idx) {
            term = iv_sub(term, iv_mul(num.v, inv_d2));
        }
        r.g[i] = term;
    }
    return r;
}

// =============================================================================
// 4. CONSTANTS, TABLES & MATHEMATICAL LEAF VERIFIERS
// =============================================================================

static constexpr int64_t Q_EXPECTED = 3932160;
static constexpr I128 T5_NUM = 328125;
static constexpr I128 T5_DEN = 32768;

struct Hkz4Row {
    int f;
    int8_t z[4];
};

static constexpr Hkz4Row HKZ4_TABLE[21] = {
    {3, { 0,  0,  0,  1}},
    {2, { 0,  0,  1,  0}},
    {2, { 0,  0,  0,  1}},
    {2, { 0,  0,  1,  1}},
    {2, { 0,  1,  1,  1}},
    {1, { 0,  1,  0,  0}},
    {1, { 0,  0,  1,  0}},
    {1, { 0,  1,  1,  0}},
    {1, { 1,  1,  1,  0}},
    {1, {-1, -1,  0,  1}},
    {1, { 0, -1,  0,  1}},
    {1, { 0,  0,  0,  1}},
    {1, { 0,  1,  0,  1}},
    {1, { 1,  1,  0,  1}},
    {1, {-1, -1,  1,  1}},
    {1, { 0, -1,  1,  1}},
    {1, {-1,  0,  1,  1}},
    {1, { 0,  0,  1,  1}},
    {1, { 1,  0,  1,  1}},
    {1, { 0,  1,  1,  1}},
    {1, { 1,  1,  1,  1}},
};

// Map (i, j) with 1 <= j < i <= 5 to coordinate index 3..12
static inline int mu_idx(int i, int j) {
    // i=2: 3; i=3: 4,5; i=4: 6,7,8; i=5: 9,10,11,12
    static constexpr int row_base[6] = {0, 0, 2, 3, 5, 8};
    return row_base[i] + j;
}

struct Vec5 {
    uint8_t k;
    int8_t z[5];
};

struct Box13 {
    int64_t lo[13];
    int64_t hi[13];
    bool is_13d;
};

struct VerifyConfig {
    int64_t Q;
    I128 T_num;
    I128 T_den;
    int local_amp;
};

// Exact integer 0x10 (infeas4) verification over common denominator Q^3 in I128
static bool verify_leaf_0x10_exact(int8_t w, const Box13& b, int64_t Q) {
    if (w == -1) {
        return (4 * b.hi[0] < 3 * Q)
            || (3 * b.hi[1] < 2 * Q)
            || (2 * b.hi[2] < 1 * Q)
            || (4 * b.hi[1] < 3 * b.lo[0])
            || (4 * b.hi[2] < 3 * b.lo[1])
            || (3 * b.hi[2] < 2 * b.lo[0]);
    }
    if (w < 0 || w > 20) return false;
    const Hkz4Row& row = HKZ4_TABLE[w];
    int f = row.f;
    I128 d_lo[5] = {0, Q, b.lo[0], b.lo[1], b.lo[2]};
    I128 d_hi[5] = {0, Q, b.hi[0], b.hi[1], b.hi[2]};
    I128 Q2 = static_cast<I128>(Q) * Q;
    I128 sum = 0; // exact numerator over Q^3
    for (int j = f; j <= 4; ++j) {
        I128 c_lo = static_cast<I128>(row.z[j - 1]) * Q;
        I128 c_hi = c_lo;
        for (int k = j + 1; k <= 4; ++k) {
            int zk = row.z[k - 1];
            if (zk > 0) {
                c_lo += zk * static_cast<I128>(b.lo[mu_idx(k, j)]);
                c_hi += zk * static_cast<I128>(b.hi[mu_idx(k, j)]);
            } else if (zk < 0) {
                c_lo += zk * static_cast<I128>(b.hi[mu_idx(k, j)]);
                c_hi += zk * static_cast<I128>(b.lo[mu_idx(k, j)]);
            }
        }
        I128 sq1 = c_lo * c_lo;
        I128 sq2 = c_hi * c_hi;
        I128 csq = (sq1 >= sq2) ? sq1 : sq2; // exact numerator over Q^2
        if (j == f) {
            I128 diff = csq - Q2;
            sum += ((diff >= 0) ? d_hi[f] : d_lo[f]) * diff;
        } else {
            sum += d_hi[j] * csq;
        }
    }
    return sum < 0;
}

// Helper: Delta_sbar evaluated at interval corners (d2, d3, d4)
static Iv eval_delta4_iv(Iv d2, Iv d3, Iv d4, const Iv s_hi_iv[6][6], Iv s43_iv) {
    Iv one{D_ONE, D_ONE};
    Iv f2 = iv_add(one, iv_div(s_hi_iv[2][1], d2));
    Iv f3 = iv_add(one, iv_div(iv_add(s_hi_iv[3][1], iv_mul(d2, s_hi_iv[3][2])), d3));
    Iv f4 = iv_add(one, iv_div(iv_add(iv_add(s_hi_iv[4][1], iv_mul(d2, s_hi_iv[4][2])), iv_mul(d3, s43_iv)), d4));
    return iv_mul(iv_mul(f2, f3), f4);
}

static I128 compute_delta4_bar_hi(const Box13& b, int64_t Q, const Iv s_hi_iv[6][6]) {
    Iv d2_c[2] = {Iv::from_grid_pt(b.lo[0], Q), Iv::from_grid_pt(b.hi[0], Q)};
    Iv d3_c[2] = {Iv::from_grid_pt(b.lo[1], Q), Iv::from_grid_pt(b.hi[1], Q)};
    Iv d4_lo_pt = Iv::from_grid_pt(b.lo[2], Q);
    I128 mx = 0;
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            Iv v = eval_delta4_iv(d2_c[i], d3_c[j], d4_lo_pt, s_hi_iv, s_hi_iv[4][3]);
            if (v.hi > mx) mx = v.hi;
        }
    }
    I128 d4_cap = frac_ceil(4375, 1024);
    return (mx < d4_cap) ? mx : d4_cap;
}

static I128 h_func_lo(I128 d4_lo, I128 R_lo) {
    if (R_lo <= d4_lo) {
        return mul_floor(frac_floor(3, 4), d4_lo);
    }
    if (R_lo >= chk_add(d4_lo, d4_lo)) {
        return d4_lo;
    }
    I128 four_d4 = chk_range(d4_lo * 4);
    I128 r2_hi = mul_ceil(R_lo, R_lo);
    I128 term_hi = div_ceil(r2_hi, four_d4);
    return chk_sub(R_lo, term_hi);
}

// Sound upper bound on Psi_bar (CERT_FORMAT.md Sec 3.2)
static I128 eval_psi_bar_hi(
    const Box13& b, int64_t Q, const I128 s5_hi[4], I128 d5_extra_lo,
    uint64_t& kz_shortcut_hits
) {
    // Check 4*d4_hi < 3*d3_lo (strictly KZ-infeasible box)
    if (4 * b.hi[2] < 3 * b.lo[1]) {
        kz_shortcut_hits++;
        return 0;
    }

    Iv d2_c[2] = {Iv::from_grid_pt(b.lo[0], Q), Iv::from_grid_pt(b.hi[0], Q)};
    Iv d3_c[2] = {Iv::from_grid_pt(b.lo[1], Q), Iv::from_grid_pt(b.hi[1], Q)};
    Iv d4_c[2] = {Iv::from_grid_pt(b.lo[2], Q), Iv::from_grid_pt(b.hi[2], Q)};

    I128 d2_lo = d2_c[0].lo, d2_hi = d2_c[1].hi;
    I128 d3_lo = d3_c[0].lo, d3_hi = d3_c[1].hi;
    I128 d4_lo = d4_c[0].lo, d4_hi = d4_c[1].hi;

    Iv s_hi_iv[6][6];
    I128 s_lo[6][6];
    for (int i = 2; i <= 4; ++i) {
        for (int j = 1; j < i; ++j) {
            Iv mu_iv = Iv::from_grid(b.lo[mu_idx(i, j)], b.hi[mu_idx(i, j)], Q);
            Iv sq = iv_sq(mu_iv);
            s_hi_iv[i][j] = {sq.hi, sq.hi};
            s_lo[i][j] = sq.lo;
        }
    }

    I128 d4_bar_hi = compute_delta4_bar_hi(b, Q, s_hi_iv);

    // M_3^lb (all floor-rounded)
    int64_t a_lo_g = (b.hi[8] < 0) ? (-b.hi[8]) : ((b.lo[8] > 0) ? b.lo[8] : 0);
    I128 a_lo = frac_floor(a_lo_g, Q);
    I128 half_d = D_ONE >> 1;
    I128 half_minus_a_hi = chk_sub(half_d, a_lo); // since a_lo is floor, 1/2 - a_lo is ceil!
    I128 rA_lo = mul_floor(d3_lo, chk_sub(D_ONE, mul_ceil(half_minus_a_hi, half_minus_a_hi)));
    I128 A_lo = h_func_lo(d4_lo, rA_lo);

    I128 one_minus_a_hi = chk_sub(D_ONE, a_lo);
    I128 oma2_div4_hi = (mul_ceil(one_minus_a_hi, one_minus_a_hi) + 3) >> 2;
    I128 B_raw = chk_sub(mul_floor(d3_lo, chk_sub(D_ONE, oma2_div4_hi)), (d4_hi + 3) >> 2);
    I128 B_lo = (B_raw > 0) ? B_raw : 0;

    I128 u2_arg_lo = chk_sub(D_ONE, div_ceil(d4_hi, d3_lo));
    I128 u2_min_lo = (u2_arg_lo > 0) ? sqrt_floor(u2_arg_lo) : 0;
    I128 c_arg_hi = chk_sub(one_minus_a_hi, u2_min_lo);
    if (c_arg_hi < 0) c_arg_hi = 0;
    I128 rC_lo = mul_floor(d3_lo, chk_sub(D_ONE, mul_ceil(c_arg_hi, c_arg_hi)));
    I128 C_lo = h_func_lo(d4_lo, rC_lo);
    I128 m3_lb = std::min(A_lo, std::min(B_lo, C_lo));

    I128 d4_s54_lo = mul_floor(chk_sub(D_ONE, s5_hi[3]), d4_lo);
    I128 m_lo = d2_lo >> 1;
    m_lo = std::max(m_lo, mul_floor(frac_floor(2, 3), d3_lo));
    m_lo = std::max(m_lo, mul_floor(frac_floor(3, 4), d4_lo));
    m_lo = std::max(m_lo, m3_lb);
    m_lo = std::max(m_lo, d4_s54_lo);
    m_lo = std::max(m_lo, d5_extra_lo);
    if (m_lo <= 0) fatal("eval_psi_bar_hi: non-positive m_lo");

    Iv s5_iv[4];
    for (int i = 0; i < 4; ++i) s5_iv[i] = {s5_hi[i], s5_hi[i]};
    Iv one{D_ONE, D_ONE};
    Iv m_lo_iv{m_lo, m_lo};
    Iv d4_s54_iv{d4_s54_lo, d4_s54_lo};
    Iv half_iv{half_d, half_d};
    Iv two_thirds_iv = Iv::from_frac(2, 3);

    auto N5_iv = [&](Iv d2, Iv d3, Iv d4) -> Iv {
        return iv_add(iv_add(s5_iv[0], iv_mul(d2, s5_iv[1])),
                      iv_add(iv_mul(d3, s5_iv[2]), iv_mul(d4, s5_iv[3])));
    };

    // Branch 1 (U1)
    I128 best_u = I128_SAFE_LIM;
    for (int mode = 0; mode < 3; ++mode) {
        I128 mx = 0;
        for (int i = 0; i < 2; ++i) {
            for (int j = 0; j < 2; ++j) {
                for (int k = 0; k < 2; ++k) {
                    Iv D = (mode == 0) ? iv_mul(half_iv, d2_c[i])
                         : (mode == 1) ? iv_mul(two_thirds_iv, d3_c[j])
                                       : m_lo_iv;
                    Iv d4v = eval_delta4_iv(d2_c[i], d3_c[j], d4_c[k], s_hi_iv, s_hi_iv[4][3]);
                    Iv val = iv_mul(d4v, iv_add(one, iv_div(N5_iv(d2_c[i], d3_c[j], d4_c[k]), D)));
                    if (val.hi > mx) mx = val.hi;
                }
            }
        }
        if (mx < best_u) best_u = mx;
    }
    // Branch 1d: D = (1 - s54) * d4_lo (4 corners)
    {
        I128 mx = 0;
        for (int i = 0; i < 2; ++i) {
            for (int j = 0; j < 2; ++j) {
                Iv d4v = eval_delta4_iv(d2_c[i], d3_c[j], d4_c[0], s_hi_iv, s_hi_iv[4][3]);
                Iv val = iv_mul(d4v, iv_add(one, iv_div(N5_iv(d2_c[i], d3_c[j], d4_c[0]), d4_s54_iv)));
                if (val.hi > mx) mx = val.hi;
            }
        }
        if (mx < best_u) best_u = mx;
    }
    // Branch 1e: d4_bar * (1 + N5(hi) / m_lo)
    {
        Iv n5_top = N5_iv({d2_hi, d2_hi}, {d3_hi, d3_hi}, {d4_hi, d4_hi});
        Iv val = iv_mul({d4_bar_hi, d4_bar_hi}, iv_add(one, iv_div(n5_top, m_lo_iv)));
        if (val.hi < best_u) best_u = val.hi;
    }

    // Branch 2 (U2)
    Iv d3_exact = Iv::from_frac(25, 12);
    Iv s43_c[2] = {{s_lo[4][3], s_lo[4][3]}, s_hi_iv[4][3]};
    auto A2_iv = [&](Iv d2, Iv d3, Iv s43) -> Iv {
        Iv f2 = iv_add(one, iv_div(s_hi_iv[2][1], d2));
        Iv f3 = iv_add(one, iv_div(iv_add(s_hi_iv[3][1], iv_mul(d2, s_hi_iv[3][2])), d3));
        Iv den = iv_add(d4_c[0], iv_mul(d3, s43));
        Iv f4p = iv_add(one, iv_div(iv_add(s_hi_iv[4][1], iv_mul(d2, s_hi_iv[4][2])), den));
        return iv_mul(iv_mul(d3_exact, iv_mul(f2, f3)), f4p);
    };
    for (int mode = 0; mode < 4; ++mode) {
        I128 mx = 0;
        for (int i = 0; i < 2; ++i) {
            for (int j = 0; j < 2; ++j) {
                for (int k = 0; k < 2; ++k) {
                    Iv D = (mode == 0) ? iv_mul(half_iv, d2_c[i])
                         : (mode == 1) ? iv_mul(two_thirds_iv, d3_c[j])
                         : (mode == 2) ? d4_s54_iv
                                       : m_lo_iv;
                    Iv a2 = A2_iv(d2_c[i], d3_c[j], s43_c[k]);
                    Iv d4v = eval_delta4_iv(d2_c[i], d3_c[j], d4_c[0], s_hi_iv, s43_c[k]);
                    Iv n5_12 = iv_add(s5_iv[0], iv_mul(d2_c[i], s5_iv[1]));
                    Iv val = iv_add(a2, iv_mul(d4v, iv_div(n5_12, D)));
                    if (val.hi > mx) mx = val.hi;
                }
            }
        }
        if (mx < best_u) best_u = mx;
    }
    // Branch 2e
    {
        I128 a2_d2 = std::max(A2_iv(d2_c[0], d3_c[0], s43_c[0]).hi,
                              A2_iv(d2_c[1], d3_c[0], s43_c[0]).hi);
        Iv d3sq = Iv::from_frac(625, 144);
        Iv den = iv_add({d4_lo, d4_lo}, iv_mul({d3_lo, d3_lo}, s43_c[0]));
        Iv num = iv_add(s_hi_iv[4][1], iv_mul({d2_hi, d2_hi}, s_hi_iv[4][2]));
        I128 a2_sq = iv_mul(d3sq, iv_add(one, iv_div(num, den))).hi;
        I128 part1 = std::min(a2_d2, a2_sq);
        Iv n5_12_hi = iv_add(s5_iv[0], iv_mul({d2_hi, d2_hi}, s5_iv[1]));
        I128 part2 = iv_mul({d4_bar_hi, d4_bar_hi}, iv_div(n5_12_hi, m_lo_iv)).hi;
        I128 tot = chk_add(part1, part2);
        if (tot < best_u) best_u = tot;
    }

    // Branch 3 (U3)
    {
        Iv d4_exact = Iv::from_frac(4375, 1024);
        Iv t2 = iv_add(one, iv_div(s_hi_iv[2][1], {d2_lo, d2_lo}));
        Iv den3 = iv_add({d3_lo, d3_lo}, iv_mul({d2_lo, d2_lo}, {s_lo[3][2], s_lo[3][2]}));
        Iv t3 = iv_add(one, iv_div(s_hi_iv[3][1], den3));
        Iv den4 = iv_add(iv_add({d4_lo, d4_lo}, iv_mul({d2_lo, d2_lo}, {s_lo[4][2], s_lo[4][2]})),
                         iv_mul({d3_lo, d3_lo}, {s_lo[4][3], s_lo[4][3]}));
        Iv t4 = iv_add(one, iv_div(s_hi_iv[4][1], den4));
        Iv part1 = iv_mul(iv_mul(d4_exact, t2), iv_mul(t3, t4));
        Iv part2 = iv_mul({d4_bar_hi, d4_bar_hi}, iv_div(s5_iv[0], m_lo_iv));
        I128 tot = iv_add(part1, part2).hi;
        if (tot < best_u) best_u = tot;
    }

    return best_u;
}

static bool compute_csq_hi_vec5(const Box13& b, int64_t Q, const Vec5& v, int max_m, I128 csq_hi[5]) {
    if (v.k < 1 || v.k > 4) return false;
    for (int m = 1; m < v.k; ++m) {
        if (v.z[m - 1] != 0) return false;
    }
    for (int m = v.k; m <= max_m; ++m) {
        // Compute exact integer numerator of c_m in units of 1/Q first!
        I128 c_lo = static_cast<I128>(v.z[m - 1]) * Q;
        I128 c_hi = c_lo;
        for (int i = m + 1; i <= 5; ++i) {
            int zi = v.z[i - 1];
            if (zi > 0) {
                c_lo += zi * static_cast<I128>(b.lo[mu_idx(i, m)]);
                c_hi += zi * static_cast<I128>(b.hi[mu_idx(i, m)]);
            } else if (zi < 0) {
                c_lo += zi * static_cast<I128>(b.hi[mu_idx(i, m)]);
                c_hi += zi * static_cast<I128>(b.lo[mu_idx(i, m)]);
            }
        }
        I128 sq1 = c_lo * c_lo;
        I128 sq2 = c_hi * c_hi;
        I128 max_sq = (sq1 >= sq2) ? sq1 : sq2; // exact numerator over Q^2
        I128 Q2 = static_cast<I128>(Q) * Q;
        csq_hi[m] = frac_ceil(max_sq, Q2);
    }
    return true;
}

static void get_s4_s5(const Box13& b, int64_t Q, Iv s_hi_iv[6][6], I128 s5_hi[4]) {
    for (int i = 2; i <= 4; ++i) {
        for (int j = 1; j < i; ++j) {
            Iv mu_iv = Iv::from_grid(b.lo[mu_idx(i, j)], b.hi[mu_idx(i, j)], Q);
            I128 hi = iv_sq(mu_iv).hi;
            s_hi_iv[i][j] = {hi, hi};
        }
    }
    for (int i = 0; i < 4; ++i) {
        Iv mu_iv = Iv::from_grid(b.lo[9 + i], b.hi[9 + i], Q);
        s5_hi[i] = iv_sq(mu_iv).hi;
    }
}

static bool verify_leaf_0x13(const Vec5& v, const Box13& b, const VerifyConfig& cfg) {
    if (!b.is_13d || v.z[4] != 1) return false;
    I128 csq_hi[5] = {};
    if (!compute_csq_hi_vec5(b, cfg.Q, v, 4, csq_hi)) return false;

    Iv s_hi_iv[6][6];
    I128 s5_hi[4];
    get_s4_s5(b, cfg.Q, s_hi_iv, s5_hi);
    I128 d4_bar_hi = compute_delta4_bar_hi(b, cfg.Q, s_hi_iv);
    if (!dyadic_lt_target(d4_bar_hi, cfg.T_num, cfg.T_den)) return false;

    // Exact floor of (T_num / T_den) / (d4_bar_hi / 2^D_SHIFT) - 1 in scale 2^D_SHIFT:
    // = floor( (T_num * 2^(2*D_SHIFT)) / (T_den * d4_bar_hi) ) - 2^D_SHIFT
    U256 num = u256_shl({static_cast<U128>(cfg.T_num), 0}, 2 * D_SHIFT);
    U128 den = static_cast<U128>(cfg.T_den) * static_cast<U128>(d4_bar_hi);
    U256 q;
    U128 r;
    u256_divmod_u128(num, den, q, r);
    if (q.hi != 0 || q.lo <= static_cast<U128>(D_ONE)) return false;
    I128 t_eff_lo = static_cast<I128>(q.lo) - D_ONE;
    if (t_eff_lo <= 0) return false;

    I128 d_lo[5] = {0, D_ONE, frac_floor(b.lo[0], cfg.Q), frac_floor(b.lo[1], cfg.Q), frac_floor(b.lo[2], cfg.Q)};
    I128 d_hi[5] = {0, D_ONE, frac_ceil(b.hi[0], cfg.Q), frac_ceil(b.hi[1], cfg.Q), frac_ceil(b.hi[2], cfg.Q)};

    I128 total_hi = 0;
    for (int m = 1; m <= 4; ++m) {
        I128 cm_hi = s5_hi[m - 1];
        if (m == v.k) {
            cm_hi = chk_add(cm_hi, mul_ceil(t_eff_lo, chk_sub(csq_hi[m], D_ONE)));
        } else if (m > v.k) {
            cm_hi = chk_add(cm_hi, mul_ceil(t_eff_lo, csq_hi[m]));
        }
        I128 dm = (cm_hi >= 0) ? d_hi[m] : d_lo[m];
        total_hi = chk_add(total_hi, mul_ceil(cm_hi, dm));
    }
    return total_hi < 0;
}

static bool verify_leaf_0x14(const Vec5& v, const Box13& b, const VerifyConfig& cfg, uint64_t& kz_hits) {
    if (!b.is_13d || v.z[4] < 1) return false;
    I128 csq_hi[5] = {};
    if (!compute_csq_hi_vec5(b, cfg.Q, v, 4, csq_hi)) return false;
    if (csq_hi[v.k] >= D_ONE) return false;

    I128 d_lo[5] = {0, D_ONE, frac_floor(b.lo[0], cfg.Q), frac_floor(b.lo[1], cfg.Q), frac_floor(b.lo[2], cfg.Q)};
    I128 d_hi[5] = {0, D_ONE, frac_ceil(b.hi[0], cfg.Q), frac_ceil(b.hi[1], cfg.Q), frac_ceil(b.hi[2], cfg.Q)};
    I128 d_min_lo = mul_floor(d_lo[v.k], chk_sub(D_ONE, csq_hi[v.k]));
    for (int m = v.k + 1; m <= 4; ++m) {
        d_min_lo = chk_sub(d_min_lo, mul_ceil(d_hi[m], csq_hi[m]));
    }
    if (d_min_lo <= 0) return false;
    I128 z5sq = static_cast<I128>(v.z[4]) * v.z[4];
    I128 d5_lb_lo = d_min_lo / z5sq; // exact floor since d_min_lo > 0, z5sq > 0

    Iv s_hi_iv[6][6];
    I128 s5_hi[4];
    get_s4_s5(b, cfg.Q, s_hi_iv, s5_hi);
    I128 psi_hi = eval_psi_bar_hi(b, cfg.Q, s5_hi, d5_lb_lo, kz_hits);
    return dyadic_lt_target(psi_hi, cfg.T_num, cfg.T_den);
}

static bool verify_leaf_0x15(const Vec5& v, const Box13& b, const VerifyConfig& cfg) {
    if (!b.is_13d || v.z[4] < 1) return false;
    I128 csq_hi[5] = {};
    if (!compute_csq_hi_vec5(b, cfg.Q, v, 4, csq_hi)) return false;
    if (csq_hi[v.k] >= D_ONE) return false;

    I128 d_lo[5] = {0, D_ONE, frac_floor(b.lo[0], cfg.Q), frac_floor(b.lo[1], cfg.Q), frac_floor(b.lo[2], cfg.Q)};
    I128 d_hi[5] = {0, D_ONE, frac_ceil(b.hi[0], cfg.Q), frac_ceil(b.hi[1], cfg.Q), frac_ceil(b.hi[2], cfg.Q)};
    I128 d_min_lo = mul_floor(d_lo[v.k], chk_sub(D_ONE, csq_hi[v.k]));
    for (int m = v.k + 1; m <= 4; ++m) {
        d_min_lo = chk_sub(d_min_lo, mul_ceil(d_hi[m], csq_hi[m]));
    }
    if (d_min_lo <= 0) return false;

    Iv s_hi_iv[6][6];
    I128 s5_hi[4];
    get_s4_s5(b, cfg.Q, s_hi_iv, s5_hi);
    Iv s5_iv[4];
    for (int i = 0; i < 4; ++i) s5_iv[i] = {s5_hi[i], s5_hi[i]};
    Iv z5sq_iv = Iv::exact_int(static_cast<I128>(v.z[4]) * v.z[4]);
    Iv one{D_ONE, D_ONE};
    Iv one_minus_ck{chk_sub(D_ONE, csq_hi[v.k]), chk_sub(D_ONE, csq_hi[v.k])};

    Iv d2_c[2] = {Iv::from_grid_pt(b.lo[0], cfg.Q), Iv::from_grid_pt(b.hi[0], cfg.Q)};
    Iv d3_c[2] = {Iv::from_grid_pt(b.lo[1], cfg.Q), Iv::from_grid_pt(b.hi[1], cfg.Q)};
    Iv d4_c[2] = {Iv::from_grid_pt(b.lo[2], cfg.Q), Iv::from_grid_pt(b.hi[2], cfg.Q)};

    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            for (int k = 0; k < 2; ++k) {
                Iv dv[5] = {{0, 0}, one, d2_c[i], d3_c[j], d4_c[k]};
                Iv denom = iv_mul(dv[v.k], one_minus_ck);
                for (int m = v.k + 1; m <= 4; ++m) {
                    denom = iv_sub(denom, iv_mul(dv[m], {csq_hi[m], csq_hi[m]}));
                }
                if (denom.lo <= 0) return false;
                Iv n5 = iv_add(iv_add(s5_iv[0], iv_mul(d2_c[i], s5_iv[1])),
                               iv_add(iv_mul(d3_c[j], s5_iv[2]), iv_mul(d4_c[k], s5_iv[3])));
                Iv ratio = iv_div(iv_mul(z5sq_iv, n5), denom);
                Iv d4v = eval_delta4_iv(d2_c[i], d3_c[j], d4_c[k], s_hi_iv, s_hi_iv[4][3]);
                Iv val = iv_mul(d4v, iv_add(one, ratio));
                if (!dyadic_lt_target(val.hi, cfg.T_num, cfg.T_den)) return false;
            }
        }
    }
    return true;
}

static bool verify_leaf_0x16(const Vec5& vP, const Vec5& vR, const Box13& b, const VerifyConfig& cfg, uint64_t& kz_hits) {
    if (!b.is_13d) return false;
    if (vP.k < 1 || vP.k > 4 || vP.z[4] != 1 || vP.z[3] != 0) return false;
    if (vR.k < 1 || vR.k > 3 || vR.z[4] != 1 || vR.z[3] != 1) return false;
    for (int m = 1; m < vP.k; ++m) if (vP.z[m - 1] != 0) return false;
    for (int m = 1; m < vR.k; ++m) if (vR.z[m - 1] != 0) return false;

    int64_t b_lo_g = -b.hi[12];
    int64_t b_hi_g = -b.lo[12];
    if (b_lo_g < 0 || b_lo_g > b_hi_g || 2 * b_hi_g > cfg.Q) return false;

    I128 d_lo[5] = {0, D_ONE, frac_floor(b.lo[0], cfg.Q), frac_floor(b.lo[1], cfg.Q), frac_floor(b.lo[2], cfg.Q)};
    I128 d_hi[5] = {0, D_ONE, frac_ceil(b.hi[0], cfg.Q), frac_ceil(b.hi[1], cfg.Q), frac_ceil(b.hi[2], cfg.Q)};
    I128 D4 = d_hi[4];

    I128 P_vec = 0;
    if (vP.k <= 3) {
        I128 csqP[5] = {};
        if (!compute_csq_hi_vec5(b, cfg.Q, vP, 3, csqP)) return false;
        if (csqP[vP.k] < D_ONE) {
            I128 raw = mul_floor(d_lo[vP.k], chk_sub(D_ONE, csqP[vP.k]));
            for (int m = vP.k + 1; m <= 3; ++m) {
                raw = chk_sub(raw, mul_ceil(d_hi[m], csqP[m]));
            }
            if (raw > 0) P_vec = raw;
        }
    }
    I128 b_lo_fl = frac_floor(b_lo_g, cfg.Q);
    I128 P_base = chk_add(d_lo[4], mul_floor(mul_floor(b_lo_fl, b_lo_fl), chk_sub(d_hi[4], d_lo[4])));
    I128 P = (P_vec > P_base) ? P_vec : P_base;

    I128 csqR[5] = {};
    if (!compute_csq_hi_vec5(b, cfg.Q, vR, 3, csqR)) return false;
    if (csqR[vR.k] >= D_ONE) return false;
    I128 R = mul_floor(d_lo[vR.k], chk_sub(D_ONE, csqR[vR.k]));
    for (int m = vR.k + 1; m <= 3; ++m) {
        R = chk_sub(R, mul_ceil(d_hi[m], csqR[m]));
    }
    if (R <= 0) return false;

    // Exact crossing on the sound lower-bound model (P, R, D4):
    // b* = (D4 + P - R) / (2 * D4)
    Iv D4_iv{D4, D4}, P_iv{P, P}, R_iv{R, R}, one{D_ONE, D_ONE};
    Iv b_lo_iv = Iv::from_grid_pt(b_lo_g, cfg.Q);
    Iv b_hi_iv = Iv::from_grid_pt(b_hi_g, cfg.Q);
    I128 num_b = chk_sub(chk_add(D4, P), R);
    I128 two_D4 = chk_add(D4, D4);

    // Compare b* against [b_lo, b_hi] rigorously:
    // b* <= b_lo iff num_b <= 2 * D4 * b_lo (exact check using floor/ceil)
    // Case 1: interior crossing when b_lo_iv.hi < b*_lo AND b*_hi < b_hi_iv.lo
    Iv b_star_iv = iv_div({num_b, num_b}, {two_D4, two_D4});
    auto d5_pr_iv = [&](Iv bv) -> Iv {
        Iv v1 = iv_sub(P_iv, iv_mul(D4_iv, iv_sq(bv)));
        Iv omb = iv_sub(one, bv);
        Iv v2 = iv_sub(R_iv, iv_mul(D4_iv, iv_sq(omb)));
        return {std::max(v1.lo, v2.lo), std::max(v1.hi, v2.hi)};
    };

    bool interior = false;
    I128 d5_mid_lo = 0;
    Iv d5_mid_iv{0, 0};
    Iv b_mid_iv{0, 0};
    if (b_star_iv.hi <= b_lo_iv.lo) {
        b_mid_iv = b_lo_iv;
        d5_mid_iv = d5_pr_iv(b_lo_iv);
        d5_mid_lo = d5_mid_iv.lo;
    } else if (b_star_iv.lo >= b_hi_iv.hi) {
        b_mid_iv = b_hi_iv;
        d5_mid_iv = d5_pr_iv(b_hi_iv);
        d5_mid_lo = d5_mid_iv.lo;
    } else {
        // Clamp b* into [b_lo, b_hi] — note: for ANY b in [b_lo, b_hi],
        // d5_PR(b) >= d5_PR(b*) = (4*D4*P - (D4+P-R)^2) / (4*D4)!
        // Using the exact interior formula is ALWAYS a valid lower bound on d5_mid
        // and when b_lo <= b* <= b_hi it equals the exact value at b*!
        I128 four_D4 = chk_add(two_D4, two_D4);
        Iv num_sq = iv_sq({num_b, num_b});
        Iv d5_num = iv_sub(iv_mul({four_D4, four_D4}, P_iv), num_sq);
        d5_mid_iv = iv_div(d5_num, {four_D4, four_D4});
        d5_mid_lo = d5_mid_iv.lo;
        // Check if strictly inside [b_lo, b_hi] (or overlaps boundary -> clamp conservatively)
        if (b_star_iv.lo >= b_lo_iv.lo && b_star_iv.hi <= b_hi_iv.hi) {
            interior = true;
            b_mid_iv = b_star_iv;
        } else {
            b_mid_iv = {std::max(b_lo_iv.lo, b_star_iv.lo), std::min(b_hi_iv.hi, b_star_iv.hi)};
            if (b_mid_iv.lo > b_mid_iv.hi) b_mid_iv = {b_lo_iv.lo, b_hi_iv.hi};
        }
    }
    if (d5_mid_lo <= 0) return false;

    Iv s_hi_iv[6][6];
    I128 s5_hi[4];
    get_s4_s5(b, cfg.Q, s_hi_iv, s5_hi);
    Iv s5_iv[4];
    for (int i = 0; i < 4; ++i) s5_iv[i] = {s5_hi[i], s5_hi[i]};

    // Option (a): 4 corners quasiconvex bound
    Iv d5_bhi_iv = d5_pr_iv(b_hi_iv);
    if (d5_bhi_iv.lo > 0) {
        Iv d2_c[2] = {Iv::from_grid_pt(b.lo[0], cfg.Q), Iv::from_grid_pt(b.hi[0], cfg.Q)};
        Iv d3_c[2] = {Iv::from_grid_pt(b.lo[1], cfg.Q), Iv::from_grid_pt(b.hi[1], cfg.Q)};
        Iv d4_lo_pt = Iv::from_grid_pt(b.lo[2], cfg.Q);
        Iv num_sq = iv_sq({num_b, num_b});
        Iv four_D4_iv{chk_add(two_D4, two_D4), chk_add(two_D4, two_D4)};
        Iv d5_star_den = iv_sub(iv_mul(four_D4_iv, P_iv), num_sq);

        bool ok_a = true;
        for (int i = 0; i < 2 && ok_a; ++i) {
            for (int j = 0; j < 2 && ok_a; ++j) {
                Iv S = iv_add(s5_iv[0], iv_add(iv_mul(d2_c[i], s5_iv[1]), iv_mul(d3_c[j], s5_iv[2])));
                I128 r_mid_hi;
                if (interior && d5_star_den.lo > 0) {
                    Iv r_num = iv_add(iv_mul(four_D4_iv, S), num_sq);
                    r_mid_hi = iv_div(r_num, d5_star_den).hi;
                } else {
                    Iv r_num = iv_add(S, iv_mul(D4_iv, iv_sq(b_mid_iv)));
                    r_mid_hi = iv_div(r_num, {d5_mid_lo, d5_mid_lo}).hi;
                }
                I128 r_hi_hi = iv_div(iv_add(S, iv_mul(D4_iv, iv_sq(b_hi_iv))), d5_bhi_iv).hi;
                I128 rmax = (r_mid_hi >= r_hi_hi) ? r_mid_hi : r_hi_hi;
                Iv d4v = eval_delta4_iv(d2_c[i], d3_c[j], d4_lo_pt, s_hi_iv, s_hi_iv[4][3]);
                Iv val = iv_mul(d4v, {chk_add(D_ONE, rmax), chk_add(D_ONE, rmax)});
                if (!dyadic_lt_target(val.hi, cfg.T_num, cfg.T_den)) ok_a = false;
            }
        }
        if (ok_a) return true;
    }

    // Option (b): coupled bound with d5_mid_lo
    I128 psi_hi = eval_psi_bar_hi(b, cfg.Q, s5_hi, d5_mid_lo, kz_hits);
    return dyadic_lt_target(psi_hi, cfg.T_num, cfg.T_den);
}

static Jet13 eval_H_eta_jet(const std::array<Iv, 13>& x_ivs, uint8_t eta, const VerifyConfig& cfg) {
    Iv one{D_ONE, D_ONE};
    int eta3 = (eta & 4) ? 1 : -1;
    int eta5 = (eta & 1) ? 1 : -1;
    Iv z1_5 = Iv::exact_int((1 - eta5) / 2);
    Iv z1_3 = Iv::exact_int((1 - eta3) / 2);

    Jet13 d2 = Jet13::variable(x_ivs[0], 0);
    Jet13 d3 = Jet13::variable(x_ivs[1], 1);
    Jet13 d4 = Jet13::variable(x_ivs[2], 2);
    Jet13 m21 = Jet13::variable(x_ivs[3], 3);
    Jet13 m31 = Jet13::variable(x_ivs[4], 4);
    Jet13 m32 = Jet13::variable(x_ivs[5], 5);
    Jet13 m41 = Jet13::variable(x_ivs[6], 6);
    Jet13 m42 = Jet13::variable(x_ivs[7], 7);
    Jet13 m43 = Jet13::variable(x_ivs[8], 8);
    Jet13 m51 = Jet13::variable(x_ivs[9], 9);
    Jet13 m52 = Jet13::variable(x_ivs[10], 10);
    Jet13 m53 = Jet13::variable(x_ivs[11], 11);
    Jet13 m54 = Jet13::variable(x_ivs[12], 12);

    Jet13 f2 = jet_add_c(jet_div_var(jet_sq(m21), d2, 0), one);
    Jet13 f3 = jet_add_c(jet_div_var(jet_add(jet_sq(m31), jet_mul(d2, jet_sq(m32))), d3, 1), one);
    Jet13 f4 = jet_add_c(jet_div_var(jet_add(jet_add(jet_sq(m41), jet_mul(d2, jet_sq(m42))),
                                             jet_mul(d3, jet_sq(m43))), d4, 2), one);
    Jet13 delta4 = jet_mul(jet_mul(f2, f3), f4);

    Jet13 m53_sq = jet_sq(m53);
    Jet13 m54_sq = jet_sq(m54);
    Jet13 d3_m53_sq = jet_mul(d3, m53_sq);
    Jet13 d4_m54_sq = jet_mul(d4, m54_sq);

    Jet13 n5 = jet_add(jet_add(jet_sq(m51), jet_mul(d2, jet_sq(m52))),
                       jet_add(d3_m53_sq, d4_m54_sq));

    // D1: k=1, z=(z1_5, 1, 0, 0, 1)
    Jet13 c1_1 = jet_add_c(jet_add(m21, m51), z1_5);
    Jet13 c2_1 = jet_add_c(m52, one);
    Jet13 D1 = jet_sub(jet_sub(jet_sub(Jet13::constant(one), jet_sq(c1_1)),
                               jet_mul(d2, jet_sq(c2_1))),
                       jet_add(d3_m53_sq, d4_m54_sq));

    // D2: k=2, z=(0, 1, 1, 0, 1)
    Jet13 c2_2 = jet_add_c(jet_add(m32, m52), one);
    Jet13 c3_2 = jet_add_c(m53, one);
    Jet13 D2 = jet_sub(jet_sub(jet_mul(d2, jet_sub(Jet13::constant(one), jet_sq(c2_2))),
                               jet_mul(d3, jet_sq(c3_2))),
                       d4_m54_sq);

    // D3a: k=3, z=(0, 0, 0, 0, 1)
    Jet13 D3a = jet_sub(jet_mul(d3, jet_sub(Jet13::constant(one), m53_sq)), d4_m54_sq);

    // D3b: k=3, z=(0, 0, 1, 1, 1)
    Jet13 c3_b = jet_add_c(jet_add(m43, m53), one);
    Jet13 c4_b = jet_add_c(m54, one);
    Jet13 D3b = jet_sub(jet_mul(d3, jet_sub(Jet13::constant(one), jet_sq(c3_b))),
                        jet_mul(d4, jet_sq(c4_b)));

    Iv w1 = Iv::from_frac(32, 903);
    Iv w2 = Iv::from_frac(52, 903);
    Iv w3 = Iv::from_frac(14, 43);
    Iv w4 = Iv::from_frac(25, 43);
    Jet13 A_eta = jet_add(jet_add(jet_mul_c(D1, w1), jet_mul_c(D2, w2)),
                          jet_add(jet_mul_c(D3a, w3), jet_mul_c(D3b, w4)));

    // g1 = Q1(z1_3, 1, 1, 0, 0) - 1
    Jet13 g1 = jet_sub_c(jet_add(jet_add(jet_sq(jet_add_c(jet_add(m21, m31), z1_3)),
                                         jet_mul(d2, jet_sq(jet_add_c(m32, one)))), d3), one);
    // g2 = Q2(0, 1, 1, 1, 0) - d2
    Jet13 g2 = jet_sub(jet_add(jet_add(jet_mul(d2, jet_sq(jet_add_c(jet_add(m32, m42), one))),
                                       jet_mul(d3, jet_sq(jet_add_c(m43, one)))), d4), d2);

    Iv T_iv = Iv::from_frac(cfg.T_num, cfg.T_den);
    Iv lam_g1 = Iv::from_frac(4375, 1024);
    Iv lam_g2 = Iv::from_frac(39375, 16384);

    // H = delta4 * n5 + (delta4 - T) * A_eta + (4375/1024)*g1 + (39375/16384)*g2
    Jet13 H = jet_add(jet_add(jet_mul(delta4, n5), jet_mul(jet_sub_c(delta4, T_iv), A_eta)),
                      jet_add(jet_mul_c(g1, lam_g1), jet_mul_c(g2, lam_g2)));
    return H;
}

static bool verify_leaf_0x17(uint8_t eta, const Box13& b, const VerifyConfig& cfg) {
    if (!b.is_13d || eta > 7) return false;
    Iv s_hi_iv[6][6];
    I128 s5_hi[4];
    get_s4_s5(b, cfg.Q, s_hi_iv, s5_hi);
    I128 d4_bar_hi = compute_delta4_bar_hi(b, cfg.Q, s_hi_iv);
    if (!dyadic_lt_target(d4_bar_hi, cfg.T_num, cfg.T_den)) return false;

    std::array<Iv, 13> x_ivs;
    for (int i = 0; i < 13; ++i) x_ivs[i] = Iv::from_grid(b.lo[i], b.hi[i], cfg.Q);
    Jet13 H_box = eval_H_eta_jet(x_ivs, eta, cfg);

    int64_t x0_g[13];
    std::array<Iv, 13> x0_ivs;
    for (int i = 0; i < 13; ++i) {
        if (H_box.g[i].lo >= 0) x0_g[i] = b.hi[i];
        else if (H_box.g[i].hi <= 0) x0_g[i] = b.lo[i];
        else x0_g[i] = b.lo[i] + (b.hi[i] - b.lo[i]) / 2;
        x0_ivs[i] = Iv::from_grid_pt(x0_g[i], cfg.Q);
    }

    Jet13 H_x0 = eval_H_eta_jet(x0_ivs, eta, cfg);
    I128 ub = H_x0.v.hi;
    for (int i = 0; i < 13; ++i) {
        I128 dx_hi_u = frac_ceil(b.hi[i] - x0_g[i], cfg.Q);
        I128 dx_lo_u = frac_ceil(x0_g[i] - b.lo[i], cfg.Q);
        I128 e1 = (H_box.g[i].hi > 0 && dx_hi_u > 0) ? mul_ceil(H_box.g[i].hi, dx_hi_u) : 0;
        I128 e2 = (H_box.g[i].lo < 0 && dx_lo_u > 0) ? mul_ceil(-H_box.g[i].lo, dx_lo_u) : 0;
        I128 emax = (e1 >= e2) ? e1 : e2;
        if (emax > 0) ub = chk_add(ub, emax);
    }
    return ub < 0;
}

static inline bool target_ge_t5(const VerifyConfig& cfg) {
    U256 lhs = u256_mul_u128(static_cast<U128>(T5_DEN), static_cast<U128>(cfg.T_num));
    U256 rhs = u256_mul_u128(static_cast<U128>(T5_NUM), static_cast<U128>(cfg.T_den));
    return !u256_lt(lhs, rhs);
}

static inline int64_t exact_q_scaled(int64_t num, int64_t den, int64_t Q) {
    if ((Q % den) != 0) fatal("Grid Q not divisible by local box denominator");
    return num * (Q / den);
}

static bool verify_leaf_0x18(uint8_t copy4, const Box13& b, const VerifyConfig& cfg) {
    if (cfg.local_amp != 1 || !target_ge_t5(cfg) || copy4 > 3) return false;
    int64_t Q = cfg.Q;
    bool e3 = (copy4 & 2) != 0;
    bool e4 = (copy4 & 1) != 0;
    int64_t lo9[9] = {
        exact_q_scaled(187, 240, Q),
        exact_q_scaled(187, 240, Q),
        exact_q_scaled(139, 240, Q),
        exact_q_scaled(-1, 2, Q),
        e3 ? exact_q_scaled(1, 4, Q) : exact_q_scaled(-1, 2, Q),
        exact_q_scaled(-1, 2, Q),
        e4 ? exact_q_scaled(1, 4, Q) : exact_q_scaled(-1, 2, Q),
        exact_q_scaled(-1, 2, Q),
        exact_q_scaled(-1, 2, Q),
    };
    int64_t hi9[9] = {
        exact_q_scaled(197, 240, Q),
        exact_q_scaled(197, 240, Q),
        exact_q_scaled(149, 240, Q),
        exact_q_scaled(-1, 4, Q),
        e3 ? exact_q_scaled(1, 2, Q) : exact_q_scaled(-1, 4, Q),
        exact_q_scaled(-7, 16, Q),
        e4 ? exact_q_scaled(1, 2, Q) : exact_q_scaled(-1, 4, Q),
        exact_q_scaled(-7, 16, Q),
        exact_q_scaled(-7, 16, Q),
    };
    for (int i = 0; i < 9; ++i) {
        if (b.lo[i] < lo9[i] || b.hi[i] > hi9[i]) return false;
    }
    return true;
}

static bool verify_leaf_0x19(uint8_t box_id, const Box13& b, const VerifyConfig& cfg) {
    if (!b.is_13d || cfg.local_amp != 1 || !target_ge_t5(cfg) || box_id > 23) return false;
    int64_t Q = cfg.Q;
    int64_t H = Q / 2;
    int bi = box_id / 8;
    bool e3 = (box_id & 4) != 0;
    bool e4 = (box_id & 2) != 0;
    bool s53 = (box_id & 1) != 0;

    int64_t d23_lo, d23_hi, d4_lo, d4_hi, r1, r2, r43, r53, m54_lo, m54_hi;
    if (bi == 0) { // B13_WideD
        d23_lo = exact_q_scaled(91, 120, Q); d23_hi = exact_q_scaled(101, 120, Q);
        d4_lo = exact_q_scaled(67, 120, Q); d4_hi = exact_q_scaled(77, 120, Q);
        r1 = exact_q_scaled(1, 4, Q); r2 = exact_q_scaled(1, 16, Q);
        r43 = exact_q_scaled(1, 8, Q); r53 = exact_q_scaled(1, 8, Q);
        m54_lo = exact_q_scaled(-19, 48, Q); m54_hi = exact_q_scaled(-13, 48, Q);
    } else if (bi == 1) { // B13_WideC
        d23_lo = exact_q_scaled(123, 160, Q); d23_hi = exact_q_scaled(133, 160, Q);
        d4_lo = exact_q_scaled(91, 160, Q); d4_hi = exact_q_scaled(101, 160, Q);
        r1 = exact_q_scaled(1, 4, Q); r2 = exact_q_scaled(1, 16, Q);
        r43 = exact_q_scaled(1, 8, Q); r53 = exact_q_scaled(1, 4, Q);
        m54_lo = exact_q_scaled(-19, 48, Q); m54_hi = exact_q_scaled(-13, 48, Q);
    } else { // bi == 2: B13_Isotropic_1_20
        d23_lo = exact_q_scaled(3, 4, Q); d23_hi = exact_q_scaled(17, 20, Q);
        d4_lo = exact_q_scaled(11, 20, Q); d4_hi = exact_q_scaled(13, 20, Q);
        r1 = exact_q_scaled(1, 20, Q); r2 = r1; r43 = r1; r53 = r1;
        m54_lo = exact_q_scaled(-23, 60, Q); m54_hi = exact_q_scaled(-17, 60, Q);
    }

    int64_t lo13[13] = {
        d23_lo, d23_lo, d4_lo,
        -H,
        e3 ? (H - r1) : -H,
        -H,
        e4 ? (H - r1) : -H,
        -H,
        -H,
        -H, -H,
        s53 ? (H - r53) : -H,
        m54_lo,
    };
    int64_t hi13[13] = {
        d23_hi, d23_hi, d4_hi,
        -H + r1,
        e3 ? H : (-H + r1),
        -H + r2,
        e4 ? H : (-H + r1),
        -H + r2,
        -H + r43,
        H, H,
        s53 ? H : (-H + r53),
        m54_hi,
    };
    for (int i = 0; i < 13; ++i) {
        if (b.lo[i] < lo13[i] || b.hi[i] > hi13[i]) return false;
    }
    return true;
}

// =============================================================================
// 5. BINARY STREAM REPLAYER & MANIFEST PARSER
// =============================================================================

struct ShardStats {
    uint64_t op_counts[26] = {};
    uint64_t loc9_copy[4] = {};
    uint64_t loc13_bi[3] = {};
    uint64_t kz_shortcut_hits = 0;
    uint64_t bytes = 0;
    bool ok = true;
    std::string err;
};

struct ManifestShard {
    int orth = -1;
    int dep = -1;
    int64_t lo[9] = {};
    int64_t hi[9] = {};
    bool present = false;
};

struct Manifest {
    int64_t Q = 0;
    int p_shift = 0;
    I128 T_num = 0;
    I128 T_den = 0;
    int local_amp = 0;
    int pre_split_depth = 0;
    size_t root_tree_bytes = 0;
    size_t num_shards = 0;
    std::vector<ManifestShard> shards;
};

static std::vector<uint8_t> read_file_bytes(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) fatal("Cannot open file: " + path);
    std::streamsize sz = ifs.tellg();
    if (sz < 0) fatal("Failed tellg on: " + path);
    ifs.seekg(0, std::ios::beg);
    std::vector<uint8_t> buf(static_cast<size_t>(sz));
    if (sz > 0 && !ifs.read(reinterpret_cast<char*>(buf.data()), sz)) {
        fatal("Failed read on: " + path);
    }
    return buf;
}

static bool parse_rat(const std::string& s, I128& num_out, I128& den_out) {
    size_t slash = s.find('/');
    if (slash == std::string::npos) return false;
    try {
        long long n = std::stoll(s.substr(0, slash));
        long long d = std::stoll(s.substr(slash + 1));
        if (d <= 0) return false;
        num_out = n;
        den_out = d;
        return true;
    } catch (...) {
        return false;
    }
}

static Manifest parse_manifest_file(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) fatal("Cannot open manifest: " + path);
    Manifest m;
    std::string line;
    bool first = true;
    while (std::getline(ifs, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::string tok;
        iss >> tok;
        if (tok.empty()) continue;
        if (first) {
            if (tok != "EXACT_D5_CERT_V1") fatal("Invalid manifest header: " + tok);
            first = false;
            continue;
        }
        if (tok == "Q") {
            iss >> m.Q;
        } else if (tok == "P_SHIFT") {
            iss >> m.p_shift;
        } else if (tok == "TARGET") {
            std::string val; iss >> val;
            if (!parse_rat(val, m.T_num, m.T_den)) fatal("Invalid TARGET: " + val);
        } else if (tok == "LOCAL_AMP") {
            iss >> m.local_amp;
        } else if (tok == "PRE_SPLIT_DEPTH") {
            iss >> m.pre_split_depth;
        } else if (tok == "ROOT_TREE_BYTES") {
            iss >> m.root_tree_bytes;
        } else if (tok == "SHARDS") {
            iss >> m.num_shards;
            m.shards.resize(m.num_shards);
        } else if (tok == "SHARD") {
            size_t sid = 0;
            std::string k_orth, k_dep;
            int orth = 0, dep = 0;
            iss >> sid >> k_orth >> orth >> k_dep >> dep;
            if (k_orth != "ORTH" || k_dep != "DEP" || sid >= m.shards.size()) {
                fatal("Malformed SHARD line in manifest");
            }
            ManifestShard& ms = m.shards[sid];
            ms.orth = orth;
            ms.dep = dep;
            for (int i = 0; i < 9; ++i) {
                if (!(iss >> ms.lo[i] >> ms.hi[i])) fatal("Incomplete SHARD box in manifest");
            }
            ms.present = true;
        }
    }
    if (first || m.Q != Q_EXPECTED || m.num_shards == 0) {
        fatal("Manifest missing required fields or unexpected Q");
    }
    for (size_t i = 0; i < m.num_shards; ++i) {
        if (!m.shards[i].present) fatal("Manifest missing SHARD entry " + std::to_string(i));
    }
    return m;
}

static Box13 make_root_orthant(int s, int64_t Q) {
    int64_t H = Q / 2;
    bool s1 = (s & 4) != 0;
    bool s2 = (s & 2) != 0;
    bool s3 = (s & 1) != 0;
    Box13 b{};
    b.is_13d = false;
    b.lo[0] = (3 * Q) / 4; b.hi[0] = 2 * Q;
    b.lo[1] = (2 * Q) / 3; b.hi[1] = 2 * Q;
    b.lo[2] = Q / 2;       b.hi[2] = 2 * Q;
    b.lo[3] = -H;          b.hi[3] = 0;
    b.lo[4] = s1 ? 0 : -H; b.hi[4] = s1 ? H : 0;
    b.lo[5] = -H;          b.hi[5] = 0;
    b.lo[6] = s2 ? 0 : -H; b.hi[6] = s2 ? H : 0;
    b.lo[7] = s3 ? 0 : -H; b.hi[7] = s3 ? H : 0;
    b.lo[8] = -H;          b.hi[8] = 0;
    return b;
}

static void replay_stream(
    const std::vector<uint8_t>& buf,
    bool is_root,
    const std::vector<Box13>& init_boxes,
    const VerifyConfig& cfg,
    ShardStats& st,
    std::vector<Box13>* out_shard_boxes,
    std::vector<uint8_t>* out_shard_seen
) {
    size_t pos = 0;
    const size_t n = buf.size();
    const int64_t H = cfg.Q / 2;
    st.bytes = n;

    auto fail = [&](const std::string& msg) {
        st.ok = false;
        st.err = msg + " (byte " + std::to_string(pos) + ")";
    };
    auto read_u8 = [&](uint8_t& out) -> bool {
        if (pos >= n) { fail("Unexpected EOF reading u8"); return false; }
        out = buf[pos++];
        return true;
    };
    auto read_i8 = [&](int8_t& out) -> bool {
        uint8_t u = 0;
        if (!read_u8(u)) return false;
        out = static_cast<int8_t>(u);
        return true;
    };
    auto read_u32 = [&](uint32_t& out) -> bool {
        if (pos + 4 > n) { fail("Unexpected EOF reading u32"); return false; }
        out = static_cast<uint32_t>(buf[pos])
            | (static_cast<uint32_t>(buf[pos + 1]) << 8)
            | (static_cast<uint32_t>(buf[pos + 2]) << 16)
            | (static_cast<uint32_t>(buf[pos + 3]) << 24);
        pos += 4;
        return true;
    };
    auto read_vec5 = [&](Vec5& v) -> bool {
        if (!read_u8(v.k)) return false;
        for (int i = 0; i < 5; ++i) {
            if (!read_i8(v.z[i])) return false;
        }
        return true;
    };

    std::vector<Box13> stack;
    stack.reserve(256);

    for (const Box13& root_box : init_boxes) {
        stack.clear();
        stack.push_back(root_box);
        while (!stack.empty()) {
            Box13 cur = stack.back();
            stack.pop_back();

            uint8_t op = 0;
            if (!read_u8(op)) return;
            if (op >= 26) { fail("Unknown opcode " + std::to_string(op)); return; }
            if (is_root) {
                if (op != 0x01 && op != 0x04 && op != 0x10 && op != 0x11 && op != 0x18) {
                    fail("Disallowed opcode in root_tree.bin: " + std::to_string(op));
                    return;
                }
            } else {
                if (op == 0x04) { fail("SHARD_REF (0x04) inside shard"); return; }
            }
            st.op_counts[op]++;

            if (op == 0x01) {
                if (cur.is_13d) { fail("SPLIT_9D in 13D mode"); return; }
                uint8_t c = 0;
                if (!read_u8(c)) return;
                if (c > 8) { fail("SPLIT_9D invalid coord"); return; }
                if (cur.hi[c] - cur.lo[c] < 2) { fail("SPLIT_9D width < 2"); return; }
                int64_t m = cur.lo[c] + (cur.hi[c] - cur.lo[c]) / 2;
                Box13 right = cur; right.lo[c] = m;
                Box13 left = cur;  left.hi[c] = m;
                stack.push_back(right);
                stack.push_back(left);
            } else if (op == 0x02) {
                if (cur.is_13d) { fail("LIFT_9D_TO_13D in 13D mode"); return; }
                cur.is_13d = true;
                cur.lo[9] = -H;  cur.hi[9] = H;
                cur.lo[10] = -H; cur.hi[10] = H;
                cur.lo[11] = -H; cur.hi[11] = H;
                cur.lo[12] = -H; cur.hi[12] = 0;
                stack.push_back(cur);
            } else if (op == 0x03) {
                if (!cur.is_13d) { fail("SPLIT_13D in 9D mode"); return; }
                uint8_t c = 0;
                if (!read_u8(c)) return;
                if (c > 12) { fail("SPLIT_13D invalid coord"); return; }
                if (cur.hi[c] - cur.lo[c] < 2) { fail("SPLIT_13D width < 2"); return; }
                int64_t m = cur.lo[c] + (cur.hi[c] - cur.lo[c]) / 2;
                Box13 right = cur; right.lo[c] = m;
                Box13 left = cur;  left.hi[c] = m;
                stack.push_back(right);
                stack.push_back(left);
            } else if (op == 0x04) {
                if (cur.is_13d) { fail("SHARD_REF in 13D mode"); return; }
                uint32_t sid = 0;
                if (!read_u32(sid)) return;
                if (!out_shard_boxes || sid >= out_shard_boxes->size()) {
                    fail("Invalid shard_id in SHARD_REF");
                    return;
                }
                if ((*out_shard_seen)[sid]) {
                    fail("Duplicate shard_id in SHARD_REF: " + std::to_string(sid));
                    return;
                }
                (*out_shard_seen)[sid] = 1;
                (*out_shard_boxes)[sid] = cur;
            } else if (op == 0x10) {
                int8_t w = 0;
                if (!read_i8(w)) return;
                if (!verify_leaf_0x10_exact(w, cur, cfg.Q)) {
                    fail("LEAF_INFEAS_4D (0x10) failed for w=" + std::to_string(w));
                    return;
                }
            } else if (op == 0x11) {
                if (cur.is_13d) { fail("LEAF_PSI9PLUS in 13D mode"); return; }
                I128 q4 = D_ONE >> 2;
                I128 s5[4] = {q4, q4, q4, q4};
                I128 psi = eval_psi_bar_hi(cur, cfg.Q, s5, 0, st.kz_shortcut_hits);
                if (!dyadic_lt_target(psi, cfg.T_num, cfg.T_den)) {
                    fail("LEAF_PSI9PLUS (0x11) failed");
                    return;
                }
            } else if (op == 0x12) {
                if (!cur.is_13d) { fail("LEAF_PSI13_FAST in 9D mode"); return; }
                Iv s_hi_iv[6][6];
                I128 s5[4];
                get_s4_s5(cur, cfg.Q, s_hi_iv, s5);
                I128 psi = eval_psi_bar_hi(cur, cfg.Q, s5, 0, st.kz_shortcut_hits);
                if (!dyadic_lt_target(psi, cfg.T_num, cfg.T_den)) {
                    fail("LEAF_PSI13_FAST (0x12) failed");
                    return;
                }
            } else if (op == 0x13) {
                Vec5 v{};
                if (!read_vec5(v)) return;
                if (!verify_leaf_0x13(v, cur, cfg)) {
                    fail("LEAF_OBJ_13D_UNWRAPPED (0x13) failed");
                    return;
                }
            } else if (op == 0x14) {
                Vec5 v{};
                if (!read_vec5(v)) return;
                if (!verify_leaf_0x14(v, cur, cfg, st.kz_shortcut_hits)) {
                    fail("LEAF_OBJ_13D_VEC_U (0x14) failed");
                    return;
                }
            } else if (op == 0x15) {
                Vec5 v{};
                if (!read_vec5(v)) return;
                if (!verify_leaf_0x15(v, cur, cfg)) {
                    fail("LEAF_OBJ_13D_CONVEX (0x15) failed");
                    return;
                }
            } else if (op == 0x16) {
                Vec5 vP{}, vR{};
                if (!read_vec5(vP) || !read_vec5(vR)) return;
                if (!verify_leaf_0x16(vP, vR, cur, cfg, st.kz_shortcut_hits)) {
                    fail("LEAF_OBJ_13D_PR (0x16) failed");
                    return;
                }
            } else if (op == 0x17) {
                uint8_t eta = 0;
                if (!read_u8(eta)) return;
                if (!verify_leaf_0x17(eta, cur, cfg)) {
                    fail("LEAF_LAGRANGIAN_13D (0x17) failed for eta=" + std::to_string(eta));
                    return;
                }
            } else if (op == 0x18) {
                uint8_t copy4 = 0;
                if (!read_u8(copy4)) return;
                if (!verify_leaf_0x18(copy4, cur, cfg)) {
                    fail("LEAF_LOCAL_B9_ABS (0x18) failed for copy4=" + std::to_string(copy4));
                    return;
                }
                st.loc9_copy[copy4]++;
            } else if (op == 0x19) {
                uint8_t box_id = 0;
                if (!read_u8(box_id)) return;
                if (!verify_leaf_0x19(box_id, cur, cfg)) {
                    fail("LEAF_LOCAL_B13_AMP (0x19) failed for box_id=" + std::to_string(box_id));
                    return;
                }
                st.loc13_bi[box_id / 8]++;
            } else {
                fail("Unsupported opcode " + std::to_string(op));
                return;
            }
        }
    }

    if (pos != n) {
        fail("Trailing unconsumed bytes: consumed " + std::to_string(pos) + " of " + std::to_string(n));
        return;
    }
}

// Self-test U256 arithmetic and SHA-256 against known FIPS test vector
static void arithmetic_and_crypto_selftest() {
    // SHA-256("abc") = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
    std::vector<uint8_t> abc = {'a', 'b', 'c'};
    if (Sha256::hash_bytes(abc) != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") {
        fatal("SHA-256 FIPS test vector failed");
    }
    // Check signed floor/ceil rounding on exact cases
    if (div_floor(-5, 4) != -(D_ONE + (D_ONE >> 2))) fatal("div_floor exact check failed");
    if (frac_floor(-1, 3) >= frac_ceil(-1, 3)) fatal("frac_floor/ceil ordering failed");
    if (frac_ceil(-1, 3) - frac_floor(-1, 3) != 1) fatal("frac_floor/ceil ULP width failed");
    // Check U256 mul + divmod roundtrip
    uint64_t seed = 0x123456789abcdef0ULL;
    auto next64 = [&]() -> uint64_t {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        return seed;
    };
    for (int t = 0; t < 2000; ++t) {
        U128 a = (static_cast<U128>(next64()) << 64) | next64();
        U128 b = (static_cast<U128>(next64()) << 64) | next64();
        if (b == 0) b = 1;
        U256 p = u256_mul_u128(a, b);
        U256 q;
        U128 r;
        u256_divmod_u128(p, b, q, r);
        if (q.hi != 0 || q.lo != a || r != 0) fatal("U256 mul/divmod roundtrip failed");
    }
}

static bool verify_stage0_tails(const VerifyConfig& cfg) {
    // 9381/1024 < T, 63547/6912 < T, 4225/576 < T
    auto lt_t = [&](U128 num, U128 den) -> bool {
        U256 lhs = u256_mul_u128(num, static_cast<U128>(cfg.T_den));
        U256 rhs = u256_mul_u128(den, static_cast<U128>(cfg.T_num));
        return u256_lt(lhs, rhs);
    };
    return lt_t(9381, 1024) && lt_t(63547, 6912) && lt_t(4225, 576);
}

} // namespace

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0]
                  << " <cert_dir> [--threads N] [--override-target NUM/DEN] [--disable-local-amp]\n";
        return 1;
    }

    std::string cert_dir = argv[1];
    unsigned num_threads = std::thread::hardware_concurrency();
    if (num_threads == 0) num_threads = 4;
    bool has_override_target = false;
    I128 ov_num = 0, ov_den = 1;
    bool disable_local_amp = false;

    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            num_threads = static_cast<unsigned>(std::stoul(argv[++i]));
            if (num_threads == 0) num_threads = 1;
        } else if (arg == "--override-target" && i + 1 < argc) {
            if (!parse_rat(argv[++i], ov_num, ov_den)) fatal("Bad --override-target");
            has_override_target = true;
        } else if (arg == "--disable-local-amp") {
            disable_local_amp = true;
        } else {
            fatal("Unknown CLI argument: " + arg);
        }
    }

    arithmetic_and_crypto_selftest();

    std::string manifest_path = cert_dir + "/manifest.txt";
    std::vector<uint8_t> manifest_bytes = read_file_bytes(manifest_path);
    std::string manifest_sha = Sha256::hash_bytes(manifest_bytes);
    Manifest m = parse_manifest_file(manifest_path);

    VerifyConfig cfg{};
    cfg.Q = m.Q;
    cfg.T_num = has_override_target ? ov_num : m.T_num;
    cfg.T_den = has_override_target ? ov_den : m.T_den;
    cfg.local_amp = disable_local_amp ? 0 : m.local_amp;

    if (!verify_stage0_tails(cfg)) {
        std::cerr << "[FAIL] Stage 0 analytic tail gate failed for target "
                  << static_cast<long long>(cfg.T_num) << "/" << static_cast<long long>(cfg.T_den) << "\n";
        return 1;
    }

    std::string root_path = cert_dir + "/root_tree.bin";
    std::vector<uint8_t> root_bytes = read_file_bytes(root_path);
    if (root_bytes.size() != m.root_tree_bytes) {
        std::cerr << "[FAIL] root_tree.bin size mismatch: " << root_bytes.size()
                  << " vs manifest " << m.root_tree_bytes << "\n";
        return 1;
    }
    std::string root_sha = Sha256::hash_bytes(root_bytes);

    std::vector<Box13> root_orthants;
    root_orthants.reserve(8);
    for (int s = 0; s < 8; ++s) root_orthants.push_back(make_root_orthant(s, cfg.Q));

    ShardStats root_stats{};
    std::vector<Box13> shard_boxes(m.num_shards);
    std::vector<uint8_t> shard_seen(m.num_shards, 0);
    replay_stream(root_bytes, true, root_orthants, cfg, root_stats, &shard_boxes, &shard_seen);
    if (!root_stats.ok) {
        std::cerr << "[FAIL] root_tree.bin: " << root_stats.err << "\n";
        return 1;
    }

    for (size_t sid = 0; sid < m.num_shards; ++sid) {
        if (!shard_seen[sid]) {
            std::cerr << "[FAIL] Missing shard_id " << sid << " in root_tree.bin\n";
            return 1;
        }
        for (int c = 0; c < 9; ++c) {
            if (shard_boxes[sid].lo[c] != m.shards[sid].lo[c]
                || shard_boxes[sid].hi[c] != m.shards[sid].hi[c]) {
                std::cerr << "[FAIL] Shard " << sid << " derived box disagrees with manifest on coord " << c << "\n";
                return 1;
            }
        }
    }

    // Read all shard files sequentially for deterministic combined SHA-256,
    // then replay all shards in parallel.
    std::vector<std::vector<uint8_t>> shard_bufs(m.num_shards);
    Sha256 shards_hasher;
    uint64_t total_shard_bytes = 0;
    for (size_t sid = 0; sid < m.num_shards; ++sid) {
        char fname[64];
        std::snprintf(fname, sizeof(fname), "/shard_%05zu.bin", sid);
        shard_bufs[sid] = read_file_bytes(cert_dir + fname);
        if (!shard_bufs[sid].empty()) {
            shards_hasher.update(shard_bufs[sid].data(), shard_bufs[sid].size());
        }
        total_shard_bytes += shard_bufs[sid].size();
    }
    std::string shards_sha = shards_hasher.final_hex();

    std::vector<ShardStats> shard_stats(m.num_shards);
    std::atomic<size_t> next_sid{0};
    auto worker = [&]() {
        while (true) {
            size_t sid = next_sid.fetch_add(1, std::memory_order_relaxed);
            if (sid >= m.num_shards) break;
            std::vector<Box13> init = {shard_boxes[sid]};
            replay_stream(shard_bufs[sid], false, init, cfg, shard_stats[sid], nullptr, nullptr);
        }
    };

    std::vector<std::thread> pool;
    unsigned use_threads = std::min<unsigned>(num_threads, static_cast<unsigned>(m.num_shards));
    pool.reserve(use_threads);
    for (unsigned t = 0; t < use_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    ShardStats agg = root_stats;
    for (size_t sid = 0; sid < m.num_shards; ++sid) {
        if (!shard_stats[sid].ok) {
            std::cerr << "[FAIL] shard_" << sid << ": " << shard_stats[sid].err << "\n";
            return 1;
        }
        for (int op = 0; op < 26; ++op) agg.op_counts[op] += shard_stats[sid].op_counts[op];
        for (int i = 0; i < 4; ++i) agg.loc9_copy[i] += shard_stats[sid].loc9_copy[i];
        for (int i = 0; i < 3; ++i) agg.loc13_bi[i] += shard_stats[sid].loc13_bi[i];
        agg.kz_shortcut_hits += shard_stats[sid].kz_shortcut_hits;
    }

    uint64_t total_encoded = 0;
    for (int op = 0; op < 26; ++op) total_encoded += agg.op_counts[op];
    uint64_t total_leaves = 0;
    for (int op = 0x10; op <= 0x19; ++op) total_leaves += agg.op_counts[op];
    uint64_t expected_leaves = 8 + agg.op_counts[0x01] + agg.op_counts[0x03];
    if (total_leaves != expected_leaves) {
        std::cerr << "[FAIL] Tree leaf count invariant broken: " << total_leaves
                  << " vs " << expected_leaves << "\n";
        return 1;
    }

    auto t1 = std::chrono::steady_clock::now();
    auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();

    std::cout << "=== CLEAN-ROOM ZERO-FLOAT C++20 FULL CERTIFICATE REPLAY: PASS ===\n";
    std::cout << "Cert dir       : " << cert_dir << "\n";
    std::cout << "Target         : " << static_cast<long long>(cfg.T_num)
              << "/" << static_cast<long long>(cfg.T_den)
              << "  (LOCAL_AMP=" << cfg.local_amp << ", Q=" << cfg.Q
              << ", verifier dyadic scale=2^" << D_SHIFT << " + exact I128/U256)\n";
    std::cout << "manifest.txt   : SHA256=" << manifest_sha << " (" << manifest_bytes.size() << " B)\n";
    std::cout << "root_tree.bin  : SHA256=" << root_sha << " (" << root_bytes.size() << " B)\n";
    std::cout << "152 shards     : SHA256=" << shards_sha << " (" << total_shard_bytes << " B)\n";
    std::cout << "Encoded nodes  : " << total_encoded
              << " (merged tree nodes=" << (total_encoded - agg.op_counts[0x04])
              << ", SHARD_REF=" << agg.op_counts[0x04] << ")\n";
    std::cout << "Total leaves   : " << total_leaves << " (invariant 8+splits=" << expected_leaves << ")\n";
    std::cout << "Internal ops   : 0x01(SPLIT_9D)=" << agg.op_counts[0x01]
              << "  0x02(LIFT)=" << agg.op_counts[0x02]
              << "  0x03(SPLIT_13D)=" << agg.op_counts[0x03]
              << "  0x04(SHARD_REF)=" << agg.op_counts[0x04] << "\n";
    std::cout << "Leaf opcodes   :\n";
    std::cout << "  0x10 infeas4 : " << agg.op_counts[0x10] << "\n";
    std::cout << "  0x11 psi9+   : " << agg.op_counts[0x11] << "\n";
    std::cout << "  0x12 psi13   : " << agg.op_counts[0x12] << "\n";
    std::cout << "  0x13 mono    : " << agg.op_counts[0x13] << "\n";
    std::cout << "  0x14 vecU    : " << agg.op_counts[0x14] << "\n";
    std::cout << "  0x15 conv    : " << agg.op_counts[0x15] << "\n";
    std::cout << "  0x16 PR      : " << agg.op_counts[0x16] << "\n";
    std::cout << "  0x17 lag     : " << agg.op_counts[0x17] << "\n";
    std::cout << "  0x18 loc9    : " << agg.op_counts[0x18]
              << "  (copy4: " << agg.loc9_copy[0] << "," << agg.loc9_copy[1]
              << "," << agg.loc9_copy[2] << "," << agg.loc9_copy[3] << ")\n";
    std::cout << "  0x19 loc13   : " << agg.op_counts[0x19]
              << "  (WideD=" << agg.loc13_bi[0]
              << ", WideC=" << agg.loc13_bi[1]
              << ", Iso1/20=" << agg.loc13_bi[2] << ")\n";
    std::cout << "KZ-infeas shortcuts in Psi: " << agg.kz_shortcut_hits << "\n";
    std::cout << "Threads / Time : " << use_threads << " threads, " << ms << " ms\n";
    return 0;
}
