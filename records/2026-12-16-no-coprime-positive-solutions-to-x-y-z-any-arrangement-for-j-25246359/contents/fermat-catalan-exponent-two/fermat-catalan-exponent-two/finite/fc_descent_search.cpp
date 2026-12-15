// Clean-room, strictly exact 128-bit algebraic-descent enumerator for
// Fermat-Catalan families with an even exponent:
//   d24k <H> [threads]     ALL primitive (2, 4, k) with k >= 5, max(x^2, y^4, z^k) < 2^H
//                          (handles H up to 240 in 128-bit arithmetic!)
//   d23_2r <H> [threads]   ALL primitive (2, 3, 2r) with r >= 4, max(x^2, y^3, z^(2r)) < 2^H
//                          (handles H up to 120+ via double factorization + hash/sieve!)
//   selftest               Calibration & cross-check against all known hits
//
// Zero floating-point arithmetic. Exact 128-bit integer arithmetic + exact Newton isqrt.
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -pthread fc_descent_search.cpp -o fc_descent_search

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

using U = unsigned __int128;
using I = __int128;
using u64 = std::uint64_t;
using i64 = std::int64_t;
using u32 = std::uint32_t;
using u16 = std::uint16_t;
using u8  = std::uint8_t;

static std::string to_dec(U x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + unsigned(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static inline int bitlen_u128(U z) {
    u64 hi = u64(z >> 64);
    if (hi) return 128 - __builtin_clzll(hi);
    u64 lo = u64(z);
    return lo ? (64 - __builtin_clzll(lo)) : 0;
}

static inline bool is_square_u128(U z, U* root_out = nullptr) {
    if (z == 0) {
        if (root_out) *root_out = 0;
        return true;
    }
    int bits = bitlen_u128(z);
    U x = U(1) << ((bits + 1) / 2);
    while (true) {
        U y = (x + z / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    if (x * x == z) {
        if (root_out) *root_out = x;
        return true;
    }
    return false;
}

static inline U gcd_u128(U a, U b) {
    while (b) {
        U r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static inline u64 gcd_u64(u64 a, u64 b) {
    while (b) {
        u64 r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static inline U iabs128(I v) {
    return v < 0 ? U(-v) : U(v);
}

// floor((limit - 1)^(1/e)) exact for any limit <= 2^127
static U max_base_for_power_u128(int e, U limit) {
    if (limit <= 1) return 0;
    U target = limit - 1;
    int b = bitlen_u128(target);
    int hi_bits = (b + e - 1) / e + 1;
    U lo = 1;
    U hi = (hi_bits >= 127) ? (U(1) << 126) : (U(1) << hi_bits);
    while (lo + 1 < hi) {
        U mid = lo + ((hi - lo) >> 1);
        U p = 1;
        bool ok = true;
        for (int i = 0; i < e; ++i) {
            if (p > target / mid) { ok = false; break; }
            p *= mid;
        }
        if (ok) lo = mid;
        else hi = mid;
    }
    return lo;
}

// Compute floor((2^H - 1)^(1/k)) for H up to 240 without overflowing u128 (result fits in u64 for k >= 4, H <= 240).
static u64 max_base_2powH(int H, int k) {
    // Binary search on n: check if n^k < 2^H using log-free exact arithmetic.
    // Since H <= 240 and k >= 4, n < 2^60.
    // Check n^k < 2^H by comparing in two 128-bit halves or simply exact 256-bit mult!
    // Even simpler: represent exact 256-bit unsigned integer as (hi, lo) of u128!
    auto mul256_lt_2powH = [H](u64 base, int exp) -> bool {
        // Compute base^exp in 256-bit (4 x u64 limbs) and check < 2^H.
        std::array<u64, 4> a = {1, 0, 0, 0};
        for (int i = 0; i < exp; ++i) {
            U carry = 0;
            for (int j = 0; j < 4; ++j) {
                U prod = U(a[j]) * base + carry;
                a[j] = u64(prod);
                carry = prod >> 64;
            }
            if (carry) return false;
            // Quick check against 2^H
            int limb = H / 64;
            int bit = H % 64;
            for (int j = limb + 1; j < 4; ++j) if (a[j]) return false;
            if (limb < 4 && (a[limb] >> bit)) return false;
        }
        return true;
    };
    u64 lo = 1;
    int hi_bits = (H + k - 1) / k + 1;
    assert(hi_bits <= 62);
    u64 hi = 1ULL << hi_bits;
    while (lo + 1 < hi) {
        u64 mid = lo + ((hi - lo) >> 1);
        if (mul256_lt_2powH(mid, k)) lo = mid;
        else hi = mid;
    }
    return lo;
}

static inline bool pow_u128_lt(U base, int exp, U limit, U& out) {
    U p = 1;
    for (int i = 0; i < exp; ++i) {
        if (p > (limit - 1) / base) return false;
        p *= base;
    }
    out = p;
    return true;
}

// Fast 64-bit QR bitmask filter for small moduli
static constexpr u64 QR_MASK_64 =
    (1ULL<<0)|(1ULL<<1)|(1ULL<<4)|(1ULL<<9)|(1ULL<<16)|(1ULL<<17)|
    (1ULL<<25)|(1ULL<<33)|(1ULL<<36)|(1ULL<<41)|(1ULL<<49)|(1ULL<<57);

// Verify QR bitmask for 13 at runtime in selftest!
static constexpr u64 QR_MASK_13 =
    (1ULL<<0)|(1ULL<<1)|(1ULL<<3)|(1ULL<<4)|(1ULL<<9)|(1ULL<<10)|(1ULL<<12);

// Exact check whether x^2 < 2^H for any U x < 2^125 and H <= 240
static inline bool sq_lt_2powH(U x, int H) {
    // x^2 < 2^H iff x <= floor(sqrt(2^H - 1)).
    // For even H: iff x < 2^(H/2).
    // For odd H: compute exact 256-bit product x * x and compare against 2^H.
    if (H % 2 == 0) return x < (U(1) << (H / 2));
    // Split x = hi * 2^64 + lo
    u64 lo = u64(x), hi = u64(x >> 64);
    U p00 = U(lo) * lo;
    U p01 = U(lo) * hi;
    U p11 = U(hi) * hi;
    std::array<u64, 4> sq = {0, 0, 0, 0};
    sq[0] = u64(p00);
    U mid = (p00 >> 64) + U(u64(p01)) * 2;
    sq[1] = u64(mid);
    U hi_mid = (mid >> 64) + (p01 >> 64) * 2 + u64(p11);
    sq[2] = u64(hi_mid);
    U top = (hi_mid >> 64) + (p11 >> 64);
    sq[3] = u64(top);
    assert((top >> 64) == 0);
    int limb = H / 64, bit = H % 64;
    for (int j = limb + 1; j < 4; ++j) if (sq[j]) return false;
    return (sq[limb] >> bit) == 0;
}

static inline bool fast_is_square_checked(U z, U* root_out = nullptr) {
    if (!((QR_MASK_64 >> (u64(z) & 63)) & 1ULL)) return false;
    u64 m63 = u64(z % 63);
    u64 m9 = m63 % 9;
    if (m9 != 0 && m9 != 1 && m9 != 4 && m9 != 7) return false;
    u64 m7 = m63 % 7;
    if (m7 != 0 && m7 != 1 && m7 != 2 && m7 != 4) return false;
    u64 m65 = u64(z % 65);
    u64 m5 = m65 % 5;
    if (m5 != 0 && m5 != 1 && m5 != 4) return false;
    u64 m13 = m65 % 13;
    if (!((QR_MASK_13 >> m13) & 1ULL)) return false;
    return is_square_u128(z, root_out);
}

struct Sol24k {
    std::string form; // e.g. "x^2 + y^4 = z^k"
    int k;
    U x, y, z;
    bool operator<(const Sol24k& o) const {
        return std::tie(k, x, y, z, form) < std::tie(o.k, o.x, o.y, o.z, o.form);
    }
    bool operator==(const Sol24k& o) const {
        return std::tie(k, x, y, z, form) == std::tie(o.k, o.x, o.y, o.z, o.form);
    }
};

// ============================================================================
// FAMILY 1: ALL primitive (2, 4, k) with k >= 5 and max(x^2, y^4, z^k) < 2^H
// Works for H up to 240 in 128-bit arithmetic!
// ============================================================================
static std::vector<Sol24k> run_d24k(int H, unsigned nthreads) {
    assert(H >= 10 && H <= 240);
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());

    std::vector<Sol24k> all_sols;

    // Half-height upper bound on max(x, y^2):
    // max(x^2, y^4) < 2^H  <=>  max(x, y^2) <= floor(sqrt(2^H - 1)).
    // Note: if H is even, sqrt(2^H - 1) < 2^(H/2), so max(x, y^2) < 2^(H/2).
    // If H is odd, floor(sqrt(2^H - 1)) < 2^((H+1)/2); we use strict bound M_half = floor(sqrt(2^H - 1)) + 1.
    // Specifically, max(x, y^2) < M_half iff max(x, y^2)^2 < 2^H.
    U M_half_excl;
    if (H % 2 == 0) {
        M_half_excl = U(1) << (H / 2);
    } else {
        // Need smallest M_half_excl such that (M_half_excl - 1)^2 < 2^H <= M_half_excl^2.
        // We compute it for H <= 126 directly, or via exact binary search using 256-bit compare.
        // max_base_2powH(H, 2) does not fit in u64 for H > 124, so for odd H we use the even H + 1 as a
        // superset and filter x^2 < 2^H exactly when a hit is found.
        M_half_excl = U(1) << ((H + 1) / 2);
    }
    const int H_half_bits = (H + 1) / 2;
    assert(H_half_bits <= 124);

    // ------------------------------------------------------------------------
    // Part 1A: x^2 + y^4 = z^k over Z[i]
    // z = a^2 + b^2 is odd > 1, so z >= 5 => 5^k < 2^H.
    // ------------------------------------------------------------------------
    u64 gauss_points_total = 0;
    {
        int kmax = 5;
        while (max_base_2powH(H, kmax) >= 5) ++kmax;
        --kmax;

        std::vector<std::vector<Sol24k>> tsols(nthreads);
        std::vector<u64> tpts(nthreads, 0);

        for (int k = 5; k <= kmax; ++k) {
            u64 Z_max = max_base_2powH(H, k);
            if (Z_max < 5) break;
            // Sector: 0 < b < a, a + b odd, gcd(a, b) == 1, a^2 + b^2 <= Z_max
            // (b == 0 gives z = 1 => impossible; b == a gives a=b=1 => z=2 even => impossible)
            u64 b_max = 0;
            while (2 * (b_max + 1) * (b_max + 1) <= Z_max) ++b_max;

            std::atomic<u64> next_b{1};
            auto worker = [&](unsigned tid) {
                u64 local_pts = 0;
                while (true) {
                    u64 b = next_b.fetch_add(1, std::memory_order_relaxed);
                    if (b > b_max) break;
                    u64 rem = Z_max - b * b;
                    // a starts at b + 1 (opposite parity to b), steps by 2!
                    u64 a = b + 1;
                    // exact integer sqrt of rem
                    U a_max_u = 0;
                    {
                        U lo = b, hi = U(1) << 32;
                        while (lo + 1 < hi) {
                            U mid = lo + ((hi - lo) >> 1);
                            if (mid * mid <= rem) lo = mid;
                            else hi = mid;
                        }
                        a_max_u = lo;
                    }
                    u64 a_max = u64(a_max_u);
                    for (; a <= a_max; a += 2) {
                        if (gcd_u64(a, b) != 1) continue;
                        ++local_pts;
                        // Compute (a + bi)^k in signed 128-bit
                        I re = I(a), im = I(b);
                        I ra = I(a), ib = I(b);
                        for (int step = 1; step < k; ++step) {
                            I nre = re * ra - im * ib;
                            I nim = re * ib + im * ra;
                            re = nre;
                            im = nim;
                        }
                        U ar = iabs128(re);
                        U ai = iabs128(im);
                        if (ar > 0 && ai > 0) {
                            U y_root = 0;
                            if (fast_is_square_checked(ai, &y_root)) {
                                // x = ar, y = y_root, z = a^2 + b^2
                                if (gcd_u128(ar, y_root) == 1) {
                                    tsols[tid].push_back({"x^2 + y^4 = z^k", k, ar, y_root, U(a)*a + U(b)*b});
                                }
                            }
                            if (fast_is_square_checked(ar, &y_root)) {
                                if (gcd_u128(ai, y_root) == 1) {
                                    tsols[tid].push_back({"x^2 + y^4 = z^k", k, ai, y_root, U(a)*a + U(b)*b});
                                }
                            }
                        }
                    }
                }
                tpts[tid] += local_pts;
            };
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
            for (auto& th : pool) th.join();
        }
        for (unsigned t = 0; t < nthreads; ++t) {
            gauss_points_total += tpts[t];
            all_sols.insert(all_sols.end(), tsols[t].begin(), tsols[t].end());
        }
    }

    // ------------------------------------------------------------------------
    // Part 1B: |x^2 - y^4| = z^k, z odd:
    // { |x - y^2|, x + y^2 } = { a^k, b^k } with 1 <= a < b odd, gcd(a,b)=1,
    // a^k + b^k < 2 * M_half_excl.
    // Check (a^k + b^k)/2 == sq (y^4 - x^2 = z^k) AND (b^k - a^k)/2 == sq (x^2 - y^4 = z^k).
    // ------------------------------------------------------------------------
    u64 odd_pairs_total = 0;
    {
        const U sum_limit = M_half_excl << 1; // < 2^(H_half_bits + 1) <= 2^125
        int kmax = H_half_bits + 1;
        std::vector<std::vector<Sol24k>> tsols(nthreads);
        std::vector<u64> tpairs(nthreads, 0);

        for (int k = 5; k <= kmax; ++k) {
            // Generate all odd a^k < sum_limit
            std::vector<U> apow;
            std::vector<u64> abase;
            for (u64 a = 1; ; a += 2) {
                U p = 0;
                if (!pow_u128_lt(a, k, sum_limit, p)) break;
                apow.push_back(p);
                abase.push_back(a);
            }
            if (apow.size() < 2) break; // Since 3^k >= sum_limit, no larger k has b >= 3

            std::atomic<size_t> next_i{0};
            auto worker = [&](unsigned tid) {
                u64 local_pairs = 0;
                const size_t n = apow.size();
                while (true) {
                    size_t i = next_i.fetch_add(1, std::memory_order_relaxed);
                    if (i >= n) break;
                    const U ak = apow[i];
                    const u64 a = abase[i];
                    for (size_t j = i + 1; j < n; ++j) {
                        const U bk = apow[j];
                        if (ak + bk >= sum_limit) break;
                        ++local_pairs;
                        U s = (ak + bk) >> 1;
                        U d = (bk - ak) >> 1;
                        U y_root = 0;
                        if (fast_is_square_checked(s, &y_root)) {
                            if (gcd_u64(a, abase[j]) == 1) {
                                // y^4 - x^2 = z^k: y = y_root, x = d, z = a*b
                                tsols[tid].push_back({"x^2 + z^k = y^4", k, d, y_root, U(a) * abase[j]});
                            }
                        }
                        if (fast_is_square_checked(d, &y_root)) {
                            if (gcd_u64(a, abase[j]) == 1) {
                                // x^2 - y^4 = z^k: x = s, y = y_root, z = a*b
                                tsols[tid].push_back({"y^4 + z^k = x^2", k, s, y_root, U(a) * abase[j]});
                            }
                        }
                    }
                }
                tpairs[tid] += local_pairs;
            };
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
            for (auto& th : pool) th.join();
        }
        for (unsigned t = 0; t < nthreads; ++t) {
            odd_pairs_total += tpairs[t];
            all_sols.insert(all_sols.end(), tsols[t].begin(), tsols[t].end());
        }
    }

    // ------------------------------------------------------------------------
    // Part 1C: |x^2 - y^4| = z^k, z even:
    // { |x - y^2|, x + y^2 } = { 2 a^k, 2^(k-1) b^k } with a >= 1 odd, b >= 1 any parity,
    // gcd(a, b) == 1, a^k + 2^(k-2) b^k < M_half_excl.
    // Check a^k + 2^(k-2) b^k == sq (y^4 - x^2 = z^k) AND |2^(k-2) b^k - a^k| == sq (x^2 - y^4 = z^k).
    // ------------------------------------------------------------------------
    u64 even_pairs_total = 0;
    {
        int kmax = H_half_bits + 2;
        std::vector<std::vector<Sol24k>> tsols(nthreads);
        std::vector<u64> tpairs(nthreads, 0);

        for (int k = 5; k <= kmax; ++k) {
            if (k - 2 >= H_half_bits) break; // 2^(k-2) * 1^k >= M_half_excl
            const U scale = U(1) << (k - 2);
            const U b_pow_lim = (M_half_excl - 1) / scale + 1; // need scale * b^k < M_half_excl

            std::vector<U> apow, bpow;
            std::vector<u64> abase, bbase;
            for (u64 a = 1; ; a += 2) {
                U p = 0;
                if (!pow_u128_lt(a, k, M_half_excl, p)) break;
                apow.push_back(p);
                abase.push_back(a);
            }
            for (u64 b = 1; ; ++b) {
                U p = 0;
                if (!pow_u128_lt(b, k, b_pow_lim, p)) break;
                bpow.push_back(scale * p);
                bbase.push_back(b);
            }
            if (apow.empty() || bpow.empty()) continue;

            std::atomic<size_t> next_i{0};
            auto worker = [&](unsigned tid) {
                u64 local_pairs = 0;
                const size_t nA = apow.size(), nB = bpow.size();
                while (true) {
                    size_t i = next_i.fetch_add(1, std::memory_order_relaxed);
                    if (i >= nA) break;
                    const U ak = apow[i];
                    const u64 a = abase[i];
                    for (size_t j = 0; j < nB; ++j) {
                        const U sbk = bpow[j];
                        if (ak + sbk >= M_half_excl) break;
                        ++local_pairs;
                        U s = ak + sbk;
                        U d = (sbk > ak) ? (sbk - ak) : (ak - sbk);
                        U y_root = 0;
                        if (fast_is_square_checked(s, &y_root)) {
                            if (gcd_u64(a, bbase[j]) == 1) {
                                tsols[tid].push_back({"x^2 + z^k = y^4", k, d, y_root, U(2) * a * bbase[j]});
                            }
                        }
                        if (d > 0 && fast_is_square_checked(d, &y_root)) {
                            if (gcd_u64(a, bbase[j]) == 1) {
                                tsols[tid].push_back({"y^4 + z^k = x^2", k, s, y_root, U(2) * a * bbase[j]});
                            }
                        }
                    }
                }
                tpairs[tid] += local_pairs;
            };
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
            for (auto& th : pool) th.join();
        }
        for (unsigned t = 0; t < nthreads; ++t) {
            even_pairs_total += tpairs[t];
            all_sols.insert(all_sols.end(), tsols[t].begin(), tsols[t].end());
        }
    }

    // Filter strictly max(x^2, y^4, z^k) < 2^H (exact even for odd H!) and deduplicate
    {
        std::vector<Sol24k> filtered;
        for (const auto& s : all_sols) {
            if (sq_lt_2powH(s.x, H) && sq_lt_2powH(s.y * s.y, H)) {
                filtered.push_back(s);
            }
        }
        all_sols.swap(filtered);
    }
    std::sort(all_sols.begin(), all_sols.end());
    all_sols.erase(std::unique(all_sols.begin(), all_sols.end()), all_sols.end());

    std::cout << "mode=d24k H=" << H
              << " gauss_pts=" << gauss_points_total
              << " odd_pairs=" << odd_pairs_total
              << " even_pairs=" << even_pairs_total
              << " sols=" << all_sols.size() << '\n';
    for (const auto& s : all_sols) {
        std::cout << "  SOL [" << s.form << "]: x=" << to_dec(s.x)
                  << " y=" << to_dec(s.y) << " z=" << to_dec(s.z) << " k=" << s.k << '\n';
    }
    return all_sols;
}

// ============================================================================
// FAMILY 2: ALL primitive (2, 3, 2r) with r >= 4 and max(x^2, y^3, z^(2r)) < 2^H
// Parts 2A (x^2+z^(2r)=y^3) and 2B (|x^2-z^(2r)|=y^3, y odd) work up to H = 200+!
// Part 2C (|x^2-z^(2r)|=y^3, y even: |2 b^3 +/- a^3| = z^r) uses hash+QR filter up to H = 114!
// ============================================================================
struct Sol23_2r {
    std::string form;
    int r;
    U x, y, z;
    bool operator<(const Sol23_2r& o) const {
        return std::tie(r, x, y, z, form) < std::tie(o.r, o.x, o.y, o.z, o.form);
    }
    bool operator==(const Sol23_2r& o) const {
        return std::tie(r, x, y, z, form) == std::tie(o.r, o.x, o.y, o.z, o.form);
    }
};

// Hash set for exact lookup of r-th powers (r >= 4) below 2^(H/2)
struct PowerHashSet {
    static constexpr u64 MA = 0x9e3779b97f4a7c15ULL;
    static constexpr u64 MB = 0xd6e8feb86659fd93ULL;
    static constexpr u32 BITS = 22; // 4M bits = 512 KB (fits easily in L2!)
    static constexpr u32 MASK_B = (1u << BITS) - 1;
    std::vector<u64> bf1, bf2;
    std::vector<U> tab;
    u64 tmask = 0;

    static inline u32 h1(U x) { return u32((u64(x) * MA) >> (64 - BITS)); }
    static inline u32 h2(U x) { return u32((u64(x) * MB) >> (64 - BITS)); }

    explicit PowerHashSet(const std::vector<U>& vals)
        : bf1((1u << BITS) / 64, 0), bf2((1u << BITS) / 64, 0) {
        size_t sz = 16;
        while (sz < 2 * vals.size() + 16) sz <<= 1;
        tab.assign(sz, 0);
        tmask = sz - 1;
        for (U v : vals) {
            assert(v > 0);
            u32 p1 = h1(v), p2 = h2(v);
            bf1[p1 >> 6] |= (1ULL << (p1 & 63));
            bf2[p2 >> 6] |= (1ULL << (p2 & 63));
            size_t idx = p1 & tmask;
            while (tab[idx]) idx = (idx + 1) & tmask;
            tab[idx] = v;
        }
        for (U v : vals) assert(contains(v));
    }

    inline bool contains(U v) const {
        u32 p1 = h1(v);
        if (!((bf1[p1 >> 6] >> (p1 & 63)) & 1ULL)) return false;
        u32 p2 = h2(v);
        if (!((bf2[p2 >> 6] >> (p2 & 63)) & 1ULL)) return false;
        for (size_t idx = p1 & tmask; tab[idx]; idx = (idx + 1) & tmask) {
            if (tab[idx] == v) return true;
        }
        return false;
    }
};

static std::vector<Sol23_2r> run_d23_2r(int H, unsigned nthreads) {
    assert(H >= 12 && H <= 120);
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    const U limit = U(1) << H;
    const U M_half = (H % 2 == 0) ? (U(1) << (H / 2)) : (max_base_for_power_u128(2, limit) + 1);
    const U Y_max = max_base_for_power_u128(3, limit); // y <= Y_max

    std::vector<Sol23_2r> all_sols;

    // ------------------------------------------------------------------------
    // Part 2A: x^2 + z^(2r) = y^3 (r >= 4)
    // Case 3 nmid b: 3 a^2 = u^(2r) +/- v^r, u^r < sqrt(Y_max), v^r < 3 Y_max
    // Case 3 | b:    a^2 = 3^(2r-3) u^(2r) +/- v^r, 3^(r-1) u^r < sqrt(Y_max), v^r < Y_max
    // ------------------------------------------------------------------------
    u64 pairs_2a = 0;
    {
        const U B_max = max_base_for_power_u128(2, Y_max + 1); // b <= B_max
        const int rmax = H / 2;
        for (int r = 4; r <= rmax; ++r) {
            // Subcase 3 nmid b:
            u64 umax1 = u64(max_base_for_power_u128(r, B_max + 1));
            u64 vmax1 = u64(max_base_for_power_u128(r, 3 * Y_max + 1));
            if (umax1 >= 1 && vmax1 >= 1) {
                std::vector<U> vpow;
                vpow.reserve(vmax1);
                for (u64 v = 1; v <= vmax1; ++v) {
                    if (v % 3 == 0) continue;
                    U p = 1;
                    for (int i = 0; i < r; ++i) p *= v;
                    vpow.push_back(p);
                }
                for (u64 u = 1; u <= umax1; ++u) {
                    if (u % 3 == 0) continue;
                    U ur = 1;
                    for (int i = 0; i < r; ++i) ur *= u;
                    U u2r = ur * ur;
                    for (U vr : vpow) {
                        ++pairs_2a;
                        // + sign: 3 a^2 = u2r + vr
                        U s = u2r + vr;
                        if (s % 3 == 0) {
                            U a = 0;
                            if (fast_is_square_checked(s / 3, &a) && a > 0) {
                                U y = a * a + ur * ur;
                                if (y <= Y_max && gcd_u128(a, ur) == 1 && ((a ^ ur) & 1)) {
                                    U b = ur;
                                    U x = a * iabs128(I(a*a) - 3*I(b*b));
                                    U zr = b * vr;
                                    if (x > 0 && gcd_u128(x, zr) == 1) {
                                        U z = max_base_for_power_u128(r, zr + 1);
                                        all_sols.push_back({"x^2 + z^(2r) = y^3", r, x, y, z});
                                    }
                                }
                            }
                        }
                        // 3 a^2 - b^2 = +/- v^r gives 3 a^2 = b^2 +/- v^r, so only u2r + vr and u2r - vr (when u2r > vr).
                        if (u2r > vr) {
                            U d = u2r - vr;
                            if (d % 3 == 0) {
                                U a = 0;
                                if (fast_is_square_checked(d / 3, &a) && a > 0) {
                                    U y = a * a + ur * ur;
                                    if (y <= Y_max && gcd_u128(a, ur) == 1 && ((a ^ ur) & 1)) {
                                        U b = ur;
                                        U x = a * iabs128(I(a*a) - 3*I(b*b));
                                        U zr = b * vr;
                                        if (x > 0 && gcd_u128(x, zr) == 1) {
                                            U z = max_base_for_power_u128(r, zr + 1);
                                            all_sols.push_back({"x^2 + z^(2r) = y^3", r, x, y, z});
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // Subcase 3 | b: b = 3^(r-1) u^r <= B_max, a^2 = 3^(2r-3) u^(2r) +/- v^r
            U p3 = 1;
            bool ok3 = true;
            for (int i = 0; i < r - 1; ++i) {
                if (p3 > B_max / 3) { ok3 = false; break; }
                p3 *= 3;
            }
            if (!ok3) continue;
            u64 umax2 = u64(max_base_for_power_u128(r, B_max / p3 + 1));
            u64 vmax2 = u64(max_base_for_power_u128(r, Y_max + 1));
            if (umax2 >= 1 && vmax2 >= 1) {
                std::vector<U> vpow;
                for (u64 v = 1; v <= vmax2; ++v) {
                    if (v % 3 == 0) continue;
                    U p = 1;
                    for (int i = 0; i < r; ++i) p *= v;
                    vpow.push_back(p);
                }
                for (u64 u = 1; u <= umax2; ++u) {
                    U ur = 1;
                    for (int i = 0; i < r; ++i) ur *= u;
                    U b = p3 * ur;
                    U b0 = b / 3;
                    U three_b0sq = 3 * b0 * b0; // = 3^(2r-3) u^(2r)
                    for (U vr : vpow) {
                        ++pairs_2a;
                        // a^2 = 3 b0^2 + vr  OR  a^2 = 3 b0^2 - vr
                        U s = three_b0sq + vr;
                        U a = 0;
                        if (fast_is_square_checked(s, &a) && a > 0 && a % 3 != 0) {
                            U y = a * a + b * b;
                            if (y <= Y_max && gcd_u128(a, b) == 1 && ((a ^ b) & 1)) {
                                U x = a * iabs128(I(a*a) - 3*I(b*b));
                                U zr = b * 3 * vr;
                                if (x > 0 && gcd_u128(x, zr) == 1) {
                                    U z = max_base_for_power_u128(r, zr + 1);
                                    all_sols.push_back({"x^2 + z^(2r) = y^3", r, x, y, z});
                                }
                            }
                        }
                        if (three_b0sq > vr) {
                            U d = three_b0sq - vr;
                            if (fast_is_square_checked(d, &a) && a > 0 && a % 3 != 0) {
                                U y = a * a + b * b;
                                if (y <= Y_max && gcd_u128(a, b) == 1 && ((a ^ b) & 1)) {
                                    U x = a * iabs128(I(a*a) - 3*I(b*b));
                                    U zr = b * 3 * vr;
                                    if (x > 0 && gcd_u128(x, zr) == 1) {
                                        U z = max_base_for_power_u128(r, zr + 1);
                                        all_sols.push_back({"x^2 + z^(2r) = y^3", r, x, y, z});
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // Part 2B: |x^2 - z^(2r)| = y^3, y odd (r >= 4)
    // A^3 + B^3 = 2 z^r with A, B odd coprime, B > |A| >= 1, |A|^3 + B^3 < 2 M_half.
    // S = B + A > 0 (even), Q = B^2 - AB + A^2 > 0 (odd), 4Q - S^2 = 3 (B - A)^2.
    // ------------------------------------------------------------------------
    u64 pairs_2b = 0;
    {
        const U B_lim = max_base_for_power_u128(3, 2 * M_half) + 1;
        const U S_max = 2 * B_lim;
        const U Q_max = 3 * B_lim * B_lim;
        const int rmax = H / 2;
        for (int r = 4; r <= rmax; ++r) {
            auto check_SQ = [&](U S, U Q, U z_val) {
                if (4 * Q <= S * S) return;
                U num = 4 * Q - S * S;
                if (num % 3 != 0) return;
                U D = 0;
                if (!fast_is_square_checked(num / 3, &D) || D == 0) return;
                if (((S ^ D) & 1) != 0) return;
                U B = (S + D) >> 1;
                I A = (I(S) - I(D)) / 2;
                U a_abs = iabs128(A);
                if (a_abs == 0 || B <= a_abs) return;
                if ((a_abs & 1) == 0 || (B & 1) == 0) return;
                if (gcd_u128(a_abs, B) != 1) return;
                U a3 = a_abs * a_abs * a_abs;
                U b3 = B * B * B;
                if (a3 + b3 >= 2 * M_half) return;
                U y = a_abs * B;
                U sum_h = (a3 + b3) >> 1;
                U dif_h = (b3 - a3) >> 1;
                if (A > 0) {
                    // z^r = (b^3 + a^3)/2 = sum_h => z^(2r) - x^2 = y^3 => x = dif_h
                    all_sols.push_back({"x^2 + y^3 = z^(2r)", r, dif_h, y, z_val});
                } else {
                    // z^r = (b^3 - a^3)/2 = dif_h => x^2 - z^(2r) = y^3 => x = sum_h
                    all_sols.push_back({"z^(2r) + y^3 = x^2", r, sum_h, y, z_val});
                }
            };

            // 3 nmid z: S = 2 u^r, Q = v^r (v odd, 3 nmid v)
            u64 umax1 = u64(max_base_for_power_u128(r, S_max / 2 + 1));
            u64 vmax1 = u64(max_base_for_power_u128(r, Q_max + 1));
            if (umax1 >= 1 && vmax1 >= 1) {
                std::vector<std::pair<u64, U>> vlist;
                for (u64 v = 1; v <= vmax1; v += 2) {
                    if (v % 3 == 0) continue;
                    U p = 1;
                    for (int i = 0; i < r; ++i) p *= v;
                    vlist.push_back({v, p});
                }
                for (u64 u = 1; u <= umax1; ++u) {
                    if (u % 3 == 0) continue;
                    U ur = 1;
                    for (int i = 0; i < r; ++i) ur *= u;
                    U S = 2 * ur;
                    for (const auto& [v, vr] : vlist) {
                        ++pairs_2b;
                        if (gcd_u64(u, v) != 1) continue;
                        check_SQ(S, vr, U(u) * v);
                    }
                }
            }
            // 3 | z: S = 2 * 3^(r-1) u^r, Q = 3 v^r (v odd, 3 nmid v)
            U p3 = 1;
            bool ok3 = true;
            for (int i = 0; i < r - 1; ++i) {
                if (p3 > S_max / 6) { ok3 = false; break; }
                p3 *= 3;
            }
            if (!ok3) continue;
            u64 umax2 = u64(max_base_for_power_u128(r, S_max / (2 * p3) + 1));
            u64 vmax2 = u64(max_base_for_power_u128(r, Q_max / 3 + 1));
            if (umax2 >= 1 && vmax2 >= 1) {
                std::vector<std::pair<u64, U>> vlist;
                for (u64 v = 1; v <= vmax2; v += 2) {
                    if (v % 3 == 0) continue;
                    U p = 1;
                    for (int i = 0; i < r; ++i) p *= v;
                    vlist.push_back({v, 3 * p});
                }
                for (u64 u = 1; u <= umax2; ++u) {
                    U ur = 1;
                    for (int i = 0; i < r; ++i) ur *= u;
                    U S = 2 * p3 * ur;
                    for (const auto& [v, Q] : vlist) {
                        ++pairs_2b;
                        if (gcd_u64(u, v) != 1) continue;
                        check_SQ(S, Q, U(3) * u * v);
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // Part 2C: |x^2 - z^(2r)| = y^3, y even (r >= 4):
    // a >= 1 odd, b >= 1 any parity, gcd(a, b) = 1, a^3 + 2 b^3 < M_half.
    // Check if a^3 + 2 b^3 or |2 b^3 - a^3| is in P_{>=4}(M_half) (odd powers!).
    // ------------------------------------------------------------------------
    u64 pairs_2c = 0;
    {
        // Build set T of all ODD r-th powers (r >= 4) strictly below M_half
        std::vector<U> T_vals;
        T_vals.push_back(1);
        int emax = (H + 1) / 2;
        for (int e = 4; e <= emax; ++e) {
            for (u64 z = 3; ; z += 2) {
                U p = 0;
                if (!pow_u128_lt(z, e, M_half, p)) break;
                T_vals.push_back(p);
            }
        }
        std::sort(T_vals.begin(), T_vals.end());
        T_vals.erase(std::unique(T_vals.begin(), T_vals.end()), T_vals.end());
        PowerHashSet T_set(T_vals);

        std::vector<U> a3s, tb3s;
        std::vector<u64> as, bs;
        for (u64 a = 1; ; a += 2) {
            U a3 = U(a) * a * a;
            if (a3 >= M_half) break;
            a3s.push_back(a3);
            as.push_back(a);
        }
        for (u64 b = 1; ; ++b) {
            U tb3 = U(2) * b * b * b;
            if (tb3 >= M_half) break;
            tb3s.push_back(tb3);
            bs.push_back(b);
        }

        // Residue filter: a value can lie in T only if its residue mod QT = 5040 is a residue of T.
        static constexpr u32 QT = 16u * 9u * 5u * 7u; // 5040
        std::vector<u8> in_T_mod(2 * QT, 0);
        for (U v : T_vals) in_T_mod[v % QT] = 1;
        for (u32 i = 0; i < QT; ++i) in_T_mod[QT + i] = in_T_mod[i];

        // Precompute residues mod QT for a3s and tb3s
        std::vector<u16> ar(a3s.size()), br(tb3s.size()), bnr(tb3s.size());
        for (size_t i = 0; i < a3s.size(); ++i) ar[i] = u16(a3s[i] % QT);
        for (size_t j = 0; j < tb3s.size(); ++j) {
            u16 r = u16(tb3s[j] % QT);
            br[j] = r;
            bnr[j] = (r == 0) ? 0 : u16(QT - r);
        }

        std::atomic<size_t> next_i{0};
        std::vector<std::vector<Sol23_2r>> tsols(nthreads);
        std::vector<u64> tpairs(nthreads, 0);

        auto record_if_power = [&](std::vector<Sol23_2r>& out, U val, const std::string& form, U x_val, U y_val) {
            // Find all r >= 4 such that val = z^r
            if (val == 1) {
                out.push_back({form, 4, x_val, y_val, 1});
                return;
            }
            for (int r = 4; r <= emax; ++r) {
                U z = max_base_for_power_u128(r, val + 1);
                U p = 0;
                if (z >= 2 && pow_u128_lt(z, r, val + 1, p) && p == val) {
                    out.push_back({form, r, x_val, y_val, z});
                }
            }
        };

        auto worker = [&](unsigned tid) {
            u64 local_pairs = 0;
            const size_t nA = a3s.size();
            const u8* modp = in_T_mod.data();
            const u16* brp = br.data();
            const u16* bnrp = bnr.data();
            const U* tb3p = tb3s.data();

            while (true) {
                size_t i = next_i.fetch_add(1, std::memory_order_relaxed);
                if (i >= nA) break;
                const U a3 = a3s[i];
                const u64 a = as[i];
                const U rem = M_half - a3;
                // Find max j with tb3s[j] < rem
                size_t j_end = std::lower_bound(tb3s.begin(), tb3s.end(), rem) - tb3s.begin();
                local_pairs += j_end;
                const u8* row_sum = modp + ar[i];
                const u16 a_mod = ar[i];
                for (size_t j = 0; j < j_end; ++j) {
                    if (__builtin_expect(row_sum[brp[j]], 0)) {
                        U s = a3 + tb3p[j];
                        if (T_set.contains(s) && gcd_u64(a, bs[j]) == 1) {
                            U d = (tb3p[j] > a3) ? (tb3p[j] - a3) : (a3 - tb3p[j]);
                            record_if_power(tsols[tid], s, "x^2 + y^3 = z^(2r)", d, U(2) * a * bs[j]);
                        }
                    }
                    // For |2 b^3 - a^3|: check both signs via a_mod + bnr[j] (for a^3 - 2b^3) or br[j] + (QT - a_mod) (for 2b^3 - a^3)
                    u16 dmod = (tb3p[j] > a3) ? u16(brp[j] + (a_mod == 0 ? 0 : QT - a_mod)) : u16(a_mod + bnrp[j]);
                    if (__builtin_expect(modp[dmod], 0)) {
                        U d = (tb3p[j] > a3) ? (tb3p[j] - a3) : (a3 - tb3p[j]);
                        if (T_set.contains(d) && gcd_u64(a, bs[j]) == 1) {
                            U s = a3 + tb3p[j];
                            record_if_power(tsols[tid], d, "z^(2r) + y^3 = x^2", s, U(2) * a * bs[j]);
                        }
                    }
                }
            }
            tpairs[tid] = local_pairs;
        };
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();
        for (unsigned t = 0; t < nthreads; ++t) {
            pairs_2c += tpairs[t];
            all_sols.insert(all_sols.end(), tsols[t].begin(), tsols[t].end());
        }
    }

    std::sort(all_sols.begin(), all_sols.end());
    all_sols.erase(std::unique(all_sols.begin(), all_sols.end()), all_sols.end());
    std::cout << "mode=d23_2r H=" << H
              << " pairs_2a=" << pairs_2a
              << " pairs_2b=" << pairs_2b
              << " pairs_2c=" << pairs_2c
              << " sols=" << all_sols.size() << '\n';
    for (const auto& s : all_sols) {
        std::cout << "  SOL [" << s.form << "]: x=" << to_dec(s.x)
                  << " y=" << to_dec(s.y) << " z=" << to_dec(s.z) << " 2r=" << 2 * s.r << '\n';
    }
    return all_sols;
}

static void run_selftest() {
    // Verify QR_MASK_13
    u64 m13 = 0;
    for (int t = 0; t < 13; ++t) m13 |= (1ULL << ((t * t) % 13));
    assert(m13 == QR_MASK_13);

    auto s24 = run_d24k(80, 8);
    const std::vector<Sol24k> exp24 = {
        {"x^2 + z^k = y^4", 5, 7, 3, 2},
        {"y^4 + z^k = x^2", 5, 122, 11, 3}
    };
    assert(s24 == exp24);
    std::cout << "[selftest] d24k H=80 PASSED (exact 2 known tuples verified)\n";

    auto s23 = run_d23_2r(60, 8);
    const std::vector<Sol23_2r> exp23 = {
        {"z^(2r) + y^3 = x^2", 4, 3, 2, 1},
        {"x^2 + z^(2r) = y^3", 4, 1549034, 15613, 33},
        {"z^(2r) + y^3 = x^2", 4, 30042907, 96222, 43}
    };
    assert(s23 == exp23);
    std::cout << "[selftest] d23_2r H=60 PASSED (exact 3 known tuples verified)\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " [selftest | d24k <H> [threads] | d23_2r <H> [threads]]\n";
        return 2;
    }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();
    if (mode == "selftest") {
        run_selftest();
    } else if (mode == "d24k") {
        int H = std::stoi(argv[2]);
        unsigned threads = argc >= 4 ? unsigned(std::stoi(argv[3])) : 0;
        run_d24k(H, threads);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "time=" << std::fixed << std::setprecision(3) << sec << "s\n";
    } else if (mode == "d23_2r") {
        int H = std::stoi(argv[2]);
        unsigned threads = argc >= 4 ? unsigned(std::stoi(argv[3])) : 0;
        run_d23_2r(H, threads);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "time=" << std::fixed << std::setprecision(3) << sec << "s\n";
    } else {
        std::cerr << "Unknown mode: " << mode << '\n';
        return 2;
    }
    return 0;
}
