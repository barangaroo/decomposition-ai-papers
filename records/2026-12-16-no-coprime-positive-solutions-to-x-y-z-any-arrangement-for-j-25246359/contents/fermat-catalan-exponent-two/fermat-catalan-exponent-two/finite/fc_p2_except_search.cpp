// Clean-room, strictly exact 128-bit enumerator for the order-2-free descended
// equations from Proposition D2 (DESCENTS.md):
//
// Modes:
//   two_yr <H> [threads]      All odd coprime 1 <= a < b, odd y >= 1, k >= 5, r >= 3:
//                             b^k +/- a^k = 2 y^r with max(a^k, b^k, 2 y^r) < 2^H.
//                             (Closes Prop D2(a) |x^2 - y^(2r)| = z^k and Prop D2(b) x^2 + y^(2r) = z^(2s).)
//   two_yr_full <H> [threads] Generalized full-number check for strict pairs 1 <= U < V < 2^H:
//                             U + V = 2 W < 2^H or V - U = 2 W, with U, V odd 4-full outside 3,
//                             W odd 3-full, gcd(U, V) = 1. (Excludes U = V = 1, where 1+1 = 2*1.)
//   gauss_2iyr <H_alpha> [kmin=5] [threads]
//                             All primitive x^2 + y^(2r) = z^k (r >= 3, k >= kmin) over Z[i]
//                             with |alpha|^k < 2^H_alpha (z^k < 2^(2*H_alpha)).
//   selftest                  Calibration & sanity checks
//
// Zero floating-point arithmetic. Exact 128-bit integer arithmetic + exact integer roots.
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread fc_p2_except_search.cpp -o fc_p2_except_search

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

using U = unsigned __int128;
using I = __int128;
using u64 = std::uint64_t;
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

static inline U gcd_u128(U a, U b) {
    while (b) { U r = a % b; a = b; b = r; }
    return a;
}

static inline u64 gcd_u64(u64 a, u64 b) {
    while (b) { u64 r = a % b; a = b; b = r; }
    return a;
}

static inline U iabs128(I v) { return v < 0 ? U(-v) : U(v); }

// Exact floor((2^H - 1)^(1/k)) for H <= 240 via 256-bit arithmetic
static u64 max_base_2powH(int H, int k) {
    auto lt_2powH = [H](u64 base, int exp) -> bool {
        std::array<u64, 4> a = {1, 0, 0, 0};
        for (int i = 0; i < exp; ++i) {
            U carry = 0;
            for (int j = 0; j < 4; ++j) {
                U prod = U(a[j]) * base + carry;
                a[j] = u64(prod);
                carry = prod >> 64;
            }
            if (carry) return false;
            int limb = H / 64, bit = H % 64;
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
        if (lt_2powH(mid, k)) lo = mid;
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

static inline bool is_square_u128(U z, U* root_out = nullptr) {
    if (z == 0) { if (root_out) *root_out = 0; return true; }
    int bits = bitlen_u128(z);
    U x = U(1) << ((bits + 1) / 2);
    while (true) {
        U y = (x + z / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    if (x * x == z) { if (root_out) *root_out = x; return true; }
    return false;
}

static inline bool is_cube_u128(U z, U* root_out = nullptr) {
    if (z == 0) { if (root_out) *root_out = 0; return true; }
    if (z == 1) { if (root_out) *root_out = 1; return true; }
    int bits = bitlen_u128(z);
    int hi_bits = (bits + 2) / 3 + 1;
    U lo = 1, hi = U(1) << hi_bits;
    while (lo + 1 < hi) {
        U mid = lo + ((hi - lo) >> 1);
        U m2 = mid * mid;
        if (m2 <= z / mid) lo = mid;
        else hi = mid;
    }
    if (lo * lo * lo == z) { if (root_out) *root_out = lo; return true; }
    return false;
}

static inline bool is_fourth_u128(U z, U* root_out = nullptr) {
    U s = 0;
    if (!is_square_u128(z, &s)) return false;
    return is_square_u128(s, root_out);
}

// Fast exact membership hash set with two L2-resident Bloom filters
struct U128HashSet {
    static constexpr u64 MA = 0x9e3779b97f4a7c15ULL;
    static constexpr u64 MB = 0xd6e8feb86659fd93ULL;
    u32 bits = 24;
    std::vector<u64> bf1, bf2;
    std::vector<U> tab;
    u64 tmask = 0;

    inline u32 h1(U x) const { return u32((u64(x) * MA) >> (64 - bits)); }
    inline u32 h2(U x) const { return u32((u64(x) * MB) >> (64 - bits)); }

    explicit U128HashSet(const std::vector<U>& vals, u32 bf_bits = 24)
        : bits(bf_bits), bf1((1u << bf_bits) / 64, 0), bf2((1u << bf_bits) / 64, 0) {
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

// Build periodic 2*M table of K-th power residues mod M (K=3 or K=4)
static std::vector<u8> make_pow_res_table(u32 M, int K) {
    std::vector<u8> t(2 * M, 0);
    for (u64 x = 0; x < M; ++x) {
        u64 p = 1;
        for (int j = 0; j < K; ++j) p = (p * x) % M;
        t[p] = 1;
    }
    for (u32 i = 0; i < M; ++i) t[M + i] = t[i];
    return t;
}

// ============================================================================
// Mode 1: two_yr <H>
// All odd coprime 1 <= a < b, odd y >= 1, k >= 5, r >= 3:
//   b^k + a^k = 2 y^r  (with b^k + a^k < 2^H)
//   b^k - a^k = 2 y^r  (with b^k < 2^H)
// Note: (b^k +/- a^k)/2 is odd iff b^k +/- a^k == 2 (mod 4).
// Target y^r < 2^(H-1) is either a cube (r=3), a 4th power (r=4), or in P_{>=5,odd}(H-1).
// ============================================================================
struct SolTwoYr {
    int sign; // +1 or -1
    int k;
    u64 a, b;
    U yr;
    bool operator<(const SolTwoYr& o) const {
        return std::tie(k, a, b, sign, yr) < std::tie(o.k, o.a, o.b, o.sign, o.yr);
    }
    bool operator==(const SolTwoYr& o) const {
        return std::tie(k, a, b, sign, yr) == std::tie(o.k, o.a, o.b, o.sign, o.yr);
    }
};

static std::vector<SolTwoYr> run_two_yr(int H, unsigned nthreads) {
    assert(H >= 6 && H <= 125);
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    const U limit = U(1) << H;
    const U half_lim = U(1) << (H - 1);

    // Precompute odd >=5th powers strictly below 2^(H-1)
    std::vector<U> P5_odd;
    P5_odd.push_back(1);
    for (int e = 5; e < H - 1; ++e) {
        for (u64 y = 3; ; y += 2) {
            U p = 0;
            if (!pow_u128_lt(y, e, half_lim, p)) break;
            P5_odd.push_back(p);
        }
    }
    std::sort(P5_odd.begin(), P5_odd.end());
    P5_odd.erase(std::unique(P5_odd.begin(), P5_odd.end()), P5_odd.end());
    U128HashSet P5_set(P5_odd, 23);

    // Fast cubic & 4th-power residue tables (L1-resident)
    static constexpr u32 C1 = 9u * 7u * 13u;   // 819 (pass rate (3/9)*(3/7)*(5/13) = 5.49%!)
    static constexpr u32 C2 = 19u * 31u;       // 589 (pass rate (7/19)*(11/31) = 13.07%)
    static constexpr u32 C3 = 37u * 43u;       // 1591 (pass rate (13/37)*(15/43) = 12.26%)
    const auto cub1 = make_pow_res_table(C1, 3);
    const auto cub2 = make_pow_res_table(C2, 3);
    const auto cub3 = make_pow_res_table(C3, 3);

    static constexpr u32 F1 = 16u * 5u * 13u;  // 1040 (pass rate (2/16)*(2/5)*(4/13) = 1.54%!)
    static constexpr u32 F2 = 17u * 29u;       // 493  (pass rate (5/17)*(8/29) = 8.11%)
    const auto frt1 = make_pow_res_table(F1, 4);
    const auto frt2 = make_pow_res_table(F2, 4);

    // Since b^k and a^k are odd, exactly one of (b^k + a^k)/2 and (b^k - a^k)/2 is odd (one of b^k +/- a^k is
    // 2 mod 4, the other 0 mod 4), so only that half-sum or half-difference can equal the odd y^r and is tested.

    auto is_odd_rth = [&](U w) -> bool {
        // w is guaranteed odd and < half_lim
        if (w == 1) return true;
        // Cube check
        if (cub1[w % C1] && cub2[w % C2] && cub3[w % C3]) {
            if (is_cube_u128(w)) return true;
        }
        // Fourth-power check
        if (frt1[w % F1] && frt2[w % F2]) {
            if (is_fourth_u128(w)) return true;
        }
        // >=5th power check
        return P5_set.contains(w);
    };

    u64 total_pairs = 0;
    std::vector<SolTwoYr> all_sols;

    for (int k = 5; k < H; ++k) {
        std::vector<U> apow;
        std::vector<u64> abase;
        for (u64 a = 1; ; a += 2) {
            U p = 0;
            if (!pow_u128_lt(a, k, limit, p)) break;
            apow.push_back(p);
            abase.push_back(a);
        }
        if (apow.size() < 2) break; // 3^k >= limit

        std::atomic<size_t> next_i{0};
        std::vector<std::vector<SolTwoYr>> tsols(nthreads);
        std::vector<u64> tpairs(nthreads, 0);

        auto worker = [&](unsigned tid) {
            u64 lp = 0;
            const size_t n = apow.size();
            while (true) {
                size_t i = next_i.fetch_add(1, std::memory_order_relaxed);
                if (i >= n) break;
                const U ak = apow[i];
                const u64 a = abase[i];
                const u64 a_m4 = u64(ak) & 3ULL;
                for (size_t j = i + 1; j < n; ++j) {
                    const U bk = apow[j];
                    ++lp;
                    // Exactly one of (bk + ak)/2 and (bk - ak)/2 is odd!
                    if (((u64(bk) & 3ULL) == a_m4)) {
                        // bk == ak (mod 4) => bk + ak == 2 (mod 4), bk - ak == 0 (mod 4)
                        if (bk < limit - ak) {
                            U w = (bk + ak) >> 1;
                            if (is_odd_rth(w) && gcd_u64(a, abase[j]) == 1) {
                                tsols[tid].push_back({+1, k, a, abase[j], w});
                            }
                        }
                    } else {
                        // bk == -ak (mod 4) => bk - ak == 2 (mod 4), bk + ak == 0 (mod 4)
                        U w = (bk - ak) >> 1;
                        if (is_odd_rth(w) && gcd_u64(a, abase[j]) == 1) {
                            tsols[tid].push_back({-1, k, a, abase[j], w});
                        }
                    }
                }
            }
            tpairs[tid] = lp;
        };

        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();
        for (unsigned t = 0; t < nthreads; ++t) {
            total_pairs += tpairs[t];
            all_sols.insert(all_sols.end(), tsols[t].begin(), tsols[t].end());
        }
    }

    std::sort(all_sols.begin(), all_sols.end());
    all_sols.erase(std::unique(all_sols.begin(), all_sols.end()), all_sols.end());
    std::cout << "mode=two_yr H=" << H << " |P5_odd|=" << P5_odd.size()
              << " pairs=" << total_pairs << " sols=" << all_sols.size() << '\n';
    for (const auto& s : all_sols) {
        std::cout << "  SOL: " << s.b << "^" << s.k << (s.sign > 0 ? " + " : " - ")
                  << s.a << "^" << s.k << " = 2 * " << to_dec(s.yr) << '\n';
    }
    return all_sols;
}

// ============================================================================
// Mode 2: two_yr_full <H>
// Generalized full-number check (analog of OpenAI exact.cpp) for strict pairs 1 <= U < V < 2^H:
//   U + V = 2 W < 2^H  OR  V - U = 2 W
// with U, V odd 4-full outside 3, W odd 3-full, gcd(U, V) = 1.
// (Excludes the diagonal U = V = 1 giving 1 + 1 = 2 * 1, which corresponds to x = 0.)
// ============================================================================
static void append_full(std::vector<U>& out, unsigned k, unsigned e, U scale, U N) {
    if (e < k) { out.push_back(scale); return; }
    for (U a = 1; ; a += 2) {
        U z = scale;
        bool ok = true;
        for (unsigned j = 0; j < e; ++j) {
            if (z > (N - 1) / a) { ok = false; break; }
            z *= a;
        }
        if (!ok) return;
        append_full(out, k, e - 1, z, N);
    }
}

static std::vector<U> make_odd_full(unsigned k, U N, bool allow_27) {
    std::vector<U> out;
    append_full(out, k, 2 * k - 1, 1, N);
    if (allow_27 && N > 27) append_full(out, k, 2 * k - 1, 27, N);
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

static u64 run_two_yr_full(int H, unsigned nthreads) {
    assert(H >= 6 && H <= 72);
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    const U limit = U(1) << H;
    const U half_lim = U(1) << (H - 1);

    const auto X = make_odd_full(4, limit, true);     // odd 4-full outside 3, < 2^H
    const auto T = make_odd_full(3, half_lim, false); // odd 3-full, < 2^(H-1)
    const U128HashSet T_set(T, 27);                   // 16 MB Bloom filter (fits in L2/RAM)

    std::atomic<size_t> next_i{0};
    struct PrimFull { int sign; U x, y, w; };
    struct TSt {
        u64 pairs = 0, raw_s = 0, raw_d = 0, prim_s = 0, prim_d = 0;
        std::vector<PrimFull> hits;
    };
    std::vector<TSt> tst(nthreads);

    auto worker = [&](unsigned tid) {
        auto& st = tst[tid];
        const size_t n = X.size();
        while (true) {
            size_t i = next_i.fetch_add(1, std::memory_order_relaxed);
            if (i >= n) break;
            const U x = X[i];
            const u64 xm4 = u64(x) & 3ULL;
            for (size_t j = i + 1; j < n; ++j) {
                const U y = X[j];
                ++st.pairs;
                if ((u64(y) & 3ULL) == xm4) {
                    if (y < limit - x) {
                        U w = (x + y) >> 1;
                        if (T_set.contains(w)) {
                            ++st.raw_s;
                            if (gcd_u128(x, y) == 1) {
                                ++st.prim_s;
                                st.hits.push_back({+1, x, y, w});
                            }
                        }
                    }
                } else {
                    U w = (y - x) >> 1;
                    if (T_set.contains(w)) {
                        ++st.raw_d;
                        if (gcd_u128(x, y) == 1) {
                            ++st.prim_d;
                            st.hits.push_back({-1, x, y, w});
                        }
                    }
                }
            }
        }
    };
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    u64 pairs = 0, rs = 0, rd = 0, ps = 0, pd = 0;
    std::vector<PrimFull> all_hits;
    for (const auto& s : tst) {
        pairs += s.pairs; rs += s.raw_s; rd += s.raw_d; ps += s.prim_s; pd += s.prim_d;
        all_hits.insert(all_hits.end(), s.hits.begin(), s.hits.end());
    }
    assert(pairs == u64(X.size()) * (u64(X.size()) - 1) / 2);
    for (const auto& h : all_hits) {
        if (h.sign > 0) {
            std::cout << "  PRIMITIVE SUM: " << to_dec(h.x) << " + " << to_dec(h.y)
                      << " = 2 * " << to_dec(h.w) << '\n';
        } else {
            std::cout << "  PRIMITIVE DIFF: " << to_dec(h.y) << " - " << to_dec(h.x)
                      << " = 2 * " << to_dec(h.w) << '\n';
        }
    }
    std::cout << "mode=two_yr_full H=" << H << " |X|=" << X.size() << " |T|=" << T.size()
              << " pairs=" << pairs << " raw_sum=" << rs << " raw_diff=" << rd
              << " prim_sum=" << ps << " prim_diff=" << pd << '\n';
    return ps + pd;
}

// ============================================================================
// Mode 3: gauss_2iyr <H_alpha> [kmin=5] [threads]
// All primitive x^2 + y^(2r) = z^k (r >= 3, k >= kmin) with |alpha|^k < 2^H_alpha
// (equivalently z^k < 2^(2*H_alpha)), via Gaussian integers Z[i]:
//   u alpha^k - conj(u) conj(alpha)^k = 2 i y^r,  z = N(alpha) = a^2 + b^2 odd >= 5.
// Handles H_alpha up to 120 (i.e. z^k < 2^240) in 128-bit arithmetic!
// ============================================================================
struct SolGauss {
    int k;
    U x, yr, z;
    bool operator<(const SolGauss& o) const {
        return std::tie(k, z, x, yr) < std::tie(o.k, o.z, o.x, o.yr);
    }
    bool operator==(const SolGauss& o) const {
        return std::tie(k, z, x, yr) == std::tie(o.k, o.z, o.x, o.yr);
    }
};

static std::vector<SolGauss> run_gauss_2iyr(int H_alpha, int kmin, unsigned nthreads) {
    assert(H_alpha >= 10 && H_alpha <= 120);
    assert(kmin >= 3);
    // Guard against Z_max >= 2^60 (ensures max_base_2powH hi_bits <= 61 and a_max < 2^30 < 2^32):
    assert(2 * H_alpha <= 60 * kmin);
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    const int H_total = 2 * H_alpha; // z^k < 2^(2 * H_alpha)
    const U lim_alpha = U(1) << H_alpha;

    // Precompute ALL >=5th powers (both odd and even!) strictly below 2^H_alpha
    std::vector<U> P5_all;
    P5_all.push_back(1);
    for (int e = 5; e < H_alpha; ++e) {
        for (u64 y = 2; ; ++y) {
            U p = 0;
            if (!pow_u128_lt(y, e, lim_alpha, p)) break;
            P5_all.push_back(p);
        }
    }
    std::sort(P5_all.begin(), P5_all.end());
    P5_all.erase(std::unique(P5_all.begin(), P5_all.end()), P5_all.end());
    const U128HashSet P5_set(P5_all, 22); // 512 KB Bloom filter (L2 resident!)

    static constexpr u32 C1 = 9u * 7u * 13u;   // 819
    static constexpr u32 C2 = 19u * 31u;       // 589
    static constexpr u32 C3 = 37u * 43u;       // 1591
    const auto cub1 = make_pow_res_table(C1, 3);
    const auto cub2 = make_pow_res_table(C2, 3);
    const auto cub3 = make_pow_res_table(C3, 3);

    static constexpr u32 F1 = 16u * 5u * 13u;  // 1040
    static constexpr u32 F2 = 17u * 29u;       // 493
    const auto frt1 = make_pow_res_table(F1, 4);
    const auto frt2 = make_pow_res_table(F2, 4);

    auto is_rth_ge3 = [&](U w) -> bool {
        if (w == 1) return true;
        if (cub1[w % C1] && cub2[w % C2] && cub3[w % C3] && is_cube_u128(w)) return true;
        if (frt1[w % F1] && frt2[w % F2] && is_fourth_u128(w)) return true;
        return P5_set.contains(w);
    };

    int kmax = kmin;
    while (max_base_2powH(H_total, kmax) >= 5) ++kmax;
    --kmax;

    u64 pts_total = 0;
    std::vector<SolGauss> all_sols;

    for (int k = kmin; k <= kmax; ++k) {
        u64 Z_max = max_base_2powH(H_total, k);
        if (Z_max < 5) break;
        u64 b_max = 0;
        while (2 * (b_max + 1) * (b_max + 1) <= Z_max) ++b_max;

        std::atomic<u64> next_b{1};
        std::vector<std::vector<SolGauss>> tsols(nthreads);
        std::vector<u64> tpts(nthreads, 0);

        auto worker = [&](unsigned tid) {
            u64 lpts = 0;
            while (true) {
                u64 b = next_b.fetch_add(1, std::memory_order_relaxed);
                if (b > b_max) break;
                u64 rem = Z_max - b * b;
                // Exact floor(sqrt(rem))
                u64 lo = b, hi = 1ULL << 32;
                while (lo + 1 < hi) {
                    u64 mid = lo + ((hi - lo) >> 1);
                    if (U(mid) * mid <= rem) lo = mid;
                    else hi = mid;
                }
                u64 a_max = lo;
                for (u64 a = b + 1; a <= a_max; a += 2) {
                    if (gcd_u64(a, b) != 1) continue;
                    ++lpts;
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
                        if (is_rth_ge3(ai) && gcd_u128(ar, ai) == 1) {
                            tsols[tid].push_back({k, ar, ai, U(a) * a + U(b) * b});
                        }
                        if (is_rth_ge3(ar) && gcd_u128(ar, ai) == 1) {
                            tsols[tid].push_back({k, ai, ar, U(a) * a + U(b) * b});
                        }
                    }
                }
            }
            tpts[tid] = lpts;
        };

        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();
        for (unsigned t = 0; t < nthreads; ++t) {
            pts_total += tpts[t];
            all_sols.insert(all_sols.end(), tsols[t].begin(), tsols[t].end());
        }
    }

    std::sort(all_sols.begin(), all_sols.end());
    all_sols.erase(std::unique(all_sols.begin(), all_sols.end()), all_sols.end());
    std::cout << "mode=gauss_2iyr H_alpha=" << H_alpha << " (z^k<2^" << H_total
              << ") kmin=" << kmin << " |P5_all|=" << P5_all.size()
              << " gauss_pts=" << pts_total << " sols=" << all_sols.size() << '\n';
    for (const auto& s : all_sols) {
        std::cout << "  SOL: " << to_dec(s.x) << "^2 + (" << to_dec(s.yr)
                  << ")^2 = " << to_dec(s.z) << "^" << s.k << '\n';
    }
    return all_sols;
}

static void run_selftest() {
    auto s1 = run_two_yr(60, 8);
    assert(s1.empty());
    u64 p = run_two_yr_full(45, 8);
    assert(p == 0);
    // Calibration for gauss_2iyr at kmin=3, H_alpha=22 (z^3 < 2^44):
    // Positive control: must find 1549034^2 + (33^4)^2 = 15613^3 (y^r = 33^4 = 1185921), the only primitive
    // solution of x^2 + y^(2r) = z^3 in this range.
    auto sg = run_gauss_2iyr(22, 3, 8);
    bool found_33_8 = false;
    for (const auto& s : sg) {
        if (s.k == 3 && s.x == 1549034 && s.yr == 1185921 && s.z == 15613) found_33_8 = true;
    }
    assert(found_33_8);
    auto sg5 = run_gauss_2iyr(50, 5, 8);
    assert(sg5.empty());
    std::cout << "[selftest] fc_p2_except_search PASSED (incl. 1549034^2 + 33^8 = 15613^3 calibration!)\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " [selftest | two_yr <H> [threads] | two_yr_full <H> [threads] | gauss_2iyr <H_alpha> [kmin=5] [threads]]\n";
        return 2;
    }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();
    if (mode == "selftest") {
        run_selftest();
    } else if (mode == "two_yr") {
        int H = std::stoi(argv[2]);
        unsigned th = argc >= 4 ? unsigned(std::stoi(argv[3])) : 0;
        run_two_yr(H, th);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "time=" << std::fixed << std::setprecision(3) << sec << "s\n";
    } else if (mode == "two_yr_full") {
        int H = std::stoi(argv[2]);
        unsigned th = argc >= 4 ? unsigned(std::stoi(argv[3])) : 0;
        run_two_yr_full(H, th);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "time=" << std::fixed << std::setprecision(3) << sec << "s\n";
    } else if (mode == "gauss_2iyr") {
        int H_alpha = std::stoi(argv[2]);
        int kmin = argc >= 4 ? std::stoi(argv[3]) : 5;
        unsigned th = argc >= 5 ? unsigned(std::stoi(argv[4])) : 0;
        run_gauss_2iyr(H_alpha, kmin, th);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "time=" << std::fixed << std::setprecision(3) << sec << "s\n";
    } else {
        std::cerr << "Unknown mode\n";
        return 2;
    }
    return 0;
}
