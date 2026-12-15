// Clean-room, strictly exact 128-bit integer enumerator for Fermat-Catalan
// primitive sums A + B = C < 2^H with one square term x^2 and two higher powers.
//
// Zero floating-point arithmetic. Exact integer Newton isqrt + exact multiplication check.
// Multi-threaded via std::thread.
//
// Modes:
//   selftest                               Run boundary & known-solution self-tests
//   p5_p5 <H> [threads]                    All (2, j, k) with j >= 5, k >= 5, max < 2^H
//   p6_p6 <H> [threads]                    All (2, j, k) with j >= 6, k >= 6, max < 2^H
//   p4_p5 <H> [threads]                    All (2, 4, k) with k >= 5, max < 2^H
//   p3_pk <H> <kmin> [kmax] [threads]      All (2, 3, k), kmin <= k <= kmax, max < 2^H (6-prime CRT)
//   p3_pk_deep <H> <kmin> [kmax] [threads] Primitive (2, 3, k), max < 2^H (division-free 9-prime CRT)
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -pthread fc_power_search.cpp -o fc_power_search
// Debug/UBSan:
//   clang++ -std=c++17 -O2 -g -fsanitize=undefined -Wall -Wextra -pthread fc_power_search.cpp -o fc_power_search_ubsan

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

using U = unsigned __int128;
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

// 100% exact integer floor square root & perfect-square test for all z in [0, 2^128 - 1].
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

// Compute floor((limit - 1)^(1/e)) exactly using binary search with overflow-safe multiplication.
static U max_base_for_power(int e, U limit) {
    if (limit <= 1) return 0;
    U target = limit - 1;
    // Upper bound 2^(ceil(bitlen(target)/e))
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

// Generate all distinct b^e < limit with b >= 1 and kmin <= e <= kmax (capped at H-1 for b >= 2).
static std::vector<U> gen_powers(int H, int kmin, int kmax) {
    assert(H >= 2 && H <= 126);
    U limit = U(1) << H;
    std::vector<U> v;
    v.push_back(1); // 1 = 1^e for all e
    int emax = std::min(kmax, H - 1);
    for (int e = kmin; e <= emax; ++e) {
        for (U base = 2; ; ++base) {
            U x = 1;
            bool ok = true;
            for (int j = 0; j < e; ++j) {
                if (x > (limit - 1) / base) { ok = false; break; }
                x *= base;
            }
            if (!ok) break;
            v.push_back(x);
        }
    }
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
    return v;
}

// Format a number as base^exp (largest exponent >= 2) if it's a perfect power, for readable logging.
static std::string describe_power(U x) {
    if (x == 1) return "1";
    int b = bitlen_u128(x);
    for (int e = b; e >= 2; --e) {
        U r = max_base_for_power(e, x + 1);
        U p = 1;
        bool ok = true;
        for (int j = 0; j < e; ++j) {
            if (p > x / r) { ok = false; break; }
            p *= r;
        }
        if (ok && p == x) {
            return to_dec(r) + "^" + std::to_string(e);
        }
    }
    return to_dec(x);
}

struct Hit {
    U a, b, c; // sorted a <= b, a + b = c
    bool operator<(const Hit& o) const {
        return std::tie(c, a, b) < std::tie(o.c, o.a, o.b);
    }
    bool operator==(const Hit& o) const {
        return a == o.a && b == o.b && c == o.c;
    }
};

// Build periodic 2*M QR lookup table: sq[r] = 1 iff (r % M) is a square mod M.
static std::vector<u8> make_qr_table(u32 M) {
    std::vector<u8> sq(2 * M, 0);
    for (u64 t = 0; t < M; ++t) {
        sq[(t * t) % M] = 1;
    }
    for (u32 r = 0; r < M; ++r) sq[M + r] = sq[r];
    return sq;
}

struct PairSearchStats {
    u64 total_pairs_checked = 0;
    u64 q_passed_sum = 0;
    u64 q_passed_diff = 0;
    u64 exact_tests = 0;
    u64 raw_sum_hits = 0;
    u64 raw_diff_hits = 0;
    u64 sum_x_lo = 0, sum_y_lo = 0;
    u64 diff_x_lo = 0, diff_y_lo = 0;
    std::vector<Hit> primitives;
};

static constexpr u32 M1 = 13u * 17u * 19u; // 4199
static constexpr u32 M2 = 23u * 29u * 31u; // 20677
static constexpr u32 M3 = 37u * 41u * 43u; // 65231

struct Bucket {
    std::vector<U> vals;
    std::vector<u16> r1, neg_r1;
    std::vector<u16> r2, neg_r2;
    std::vector<u32> r3, neg_r3;
};

static std::vector<Bucket> build_buckets(const std::vector<U>& S, u32 Q, std::vector<u32>& nonempty) {
    std::vector<Bucket> B(Q);
    for (U x : S) {
        u32 q = u32(x % Q);
        auto& bk = B[q];
        bk.vals.push_back(x);
        u16 x1 = u16(x % M1);
        u16 x2 = u16(x % M2);
        u32 x3 = u32(x % M3);
        bk.r1.push_back(x1);
        bk.neg_r1.push_back(x1 == 0 ? 0 : u16(M1 - x1));
        bk.r2.push_back(x2);
        bk.neg_r2.push_back(x2 == 0 ? 0 : u16(M2 - x2));
        bk.r3.push_back(x3);
        bk.neg_r3.push_back(x3 == 0 ? 0 : (M3 - x3));
    }
    nonempty.clear();
    for (u32 q = 0; q < Q; ++q) {
        if (!B[q].vals.empty()) {
            // S is already sorted ascending, so each bucket is strictly ascending.
            nonempty.push_back(q);
        }
    }
    return B;
}

static PairSearchStats run_pair_search(
    const std::vector<U>& A_vals,
    const std::vector<U>& B_vals,
    bool symmetric,
    U limit,
    unsigned nthreads
) {
    const size_t min_sz = std::min(A_vals.size(), B_vals.size());
    u32 Q = 5040; // 16*9*5*7
    if (min_sz >= 200000) Q = 221760;      // 64*9*5*7*11
    else if (min_sz >= 25000) Q = 55440;   // 16*9*5*7*11

    // Build exact QR list mod Q
    std::vector<u8> is_sq_Q(Q, 0);
    for (u64 t = 0; t < Q; ++t) is_sq_Q[(t * t) % Q] = 1;
    std::vector<u32> qr_Q;
    for (u32 r = 0; r < Q; ++r) {
        if (is_sq_Q[r]) qr_Q.push_back(r);
    }
    // Verify completeness of qr_Q
    {
        u32 cnt = 0;
        for (u32 r = 0; r < Q; ++r) cnt += is_sq_Q[r];
        assert(cnt == qr_Q.size());
    }

    const auto sq1 = make_qr_table(M1);
    const auto sq2 = make_qr_table(M2);
    const auto sq3 = make_qr_table(M3);

    std::vector<u32> neA, neB;
    auto buckA = build_buckets(A_vals, Q, neA);
    std::vector<Bucket> buckB_owned;
    const std::vector<Bucket>* buckB_ptr = &buckA;
    if (!symmetric) {
        buckB_owned = build_buckets(B_vals, Q, neB);
        buckB_ptr = &buckB_owned;
    } else {
        neB = neA;
    }
    const auto& buckB = *buckB_ptr;

    // Sanity check bucket sizes sum to |A| and |B|
    {
        size_t sA = 0, sB = 0;
        for (u32 a : neA) sA += buckA[a].vals.size();
        for (u32 b : neB) sB += buckB[b].vals.size();
        assert(sA == A_vals.size());
        assert(sB == B_vals.size());
    }

    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::atomic<size_t> next_idx{0};
    std::vector<PairSearchStats> tstats(nthreads);

    // Phase 1: Sums (A + B = sq < limit) AND Diffs (A - B = sq > 0)
    // If !symmetric, we also run Diffs (B - A = sq > 0) in Phase 2.
    auto worker_phase1 = [&](unsigned tid) {
        auto& st = tstats[tid];
        const u8* sq1p = sq1.data();
        const u8* sq2p = sq2.data();
        const u8* sq3p = sq3.data();

        while (true) {
            size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
            if (idx >= neA.size()) break;
            u32 a = neA[idx];
            const Bucket& BA = buckA[a];
            const size_t nA = BA.vals.size();
            const U* av = BA.vals.data();
            const u16* ar1 = BA.r1.data();
            const u16* ar2 = BA.r2.data();
            const u32* ar3 = BA.r3.data();

            // 1A. Sums: a + b == r (mod Q) => b = (r - a) mod Q
            for (u32 r : qr_Q) {
                u32 b = (r >= a) ? (r - a) : (r + Q - a);
                if (symmetric && b < a) continue;
                const Bucket& BB = buckB[b];
                const size_t nB = BB.vals.size();
                if (nB == 0) continue;

                const U* bv = BB.vals.data();
                const u16* br1 = BB.r1.data();
                const u16* br2 = BB.r2.data();
                const u32* br3 = BB.r3.data();

                // Since av and bv are ascending, as i increases, max j with av[i] + bv[j] < limit decreases.
                size_t j_end = nB;
                for (size_t i = 0; i < nA; ++i) {
                    const U x = av[i];
                    const U rem = limit - x; // need bv[j] < rem
                    while (j_end > 0 && bv[j_end - 1] >= rem) --j_end;
                    size_t j_start = (symmetric && a == b) ? i : 0;
                    if (j_start >= j_end) {
                        if (j_end == 0) break;
                        continue;
                    }
                    st.q_passed_sum += (j_end - j_start);
                    const u8* row1 = sq1p + ar1[i];
                    const u16 xr2 = ar2[i];
                    const u32 xr3 = ar3[i];
                    for (size_t j = j_start; j < j_end; ++j) {
                        if (__builtin_expect(row1[br1[j]], 0)) {
                            if (sq2p[xr2 + br2[j]] && sq3p[xr3 + br3[j]]) {
                                U z = x + bv[j];
                                ++st.exact_tests;
                                if (is_square_u128(z)) {
                                    ++st.raw_sum_hits;
                                    st.sum_x_lo += u64(x);
                                    st.sum_y_lo += u64(bv[j]);
                                    if (gcd_u128(x, bv[j]) == 1) {
                                        U lo = x < bv[j] ? x : bv[j];
                                        U hi = x < bv[j] ? bv[j] : x;
                                        st.primitives.push_back({lo, hi, z});
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 1B. Diffs A - B = sq > 0: a - b == r (mod Q) => b = (a - r) mod Q
            for (u32 r : qr_Q) {
                u32 b = (a >= r) ? (a - r) : (a + Q - r);
                const Bucket& BB = buckB[b];
                const size_t nB = BB.vals.size();
                if (nB == 0) continue;

                const U* bv = BB.vals.data();
                const u16* bnr1 = BB.neg_r1.data();
                const u16* bnr2 = BB.neg_r2.data();
                const u32* bnr3 = BB.neg_r3.data();

                // Need bv[j] < av[i]. As i increases, j_end increases monotonically.
                size_t j_end = 0;
                for (size_t i = 0; i < nA; ++i) {
                    const U x = av[i];
                    while (j_end < nB && bv[j_end] < x) ++j_end;
                    if (j_end == 0) continue;
                    st.q_passed_diff += j_end;
                    const u8* row1 = sq1p + ar1[i];
                    const u16 xr2 = ar2[i];
                    const u32 xr3 = ar3[i];
                    for (size_t j = 0; j < j_end; ++j) {
                        if (__builtin_expect(row1[bnr1[j]], 0)) {
                            if (sq2p[xr2 + bnr2[j]] && sq3p[xr3 + bnr3[j]]) {
                                U z = x - bv[j];
                                ++st.exact_tests;
                                if (is_square_u128(z)) {
                                    ++st.raw_diff_hits;
                                    st.diff_x_lo += u64(x);
                                    st.diff_y_lo += u64(bv[j]);
                                    if (gcd_u128(x, bv[j]) == 1) {
                                        U lo = bv[j] < z ? bv[j] : z;
                                        U hi = bv[j] < z ? z : bv[j];
                                        st.primitives.push_back({lo, hi, x});
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    };

    {
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker_phase1, t);
        for (auto& th : pool) th.join();
    }

    // Phase 2 (only if !symmetric): Diffs B - A = sq > 0
    if (!symmetric) {
        next_idx.store(0, std::memory_order_relaxed);
        auto worker_phase2 = [&](unsigned tid) {
            auto& st = tstats[tid];
            const u8* sq1p = sq1.data();
            const u8* sq2p = sq2.data();
            const u8* sq3p = sq3.data();

            while (true) {
                size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
                if (idx >= neB.size()) break;
                u32 b = neB[idx];
                const Bucket& BB = buckB[b];
                const size_t nB = BB.vals.size();
                const U* bv = BB.vals.data();
                const u16* br1 = BB.r1.data();
                const u16* br2 = BB.r2.data();
                const u32* br3 = BB.r3.data();

                for (u32 r : qr_Q) {
                    u32 a = (b >= r) ? (b - r) : (b + Q - r);
                    const Bucket& BA = buckA[a];
                    const size_t nA = BA.vals.size();
                    if (nA == 0) continue;

                    const U* av = BA.vals.data();
                    const u16* anr1 = BA.neg_r1.data();
                    const u16* anr2 = BA.neg_r2.data();
                    const u32* anr3 = BA.neg_r3.data();

                    size_t j_end = 0;
                    for (size_t i = 0; i < nB; ++i) {
                        const U y = bv[i];
                        while (j_end < nA && av[j_end] < y) ++j_end;
                        if (j_end == 0) continue;
                        st.q_passed_diff += j_end;
                        const u8* row1 = sq1p + br1[i];
                        const u16 yr2 = br2[i];
                        const u32 yr3 = br3[i];
                        for (size_t j = 0; j < j_end; ++j) {
                            if (__builtin_expect(row1[anr1[j]], 0)) {
                                if (sq2p[yr2 + anr2[j]] && sq3p[yr3 + anr3[j]]) {
                                    U z = y - av[j];
                                    ++st.exact_tests;
                                    if (is_square_u128(z)) {
                                        ++st.raw_diff_hits;
                                        st.diff_x_lo += u64(y);
                                        st.diff_y_lo += u64(av[j]);
                                        if (gcd_u128(y, av[j]) == 1) {
                                            U lo = av[j] < z ? av[j] : z;
                                            U hi = av[j] < z ? z : av[j];
                                            st.primitives.push_back({lo, hi, y});
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        };
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker_phase2, t);
        for (auto& th : pool) th.join();
    }

    PairSearchStats res;
    res.total_pairs_checked = symmetric
        ? u64(A_vals.size()) * (u64(A_vals.size()) + 1) / 2
        : u64(A_vals.size()) * u64(B_vals.size());
    for (const auto& s : tstats) {
        res.q_passed_sum += s.q_passed_sum;
        res.q_passed_diff += s.q_passed_diff;
        res.exact_tests += s.exact_tests;
        res.raw_sum_hits += s.raw_sum_hits;
        res.raw_diff_hits += s.raw_diff_hits;
        res.sum_x_lo += s.sum_x_lo;
        res.sum_y_lo += s.sum_y_lo;
        res.diff_x_lo += s.diff_x_lo;
        res.diff_y_lo += s.diff_y_lo;
        res.primitives.insert(res.primitives.end(), s.primitives.begin(), s.primitives.end());
    }
    std::sort(res.primitives.begin(), res.primitives.end());
    res.primitives.erase(std::unique(res.primitives.begin(), res.primitives.end()), res.primitives.end());
    return res;
}


// ============================================================================
// Zero-RAM CRT Mordell-curve siever for (2, 3, k): x^2 = y^3 + v, y^3 - v, v - y^3
// with max(x^2, y^3, v) < 2^H, for v in P_{[kmin, kmax]}(H).
// ============================================================================
static u64 mod_inv(u64 a, u64 m) {
    // Extended Euclidean algorithm
    int64_t t = 0, newt = 1;
    int64_t r = int64_t(m), newr = int64_t(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    assert(r == 1);
    if (t < 0) t += int64_t(m);
    return u64(t);
}

struct MordellStats {
    u64 num_v = 0;
    u64 max_y = 0;
    u64 effective_pairs = 0;
    u64 crt_steps = 0;
    u64 exact_tests = 0;
    u64 raw_hits = 0;
    std::vector<Hit> primitives;
};

static MordellStats run_mordell_p3_pk(int H, int kmin, int kmax, unsigned nthreads) {
    assert(H >= 4 && H <= 126);
    const U limit = U(1) << H;
    const auto V = gen_powers(H, kmin, kmax);
    const u64 Y_max = u64(max_base_for_power(3, limit));

    // CRT modulus Q_M = 16 * 9 * 5 * 7 * 11 * 13 = 720,720
    static constexpr std::array<u32, 6> P_CRT = {16, 9, 5, 7, 11, 13};
    static constexpr u32 Q_M = 16u * 9u * 5u * 7u * 11u * 13u; // 720720
    std::array<u32, 6> E_CRT;
    for (int i = 0; i < 6; ++i) {
        u32 p = P_CRT[i];
        u32 M_other = Q_M / p;
        u32 inv = u32(mod_inv(M_other % p, p));
        E_CRT[i] = u32((u64(M_other) * inv) % Q_M);
        assert((u64(E_CRT[i]) % p) == 1);
        for (int j = 0; j < 6; ++j) if (j != i) assert((E_CRT[i] % P_CRT[j]) == 0);
    }

    // Precompute QR tables for each CRT prime power
    std::array<std::vector<u8>, 6> qr_p;
    for (int i = 0; i < 6; ++i) qr_p[i] = make_qr_table(P_CRT[i]);

    // L1-cached secondary moduli coprime to Q_M:
    static constexpr u32 S1 = 17u * 19u * 23u; // 7429 (7.4 KB!)
    static constexpr u32 S2 = 29u * 31u;       // 899  (0.9 KB!)
    static constexpr u32 S3 = 37u * 41u;       // 1517 (1.5 KB!)
    const auto sq_S1 = make_qr_table(S1);
    const auto sq_S2 = make_qr_table(S2);
    const auto sq_S3 = make_qr_table(S3);

    // Precompute r^3 mod S1, S2, S3
    std::vector<u16> cube_S1(S1), cube_S2(S2), cube_S3(S3);
    for (u32 r = 0; r < S1; ++r) cube_S1[r] = u16((u64(r) * r % S1) * r % S1);
    for (u32 r = 0; r < S2; ++r) cube_S2[r] = u16((u64(r) * r % S2) * r % S2);
    for (u32 r = 0; r < S3; ++r) cube_S3[r] = u16((u64(r) * r % S3) * r % S3);

    const u32 step1 = Q_M % S1;
    const u32 step2 = Q_M % S2;

    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::atomic<size_t> next_v{0};
    std::vector<MordellStats> tstats(nthreads);

    auto worker = [&](unsigned tid) {
        auto& st = tstats[tid];
        std::vector<u8> ok1(S1), ok2(S2), ok3(S3);
        std::vector<u32> res_list;
        res_list.reserve(25000);

        // Solve x^2 = sigma * y^3 + c for y in [y_lo, y_hi], where sigma in {+1, -1}
        // and we test exactness on (sigma == +1 ? y^3 + c : v - y^3) with c signed.
        // Mode 0: y^3 + v = x^2, y in [1, max_y_sum]
        // Mode 1: y^3 - v = x^2, y in [min_y_diff1, Y_max]
        // Mode 2: v - y^3 = x^2, y in [1, max_y_diff2]
        auto scan_curve = [&](U v, int mode, u64 y_lo, u64 y_hi) {
            if (y_lo > y_hi) return;
            const int sign_y3 = (mode == 2) ? -1 : +1;
            const int sign_v  = (mode == 1) ? -1 : +1;

            // Build valid residues y mod P_CRT[i]
            std::array<std::vector<u32>, 6> valid_p;
            for (int i = 0; i < 6; ++i) {
                u32 p = P_CRT[i];
                u32 vp = u32(v % p);
                u32 cp = (sign_v == +1) ? vp : (vp == 0 ? 0 : p - vp);
                for (u32 y = 0; y < p; ++y) {
                    u32 y3 = u32((u64(y) * y * y) % p);
                    u32 lhs = (sign_y3 == +1) ? (y3 + cp) : (p - y3 + cp);
                    if (qr_p[i][lhs % p]) valid_p[i].push_back(y);
                }
                if (valid_p[i].empty()) return; // Local obstruction! Zero solutions!
            }

            // Build per-curve L1 filter tables ok1, ok2, ok3
            auto fill_ok = [&](std::vector<u8>& ok, const std::vector<u16>& cb, const std::vector<u8>& sq, u32 S) {
                u32 vs = u32(v % S);
                u32 cs = (sign_v == +1) ? vs : (vs == 0 ? 0 : S - vs);
                if (sign_y3 == +1) {
                    for (u32 r = 0; r < S; ++r) ok[r] = sq[cb[r] + cs];
                } else {
                    for (u32 r = 0; r < S; ++r) ok[r] = sq[S - cb[r] + cs];
                }
            };
            fill_ok(ok1, cube_S1, sq_S1, S1);
            fill_ok(ok2, cube_S2, sq_S2, S2);
            fill_ok(ok3, cube_S3, sq_S3, S3);

            // Generate all valid residues r mod Q_M via nested CRT sums
            res_list.clear();
            for (u32 y0 : valid_p[0]) {
                u32 s0 = u32((u64(y0) * E_CRT[0]) % Q_M);
                for (u32 y1 : valid_p[1]) {
                    u32 s1 = s0 + u32((u64(y1) * E_CRT[1]) % Q_M);
                    if (s1 >= Q_M) s1 -= Q_M;
                    for (u32 y2 : valid_p[2]) {
                        u32 s2 = s1 + u32((u64(y2) * E_CRT[2]) % Q_M);
                        if (s2 >= Q_M) s2 -= Q_M;
                        for (u32 y3 : valid_p[3]) {
                            u32 s3 = s2 + u32((u64(y3) * E_CRT[3]) % Q_M);
                            if (s3 >= Q_M) s3 -= Q_M;
                            for (u32 y4 : valid_p[4]) {
                                u32 s4 = s3 + u32((u64(y4) * E_CRT[4]) % Q_M);
                                if (s4 >= Q_M) s4 -= Q_M;
                                for (u32 y5 : valid_p[5]) {
                                    u32 s5 = s4 + u32((u64(y5) * E_CRT[5]) % Q_M);
                                    if (s5 >= Q_M) s5 -= Q_M;
                                    res_list.push_back(s5);
                                }
                            }
                        }
                    }
                }
            }

            const u8* ok1p = ok1.data();
            const u8* ok2p = ok2.data();
            const u8* ok3p = ok3.data();

            for (u32 r : res_list) {
                // First y >= y_lo with y == r (mod Q_M)
                u64 y;
                if (r >= y_lo) {
                    y = r;
                } else {
                    u64 diff = y_lo - r;
                    u64 k = (diff + Q_M - 1) / Q_M;
                    y = r + k * Q_M;
                }
                if (y > y_hi) continue;
                u32 r1 = u32(y % S1);
                u32 r2 = u32(y % S2);
                u64 steps = (y_hi - y) / Q_M + 1;
                st.crt_steps += steps;

                for (; y <= y_hi; y += Q_M) {
                    if (__builtin_expect(ok1p[r1], 0)) {
                        if (ok2p[r2] && ok3p[y % S3]) {
                            U y3 = U(y) * U(y) * U(y);
                            U x2 = (mode == 0) ? (y3 + v) : ((mode == 1) ? (y3 - v) : (v - y3));
                            ++st.exact_tests;
                            if (is_square_u128(x2)) {
                                ++st.raw_hits;
                                if (gcd_u128(y3, v) == 1) {
                                    if (mode == 0) {
                                        U lo = y3 < v ? y3 : v;
                                        U hi = y3 < v ? v : y3;
                                        st.primitives.push_back({lo, hi, x2});
                                    } else if (mode == 1) {
                                        U lo = v < x2 ? v : x2;
                                        U hi = v < x2 ? x2 : v;
                                        st.primitives.push_back({lo, hi, y3});
                                    } else {
                                        U lo = y3 < x2 ? y3 : x2;
                                        U hi = y3 < x2 ? x2 : y3;
                                        st.primitives.push_back({lo, hi, v});
                                    }
                                }
                            }
                        }
                    }
                    r1 += step1; if (r1 >= S1) r1 -= S1;
                    r2 += step2; if (r2 >= S2) r2 -= S2;
                }
            }
        };

        while (true) {
            size_t idx = next_v.fetch_add(1, std::memory_order_relaxed);
            if (idx >= V.size()) break;
            U v = V[idx];

            // Mode 0: y^3 + v < limit => y^3 < limit - v
            u64 y_sum_max = u64(max_base_for_power(3, limit - v));
            st.effective_pairs += y_sum_max;
            scan_curve(v, 0, 1, y_sum_max);

            // Mode 1: y^3 > v => y >= floor(v^(1/3)) + 1
            u64 y_le = u64(max_base_for_power(3, v + 1)); // largest y with y^3 <= v
            if (y_le + 1 <= Y_max) {
                st.effective_pairs += (Y_max - y_le);
                scan_curve(v, 1, y_le + 1, Y_max);
            }

            // Mode 2: y^3 < v => y <= floor((v-1)^(1/3))
            if (v > 1) {
                u64 y_lt = u64(max_base_for_power(3, v)); // largest y with y^3 < v
                if (y_lt >= 1) {
                    st.effective_pairs += y_lt;
                    scan_curve(v, 2, 1, y_lt);
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    MordellStats res;
    res.num_v = V.size();
    res.max_y = Y_max;
    for (const auto& s : tstats) {
        res.effective_pairs += s.effective_pairs;
        res.crt_steps += s.crt_steps;
        res.exact_tests += s.exact_tests;
        res.raw_hits += s.raw_hits;
        res.primitives.insert(res.primitives.end(), s.primitives.begin(), s.primitives.end());
    }
    std::sort(res.primitives.begin(), res.primitives.end());
    res.primitives.erase(std::unique(res.primitives.begin(), res.primitives.end()), res.primitives.end());
    return res;
}

// ============================================================================
// Division-free 9-prime CRT Mordell-curve siever for primitive (2, 3, k), H <= 125
// Q9 = 32 * 27 * 5 * 7 * 11 * 13 * 17 * 19 * 23 = 32,125,373,280
// Eliminates ~99.88% of y via CRT + coprimality pruning before touching y,
// with L1-resident S1 = 29*31*37 = 33,263 tracked incrementally (zero divisions!).
// ============================================================================
static MordellStats run_mordell_p3_pk_deep(int H, int kmin, int kmax, unsigned nthreads, bool force_q9 = false) {
    assert(H >= 4 && H <= 125);
    const U limit = U(1) << H;
    const auto V = gen_powers(H, kmin, kmax);
    const u64 Y_max = u64(max_base_for_power(3, limit));

    static constexpr std::array<u32, 9> P_CRT = {32, 27, 5, 7, 11, 13, 17, 19, 23};
    static constexpr std::array<u32, 9> BASE_P = {2, 3, 5, 7, 11, 13, 17, 19, 23};
    static constexpr u64 Q9 = 32ULL * 27ULL * 5ULL * 7ULL * 11ULL * 13ULL * 17ULL * 19ULL * 23ULL; // 32,125,373,280
    static_assert(Q9 == 32125373280ULL);

    std::array<u64, 9> E_CRT;
    for (int i = 0; i < 9; ++i) {
        u64 p = P_CRT[i];
        u64 M_other = Q9 / p;
        u64 inv = mod_inv(M_other % p, p);
        E_CRT[i] = u64((U(M_other) * inv) % Q9);
        assert((E_CRT[i] % p) == 1);
        for (int j = 0; j < 9; ++j) if (j != i) assert((E_CRT[i] % P_CRT[j]) == 0);
    }

    std::array<std::vector<u8>, 9> qr_p;
    for (int i = 0; i < 9; ++i) qr_p[i] = make_qr_table(P_CRT[i]);

    // L1-cached secondary moduli coprime to Q9:
    static constexpr u32 S1 = 29u * 31u * 37u; // 33,263 bytes (fits in L1d!)
    static constexpr u32 S2 = 41u * 43u;       // 1,763 bytes
    static constexpr u32 S3 = 47u * 53u;       // 2,491 bytes
    const auto sq_S1 = make_qr_table(S1);
    const auto sq_S2 = make_qr_table(S2);
    const auto sq_S3 = make_qr_table(S3);

    std::vector<u16> cube_S1(S1), cube_S2(S2), cube_S3(S3);
    for (u32 r = 0; r < S1; ++r) cube_S1[r] = u16((u64(r) * r % S1) * r % S1);
    for (u32 r = 0; r < S2; ++r) cube_S2[r] = u16((u64(r) * r % S2) * r % S2);
    for (u32 r = 0; r < S3; ++r) cube_S3[r] = u16((u64(r) * r % S3) * r % S3);

    const u32 step1 = u32(Q9 % S1);
    const u32 neg_step1 = (step1 == 0) ? 0 : (S1 - step1);

    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());

    // Parallelize across (v_idx, mode, y0_idx) tasks for smooth load balancing even when |V| is small!
    struct Task {
        U v;
        int mode;
        u64 y_lo, y_hi;
    };
    std::vector<Task> tasks;
    for (U v : V) {
        u64 y_sum_max = u64(max_base_for_power(3, limit - v));
        if (y_sum_max >= 1) tasks.push_back({v, 0, 1, y_sum_max});
        u64 y_le = u64(max_base_for_power(3, v + 1));
        if (y_le + 1 <= Y_max) tasks.push_back({v, 1, y_le + 1, Y_max});
        if (v > 1) {
            u64 y_lt = u64(max_base_for_power(3, v));
            if (y_lt >= 1) tasks.push_back({v, 2, 1, y_lt});
        }
    }

    // Dynamic task-level scheduling; tasks sorted by (y_hi - y_lo) descending so the longest start first.
    std::sort(tasks.begin(), tasks.end(), [](const Task& a, const Task& b) {
        return (a.y_hi - a.y_lo) > (b.y_hi - b.y_lo);
    });

    std::atomic<size_t> next_task{0};
    std::vector<MordellStats> tstats(nthreads);

    auto worker = [&](unsigned tid) {
        auto& st = tstats[tid];
        std::vector<u8> ok1(S1), ok2(S2), ok3(S3);

        while (true) {
            size_t ti = next_task.fetch_add(1, std::memory_order_relaxed);
            if (ti >= tasks.size()) break;
            const auto& tk = tasks[ti];
            const U v = tk.v;
            const int mode = tk.mode;
            const u64 y_lo = tk.y_lo;
            const u64 y_hi = tk.y_hi;
            st.effective_pairs += (y_hi - y_lo + 1);

            const int sign_y3 = (mode == 2) ? -1 : +1;
            const int sign_v  = (mode == 1) ? -1 : +1;

            // Fast exact fallback for short intervals (y_hi - y_lo < 2e9) unless force_q9 is set:
            // use 5-prime CRT Q5 = 32*27*5*7*11 = 332,640 (< 20,000 leaves, microseconds!).
            if (!force_q9 && (y_hi - y_lo) < 2000000000ULL) {
                static constexpr u64 Q5 = 32ULL * 27ULL * 5ULL * 7ULL * 11ULL; // 332640
                std::array<u64, 5> E5;
                for (int i = 0; i < 5; ++i) {
                    u64 p = P_CRT[i];
                    u64 mo = Q5 / p;
                    E5[i] = (mo * mod_inv(mo % p, p)) % Q5;
                }
                std::array<std::vector<u64>, 5> aq5;
                bool emp5 = false;
                for (int i = 0; i < 5; ++i) {
                    u32 p = P_CRT[i], bp = BASE_P[i];
                    bool vdiv = ((v % bp) == 0);
                    u32 vp = u32(v % p);
                    u32 cp = (sign_v == +1) ? vp : (vp == 0 ? 0 : p - vp);
                    for (u32 y = 0; y < p; ++y) {
                        if (vdiv && (y % bp) == 0) continue;
                        u32 y3 = u32((u64(y) * y * y) % p);
                        u32 lhs = (sign_y3 == +1) ? (y3 + cp) : (p - y3 + cp);
                        if (qr_p[i][lhs % p]) aq5[i].push_back((u64(y) * E5[i]) % Q5);
                    }
                    if (aq5[i].empty()) { emp5 = true; break; }
                }
                if (emp5) continue;
                auto fill_ok5 = [&](std::vector<u8>& ok, const std::vector<u16>& cb, const std::vector<u8>& sq, u32 S) {
                    u32 vs = u32(v % S);
                    u32 cs = (sign_v == +1) ? vs : (vs == 0 ? 0 : S - vs);
                    if (sign_y3 == +1) { for (u32 r = 0; r < S; ++r) ok[r] = sq[cb[r] + cs]; }
                    else { for (u32 r = 0; r < S; ++r) ok[r] = sq[S - cb[r] + cs]; }
                };
                fill_ok5(ok1, cube_S1, sq_S1, S1);
                fill_ok5(ok2, cube_S2, sq_S2, S2);
                fill_ok5(ok3, cube_S3, sq_S3, S3);
                u32 st1_5 = u32(Q5 % S1);
                for (u64 a0 : aq5[0])
                for (u64 a1 : aq5[1]) {
                    u64 s1 = a0 + a1; if (s1 >= Q5) s1 -= Q5;
                    for (u64 a2 : aq5[2]) {
                        u64 s2 = s1 + a2; if (s2 >= Q5) s2 -= Q5;
                        for (u64 a3 : aq5[3]) {
                            u64 s3 = s2 + a3; if (s3 >= Q5) s3 -= Q5;
                            for (u64 a4 : aq5[4]) {
                                u64 r = s3 + a4; if (r >= Q5) r -= Q5;
                                u64 y = (r >= y_lo) ? r : (r + ((y_lo - r + Q5 - 1) / Q5) * Q5);
                                if (y > y_hi) continue;
                                u32 ry = u32(y % S1);
                                for (; y <= y_hi; y += Q5) {
                                    ++st.crt_steps;
                                    if (__builtin_expect(ok1[ry], 0) && ok2[y % S2] && ok3[y % S3]) {
                                        U y3 = U(y) * U(y) * U(y);
                                        U x2 = (mode == 0) ? (y3 + v) : ((mode == 1) ? (y3 - v) : (v - y3));
                                        ++st.exact_tests;
                                        if (is_square_u128(x2)) {
                                            ++st.raw_hits;
                                            if (gcd_u128(y3, v) == 1) {
                                                if (mode == 0) st.primitives.push_back({std::min(y3, v), std::max(y3, v), x2});
                                                else if (mode == 1) st.primitives.push_back({std::min(v, x2), std::max(v, x2), y3});
                                                else st.primitives.push_back({std::min(y3, x2), std::max(y3, x2), v});
                                            }
                                        }
                                    }
                                    ry += st1_5; if (ry >= S1) ry -= S1;
                                }
                            }
                        }
                    }
                }
                continue;
            }

            // Build valid residues y mod P_CRT[i] (with exact coprimality pruning!)
            std::array<std::vector<u64>, 9> addQ;
            std::array<std::vector<u32>, 9> addS1;
            bool empty = false;
            for (int i = 0; i < 9; ++i) {
                u32 p = P_CRT[i];
                u32 bp = BASE_P[i];
                bool v_div_bp = ((v % bp) == 0);
                u32 vp = u32(v % p);
                u32 cp = (sign_v == +1) ? vp : (vp == 0 ? 0 : p - vp);
                for (u32 y = 0; y < p; ++y) {
                    if (v_div_bp && (y % bp) == 0) continue; // gcd(y, v) >= bp > 1 -> imprimitive!
                    u32 y3 = u32((u64(y) * y * y) % p);
                    u32 lhs = (sign_y3 == +1) ? (y3 + cp) : (p - y3 + cp);
                    if (qr_p[i][lhs % p]) {
                        u64 aq = u64((U(y) * E_CRT[i]) % Q9);
                        addQ[i].push_back(aq);
                        addS1[i].push_back(u32(aq % S1));
                    }
                }
                if (addQ[i].empty()) { empty = true; break; }
            }
            if (empty) continue;

            auto fill_ok = [&](std::vector<u8>& ok, const std::vector<u16>& cb, const std::vector<u8>& sq, u32 S) {
                u32 vs = u32(v % S);
                u32 cs = (sign_v == +1) ? vs : (vs == 0 ? 0 : S - vs);
                if (sign_y3 == +1) {
                    for (u32 r = 0; r < S; ++r) ok[r] = sq[cb[r] + cs];
                } else {
                    for (u32 r = 0; r < S; ++r) ok[r] = sq[S - cb[r] + cs];
                }
            };
            fill_ok(ok1, cube_S1, sq_S1, S1);
            fill_ok(ok2, cube_S2, sq_S2, S2);
            fill_ok(ok3, cube_S3, sq_S3, S3);

            const u8* ok1p = ok1.data();
            const u8* ok2p = ok2.data();
            const u8* ok3p = ok3.data();

            // Helper: add (aq, as1) to (s, r1) modulo Q9 while maintaining r1 == s % S1 exactly!
            auto add_mod = [&](u64 s, u32 r1, u64 aq, u32 as1, u64& s_out, u32& r1_out) {
                u64 ns = s + aq;
                u32 nr = r1 + as1;
                if (ns >= Q9) {
                    ns -= Q9;
                    nr += neg_step1;
                }
                if (nr >= S1) nr -= S1;
                if (nr >= S1) nr -= S1;
                s_out = ns;
                r1_out = nr;
            };

            const size_t n0 = addQ[0].size(), n1 = addQ[1].size(), n2 = addQ[2].size();
            const size_t n3 = addQ[3].size(), n4 = addQ[4].size(), n5 = addQ[5].size();
            const size_t n6 = addQ[6].size(), n7 = addQ[7].size(), n8 = addQ[8].size();
            const u64* q8p = addQ[8].data();
            const u32* s8p = addS1[8].data();

            u64 local_steps = 0, local_exact = 0, local_hits = 0;

            for (size_t i0 = 0; i0 < n0; ++i0) {
                u64 s0 = addQ[0][i0]; u32 r0 = addS1[0][i0];
                for (size_t i1 = 0; i1 < n1; ++i1) {
                    u64 s1; u32 r1; add_mod(s0, r0, addQ[1][i1], addS1[1][i1], s1, r1);
                    for (size_t i2 = 0; i2 < n2; ++i2) {
                        u64 s2; u32 r2; add_mod(s1, r1, addQ[2][i2], addS1[2][i2], s2, r2);
                        for (size_t i3 = 0; i3 < n3; ++i3) {
                            u64 s3; u32 r3; add_mod(s2, r2, addQ[3][i3], addS1[3][i3], s3, r3);
                            for (size_t i4 = 0; i4 < n4; ++i4) {
                                u64 s4; u32 r4; add_mod(s3, r3, addQ[4][i4], addS1[4][i4], s4, r4);
                                for (size_t i5 = 0; i5 < n5; ++i5) {
                                    u64 s5; u32 r5; add_mod(s4, r4, addQ[5][i5], addS1[5][i5], s5, r5);
                                    for (size_t i6 = 0; i6 < n6; ++i6) {
                                        u64 s6; u32 r6; add_mod(s5, r5, addQ[6][i6], addS1[6][i6], s6, r6);
                                        for (size_t i7 = 0; i7 < n7; ++i7) {
                                            u64 s7; u32 r7; add_mod(s6, r6, addQ[7][i7], addS1[7][i7], s7, r7);
                                            for (size_t i8 = 0; i8 < n8; ++i8) {
                                                u64 y = s7 + q8p[i8];
                                                u32 ry = r7 + s8p[i8];
                                                if (y >= Q9) { y -= Q9; ry += neg_step1; }
                                                if (ry >= S1) ry -= S1;
                                                if (ry >= S1) ry -= S1;

                                                // Advance y into [y_lo, y_hi] (at most ~5 iterations for H <= 112!)
                                                while (y < y_lo) {
                                                    y += Q9;
                                                    ry += step1;
                                                    if (ry >= S1) ry -= S1;
                                                }
                                                for (; y <= y_hi; y += Q9) {
                                                    ++local_steps;
                                                    if (__builtin_expect(ok1p[ry], 0)) {
                                                        if (ok2p[y % S2] && ok3p[y % S3]) {
                                                            U y3 = U(y) * U(y) * U(y);
                                                            U x2 = (mode == 0) ? (y3 + v) : ((mode == 1) ? (y3 - v) : (v - y3));
                                                            ++local_exact;
                                                            if (is_square_u128(x2)) {
                                                                ++local_hits;
                                                                if (gcd_u128(y3, v) == 1) {
                                                                    if (mode == 0) {
                                                                        U lo = y3 < v ? y3 : v;
                                                                        U hi = y3 < v ? v : y3;
                                                                        st.primitives.push_back({lo, hi, x2});
                                                                    } else if (mode == 1) {
                                                                        U lo = v < x2 ? v : x2;
                                                                        U hi = v < x2 ? x2 : v;
                                                                        st.primitives.push_back({lo, hi, y3});
                                                                    } else {
                                                                        U lo = y3 < x2 ? y3 : x2;
                                                                        U hi = y3 < x2 ? x2 : y3;
                                                                        st.primitives.push_back({lo, hi, v});
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                    ry += step1;
                                                    if (ry >= S1) ry -= S1;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            st.crt_steps += local_steps;
            st.exact_tests += local_exact;
            st.raw_hits += local_hits;
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    MordellStats res;
    res.num_v = V.size();
    res.max_y = Y_max;
    for (const auto& s : tstats) {
        res.effective_pairs += s.effective_pairs;
        res.crt_steps += s.crt_steps;
        res.exact_tests += s.exact_tests;
        res.raw_hits += s.raw_hits;
        res.primitives.insert(res.primitives.end(), s.primitives.begin(), s.primitives.end());
    }
    std::sort(res.primitives.begin(), res.primitives.end());
    res.primitives.erase(std::unique(res.primitives.begin(), res.primitives.end()), res.primitives.end());
    return res;
}

static void print_hits(const std::vector<Hit>& hits) {
    std::cout << "primitive_unique=" << hits.size() << '\n';
    for (const auto& h : hits) {
        assert(h.a + h.b == h.c);
        assert(gcd_u128(h.a, h.b) == 1);
        std::cout << "  HIT: " << to_dec(h.a) << " + " << to_dec(h.b) << " = " << to_dec(h.c)
                  << "   [" << describe_power(h.a) << " + " << describe_power(h.b)
                  << " = " << describe_power(h.c) << "]\n";
    }
}

static void run_selftest() {
    // 1. Test is_square_u128 on edge cases including near 2^64 and 2^128
    std::vector<U> roots = {
        0, 1, 2, 3, 4, 7, 122, 65535, 65536, 65537,
        (U(1) << 32) - 1, U(1) << 32, (U(1) << 32) + 1,
        (U(1) << 63) - 1, U(1) << 63, (U(1) << 63) + 1,
        (U(1) << 64) - 2, (U(1) << 64) - 1
    };
    for (U r : roots) {
        U sq = r * r;
        U out = 0;
        assert(is_square_u128(sq, &out) && out == r);
        if (sq > 1) assert(!is_square_u128(sq - 1));
        if (r >= 1 && sq < ~U(0)) assert(!is_square_u128(sq + 1));
    }
    std::cout << "[selftest] is_square_u128 boundary tests PASSED\n";

    // 2. Test p4_p5 at H = 20: MUST find 2^5 + 7^2 = 3^4 (32+49=81) and 3^5 + 11^4 = 122^2 (243+14641=14884)
    {
        auto A = gen_powers(20, 4, 4);
        auto B = gen_powers(20, 5, 19);
        auto st = run_pair_search(A, B, false, U(1) << 20, 4);
        assert(st.primitives.size() == 2);
        assert(st.primitives[0] == (Hit{32, 49, 81}));
        assert(st.primitives[1] == (Hit{243, 14641, 14884}));
        std::cout << "[selftest] p4_p5 H=20 calibration PASSED (found 32+49=81 and 243+14641=14884)\n";
    }

    // 3. Test p5_p5 at H = 40: MUST find 0 primitive hits
    {
        auto S = gen_powers(40, 5, 39);
        auto st = run_pair_search(S, S, true, U(1) << 40, 4);
        assert(st.primitives.empty());
        std::cout << "[selftest] p5_p5 H=40 PASSED (0 primitive hits)\n";
    }

    // 4. Test mordell_p3_pk at H = 50, k >= 7: MUST find ALL 8 known (2,3,k>=7) Fermat-Catalan solutions!
    {
        auto st = run_mordell_p3_pk(50, 7, 49, 8);
        std::cout << "[selftest] mordell_p3_pk H=50 k>=7:\n";
        print_hits(st.primitives);
        // Expected 8 solutions (exact tuples sorted by (c, a, b)):
        const std::vector<Hit> expected = {
            {1, 8, 9},                                                    // 1^k + 2^3 = 3^2
            {169, 343, 512},                                              // 13^2 + 7^3 = 2^9
            {128, 4913, 5041},                                            // 2^7 + 17^3 = 71^2
            {1406408618241ULL, 2399506333156ULL, 3805914951397ULL},       // 33^8 + 1549034^2 = 15613^3
            {2827145944ULL, 4899400744681ULL, 4902227890625ULL},          // 1414^3 + 2213459^2 = 65^7
            {794537372728ULL, 234466010672089ULL, 235260548044817ULL},    // 9262^3 + 15312283^2 = 113^7
            {410338673ULL, 443688652450511ULL, 443689062789184ULL},       // 17^7 + 76271^3 = 21063928^2
            {11688200277601ULL, 890888060733048ULL, 902576261010649ULL}   // 43^8 + 96222^3 = 30042907^2
        };
        assert(st.primitives == expected);
        std::cout << "[selftest] mordell_p3_pk H=50 k>=7 calibration PASSED (all 8 exact known tuples verified!)\n";

        // 5. Verify p3_pk_deep (both Q5 short-interval path on H=50 k>=7 AND forced Q9 path on k in [8,9]!)
        auto st_deep = run_mordell_p3_pk_deep(50, 7, 49, 8, false);
        assert(st_deep.primitives == expected);
        const std::vector<Hit> exp_89 = {
            {1, 8, 9},
            {169, 343, 512},
            {1406408618241ULL, 2399506333156ULL, 3805914951397ULL},
            {11688200277601ULL, 890888060733048ULL, 902576261010649ULL}
        };
        auto st_q9 = run_mordell_p3_pk_deep(50, 8, 9, 8, true);
        assert(st_q9.primitives == exp_89);
        std::cout << "[selftest] mordell_p3_pk_deep (Q5 + forced Q9) calibration PASSED!\n";
    }
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " selftest\n"
                  << "  " << argv[0] << " p5_p5 <H> [threads]\n"
                  << "  " << argv[0] << " p6_p6 <H> [threads]\n"
                  << "  " << argv[0] << " p4_p5 <H> [threads]\n"
                  << "  " << argv[0] << " p3_pk <H> <kmin> [kmax] [threads]\n"
                  << "  " << argv[0] << " p3_pk_deep <H> <kmin> [kmax] [threads]\n";
        return 2;
    }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();

    if (mode == "selftest") {
        run_selftest();
        return 0;
    } else if (mode == "p5_p5" || mode == "p6_p6") {
        int kmin = (mode == "p5_p5") ? 5 : 6;
        int H = std::stoi(argv[2]);
        unsigned threads = argc >= 4 ? unsigned(std::stoi(argv[3])) : 0;
        auto S = gen_powers(H, kmin, H - 1);
        auto st = run_pair_search(S, S, true, U(1) << H, threads);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=" << mode << " H=" << H << " |S|=" << S.size()
                  << " pairs=" << st.total_pairs_checked
                  << " q_sum=" << st.q_passed_sum << " q_diff=" << st.q_passed_diff
                  << " exact=" << st.exact_tests
                  << " raw_sum=" << st.raw_sum_hits << " raw_diff=" << st.raw_diff_hits
                  << " chk_sum=(" << st.sum_x_lo << "," << st.sum_y_lo << ")"
                  << " chk_diff=(" << st.diff_x_lo << "," << st.diff_y_lo << ")"
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        print_hits(st.primitives);
    } else if (mode == "p4_p5") {
        int H = std::stoi(argv[2]);
        unsigned threads = argc >= 4 ? unsigned(std::stoi(argv[3])) : 0;
        auto A = gen_powers(H, 4, 4);
        auto B = gen_powers(H, 5, H - 1);
        auto st = run_pair_search(A, B, false, U(1) << H, threads);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=p4_p5 H=" << H << " |P4|=" << A.size() << " |P>=5|=" << B.size()
                  << " pairs=" << st.total_pairs_checked
                  << " q_sum=" << st.q_passed_sum << " q_diff=" << st.q_passed_diff
                  << " exact=" << st.exact_tests
                  << " raw_sum=" << st.raw_sum_hits << " raw_diff=" << st.raw_diff_hits
                  << " chk_sum=(" << st.sum_x_lo << "," << st.sum_y_lo << ")"
                  << " chk_diff=(" << st.diff_x_lo << "," << st.diff_y_lo << ")"
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        print_hits(st.primitives);
    } else if (mode == "p3_pk" || mode == "p3_pk_deep") {
        int H = std::stoi(argv[2]);
        int kmin = std::stoi(argv[3]);
        int kmax = argc >= 5 ? std::stoi(argv[4]) : (H - 1);
        unsigned threads = argc >= 6 ? unsigned(std::stoi(argv[5])) : 0;
        auto st = (mode == "p3_pk")
            ? run_mordell_p3_pk(H, kmin, kmax, threads)
            : run_mordell_p3_pk_deep(H, kmin, kmax, threads);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=" << mode << " H=" << H << " k=[" << kmin << "," << kmax << "]"
                  << " |V|=" << st.num_v << " Y_max=" << st.max_y
                  << " eff_pairs=" << st.effective_pairs
                  << " crt_steps=" << st.crt_steps
                  << " exact=" << st.exact_tests
                  << " raw_hits=" << st.raw_hits
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        print_hits(st.primitives);
    } else {
        std::cerr << "Unknown mode: " << mode << '\n';
        return 2;
    }
    return 0;
}
