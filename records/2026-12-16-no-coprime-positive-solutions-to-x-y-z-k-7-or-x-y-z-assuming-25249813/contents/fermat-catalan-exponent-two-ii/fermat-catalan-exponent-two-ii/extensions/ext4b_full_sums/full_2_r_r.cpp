// Clean-room, strictly exact 128-bit enumerator for ALL primitive sums A + B = C < 2^H
// (all 3 orientations) with one 2-full (powerful) integer and two r-full integers (r >= 3).
//
// Algorithm: Exact Dual-(a^2, b^3) Decomposition + Montgomery DFS Collision Detection.
// Every 2-full integer z < limit has a unique representation z = a^2 * b^3 (b >= 1 squarefree).
// Choosing integer thresholds (A0, B0) with A0^2 * B0^3 >= limit (verified in exact 256-bit):
//   - Pass 1 (small squarefree 1 <= b <= B_small): bucketed QR square test on (x +/- y) / b^3
//   - Pass 2 (small 1 <= a <= A_small): bucketed CR cube test on (x +/- y) / a^2
//   - Pass 3 (large squarefree B_small < b <= B0): Montgomery DFS mod b^3 + exact chain hash
//   - Pass 4 (large A_small < a <= A0): Montgomery DFS mod a^2 + exact chain hash
//
// Zero floating-point arithmetic. Zero false negatives (k-way collisions chained exactly).
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread full_2_r_r.cpp -o full_2_r_r
//   clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread full_2_r_r.cpp -o full_2_r_r_ubsan

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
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

static inline U gcd_u128(U a, U b) {
    while (b) { U r = a % b; a = b; b = r; }
    return a;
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

// Fast 64-bit QR filter before exact isqrt
static constexpr u64 QR64 =
    (1ULL<<0)|(1ULL<<1)|(1ULL<<4)|(1ULL<<9)|(1ULL<<16)|(1ULL<<17)|
    (1ULL<<25)|(1ULL<<33)|(1ULL<<36)|(1ULL<<41)|(1ULL<<49)|(1ULL<<57);
static constexpr u64 QR13 =
    (1ULL<<0)|(1ULL<<1)|(1ULL<<3)|(1ULL<<4)|(1ULL<<9)|(1ULL<<10)|(1ULL<<12);

static inline bool fast_is_square(U z) {
    if (!((QR64 >> (u64(z) & 63)) & 1ULL)) return false;
    u64 m63 = u64(z % 63);
    u64 m9 = m63 % 9;
    if (m9 != 0 && m9 != 1 && m9 != 4 && m9 != 7) return false;
    u64 m7 = m63 % 7;
    if (m7 != 0 && m7 != 1 && m7 != 2 && m7 != 4) return false;
    u64 m65 = u64(z % 65);
    u64 m5 = m65 % 5;
    if (m5 != 0 && m5 != 1 && m5 != 4) return false;
    if (!((QR13 >> (m65 % 13)) & 1ULL)) return false;
    return is_square_u128(z);
}

static inline bool fast_is_cube(U z) {
    u64 m9 = u64(z % 9);
    if (m9 != 0 && m9 != 1 && m9 != 8) return false;
    u64 m7 = u64(z % 7);
    if (m7 != 0 && m7 != 1 && m7 != 6) return false;
    u64 m13 = u64(z % 13);
    if (m13 != 0 && m13 != 1 && m13 != 5 && m13 != 8 && m13 != 12) return false;
    u64 m19 = u64(z % 19);
    if (m19 != 0 && m19 != 1 && m19 != 7 && m19 != 8 && m19 != 11 && m19 != 12 && m19 != 18) return false;
    return is_cube_u128(z);
}

static std::vector<u8> make_pow_table(u32 M, int K) {
    std::vector<u8> t(2 * M, 0);
    for (u64 x = 0; x < M; ++x) {
        u64 p = 1;
        for (int j = 0; j < K; ++j) p = (p * x) % M;
        t[p] = 1;
    }
    for (u32 i = 0; i < M; ++i) t[M + i] = t[i];
    return t;
}

// Verify A0^2 * B0^3 >= limit in exact 256-bit arithmetic
static bool verify_cover_256(u64 A0, u64 B0, U limit) {
    // Compute A0^2 * B0^3 as 4 x u64 limbs
    U a2 = U(A0) * A0;
    U b2 = U(B0) * B0;
    // Multiply 128-bit by 64-bit helper
    std::array<u64, 4> prod = {u64(a2), u64(a2 >> 64), 0, 0};
    auto mul64 = [&](u64 f) {
        U carry = 0;
        for (int i = 0; i < 4; ++i) {
            U v = U(prod[i]) * f + carry;
            prod[i] = u64(v);
            carry = v >> 64;
        }
        assert(carry == 0);
    };
    mul64(B0);
    mul64(B0);
    mul64(B0);
    (void)b2;
    if (prod[2] || prod[3]) return true;
    U lo128 = (U(prod[1]) << 64) | prod[0];
    return lo128 >= limit;
}

// Exact prime sieve + Mobius/squarefree sieve
static std::vector<u32> sieve_primes(u32 N) {
    std::vector<u8> is_p(N + 1, 1);
    is_p[0] = 0;
    if (N >= 1) is_p[1] = 0;
    for (u64 i = 2; i * i <= N; ++i) {
        if (is_p[i]) {
            for (u64 j = i * i; j <= N; j += i) is_p[j] = 0;
        }
    }
    std::vector<u32> ps;
    for (u32 i = 2; i <= N; ++i) if (is_p[i]) ps.push_back(i);
    return ps;
}

static std::vector<u8> sieve_squarefree(u32 N) {
    std::vector<u8> sf(N + 1, 1);
    sf[0] = 0;
    for (u64 p = 2; p * p <= N; ++p) {
        u64 p2 = p * p;
        for (u64 j = p2; j <= N; j += p2) sf[j] = 0;
    }
    return sf;
}

// Exact prime-power DFS tree for F_r(limit) (every r-full integer < limit generated UNIQUELY).
// Nodes are stored in DFS preorder: node 0 is value 1.
// Each node i > 0 has parent par[i] < i, prime index pidx[i], and is either:
//   kind == 0: val[i] = val[par[i]] * p^r (first entry of prime p)
//   kind == 1: val[i] = val[par[i]] * p   (incrementing exponent of same prime p)
//   subtree_end[i]: exclusive end index of subtree rooted at i (allows O(1) skipping when p | m!).
struct FullSet {
    int r;
    U limit;
    std::vector<u32> primes;
    std::vector<U> prime_r;
    std::vector<U> vals;       // DFS order (unsorted, exact unique)
    std::vector<U> sorted_vals;
    std::vector<u32> par;
    std::vector<u32> pidx;     // index in primes
    std::vector<u8>  is_pow_r; // 1 => multiply by p^r; 0 => multiply by p
    std::vector<u32> sub_end;  // exclusive end of subtree in DFS preorder
};

static FullSet build_rfull(int r, U limit) {
    assert(r >= 2 && limit >= 2);
    // Exact max prime p with p^r < limit
    u64 lo = 1, hi = 1ULL << ((bitlen_u128(limit - 1) + r - 1) / r + 1);
    while (lo + 1 < hi) {
        u64 mid = lo + ((hi - lo) >> 1);
        U p = 1;
        bool ok = true;
        for (int j = 0; j < r; ++j) {
            if (p > (limit - 1) / mid) { ok = false; break; }
            p *= mid;
        }
        if (ok) lo = mid; else hi = mid;
    }
    FullSet fs;
    fs.r = r;
    fs.limit = limit;
    fs.primes = sieve_primes(u32(lo));
    fs.prime_r.resize(fs.primes.size());
    for (size_t i = 0; i < fs.primes.size(); ++i) {
        U p = 1;
        for (int j = 0; j < r; ++j) p *= fs.primes[i];
        fs.prime_r[i] = p;
    }

    // Reserve roughly
    fs.vals.push_back(1);
    fs.par.push_back(0);
    fs.pidx.push_back(0);
    fs.is_pow_r.push_back(0);
    fs.sub_end.push_back(0);

    // Recursive DFS building preorder tree with subtree_end for O(1) pruning of p | m!
    const size_t np = fs.primes.size();
    auto dfs = [&](auto& self, size_t start_pi, u32 parent_node, U cur) -> void {
        for (size_t pi = start_pi; pi < np; ++pi) {
            U pr = fs.prime_r[pi];
            if (cur > (limit - 1) / pr) break;
            u32 p = fs.primes[pi];
            U val = cur * pr;
            // Create node for val = cur * p^r
            u32 node = u32(fs.vals.size());
            fs.vals.push_back(val);
            fs.par.push_back(parent_node);
            fs.pidx.push_back(u32(pi));
            fs.is_pow_r.push_back(1);
            fs.sub_end.push_back(0);

            // Children with larger primes on val
            self(self, pi + 1, node, val);

            // Chain higher powers p^(r+1), p^(r+2), ... as children of previous power node
            u32 prev_node = node;
            while (val <= (limit - 1) / p) {
                val *= p;
                u32 cnode = u32(fs.vals.size());
                fs.vals.push_back(val);
                fs.par.push_back(prev_node);
                fs.pidx.push_back(u32(pi));
                fs.is_pow_r.push_back(0);
                fs.sub_end.push_back(0);
                self(self, pi + 1, cnode, val);
                fs.sub_end[cnode] = u32(fs.vals.size());
                prev_node = cnode;
            }
            fs.sub_end[node] = u32(fs.vals.size());
        }
    };
    dfs(dfs, 0, 0, 1);
    fs.sub_end[0] = u32(fs.vals.size());

    fs.sorted_vals = fs.vals;
    std::sort(fs.sorted_vals.begin(), fs.sorted_vals.end());
    // Verify uniqueness!
    assert(std::adjacent_find(fs.sorted_vals.begin(), fs.sorted_vals.end()) == fs.sorted_vals.end());
    return fs;
}

struct Hit {
    U a, b, c; // sorted a <= b, a + b = c, gcd(a, b) = 1
    bool operator<(const Hit& o) const {
        return std::tie(c, a, b) < std::tie(o.c, o.a, o.b);
    }
    bool operator==(const Hit& o) const {
        return a == o.a && b == o.b && c == o.c;
    }
};

// ============================================================================
// Pass 1 & Pass 2: Small moduli (b <= B_small for square, a <= A_small for cube)
// Uses exact bucketing by modulus m (and for m=1, QR/CR modulus Q) + L1 filters!
// ============================================================================
static std::vector<Hit> run_small_square_pass(
    const std::vector<U>& S, U limit, const std::vector<u32>& b_list, unsigned nthreads
) {
    static constexpr u32 M1 = 13u * 17u * 19u; // 4199
    static constexpr u32 M2 = 23u * 29u * 31u; // 20677
    const auto sq1 = make_pow_table(M1, 2);
    const auto sq2 = make_pow_table(M2, 2);

    std::vector<Hit> all_hits;
    const size_t nS = S.size();

    // Special fast path for b = 1 (squares): QR bucketing mod Q = 55440 or 221760
    for (u32 b : b_list) {
        if (b == 1) {
            u32 Q = (nS >= 200000) ? 221760u : ((nS >= 25000) ? 55440u : 5040u);
            std::vector<u8> is_sq_Q(Q, 0);
            for (u64 t = 0; t < Q; ++t) is_sq_Q[(t * t) % Q] = 1;
            std::vector<u32> qr_Q;
            for (u32 r = 0; r < Q; ++r) if (is_sq_Q[r]) qr_Q.push_back(r);

            struct Bk { std::vector<U> v; std::vector<u16> r1, nr1, r2, nr2; };
            std::vector<Bk> B(Q);
            for (U x : S) {
                auto& bk = B[u32(x % Q)];
                bk.v.push_back(x);
                u16 x1 = u16(x % M1), x2 = u16(x % M2);
                bk.r1.push_back(x1); bk.nr1.push_back(x1 ? u16(M1 - x1) : 0);
                bk.r2.push_back(x2); bk.nr2.push_back(x2 ? u16(M2 - x2) : 0);
            }
            std::vector<u32> ne;
            for (u32 q = 0; q < Q; ++q) if (!B[q].v.empty()) ne.push_back(q);

            std::atomic<size_t> next_i{0};
            std::vector<std::vector<Hit>> thits(nthreads);
            auto worker = [&](unsigned tid) {
                const u8 *p1 = sq1.data(), *p2 = sq2.data();
                while (true) {
                    size_t idx = next_i.fetch_add(1, std::memory_order_relaxed);
                    if (idx >= ne.size()) break;
                    u32 a = ne[idx];
                    const auto& BA = B[a];
                    const size_t nA = BA.v.size();
                    // Sums a + bb == r (mod Q), bb >= a
                    for (u32 r : qr_Q) {
                        u32 bb = (r >= a) ? (r - a) : (r + Q - a);
                        if (bb < a || B[bb].v.empty()) continue;
                        const auto& BB = B[bb];
                        const size_t nB = BB.v.size();
                        size_t j_end = nB;
                        for (size_t i = 0; i < nA; ++i) {
                            U x = BA.v[i], rem = limit - x;
                            while (j_end > 0 && BB.v[j_end - 1] >= rem) --j_end;
                            size_t js = (a == bb) ? i : 0;
                            if (js >= j_end) { if (j_end == 0) break; continue; }
                            const u8* row1 = p1 + BA.r1[i];
                            const u16 xr2 = BA.r2[i];
                            const u16* br1 = BB.r1.data();
                            for (size_t j = js; j < j_end; ++j) {
                                if (__builtin_expect(row1[br1[j]], 0) && p2[xr2 + BB.r2[j]]) {
                                    U z = x + BB.v[j];
                                    if (fast_is_square(z) && gcd_u128(x, BB.v[j]) == 1) {
                                        thits[tid].push_back({std::min(x, BB.v[j]), std::max(x, BB.v[j]), z});
                                    }
                                }
                            }
                        }
                    }
                    // Diffs x - y = sq > 0: a - bb == r (mod Q)
                    for (u32 r : qr_Q) {
                        u32 bb = (a >= r) ? (a - r) : (a + Q - r);
                        if (B[bb].v.empty()) continue;
                        const auto& BB = B[bb];
                        const size_t nB = BB.v.size();
                        size_t j_end = 0;
                        for (size_t i = 0; i < nA; ++i) {
                            U x = BA.v[i];
                            while (j_end < nB && BB.v[j_end] < x) ++j_end;
                            if (j_end == 0) continue;
                            const u8* row1 = p1 + BA.r1[i];
                            const u16 xr2 = BA.r2[i];
                            const u16* bnr1 = BB.nr1.data();
                            for (size_t j = 0; j < j_end; ++j) {
                                if (__builtin_expect(row1[bnr1[j]], 0) && p2[xr2 + BB.nr2[j]]) {
                                    U z = x - BB.v[j];
                                    if (fast_is_square(z) && gcd_u128(x, BB.v[j]) == 1) {
                                        thits[tid].push_back({std::min(BB.v[j], z), std::max(BB.v[j], z), x});
                                    }
                                }
                            }
                        }
                    }
                }
            };
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
            for (auto& th : pool) th.join();
            for (auto& v : thits) all_hits.insert(all_hits.end(), v.begin(), v.end());
            continue;
        }

        // b >= 2: bucket S (filtered to gcd(x, b) == 1!) by x % (b^3 * mult)
        // For tiny b (e.g. b <= 15), also incorporate extra QR modulus so pairs drop by ~20x!
        const u64 b3 = u64(b) * b * b;
        // Bucket by b3 directly (for b=2: 8 -> pair with Q_extra; actually for b<=15, use m = b3 * Q_extra!)
        // Even simpler: bucket by b3, and inside each bucket pair (r, -r) or (r, r) check fast_is_square((x+/-y)/b3)
        // Wait: for b=2 (b3=8), 1/8 of pairs is 8B (for F_7) or 225B (for F_6) -> MUST use QR modulus for b <= 15!
        // Multiply b3 by coprime QR factor Q_ex so b3 * Q_ex >= 5000!
        u32 Q_ex = 1;
        if (b3 < 10000) {
            static constexpr std::array<u32, 6> qs = {16, 9, 5, 7, 11, 13};
            static constexpr std::array<u32, 6> bp = {2, 3, 5, 7, 11, 13};
            for (int k = 0; k < 6; ++k) {
                if (b % bp[k] != 0 && b3 * Q_ex * qs[k] <= 1000000ULL) Q_ex *= qs[k];
            }
        }
        // Note: (x +/- y) == b3 * sq (mod b3 * Q_ex)  <=>  x +/- y == 0 (mod b3) AND ((x +/- y) % Q_ex) in b3 * QR(Q_ex)!
        std::vector<u8> is_ok_Qex(Q_ex, 0);
        for (u64 t = 0; t < Q_ex; ++t) is_ok_Qex[(b3 % Q_ex * ((t * t) % Q_ex)) % Q_ex] = 1;
        std::vector<u32> ok_Qex;
        for (u32 r = 0; r < Q_ex; ++r) if (is_ok_Qex[r]) ok_Qex.push_back(r);

        // Bucket by (r_b3, r_qex) -> flat bucket id = r_b3 * Q_ex + r_qex?
        // Only if b3 * Q_ex <= 2,000,000! Since b <= B_small <= 80, b3 <= 512,000, and when b3 >= 10000 Q_ex = 1!
        const u64 B_tot = b3 * Q_ex;
        assert(B_tot <= 2000000ULL);
        std::vector<std::vector<U>> buckets(B_tot);
        for (U x : S) {
            if (gcd_u128(x, b) != 1) continue; // Primitive requirement: gcd(x, b) = 1
            u64 rb = u64(x % b3);
            u64 rq = (Q_ex == 1) ? 0 : u64(x % Q_ex);
            buckets[rb * Q_ex + rq].push_back(x);
        }

        // Parallelize over rb in [1, b3 - 1] (rb = 0 empty since gcd(x, b) = 1!)
        std::atomic<u64> next_rb{1};
        std::vector<std::vector<Hit>> thits(nthreads);
        auto worker = [&](unsigned tid) {
            while (true) {
                u64 rb = next_rb.fetch_add(1, std::memory_order_relaxed);
                if (rb >= b3) break;
                u64 rb_neg = b3 - rb;

                for (u32 rq1 = 0; rq1 < Q_ex; ++rq1) {
                    const auto& A = buckets[rb * Q_ex + rq1];
                    if (A.empty()) continue;

                    // 1. Sums x + y == 0 (mod b3) => y in rb_neg; avoid double counting via rb <= rb_neg
                    if (rb <= rb_neg) {
                        for (u32 targ : ok_Qex) {
                            u32 rq2 = (targ >= rq1) ? (targ - rq1) : (targ + Q_ex - rq1);
                            if (rb == rb_neg && rq2 < rq1) continue;
                            const auto& BB = buckets[rb_neg * Q_ex + rq2];
                            if (BB.empty()) continue;
                            size_t j_end = BB.size();
                            for (size_t i = 0; i < A.size(); ++i) {
                                U x = A[i], rem = limit - x;
                                while (j_end > 0 && BB[j_end - 1] >= rem) --j_end;
                                size_t js = (rb == rb_neg && rq1 == rq2) ? i : 0;
                                for (size_t j = js; j < j_end; ++j) {
                                    U s = x + BB[j];
                                    if (fast_is_square(s / b3) && gcd_u128(x, BB[j]) == 1) {
                                        thits[tid].push_back({std::min(x, BB[j]), std::max(x, BB[j]), s});
                                    }
                                }
                            }
                        }
                    }

                    // 2. Diffs x - y == 0 (mod b3), x > y => y in same rb!
                    for (u32 targ : ok_Qex) {
                        u32 rq2 = (rq1 >= targ) ? (rq1 - targ) : (rq1 + Q_ex - targ);
                        const auto& BB = buckets[rb * Q_ex + rq2];
                        if (BB.empty()) continue;
                        size_t j_end = 0;
                        for (size_t i = 0; i < A.size(); ++i) {
                            U x = A[i];
                            while (j_end < BB.size() && BB[j_end] < x) ++j_end;
                            for (size_t j = 0; j < j_end; ++j) {
                                U d = x - BB[j];
                                if (fast_is_square(d / b3) && gcd_u128(x, BB[j]) == 1) {
                                    thits[tid].push_back({std::min(BB[j], d), std::max(BB[j], d), x});
                                }
                            }
                        }
                    }
                }
            }
        };
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();
        for (auto& v : thits) all_hits.insert(all_hits.end(), v.begin(), v.end());
    }
    return all_hits;
}

static std::vector<Hit> run_small_cube_pass(
    const std::vector<U>& S, U limit, u32 A_small, unsigned nthreads
) {
    static constexpr u32 C1 = 9u * 7u * 13u; // 819
    static constexpr u32 C2 = 19u * 31u;     // 589
    const auto cr1 = make_pow_table(C1, 3);
    const auto cr2 = make_pow_table(C2, 3);

    std::vector<Hit> all_hits;
    for (u32 a = 1; a <= A_small; ++a) {
        const u64 a2 = u64(a) * a;
        u32 Q_ex = 1;
        if (a2 < 10000) {
            static constexpr std::array<u32, 4> qs = {9, 7, 13, 19};
            static constexpr std::array<u32, 4> bp = {3, 7, 13, 19};
            for (int k = 0; k < 4; ++k) {
                if (a % bp[k] != 0 && a2 * Q_ex * qs[k] <= 1000000ULL) Q_ex *= qs[k];
            }
        }
        std::vector<u8> is_ok(Q_ex, 0);
        for (u64 t = 0; t < Q_ex; ++t) is_ok[((a2 % Q_ex) * (((t * t) % Q_ex) * t % Q_ex)) % Q_ex] = 1;
        std::vector<u32> ok_Qex;
        for (u32 r = 0; r < Q_ex; ++r) if (is_ok[r]) ok_Qex.push_back(r);

        const u64 B_tot = a2 * Q_ex;
        assert(B_tot <= 2000000ULL);
        std::vector<std::vector<U>> buckets(B_tot);
        for (U x : S) {
            if (a > 1 && gcd_u128(x, a) != 1) continue;
            u64 ra = u64(x % a2);
            u64 rq = (Q_ex == 1) ? 0 : u64(x % Q_ex);
            buckets[ra * Q_ex + rq].push_back(x);
        }

        // For a = 1: ra = 0 only; for a > 1: ra in [1, a2 - 1]
        u64 ra_start = (a == 1) ? 0 : 1;
        std::atomic<u64> next_ra{ra_start};
        std::vector<std::vector<Hit>> thits(nthreads);

        if (a == 1) {
            // Parallelize over rq1 directly when a == 1 (Q_ex = 15561!)
            std::atomic<u32> next_rq{0};
            auto worker1 = [&](unsigned tid) {
                const u8 *p1 = cr1.data(), *p2 = cr2.data();
                while (true) {
                    u32 rq1 = next_rq.fetch_add(1, std::memory_order_relaxed);
                    if (rq1 >= Q_ex) break;
                    const auto& A = buckets[rq1];
                    if (A.empty()) continue;
                    // Sums
                    for (u32 targ : ok_Qex) {
                        u32 rq2 = (targ >= rq1) ? (targ - rq1) : (targ + Q_ex - rq1);
                        if (rq2 < rq1) continue;
                        const auto& BB = buckets[rq2];
                        if (BB.empty()) continue;
                        size_t j_end = BB.size();
                        for (size_t i = 0; i < A.size(); ++i) {
                            U x = A[i], rem = limit - x;
                            while (j_end > 0 && BB[j_end - 1] >= rem) --j_end;
                            size_t js = (rq1 == rq2) ? i : 0;
                            for (size_t j = js; j < j_end; ++j) {
                                U s = x + BB[j];
                                if (p1[s % C1] && p2[s % C2] && fast_is_cube(s) && gcd_u128(x, BB[j]) == 1) {
                                    thits[tid].push_back({std::min(x, BB[j]), std::max(x, BB[j]), s});
                                }
                            }
                        }
                    }
                    // Diffs x - y > 0
                    for (u32 targ : ok_Qex) {
                        u32 rq2 = (rq1 >= targ) ? (rq1 - targ) : (rq1 + Q_ex - targ);
                        const auto& BB = buckets[rq2];
                        if (BB.empty()) continue;
                        size_t j_end = 0;
                        for (size_t i = 0; i < A.size(); ++i) {
                            U x = A[i];
                            while (j_end < BB.size() && BB[j_end] < x) ++j_end;
                            for (size_t j = 0; j < j_end; ++j) {
                                U d = x - BB[j];
                                if (p1[d % C1] && p2[d % C2] && fast_is_cube(d) && gcd_u128(x, BB[j]) == 1) {
                                    thits[tid].push_back({std::min(BB[j], d), std::max(BB[j], d), x});
                                }
                            }
                        }
                    }
                }
            };
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker1, t);
            for (auto& th : pool) th.join();
            for (auto& v : thits) all_hits.insert(all_hits.end(), v.begin(), v.end());
            continue;
        }

        auto worker = [&](unsigned tid) {
            while (true) {
                u64 ra = next_ra.fetch_add(1, std::memory_order_relaxed);
                if (ra >= a2) break;
                u64 ra_neg = a2 - ra;
                for (u32 rq1 = 0; rq1 < Q_ex; ++rq1) {
                    const auto& A = buckets[ra * Q_ex + rq1];
                    if (A.empty()) continue;
                    if (ra <= ra_neg) {
                        for (u32 targ : ok_Qex) {
                            u32 rq2 = (targ >= rq1) ? (targ - rq1) : (targ + Q_ex - rq1);
                            if (ra == ra_neg && rq2 < rq1) continue;
                            const auto& BB = buckets[ra_neg * Q_ex + rq2];
                            if (BB.empty()) continue;
                            size_t j_end = BB.size();
                            for (size_t i = 0; i < A.size(); ++i) {
                                U x = A[i], rem = limit - x;
                                while (j_end > 0 && BB[j_end - 1] >= rem) --j_end;
                                size_t js = (ra == ra_neg && rq1 == rq2) ? i : 0;
                                for (size_t j = js; j < j_end; ++j) {
                                    U s = x + BB[j];
                                    if (fast_is_cube(s / a2) && gcd_u128(x, BB[j]) == 1) {
                                        thits[tid].push_back({std::min(x, BB[j]), std::max(x, BB[j]), s});
                                    }
                                }
                            }
                        }
                    }
                    for (u32 targ : ok_Qex) {
                        u32 rq2 = (rq1 >= targ) ? (rq1 - targ) : (rq1 + Q_ex - targ);
                        const auto& BB = buckets[ra * Q_ex + rq2];
                        if (BB.empty()) continue;
                        size_t j_end = 0;
                        for (size_t i = 0; i < A.size(); ++i) {
                            U x = A[i];
                            while (j_end < BB.size() && BB[j_end] < x) ++j_end;
                            for (size_t j = 0; j < j_end; ++j) {
                                U d = x - BB[j];
                                if (fast_is_cube(d / a2) && gcd_u128(x, BB[j]) == 1) {
                                    thits[tid].push_back({std::min(BB[j], d), std::max(BB[j], d), x});
                                }
                            }
                        }
                    }
                }
            }
        };
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();
        for (auto& v : thits) all_hits.insert(all_hits.end(), v.begin(), v.end());
    }
    return all_hits;
}

// ============================================================================
// Pass 3 & Pass 4: Exact 64-bit Montgomery DFS Collision Detector!
// For each large modulus m = b^3 (square test) or m = a^2 (cube test), m < 2^62:
//   Write m = 2^e * m_odd (m_odd odd).
//   In DFS preorder over F_r(limit), skip entire subtrees of primes p | m (since p | gcd(x,y) => imprimitive!).
//   Maintain Montgomery residue r_odd (3 instructions/node!) and r_2 = x & mask2.
//   Fold canonically into a unique 64-bit key invariant under negation mod m, and detect EVERY
//   collision (including k-way!) in a generation-stamped open-addressing hash table (ZERO memset!).
// ============================================================================
static inline u64 mont_inv64(u64 m) {
    // Returns -m^{-1} mod 2^64 for odd m
    u64 inv = m; // m * m == 1 (mod 8)
    for (int i = 0; i < 5; ++i) inv *= 2ULL - m * inv;
    return ~inv + 1ULL;
}

static inline u64 mont_mul(u64 a, u64 b, u64 m, u64 inv_m) {
    U t = U(a) * b;
    u64 q = u64(t) * inv_m;
    u64 res = u64((t + U(q) * m) >> 64);
    if (res >= m) res -= m;
    return res;
}

struct LargePassStats {
    u64 moduli_checked = 0;
    u64 nodes_visited = 0;
    u64 collisions_checked = 0;
    std::vector<Hit> hits;
};

static LargePassStats run_large_mod_pass(
    const FullSet& fs,
    const std::vector<u64>& moduli,
    bool test_square, // true => test (z/m) is square; false => test (z/m) is cube
    unsigned nthreads
) {
    const size_t N = fs.vals.size();
    const size_t NP = fs.primes.size();
    const U limit = fs.limit;

    // 7-bit register-blocked Bloom filter sized to ~8x N bits (capped to 2^18 words = 2 MB/thread)
    // Guarantees 0 false negatives; triggers exact verification pass on <2% of moduli (or any real collision).
    size_t BF_WORDS = 1024;
    while (BF_WORDS * 64 < N * 64 && BF_WORDS < (1u << 18)) BF_WORDS <<= 1;
    const size_t BF_MASK = BF_WORDS - 1;
    const int BF_SHIFT = 64 - __builtin_ctzll(BF_WORDS);

    // Exact open-addressing fallback table size (only allocated & touched when Bloom filter triggers!)
    size_t HT_SZ = 1024;
    while (HT_SZ < N * 3) HT_SZ <<= 1;
    const size_t HT_MASK = HT_SZ - 1;
    const int HT_SHIFT = 64 - __builtin_ctzll(HT_SZ);

    std::atomic<size_t> next_m{0};
    std::vector<LargePassStats> tstats(nthreads);

    auto worker = [&](unsigned tid) {
        auto& st = tstats[tid];
        std::vector<u64> r_odd(N), r_2(N);
        std::vector<u64> p_mont(NP), pr_mont(NP);
        std::vector<u64> p_2(NP), pr_2(NP);
        std::vector<u8>  p_div(NP);

        std::vector<u64> bf(BF_WORDS, 0);
        // Lazy-initialized exact fallback tables (never even faulted in if unused, touched only on Bloom hits)
        std::vector<u64> ht_key;
        std::vector<u32> ht_head;
        std::vector<u32> ht_gen;
        std::vector<u32> chain_next;
        u32 gen = 0;

        auto ensure_ht = [&]() {
            if (ht_key.empty()) {
                ht_key.assign(HT_SZ, 0);
                ht_head.assign(HT_SZ, 0);
                ht_gen.assign(HT_SZ, 0);
                chain_next.assign(N, 0);
            }
        };

        auto check_pair = [&](u32 idx1, u32 idx2, u64 m) {
            U x = fs.vals[idx1], y = fs.vals[idx2];
            ++st.collisions_checked;
            if (x < limit - y) {
                U s = x + y;
                if ((s % m) == 0) {
                    U q = s / m;
                    bool ok = test_square ? fast_is_square(q) : fast_is_cube(q);
                    if (ok && gcd_u128(x, y) == 1) {
                        st.hits.push_back({std::min(x, y), std::max(x, y), s});
                    }
                }
            }
            U hi = (x > y) ? x : y;
            U lo = (x > y) ? y : x;
            if (hi > lo) {
                U d = hi - lo;
                if ((d % m) == 0) {
                    U q = d / m;
                    bool ok = test_square ? fast_is_square(q) : fast_is_cube(q);
                    if (ok && gcd_u128(hi, lo) == 1) {
                        st.hits.push_back({std::min(lo, d), std::max(lo, d), hi});
                    }
                }
            }
        };

        // 7-bit register-blocked Bloom probe+insert: returns true iff ALL 7 bits were already set.
        auto bf_probe_set = [&](u64 key) -> bool {
            u64 h1 = key * 0x9e3779b97f4a7c15ULL;
            h1 ^= h1 >> 30;
            h1 *= 0xbf58476d1ce4e5b9ULL;
            u64 h2 = h1 ^ (h1 >> 27);
            h2 *= 0x94d049bb133111ebULL;
            size_t w = size_t(h1 >> BF_SHIFT) & BF_MASK;
            u64 mask = (1ULL << (h2 & 63))
                     | (1ULL << ((h2 >> 6) & 63))
                     | (1ULL << ((h2 >> 12) & 63))
                     | (1ULL << ((h2 >> 18) & 63))
                     | (1ULL << ((h2 >> 24) & 63))
                     | (1ULL << ((h2 >> 30) & 63))
                     | (1ULL << ((h2 >> 36) & 63));
            u64 cur = bf[w];
            if (__builtin_expect((cur & mask) == mask, 0)) return true;
            bf[w] = cur | mask;
            return false;
        };

        const u32* par = fs.par.data();
        const u32* pidx = fs.pidx.data();
        const u8*  is_pr = fs.is_pow_r.data();
        const u32* sub_end = fs.sub_end.data();

        while (true) {
            size_t mi = next_m.fetch_add(1, std::memory_order_relaxed);
            if (mi >= moduli.size()) break;
            const u64 m = moduli[mi];
            assert(m >= 2 && m < (1ULL << 62));
            ++st.moduli_checked;

            const int e = __builtin_ctzll(m);
            const u64 m_odd = m >> e;
            const u64 mask2 = (1ULL << e) - 1;
            const bool has_odd = (m_odd > 1);
            const u64 inv_m = has_odd ? mont_inv64(m_odd) : 0;
            const u64 R_mod = has_odd ? u64((U(1) << 64) % m_odd) : 0;
            const u64 R2_mod = has_odd ? u64((U(R_mod) * R_mod) % m_odd) : 0;

            for (size_t i = 0; i < NP; ++i) {
                u32 p = fs.primes[i];
                if ((m % p) == 0) {
                    p_div[i] = 1;
                } else {
                    p_div[i] = 0;
                    if (has_odd) {
                        u64 pm = mont_mul(p % m_odd, R2_mod, m_odd, inv_m);
                        p_mont[i] = pm;
                        u64 prm = pm;
                        for (int step = 1; step < fs.r; ++step) prm = mont_mul(prm, pm, m_odd, inv_m);
                        pr_mont[i] = prm;
                    }
                    if (e > 0) {
                        u64 p2 = p & mask2;
                        p_2[i] = p2;
                        u64 pr2 = p2;
                        for (int step = 1; step < fs.r; ++step) pr2 = (pr2 * p2) & mask2;
                        pr_2[i] = pr2;
                    }
                }
            }

            // Fast Pass: 7-bit register-blocked Bloom filter (1 L2 access per node!)
            std::fill(bf.begin(), bf.end(), 0ULL);
            bool any_hit = false;

            r_odd[0] = R_mod;
            r_2[0] = 1 & mask2;
            {
                u64 key;
                if (has_odd) {
                    u64 ro = r_odd[0], r2 = r_2[0];
                    if (ro > m_odd - ro) { ro = m_odd - ro; r2 = (-r2) & mask2; }
                    key = (ro << e) | r2;
                } else {
                    u64 r2 = r_2[0];
                    u64 nr2 = (1ULL << e) - r2;
                    key = (r2 < nr2) ? r2 : nr2;
                }
                if (bf_probe_set(key)) any_hit = true;
                ++st.nodes_visited;
            }

            if (has_odd && e == 0) {
                // Ultra-hot path for odd moduli (~75% of all moduli!): zero bitmask ops!
                for (u32 i = 1; i < N; ) {
                    u32 pi = pidx[i];
                    if (p_div[pi]) { i = sub_end[i]; continue; }
                    u64 mult = is_pr[i] ? pr_mont[pi] : p_mont[pi];
                    u64 ro = mont_mul(r_odd[par[i]], mult, m_odd, inv_m);
                    r_odd[i] = ro;
                    u64 ko = (ro > m_odd - ro) ? (m_odd - ro) : ro;
                    if (bf_probe_set(ko)) { any_hit = true; break; }
                    ++st.nodes_visited;
                    ++i;
                }
            } else {
                for (u32 i = 1; i < N; ) {
                    u32 pi = pidx[i];
                    if (p_div[pi]) { i = sub_end[i]; continue; }
                    u32 pa = par[i];
                    u64 key;
                    if (has_odd) {
                        u64 mult = is_pr[i] ? pr_mont[pi] : p_mont[pi];
                        u64 ro = mont_mul(r_odd[pa], mult, m_odd, inv_m);
                        r_odd[i] = ro;
                        u64 m2 = is_pr[i] ? pr_2[pi] : p_2[pi];
                        u64 r2 = (r_2[pa] * m2) & mask2;
                        r_2[i] = r2;
                        u64 ko = ro, k2 = r2;
                        if (ko > m_odd - ko) { ko = m_odd - ko; k2 = (-k2) & mask2; }
                        key = (ko << e) | k2;
                    } else {
                        u64 m2 = is_pr[i] ? pr_2[pi] : p_2[pi];
                        u64 r2 = (r_2[pa] * m2) & mask2;
                        r_2[i] = r2;
                        u64 nr2 = (1ULL << e) - r2;
                        key = (r2 < nr2) ? r2 : nr2;
                    }
                    if (bf_probe_set(key)) { any_hit = true; break; }
                    ++st.nodes_visited;
                    ++i;
                }
            }

            if (!any_hit) continue; // 100% PROVEN ZERO COLLISIONS FOR THIS MODULUS!

            // Exact Fallback Pass: open-addressing table with full k-way chaining (ZERO false negatives!)
            ensure_ht();
            if (++gen == 0) {
                std::fill(ht_gen.begin(), ht_gen.end(), 0);
                gen = 1;
            }
            auto insert_node = [&](u32 i, u64 key) {
                size_t slot = size_t((key * 0x9e3779b97f4a7c15ULL) >> HT_SHIFT) & HT_MASK;
                while (ht_gen[slot] == gen) {
                    if (ht_key[slot] == key) {
                        for (u32 prev = ht_head[slot]; prev != UINT32_MAX; prev = chain_next[prev]) {
                            check_pair(prev, i, m);
                        }
                        chain_next[i] = ht_head[slot];
                        ht_head[slot] = i;
                        return;
                    }
                    slot = (slot + 1) & HT_MASK;
                }
                ht_gen[slot] = gen;
                ht_key[slot] = key;
                ht_head[slot] = i;
                chain_next[i] = UINT32_MAX;
            };

            // Insert root 0
            {
                u64 key;
                if (has_odd) {
                    u64 ro = r_odd[0], r2 = r_2[0];
                    if (ro > m_odd - ro) { ro = m_odd - ro; r2 = (-r2) & mask2; }
                    key = (ro << e) | r2;
                } else {
                    u64 r2 = r_2[0];
                    u64 nr2 = (1ULL << e) - r2;
                    key = (r2 < nr2) ? r2 : nr2;
                }
                insert_node(0, key);
            }
            for (u32 i = 1; i < N; ) {
                u32 pi = pidx[i];
                if (p_div[pi]) { i = sub_end[i]; continue; }
                u32 pa = par[i];
                u64 key;
                if (has_odd) {
                    u64 mult = is_pr[i] ? pr_mont[pi] : p_mont[pi];
                    u64 ro = mont_mul(r_odd[pa], mult, m_odd, inv_m);
                    r_odd[i] = ro;
                    u64 r2 = 0;
                    if (e > 0) {
                        u64 m2 = is_pr[i] ? pr_2[pi] : p_2[pi];
                        r2 = (r_2[pa] * m2) & mask2;
                        r_2[i] = r2;
                    }
                    u64 ko = ro, k2 = r2;
                    if (ko > m_odd - ko) { ko = m_odd - ko; k2 = (-k2) & mask2; }
                    key = (ko << e) | k2;
                } else {
                    u64 m2 = is_pr[i] ? pr_2[pi] : p_2[pi];
                    u64 r2 = (r_2[pa] * m2) & mask2;
                    r_2[i] = r2;
                    u64 nr2 = (1ULL << e) - r2;
                    key = (r2 < nr2) ? r2 : nr2;
                }
                insert_node(i, key);
                ++i;
            }
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    LargePassStats res;
    for (const auto& s : tstats) {
        res.moduli_checked += s.moduli_checked;
        res.nodes_visited += s.nodes_visited;
        res.collisions_checked += s.collisions_checked;
        res.hits.insert(res.hits.end(), s.hits.begin(), s.hits.end());
    }
    return res;
}

static std::vector<Hit> run_full_search(
    int r, U limit, u64 A0, u64 B0, u32 A_small, u32 B_small, unsigned nthreads, bool verbose = true
) {
    assert(verify_cover_256(A0, B0, limit));
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());

    auto t0 = std::chrono::steady_clock::now();
    auto fs = build_rfull(r, limit);
    double t_gen = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (verbose) {
        std::cout << "mode=full_2_" << r << "_" << r << " limit=" << to_dec(limit)
                  << " |F_" << r << "|=" << fs.vals.size()
                  << " A0=" << A0 << " B0=" << B0
                  << " (A_small=" << A_small << ", B_small=" << B_small << ")"
                  << " gen_time=" << std::fixed << std::setprecision(3) << t_gen << "s\n" << std::flush;
    }

    auto sf = sieve_squarefree(u32(B0));
    std::vector<u32> b_small_list;
    std::vector<u64> b_large_mods;
    for (u32 b = 1; b <= B0; ++b) {
        if (!sf[b]) continue;
        if (b <= B_small) b_small_list.push_back(b);
        else b_large_mods.push_back(u64(b) * b * b);
    }
    std::vector<u64> a_large_mods;
    for (u64 a = A_small + 1; a <= A0; ++a) {
        a_large_mods.push_back(a * a);
    }

    std::vector<Hit> all_hits;

    // Pass 1: small squarefree b <= B_small
    auto t1 = std::chrono::steady_clock::now();
    auto h1 = run_small_square_pass(fs.sorted_vals, limit, b_small_list, nthreads);
    double d1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
    all_hits.insert(all_hits.end(), h1.begin(), h1.end());
    if (verbose) std::cout << "  Pass 1 (small b<=" << B_small << ", " << b_small_list.size() << " sqfree): hits=" << h1.size() << " time=" << d1 << "s\n" << std::flush;

    // Pass 2: small a <= A_small
    auto t2 = std::chrono::steady_clock::now();
    auto h2 = run_small_cube_pass(fs.sorted_vals, limit, A_small, nthreads);
    double d2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t2).count();
    all_hits.insert(all_hits.end(), h2.begin(), h2.end());
    if (verbose) std::cout << "  Pass 2 (small a<=" << A_small << "): hits=" << h2.size() << " time=" << d2 << "s\n" << std::flush;

    // Pass 3: large squarefree b in (B_small, B0]
    auto t3 = std::chrono::steady_clock::now();
    auto st3 = run_large_mod_pass(fs, b_large_mods, true, nthreads);
    double d3 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t3).count();
    all_hits.insert(all_hits.end(), st3.hits.begin(), st3.hits.end());
    if (verbose) std::cout << "  Pass 3 (large b in (" << B_small << "," << B0 << "], " << st3.moduli_checked << " mods): nodes=" << st3.nodes_visited << " colls=" << st3.collisions_checked << " hits=" << st3.hits.size() << " time=" << d3 << "s\n" << std::flush;

    // Pass 4: large a in (A_small, A0]
    auto t4 = std::chrono::steady_clock::now();
    auto st4 = run_large_mod_pass(fs, a_large_mods, false, nthreads);
    double d4 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t4).count();
    all_hits.insert(all_hits.end(), st4.hits.begin(), st4.hits.end());
    if (verbose) std::cout << "  Pass 4 (large a in (" << A_small << "," << A0 << "], " << st4.moduli_checked << " mods): nodes=" << st4.nodes_visited << " colls=" << st4.collisions_checked << " hits=" << st4.hits.size() << " time=" << d4 << "s\n" << std::flush;

    std::sort(all_hits.begin(), all_hits.end());
    all_hits.erase(std::unique(all_hits.begin(), all_hits.end()), all_hits.end());

    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (verbose) {
        std::cout << "TOTAL unique_primitive=" << all_hits.size() << " total_time=" << tot << "s\n";
        for (const auto& h : all_hits) {
            std::cout << "  HIT: " << to_dec(h.a) << " + " << to_dec(h.b) << " = " << to_dec(h.c) << '\n';
        }
    }
    return all_hits;
}

static void run_selftest() {
    // 1. Test Montgomery multiplication on odd moduli including near 2^61
    for (u64 m : {3ULL, 27ULL, 125ULL, 1000000007ULL, (1ULL << 61) - 1}) {
        u64 inv = mont_inv64(m);
        assert(u64(m * inv) == ~0ULL);
        u64 R = u64((U(1) << 64) % m);
        u64 R2 = u64((U(R) * R) % m);
        u64 a = 123456789ULL % m, b = 987654321ULL % m;
        u64 am = mont_mul(a, R2, m, inv);
        u64 bm = mont_mul(b, R2, m, inv);
        u64 cm = mont_mul(am, bm, m, inv);
        u64 c = mont_mul(cm, 1, m, inv);
        assert(c == u64((U(a) * b) % m));
    }

    // 2. Test r=3, limit=2^18 with FORCED tiny A_small=2, B_small=2 so that 2^3 + (7^2 * 3^3) = 11^3 (8 + 1323 = 1331)
    //    MUST be caught by Pass 3 (b=3) and Pass 4 (a=7)!
    auto h3 = run_full_search(3, U(1) << 18, 16, 16, 2, 2, 4, false);
    bool found_1331 = false, found_9 = false;
    for (const auto& h : h3) {
        if (h == (Hit{1, 8, 9})) found_9 = true;
        if (h == (Hit{8, 1323, 1331})) found_1331 = true;
    }
    assert(found_9 && found_1331);

    // 3. Verify Pass 1/2 alone (A_small=16, B_small=16) gives IDENTICAL hit set to Pass 3/4 (A_small=2, B_small=2)!
    auto h3_direct = run_full_search(3, U(1) << 18, 16, 16, 16, 16, 4, false);
    assert(h3 == h3_direct);

    // 4. Test r=6 at H=40 with two different split thresholds: MUST agree identically!
    auto h6a = run_full_search(6, U(1) << 40, 256, 256, 10, 10, 4, false);
    auto h6b = run_full_search(6, U(1) << 40, 256, 256, 80, 60, 4, false);
    assert(h6a == h6b);

    std::cout << "[selftest] full_2_r_r PASSED (Montgomery, 8+1323=1331, Pass 1/2 == Pass 3/4 on r=3 H=18 and r=6 H=40!)\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " selftest\n"
                  << "  " << argv[0] << " search <r> <H> <A0> <B0> <A_small> <B_small> [threads]\n";
        return 2;
    }
    std::string mode = argv[1];
    if (mode == "selftest") {
        run_selftest();
        return 0;
    } else if (mode == "search") {
        int r = std::stoi(argv[2]);
        int H = std::stoi(argv[3]);
        u64 A0 = std::stoull(argv[4]);
        u64 B0 = std::stoull(argv[5]);
        u32 As = u32(std::stoull(argv[6]));
        u32 Bs = u32(std::stoull(argv[7]));
        unsigned th = argc >= 9 ? unsigned(std::stoi(argv[8])) : 0;
        assert(H >= 4 && H <= 125);
        run_full_search(r, U(1) << H, A0, B0, As, Bs, th, true);
        return 0;
    }
    std::cerr << "Unknown mode\n";
    return 2;
}
