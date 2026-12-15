// Clean-room, strictly exact 256-bit enumerator for {2,3}-smooth twisted power equations:
//   minus mode: x^2 - 2^a 3^b = z^k   (i.e. x^2 = z^k + 2^a 3^b), 2^a 3^b <= z^k < 2^H
//   plus  mode: x^2 + 2^a 3^b = z^k   (i.e. x^2 = z^k - 2^a 3^b), 2^a 3^b <= z^k < 2^H
//   both  mode: both signs above
// with x >= 1, z >= 1, a >= 0, b >= 0, gcd(2^a 3^b, z) = 1 (equivalently gcd(x, 2^a 3^b, z) = 1),
// and k_lo <= k <= k_hi (or all k >= k_lo with 2^k < 2^H for z >= 2, plus explicit z = 1 check).
//
// Zero floating-point arithmetic. Exact 256-bit (u256) supports H up to 240 bits!
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread twists_23_search.cpp -o twists_23_search
//   clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread twists_23_search.cpp -o twists_23_search_ubsan

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>

using U = unsigned __int128;
using u64 = std::uint64_t;
using u32 = std::uint32_t;
using u8  = std::uint8_t;

struct u256 {
    std::array<u64, 4> d = {0, 0, 0, 0};

    static u256 from_u64(u64 x) { return {{x, 0, 0, 0}}; }
    static u256 from_u128(U x) { return {{u64(x), u64(x >> 64), 0, 0}}; }
    static u256 pow2(int H) {
        assert(H >= 0 && H < 256);
        u256 r;
        r.d[H / 64] = (1ULL << (H % 64));
        return r;
    }

    bool is_zero() const { return (d[0] | d[1] | d[2] | d[3]) == 0; }

    bool operator<(const u256& o) const {
        for (int i = 3; i >= 0; --i) if (d[i] != o.d[i]) return d[i] < o.d[i];
        return false;
    }
    bool operator<=(const u256& o) const { return !(o < *this); }
    bool operator==(const u256& o) const { return d == o.d; }

    u256 operator+(const u256& o) const {
        u256 r;
        U carry = 0;
        for (int i = 0; i < 4; ++i) {
            U s = U(d[i]) + o.d[i] + carry;
            r.d[i] = u64(s);
            carry = s >> 64;
        }
        assert(carry == 0);
        return r;
    }

    u256 operator-(const u256& o) const {
        u256 r;
        u64 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            U cur = d[i];
            U sub = U(o.d[i]) + borrow;
            if (cur >= sub) { r.d[i] = u64(cur - sub); borrow = 0; }
            else { r.d[i] = u64((U(1) << 64) + cur - sub); borrow = 1; }
        }
        assert(borrow == 0);
        return r;
    }

    bool mul_u64_checked(u64 f, u256& out) const {
        u256 r;
        U carry = 0;
        for (int i = 0; i < 4; ++i) {
            U prod = U(d[i]) * f + carry;
            r.d[i] = u64(prod);
            carry = prod >> 64;
        }
        if (carry != 0) return false;
        out = r;
        return true;
    }

    template <u32 M>
    u32 mod_const() const {
        static constexpr u64 B = (u64(-1) % M + 1) % M;
        u64 rem = d[3] ? (d[3] % M) : 0;
        if (rem || d[2]) rem = (rem * B + (d[2] % M)) % M;
        if (rem || d[1]) rem = (rem * B + (d[1] % M)) % M;
        return u32((rem * B + (d[0] % M)) % M);
    }

    int bitlen() const {
        for (int i = 3; i >= 0; --i) {
            if (d[i]) return i * 64 + (64 - __builtin_clzll(d[i]));
        }
        return 0;
    }

    static U div_u256_by_u128(const u256& n, U div) {
        assert(div > 0);
        U q = 0;
        u256 rem = {{0, 0, 0, 0}};
        u256 div256 = from_u128(div);
        int nb = n.bitlen();
        for (int bit = nb - 1; bit >= 0; --bit) {
            u64 c = (n.d[bit / 64] >> (bit % 64)) & 1ULL;
            for (int i = 0; i < 4; ++i) {
                u64 nc = rem.d[i] >> 63;
                rem.d[i] = (rem.d[i] << 1) | c;
                c = nc;
            }
            if (!(rem < div256)) {
                rem = rem - div256;
                assert(bit < 128);
                q |= (U(1) << bit);
            }
        }
        return q;
    }

    static u256 sq_u128(U x) {
        u64 lo = u64(x), hi = u64(x >> 64);
        U p00 = U(lo) * lo;
        U p01 = U(lo) * hi;
        U p11 = U(hi) * hi;
        u256 r;
        r.d[0] = u64(p00);
        U mid = (p00 >> 64) + U(u64(p01)) * 2;
        r.d[1] = u64(mid);
        U hi_mid = (mid >> 64) + (p01 >> 64) * 2 + u64(p11);
        r.d[2] = u64(hi_mid);
        U top = (hi_mid >> 64) + (p11 >> 64);
        assert((top >> 64) == 0);
        r.d[3] = u64(top);
        return r;
    }
};

struct QrFilter {
    static constexpr u64 M64 = 0x0202021202030213ULL;
    std::array<u8, 63> q63{};
    std::array<u8, 65> q65{};
    std::array<u8, 11> q11{};
    std::array<u8, 17> q17{};
    std::array<u8, 19> q19{};
    std::array<u8, 23> q23{};
    std::array<u8, 29> q29{};
    std::array<u8, 31> q31{};

    template <size_t M>
    static void fill(std::array<u8, M>& a) {
        for (u32 t = 0; t < M; ++t) a[(t * t) % M] = 1;
    }
    QrFilter() {
        fill(q63); fill(q65); fill(q11); fill(q17);
        fill(q19); fill(q23); fill(q29); fill(q31);
    }
    inline bool pass(const u256& z) const {
        if (!((M64 >> (z.d[0] & 63ULL)) & 1ULL)) return false;
        u32 r1 = z.mod_const<63u * 65u * 11u * 17u>();
        if (!q63[r1 % 63u] || !q65[r1 % 65u] || !q11[r1 % 11u] || !q17[r1 % 17u]) return false;
        u32 r2 = z.mod_const<19u * 23u * 29u * 31u>();
        if (!q19[r2 % 19u] || !q23[r2 % 23u] || !q29[r2 % 29u] || !q31[r2 % 31u]) return false;
        return true;
    }
};
static const QrFilter QR;

static bool is_square_u256(const u256& z, U* root_out = nullptr) {
    if (z.is_zero()) { if (root_out) *root_out = 0; return true; }
    if (!QR.pass(z)) return false;
    if ((z.d[2] | z.d[3]) == 0) {
        U z128 = (U(z.d[1]) << 64) | z.d[0];
        u64 hi = u64(z128 >> 64);
        int bits = hi ? (128 - __builtin_clzll(hi)) : (64 - __builtin_clzll(u64(z128)));
        U x = U(1) << ((bits + 1) / 2);
        while (true) {
            U y = (x + z128 / x) >> 1;
            if (y >= x) break;
            x = y;
        }
        if (x * x == z128) { if (root_out) *root_out = x; return true; }
        return false;
    }
    int bl = z.bitlen();
    assert(bl <= 250);
    U x = U(1) << ((bl + 1) / 2);
    while (true) {
        U q = u256::div_u256_by_u128(z, x);
        U y = (x + q) >> 1;
        if (y >= x) break;
        x = y;
    }
    if (u256::sq_u128(x) == z) {
        if (root_out) *root_out = x;
        return true;
    }
    return false;
}

static bool pow_u256_lt(u64 base, int exp, const u256& limit, u256& out) {
    u256 r = u256::from_u64(1);
    for (int i = 0; i < exp; ++i) {
        if (!r.mul_u64_checked(base, r)) return false;
        if (!(r < limit)) return false;
    }
    out = r;
    return true;
}

static std::string to_dec_u128(U x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back(char('0' + unsigned(x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

struct SmoothTerm {
    u256 val;
    int a, b;
    bool operator<(const SmoothTerm& o) const { return val < o.val; }
};

struct TwistSol {
    int sign; // -1 for x^2 - 2^a 3^b = z^k, +1 for x^2 + 2^a 3^b = z^k
    U x;
    int a, b;
    u64 z;
    int k;
    bool operator<(const TwistSol& o) const {
        return std::tie(sign, k, z, a, b) < std::tie(o.sign, o.k, o.z, o.a, o.b);
    }
    bool operator==(const TwistSol& o) const {
        return sign == o.sign && x == o.x && a == o.a && b == o.b && z == o.z && k == o.k;
    }
};

struct SearchResult {
    u64 z_checked = 0;
    u64 triples_checked = 0;
    u64 max_z = 0;
    int max_k = 0;
    std::vector<TwistSol> sols;
};

// Exhaustively enumerate all coprime solutions to:
//   (sign=-1) x^2 - 2^a 3^b = z^k   with 2^a 3^b <= z^k < 2^H
//   (sign=+1) x^2 + 2^a 3^b = z^k   with 2^a 3^b <= z^k < 2^H
// for k in [k_lo, k_hi] (if k_hi == 0, sweeps ALL k >= k_lo up to H - 1).
// Covers z = 1 explicitly (2^a 3^b <= 1 forces a = b = 0 -> x^2 = 2 or 0, no x >= 1 solutions for any k)
// and all z >= 2 with z^k < 2^H.
static SearchResult run_search(int mode_mask, int k_lo, int k_hi, int H) {
    assert(H >= 1 && H <= 240);
    assert(k_lo >= 2);
    if (k_hi == 0) k_hi = H - 1;
    const u256 LIMIT = u256::pow2(H);

    // Precompute all 2^a 3^b < 2^H sorted by value, split into 4 coprimality buckets:
    //   bucket 0: a=0, b=0 (coprime to 2 and 3)
    //   bucket 1: a>0, b=0 (divisible by 2 only)
    //   bucket 2: a=0, b>0 (divisible by 3 only)
    //   bucket 3: a>0, b>0 (divisible by 6)
    std::array<std::vector<SmoothTerm>, 4> buckets;
    u256 p2 = u256::from_u64(1);
    for (int a = 0; p2 < LIMIT; ++a) {
        u256 v = p2;
        for (int b = 0; v < LIMIT; ++b) {
            int bid = (a > 0 ? 1 : 0) | (b > 0 ? 2 : 0);
            buckets[bid].push_back({v, a, b});
            if (!v.mul_u64_checked(3, v)) break;
        }
        if (!p2.mul_u64_checked(2, p2)) break;
    }
    for (auto& bk : buckets) std::sort(bk.begin(), bk.end());

    SearchResult res;

    // Explicit z = 1 verification: 2^a 3^b <= 1^k = 1 forces a = b = 0, so
    //   minus: x^2 = 1 + 1 = 2 (not a square)
    //   plus : x^2 = 1 - 1 = 0 (not x >= 1)
    // Checked programmatically for completeness.
    {
        u256 one = u256::from_u64(1);
        assert(!is_square_u256(one + one));
    }

    for (int k = k_lo; k <= k_hi; ++k) {
        u256 zk;
        if (!pow_u256_lt(2, k, LIMIT, zk)) break;
        res.max_k = k;

        for (u64 z = 2; ; ++z) {
            if (!pow_u256_lt(z, k, LIMIT, zk)) break;
            ++res.z_checked;
            if (z > res.max_z) res.max_z = z;

            bool d2 = ((z % 2) == 0);
            bool d3 = ((z % 3) == 0);
            // Only iterate smooth terms coprime to z (i.e. a=0 if 2|z, b=0 if 3|z)
            for (int bid = 0; bid < 4; ++bid) {
                if ((bid & 1) && d2) continue;
                if ((bid & 2) && d3) continue;
                for (const auto& t : buckets[bid]) {
                    if (zk < t.val) break; // sorted: enforces 2^a 3^b <= z^k
                    ++res.triples_checked;
                    if (mode_mask & 1) {
                        // x^2 - 2^a 3^b = z^k  <=>  x^2 = z^k + 2^a 3^b
                        u256 cand = zk + t.val;
                        U x = 0;
                        if (is_square_u256(cand, &x) && x > 0) {
                            res.sols.push_back({-1, x, t.a, t.b, z, k});
                        }
                    }
                    if (mode_mask & 2) {
                        // x^2 + 2^a 3^b = z^k  <=>  x^2 = z^k - 2^a 3^b (need x >= 1 => t.val < zk)
                        if (t.val < zk) {
                            u256 cand = zk - t.val;
                            U x = 0;
                            if (is_square_u256(cand, &x) && x > 0) {
                                res.sols.push_back({+1, x, t.a, t.b, z, k});
                            }
                        }
                    }
                }
            }
        }
    }

    std::sort(res.sols.begin(), res.sols.end());
    return res;
}

static void run_selftest() {
    // 1. >128-bit exact u256 square test (180-bit!)
    U r = (U(1) << 90) + 987654321ULL;
    u256 sq = u256::sq_u128(r);
    U out = 0;
    assert(is_square_u256(sq, &out) && out == r);
    assert(!is_square_u256(sq - u256::from_u64(1)));
    assert(!is_square_u256(sq + u256::from_u64(1)));

    // 2. Calibration hits in BOTH signs:
    //   minus (x^2 - 2^a 3^b = z^k, 2^a 3^b <= z^k):
    //     3^2 - 1 = 2^3 (a=0,b=0,z=2,k=3)
    //     5^2 - 3^2 = 2^4 (a=0,b=2,z=2,k=4)
    //   plus  (x^2 + 2^a 3^b = z^k, 2^a 3^b <= z^k):
    //     5^2 + 2 = 3^3 (a=1,b=0,z=3,k=3)
    //     7^2 + 2^5 = 3^4 (a=5,b=0,z=3,k=4)
    //     11^2 + 2^2 = 5^3 (a=2,b=0,z=5,k=3)
    auto rm = run_search(1, 3, 4, 10);
    auto has = [](const std::vector<TwistSol>& v, TwistSol t) {
        return std::find(v.begin(), v.end(), t) != v.end();
    };
    assert(has(rm.sols, TwistSol{-1, 3, 0, 0, 2, 3}));
    assert(has(rm.sols, TwistSol{-1, 5, 0, 2, 2, 4}));

    auto rp = run_search(2, 3, 4, 10);
    assert(has(rp.sols, TwistSol{+1, 5, 1, 0, 3, 3}));
    assert(has(rp.sols, TwistSol{+1, 7, 5, 0, 3, 4}));
    assert(has(rp.sols, TwistSol{+1, 11, 2, 0, 5, 3}));

    std::cout << "[selftest] twists_23_search PASSED (180b u256 + minus/plus calibration hits!)\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " selftest | scan <minus|plus|both> <k_lo> <k_hi_or_0> <H>\n";
        return 2;
    }
    std::string cmd = argv[1];
    if (cmd == "selftest") {
        run_selftest();
        return 0;
    }
    if (cmd == "scan" && argc == 6) {
        std::string smode = argv[2];
        int mask = (smode == "minus") ? 1 : (smode == "plus") ? 2 : (smode == "both") ? 3 : 0;
        if (mask == 0) { std::cerr << "Unknown mode: " << smode << '\n'; return 2; }
        int k_lo = std::stoi(argv[3]);
        int k_hi = std::stoi(argv[4]);
        int H = std::stoi(argv[5]);
        auto t0 = std::chrono::steady_clock::now();
        auto res = run_search(mask, k_lo, k_hi, H);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=" << smode << " k=[" << k_lo << "," << (k_hi ? k_hi : res.max_k) << "]"
                  << " H=" << H << " max_z=" << res.max_z
                  << " z_checked=" << res.z_checked
                  << " triples=" << res.triples_checked
                  << " sols=" << res.sols.size()
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& s : res.sols) {
            std::cout << "  SOL: " << to_dec_u128(s.x) << "^2 "
                      << (s.sign < 0 ? "- " : "+ ")
                      << "2^" << s.a << "*3^" << s.b << " = "
                      << s.z << "^" << s.k << '\n';
        }
        return 0;
    }
    return 2;
}
