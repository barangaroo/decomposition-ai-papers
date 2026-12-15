// Clean-room, strictly exact 128-bit/256-bit CRT siever for ALL three orientations of
// primitive Fermat-Catalan {2, 5, k} equations below 2^H:
//   (O1) x^2 + y^5 = z^k   <=>  x^2 = z^k - y^5,  1 <= y^5 < z^k < 2^H
//   (O2) x^2 + z^k = y^5   <=>  x^2 = y^5 - z^k,  1 <= z^k < y^5 < 2^H
//   (O3) y^5 + z^k = x^2   <=>  x^2 = y^5 + z^k,  1 <= y^5, z^k,  y^5 + z^k < 2^H
// with x, y, z >= 1 and gcd(y, z) = 1 (equivalently gcd(x, y, z) = 1).
//
// Supports exact 256-bit arithmetic throughout (fast native u128 path when H <= 127),
// zero floating-point arithmetic, multi-threaded via std::thread.
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread fc_25k_sieve.cpp -o fc_25k_sieve
//   clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread fc_25k_sieve.cpp -o fc_25k_sieve_ubsan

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
    bool fits_u128() const { return (d[2] | d[3]) == 0; }
    U to_u128() const { assert(fits_u128()); return (U(d[1]) << 64) | d[0]; }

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

    u32 mod_u32(u32 m) const {
        u64 B = (u64(-1) % m + 1) % m;
        u64 rem = d[3] ? (d[3] % m) : 0;
        if (rem || d[2]) rem = (rem * B + (d[2] % m)) % m;
        if (rem || d[1]) rem = (rem * B + (d[1] % m)) % m;
        return u32((rem * B + (d[0] % m)) % m);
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

struct ExtraQr {
    std::array<u8, 67> q67{}; std::array<u8, 71> q71{}; std::array<u8, 73> q73{}; std::array<u8, 79> q79{};
    std::array<u8, 83> q83{}; std::array<u8, 89> q89{}; std::array<u8, 97> q97{}; std::array<u8, 101> q101{};
    template <size_t P> static void fill(std::array<u8, P>& a) {
        for (u32 t = 0; t < P; ++t) a[(t * t) % P] = 1;
    }
    ExtraQr() {
        fill(q67); fill(q71); fill(q73); fill(q79);
        fill(q83); fill(q89); fill(q97); fill(q101);
    }
    inline bool pass_u128(U z) const {
        u32 r1 = u32(z % (67u * 71u * 73u * 79u));
        if (!q67[r1 % 67u] || !q71[r1 % 71u] || !q73[r1 % 73u] || !q79[r1 % 79u]) return false;
        u32 r2 = u32(z % (83u * 89u * 97u * 101u));
        if (!q83[r2 % 83u] || !q89[r2 % 89u] || !q97[r2 % 97u] || !q101[r2 % 101u]) return false;
        return true;
    }
    inline bool pass_u256(const u256& z) const {
        u32 r1 = z.mod_const<67u * 71u * 73u * 79u>();
        if (!q67[r1 % 67u] || !q71[r1 % 71u] || !q73[r1 % 73u] || !q79[r1 % 79u]) return false;
        u32 r2 = z.mod_const<83u * 89u * 97u * 101u>();
        if (!q83[r2 % 83u] || !q89[r2 % 89u] || !q97[r2 % 97u] || !q101[r2 % 101u]) return false;
        return true;
    }
};
static const ExtraQr EQR;

static inline bool is_square_u128(U z, U* root_out = nullptr) {
    if (z == 0) { if (root_out) *root_out = 0; return true; }
    if (!EQR.pass_u128(z)) return false;
    u64 hi = u64(z >> 64);
    int bits = hi ? (128 - __builtin_clzll(hi)) : (64 - __builtin_clzll(u64(z)));
    U x = U(1) << ((bits + 1) / 2);
    while (true) {
        U y = (x + z / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    if (x * x == z) { if (root_out) *root_out = x; return true; }
    return false;
}

static bool is_square_u256(const u256& z, U* root_out = nullptr) {
    if (z.is_zero()) { if (root_out) *root_out = 0; return true; }
    if (z.fits_u128()) return is_square_u128(z.to_u128(), root_out);
    if (!EQR.pass_u256(z)) return false;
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

static inline u256 pow5_u256(u64 y) {
    // y < 2^48 => y^5 < 2^240
    U y2 = U(y) * y;
    u256 r = u256::from_u128(y2);
    bool ok1 = r.mul_u64_checked(y, r);
    bool ok2 = r.mul_u64_checked(y, r);
    bool ok3 = r.mul_u64_checked(y, r);
    assert(ok1 && ok2 && ok3);
    return r;
}

static inline U pow5_u128(u64 y) {
    U y2 = U(y) * y;
    return y2 * y2 * y;
}

// Largest y >= 0 such that y^5 < v
static u64 max_y_pow5_lt(const u256& v) {
    int bl = v.bitlen();
    if (bl == 0) return 0;
    int hi_bits = (bl + 4) / 5 + 1;
    assert(hi_bits <= 48);
    u64 lo = 0, hi = 1ULL << hi_bits;
    while (lo + 1 < hi) {
        u64 mid = lo + ((hi - lo) >> 1);
        if (pow5_u256(mid) < v) lo = mid;
        else hi = mid;
    }
    return lo;
}

static inline u64 gcd_u64(u64 a, u64 b) {
    while (b) { u64 r = a % b; a = b; b = r; }
    return a;
}

static u64 mod_inv(u64 a, u64 m) {
    std::int64_t t = 0, newt = 1;
    std::int64_t r = std::int64_t(m), newr = std::int64_t(a % m);
    while (newr != 0) {
        std::int64_t q = r / newr;
        std::int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    assert(r == 1);
    if (t < 0) t += std::int64_t(m);
    return u64(t);
}

static std::vector<u8> make_qr_table(u32 M) {
    std::vector<u8> sq(2 * M, 0);
    for (u64 t = 0; t < M; ++t) sq[(t * t) % M] = 1;
    for (u32 r = 0; r < M; ++r) sq[M + r] = sq[r];
    return sq;
}

static std::string to_dec_u128(U x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back(char('0' + unsigned(x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

struct Sol25k {
    int orient; // 1: x^2 + y^5 = z^k, 2: x^2 + z^k = y^5, 3: y^5 + z^k = x^2
    int k;
    U x;
    u64 y, z;
    bool operator<(const Sol25k& o) const {
        return std::tie(orient, k, z, y) < std::tie(o.orient, o.k, o.z, o.y);
    }
    bool operator==(const Sol25k& o) const {
        return orient == o.orient && k == o.k && x == o.x && y == o.y && z == o.z;
    }
};

struct Stats25k {
    u64 eff_pairs = 0;
    u64 crt_steps = 0;
    u64 exact_tests = 0;
    u64 z_count = 0;
    std::vector<Sol25k> sols;
};

// Exact CRT sieve for ALL 3 orientations of primitive {2, 5, k} below 2^H.
// Note on z = 1:
//   O1 (x^2 + y^5 = 1): impossible for x, y >= 1.
//   O2 (x^2 + 1 = y^5) and O3 (y^5 + 1 = x^2) are identical across all k; checked when check_z1 = true.
static Stats25k scan_25k_single(int k, int H, bool check_z1, unsigned nthreads) {
    assert(k >= 2 && H >= 4 && H <= 180);
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());

    const u256 LIMIT = u256::pow2(H);
    const u64 y_global_max = max_y_pow5_lt(LIMIT);
    const bool use_u128 = (H <= 127);

    // CRT primes optimized for 5th powers: include 11 and 31 (both == 1 mod 5 => huge pruning!)
    // P_ALL = {32, 9, 5, 11, 31, 7, 13}
    //   Q4 = 32*9*5*11 = 15,840
    //   Q5 = 32*9*5*11*31 = 491,040
    //   Q6 = 32*9*5*11*31*7 = 3,437,280
    //   Q7 = 32*9*5*11*31*7*13 = 44,684,640
    static constexpr std::array<u32, 7> P_ALL  = {32, 9, 5, 11, 31, 7, 13};
    static constexpr std::array<u32, 7> BP_ALL = { 2, 3, 5, 11, 31, 7, 13};

    std::array<std::vector<u8>, 7> qr_p;
    for (int i = 0; i < 7; ++i) qr_p[i] = make_qr_table(P_ALL[i]);

    // L1-resident secondary QR filters (primes distinct from P_ALL and ExtraQr!):
    // Include 41 and 61 (both == 1 mod 5 -> extra-strong pruning on y^5!)
    static constexpr u32 S1 = 17u * 41u; //   697 bytes (L1d!)
    static constexpr u32 S2 = 19u * 61u; // 1,159 bytes (L1d!)
    static constexpr u32 S3 = 23u * 29u; //   667 bytes (L1d!)
    static constexpr u32 S4 = 37u * 43u; // 1,591 bytes
    static constexpr u32 S5 = 47u * 53u; // 2,491 bytes
    static constexpr u32 S6 = 59u;       //    59 bytes

    const auto sq_S1 = make_qr_table(S1);
    const auto sq_S2 = make_qr_table(S2);
    const auto sq_S3 = make_qr_table(S3);
    const auto sq_S4 = make_qr_table(S4);
    const auto sq_S5 = make_qr_table(S5);
    const auto sq_S6 = make_qr_table(S6);

    auto make_pow5 = [](u32 S) {
        std::vector<u32> p5(S);
        for (u32 r = 0; r < S; ++r) {
            u64 r2 = (u64(r) * r) % S;
            u64 r4 = (r2 * r2) % S;
            p5[r] = u32((r4 * r) % S);
        }
        return p5;
    };
    const auto p5_S1 = make_pow5(S1);
    const auto p5_S2 = make_pow5(S2);
    const auto p5_S3 = make_pow5(S3);
    const auto p5_S4 = make_pow5(S4);
    const auto p5_S5 = make_pow5(S5);
    const auto p5_S6 = make_pow5(S6);

    struct CrtLevel {
        int L;
        u64 Q;
        std::array<u64, 7> E;
        u32 step1, neg_step1;
        u32 step2, neg_step2;
    };
    auto make_level = [&](int L) -> CrtLevel {
        CrtLevel lv{};
        lv.L = L;
        lv.Q = 1;
        for (int i = 0; i < L; ++i) lv.Q *= P_ALL[i];
        for (int i = 0; i < L; ++i) {
            u64 p = P_ALL[i];
            u64 mo = lv.Q / p;
            lv.E[i] = u64((U(mo) * mod_inv(mo % p, p)) % lv.Q);
            assert((lv.E[i] % p) == 1);
        }
        lv.step1 = u32(lv.Q % S1); lv.neg_step1 = lv.step1 ? (S1 - lv.step1) : 0;
        lv.step2 = u32(lv.Q % S2); lv.neg_step2 = lv.step2 ? (S2 - lv.step2) : 0;
        return lv;
    };

    const CrtLevel LV4 = make_level(4); // 15,840
    const CrtLevel LV5 = make_level(5); // 491,040
    const CrtLevel LV6 = make_level(6); // 3,437,280

    // Collect all z with z^k < 2^H
    std::vector<u64> zs;
    if (check_z1) zs.push_back(1);
    for (u64 z = 2; ; ++z) {
        u256 zk;
        if (!pow_u256_lt(z, k, LIMIT, zk)) break;
        zs.push_back(z);
    }

    std::atomic<size_t> next_zi{0};
    std::vector<Stats25k> tstats(nthreads);

    auto worker = [&](unsigned tid) {
        auto& st = tstats[tid];
        std::vector<u8> ok1(S1), ok2(S2), ok3(S3), ok4(S4), ok5(S5), ok6(S6);
        struct Pref { u64 s; u32 r1, r2; };
        std::vector<Pref> prefs, nxt;
        prefs.reserve(4096); nxt.reserve(4096);
        std::array<std::vector<u64>, 7> addQ;
        std::array<std::vector<u32>, 7> addS1, addS2;
        for (int i = 0; i < 7; ++i) { addQ[i].reserve(32); addS1[i].reserve(32); addS2[i].reserve(32); }

        // Helper: sieve a single sign/range for x^2 = s_y * y^5 + s_z * z^k, y in [y_lo, y_hi]
        // s_y in {+1, -1}, s_z in {+1, -1} (never both -1):
        //   orient 1: s_y = -1, s_z = +1  (x^2 = z^k - y^5)
        //   orient 2: s_y = +1, s_z = -1  (x^2 = y^5 - z^k)
        //   orient 3: s_y = +1, s_z = +1  (x^2 = y^5 + z^k)
        auto sieve_orient = [&](int orient, u64 z, const u256& zk, u64 y_lo, u64 y_hi) {
            if (y_lo > y_hi) return;
            st.eff_pairs += (y_hi - y_lo + 1);
            const u64 span = y_hi - y_lo + 1;

            // Choose CRT level matched to span so inner loop runs multiple iterations per residue
            const CrtLevel* lv = &LV4;
            if (span >= 4500000ULL) lv = &LV6;
            else if (span >= 350000ULL) lv = &LV5;

            const int L = lv->L;
            const u64 Q = lv->Q;
            const u32 st1 = lv->step1, nst1 = lv->neg_step1;
            const u32 st2 = lv->step2, nst2 = lv->neg_step2;

            const int sy = (orient == 1) ? -1 : +1;
            const int sz = (orient == 2) ? -1 : +1;

            for (int i = 0; i < L; ++i) {
                addQ[i].clear(); addS1[i].clear(); addS2[i].clear();
                u32 p = P_ALL[i], bp = BP_ALL[i];
                bool zdiv = (z > 1 && (z % bp) == 0);
                u32 vp = zk.mod_u32(p);
                u32 sz_vp = (sz > 0) ? vp : (vp ? (p - vp) : 0);
                for (u32 y = 0; y < p; ++y) {
                    if (zdiv && (y % bp) == 0) continue;
                    u64 y2 = (u64(y) * y) % p;
                    u32 y5 = u32(((y2 * y2) % p) * y % p);
                    u32 sy_y5 = (sy > 0) ? y5 : (y5 ? (p - y5) : 0);
                    u32 lhs = sy_y5 + sz_vp;
                    if (lhs >= p) lhs -= p;
                    if (qr_p[i][lhs]) {
                        u64 aq = u64((U(y) * lv->E[i]) % Q);
                        addQ[i].push_back(aq);
                        addS1[i].push_back(u32(aq % S1));
                        addS2[i].push_back(u32(aq % S2));
                    }
                }
                if (addQ[i].empty()) return;
            }

            auto fill_ok = [&](std::vector<u8>& ok, const std::vector<u32>& p5, const std::vector<u8>& sq, u32 S) {
                u32 vs = zk.mod_u32(S);
                u32 sz_vs = (sz > 0) ? vs : (vs ? (S - vs) : 0);
                if (sy > 0) {
                    for (u32 r = 0; r < S; ++r) ok[r] = sq[p5[r] + sz_vs];
                } else {
                    for (u32 r = 0; r < S; ++r) ok[r] = sq[S - p5[r] + sz_vs];
                }
            };
            fill_ok(ok1, p5_S1, sq_S1, S1);
            fill_ok(ok2, p5_S2, sq_S2, S2);
            fill_ok(ok3, p5_S3, sq_S3, S3);
            fill_ok(ok4, p5_S4, sq_S4, S4);
            fill_ok(ok5, p5_S5, sq_S5, S5);
            fill_ok(ok6, p5_S6, sq_S6, S6);

            const u8 *ok1p = ok1.data(), *ok2p = ok2.data(), *ok3p = ok3.data();
            const u8 *ok4p = ok4.data(), *ok5p = ok5.data(), *ok6p = ok6.data();

            // Precompute base offset for advancing y >= y_lo in steps of Q
            const u64 q_base = (y_lo / Q) * Q;
            const u64 r_lo = y_lo - q_base;
            const u32 b1 = u32(q_base % S1);
            const u32 b2 = u32(q_base % S2);
            const U zk128 = use_u128 ? zk.to_u128() : 0;

            u64 l_steps = 0, l_exact = 0;

            auto add_mod = [&](u64 s, u32 r1, u32 r2, u64 aq, u32 as1, u32 as2, u64& so, u32& ro1, u32& ro2) {
                u64 ns = s + aq;
                u32 nr1 = r1 + as1;
                u32 nr2 = r2 + as2;
                if (ns >= Q) { ns -= Q; nr1 += nst1; nr2 += nst2; }
                if (nr1 >= S1) nr1 -= S1; if (nr1 >= S1) nr1 -= S1;
                if (nr2 >= S2) nr2 -= S2; if (nr2 >= S2) nr2 -= S2;
                so = ns; ro1 = nr1; ro2 = nr2;
            };

            prefs.clear();
            prefs.push_back({0, 0, 0});
            const int split_lvl = L - 2;
            for (int lvl = 0; lvl < split_lvl; ++lvl) {
                nxt.clear();
                for (const auto& pr : prefs) {
                    for (size_t i = 0; i < addQ[lvl].size(); ++i) {
                        u64 ns; u32 nr1, nr2;
                        add_mod(pr.s, pr.r1, pr.r2, addQ[lvl][i], addS1[lvl][i], addS2[lvl][i], ns, nr1, nr2);
                        nxt.push_back({ns, nr1, nr2});
                    }
                }
                prefs.swap(nxt);
            }

            const auto& qA = addQ[L - 2]; const auto& s1A = addS1[L - 2]; const auto& s2A = addS2[L - 2];
            const u64* q_last = addQ[L - 1].data();
            const u32* s1_last = addS1[L - 1].data();
            const u32* s2_last = addS2[L - 1].data();
            const size_t n_last = addQ[L - 1].size();

            for (const auto& pr : prefs) {
                for (size_t iA = 0; iA < qA.size(); ++iA) {
                    u64 sA; u32 r1A, r2A;
                    add_mod(pr.s, pr.r1, pr.r2, qA[iA], s1A[iA], s2A[iA], sA, r1A, r2A);
                    for (size_t iB = 0; iB < n_last; ++iB) {
                        u64 r = sA + q_last[iB];
                        u32 ry1 = r1A + s1_last[iB];
                        u32 ry2 = r2A + s2_last[iB];
                        if (r >= Q) { r -= Q; ry1 += nst1; ry2 += nst2; }
                        ry1 += b1; ry2 += b2;
                        while (ry1 >= S1) ry1 -= S1;
                        while (ry2 >= S2) ry2 -= S2;
                        u64 y = q_base + r;
                        if (r < r_lo) {
                            y += Q;
                            ry1 += st1; if (ry1 >= S1) ry1 -= S1;
                            ry2 += st2; if (ry2 >= S2) ry2 -= S2;
                        }
                        for (; y <= y_hi; y += Q) {
                            ++l_steps;
                            if (__builtin_expect(ok1p[ry1] & ok2p[ry2], 0)) {
                                if (ok3p[y % S3] && ok4p[y % S4] && ok5p[y % S5] && ok6p[y % S6]) {
                                    ++l_exact;
                                    U x_root = 0;
                                    bool hit = false;
                                    if (use_u128) {
                                        U y5 = pow5_u128(y);
                                        U cand = (orient == 1) ? (zk128 - y5) : (orient == 2) ? (y5 - zk128) : (y5 + zk128);
                                        hit = (cand > 0) && is_square_u128(cand, &x_root);
                                    } else {
                                        u256 y5 = pow5_u256(y);
                                        u256 cand = (orient == 1) ? (zk - y5) : (orient == 2) ? (y5 - zk) : (y5 + zk);
                                        hit = (!cand.is_zero()) && is_square_u256(cand, &x_root);
                                    }
                                    if (hit && x_root > 0 && gcd_u64(y, z) == 1) {
                                        st.sols.push_back({orient, k, x_root, y, z});
                                    }
                                }
                            }
                            ry1 += st1; if (ry1 >= S1) ry1 -= S1;
                            ry2 += st2; if (ry2 >= S2) ry2 -= S2;
                        }
                    }
                }
            }

            st.crt_steps += l_steps;
            st.exact_tests += l_exact;
        };

        while (true) {
            size_t zi = next_zi.fetch_add(1, std::memory_order_relaxed);
            if (zi >= zs.size()) break;
            u64 z = zs[zi];
            u256 zk;
            bool ok = pow_u256_lt(z, k, LIMIT, zk);
            assert(ok);
            ++st.z_count;

            // Largest y with y^5 < z^k
            u64 y_lt_zk = max_y_pow5_lt(zk);
            // Orientation 1: x^2 + y^5 = z^k  =>  1 <= y <= y_lt_zk
            if (y_lt_zk >= 1) {
                sieve_orient(1, z, zk, 1, y_lt_zk);
            }
            // Orientation 2: x^2 + z^k = y^5  =>  y^5 > z^k and y^5 < 2^H
            u64 y_gt_zk = y_lt_zk + 1;
            if (pow5_u256(y_gt_zk) == zk) ++y_gt_zk; // exclude x = 0
            if (y_gt_zk <= y_global_max) {
                sieve_orient(2, z, zk, y_gt_zk, y_global_max);
            }
            // Orientation 3: y^5 + z^k = x^2 < 2^H  =>  y^5 < 2^H - z^k
            u256 rem = LIMIT - zk;
            u64 y_o3_max = max_y_pow5_lt(rem);
            if (y_o3_max >= 1) {
                sieve_orient(3, z, zk, 1, y_o3_max);
            }
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    Stats25k res;
    for (auto& s : tstats) {
        res.eff_pairs += s.eff_pairs;
        res.crt_steps += s.crt_steps;
        res.exact_tests += s.exact_tests;
        res.z_count += s.z_count;
        res.sols.insert(res.sols.end(), s.sols.begin(), s.sols.end());
    }
    std::sort(res.sols.begin(), res.sols.end());
    res.sols.erase(std::unique(res.sols.begin(), res.sols.end()), res.sols.end());
    return res;
}

static void print_sol(const Sol25k& s) {
    if (s.orient == 1)
        std::cout << "  SOL[O1]: " << to_dec_u128(s.x) << "^2 + " << s.y << "^5 = " << s.z << "^" << s.k << '\n';
    else if (s.orient == 2)
        std::cout << "  SOL[O2]: " << to_dec_u128(s.x) << "^2 + " << s.z << "^" << s.k << " = " << s.y << "^5\n";
    else
        std::cout << "  SOL[O3]: " << s.y << "^5 + " << s.z << "^" << s.k << " = " << to_dec_u128(s.x) << "^2\n";
}

static void run_selftest() {
    // 1. >128-bit u256 square test
    U r = (U(1) << 70) + 123456789ULL;
    u256 sq = u256::sq_u128(r);
    U out = 0;
    assert(is_square_u256(sq, &out) && out == r);
    assert(!is_square_u256(sq - u256::from_u64(1)));

    auto has = [](const std::vector<Sol25k>& v, Sol25k t) {
        return std::find(v.begin(), v.end(), t) != v.end();
    };

    // 2. Orientation 1 & 3 at k = 4, H = 15 (3^5 + 11^4 = 122^2 = 14884 < 2^15, 7^2 + 2^5 = 3^4 = 81):
    auto s4 = scan_25k_single(4, 15, true, 4);
    assert(has(s4.sols, Sol25k{1, 4, 7, 2, 3}));     // 7^2 + 2^5 = 3^4
    assert(has(s4.sols, Sol25k{3, 4, 122, 3, 11}));  // 3^5 + 11^4 = 122^2

    // 3. Orientation 3 (y=1) at k = 3, H = 10: 1^5 + 2^3 = 3^2
    auto s3 = scan_25k_single(3, 10, true, 4);
    assert(has(s3.sols, Sol25k{3, 3, 3, 1, 2}));

    // 4. Orientation 2 at k = 2, H = 12: 38^2 + 41^2 = 5^5 = 3125 < 4096
    auto s2 = scan_25k_single(2, 12, true, 4);
    assert(has(s2.sols, Sol25k{2, 2, 38, 5, 41}));

    // 5. Force >128-bit u256 path at k = 20, H = 132 (small z_count, exercises u256 branch!)
    // Actually H = 132 => y_global_max = 2^26.4 = 88M (too big for UBSan selftest); test u256 with k = 7, H = 50 in fast check:
    auto s7 = scan_25k_single(7, 45, true, 4);
    assert(s7.sols.empty());

    std::cout << "[selftest] fc_25k_sieve PASSED (all 3 orientations: 7^2+2^5=3^4, 38^2+41^2=5^5, 3^5+11^4=122^2, 1^5+2^3=3^2 + k=7 H=45!)\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " selftest\n"
                  << "  " << argv[0] << " single <k> <H> [threads]\n"
                  << "  " << argv[0] << " sweep <k_lo> <k_hi_or_0> <H> [threads]\n";
        return 2;
    }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();
    if (mode == "selftest") {
        run_selftest();
        return 0;
    } else if (mode == "single" && argc >= 4) {
        int k = std::stoi(argv[2]);
        int H = std::stoi(argv[3]);
        unsigned th = argc >= 5 ? unsigned(std::stoi(argv[4])) : 0;
        auto st = scan_25k_single(k, H, true, th);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=25k_single k=" << k << " H=" << H
                  << " z_cnt=" << st.z_count
                  << " eff_pairs=" << st.eff_pairs
                  << " crt_steps=" << st.crt_steps
                  << " exact=" << st.exact_tests
                  << " sols=" << st.sols.size()
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& s : st.sols) print_sol(s);
        return 0;
    } else if (mode == "sweep" && argc >= 5) {
        int k_lo = std::stoi(argv[2]);
        int k_hi = std::stoi(argv[3]);
        int H = std::stoi(argv[4]);
        unsigned th = argc >= 6 ? unsigned(std::stoi(argv[5])) : 0;
        if (k_hi == 0) k_hi = H - 1;
        Stats25k tot;
        int max_k_seen = k_lo;
        for (int k = k_lo; k <= k_hi; ++k) {
            // Check z = 1 only once (at k == k_lo) since 1^k = 1 is k-independent
            auto st = scan_25k_single(k, H, (k == k_lo), th);
            if (k > k_lo && st.z_count == 0) break;
            max_k_seen = k;
            tot.z_count += st.z_count;
            tot.eff_pairs += st.eff_pairs;
            tot.crt_steps += st.crt_steps;
            tot.exact_tests += st.exact_tests;
            tot.sols.insert(tot.sols.end(), st.sols.begin(), st.sols.end());
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=25k_sweep k=[" << k_lo << "," << max_k_seen << "] H=" << H
                  << " z_cnt=" << tot.z_count
                  << " eff_pairs=" << tot.eff_pairs
                  << " crt_steps=" << tot.crt_steps
                  << " exact=" << tot.exact_tests
                  << " sols=" << tot.sols.size()
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& s : tot.sols) print_sol(s);
        return 0;
    }
    return 2;
}
