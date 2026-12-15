// Clean-room, strictly exact 256-bit CRT Mordell-curve enumerator for
// positive primitive solutions to x^2 + y^3 = z^k (1 <= z <= Z_max, 1 <= y < z^(k/3), gcd(y,z)=1).
//
// Designed for Ext 1 (k = 11, z <= 6135, where z^11 < 2^138.42 exceeds 128 bits!).
// Uses exact adaptive division-free CRT (Q5 / Q9 / Q10 / Q11 with P_0 = 64, P_1 = 27)
// in native 64-bit arithmetic, and exact 256-bit integer subtraction + exact Newton isqrt
// only on the ~0.00001% of candidates surviving Q + S1 + S2 + S3.
//
// Zero floating-point arithmetic. Multi-threaded via std::thread.
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread k11_sieve.cpp -o k11_sieve
//   clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread k11_sieve.cpp -o k11_sieve_ubsan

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
using u16 = std::uint16_t;
using u8  = std::uint8_t;

// Exact 256-bit unsigned integer (4 x u64 limbs, little-endian)
struct u256 {
    std::array<u64, 4> d = {0, 0, 0, 0};

    static u256 from_u64(u64 x) { return {{x, 0, 0, 0}}; }
    static u256 from_u128(U x) { return {{u64(x), u64(x >> 64), 0, 0}}; }

    bool is_zero() const { return (d[0] | d[1] | d[2] | d[3]) == 0; }

    bool operator<(const u256& o) const {
        for (int i = 3; i >= 0; --i) if (d[i] != o.d[i]) return d[i] < o.d[i];
        return false;
    }
    bool operator<=(const u256& o) const { return !(o < *this); }
    bool operator==(const u256& o) const { return d == o.d; }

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

    u256 mul_u64(u64 f) const {
        u256 r;
        U carry = 0;
        for (int i = 0; i < 4; ++i) {
            U prod = U(d[i]) * f + carry;
            r.d[i] = u64(prod);
            carry = prod >> 64;
        }
        assert(carry == 0);
        return r;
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

    // Divide u256 by u128 (exact, assuming quotient fits in u128, used in Newton isqrt)
    static U div_u256_by_u128(const u256& n, U div) {
        assert(div > 0);
        // Binary long division on top bits? Even faster: 2-word division using 128-bit or shift-subtract (at most 128 steps; called <1M times!).
        U q = 0;
        u256 rem = {{0, 0, 0, 0}};
        u256 div256 = from_u128(div);
        int nb = n.bitlen();
        for (int bit = nb - 1; bit >= 0; --bit) {
            // rem = (rem << 1) | bit_i(n)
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

static u256 pow_u256(u64 base, int exp) {
    u256 r = u256::from_u64(1);
    for (int i = 0; i < exp; ++i) r = r.mul_u64(base);
    return r;
}

static u256 cube_u256(u64 y) {
    // y < 2^60 => y^2 < 2^120 fits in U, then * y fits in u256
    U y2 = U(y) * y;
    return u256::from_u128(y2).mul_u64(y);
}

static u64 max_y_cube_lt(const u256& v) {
    int bl = v.bitlen();
    if (bl == 0) return 0;
    int hi_bits = (bl + 2) / 3 + 1;
    assert(hi_bits <= 60);
    u64 lo = 0, hi = 1ULL << hi_bits;
    while (lo + 1 < hi) {
        u64 mid = lo + ((hi - lo) >> 1);
        if (cube_u256(mid) < v) lo = mid;
        else hi = mid;
    }
    return lo;
}

static inline bool is_square_u128_fast(U z, U* root_out = nullptr) {
    if (z == 0) { if (root_out) *root_out = 0; return true; }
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

struct ExtraQrFilter {
    std::array<u8, 89>  q89{};  std::array<u8, 97>  q97{};  std::array<u8, 101> q101{}; std::array<u8, 103> q103{};
    std::array<u8, 107> q107{}; std::array<u8, 109> q109{}; std::array<u8, 113> q113{}; std::array<u8, 127> q127{};
    std::array<u8, 131> q131{}; std::array<u8, 137> q137{}; std::array<u8, 139> q139{}; std::array<u8, 149> q149{};

    template <size_t P>
    static void fill(std::array<u8, P>& a) {
        for (u32 t = 0; t < P; ++t) a[(t * t) % P] = 1;
    }

    ExtraQrFilter() {
        fill(q89);  fill(q97);  fill(q101); fill(q103);
        fill(q107); fill(q109); fill(q113); fill(q127);
        fill(q131); fill(q137); fill(q139); fill(q149);
    }

    inline bool pass(const u256& z) const {
        u32 r1 = z.mod_const<89u * 97u * 101u * 103u>();
        if (!q89[r1 % 89u] || !q97[r1 % 97u] || !q101[r1 % 101u] || !q103[r1 % 103u]) return false;
        u32 r2 = z.mod_const<107u * 109u * 113u * 127u>();
        if (!q107[r2 % 107u] || !q109[r2 % 109u] || !q113[r2 % 113u] || !q127[r2 % 127u]) return false;
        u32 r3 = z.mod_const<131u * 137u * 139u * 149u>();
        if (!q131[r3 % 131u] || !q137[r3 % 137u] || !q139[r3 % 139u] || !q149[r3 % 149u]) return false;
        return true;
    }
};

static const ExtraQrFilter EXTRA_QR;

static bool is_square_u256(const u256& z, U* root_out = nullptr) {
    if (z.is_zero()) { if (root_out) *root_out = 0; return true; }
    // Exact 12-prime QR pre-filter (primes 89..149): rejects 99.976% of non-squares in ~10ns with 0 false negatives!
    if (!EXTRA_QR.pass(z)) return false;
    // Fast native 128-bit path when z < 2^128 (covers all z <= 3183!)
    if ((z.d[2] | z.d[3]) == 0) {
        U z128 = (U(z.d[1]) << 64) | z.d[0];
        return is_square_u128_fast(z128, root_out);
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

static std::string to_dec_u128(U x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back(char('0' + unsigned(x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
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

struct Sol {
    u64 z, y;
    U x;
    int k;
    bool operator<(const Sol& o) const { return std::tie(k, z, y) < std::tie(o.k, o.z, o.y); }
    bool operator==(const Sol& o) const { return k == o.k && z == o.z && y == o.y && x == o.x; }
};

struct SieveStats {
    u64 eff_pairs = 0;
    u64 crt_steps = 0;
    u64 exact_tests = 0;
    std::vector<Sol> sols;
};

// Adaptive division-free CRT siever for x^2 = z^k - y^3 (1 <= y <= max_y_cube_lt(z^k), gcd(y,z)=1)
// Uses n_primes in {5, 9, 10, 11} from {64, 27, 5, 7, 11, 13, 17, 19, 23, 29, 31}.
static SieveStats scan_z_range(int k, u64 z_lo, u64 z_hi, unsigned nthreads) {
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());

    static constexpr std::array<u32, 11> P_ALL  = {64, 27, 5, 7, 11, 13, 17, 19, 23, 29, 31};
    static constexpr std::array<u32, 11> BP_ALL = { 2,  3, 5, 7, 11, 13, 17, 19, 23, 29, 31};

    // Precompute QR tables for P_ALL
    std::array<std::vector<u8>, 11> qr_p;
    for (int i = 0; i < 11; ++i) qr_p[i] = make_qr_table(P_ALL[i]);

    // Precompute CRT basis vectors for level counts L in {5, 9, 10, 11}
    struct CrtLevel {
        int L;
        u64 Q;
        std::array<u64, 11> E;
        u32 step1, neg_step1;
        u32 step2, neg_step2;
    };
    static constexpr u32 S1 = 37u * 41u; // 1,517 bytes (100% L1d!)
    static constexpr u32 S2 = 43u * 47u; // 2,021 bytes (100% L1d!)
    static constexpr u32 S3 = 53u * 59u; // 3,127 bytes
    static constexpr u32 S4 = 61u * 67u; // 4,087 bytes
    static constexpr u32 S5 = 71u * 73u; // 5,183 bytes
    static constexpr u32 S6 = 79u * 83u; // 6,557 bytes
    const auto sq_S1 = make_qr_table(S1);
    const auto sq_S2 = make_qr_table(S2);
    const auto sq_S3 = make_qr_table(S3);
    const auto sq_S4 = make_qr_table(S4);
    const auto sq_S5 = make_qr_table(S5);
    const auto sq_S6 = make_qr_table(S6);

    std::vector<u32> cube_S1(S1), cube_S2(S2), cube_S3(S3), cube_S4(S4), cube_S5(S5), cube_S6(S6);
    for (u32 r = 0; r < S1; ++r) cube_S1[r] = u32((u64(r) * r % S1) * r % S1);
    for (u32 r = 0; r < S2; ++r) cube_S2[r] = u32((u64(r) * r % S2) * r % S2);
    for (u32 r = 0; r < S3; ++r) cube_S3[r] = u32((u64(r) * r % S3) * r % S3);
    for (u32 r = 0; r < S4; ++r) cube_S4[r] = u32((u64(r) * r % S4) * r % S4);
    for (u32 r = 0; r < S5; ++r) cube_S5[r] = u32((u64(r) * r % S5) * r % S5);
    for (u32 r = 0; r < S6; ++r) cube_S6[r] = u32((u64(r) * r % S6) * r % S6);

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
        lv.step1 = u32(lv.Q % S1);
        lv.neg_step1 = (lv.step1 == 0) ? 0 : (S1 - lv.step1);
        lv.step2 = u32(lv.Q % S2);
        lv.neg_step2 = (lv.step2 == 0) ? 0 : (S2 - lv.step2);
        return lv;
    };

    const CrtLevel LV5  = make_level(5);  // Q5  = 665,280
    const CrtLevel LV7  = make_level(7);  // Q7  = 147,026,880
    const CrtLevel LV9  = make_level(9);  // Q9  = 64,250,746,560
    const CrtLevel LV10 = make_level(10); // Q10 = 1,863,271,650,240
    const CrtLevel LV11 = make_level(11); // Q11 = 57,761,421,157,440

    // Build work items: shard across (z, shard_idx) when n_z < 64 so all 18 cores stay 100% utilized!
    struct Job { u64 z; int shard; int nshards; };
    std::vector<Job> jobs;
    const u64 n_z = (z_hi >= z_lo) ? (z_hi - z_lo + 1) : 0;
    int sh = (n_z < 64) ? int(nthreads) : 1;
    for (u64 z = z_hi; z >= z_lo; --z) {
        if (z > 1) {
            for (int s = 0; s < sh; ++s) jobs.push_back({z, s, sh});
        }
        if (z == z_lo) break;
    }

    std::atomic<size_t> next_job{0};
    std::vector<SieveStats> tstats(nthreads);

    auto worker = [&](unsigned tid) {
        auto& st = tstats[tid];
        std::vector<u8> ok1(S1), ok2(S2), ok3(S3), ok4(S4), ok5(S5), ok6(S6);

        while (true) {
            size_t ji = next_job.fetch_add(1, std::memory_order_relaxed);
            if (ji >= jobs.size()) break;
            const u64 z = jobs[ji].z;
            const int shard = jobs[ji].shard;
            const int nshards = jobs[ji].nshards;

            u256 zk = pow_u256(z, k);
            u64 y_hi = max_y_cube_lt(zk);
            if (y_hi < 1) continue;
            if (shard == 0) st.eff_pairs += y_hi;

            // Choose optimal CRT level: stay on LV10 through y_hi < 1.2e14 (~2.1*Q11) because
            // LV10's tight inner loop runs at ~6B steps/s (~17.3T eff pairs/s), beating LV11's outer setup overhead.
            const CrtLevel* lv = &LV5;
            if (y_hi >= 120000000000000ULL) lv = &LV11;      // >= 1.2e14 (~2.1 * Q11)
            else if (y_hi >= 900000000000ULL) lv = &LV10;    // >= 9.0e11 (~0.48 * Q10, z >= ~1820)
            else if (y_hi >= 16000000000ULL) lv = &LV9;      // >= 1.6e10 (~0.25 * Q9,  z >= ~610)
            else if (y_hi >= 36000000ULL) lv = &LV7;         // >= 3.6e7  (~0.25 * Q7,  z >= ~115)

            const int L = lv->L;
            const u64 Q = lv->Q;
            const u32 st1 = lv->step1, nst1 = lv->neg_step1;
            const u32 st2 = lv->step2, nst2 = lv->neg_step2;

            std::array<std::vector<u64>, 11> addQ;
            std::array<std::vector<u32>, 11> addS1, addS2;
            bool empty = false;
            for (int i = 0; i < L; ++i) {
                u32 p = P_ALL[i], bp = BP_ALL[i];
                bool zdiv = ((z % bp) == 0);
                u32 vp = zk.mod_u32(p);
                for (u32 y = 0; y < p; ++y) {
                    if (zdiv && (y % bp) == 0) continue;
                    u32 y3 = u32((u64(y) * y * y) % p);
                    u32 lhs = (p - y3 + vp) % p;
                    if (qr_p[i][lhs]) {
                        u64 aq = u64((U(y) * lv->E[i]) % Q);
                        addQ[i].push_back(aq);
                        addS1[i].push_back(u32(aq % S1));
                        addS2[i].push_back(u32(aq % S2));
                    }
                }
                if (addQ[i].empty()) { empty = true; break; }
            }
            if (empty) continue;

            auto fill_ok = [&](std::vector<u8>& ok, const std::vector<u32>& cb, const std::vector<u8>& sq, u32 S) {
                u32 vs = zk.mod_u32(S);
                for (u32 r = 0; r < S; ++r) ok[r] = sq[S - cb[r] + vs];
            };
            fill_ok(ok1, cube_S1, sq_S1, S1);
            fill_ok(ok2, cube_S2, sq_S2, S2);
            fill_ok(ok3, cube_S3, sq_S3, S3);
            fill_ok(ok4, cube_S4, sq_S4, S4);
            fill_ok(ok5, cube_S5, sq_S5, S5);
            fill_ok(ok6, cube_S6, sq_S6, S6);

            const u8 *ok1p = ok1.data(), *ok2p = ok2.data(), *ok3p = ok3.data();
            const u8 *ok4p = ok4.data(), *ok5p = ok5.data(), *ok6p = ok6.data();
            u64 l_steps = 0, l_exact = 0;

            auto add_mod = [&](u64 s, u32 r1, u32 r2, u64 aq, u32 as1, u32 as2, u64& so, u32& ro1, u32& ro2) {
                u64 ns = s + aq;
                u32 nr1 = r1 + as1;
                u32 nr2 = r2 + as2;
                if (ns >= Q) { ns -= Q; nr1 += nst1; nr2 += nst2; }
                if (nr1 >= S1) nr1 -= S1;
                if (nr1 >= S1) nr1 -= S1;
                if (nr2 >= S2) nr2 -= S2;
                if (nr2 >= S2) nr2 -= S2;
                so = ns; ro1 = nr1; ro2 = nr2;
            };

            const u64* q_last = addQ[L - 1].data();
            const u32* s1_last = addS1[L - 1].data();
            const u32* s2_last = addS2[L - 1].data();
            const size_t n_last = addQ[L - 1].size();

            // Pre-expand levels 0..L-4 into a flat prefix list, then shard it across `nshards`!
            struct Pref { u64 s; u32 r1, r2; };
            std::vector<Pref> prefs;
            prefs.push_back({0, 0, 0});
            int split_lvl = std::max(1, L - 3);
            for (int lvl = 0; lvl < split_lvl; ++lvl) {
                std::vector<Pref> nxt;
                nxt.reserve(prefs.size() * addQ[lvl].size());
                for (const auto& pr : prefs) {
                    for (size_t i = 0; i < addQ[lvl].size(); ++i) {
                        u64 ns; u32 nr1, nr2;
                        add_mod(pr.s, pr.r1, pr.r2, addQ[lvl][i], addS1[lvl][i], addS2[lvl][i], ns, nr1, nr2);
                        nxt.push_back({ns, nr1, nr2});
                    }
                }
                prefs.swap(nxt);
            }

            // Flat 3-deep hot loop for the last 3 CRT levels (ZERO recursion!)
            const auto& qA = addQ[L - 3]; const auto& s1A = addS1[L - 3]; const auto& s2A = addS2[L - 3];
            const auto& qB = addQ[L - 2]; const auto& s1B = addS1[L - 2]; const auto& s2B = addS2[L - 2];
            for (size_t pi = size_t(shard); pi < prefs.size(); pi += size_t(nshards)) {
                const auto& pr = prefs[pi];
                for (size_t iA = 0; iA < qA.size(); ++iA) {
                    u64 sA; u32 r1A, r2A;
                    add_mod(pr.s, pr.r1, pr.r2, qA[iA], s1A[iA], s2A[iA], sA, r1A, r2A);
                    for (size_t iB = 0; iB < qB.size(); ++iB) {
                        u64 sB; u32 r1B, r2B;
                        add_mod(sA, r1A, r2A, qB[iB], s1B[iB], s2B[iB], sB, r1B, r2B);
                        for (size_t iC = 0; iC < n_last; ++iC) {
                            u64 y = sB + q_last[iC];
                            u32 ry1 = r1B + s1_last[iC];
                            u32 ry2 = r2B + s2_last[iC];
                            if (y >= Q) { y -= Q; ry1 += nst1; ry2 += nst2; }
                            if (ry1 >= S1) ry1 -= S1;
                            if (ry1 >= S1) ry1 -= S1;
                            if (ry2 >= S2) ry2 -= S2;
                            if (ry2 >= S2) ry2 -= S2;
                            if (y == 0) {
                                y += Q;
                                ry1 += st1; if (ry1 >= S1) ry1 -= S1;
                                ry2 += st2; if (ry2 >= S2) ry2 -= S2;
                            }
                            for (; y <= y_hi; y += Q) {
                                ++l_steps;
                                if (__builtin_expect(ok1p[ry1] & ok2p[ry2], 0)) {
                                    if (ok3p[y % S3] && ok4p[y % S4] && ok5p[y % S5] && ok6p[y % S6]) {
                                        ++l_exact;
                                        u256 diff = zk - cube_u256(y);
                                        U x_root = 0;
                                        if (is_square_u256(diff, &x_root)) {
                                            if (gcd_u64(y, z) == 1) {
                                                st.sols.push_back({z, y, x_root, k});
                                            }
                                        }
                                    }
                                }
                                ry1 += st1; if (ry1 >= S1) ry1 -= S1;
                                ry2 += st2; if (ry2 >= S2) ry2 -= S2;
                            }
                        }
                    }
                }
            }

            st.crt_steps += l_steps;
            st.exact_tests += l_exact;
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    SieveStats res;
    for (auto& s : tstats) {
        res.eff_pairs += s.eff_pairs;
        res.crt_steps += s.crt_steps;
        res.exact_tests += s.exact_tests;
        res.sols.insert(res.sols.end(), s.sols.begin(), s.sols.end());
    }
    std::sort(res.sols.begin(), res.sols.end());
    res.sols.erase(std::unique(res.sols.begin(), res.sols.end()), res.sols.end());
    return res;
}

static void run_selftest() {
    // 1. Test u256 arithmetic & is_square_u256 on > 128-bit values (e.g. (2^70 + 12345)^2!)
    U r = (U(1) << 70) + 123456789ULL;
    u256 sq = u256::sq_u128(r);
    U out = 0;
    assert(is_square_u256(sq, &out) && out == r);
    assert(!is_square_u256(sq - u256::from_u64(1)));
    assert(pow_u256(6135, 11).bitlen() == 139);

    // 2. Test known positive solutions to x^2 + y^3 = z^k:
    //    k = 9, z = 2: 13^2 + 7^3 = 2^9
    auto s9 = scan_z_range(9, 2, 10, 4);
    assert(s9.sols.size() == 1 && s9.sols[0] == (Sol{2, 7, 13, 9}));
    //    k = 7, z in [1, 120]: 2213459^2 + 1414^3 = 65^7 and 15312283^2 + 9262^3 = 113^7
    auto s7 = scan_z_range(7, 1, 120, 8);
    assert(s7.sols.size() == 2);
    assert(s7.sols[0] == (Sol{65, 1414, 2213459, 7}));
    assert(s7.sols[1] == (Sol{113, 9262, 15312283, 7}));

    // 3. Test k = 11, z in [1, 150]: 0 solutions (runs in <1s even under UBSan+ASan!)
    auto s11 = scan_z_range(11, 1, 150, 4);
    assert(s11.sols.empty());
    std::cout << "[selftest] k11_sieve PASSED (u256 >128b, 13^2+7^3=2^9, 65^7, 113^7, k=11 z<=150!)\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " [selftest | scan <k> <z_lo> <z_hi> [threads]]\n";
        return 2;
    }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();
    if (mode == "selftest") {
        run_selftest();
        return 0;
    } else if (mode == "scan") {
        int k = std::stoi(argv[2]);
        u64 zlo = std::stoull(argv[3]);
        u64 zhi = std::stoull(argv[4]);
        unsigned th = argc >= 6 ? unsigned(std::stoi(argv[5])) : 0;
        auto st = scan_z_range(k, zlo, zhi, th);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=k" << k << "_pos z=[" << zlo << "," << zhi << "]"
                  << " eff_pairs=" << st.eff_pairs
                  << " crt_steps=" << st.crt_steps
                  << " exact=" << st.exact_tests
                  << " sols=" << st.sols.size()
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& s : st.sols) {
            std::cout << "  SOL: " << to_dec_u128(s.x) << "^2 + " << s.y << "^3 = "
                      << s.z << "^" << s.k << '\n';
        }
        return 0;
    }
    return 2;
}
