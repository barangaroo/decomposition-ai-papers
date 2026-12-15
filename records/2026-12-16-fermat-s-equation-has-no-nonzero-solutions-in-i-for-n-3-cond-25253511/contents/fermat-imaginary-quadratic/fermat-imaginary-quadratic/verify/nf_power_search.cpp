// Clean-room, strictly exact 128-bit coordinate / 256-bit norm C++17 enumerator for
// Fermat's Last Theorem, Beal, and Catalan equations over imaginary quadratic PIDs:
//   qi : Z[i]             (N(a + b*i)        = a^2 + b^2,      mu = {+-1, +-i},        |mu| = 4)
//   q2 : Z[sqrt(-2)]      (N(a + b*sqrt(-2)) = a^2 + 2*b^2,    mu = {+-1},             |mu| = 2)
//   q3 : Z[omega]         (N(a + b*omega)    = a^2 + ab + b^2, mu = {+-1, +-w, +-w^2}, |mu| = 6)
//   q7 : Z[(1+sqrt(-7))/2](N(a + b*tau)      = a^2 + ab + 2b^2,mu = {+-1},             |mu| = 2)
//
// Searches ALL coprime solutions u * A + v * B = C (equivalently u * A + B = w * C with
// canonical A, B, C mod mu_K and N(A) <= N(B) <= N(C) < 2^H_N) in:
//   - catalan <ring> <k_lo> <H_N> [threads]           : u*x^p + v*y^q = 1, p, q >= k_lo
//   - flt     <ring> <n_lo> <n_hi_or_0> <H_N> [th]    : u*x^n + v*y^n = z^n, n in [n_lo, n_hi]
//   - beal    <ring> <k_lo> <H_N> [threads]           : u*x^p + v*y^q = z^r, p, q, r >= k_lo
//
// Exact arithmetic throughout (zero floating-point). Supports H_N up to 240 bits
// (coordinates |re|, |im| < 2^121 fit strictly inside signed __int128).
//
// Compile:
//   clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread nf_power_search.cpp -o nf_power_search
//   clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread nf_power_search.cpp -o nf_power_search_ubsan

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

using I128 = __int128;
using U128 = unsigned __int128;
using i64  = std::int64_t;
using u64  = std::uint64_t;
using u32  = std::uint32_t;
using u8   = std::uint8_t;

enum class Ring { QI = 1, Q2 = 2, Q3 = 3, Q7 = 7 };

struct u256 {
    std::array<u64, 4> d = {0, 0, 0, 0};
    static u256 from_u64(u64 x) { return {{x, 0, 0, 0}}; }
    static u256 pow2(int H) {
        assert(H >= 0 && H < 256);
        u256 r; r.d[H / 64] = (1ULL << (H % 64)); return r;
    }
    bool operator<(const u256& o) const {
        for (int i = 3; i >= 0; --i) if (d[i] != o.d[i]) return d[i] < o.d[i];
        return false;
    }
    bool mul_u64_checked(u64 f, u256& out) const {
        u256 r; U128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            U128 p = U128(d[i]) * f + carry;
            r.d[i] = u64(p);
            carry = p >> 64;
        }
        if (carry != 0) return false;
        out = r;
        return true;
    }
};

static bool pow_u64_lt_u256(u64 base, int exp, const u256& limit, u256& out) {
    u256 r = u256::from_u64(1);
    for (int i = 0; i < exp; ++i) {
        if (!r.mul_u64_checked(base, r)) return false;
        if (!(r < limit)) return false;
    }
    out = r;
    return true;
}

static u64 max_norm_for_exp(int exp, int H_N) {
    // Largest integer M >= 1 such that M^exp < 2^H_N
    assert(exp >= 1 && H_N >= 1 && H_N <= 240);
    const u256 LIMIT = u256::pow2(H_N);
    int hi_bits = (H_N + exp - 1) / exp + 1;
    assert(hi_bits <= 62);
    u64 lo = 0, hi = 1ULL << hi_bits;
    u256 tmp;
    while (lo + 1 < hi) {
        u64 mid = lo + ((hi - lo) >> 1);
        if (pow_u64_lt_u256(mid, exp, LIMIT, tmp)) lo = mid;
        else hi = mid;
    }
    return lo;
}

static u64 isqrt_u64(u64 n) {
    if (n == 0) return 0;
    u64 x = 1ULL << ((64 - __builtin_clzll(n) + 1) / 2);
    while (true) {
        u64 y = (x + n / x) >> 1;
        if (y >= x) return x;
        x = y;
    }
}

struct Quad128 {
    I128 a = 0, b = 0;
    bool operator==(const Quad128& o) const { return a == o.a && b == o.b; }
    bool operator<(const Quad128& o) const { return (a != o.a) ? (a < o.a) : (b < o.b); }
};

struct Quad64 {
    i64 a = 0, b = 0;
    bool operator==(const Quad64& o) const { return a == o.a && b == o.b; }
};

static inline u64 norm64(Ring R, i64 a, i64 b) {
    I128 A = a, B = b;
    I128 n = 0;
    if (R == Ring::QI) n = A * A + B * B;
    else if (R == Ring::Q2) n = A * A + 2 * B * B;
    else if (R == Ring::Q3) n = A * A + A * B + B * B;
    else n = A * A + A * B + 2 * B * B; // Q7: tau^2 = tau - 2
    assert(n >= 0 && n <= I128(UINT64_MAX));
    return u64(n);
}

static inline Quad128 mul128(Ring R, const Quad128& x, const Quad128& y) {
    if (R == Ring::QI) {
        return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a};
    } else if (R == Ring::Q2) {
        return {x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a};
    } else if (R == Ring::Q3) {
        // omega^2 = omega - 1
        return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b};
    } else {
        // tau^2 = tau - 2
        return {x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b};
    }
}

static inline Quad128 pow128(Ring R, Quad64 base, int exp) {
    Quad128 r{1, 0}, b{base.a, base.b};
    int e = exp;
    while (e > 0) {
        if (e & 1) r = mul128(R, r, b);
        e >>= 1;
        if (e > 0) b = mul128(R, b, b);
    }
    return r;
}

static inline int num_units(Ring R) {
    return (R == Ring::QI) ? 4 : (R == Ring::Q3) ? 6 : 2;
}

// Multiply x by the k-th unit in mu_K (k in [0, num_units(R)))
static inline Quad128 mul_unit(Ring R, const Quad128& x, int k) {
    if (R == Ring::QI) {
        switch (k & 3) {
            case 0: return { x.a,  x.b}; //  1
            case 1: return {-x.b,  x.a}; //  i
            case 2: return {-x.a, -x.b}; // -1
            default:return { x.b, -x.a}; // -i
        }
    } else if (R == Ring::Q2 || R == Ring::Q7) {
        return (k & 1) ? Quad128{-x.a, -x.b} : x;
    } else {
        // 1, w, w^2=w-1, -1, -w, -w^2=1-w
        switch (k % 6) {
            case 0: return { x.a,        x.b};
            case 1: return {-x.b,        x.a + x.b};
            case 2: return {-x.a - x.b,  x.a};
            case 3: return {-x.a,       -x.b};
            case 4: return { x.b,       -x.a - x.b};
            default:return { x.a + x.b, -x.a};
        }
    }
}

// Canonicalize nonzero x modulo mu_K and return unit index u_idx such that
//   x == mul_unit(R, canon, u_idx)
static inline Quad128 canonicalize(Ring R, const Quad128& x, int* u_out = nullptr) {
    if (x.a == 0 && x.b == 0) {
        if (u_out) *u_out = 0;
        return {0, 0};
    }
    if (R == Ring::QI) {
        if (x.a > 0 && x.b >= 0) { if (u_out) *u_out = 0; return { x.a,  x.b}; }
        if (x.a <= 0 && x.b > 0) { if (u_out) *u_out = 1; return { x.b, -x.a}; } // x = i * (b, -a)
        if (x.a < 0 && x.b <= 0) { if (u_out) *u_out = 2; return {-x.a, -x.b}; } // x = -1 * (-a, -b)
        if (u_out) *u_out = 3;
        return {-x.b, x.a}; // x = -i * (-b, a)
    } else if (R == Ring::Q2 || R == Ring::Q7) {
        if (x.a > 0 || (x.a == 0 && x.b > 0)) { if (u_out) *u_out = 0; return x; }
        if (u_out) *u_out = 1;
        return {-x.a, -x.b};
    } else {
        // Unique sector: a > 0 && b >= 0
        I128 s = x.a + x.b;
        if (x.a > 0 && x.b >= 0)  { if (u_out) *u_out = 0; return { x.a,  x.b}; }
        if (x.a <= 0 && s > 0)    { if (u_out) *u_out = 1; return { s,   -x.a}; } // x = w * (a+b, -a)
        if (s <= 0 && x.b > 0)    { if (u_out) *u_out = 2; return { x.b, -s};   } // x = w^2 * (b, -a-b)
        if (x.a < 0 && x.b <= 0)  { if (u_out) *u_out = 3; return {-x.a, -x.b}; } // x = -1 * (-a, -b)
        if (x.a >= 0 && s < 0)    { if (u_out) *u_out = 4; return {-s,    x.a}; } // x = -w * (-a-b, a)
        if (u_out) *u_out = 5;
        return {-x.b, s}; // x = -w^2 * (-b, a+b)
    }
}

static inline i64 floor_div_i128(I128 num, I128 den) {
    assert(den > 0);
    I128 q = num / den;
    I128 r = num % den;
    if (r < 0) --q;
    return i64(q);
}

// Exact Euclidean GCD in Z[i], Z[sqrt(-2)], Z[omega], Z[(1+sqrt(-7))/2]
// Evaluates all 4 floor-cell corners around (P/D, Q/D) to guarantee strict norm descent
// (essential for Z[(1+sqrt(-7))/2] where naive coordinate rounding can hit norm ratio 1).
static bool is_coprime(Ring R, Quad64 x, Quad64 y) {
    while (y.a != 0 || y.b != 0) {
        u64 ny = norm64(R, y.a, y.b);
        I128 D = I128(ny);
        I128 P = 0, Q = 0;
        if (R == Ring::QI) {
            P = I128(x.a) * y.a + I128(x.b) * y.b;
            Q = I128(x.b) * y.a - I128(x.a) * y.b;
        } else if (R == Ring::Q2) {
            P = I128(x.a) * y.a + 2 * I128(x.b) * y.b;
            Q = I128(x.b) * y.a - I128(x.a) * y.b;
        } else if (R == Ring::Q3) {
            P = I128(x.a) * (y.a + y.b) + I128(x.b) * y.b;
            Q = I128(x.b) * y.a - I128(x.a) * y.b;
        } else {
            // Q7: conj(ya + yb*tau) = (ya + yb) - yb*tau
            P = I128(x.a) * (y.a + y.b) + 2 * I128(x.b) * y.b;
            Q = I128(x.b) * y.a - I128(x.a) * y.b;
        }
        i64 fa = floor_div_i128(P, D);
        i64 fb = floor_div_i128(Q, D);
        Quad64 best_rem{0, 0};
        u64 best_nr = UINT64_MAX;
        for (int da = 0; da <= 1; ++da) {
            for (int db = 0; db <= 1; ++db) {
                Quad128 prod = mul128(R, {fa + da, fb + db}, {y.a, y.b});
                Quad64 rem{i64(I128(x.a) - prod.a), i64(I128(x.b) - prod.b)};
                u64 nr = norm64(R, rem.a, rem.b);
                if (nr < best_nr) { best_nr = nr; best_rem = rem; }
            }
        }
        assert(best_nr < ny);
        x = y;
        y = best_rem;
    }
    return norm64(R, x.a, x.b) == 1;
}

static std::string to_dec_i128(I128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    U128 v = neg ? (U128(-(x + 1)) + 1) : U128(x);
    std::string s;
    while (v > 0) { s.push_back(char('0' + unsigned(v % 10))); v /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static std::string fmt_quad(Ring R, Quad128 q) {
    const char* gen = (R == Ring::QI) ? "i" : (R == Ring::Q2) ? "s2" : (R == Ring::Q3) ? "w" : "t7";
    return "(" + to_dec_i128(q.a) + (q.b >= 0 ? "+" : "") + to_dec_i128(q.b) + gen + ")";
}

static std::string fmt_unit(Ring R, int k) {
    if (R == Ring::QI) {
        static const char* U[4] = {"1", "i", "-1", "-i"};
        return U[k & 3];
    } else if (R == Ring::Q2 || R == Ring::Q7) {
        return (k & 1) ? "-1" : "1";
    } else {
        static const char* U[6] = {"1", "w", "w^2", "-1", "-w", "-w^2"};
        return U[k % 6];
    }
}

static inline u64 mix64(u64 a, u64 b) {
    u64 h = a * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    h ^= b + 0x94D049BB133111EBULL + (h << 6) + (h >> 2);
    h ^= h >> 30; h *= 0xBF58476D1CE4E5B9ULL;
    h ^= h >> 27; h *= 0x94D049BB133111EBULL;
    return h ^ (h >> 31);
}

static inline u64 hash_quad128(const Quad128& q) {
    u64 h1 = mix64(u64(U128(q.a)), u64(U128(q.a) >> 64));
    u64 h2 = mix64(u64(U128(q.b)), u64(U128(q.b) >> 64));
    return mix64(h1, h2);
}

struct PowEntry {
    Quad128 val;     // canonical value mod mu_K
    u256 norm;       // exact N(val) < 2^H_N
    Quad64 base;     // canonical base w
    int exp;         // witness exponent k
    bool is_unit;    // true iff N(base) == 1 (i.e. val == (1,0))
};

// Enumerate all canonical nonzero elements w in O_K with 1 <= N(w) <= M
static std::vector<Quad64> enum_canonical_bases(Ring R, u64 M) {
    std::vector<Quad64> out;
    if (M == 0) return out;
    if (R == Ring::QI) {
        // Canonical: a > 0, b >= 0, a^2 + b^2 <= M
        u64 a_max = isqrt_u64(M);
        for (u64 a = 1; a <= a_max; ++a) {
            u64 b_max = isqrt_u64(M - a * a);
            for (u64 b = 0; b <= b_max; ++b) out.push_back({i64(a), i64(b)});
        }
    } else if (R == Ring::Q2) {
        // Canonical: (a > 0) or (a == 0 && b > 0), a^2 + 2*b^2 <= M
        u64 b0_max = isqrt_u64(M / 2);
        for (u64 b = 1; b <= b0_max; ++b) out.push_back({0, i64(b)});
        u64 a_max = isqrt_u64(M);
        for (u64 a = 1; a <= a_max; ++a) {
            u64 b_max = isqrt_u64((M - a * a) / 2);
            out.push_back({i64(a), 0});
            for (u64 b = 1; b <= b_max; ++b) {
                out.push_back({i64(a), i64(b)});
                out.push_back({i64(a), -i64(b)});
            }
        }
    } else if (R == Ring::Q3) {
        // Canonical Z[omega]: a > 0, b >= 0, a^2 + ab + b^2 <= M
        u64 a_max = isqrt_u64(M);
        for (u64 a = 1; a <= a_max; ++a) {
            u64 disc = 4 * M - 3 * a * a;
            u64 s = isqrt_u64(disc);
            u64 b_max = (s >= a) ? ((s - a) / 2) : 0;
            for (u64 b = 0; b <= b_max; ++b) {
                assert(a * a + a * b + b * b <= M);
                out.push_back({i64(a), i64(b)});
            }
        }
    } else {
        // Canonical Z[tau] (Q7): (a > 0) or (a == 0 && b > 0), (2a + b)^2 + 7*b^2 <= 4*M
        i64 b_lim = i64(isqrt_u64((4 * M) / 7));
        for (i64 b = -b_lim; b <= b_lim; ++b) {
            u64 rem = 4 * M - 7 * u64(b * b);
            i64 s = i64(isqrt_u64(rem));
            // -s <= 2a + b <= s  =>  ceil((-s - b)/2) <= a <= floor((s - b)/2)
            i64 a_lo = floor_div_i128(-s - b + 1, 2);
            i64 a_hi = floor_div_i128( s - b,     2);
            i64 start = (b > 0) ? std::max<i64>(0, a_lo) : std::max<i64>(1, a_lo);
            for (i64 a = start; a <= a_hi; ++a) {
                assert(norm64(Ring::Q7, a, b) <= M);
                out.push_back({a, b});
            }
        }
    }
    return out;
}

// Build deduplicated canonical power set P for exponents k in [k_lo, k_hi] with N(w^k) < 2^H_N.
// Always includes unit (1, 0) with exp = k_lo so unit/Catalan hits are never missed.
static std::vector<PowEntry> build_power_set(Ring R, int k_lo, int k_hi, int H_N) {
    assert(k_lo >= 2 && k_hi >= k_lo && H_N <= 240);
    const u256 LIMIT = u256::pow2(H_N);

    std::vector<PowEntry> raw;
    // Include unit 1
    raw.push_back({{1, 0}, u256::from_u64(1), {1, 0}, k_lo, true});

    for (int k = k_lo; k <= k_hi; ++k) {
        u64 M = max_norm_for_exp(k, H_N);
        if (M < 2) break;
        auto bases = enum_canonical_bases(R, M);
        for (const auto& w : bases) {
            u64 nw = norm64(R, w.a, w.b);
            if (nw <= 1) continue;
            u256 nwk;
            bool ok = pow_u64_lt_u256(nw, k, LIMIT, nwk);
            assert(ok);
            Quad128 val = canonicalize(R, pow128(R, w, k));
            raw.push_back({val, nwk, w, k, false});
        }
    }

    // Sort by (val, exp) and deduplicate identical canonical values (keeping lowest witness exp)
    std::sort(raw.begin(), raw.end(), [](const PowEntry& x, const PowEntry& y) {
        if (!(x.val == y.val)) return x.val < y.val;
        return x.exp < y.exp;
    });
    std::vector<PowEntry> uniq;
    uniq.reserve(raw.size());
    for (const auto& e : raw) {
        if (!uniq.empty() && uniq.back().val == e.val) continue;
        uniq.push_back(e);
    }
    // Sort final table by exact norm ascending so N(A) <= N(B) <= N(C) pruning works cleanly
    std::sort(uniq.begin(), uniq.end(), [](const PowEntry& x, const PowEntry& y) {
        if (x.norm < y.norm) return true;
        if (y.norm < x.norm) return false;
        return x.val < y.val;
    });
    return uniq;
}

// Fast open-addressing hash table + 2-bit-free register Bloom filter over PowEntry vector
struct PowIndex {
    const std::vector<PowEntry>* P = nullptr;
    std::vector<u64> bloom;
    u64 bloom_mask = 0; // number of 64-bit words - 1
    std::vector<u32> ht;
    u64 ht_mask = 0;

    void build(const std::vector<PowEntry>& vec) {
        P = &vec;
        size_t n = vec.size();
        // Open addressing table size >= 2.5 * n (power of 2)
        size_t hsz = 64;
        while (hsz < n * 3) hsz <<= 1;
        ht.assign(hsz, UINT32_MAX);
        ht_mask = hsz - 1;

        // Bloom filter: ~16 bits per entry (min 1024 words = 8 KB, fits L2/L3!)
        size_t bwords = 1024;
        while (bwords * 64 < n * 16) bwords <<= 1;
        bloom.assign(bwords, 0ULL);
        bloom_mask = bwords - 1;

        for (size_t i = 0; i < n; ++i) {
            u64 h = hash_quad128(vec[i].val);
            u64 widx = h & bloom_mask;
            u64 bmask = (1ULL << ((h >> 32) & 63)) | (1ULL << ((h >> 38) & 63)) | (1ULL << ((h >> 44) & 63));
            bloom[widx] |= bmask;
            u64 slot = h & ht_mask;
            while (ht[slot] != UINT32_MAX) slot = (slot + 1) & ht_mask;
            ht[slot] = u32(i);
        }
    }

    inline int lookup(const Quad128& q) const {
        u64 h = hash_quad128(q);
        u64 bmask = (1ULL << ((h >> 32) & 63)) | (1ULL << ((h >> 38) & 63)) | (1ULL << ((h >> 44) & 63));
        if ((bloom[h & bloom_mask] & bmask) != bmask) return -1;
        u64 slot = h & ht_mask;
        while (ht[slot] != UINT32_MAX) {
            u32 idx = ht[slot];
            if ((*P)[idx].val == q) return int(idx);
            slot = (slot + 1) & ht_mask;
        }
        return -1;
    }
};

struct Hit {
    int u_idx, w_idx; // u * A + B == w * C
    PowEntry A, B, C;
    int kind; // 0 = UNIT (all 3 units), 1 = CATALAN (1 unit term), 2 = NONUNIT (all 3 non-unit)
    bool operator<(const Hit& o) const {
        return std::tie(kind, A.val, B.val, C.val, u_idx, w_idx)
             < std::tie(o.kind, o.A.val, o.B.val, o.C.val, o.u_idx, o.w_idx);
    }
    bool operator==(const Hit& o) const {
        return kind == o.kind && A.val == o.A.val && B.val == o.B.val && C.val == o.C.val
            && u_idx == o.u_idx && w_idx == o.w_idx;
    }
};

struct RunStats {
    u64 power_count = 0;
    u64 pairs_checked = 0;
    std::vector<Hit> hits;
};

static RunStats search_pair_sums(Ring R, const std::vector<PowEntry>& P, unsigned nthreads) {
    if (nthreads == 0) nthreads = std::max(1u, std::thread::hardware_concurrency());
    PowIndex idx;
    idx.build(P);
    const size_t N = P.size();
    const int U_CNT = num_units(R);

    std::atomic<size_t> next_i{0};
    std::vector<std::vector<Hit>> thits(nthreads);
    std::vector<u64> tpairs(nthreads, 0);

    auto worker = [&](unsigned tid) {
        u64 lp = 0;
        auto& lh = thits[tid];
        while (true) {
            size_t i = next_i.fetch_add(1, std::memory_order_relaxed);
            if (i >= N) break;
            const auto& A = P[i];
            for (size_t j = i; j < N; ++j) {
                const auto& B = P[j];
                ++lp;
                for (int u = 0; u < U_CNT; ++u) {
                    Quad128 uA = mul_unit(R, A.val, u);
                    Quad128 sum{B.val.a + uA.a, B.val.b + uA.b};
                    if (sum.a == 0 && sum.b == 0) continue;
                    int w = 0;
                    Quad128 cs = canonicalize(R, sum, &w);
                    int ci = idx.lookup(cs);
                    if (ci >= 0) {
                        const auto& C = P[ci];
                        if (is_coprime(R, A.base, B.base)) {
                            int unit_cnt = (A.is_unit ? 1 : 0) + (B.is_unit ? 1 : 0) + (C.is_unit ? 1 : 0);
                            int kind = (unit_cnt == 3) ? 0 : (unit_cnt >= 1 ? 1 : 2);
                            lh.push_back({u, w, A, B, C, kind});
                        }
                    }
                }
            }
        }
        tpairs[tid] = lp;
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    RunStats st;
    st.power_count = N;
    for (unsigned t = 0; t < nthreads; ++t) {
        st.pairs_checked += tpairs[t];
        st.hits.insert(st.hits.end(), thits[t].begin(), thits[t].end());
    }
    std::sort(st.hits.begin(), st.hits.end());
    st.hits.erase(std::unique(st.hits.begin(), st.hits.end()), st.hits.end());
    return st;
}

// O(|P|) exact Catalan search: u*A + v*B = 1 (equivalently A + u*B = w*1 -> A - w = -u*B)
static RunStats search_catalan(Ring R, const std::vector<PowEntry>& P) {
    PowIndex idx;
    idx.build(P);
    const size_t N = P.size();
    const int U_CNT = num_units(R);
    RunStats st;
    st.power_count = N;

    // A + u*1 == w*C  <=>  u*1 + A == w*C (covers ALL equations where one of the 3 terms is a unit!)
    const PowEntry& ONE = P[0];
    assert(ONE.is_unit && ONE.val.a == 1 && ONE.val.b == 0);
    for (size_t j = 0; j < N; ++j) {
        const auto& B = P[j];
        ++st.pairs_checked;
        for (int u = 0; u < U_CNT; ++u) {
            Quad128 u1 = mul_unit(R, ONE.val, u);
            Quad128 sum{B.val.a + u1.a, B.val.b + u1.b};
            if (sum.a == 0 && sum.b == 0) continue;
            int w = 0;
            Quad128 cs = canonicalize(R, sum, &w);
            int ci = idx.lookup(cs);
            if (ci >= 0) {
                const auto& C = P[ci];
                if (is_coprime(R, B.base, C.base)) {
                    int unit_cnt = 1 + (B.is_unit ? 1 : 0) + (C.is_unit ? 1 : 0);
                    int kind = (unit_cnt == 3) ? 0 : 1;
                    st.hits.push_back({u, w, ONE, B, C, kind});
                }
            }
        }
    }
    std::sort(st.hits.begin(), st.hits.end());
    st.hits.erase(std::unique(st.hits.begin(), st.hits.end()), st.hits.end());
    return st;
}

static void print_hit(Ring R, const Hit& h) {
    const char* kstr = (h.kind == 0) ? "UNIT" : (h.kind == 1) ? "CATALAN" : "NONUNIT";
    std::cout << "  HIT[" << kstr << "]: "
              << fmt_unit(R, h.u_idx) << "*" << fmt_quad(R, {h.A.base.a, h.A.base.b}) << "^" << h.A.exp
              << " + " << fmt_quad(R, {h.B.base.a, h.B.base.b}) << "^" << h.B.exp
              << " = " << fmt_unit(R, h.w_idx) << "*" << fmt_quad(R, {h.C.base.a, h.C.base.b}) << "^" << h.C.exp
              << "   [vals: " << fmt_quad(R, h.A.val) << ", " << fmt_quad(R, h.B.val)
              << ", " << fmt_quad(R, h.C.val) << "]\n";
}

static void run_selftest() {
    // 1. Canonicalization bijection test across [-20, 20]^2 \ {(0,0)} for ALL 4 rings
    for (Ring R : {Ring::QI, Ring::Q2, Ring::Q3, Ring::Q7}) {
        int U = num_units(R);
        for (int a = -20; a <= 20; ++a) {
            for (int b = -20; b <= 20; ++b) {
                if (a == 0 && b == 0) continue;
                int u = -1;
                Quad128 orig{a, b};
                Quad128 c = canonicalize(R, orig, &u);
                assert(u >= 0 && u < U);
                assert(mul_unit(R, c, u) == orig);
                // Every unit multiple of orig must map to the EXACT same canonical c
                for (int k = 0; k < U; ++k) {
                    assert(canonicalize(R, mul_unit(R, orig, k)) == c);
                }
            }
        }
    }

    // 2. Exact Euclidean gcd sanity tests across all 3 rings
    assert(is_coprime(Ring::QI, {2, 1}, {1, 1}));     // N=5, N=2
    assert(!is_coprime(Ring::QI, {2, 0}, {1, 1}));    // 2 = -i*(1+i)^2
    assert(!is_coprime(Ring::QI, {3, 4}, {2, 1}));    // 3+4i = (2+i)^2
    assert(is_coprime(Ring::Q2, {1, 1}, {1, -1}));    // N=3, N=3: (1+s2)+(1-s2)=2, coprime!
    assert(!is_coprime(Ring::Q2, {2, 0}, {0, 1}));    // 2 = -(s2)^2
    assert(is_coprime(Ring::Q3, {2, 1}, {1, 2}));     // N=7, N=7 conjugate primes!
    assert(!is_coprime(Ring::Q3, {3, 0}, {1, 1}));    // 3 = -w^2*(1+w)^2
    assert(is_coprime(Ring::Q7, {0, 1}, {1, -1}));    // tau and 1-tau are conjugate primes above 2!
    assert(!is_coprime(Ring::Q7, {2, 0}, {0, 1}));    // 2 = tau*(1-tau)

    // 3. Calibration hits in Z[i]:
    //   - Catalan: 3^2 - 2^3 = 1 (k_lo=2, H_N=8 => N < 256)
    //   - Non-real Gaussian Catalan/Beal: (2+i)^2 + (1+i)^5 = -1 (N((2+i)^2)=25, N((1+i)^5)=32 < 256!)
    {
        auto P = build_power_set(Ring::QI, 2, 10, 8);
        auto st = search_catalan(Ring::QI, P);
        bool saw_32_23 = false, saw_gauss = false;
        for (const auto& h : st.hits) {
            if ((h.B.val == Quad128{8, 0} && h.C.val == Quad128{9, 0}) ||
                (h.B.val == Quad128{9, 0} && h.C.val == Quad128{8, 0})) saw_32_23 = true;
            if ((h.B.val == Quad128{3, 4} && h.C.val == Quad128{4, 4}) ||
                (h.B.val == Quad128{4, 4} && h.C.val == Quad128{3, 4})) saw_gauss = true;
        }
        assert(saw_32_23);
        assert(saw_gauss);
    }

    // 4. Calibration Beal hit in Z[i]: 7^2 + 2^5 = 3^4 (N(3^4) = 6561 < 2^13)
    {
        auto P = build_power_set(Ring::QI, 2, 12, 13);
        auto st = search_pair_sums(Ring::QI, P, 4);
        bool saw_25_72_34 = false;
        for (const auto& h : st.hits) {
            if (h.kind == 2 && h.A.val == Quad128{32, 0} && h.B.val == Quad128{49, 0} && h.C.val == Quad128{81, 0})
                saw_25_72_34 = true;
        }
        assert(saw_25_72_34);
    }

    // 5. Calibration unit hit in Z[omega]: 1 + w^2 = w (detected in k_lo = 6, H_N = 20!)
    {
        auto P = build_power_set(Ring::Q3, 6, 19, 20);
        auto st = search_catalan(Ring::Q3, P);
        bool saw_unit = false;
        for (const auto& h : st.hits) if (h.kind == 0) saw_unit = true;
        assert(saw_unit);
    }

    // 6. Calibration FLT n=4 hit in Z[(1+sqrt(-7))/2] (Aigner 1934): tau^4 + (1-tau)^4 = 1^4!
    {
        auto P = build_power_set(Ring::Q7, 4, 4, 6);
        auto st = search_pair_sums(Ring::Q7, P, 4);
        bool saw_aigner = false;
        for (const auto& h : st.hits) {
            if (h.kind == 1 &&
                ((h.B.val == Quad128{2, -3} && h.C.val == Quad128{1, -3}) ||
                 (h.B.val == Quad128{1, -3} && h.C.val == Quad128{2, -3})))
                saw_aigner = true;
        }
        assert(saw_aigner);
    }

    std::cout << "[selftest] nf_power_search PASSED (all 4 rings canon/gcd + 3^2-2^3=1 + (2+i)^2+(1+i)^5=-1 + 7^2+2^5=3^4 + Z[w] unit + Aigner Q(sqrt(-7))!)\n";
}

static Ring parse_ring(const std::string& s) {
    if (s == "qi") return Ring::QI;
    if (s == "q2") return Ring::Q2;
    if (s == "q3") return Ring::Q3;
    if (s == "q7") return Ring::Q7;
    std::cerr << "Unknown ring (use qi|q2|q3|q7): " << s << '\n';
    std::exit(2);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " selftest\n"
                  << "  " << argv[0] << " catalan <qi|q2|q3> <k_lo> <H_N>\n"
                  << "  " << argv[0] << " flt     <qi|q2|q3> <n_lo> <n_hi_or_0> <H_N> [threads]\n"
                  << "  " << argv[0] << " beal    <qi|q2|q3> <k_lo> <H_N> [threads]\n";
        return 2;
    }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();
    if (mode == "selftest") {
        run_selftest();
        return 0;
    } else if (mode == "catalan" && argc >= 5) {
        Ring R = parse_ring(argv[2]);
        int k_lo = std::stoi(argv[3]);
        int H_N  = std::stoi(argv[4]);
        auto P = build_power_set(R, k_lo, H_N - 1, H_N);
        auto st = search_catalan(R, P);
        size_t n_unit = 0, n_cat = 0;
        for (const auto& h : st.hits) (h.kind == 0 ? n_unit : n_cat)++;
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=catalan ring=" << argv[2] << " k>=" << k_lo << " H_N=" << H_N
                  << " powers=" << st.power_count << " unit_hits=" << n_unit
                  << " nonunit_catalan_hits=" << n_cat
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& h : st.hits) print_hit(R, h);
        return 0;
    } else if (mode == "flt" && argc >= 6) {
        Ring R = parse_ring(argv[2]);
        int n_lo = std::stoi(argv[3]);
        int n_hi = std::stoi(argv[4]);
        int H_N  = std::stoi(argv[5]);
        unsigned th = argc >= 7 ? unsigned(std::stoi(argv[6])) : 0;
        if (n_hi == 0) n_hi = H_N - 1;
        u64 tot_powers = 0, tot_pairs = 0;
        size_t n_unit = 0, n_cat = 0, n_non = 0;
        int max_n_seen = n_lo;
        std::vector<std::pair<int, Hit>> all_hits;
        for (int n = n_lo; n <= n_hi; ++n) {
            if (max_norm_for_exp(n, H_N) < 2 && n > n_lo) break;
            max_n_seen = n;
            auto P = build_power_set(R, n, n, H_N);
            auto st = search_pair_sums(R, P, th);
            tot_powers += st.power_count;
            tot_pairs += st.pairs_checked;
            for (const auto& h : st.hits) {
                if (h.kind == 0) ++n_unit;
                else if (h.kind == 1) ++n_cat;
                else ++n_non;
                all_hits.push_back({n, h});
            }
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=flt ring=" << argv[2] << " n=[" << n_lo << "," << max_n_seen << "] H_N=" << H_N
                  << " tot_powers=" << tot_powers << " tot_pairs=" << tot_pairs
                  << " unit_hits=" << n_unit << " catalan_hits=" << n_cat << " nonunit_hits=" << n_non
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& kv : all_hits) {
            std::cout << "  [n=" << kv.first << "]";
            print_hit(R, kv.second);
        }
        return 0;
    } else if (mode == "beal" && argc >= 5) {
        Ring R = parse_ring(argv[2]);
        int k_lo = std::stoi(argv[3]);
        int H_N  = std::stoi(argv[4]);
        unsigned th = argc >= 6 ? unsigned(std::stoi(argv[5])) : 0;
        auto P = build_power_set(R, k_lo, H_N - 1, H_N);
        auto st = search_pair_sums(R, P, th);
        size_t n_unit = 0, n_cat = 0, n_non = 0;
        for (const auto& h : st.hits) {
            if (h.kind == 0) ++n_unit;
            else if (h.kind == 1) ++n_cat;
            else ++n_non;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "mode=beal ring=" << argv[2] << " k>=" << k_lo << " H_N=" << H_N
                  << " powers=" << st.power_count << " pairs=" << st.pairs_checked
                  << " unit_hits=" << n_unit << " catalan_hits=" << n_cat << " nonunit_hits=" << n_non
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";
        for (const auto& h : st.hits) print_hit(R, h);
        return 0;
    }
    return 2;
}
