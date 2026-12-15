// Exact modulo-p Murnaghan-Nakayama border-strip DP verifier for universal
// tensor squares of alternating groups A_n (n <= 64).
//
// Usage:
//   an_witness_search <n> [--mu a,b,c,...] [--dump] [--sn]
//
// In default A_n mode, checks that the given (or canonical) partition mu |- n
// is non-self-conjugate (mu != mu^t) and that for every partition nu |- n,
// at least one of g(mu, mu, nu) or g(mu, mu, nu^t) is nonzero modulo
// P1 = 1000000007 or P2 = 1000000009. Because Kronecker coefficients are
// nonnegative integers, a nonzero residue modulo any prime unconditionally
// certifies g(mu, mu, nu) + g(mu, mu, nu^t) > 0 (and g(mu, mu, nu) > 0 when
// nu = nu^t).
//
// With --sn, checks the stricter S_n universality condition: g(mu, mu, nu)
// nonzero modulo P1 or P2 for every nu |- n individually.
//
// With --dump, computes residues modulo both P1 and P2 and prints every
// partition's residues for independent cross-checking.
//
// Pure exact integer arithmetic; standard C++17 library only.

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static inline int popcount128(u128 x) {
    u64 lo = static_cast<u64>(x);
    u64 hi = static_cast<u64>(x >> 64);
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

static inline int ctz128(u128 x) {
    u64 lo = static_cast<u64>(x);
    if (lo != 0) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll(static_cast<u64>(x >> 64));
}

static inline u64 bitrev64(u64 x) {
    x = ((x & 0x5555555555555555ULL) << 1) | ((x >> 1) & 0x5555555555555555ULL);
    x = ((x & 0x3333333333333333ULL) << 2) | ((x >> 2) & 0x3333333333333333ULL);
    x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4) | ((x >> 4) & 0x0F0F0F0F0F0F0F0FULL);
    x = ((x & 0x00FF00FF00FF00FFULL) << 8) | ((x >> 8) & 0x00FF00FF00FF00FFULL);
    x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x >> 16) & 0x0000FFFF0000FFFFULL);
    return (x << 32) | (x >> 32);
}

static inline u128 conj_mask(u128 b) {
    u64 lo = static_cast<u64>(b);
    u64 hi = static_cast<u64>(b >> 64);
    u64 rlo = bitrev64(hi);
    u64 rhi = bitrev64(lo);
    return ~((static_cast<u128>(rhi) << 64) | rlo);
}

static inline u64 hash128(u128 x) {
    u64 a = static_cast<u64>(x);
    u64 b = static_cast<u64>(x >> 64);
    u64 h = a ^ (b * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 30;
    h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27;
    h *= 0x94d049bb133111ebULL;
    h ^= h >> 31;
    return h;
}

struct HashTable {
    u64 mask = 0;
    std::vector<u128> keys;
    std::vector<int32_t> vals;

    void init(size_t n_elems) {
        size_t cap = 4;
        while (cap < n_elems * 2 + 4) cap <<= 1;
        mask = cap - 1;
        keys.assign(cap, 0);
        vals.assign(cap, -1);
    }

    void insert(u128 key, int32_t val) {
        u64 slot = hash128(key) & mask;
        while (vals[slot] != -1) {
            slot = (slot + 1) & mask;
        }
        keys[slot] = key;
        vals[slot] = val;
    }

    int32_t find(u128 key) const {
        u64 slot = hash128(key) & mask;
        while (true) {
            int32_t v = vals[slot];
            if (v == -1) return -1;
            if (keys[slot] == key) return v;
            slot = (slot + 1) & mask;
        }
    }
};

static inline u128 part_to_mask(const std::vector<int>& p) {
    u128 b = 0;
    for (int j = 1; j <= 64; ++j) {
        int pj = (j <= static_cast<int>(p.size())) ? p[j - 1] : 0;
        int bit = 64 + pj - j;
        assert(bit >= 0 && bit < 128);
        b |= (static_cast<u128>(1) << bit);
    }
    return b;
}

static std::vector<int> mask_to_part(u128 b) {
    std::vector<int> bits;
    bits.reserve(64);
    u128 tmp = b;
    while (tmp != 0) {
        int pos = ctz128(tmp);
        bits.push_back(pos);
        tmp &= tmp - 1;
    }
    assert(bits.size() == 64);
    std::vector<int> p;
    for (int j = 1; j <= 64; ++j) {
        int pj = bits[64 - j] - (64 - j);
        if (pj > 0) p.push_back(pj);
    }
    return p;
}

static std::string part_to_str(const std::vector<int>& p) {
    std::ostringstream oss;
    oss << "(";
    for (size_t i = 0; i < p.size(); ++i) {
        if (i) oss << ",";
        oss << p[i];
    }
    if (p.size() == 1) oss << ",";
    oss << ")";
    return oss.str();
}

static bool parse_partition(const std::string& spec, std::vector<int>& out) {
    out.clear();
    if (spec.empty()) return false;
    std::stringstream ss(spec);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        if (tok.empty()) return false;
        char* endp = nullptr;
        long v = std::strtol(tok.c_str(), &endp, 10);
        if (endp == nullptr || *endp != '\0' || v <= 0 || v > 64) return false;
        out.push_back(static_cast<int>(v));
    }
    return !out.empty();
}

static u64 mod_pow(u64 a, u64 e, u64 mod) {
    u64 r = 1;
    a %= mod;
    while (e) {
        if (e & 1) r = (r * a) % mod;
        a = (a * a) % mod;
        e >>= 1;
    }
    return r;
}

struct Solver {
    int N;
    std::vector<std::vector<u128>> parts;
    std::vector<HashTable> htab;
    std::vector<int32_t> conj_idx_N;

    u64 P = 1000000007ULL;
    std::vector<u64> inv_small;
    std::vector<u64> inv_fact;
    std::vector<std::vector<uint32_t>> dim_mod;

    explicit Solver(int n) : N(n) {
        assert(n >= 1 && n <= 64);
        parts.resize(N + 1);
        htab.resize(N + 1);

        std::vector<int> cur;
        auto dfs = [&](auto&& self, int rem, int maxp, int target) -> void {
            if (rem == 0) {
                parts[target].push_back(part_to_mask(cur));
                return;
            }
            for (int x = std::min(rem, maxp); x >= 1; --x) {
                cur.push_back(x);
                self(self, rem - x, x, target);
                cur.pop_back();
            }
        };
        for (int s = 0; s <= N; ++s) {
            cur.clear();
            dfs(dfs, s, s, s);
            htab[s].init(parts[s].size());
            for (size_t i = 0; i < parts[s].size(); ++i) {
                htab[s].insert(parts[s][i], static_cast<int32_t>(i));
            }
        }

        conj_idx_N.resize(parts[N].size());
        for (size_t i = 0; i < parts[N].size(); ++i) {
            u128 cm = conj_mask(parts[N][i]);
            int32_t ci = htab[N].find(cm);
            assert(ci >= 0);
            conj_idx_N[i] = ci;
        }
    }

    void setup_prime(u64 mod) {
        P = mod;
        inv_small.assign(static_cast<size_t>(N) * N + 65, 0);
        for (size_t i = 1; i < inv_small.size(); ++i) {
            inv_small[i] = mod_pow(i, P - 2, P);
        }
        inv_fact.assign(N + 1, 1);
        u64 fact = 1;
        for (int i = 1; i <= N; ++i) {
            fact = (fact * i) % P;
            inv_fact[i] = mod_pow(fact, P - 2, P);
        }
        dim_mod.assign(N + 1, {});
        dim_mod[0] = {1};
        for (int s = 1; s <= N; ++s) {
            dim_mod[s] = apply_Rk(s - 1, 1, dim_mod[s - 1]);
        }
    }

    std::vector<uint32_t> apply_Rk(int s, int k, const std::vector<uint32_t>& u) const {
        int t_deg = s + k;
        std::vector<uint32_t> out(parts[t_deg].size(), 0);
        const auto& src = parts[s];
        const auto& dst_ht = htab[t_deg];
        const u64 mod = P;
        for (size_t i = 0; i < src.size(); ++i) {
            uint32_t val = u[i];
            if (val == 0) continue;
            u128 b = src[i];
            u128 avail = b & ((~b) >> k);
            while (avail != 0) {
                int x = ctz128(avail);
                avail &= avail - 1;
                u128 m = static_cast<u128>(1) << x;
                u128 t = static_cast<u128>(1) << (x + k);
                int leg = popcount128((t - (m << 1)) & b);
                u128 nb = b ^ m ^ t;
                int32_t j = dst_ht.find(nb);
                assert(j >= 0);
                u64 cur = out[j];
                if (leg & 1) {
                    cur = (cur >= val) ? (cur - val) : (cur + mod - val);
                } else {
                    cur += val;
                    if (cur >= mod) cur -= mod;
                }
                out[j] = static_cast<uint32_t>(cur);
            }
        }
        return out;
    }

    std::vector<uint32_t> apply_RkT(int s, int k, const std::vector<uint32_t>& v, bool& nonzero) const {
        int t_deg = s - k;
        std::vector<uint32_t> out(parts[t_deg].size(), 0);
        const auto& src = parts[s];
        const auto& dst_ht = htab[t_deg];
        const u64 mod = P;
        nonzero = false;
        for (size_t i = 0; i < src.size(); ++i) {
            uint32_t val = v[i];
            if (val == 0) continue;
            u128 b = src[i];
            u128 avail = b & ((~b) << k);
            while (avail != 0) {
                int y = ctz128(avail);
                avail &= avail - 1;
                u128 t = static_cast<u128>(1) << y;
                u128 m = static_cast<u128>(1) << (y - k);
                int leg = popcount128((t - (m << 1)) & b);
                u128 nb = b ^ t ^ m;
                int32_t j = dst_ht.find(nb);
                assert(j >= 0);
                u64 cur = out[j];
                if (leg & 1) {
                    cur = (cur >= val) ? (cur - val) : (cur + mod - val);
                } else {
                    cur += val;
                    if (cur >= mod) cur -= mod;
                }
                out[j] = static_cast<uint32_t>(cur);
            }
        }
        for (uint32_t x : out) {
            if (x != 0) {
                nonzero = true;
                break;
            }
        }
        return out;
    }

    std::vector<uint32_t> calc(int s, int k, int e, const std::vector<uint32_t>& v) const {
        const u64 mod = P;
        if (s == 0) {
            u64 a = v[0];
            return {static_cast<uint32_t>((a * a) % mod)};
        }
        if (k > s) {
            return calc(s, s, 0, v);
        }
        if (k == 1) {
            const auto& d = dim_mod[s];
            u64 dot = 0;
            for (size_t i = 0; i < d.size(); ++i) {
                if (v[i]) {
                    dot = (dot + static_cast<u64>(d[i]) * v[i]) % mod;
                }
            }
            u64 coeff = (((dot * dot) % mod) * inv_fact[s]) % mod;
            std::vector<uint32_t> out(d.size());
            for (size_t i = 0; i < d.size(); ++i) {
                out[i] = static_cast<uint32_t>((coeff * d[i]) % mod);
            }
            return out;
        }

        auto res = calc(s, k - 1, 0, v);
        bool nz = false;
        auto w = apply_RkT(s, k, v, nz);
        if (nz) {
            auto sub = calc(s - k, k, e + 1, w);
            auto add = apply_Rk(s - k, k, sub);
            u64 scale = inv_small[static_cast<size_t>(k) * (e + 1)];
            for (size_t i = 0; i < res.size(); ++i) {
                if (add[i]) {
                    res[i] = static_cast<uint32_t>((res[i] + scale * add[i]) % mod);
                }
            }
        }
        return res;
    }

    std::vector<uint32_t> kronecker_square_mod(int32_t idx_mu, u64 mod) {
        setup_prime(mod);
        std::vector<uint32_t> v(parts[N].size(), 0);
        v[idx_mu] = 1;
        return calc(N, N, 0, v);
    }
};

static std::vector<int> canonical_nsc_witness(int n) {
    if (n == 6) return {4, 2};
    int m = 1;
    while ((m + 1) * (m + 2) / 2 < n) m++;
    int d = n - m * (m + 1) / 2;
    std::vector<int> mu;
    mu.push_back(m + d);
    for (int r = m - 1; r >= 1; --r) mu.push_back(r);
    return mu;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: an_witness_search <n> [--mu a,b,...] [--dump] [--sn]\n";
        return 2;
    }
    char* endp = nullptr;
    long n_long = std::strtol(argv[1], &endp, 10);
    if (endp == nullptr || *endp != '\0' || n_long < 1 || n_long > 64) {
        std::cerr << "Invalid degree n (must be integer in 1..64)\n";
        return 2;
    }
    int n = static_cast<int>(n_long);

    bool dump = false;
    bool sn_mode = false;
    bool has_custom_mu = false;
    std::vector<int> mu;

    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--dump") {
            dump = true;
        } else if (arg == "--sn") {
            sn_mode = true;
        } else if (arg == "--mu" && i + 1 < argc) {
            if (!parse_partition(argv[++i], mu)) {
                std::cerr << "Invalid partition syntax for --mu\n";
                return 2;
            }
            has_custom_mu = true;
        } else {
            std::cerr << "Unknown argument: " << arg << "\n";
            return 2;
        }
    }

    if (!has_custom_mu) {
        mu = canonical_nsc_witness(n);
    }

    int sum = 0;
    for (size_t i = 0; i < mu.size(); ++i) {
        if (mu[i] <= 0 || (i > 0 && mu[i] > mu[i - 1])) {
            std::cerr << "Invalid partition (parts must be positive and weakly decreasing)\n";
            return 1;
        }
        sum += mu[i];
    }
    if (sum != n) {
        std::cerr << "Invalid partition (sum " << sum << " != n=" << n << ")\n";
        return 1;
    }

    Solver solver(n);
    u128 mu_mask = part_to_mask(mu);
    if (!sn_mode && mu_mask == conj_mask(mu_mask)) {
        std::cerr << "Rejected self-conjugate partition mu=" << part_to_str(mu)
                  << " (non-self-conjugate required for A_n restriction criterion)\n";
        return 1;
    }
    int32_t idx_mu = solver.htab[n].find(mu_mask);
    if (idx_mu < 0) {
        std::cerr << "Internal error: partition not found in table\n";
        return 1;
    }

    const u64 P1 = 1000000007ULL;
    const u64 P2 = 1000000009ULL;

    auto g1 = solver.kronecker_square_mod(idx_mu, P1);
    size_t zeros_p1 = 0;
    for (size_t j = 0; j < g1.size(); ++j) {
        if (sn_mode) {
            if (g1[j] == 0) zeros_p1++;
        } else {
            int32_t cj = solver.conj_idx_N[j];
            if (g1[j] == 0 && g1[cj] == 0) zeros_p1++;
        }
    }

    bool ok = (zeros_p1 == 0);
    size_t zeros_both = zeros_p1;
    std::vector<uint32_t> g2;
    if (!ok || dump) {
        g2 = solver.kronecker_square_mod(idx_mu, P2);
        zeros_both = 0;
        for (size_t j = 0; j < g1.size(); ++j) {
            if (sn_mode) {
                if (g1[j] == 0 && g2[j] == 0) zeros_both++;
            } else {
                int32_t cj = solver.conj_idx_N[j];
                if (g1[j] == 0 && g1[cj] == 0 && g2[j] == 0 && g2[cj] == 0) zeros_both++;
            }
        }
        ok = (zeros_both == 0);
    }

    if (!ok) {
        std::cerr << "Rejected n=" << n << " mu=" << part_to_str(mu)
                  << " mode=" << (sn_mode ? "S_n" : "A_n")
                  << " zeros_p1=" << zeros_p1 << " zeros_both=" << zeros_both << "\n";
        return 1;
    }

    std::cout << "verified n=" << n
              << " p(n)=" << solver.parts[n].size()
              << " mu=" << part_to_str(mu)
              << " primes_used=" << (g2.empty() ? 1 : 2)
              << " zeros_p1=" << zeros_p1
              << " zeros_both=" << zeros_both << "\n";
    if (dump) {
        for (size_t j = 0; j < g1.size(); ++j) {
            auto nu = mask_to_part(solver.parts[n][j]);
            std::cout << "DUMP " << part_to_str(nu) << " " << g1[j] << " " << g2[j] << "\n";
        }
    }
    return 0;
}
