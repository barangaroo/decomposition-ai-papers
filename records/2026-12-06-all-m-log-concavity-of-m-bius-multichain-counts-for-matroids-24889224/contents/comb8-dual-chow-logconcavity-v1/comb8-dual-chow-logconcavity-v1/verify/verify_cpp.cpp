// Independent Clean-Room C++17 Exact Verifier (Verifier #2) for Dual Chow
// Log-Concavity & Weak-Bruhat Flow Certificates.
//
// Design guarantees of independence from generate_certificates.cpp and verify_py.py:
//   - ZERO floating-point arithmetic anywhere in the binary.
//   - Pure __int128_t + exact base-10^9 BigInt arithmetic.
//   - Does NOT construct the Weak-Bruhat graph via std::next_permutation; instead,
//     decodes each vertex index u -> permutation p(u) independently via factorial
//     number system unranking, verifies directly on decoded permutations that every
//     certificate edge (u, v) swaps a single adjacent ascent (i, i+1) with p_u[i] < p_u[i+1],
//     and checks __int128_t local conservation at every u in 0..r!-1.
//
// Supports `--single-flow <path>` for tamper/mutation harness testing.

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using i64 = long long;
using i128 = __int128_t;

static std::string to_string_i128(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + (int)(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 parse_i128(const std::string& s) {
    if (s.empty()) throw std::runtime_error("empty integer");
    size_t i = 0;
    bool neg = false;
    if (s[0] == '-') { neg = true; i = 1; }
    else if (s[0] == '+') { throw std::runtime_error("leading '+' forbidden: " + s); }
    if (i == s.size()) throw std::runtime_error("invalid integer: " + s);
    constexpr unsigned __int128 LIM = (((unsigned __int128)1) << 120);
    unsigned __int128 v = 0;
    for (; i < s.size(); ++i) {
        if (s[i] < '0' || s[i] > '9') throw std::runtime_error("bad digit in: " + s);
        unsigned __int128 d = (unsigned __int128)(s[i] - '0');
        if (v > (LIM - d) / 10) {
            throw std::runtime_error("integer overflow (> 2^120) in: " + s);
        }
        v = v * 10 + d;
    }
    return neg ? -(i128)v : (i128)v;
}

static std::vector<std::string> split_ws(const std::string& line) {
    std::istringstream iss(line);
    std::vector<std::string> toks;
    std::string tok;
    while (iss >> tok) toks.push_back(std::move(tok));
    return toks;
}

static i128 checked_add_i128(i128 a, i128 b, const std::string& ctx) {
    constexpr i128 MAX_VAL = (i128)(((unsigned __int128)1) << 125);
    if ((b > 0 && a > MAX_VAL - b) || (b < 0 && a < -MAX_VAL - b)) {
        throw std::runtime_error("i128 addition overflow in: " + ctx);
    }
    return a + b;
}

static i128 checked_mul_i128(i128 a, i128 b, const std::string& ctx) {
    if (a == 0 || b == 0) return 0;
    constexpr unsigned __int128 MAX_U = (((unsigned __int128)1) << 125);
    bool neg = (a < 0) ^ (b < 0);
    unsigned __int128 ua = (a < 0) ? (unsigned __int128)(-(a + 1)) + 1 : (unsigned __int128)a;
    unsigned __int128 ub = (b < 0) ? (unsigned __int128)(-(b + 1)) + 1 : (unsigned __int128)b;
    if (ua > MAX_U / ub) {
        throw std::runtime_error("i128 multiplication overflow in: " + ctx);
    }
    unsigned __int128 prod = ua * ub;
    return neg ? -(i128)prod : (i128)prod;
}

static i128 binom128(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i128 res = 1;
    for (int i = 1; i <= k; ++i) {
        res = checked_mul_i128(res, (i128)(n - k + i), "binom128") / i;
    }
    return res;
}

// ---------------------------------------------------------------------------
// Minimal exact non-negative BigInt (base 10^9) for finite-q PG(r-1, q) checks
// ---------------------------------------------------------------------------
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    std::vector<uint32_t> d; // little-endian limbs

    BigInt(uint64_t v = 0) {
        while (v > 0) { d.push_back((uint32_t)(v % BASE)); v /= BASE; }
    }
    void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }

    static BigInt add(const BigInt& a, const BigInt& b) {
        BigInt c;
        size_t n = std::max(a.d.size(), b.d.size());
        c.d.assign(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            c.d[i] = (uint32_t)(s % BASE);
            carry = s / BASE;
        }
        if (carry) c.d.push_back((uint32_t)carry);
        return c;
    }

    static BigInt mul(const BigInt& a, const BigInt& b) {
        if (a.d.empty() || b.d.empty()) return BigInt(0);
        BigInt c;
        c.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = c.d[i + j] + (uint64_t)a.d[i] * b.d[j] + carry;
                c.d[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) c.d[i + b.d.size()] += (uint32_t)carry;
        }
        c.trim();
        return c;
    }

    static BigInt div_small(const BigInt& a, uint64_t b, uint64_t& rem_out) {
        BigInt q;
        q.d.assign(a.d.size(), 0);
        uint64_t rem = 0;
        for (int i = (int)a.d.size() - 1; i >= 0; --i) {
            i128 cur = (i128)rem * BASE + a.d[i];
            q.d[i] = (uint32_t)(cur / b);
            rem = (uint64_t)(cur % b);
        }
        q.trim();
        rem_out = rem;
        return q;
    }

    static bool lt(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size();
        for (int i = (int)a.d.size() - 1; i >= 0; --i) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i];
        }
        return false;
    }

    static BigInt pow_u64(uint64_t base, int exp) {
        BigInt res(1), b(base);
        for (int i = 0; i < exp; ++i) res = mul(res, b);
        return res;
    }
};

// Exact q-binomial [n choose k]_q via q-Pascal identity:
//   [n choose k]_q = q^k * [n-1 choose k]_q + [n-1 choose k-1]_q (pure addition & multiplication!)
static std::vector<std::vector<BigInt>> qbin_table(int max_n, uint64_t q) {
    std::vector<std::vector<BigInt>> qb(max_n + 1, std::vector<BigInt>(max_n + 1));
    for (int n = 0; n <= max_n; ++n) {
        qb[n][0] = BigInt(1);
        qb[n][n] = BigInt(1);
        for (int k = 1; k < n; ++k) {
            qb[n][k] = BigInt::add(BigInt::mul(BigInt::pow_u64(q, k), qb[n - 1][k]), qb[n - 1][k - 1]);
        }
    }
    return qb;
}

// ---------------------------------------------------------------------------
// 1. Exact __int128_t Taylor positivity check (Theorem 3A)
// ---------------------------------------------------------------------------
static std::vector<i128> poly_mul_128(const std::vector<i128>& a, const std::vector<i128>& b) {
    std::vector<i128> out(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = 0; j < b.size(); ++j)
            out[i + j] += a[i] * b[j];
    return out;
}

static std::vector<i128> falling_scaled_128(int r, int shift) {
    std::vector<i128> p = {1};
    for (int j = 0; j < r; ++j) p = poly_mul_128(p, {(i128)(shift - j), (i128)1});
    return p;
}

static std::vector<i128> q_poly_scaled_128(int r, int m0, int a, int b) {
    auto t1 = poly_mul_128(falling_scaled_128(r, m0 + a), falling_scaled_128(r, m0 + b));
    auto t2 = poly_mul_128(falling_scaled_128(r, m0 - 1 + a), falling_scaled_128(r, m0 + 1 + b));
    auto t3 = poly_mul_128(falling_scaled_128(r, m0 + 1 + a), falling_scaled_128(r, m0 - 1 + b));
    std::vector<i128> out(t1.size(), 0);
    for (size_t i = 0; i < t1.size(); ++i) out[i] = 2 * t1[i] - t2[i] - t3[i];
    return out;
}

static void verify_taylor_cpp() {
    std::cout << "[1/4] Verifying Theorem 3A: Exact __int128_t Taylor positivity for r = 2..8...\n";
    const std::vector<std::pair<int, int>> table = {
        {2, 2}, {3, 3}, {4, 5}, {5, 7}, {6, 9}, {7, 12}, {8, 14}
    };
    for (auto [r, m0] : table) {
        for (int a = 0; a < r; ++a) {
            for (int b = a; b < r; ++b) {
                auto poly = q_poly_scaled_128(r, m0, a, b);
                for (size_t k = 0; k < poly.size(); ++k) {
                    if (poly[k] < 0) {
                        throw std::runtime_error("Negative Taylor coeff at r=" + std::to_string(r));
                    }
                }
            }
        }
        if (q_poly_scaled_128(r, m0, r - 1, r - 1)[0] <= 0) {
            throw std::runtime_error("Diagonal Taylor constant not > 0 at r=" + std::to_string(r));
        }
        if (r >= 3) {
            bool found_neg = false;
            for (int a = 0; a < r && !found_neg; ++a) {
                for (int b = a; b < r && !found_neg; ++b) {
                    auto poly = q_poly_scaled_128(r, m0 - 1, a, b);
                    for (i128 c : poly) if (c < 0) { found_neg = true; break; }
                }
            }
            if (!found_neg) throw std::runtime_error("m0 not minimal at r=" + std::to_string(r));
        }
    }
    std::cout << "  [PASS] Exact __int128_t Taylor positivity and minimality verified for r = 2..8.\n";
}

// ---------------------------------------------------------------------------
// 2. Clean-room permutation unranking & flow verification (Theorem 3B)
// ---------------------------------------------------------------------------
static std::vector<int> unrank_perm(int idx, int r, const std::vector<int>& fact) {
    std::vector<int> pool(r);
    for (int i = 0; i < r; ++i) pool[i] = i;
    std::vector<int> perm(r);
    int rem = idx;
    for (int i = 0; i < r; ++i) {
        int block = fact[r - 1 - i];
        int q = rem / block;
        rem %= block;
        perm[i] = pool[q];
        pool.erase(pool.begin() + q);
    }
    return perm;
}

static int perm_descents(const std::vector<int>& p) {
    int d = 0;
    for (size_t i = 0; i + 1 < p.size(); ++i) if (p[i] > p[i + 1]) ++d;
    return d;
}

static bool is_right_weak_bruhat_cover(const std::vector<int>& pu, const std::vector<int>& pv) {
    int r = (int)pu.size();
    int diff_pos = -1;
    for (int i = 0; i < r; ++i) {
        if (pu[i] != pv[i]) {
            if (diff_pos != -1) return false; // more than one adjacent swap
            if (i + 1 >= r) return false;
            if (pu[i] == pv[i + 1] && pu[i + 1] == pv[i] && pu[i] < pu[i + 1]) {
                diff_pos = i;
                ++i; // skip i+1
            } else {
                return false;
            }
        }
    }
    return diff_pos != -1;
}

static void verify_single_flow_cpp(
    const std::string& path,
    bool check_expected = false,
    int exp_r = 0, int exp_m = 0, i128 exp_A = 0, i128 exp_B = 0, i128 exp_E = 0, int exp_nz = 0
) {
    std::ifstream fin(path);
    if (!fin) throw std::runtime_error("Cannot open cert file: " + path);

    std::string line;
    std::vector<std::string> hdr;
    while (std::getline(fin, line)) {
        auto toks = split_ws(line);
        if (!toks.empty()) { hdr = std::move(toks); break; }
    }
    if (hdr.size() != 6) {
        throw std::runtime_error("Malformed header (expected 6 tokens) in: " + path);
    }
    i128 r128 = parse_i128(hdr[0]);
    i128 m128 = parse_i128(hdr[1]);
    i128 A = parse_i128(hdr[2]);
    i128 B = parse_i128(hdr[3]);
    i128 E = parse_i128(hdr[4]);
    i128 nz128 = parse_i128(hdr[5]);

    constexpr i128 PARAM_LIM = (i128)(((unsigned __int128)1) << 55);
    if (r128 < 3 || r128 > 8 || m128 < 2 || m128 > 100 ||
        A <= 0 || B <= 0 || E <= 0 || A > PARAM_LIM || B > PARAM_LIM || E > PARAM_LIM ||
        nz128 < 0 || nz128 > 100000000) {
        throw std::runtime_error("Invalid or out-of-range header parameters in: " + path);
    }
    int r = (int)r128;
    int m = (int)m128;
    int nz = (int)nz128;

    if (check_expected) {
        if (r != exp_r || m != exp_m || A != exp_A || B != exp_B || E != exp_E || nz != exp_nz) {
            throw std::runtime_error("Header/manifest mismatch in: " + path);
        }
    }
    if (!((i128)4 * B * E > A * A)) {
        throw std::runtime_error("AM-GM ratio 4*B*E <= A^2 in: " + path);
    }

    std::vector<int> fact(r + 1, 1);
    for (int i = 1; i <= r; ++i) fact[i] = fact[i - 1] * i;
    int N = fact[r];

    std::vector<i128> wd(r);
    for (int d = 0; d < r; ++d) {
        i128 tA = checked_mul_i128(A, binom128(m + d, r), path + " wd A*binom");
        i128 tB = checked_mul_i128(B, binom128(m - 1 + d, r), path + " wd B*binom");
        i128 tE = checked_mul_i128(E, binom128(m + 1 + d, r), path + " wd E*binom");
        wd[d] = checked_add_i128(checked_add_i128(tA, -tB, path + " wd sub B"), -tE, path + " wd sub E");
    }

    // Independently decode all N permutations to get exact descent counts
    std::vector<std::vector<int>> perms(N);
    std::vector<i128> res(N);
    for (int u = 0; u < N; ++u) {
        perms[u] = unrank_perm(u, r, fact);
        res[u] = wd[perm_descents(perms[u])];
    }

    std::unordered_set<uint64_t> seen;
    seen.reserve((size_t)nz * 2 + 16);
    int count = 0;
    while (std::getline(fin, line)) {
        auto toks = split_ws(line);
        if (toks.empty()) continue;
        if (toks.size() != 3) {
            throw std::runtime_error(
                "Malformed edge line (expected exactly 3 tokens, got " + std::to_string(toks.size()) + ") in: " + path
            );
        }
        i128 u128 = parse_i128(toks[0]);
        i128 v128 = parse_i128(toks[1]);
        i128 f = parse_i128(toks[2]);
        if (u128 < 0 || u128 >= (i128)N || v128 < 0 || v128 >= (i128)N) {
            throw std::runtime_error("Out-of-range vertex index in: " + path);
        }
        int u = (int)u128;
        int v = (int)v128;
        if (f < 0) {
            throw std::runtime_error("Negative flow value in: " + path);
        }
        if (!is_right_weak_bruhat_cover(perms[u], perms[v])) {
            throw std::runtime_error(
                "Invalid Weak-Bruhat cover edge (" + std::to_string(u) + "," + std::to_string(v) + ") in: " + path
            );
        }
        uint64_t key = ((uint64_t)(uint32_t)u << 32) | (uint32_t)v;
        if (!seen.insert(key).second) {
            throw std::runtime_error("Duplicate edge in: " + path);
        }
        res[u] = checked_add_i128(res[u], f, path);
        res[v] = checked_add_i128(res[v], -f, path);
        ++count;
    }
    if (count != nz) {
        throw std::runtime_error(
            "Edge count mismatch in " + path + ": expected " + std::to_string(nz) + ", read " + std::to_string(count)
        );
    }

    for (int u = 0; u < N; ++u) {
        if (res[u] < 0) {
            throw std::runtime_error(
                "Conservation violated at perm " + std::to_string(u) + " in " + path +
                ": residual=" + to_string_i128(res[u])
            );
        }
    }
}

static void verify_all_flows_cpp(const std::string& certs_dir) {
    std::cout << "[2/4] Verifying Theorem 3B: All 38 exact __int128_t Weak-Bruhat flow certificates...\n";
    std::ifstream minf(certs_dir + "/manifest.txt");
    if (!minf) throw std::runtime_error("Cannot open manifest.txt in " + certs_dir);

    std::set<std::pair<int, int>> expected_pairs;
    const std::vector<std::pair<int, int>> m0s = {{3, 3}, {4, 5}, {5, 7}, {6, 9}, {7, 12}, {8, 14}};
    for (auto [r, m0] : m0s) for (int m = 2; m < m0; ++m) expected_pairs.insert({r, m});

    std::set<std::pair<int, int>> seen_pairs;
    std::string line;
    int verified = 0;
    while (std::getline(minf, line)) {
        if (line.empty() || line[0] == '#') continue;
        auto toks = split_ws(line);
        if (toks.empty()) continue;
        if (toks.size() != 7) {
            throw std::runtime_error("Bad manifest row (expected 7 tokens): " + line);
        }
        i128 r128 = parse_i128(toks[0]);
        i128 m128 = parse_i128(toks[1]);
        i128 A = parse_i128(toks[2]);
        i128 B = parse_i128(toks[3]);
        i128 E = parse_i128(toks[4]);
        i128 nz128 = parse_i128(toks[5]);
        if (r128 < 3 || r128 > 8 || m128 < 2 || m128 > 100 || nz128 < 0 || nz128 > 100000000) {
            throw std::runtime_error("Out-of-range manifest integers: " + line);
        }
        int r = (int)r128, m = (int)m128, nz = (int)nz128;
        verify_single_flow_cpp(certs_dir + "/" + toks[6], true, r, m, A, B, E, nz);
        seen_pairs.insert({r, m});
        ++verified;
    }
    if (seen_pairs != expected_pairs) {
        throw std::runtime_error("Incomplete (r, m) coverage in manifest.txt!");
    }
    std::cout << "  [PASS] All " << verified << " exact flow certificates verified in clean-room C++17 __int128_t.\n";
}

// ---------------------------------------------------------------------------
// 3. Theorem 4: Exact Convex-Hull Phase Transition at r = 9 (asymptotic + BigInt finite-q)
// ---------------------------------------------------------------------------
static void verify_rank9_barrier_cpp() {
    std::cout << "[3/4] Verifying Theorem 4: Exact rank-9 convex-hull barrier (asymptotic + BigInt finite-q)...\n";
    // Asymptotic r = 3..20
    for (int r = 3; r <= 20; ++r) {
        i128 pow3 = 1, pow2 = 1;
        for (int i = 0; i < r; ++i) { pow3 *= 3; pow2 *= 2; }
        i128 lhs = pow3 - binom128(r + 2, 2) - (i128)2 * (r + 1) * (pow2 - r - 1);
        i128 rhs_sq = (i128)2 * r * (r + 1) * (pow2 - r - 1) * (pow2 - r - 1);
        bool crosses = (lhs > 0) && (lhs * lhs > rhs_sq);
        if (r <= 8 && crosses) throw std::runtime_error("Unexpected crossing at r=" + std::to_string(r));
        if (r >= 9 && !crosses) throw std::runtime_error("Missing crossing at r=" + std::to_string(r));
    }

    // Finite realizable witnesses: lambda = 1/D, check:
    //   M2 = ((D-1)*m2 + m1 * 2^r) / (D * m1)
    //   M3 = ((D-1)*m3 + m1 * 3^r) / (D * m1)
    //   M2^2 < M3  <==>  ((D-1)*m2 + m1*2^r)^2 < D * m1 * ((D-1)*m3 + m1*3^r)
    struct Witness { int r; uint64_t q; uint64_t D; };
    const std::vector<Witness> wits = {{9, 7, 62}, {10, 4, 70}, {11, 3, 82}, {12, 2, 129}};
    for (auto w : wits) {
        auto qb = qbin_table(w.r, w.q);
        // Compute M_{PG(r-1, q)}(1, 2, 3) via exact BigInt matrix DP
        std::vector<std::vector<BigInt>> T(w.r + 1, std::vector<BigInt>(w.r + 1));
        for (int i = 0; i <= w.r; ++i) {
            for (int j = i; j <= w.r; ++j) {
                int d = j - i;
                T[i][j] = BigInt::mul(qb[w.r - i][d], BigInt::pow_u64(w.q, d * (d - 1) / 2));
            }
        }
        std::vector<BigInt> v(w.r + 1);
        v[0] = BigInt(1);
        BigInt M[4];
        for (int step = 1; step <= 3; ++step) {
            std::vector<BigInt> nv(w.r + 1);
            for (int i = 0; i <= w.r; ++i) {
                for (int j = i; j <= w.r; ++j) {
                    nv[j] = BigInt::add(nv[j], BigInt::mul(v[i], T[i][j]));
                }
            }
            v = std::move(nv);
            M[step] = v[w.r];
        }
        BigInt m1 = M[1], m2 = M[2], m3 = M[3];
        BigInt num_M2 = BigInt::add(BigInt::mul(BigInt(w.D - 1), m2), BigInt::mul(m1, BigInt::pow_u64(2, w.r)));
        BigInt lhs = BigInt::mul(num_M2, num_M2);
        BigInt rhs_inner = BigInt::add(BigInt::mul(BigInt(w.D - 1), m3), BigInt::mul(m1, BigInt::pow_u64(3, w.r)));
        BigInt rhs = BigInt::mul(BigInt::mul(BigInt(w.D), m1), rhs_inner);
        if (!BigInt::lt(lhs, rhs)) {
            throw std::runtime_error("Finite PG barrier check failed at r=" + std::to_string(w.r));
        }
    }
    std::cout << "  [PASS] Asymptotic transition (r<=8 vs r>=9) and finite BigInt witnesses (9,7),(10,4),(11,3),(12,2) verified.\n";
}

// ---------------------------------------------------------------------------
// 4. Direct poset verification of Theorems 1 & 5 on explicit non-paving coalescence
// ---------------------------------------------------------------------------
struct PosetResult {
    int r;
    std::vector<i128> beta;   // indexed by bitmask S subseteq {0..r-2}
    std::vector<i128> beta_d;
    std::vector<i128> Z, M;
    std::vector<i128> H_star, F_star;
};

static PosetResult analyze_poset_cpp(const std::vector<std::vector<uint32_t>>& flats_by_rank) {
    int r = (int)flats_by_rank.size() - 1;
    std::vector<uint32_t> all_f;
    for (int k = 0; k <= r; ++k) for (uint32_t x : flats_by_rank[k]) all_f.push_back(x);
    int nf = (int)all_f.size();

    auto sub = [](uint32_t a, uint32_t b) { return (a & b) == a; };

    int num_masks = 1 << (r - 1);
    std::vector<i128> alpha(num_masks, 0), beta(num_masks, 0);
    for (int mask = 0; mask < num_masks; ++mask) {
        if (mask == 0) { alpha[mask] = 1; continue; }
        std::vector<int> ranks;
        for (int b = 0; b < r - 1; ++b) if ((mask >> b) & 1) ranks.push_back(b + 1);
        std::vector<i128> cur(flats_by_rank[ranks[0]].size(), 1);
        for (size_t idx = 1; idx < ranks.size(); ++idx) {
            const auto& prev_f = flats_by_rank[ranks[idx - 1]];
            const auto& next_f = flats_by_rank[ranks[idx]];
            std::vector<i128> nxt(next_f.size(), 0);
            for (size_t i = 0; i < prev_f.size(); ++i)
                for (size_t j = 0; j < next_f.size(); ++j)
                    if (sub(prev_f[i], next_f[j])) nxt[j] += cur[i];
            cur = std::move(nxt);
        }
        i128 s = 0;
        for (i128 c : cur) s += c;
        alpha[mask] = s;
    }
    for (int mask = 0; mask < num_masks; ++mask) {
        int pc_m = __builtin_popcount(mask);
        i128 val = 0;
        for (int sub_m = mask; ; sub_m = (sub_m - 1) & mask) {
            int pc_s = __builtin_popcount(sub_m);
            if ((pc_m - pc_s) % 2 == 0) val += alpha[sub_m];
            else val -= alpha[sub_m];
            if (sub_m == 0) break;
        }
        beta[mask] = val;
    }
    std::vector<i128> beta_d(r, 0);
    for (int mask = 0; mask < num_masks; ++mask) beta_d[__builtin_popcount(mask)] += beta[mask];

    std::vector<std::vector<i128>> mu(nf, std::vector<i128>(nf, 0));
    for (int i = 0; i < nf; ++i) {
        mu[i][i] = 1;
        for (int j = i + 1; j < nf; ++j) {
            if (sub(all_f[i], all_f[j])) {
                i128 s = 0;
                for (int k = i; k < j; ++k) if (sub(all_f[i], all_f[k]) && sub(all_f[k], all_f[j])) s += mu[i][k];
                mu[i][j] = -s;
            }
        }
    }

    auto pow_top = [&](bool use_abs_mu) {
        std::vector<i128> v(nf, 0);
        v[0] = 1;
        std::vector<i128> out(7, 0);
        for (int m = 1; m <= 6; ++m) {
            std::vector<i128> nv(nf, 0);
            for (int i = 0; i < nf; ++i) {
                if (v[i] == 0) continue;
                for (int j = i; j < nf; ++j) {
                    if (!sub(all_f[i], all_f[j])) continue;
                    i128 w = use_abs_mu ? (mu[i][j] < 0 ? -mu[i][j] : mu[i][j]) : 1;
                    nv[j] += v[i] * w;
                }
            }
            v = std::move(nv);
            out[m] = v[nf - 1];
        }
        return out;
    };

    auto Z = pow_top(false);
    auto M = pow_top(true);

    int full = num_masks - 1;
    std::vector<i128> Gamma(r, 0), Gtilde(r, 0);
    for (int mask = 0; mask < num_masks; ++mask) {
        if ((mask & (mask << 1)) != 0) continue; // not stable
        i128 c = beta[full ^ mask];
        int sz = __builtin_popcount(mask);
        Gtilde[sz] += c;
        if (((mask >> (r - 2)) & 1) == 0) Gamma[sz] += c;
    }

    auto expand = [](const std::vector<i128>& g, int deg) {
        std::vector<i128> p(deg + 1, 0);
        for (size_t k = 0; k < g.size(); ++k) {
            if (g[k] == 0) continue;
            int rem = deg - 2 * (int)k;
            for (int j = 0; j <= rem; ++j) p[k + j] += g[k] * binom128(rem, j);
        }
        return p;
    };

    return {r, beta, beta_d, Z, M, expand(Gamma, r - 1), expand(Gtilde, r)};
}

static void verify_theorems_1_and_5_cpp() {
    std::cout << "[4/4] Verifying Theorems 1 & 5: Vandermonde, reciprocity, & non-paving coalescence...\n";
    uint32_t L1 = 0b0000111, L2 = 0b0111000, H = 0b0111111, E = 0b1111111;
    std::vector<uint32_t> rk0 = {0}, rk1, rk2 = {L1, L2}, rk3_M, rk3_Mp = {H};
    for (int i = 0; i < 7; ++i) rk1.push_back(1U << i);
    for (int a = 0; a < 3; ++a) for (int b = 3; b < 6; ++b) rk2.push_back((1U << a) | (1U << b));
    for (int x = 0; x < 6; ++x) rk2.push_back((1U << x) | (1U << 6));
    for (int b = 3; b < 6; ++b) rk3_M.push_back(L1 | (1U << b));
    for (int a = 0; a < 3; ++a) rk3_M.push_back(L2 | (1U << a));
    rk3_M.push_back(L1 | (1U << 6)); rk3_M.push_back(L2 | (1U << 6));
    rk3_Mp.push_back(L1 | (1U << 6)); rk3_Mp.push_back(L2 | (1U << 6));
    for (int a = 0; a < 3; ++a) for (int b = 3; b < 6; ++b) {
        uint32_t fl = (1U << a) | (1U << b) | (1U << 6);
        rk3_M.push_back(fl);
        rk3_Mp.push_back(fl);
    }

    std::vector<uint32_t> rk1_H, rk2_H = {L1, L2}, rk3_H;
    for (int i = 0; i < 6; ++i) rk1_H.push_back(1U << i);
    for (int a = 0; a < 3; ++a) for (int b = 3; b < 6; ++b) rk2_H.push_back((1U << a) | (1U << b));
    for (int b = 3; b < 6; ++b) rk3_H.push_back(L1 | (1U << b));
    for (int a = 0; a < 3; ++a) rk3_H.push_back(L2 | (1U << a));

    auto rM = analyze_poset_cpp({rk0, rk1, rk2, rk3_M, {E}});
    auto rMp = analyze_poset_cpp({rk0, rk1, rk2, rk3_Mp, {E}});
    auto rMH = analyze_poset_cpp({rk0, rk1_H, rk2_H, rk3_H, {H}});
    auto rTr = analyze_poset_cpp({rk0, rk1, rk2, {E}});

    // Theorem 1: Vandermonde & reciprocity on M and M'
    for (const auto& res : {rM, rMp}) {
        for (int m = 1; m <= 6; ++m) {
            i128 mv = 0, zv = 0;
            for (int d = 0; d < res.r; ++d) {
                mv += res.beta_d[d] * binom128(m + d, res.r);
                zv += res.beta_d[d] * binom128(m + res.r - 1 - d, res.r);
            }
            if (res.M[m] != mv || res.Z[m] != zv) {
                throw std::runtime_error("Vandermonde check failed!");
            }
        }
    }

    // Theorem 5: Universal truncation & non-paving coalescence
    auto check_trunc = [&](const PosetResult& P) {
        for (int i = 0; i <= 4; ++i) {
            i128 lhs = P.F_star[i];
            i128 rhs = (i < 4 ? P.H_star[i] : 0) + (i > 0 ? P.H_star[i - 1] : 0)
                     + (i >= 1 && i <= 3 ? rTr.H_star[i - 1] : 0);
            if (lhs != rhs) throw std::runtime_error("Universal truncation failed!");
        }
    };
    check_trunc(rM);
    check_trunc(rMp);

    for (int i = 0; i < 4; ++i) {
        if (rMp.H_star[i] != rM.H_star[i] - rMH.H_star[i])
            throw std::runtime_error("Coalescence H* subtraction failed!");
    }
    for (int i = 0; i <= 4; ++i) {
        i128 sub = (i < 4 ? rMH.H_star[i] : 0) + (i > 0 ? rMH.H_star[i - 1] : 0);
        if (rMp.F_star[i] != rM.F_star[i] - sub)
            throw std::runtime_error("Coalescence F* subtraction failed!");
    }
    for (int mask = 0; mask < 8; ++mask) {
        bool has_top = ((mask >> 2) & 1) != 0;
        i128 exp = has_top ? (rM.beta[mask] - rMH.beta[mask]) : rM.beta[mask];
        if (rMp.beta[mask] != exp) throw std::runtime_error("Coalescence beta_M(S) failed!");
    }
    std::cout << "  [PASS] Theorems 1 & 5 verified on explicit non-paving coalescence.\n";
}

int main(int argc, char** argv) {
    try {
        if (argc == 3 && std::string(argv[1]) == "--single-flow") {
            verify_single_flow_cpp(argv[2]);
            std::cout << "SINGLE_FLOW_PASS\n";
            return 0;
        }
        std::string certs_dir = (argc > 1)
            ? argv[1]
            : "data/certs";
        verify_taylor_cpp();
        verify_all_flows_cpp(certs_dir);
        verify_rank9_barrier_cpp();
        verify_theorems_1_and_5_cpp();
        std::cout << "\nALL C++17 CLEAN-ROOM EXACT CHECKS PASSED (ZERO FLOATS, ZERO DISCREPANCIES).\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "VERIFICATION_FAILED: " << ex.what() << "\n";
        return 1;
    }
}
