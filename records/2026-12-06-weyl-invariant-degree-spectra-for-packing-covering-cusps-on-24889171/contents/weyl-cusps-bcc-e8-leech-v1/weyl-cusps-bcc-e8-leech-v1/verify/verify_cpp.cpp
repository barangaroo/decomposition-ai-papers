// Verifier 2 (Clean-room standalone C++17, ZERO floats, ZERO shared code with Python)
// for Weyl-Invariant Degree Spectra for Packing-Covering Cusps on BCC, E_8,
// and Leech Lambda_24, and Smooth Polynomial Convex Bodies.
//
// Independent algorithms vs verify_py.py:
//   1. Explicit closed-form binomial hypergeometric sums for P_{2l}(sqrt(y)) and
//      C_{2l}^{(3)}(sqrt(y)) (NOT the coupled 2-step recurrence).
//   2. Custom arbitrary-precision BigInt / BigRat (base 10^9) + Bareiss integer
//      determinant and Cramer alcove inversion (NOT rational Gauss-Jordan).
//   3. Independent exact BigInt integer-square-root derivations of BOTH the BCC
//      Laplace tail cutoff N0 and the E_8 O(n^{-3}) tail bound at 2l = 22.
//   4. Full 1080x1080 Gaussian elimination mod 1000000009 (different prime!) for
//      rank_Q(ev_{V2160}) = 294, PLUS exact integer Gram idempotency
//      (G_R^2 = 180 G_R, K_FF^2 = 34560 K_FF) and exact cross-kernel identities
//      proving rank_R(ev_{V240}) = rank_R(avg_{F135}) = 84 and kernel equality.
//   5. Independent Golay G_24 verification and direct 196,560-vector Leech
//      inner-product loops across v_0 and ALL 24 coordinate vectors +-sqrt(2) e_k.
//   6. Strict verification of EVERY field in certs/certificates.json.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// ============================================================================
// Arbitrary-precision BigInt (base 10^9) & BigRat — zero floating-point!
// ============================================================================
struct BigInt {
    static constexpr uint32_t BASE = 1000000000u;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) return;
        uint64_t u;
        if (v < 0) { sign = -1; u = static_cast<uint64_t>(-(v + 1)) + 1ULL; }
        else { sign = 1; u = static_cast<uint64_t>(v); }
        while (u > 0) { d.push_back(static_cast<uint32_t>(u % BASE)); u /= BASE; }
    }
    static BigInt from_string(const std::string& s) {
        BigInt res;
        size_t pos = 0;
        int sg = 1;
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t')) ++pos;
        if (pos < s.size() && s[pos] == '-') { sg = -1; ++pos; }
        else if (pos < s.size() && s[pos] == '+') { ++pos; }
        if (pos >= s.size()) throw std::runtime_error("Empty BigInt");
        for (; pos < s.size(); ++pos) {
            if (s[pos] < '0' || s[pos] > '9') throw std::runtime_error("Bad BigInt: " + s);
            res = res * BigInt(10) + BigInt(s[pos] - '0');
        }
        if (res.sign != 0) res.sign = sg;
        return res;
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    bool is_zero() const { return sign == 0; }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }
    BigInt abs() const { BigInt r = *this; if (r.sign < 0) r.sign = 1; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0; ) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0ULL) + (i < b.d.size() ? b.d[i] : 0ULL);
            r.d[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        r.sign = r.d.empty() ? 0 : 1;
        return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size());
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t diff = static_cast<int64_t>(a.d[i]) - (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0LL) - borrow;
            if (diff < 0) { diff += BASE; borrow = 1; } else { borrow = 0; }
            r.d[i] = static_cast<uint32_t>(diff);
        }
        r.sign = 1;
        r.trim();
        return r;
    }

    friend bool operator==(const BigInt& a, const BigInt& b) { return a.sign == b.sign && a.d == b.d; }
    friend bool operator!=(const BigInt& a, const BigInt& b) { return !(a == b); }
    friend bool operator<(const BigInt& a, const BigInt& b) {
        if (a.sign != b.sign) return a.sign < b.sign;
        if (a.sign == 0) return false;
        int c = cmp_abs(a, b);
        return a.sign > 0 ? (c < 0) : (c > 0);
    }
    friend bool operator<=(const BigInt& a, const BigInt& b) { return !(b < a); }
    friend bool operator>(const BigInt& a, const BigInt& b) { return b < a; }
    friend bool operator>=(const BigInt& a, const BigInt& b) { return !(a < b); }

    friend BigInt operator+(const BigInt& a, const BigInt& b) {
        if (a.sign == 0) return b;
        if (b.sign == 0) return a;
        if (a.sign == b.sign) { BigInt r = add_abs(a, b); r.sign = a.sign; return r; }
        int c = cmp_abs(a, b);
        if (c == 0) return BigInt(0);
        if (c > 0) { BigInt r = sub_abs(a, b); r.sign = a.sign; return r; }
        BigInt r = sub_abs(b, a); r.sign = b.sign; return r;
    }
    friend BigInt operator-(const BigInt& a, const BigInt& b) { return a + (-b); }
    friend BigInt operator*(const BigInt& a, const BigInt& b) {
        if (a.sign == 0 || b.sign == 0) return BigInt(0);
        BigInt r;
        r.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + static_cast<uint64_t>(a.d[i]) * b.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) r.d[i + b.d.size()] += static_cast<uint32_t>(carry);
        }
        r.sign = a.sign * b.sign;
        r.trim();
        return r;
    }

    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("Division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a.abs()};
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint32_t bv = b.d[0];
            BigInt q; q.d.resize(a.d.size());
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0; ) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / bv);
                rem = cur % bv;
            }
            q.sign = 1; q.trim();
            return {q, BigInt(static_cast<int64_t>(rem))};
        }
        BigInt q; q.d.assign(a.d.size(), 0);
        BigInt rem;
        for (size_t i = a.d.size(); i-- > 0; ) {
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i] != 0) { rem.d.push_back(a.d[i]); rem.sign = 1; }
            if (cmp_abs(rem, b) < 0) continue;
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = b.abs() * BigInt(static_cast<int64_t>(mid));
                int cc = cmp_abs(prod, rem);
                if (cc <= 0) { best = mid; lo = mid + 1; }
                else { hi = mid - 1; }
            }
            q.d[i] = best;
            rem = sub_abs(rem, b.abs() * BigInt(static_cast<int64_t>(best)));
        }
        q.sign = 1; q.trim();
        return {q, rem};
    }

    friend BigInt operator/(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b);
        if (!q.is_zero()) q.sign = a.sign * b.sign;
        return q;
    }
    friend BigInt operator%(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b);
        if (!r.is_zero()) r.sign = a.sign;
        return r;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs(); b = b.abs();
        while (!b.is_zero()) { BigInt t = a % b; a = std::move(b); b = std::move(t); }
        return a;
    }
    static BigInt pow_u(BigInt base, uint32_t exp) {
        BigInt res(1);
        while (exp > 0) {
            if (exp & 1u) res = res * base;
            exp >>= 1u;
            if (exp > 0) base = base * base;
        }
        return res;
    }
    // Exact integer ceiling square root: smallest M >= 0 with M * M * num >= target
    static BigInt isqrt_ceil_ratio(const BigInt& target, const BigInt& num) {
        BigInt q_ceil = (target + num - BigInt(1)) / num;
        if (q_ceil <= BigInt(0)) return BigInt(0);
        BigInt lo(0), hi(1);
        while (hi * hi < q_ceil) hi = hi * BigInt(2);
        while (lo < hi) {
            BigInt mid = (lo + hi) / BigInt(2);
            if (mid * mid * num >= target) hi = mid;
            else lo = mid + BigInt(1);
        }
        return lo;
    }
    std::string to_string() const {
        if (sign == 0) return "0";
        std::ostringstream oss;
        if (sign < 0) oss << '-';
        oss << d.back();
        for (size_t i = d.size() - 1; i-- > 0; ) {
            std::string s = std::to_string(d[i]);
            oss << std::string(9 - s.size(), '0') << s;
        }
        return oss.str();
    }
};

struct BigRat {
    BigInt num, den;
    BigRat() : num(0), den(1) {}
    BigRat(int64_t n, int64_t d = 1) : num(n), den(d) { norm(); }
    BigRat(BigInt n, BigInt d = BigInt(1)) : num(std::move(n)), den(std::move(d)) { norm(); }
    void norm() {
        if (den.is_zero()) throw std::runtime_error("Zero denominator");
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den.sign < 0) { num = -num; den = -den; }
        BigInt g = BigInt::gcd(num, den);
        if (g > BigInt(1)) { num = num / g; den = den / g; }
    }
    static BigRat from_string(const std::string& s) {
        auto slash = s.find('/');
        if (slash == std::string::npos) return BigRat(BigInt::from_string(s), BigInt(1));
        return BigRat(BigInt::from_string(s.substr(0, slash)),
                      BigInt::from_string(s.substr(slash + 1)));
    }
    std::string to_string() const { return num.to_string() + "/" + den.to_string(); }
    friend BigRat operator+(const BigRat& a, const BigRat& b) { return BigRat(a.num * b.den + b.num * a.den, a.den * b.den); }
    friend BigRat operator-(const BigRat& a, const BigRat& b) { return BigRat(a.num * b.den - b.num * a.den, a.den * b.den); }
    friend BigRat operator*(const BigRat& a, const BigRat& b) { return BigRat(a.num * b.num, a.den * b.den); }
    friend BigRat operator/(const BigRat& a, const BigRat& b) { return BigRat(a.num * b.den, a.den * b.num); }
    friend bool operator==(const BigRat& a, const BigRat& b) { return a.num == b.num && a.den == b.den; }
    friend bool operator!=(const BigRat& a, const BigRat& b) { return !(a == b); }
    friend bool operator<(const BigRat& a, const BigRat& b) { return a.num * b.den < b.num * a.den; }
    friend bool operator<=(const BigRat& a, const BigRat& b) { return !(b < a); }
    friend bool operator>(const BigRat& a, const BigRat& b) { return b < a; }
    friend bool operator>=(const BigRat& a, const BigRat& b) { return !(a < b); }
    static BigRat pow_u(const BigRat& a, uint32_t e) { return BigRat(BigInt::pow_u(a.num, e), BigInt::pow_u(a.den, e)); }
};

static void req(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "[verify_cpp] ASSERTION FAILED: " << msg << "\n";
        std::exit(1);
    }
}

static BigInt binom_big(int n, int k) {
    if (k < 0 || k > n) return BigInt(0);
    if (k > n - k) k = n - k;
    BigInt r(1);
    for (int i = 1; i <= k; ++i) r = (r * BigInt(n - k + i)) / BigInt(i);
    return r;
}

static BigRat legendre_even_direct(int ell, const BigRat& y) {
    int n = 2 * ell;
    BigInt p = y.num, q = y.den;
    std::vector<BigInt> p_pow(ell + 1, BigInt(1)), q_pow(ell + 1, BigInt(1));
    for (int i = 1; i <= ell; ++i) { p_pow[i] = p_pow[i - 1] * p; q_pow[i] = q_pow[i - 1] * q; }
    BigInt acc(0);
    for (int j = 0; j <= ell; ++j) {
        BigInt term = binom_big(n, j) * binom_big(2 * n - 2 * j, n) * p_pow[ell - j] * q_pow[j];
        if (j & 1) acc = acc - term;
        else acc = acc + term;
    }
    BigInt den = BigInt::pow_u(BigInt(2), static_cast<uint32_t>(n)) * q_pow[ell];
    return BigRat(acc, den);
}

static BigRat gegenbauer3_norm_even_direct(int ell, const BigRat& y) {
    int n = 2 * ell;
    BigInt p = y.num, q = y.den;
    std::vector<BigInt> p_pow(ell + 1, BigInt(1)), q_pow(ell + 1, BigInt(1));
    for (int i = 1; i <= ell; ++i) { p_pow[i] = p_pow[i - 1] * p; q_pow[i] = q_pow[i - 1] * q; }
    BigInt acc(0);
    for (int j = 0; j <= ell; ++j) {
        int m = n - 2 * j;
        BigInt c = binom_big(n - j + 2, j) * BigInt((m + 2) * (m + 1) / 2);
        BigInt term = c * BigInt::pow_u(BigInt(4), static_cast<uint32_t>(ell - j)) * p_pow[ell - j] * q_pow[j];
        if (j & 1) acc = acc - term;
        else acc = acc + term;
    }
    BigInt c1 = binom_big(n + 5, 5);
    return BigRat(acc, q_pow[ell] * c1);
}

static BigInt bareiss_det(std::vector<std::vector<BigInt>> M) {
    int n = static_cast<int>(M.size());
    int sgn = 1;
    BigInt prev(1);
    for (int k = 0; k < n; ++k) {
        int piv = -1;
        for (int r = k; r < n; ++r) {
            if (!M[r][k].is_zero()) { piv = r; break; }
        }
        if (piv == -1) return BigInt(0);
        if (piv != k) { std::swap(M[k], M[piv]); sgn = -sgn; }
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                M[i][j] = (M[k][k] * M[i][j] - M[i][k] * M[k][j]) / prev;
            }
            M[i][k] = BigInt(0);
        }
        prev = M[k][k];
    }
    return sgn < 0 ? -M[n - 1][n - 1] : M[n - 1][n - 1];
}

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) r = static_cast<uint64_t>((__uint128_t)r * a % m);
        a = static_cast<uint64_t>((__uint128_t)a * a % m);
        e >>= 1ULL;
    }
    return r;
}

// Strict JSON extractors (strings, ints, string arrays, int arrays, nested blocks)
static std::string extract_json_str(const std::string& content, const std::string& key) {
    std::regex re("\"" + key + "\"\\s*:\\s*\"([^\"]+)\"");
    std::smatch m;
    req(std::regex_search(content, m, re), "Missing JSON string key: " + key);
    return m[1].str();
}
static int64_t extract_json_int(const std::string& content, const std::string& key) {
    std::regex re("\"" + key + "\"\\s*:\\s*(-?[0-9]+)");
    std::smatch m;
    req(std::regex_search(content, m, re), "Missing JSON int key: " + key);
    return std::stoll(m[1].str());
}
static std::vector<std::string> extract_json_str_array(const std::string& content, const std::string& key) {
    auto pos = content.find("\"" + key + "\"");
    req(pos != std::string::npos, "Missing JSON array key: " + key);
    auto lb = content.find('[', pos);
    auto rb = content.find(']', lb);
    req(lb != std::string::npos && rb != std::string::npos, "Malformed JSON array: " + key);
    std::string sub = content.substr(lb + 1, rb - lb - 1);
    std::vector<std::string> out;
    std::regex re("\"([^\"]+)\"");
    for (std::sregex_iterator it(sub.begin(), sub.end(), re), end; it != end; ++it) {
        out.push_back((*it)[1].str());
    }
    return out;
}
static std::vector<int64_t> extract_json_int_array(const std::string& content, const std::string& key) {
    auto pos = content.find("\"" + key + "\"");
    req(pos != std::string::npos, "Missing JSON int array key: " + key);
    auto lb = content.find('[', pos);
    auto rb = content.find(']', lb);
    req(lb != std::string::npos && rb != std::string::npos, "Malformed JSON int array: " + key);
    std::string sub = content.substr(lb + 1, rb - lb - 1);
    std::vector<int64_t> out;
    std::regex re("-?[0-9]+");
    for (std::sregex_iterator it(sub.begin(), sub.end(), re), end; it != end; ++it) {
        out.push_back(std::stoll((*it)[0].str()));
    }
    return out;
}
static std::string extract_json_object(const std::string& content, const std::string& key) {
    auto pos = content.find("\"" + key + "\"");
    req(pos != std::string::npos, "Missing JSON object key: " + key);
    auto lb = content.find('{', pos);
    req(lb != std::string::npos, "Malformed JSON object: " + key);
    int depth = 0;
    for (size_t i = lb; i < content.size(); ++i) {
        if (content[i] == '{') ++depth;
        else if (content[i] == '}') {
            --depth;
            if (depth == 0) return content.substr(lb, i - lb + 1);
        }
    }
    req(false, "Unterminated JSON object: " + key);
    return "";
}

int main(int argc, char** argv) {
    std::string cert_json;
    bool has_cert = false;
    if (argc > 1) {
        std::ifstream ifs(argv[1]);
        req(ifs.good(), std::string("Cannot open cert file: ") + argv[1]);
        std::ostringstream oss;
        oss << ifs.rdbuf();
        cert_json = oss.str();
        has_cert = true;
        req(extract_json_str(cert_json, "schema") == "weyl_cusps_v2", "Cert mismatch: schema");
    }

    // ========================================================================
    // PART 1: 3D BCC — Bareiss 14x14 KKT det, Laplace cutoff from scratch, direct P_{2l}
    // ========================================================================
    {
        int U4[4][3] = {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
        int holes[3][4][3] = {
            {{2,1,0},{-2,1,0},{0,-1,-2},{0,-1,2}},
            {{0,2,1},{0,-2,1},{-2,0,-1},{2,0,-1}},
            {{1,0,2},{1,0,-2},{-1,-2,0},{-1,2,0}}
        };
        for (int h = 0; h < 3; ++h) {
            for (int c = 0; c < 3; ++c) {
                int s = 0;
                for (int q = 0; q < 4; ++q) s += holes[h][q][c];
                req(s == 0, "BCC hole not equicentric");
            }
        }
        auto qrow = [](const int v[3], int mult) -> std::vector<int64_t> {
            return {
                mult * (v[0]*v[0] - v[2]*v[2]),
                mult * (v[1]*v[1] - v[2]*v[2]),
                mult * (2*v[0]*v[1]),
                mult * (2*v[0]*v[2]),
                mult * (2*v[1]*v[2])
            };
        };
        std::vector<std::vector<BigInt>> K14(14, std::vector<BigInt>(14, BigInt(0)));
        int row_idx = 0;
        auto r0 = qrow(U4[0], 1);
        for (int p = 1; p < 4; ++p) {
            auto rp = qrow(U4[p], 1);
            for (int j = 0; j < 5; ++j) K14[row_idx][j] = BigInt(rp[j] - r0[j]);
            ++row_idx;
        }
        for (int h = 0; h < 3; ++h) {
            auto b0 = qrow(holes[h][0], 1);
            for (int q = 1; q < 4; ++q) {
                auto bq = qrow(holes[h][q], 1);
                for (int j = 0; j < 5; ++j) K14[row_idx][j] = BigInt(bq[j] - b0[j]);
                for (int c = 0; c < 3; ++c) K14[row_idx][5 + 3*h + c] = BigInt(holes[h][q][c] - holes[h][0][c]);
                ++row_idx;
            }
        }
        std::vector<int64_t> avgS[3];
        for (int h = 0; h < 3; ++h) {
            avgS[h].assign(5, 0);
            for (int q = 0; q < 4; ++q) {
                auto bq = qrow(holes[h][q], 1);
                for (int j = 0; j < 5; ++j) avgS[h][j] += bq[j];
            }
        }
        for (int h = 1; h < 3; ++h) {
            for (int j = 0; j < 5; ++j) K14[row_idx][j] = BigInt(avgS[h][j] - avgS[0][j]);
            ++row_idx;
        }
        BigInt det_int = bareiss_det(K14);
        BigInt det_scale = BigInt::pow_u(BigInt(3), 3) * BigInt::pow_u(BigInt(5), 9) * BigInt::pow_u(BigInt(20), 2);
        BigRat det_K14(det_int, det_scale);
        req(!det_K14.num.is_zero(), "BCC KKT 14x14 det is zero");

        // Derive BCC Laplace tail cutoff N0_cutoff from scratch via exact BigInt isqrt!
        std::vector<std::pair<BigRat, BigRat>> bcc_offdiag = {
            {BigRat(6, 8), BigRat(1, 9)},
            {BigRat(2, 24), BigRat(0, 1)},
            {BigRat(4, 24), BigRat(1, 25)},
            {BigRat(8, 24), BigRat(4, 25)},
            {BigRat(2, 24), BigRat(9, 25)},
            {BigRat(6, 24), BigRat(16, 25)},
            {BigRat(24, 24), BigRat(1, 15)},
            {BigRat(24, 24), BigRat(9, 15)},
        };
        BigRat S_inv_sin_ub(0, 1);
        BigInt scale12 = BigInt::pow_u(BigInt(10), 12);
        BigInt scale6 = BigInt::pow_u(BigInt(10), 6);
        for (const auto& [w, y] : bcc_offdiag) {
            BigRat one_m_y = BigRat(1, 1) - y;
            BigInt M = BigInt::isqrt_ceil_ratio(scale12 * one_m_y.den, one_m_y.num);
            BigRat u(M, scale6);
            req(u * u * one_m_y >= BigRat(1, 1), "BCC inv_sin bound invalid");
            S_inv_sin_ub = S_inv_sin_ub + w * u;
        }
        BigRat N_cutoff_rat = BigRat(9 * 355, 226) * S_inv_sin_ub * S_inv_sin_ub;
        BigInt N0_big = (N_cutoff_rat.num / N_cutoff_rat.den) + BigInt(1);
        req(BigRat(N0_big, BigInt(1)) > N_cutoff_rat, "BCC cutoff N0 not strictly above bound");
        int N0_cutoff = std::stoi(N0_big.to_string());
        int max_ell = 148;
        req(2 * max_ell >= N0_cutoff, "BCC max_ell below computed cutoff N0");

        auto N_bcc_direct = [](int ell) -> BigRat {
            BigRat a88 = BigRat(1, 4) + BigRat(3, 4) * legendre_even_direct(ell, BigRat(1, 9));
            BigRat a2424 = BigRat(2, 24)
                + BigRat(2, 24) * legendre_even_direct(ell, BigRat(0, 1))
                + BigRat(4, 24) * legendre_even_direct(ell, BigRat(1, 25))
                + BigRat(8, 24) * legendre_even_direct(ell, BigRat(4, 25))
                + BigRat(2, 24) * legendre_even_direct(ell, BigRat(9, 25))
                + BigRat(6, 24) * legendre_even_direct(ell, BigRat(16, 25));
            BigRat a824 = BigRat(1, 2) * (legendre_even_direct(ell, BigRat(1, 15))
                                          + legendre_even_direct(ell, BigRat(3, 5)));
            return a88 + a2424 - BigRat(2, 1) * a824;
        };
        req(N_bcc_direct(1) == BigRat(0, 1), "BCC 2l=2 must vanish");
        BigRat min_val(100, 1);
        int min_deg = -1;
        for (int ell = 2; ell <= max_ell; ++ell) {
            BigRat v = N_bcc_direct(ell);
            req(v > BigRat(0, 1), "BCC N_BCC(" + std::to_string(2*ell) + ") <= 0");
            if (v < min_val) { min_val = v; min_deg = 2 * ell; }
        }
        req(min_deg == 18, "BCC min_deg != 18");
        if (has_cert) {
            std::string bcc_obj = extract_json_object(cert_json, "bcc");
            req(BigRat::from_string(extract_json_str(bcc_obj, "kkt_14x14_det")) == det_K14, "Cert mismatch: kkt_14x14_det");
            req(extract_json_int(bcc_obj, "laplace_cutoff_N0") == N0_cutoff, "Cert mismatch: BCC cutoff");
            req(extract_json_int(bcc_obj, "checked_max_even_degree") == 2 * max_ell, "Cert mismatch: BCC max degree");
            req(extract_json_int(bcc_obj, "min_deg") == min_deg, "Cert mismatch: BCC min_deg");
            req(BigRat::from_string(extract_json_str(bcc_obj, "min_N_bcc")) == min_val, "Cert mismatch: BCC min_N_bcc");
            std::string sub = extract_json_object(bcc_obj, "sample_N_bcc");
            std::regex re_kv("\"([0-9]+)\"\\s*:\\s*\"([^\"]+)\"");
            int cnt = 0;
            for (std::sregex_iterator it(sub.begin(), sub.end(), re_kv), end; it != end; ++it) {
                int deg = std::stoi((*it)[1].str());
                BigRat claimed = BigRat::from_string((*it)[2].str());
                req(deg % 2 == 0 && deg >= 2 && deg <= 2 * max_ell, "Bad BCC sample degree");
                req(claimed == N_bcc_direct(deg / 2), "Cert mismatch: BCC sample deg " + std::to_string(deg));
                if (deg >= 4) req(claimed > BigRat(0, 1), "Tamper: non-positive BCC sample");
                ++cnt;
            }
            req(cnt == 10, "Cert mismatch: BCC sample_N_bcc entry count");
        }
        std::cout << "[verify_cpp] Thm 1 (BCC) OK: Bareiss det=" << det_K14.to_string()
                  << ", derived cutoff N0=" << N0_cutoff
                  << ", all 147 even degs 4..296 > 0 (min at 2l=" << min_deg << ")\n";
    }

    // ========================================================================
    // PART 2 & 3: 8D E_8 — Direct Gegenbauer spectrum, O(n^{-3}) tail bound,
    //             mod-1000000009 rank 294 + exact Q rank-84 & kernel equality,
    //             Bareiss alcove inversion, and exact L_8 convex body K_c^{(8)}
    // ========================================================================
    {
        std::vector<std::array<int, 8>> roots2;
        for (int i = 0; i < 8; ++i)
            for (int j = i + 1; j < 8; ++j)
                for (int s1 : {-2, 2})
                    for (int s2 : {-2, 2}) {
                        std::array<int, 8> v{}; v[i] = s1; v[j] = s2;
                        roots2.push_back(v);
                    }
        for (int mask = 0; mask < 256; ++mask) {
            if (__builtin_popcount(mask) % 2 == 0) {
                std::array<int, 8> v{};
                for (int c = 0; c < 8; ++c) v[c] = ((mask >> c) & 1) ? -1 : 1;
                roots2.push_back(v);
            }
        }
        req(roots2.size() == 240, "E8 roots count != 240");

        std::vector<std::array<int, 8>> holes4;
        for (int i = 0; i < 8; ++i)
            for (int s : {-4, 4}) {
                std::array<int, 8> v{}; v[i] = s; holes4.push_back(v);
            }
        for (int mask = 0; mask < 256; ++mask) {
            if (__builtin_popcount(mask) == 4) {
                int idxs[4], k = 0;
                for (int c = 0; c < 8; ++c) if ((mask >> c) & 1) idxs[k++] = c;
                for (int sm = 0; sm < 16; ++sm) {
                    std::array<int, 8> v{};
                    for (int t = 0; t < 4; ++t) v[idxs[t]] = ((sm >> t) & 1) ? -2 : 2;
                    holes4.push_back(v);
                }
            }
        }
        for (int i = 0; i < 8; ++i) {
            for (int mask = 0; mask < 256; ++mask) {
                if (__builtin_popcount(mask) % 2 == 1) {
                    std::array<int, 8> v{};
                    for (int c = 0; c < 8; ++c) v[c] = ((mask >> c) & 1) ? -1 : 1;
                    v[i] *= 3;
                    holes4.push_back(v);
                }
            }
        }
        req(holes4.size() == 2160, "E8 holes count != 2160");

        int max_hr = 0;
        for (const auto& h : holes4) {
            for (const auto& r : roots2) {
                int d = 0;
                for (int c = 0; c < 8; ++c) d += h[c] * r[c];
                if (std::abs(d) > max_hr) max_hr = std::abs(d);
            }
        }
        req(max_hr == 8, "E8 deep hole outside Vor(E8)");

        auto a_rr_direct = [](int ell) -> BigRat {
            return BigRat(2, 240)
                + BigRat(112, 240) * gegenbauer3_norm_even_direct(ell, BigRat(1, 4))
                + BigRat(126, 240) * gegenbauer3_norm_even_direct(ell, BigRat(0, 1));
        };
        auto N_e8_direct = [&](int ell) -> BigRat {
            BigRat a_rr = a_rr_direct(ell);
            BigRat a_hh = BigRat(2, 2160)
                + BigRat(128, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(9, 16))
                + BigRat(560, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(4, 16))
                + BigRat(896, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(1, 16))
                + BigRat(574, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(0, 1));
            BigRat a_rh = BigRat(252, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(1, 2))
                + BigRat(1152, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(1, 8))
                + BigRat(756, 2160) * gegenbauer3_norm_even_direct(ell, BigRat(0, 1));
            return a_rr + a_hh - BigRat(2, 1) * a_rh;
        };
        // Explicit 7-design check on E_8(2): a_rr(2) = a_rr(4) = a_rr(6) = 0!
        for (int ell : {1, 2, 3}) {
            req(a_rr_direct(ell) == BigRat(0, 1), "E8(2) failed spherical 7-design check");
        }
        for (int ell = 1; ell <= 12; ++ell) {
            BigRat v = N_e8_direct(ell);
            int deg = 2 * ell;
            if (deg == 2 || deg == 4 || deg == 6 || deg == 10)
                req(v == BigRat(0, 1), "E8 N_E8(" + std::to_string(deg) + ") != 0");
            else
                req(v > BigRat(0, 1), "E8 N_E8(" + std::to_string(deg) + ") <= 0");
        }
        BigRat c8_1(binom_big(13, 5), BigInt(1));
        BigRat f8_r = c8_1 * a_rr_direct(4);
        BigRat f8_h = c8_1 * (BigRat(252, 2160) * gegenbauer3_norm_even_direct(4, BigRat(1, 2))
            + BigRat(1152, 2160) * gegenbauer3_norm_even_direct(4, BigRat(1, 8))
            + BigRat(756, 2160) * gegenbauer3_norm_even_direct(4, BigRat(0, 1)));
        req(f8_r == BigRat(27, 1) && f8_h == BigRat(-9, 2), "E8 f8 values wrong");

        // Derive E_8 O(n^{-3}) elementary tail bound at n_cut = 22 from scratch!
        std::vector<std::pair<BigRat, BigRat>> e8_offdiag = {
            {BigRat(112, 240), BigRat(1, 4)},
            {BigRat(126, 240), BigRat(0, 1)},
            {BigRat(128, 2160), BigRat(9, 16)},
            {BigRat(560, 2160), BigRat(4, 16)},
            {BigRat(896, 2160), BigRat(1, 16)},
            {BigRat(574, 2160), BigRat(0, 1)},
            {BigRat(504, 2160), BigRat(1, 2)},
            {BigRat(2304, 2160), BigRat(1, 8)},
            {BigRat(1512, 2160), BigRat(0, 1)},
        };
        BigRat S_sin5_ub(0, 1);
        BigInt scale12 = BigInt::pow_u(BigInt(10), 12);
        BigInt scale6 = BigInt::pow_u(BigInt(10), 6);
        for (const auto& [w, y] : e8_offdiag) {
            BigRat p5 = BigRat::pow_u(BigRat(1, 1) - y, 5);
            BigInt M = BigInt::isqrt_ceil_ratio(scale12 * p5.den, p5.num);
            BigRat u(M, scale6);
            req(u * u * p5 >= BigRat(1, 1), "E8 sin^{-5} bound invalid");
            S_sin5_ub = S_sin5_ub + w * u;
        }
        int n_cut = 22;
        int64_t num_n = 15LL * ((n_cut + 3) * (n_cut + 3) + 3 * (n_cut + 3) + 3);
        int64_t den_n = (int64_t)(n_cut + 1) * (n_cut + 2) * (n_cut + 3) * (n_cut + 4) * (n_cut + 5);
        BigRat tail_22 = S_sin5_ub * BigRat(num_n, den_n);
        req(tail_22 < BigRat(1, 108), "E8 tail bound at 22 >= 1/108");

        // R120 & H1080
        std::vector<std::array<int, 8>> R120, H1080;
        for (const auto& r : roots2) {
            for (int c = 0; c < 8; ++c) {
                if (r[c] != 0) { if (r[c] > 0) R120.push_back(r); break; }
            }
        }
        for (const auto& h : holes4) {
            for (int c = 0; c < 8; ++c) {
                if (h[c] != 0) { if (h[c] > 0) H1080.push_back(h); break; }
            }
        }
        req(R120.size() == 120 && H1080.size() == 1080, "R120/H1080 size mismatch");

        // Full 1080x1080 exact rank over F_p with INDEPENDENT prime p = 1000000009
        constexpr uint64_t MOD2 = 1000000009ULL;
        std::vector<std::vector<int64_t>> K_HH_16(1080, std::vector<int64_t>(1080));
        std::vector<std::vector<uint64_t>> M(1080, std::vector<uint64_t>(1080));
        for (int i = 0; i < 1080; ++i) {
            for (int j = 0; j < 1080; ++j) {
                int64_t d = 0;
                for (int c = 0; c < 8; ++c) d += H1080[i][c] * H1080[j][c];
                int64_t d2 = d * d;
                req((15LL * d2 * d2) % 256 == 0 && (15LL * d2) % 2 == 0, "K_HH_16 non-integer");
                int64_t k16 = (15LL * d2 * d2) / 256 - (15LL * d2) / 2 + 96;
                K_HH_16[i][j] = k16;
                int64_t m = k16 % static_cast<int64_t>(MOD2);
                if (m < 0) m += static_cast<int64_t>(MOD2);
                M[i][j] = static_cast<uint64_t>(m);
            }
        }
        int rank_h4 = 0;
        for (int col = 0; col < 1080; ++col) {
            int piv = -1;
            for (int r = rank_h4; r < 1080; ++r) if (M[r][col] != 0) { piv = r; break; }
            if (piv == -1) continue;
            if (piv != rank_h4) std::swap(M[rank_h4], M[piv]);
            uint64_t invp = mod_pow(M[rank_h4][col], MOD2 - 2, MOD2);
            for (int c = col; c < 1080; ++c)
                M[rank_h4][c] = static_cast<uint64_t>((__uint128_t)M[rank_h4][c] * invp % MOD2);
            for (int r = rank_h4 + 1; r < 1080; ++r) {
                uint64_t fac = M[r][col];
                if (fac == 0) continue;
                uint64_t* rr = M[r].data();
                const uint64_t* rp = M[rank_h4].data();
                for (int c = col; c < 1080; ++c) {
                    uint64_t sub = static_cast<uint64_t>((__uint128_t)fac * rp[c] % MOD2);
                    rr[c] = (rr[c] >= sub) ? (rr[c] - sub) : (rr[c] + MOD2 - sub);
                }
            }
            ++rank_h4;
        }
        req(rank_h4 == 294, "E8 H4 mod-1000000009 rank != 294");

        // Build 135 cross-polytope frames on H1080
        std::vector<std::array<int, 8>> roots2_sorted = roots2;
        std::sort(roots2_sorted.begin(), roots2_sorted.end());
        std::vector<std::vector<int>> adj_f(1080);
        for (int i = 0; i < 1080; ++i) {
            for (int j = i + 1; j < 1080; ++j) {
                int dot = 0;
                for (int c = 0; c < 8; ++c) dot += H1080[i][c] * H1080[j][c];
                if (dot == 0) {
                    bool all_even = true;
                    std::array<int, 8> sv{};
                    for (int c = 0; c < 8; ++c) {
                        int s = H1080[i][c] + H1080[j][c];
                        if (s & 1) { all_even = false; break; }
                        sv[c] = s / 2;
                    }
                    if (all_even && std::binary_search(roots2_sorted.begin(), roots2_sorted.end(), sv)) {
                        adj_f[i].push_back(j);
                        adj_f[j].push_back(i);
                    }
                }
            }
        }
        std::vector<bool> seen_f(1080, false);
        std::vector<std::vector<int>> frames;
        for (int i = 0; i < 1080; ++i) {
            req(adj_f[i].size() == 7, "Cross-polytope frame degree != 7");
            if (seen_f[i]) continue;
            std::vector<int> comp = adj_f[i];
            comp.push_back(i);
            std::sort(comp.begin(), comp.end());
            req(comp.size() == 8, "Cross-polytope frame size != 8");
            for (int idx : comp) seen_f[idx] = true;
            frames.push_back(std::move(comp));
        }
        req(frames.size() == 135, "Expected 135 cross-polytope frames");

        // Exact Q/R proof of rank(ev_{V240}) = rank(avg_{F135}) = 84 & exact kernel equality!
        int64_t G_R[120][120];
        int64_t tr_GR = 0;
        for (int i = 0; i < 120; ++i) {
            for (int j = 0; j < 120; ++j) {
                int d = 0;
                for (int c = 0; c < 8; ++c) d += R120[i][c] * R120[j][c];
                int ad = std::abs(d);
                G_R[i][j] = (ad == 8) ? 126 : ((ad == 4) ? -9 : 6);
            }
            tr_GR += G_R[i][i];
        }
        req(tr_GR == 180LL * 84, "tr(G_R) != 180 * 84");
        for (int i = 0; i < 120; ++i) {
            for (int j = 0; j < 120; ++j) {
                int64_t s = 0;
                for (int k = 0; k < 120; ++k) s += G_R[i][k] * G_R[k][j];
                req(s == 180LL * G_R[i][j], "G_R^2 != 180 * G_R");
            }
        }

        std::vector<std::vector<int64_t>> K_HR_4(1080, std::vector<int64_t>(120));
        for (int i = 0; i < 1080; ++i) {
            for (int j = 0; j < 120; ++j) {
                int d = 0;
                for (int c = 0; c < 8; ++c) d += H1080[i][c] * R120[j][c];
                int ad = std::abs(d);
                req(ad == 0 || ad == 4 || ad == 8, "Unexpected h.r value");
                K_HR_4[i][j] = (ad == 4) ? -21 : 24;
            }
        }
        std::vector<std::vector<int64_t>> K_FR_4(135, std::vector<int64_t>(120, 0));
        std::vector<std::vector<int64_t>> K_FH_16(135, std::vector<int64_t>(1080, 0));
        for (int f = 0; f < 135; ++f) {
            for (int idx : frames[f]) {
                for (int r = 0; r < 120; ++r) K_FR_4[f][r] += K_HR_4[idx][r];
                for (int h = 0; h < 1080; ++h) K_FH_16[f][h] += K_HH_16[idx][h];
            }
        }
        std::vector<std::vector<int64_t>> K_FF_16(135, std::vector<int64_t>(135, 0));
        int64_t tr_FF = 0;
        for (int a = 0; a < 135; ++a) {
            for (int b = 0; b < 135; ++b) {
                int64_t s = 0;
                for (int idx : frames[b]) s += K_FH_16[a][idx];
                K_FF_16[a][b] = s;
            }
            tr_FF += K_FF_16[a][a];
        }
        req(tr_FF == 34560LL * 84, "tr(K_FF_16) != 34560 * 84");
        for (int a = 0; a < 135; ++a) {
            for (int b = 0; b < 135; ++b) {
                int64_t s = 0;
                for (int k = 0; k < 135; ++k) s += K_FF_16[a][k] * K_FF_16[k][b];
                req(s == 34560LL * K_FF_16[a][b], "K_FF_16^2 != 34560 * K_FF_16");
            }
        }
        for (int f = 0; f < 135; ++f) {
            for (int h = 0; h < 1080; ++h) {
                int64_t s = 0;
                for (int r = 0; r < 120; ++r) s += K_FR_4[f][r] * K_HR_4[h][r];
                req(s == 180LL * K_FH_16[f][h], "K_FR_4 @ K_HR_4^T != 180 * K_FH_16");
            }
        }
        for (int r = 0; r < 120; ++r) {
            for (int h = 0; h < 1080; ++h) {
                int64_t s = 0;
                for (int f = 0; f < 135; ++f) s += K_FR_4[f][r] * K_FH_16[f][h];
                req(s == 34560LL * K_HR_4[h][r], "K_FR_4^T @ K_FH_16 != 34560 * K_HR_4^T");
            }
        }

        // Explicit 5-term witness psi_4^* in K_210 and standard quartic H4_std in V_84
        auto psi4_star_scaled = [](const std::array<int, 8>& v, int64_t norm2) -> int64_t {
            auto Q = [&](int a, int b) -> int64_t {
                int64_t xa2 = static_cast<int64_t>(v[a]) * v[a];
                int64_t xb2 = static_cast<int64_t>(v[b]) * v[b];
                return (xa2 - xb2) * (2 * (xa2 + xb2) - norm2);
            };
            int64_t p = static_cast<int64_t>(v[0]) * v[3] * v[4] * v[7]
                      - static_cast<int64_t>(v[1]) * v[2] * v[5] * v[6];
            return 2 * Q(0, 1) + 2 * Q(0, 4) + Q(0, 5) + Q(0, 6) - 2 * p;
        };
        for (const auto& r : roots2) {
            req(psi4_star_scaled(r, 8) == 0, "psi_4^* nonzero on an E8 root");
        }
        int64_t max_frame_min_256 = -1000000000LL;
        for (const auto& comp : frames) {
            int64_t fsum = 0, fmin = 1000000000LL;
            for (int idx : comp) {
                int64_t val = psi4_star_scaled(H1080[idx], 16);
                fsum += val;
                if (val < fmin) fmin = val;
            }
            req(fsum == 0, "psi_4^* frame average nonzero");
            if (fmin > max_frame_min_256) max_frame_min_256 = fmin;
        }
        BigRat psi4_max_fmin(max_frame_min_256, 256);
        req(psi4_max_fmin == BigRat(-1, 8), "psi_4^* max_F min_F != -1/8");

        // Independent computation of H4_std upward cusp = 7/8
        BigRat h4_r_min(100, 1);
        for (const auto& r : roots2) {
            int64_t s4 = 0;
            for (int c = 0; c < 8; ++c) { int64_t x = r[c]; s4 += x*x*x*x; }
            BigRat val = BigRat(s4, 64) - BigRat(3, 10);
            if (val < h4_r_min) h4_r_min = val;
        }
        BigRat h4_f_max(-100, 1);
        for (const auto& comp : frames) {
            BigRat fmin(100, 1);
            for (int idx : comp) {
                int64_t s4 = 0;
                for (int c = 0; c < 8; ++c) { int64_t x = H1080[idx][c]; s4 += x*x*x*x; }
                BigRat val = BigRat(s4, 256) - BigRat(3, 10);
                if (val < fmin) fmin = val;
            }
            if (fmin > h4_f_max) h4_f_max = fmin;
        }
        BigRat h4_std_cusp = h4_f_max - h4_r_min;
        req(h4_r_min == BigRat(-7, 40) && h4_f_max == BigRat(7, 10) && h4_std_cusp == BigRat(7, 8),
            "H4_std upward cusp != 7/8");

        // Theorem 3: Derive E_8(2) 7-design moments S_2, S_4, S_6 and CS bound 6400 from scratch!
        BigRat S2_e8(0, 1), S4_e8(0, 1), S6_e8(0, 1);
        for (const auto& r : roots2) {
            BigRat x(r[0], 2);
            S2_e8 = S2_e8 + BigRat::pow_u(x, 2);
            S4_e8 = S4_e8 + BigRat::pow_u(x, 4);
            S6_e8 = S6_e8 + BigRat::pow_u(x, 6);
        }
        req(S2_e8 == BigRat(60, 1) && S4_e8 == BigRat(36, 1) && S6_e8 == BigRat(30, 1),
            "E8 7-design moments mismatch");
        BigRat cs_unit_e8 = (S6_e8 * S6_e8) / S4_e8;
        req(cs_unit_e8 == BigRat(25, 1), "E8 CS unit lower bound != 25");

        BigInt pack8(0);
        for (const auto& r : roots2) {
            int64_t d = 0;
            for (int c = 0; c < 8; ++c) d += roots2[0][c] * r[c];
            req(d % 4 == 0, "E8 root inner product not integer");
            pack8 = pack8 + BigInt::pow_u(BigInt(d / 4), 8);
        }
        req(pack8 == BigInt(624), "E8 L8 pack8 != 624");
        BigRat shell4_cs = cs_unit_e8 * BigRat(256, 1);
        req(shell4_cs == BigRat(6400, 1) && shell4_cs > BigRat(pack8, BigInt(1)), "E8 CS shell-4 bound fail");
        BigRat nonadj_dist2 = cs_unit_e8 * BigRat(16, 1);
        req(nonadj_dist2 == BigRat(400, 1) && nonadj_dist2 > BigRat(57, 2), "E8 non-adjacent dist-2 bound fail");

        int S2[8][8] = {
            { 1,-1,-1,-1,-1,-1,-1, 1},
            { 2, 2, 0, 0, 0, 0, 0, 0},
            {-2, 2, 0, 0, 0, 0, 0, 0},
            { 0,-2, 2, 0, 0, 0, 0, 0},
            { 0, 0,-2, 2, 0, 0, 0, 0},
            { 0, 0, 0,-2, 2, 0, 0, 0},
            { 0, 0, 0, 0,-2, 2, 0, 0},
            { 0, 0, 0, 0, 0,-2, 2, 0}
        };
        std::vector<std::vector<BigInt>> Smat(8, std::vector<BigInt>(8));
        for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) Smat[i][j] = BigInt(S2[i][j]);
        BigInt detS2 = bareiss_det(Smat);
        req(!detS2.is_zero(), "Simple roots singular");
        int theta2[8] = {0, 0, 0, 0, 0, 0, 2, 2};
        BigRat alc_k8[8];
        for (int i = 0; i < 8; ++i) {
            BigRat omega_i[8];
            for (int col = 0; col < 8; ++col) {
                auto Mcol = Smat;
                for (int r = 0; r < 8; ++r) Mcol[r][col] = BigInt(r == i ? 2 : 0);
                omega_i[col] = BigRat(bareiss_det(Mcol), detS2);
            }
            BigRat mark(0, 1);
            for (int c = 0; c < 8; ++c) mark = mark + omega_i[c] * BigRat(theta2[c], 2);
            BigRat vi[8];
            BigRat n2(0, 1);
            for (int c = 0; c < 8; ++c) { vi[c] = omega_i[c] / mark; n2 = n2 + vi[c] * vi[c]; }
            if (i == 0) req(n2 == BigRat(1, 1), "Deep hole norm^2 != 1");
            else req(n2 < BigRat(1, 1), "Non-deep alcove vertex norm^2 >= 1");
            BigRat k8(0, 1);
            BigRat max_dot(0, 1);
            for (const auto& r : roots2) {
                BigRat dot(0, 1);
                for (int c = 0; c < 8; ++c) dot = dot + vi[c] * BigRat(r[c], 2);
                BigRat adot = dot.num.sign < 0 ? BigRat(-dot.num, dot.den) : dot;
                if (adot > max_dot) max_dot = adot;
                k8 = k8 + BigRat::pow_u(dot, 8);
            }
            req(max_dot == BigRat(1, 1), "Alcove vertex not on Vor(E8) boundary");
            alc_k8[i] = k8;
        }
        req(alc_k8[0] == BigRat(57, 2), "E8 alcove max != 57/2");
        for (int i = 1; i < 8; ++i) req(alc_k8[i] < BigRat(57, 2), "E8 non-deep alcove >= 57/2");
        BigRat gamma8_pow8 = alc_k8[0] / BigRat(pack8, BigInt(256));
        req(gamma8_pow8 == BigRat(152, 13), "E8 gamma^8 != 152/13");
        BigRat ref_pow8 = BigRat::pow_u(BigRat(14140967, 10000000), 8);
        req(gamma8_pow8 < ref_pow8 && ref_pow8 < BigRat(16, 1), "E8 Gamma_8 comparison fail");
        BigRat c_thresh(1, 50);
        BigRat gamma_c_thresh_pow8 = BigRat(16, 1) * (BigRat(160, 1) + BigRat(19, 1) * c_thresh)
                                   / (BigRat(160, 1) + BigRat(26, 1) * c_thresh);
        req(gamma_c_thresh_pow8 == BigRat(64152, 4013) && gamma_c_thresh_pow8 < ref_pow8,
            "E8 c = 1/50 threshold comparison fail");

        if (has_cert) {
            std::string e8_obj = extract_json_object(cert_json, "e8");
            req(BigRat::from_string(extract_json_str(e8_obj, "f8_root")) == f8_r, "Cert mismatch: f8_root");
            req(BigRat::from_string(extract_json_str(e8_obj, "f8_deep_hole")) == f8_h, "Cert mismatch: f8_deep_hole");
            req(extract_json_int(e8_obj, "elementary_cutoff_2l") == n_cut, "Cert mismatch: elementary_cutoff_2l");
            req(BigRat::from_string(extract_json_str(e8_obj, "tail_bound_at_22")) == tail_22, "Cert mismatch: tail_bound_at_22");
            req(extract_json_int(e8_obj, "h4_rank_v2160") == rank_h4, "Cert mismatch: h4_rank_v2160");
            req(extract_json_int(e8_obj, "h4_rank_v240") == 84, "Cert mismatch: h4_rank_v240");
            req(extract_json_int(e8_obj, "h4_rank_f135") == 84, "Cert mismatch: h4_rank_f135");
            req(extract_json_int(e8_obj, "e8_cross_polytope_frames") == 135, "Cert mismatch: e8_cross_polytope_frames");
            req(BigRat::from_string(extract_json_str(e8_obj, "psi4_star_max_frame_min")) == psi4_max_fmin, "Cert mismatch: psi4_star_max_frame_min");
            req(BigRat::from_string(extract_json_str(e8_obj, "h4_std_upward_cusp")) == h4_std_cusp, "Cert mismatch: h4_std_upward_cusp");
            req(BigInt::from_string(extract_json_str(e8_obj, "L8_pack_pow8")) == pack8, "Cert mismatch: L8_pack_pow8");
            req(BigRat::from_string(extract_json_str(e8_obj, "L8_shell4_cs_lb_pow8")) == shell4_cs, "Cert mismatch: L8_shell4_cs_lb_pow8");
            req(BigRat::from_string(extract_json_str(e8_obj, "L8_cov_pow8")) == alc_k8[0], "Cert mismatch: L8_cov_pow8");
            auto cert_alc = extract_json_str_array(e8_obj, "L8_alcove_K8");
            req(cert_alc.size() == 8, "Cert mismatch: L8_alcove_K8 length");
            for (int i = 0; i < 8; ++i) {
                req(BigRat::from_string(cert_alc[i]) == alc_k8[i], "Cert mismatch: L8_alcove_K8[" + std::to_string(i) + "]");
            }
            req(BigRat::from_string(extract_json_str(e8_obj, "L8_gamma_pow8")) == gamma8_pow8, "Cert mismatch: L8_gamma_pow8");
            req(BigRat::from_string(extract_json_str(e8_obj, "L8_gamma_c_1_50_pow8")) == gamma_c_thresh_pow8, "Cert mismatch: L8_gamma_c_1_50_pow8");
            std::string sub = extract_json_object(e8_obj, "spectrum_N_e8");
            std::regex re_kv("\"([0-9]+)\"\\s*:\\s*\"([^\"]+)\"");
            int cnt = 0;
            for (std::sregex_iterator it(sub.begin(), sub.end(), re_kv), end; it != end; ++it) {
                int deg = std::stoi((*it)[1].str());
                BigRat claimed = BigRat::from_string((*it)[2].str());
                req(claimed == N_e8_direct(deg / 2), "Cert mismatch: E8 spectrum deg " + std::to_string(deg));
                if (deg == 2 || deg == 4 || deg == 6 || deg == 10)
                    req(claimed == BigRat(0, 1), "Tamper: E8 zero degree nonzero");
                else
                    req(claimed > BigRat(0, 1), "Tamper: E8 positive degree non-positive");
                ++cnt;
            }
            req(cnt == 12, "Cert mismatch: spectrum_N_e8 entry count");
        }
        std::cout << "[verify_cpp] Thm 2-3 (E8) OK: N_E8(2,4,6,10)=0, tail(22)<1/108, "
                  << "ranks(294,84,84) & kernel equality exact, gamma(K_inf, E8)^8=" << gamma8_pow8.to_string() << "\n";
    }

    // ========================================================================
    // PART 4: 24D Leech Lambda_24 — Golay G_24, 196,560 minimal vectors across
    //         v_0 and ALL 24 coordinate deep holes +-sqrt(2) e_k, SOS & Bernstein!
    // ========================================================================
    {
        uint32_t qr11_mask = (1u << 1) | (1u << 3) | (1u << 4) | (1u << 5) | (1u << 9);
        uint32_t G[12]{};
        for (int i = 0; i < 12; ++i) {
            uint32_t r = 1u << i;
            if (i == 0) {
                for (int j = 1; j < 12; ++j) r |= (1u << (12 + j));
            } else {
                r |= (1u << 12);
                for (int j = 0; j < 11; ++j) {
                    int diff = (j - (i - 1) + 11) % 11;
                    if (j == i - 1 || ((qr11_mask >> diff) & 1u)) r |= (1u << (13 + j));
                }
            }
            G[i] = r;
        }
        for (int i = 0; i < 12; ++i) {
            req(__builtin_popcount(G[i]) % 4 == 0, "Golay row not doubly even");
            for (int j = 0; j < 12; ++j) req(__builtin_popcount(G[i] & G[j]) % 2 == 0, "Golay not self-dual");
        }
        std::vector<uint32_t> cw(4096, 0);
        for (int m = 0; m < 4096; ++m) {
            uint32_t c = 0;
            for (int b = 0; b < 12; ++b) if ((m >> b) & 1) c ^= G[b];
            cw[m] = c;
        }
        std::map<int, int> wt_enum;
        std::vector<uint32_t> octads;
        for (uint32_t c : cw) {
            int w = __builtin_popcount(c);
            wt_enum[w]++;
            if (w == 8) octads.push_back(c);
        }
        req(wt_enum.size() == 5 && wt_enum[0] == 1 && wt_enum[8] == 759 && wt_enum[12] == 2576
            && wt_enum[16] == 759 && wt_enum[24] == 1, "Golay weight enumerator mismatch");

        std::map<int, int64_t> cnt_v0;
        std::array<std::map<int, int64_t>, 24> cnt_ek;
        // Shape 1:
        for (int i = 0; i < 24; ++i)
            for (int j = i + 1; j < 24; ++j)
                for (int si : {-4, 4})
                    for (int sj : {-4, 4}) {
                        int x0 = (i == 0 ? si : (j == 0 ? sj : 0));
                        int x1 = (i == 1 ? si : (j == 1 ? sj : 0));
                        cnt_v0[x0 + x1]++;
                        cnt_ek[i][si]++;
                        cnt_ek[j][sj]++;
                    }
        for (int k = 0; k < 24; ++k) cnt_ek[k][0] += 1104 - 92;
        // Shape 2: explicit enumeration of all 128 even-minus sign patterns on all 759 octads
        for (uint32_t o : octads) {
            int pos[8], k = 0;
            for (int c = 0; c < 24; ++c) if ((o >> c) & 1u) pos[k++] = c;
            int idx0 = -1, idx1 = -1;
            for (int t = 0; t < 8; ++t) { if (pos[t] == 0) idx0 = t; if (pos[t] == 1) idx1 = t; }
            for (int sm = 0; sm < 256; ++sm) {
                if (__builtin_popcount(sm) % 2 != 0) continue;
                int x0 = (idx0 >= 0) ? (((sm >> idx0) & 1) ? -2 : 2) : 0;
                int x1 = (idx1 >= 0) ? (((sm >> idx1) & 1) ? -2 : 2) : 0;
                cnt_v0[x0 + x1]++;
            }
            for (int c = 0; c < 24; ++c) {
                if ((o >> c) & 1u) { cnt_ek[c][2] += 64; cnt_ek[c][-2] += 64; }
                else cnt_ek[c][0] += 128;
            }
        }
        // Shape 3: explicit loop over all 4096 codewords x 24 flip coordinates
        for (uint32_t c : cw) {
            int s0 = (c & 1u) ? -1 : 1;
            int s1 = (c & 2u) ? -1 : 1;
            for (int idx = 0; idx < 24; ++idx) {
                int x0 = (idx == 0) ? -3 * s0 : s0;
                int x1 = (idx == 1) ? -3 * s1 : s1;
                cnt_v0[x0 + x1]++;
            }
            for (int k = 0; k < 24; ++k) {
                int sk = ((c >> k) & 1u) ? -1 : 1;
                cnt_ek[k][-3 * sk] += 1;
                cnt_ek[k][sk] += 23;
            }
        }
        int64_t tot_v = 0;
        for (auto& [k, v] : cnt_v0) tot_v += v;
        req(tot_v == 196560, "Leech minimal vector count != 196560");
        // Check ALL 24 coordinate displacements +-sqrt(2) e_k have IDENTICAL distribution!
        for (int k = 0; k < 24; ++k) {
            int64_t tot_k = 0;
            for (auto& [d2, m] : cnt_ek[k]) tot_k += m;
            req(tot_k == 196560, "Leech e_k vector count != 196560");
            req(cnt_ek[k] == cnt_ek[0], "Leech e_k distribution differs from e_0");
        }
        const auto& cnt_h0 = cnt_ek[0];

        BigRat S12_v0(0, 1), S12_h0(0, 1);
        for (auto& [d2, m] : cnt_v0) S12_v0 = S12_v0 + BigRat(BigInt(m), BigInt(1)) * BigRat::pow_u(BigRat(d2, 2), 12);
        for (auto& [d2, m] : cnt_h0) S12_h0 = S12_h0 + BigRat(BigInt(m), BigInt(1)) * BigRat::pow_u(BigRat(d2, 2), 12);
        req(S12_v0 == BigRat(71331840, 1), "Leech S12(v0) != 71331840");
        req(S12_h0 == BigRat(940680, 1), "Leech S12(h0) != 940680");
        BigRat S12_u_min = S12_v0 / BigRat(4096, 1);
        req(S12_u_min == BigRat(17415, 1), "Leech S12_u_min != 17415");

        int64_t S_unit[6] = {196560, 32760, 15120, 10800, 10080, 11340};
        for (int k = 1; k <= 5; ++k) {
            BigRat sv(0, 1), sh(0, 1);
            for (auto& [d2, m] : cnt_v0) sv = sv + BigRat(BigInt(m), BigInt(1)) * BigRat::pow_u(BigRat(d2, 2), 2 * k);
            for (auto& [d2, m] : cnt_h0) sh = sh + BigRat(BigInt(m), BigInt(1)) * BigRat::pow_u(BigRat(d2, 2), 2 * k);
            req(sv == BigRat(BigInt(S_unit[k]) * BigInt::pow_u(BigInt(4), k), BigInt(1)), "Leech 11-design fail on v0");
            req(sh == BigRat(BigInt(S_unit[k]) * BigInt::pow_u(BigInt(2), k), BigInt(1)), "Leech 11-design fail on h0");
        }

        BigRat cs_unit = BigRat(BigInt(S_unit[5]) * BigInt(S_unit[5]), BigInt(S_unit[4]));
        req(cs_unit == BigRat(25515, 2), "Leech CS unit != 25515/2");
        BigRat cs_shell6 = BigRat(BigInt::pow_u(BigInt(6), 6), BigInt(1)) * cs_unit;
        req(cs_shell6 == BigRat(595213920, 1) && cs_shell6 > S12_v0, "Leech CS shell-6 fail");
        BigRat cs_dist3 = BigRat(BigInt::pow_u(BigInt(3), 6), BigInt(1)) * cs_unit;
        req(cs_dist3 == BigRat(18600435, 2) && cs_dist3 > S12_h0, "Leech CS dist-3 fail");

        auto pmul = [](const std::vector<BigInt>& a, const std::vector<BigInt>& b) {
            std::vector<BigInt> r(a.size() + b.size() - 1, BigInt(0));
            for (size_t i = 0; i < a.size(); ++i)
                for (size_t j = 0; j < b.size(); ++j) r[i + j] = r[i + j] + a[i] * b[j];
            return r;
        };
        auto sos64 = pmul(pmul({BigInt(0), BigInt(4), BigInt(-1)},
                               pmul({BigInt(-1), BigInt(2)}, {BigInt(-1), BigInt(2)})),
                          pmul({BigInt(-7), BigInt(4)}, {BigInt(-7), BigInt(4)}));
        req(sos64.size() == 7 && sos64[6] == BigInt(-64) && sos64[0] == BigInt(0), "Leech SOS expansion mismatch");
        BigRat P10[6];
        for (int k = 0; k < 6; ++k) P10[k] = BigRat(sos64[k], BigInt(64));

        BigRat g_c[6];
        BigRat g_at_2(0, 1);
        for (int k = 1; k <= 5; ++k) {
            g_c[k] = P10[k] * BigRat(S_unit[k], 1);
            g_at_2 = g_at_2 + g_c[k] * BigRat(BigInt::pow_u(BigInt(2), k), BigInt(1));
        }
        req(g_at_2 == BigRat(979110, 1), "Leech g(2) != 979110");

        BigRat bern[5] = {
            BigRat(489555, 1), BigRat(4694895, 2), BigRat(9987345, 2),
            BigRat(8889165, 2), BigRat(5702085, 2)
        };
        for (int j = 0; j < 5; ++j) req(bern[j] > BigRat(0, 1), "Bernstein coeff not positive");
        BigRat rhs[6];
        for (int j = 0; j < 5; ++j) {
            int m = 5 - j;
            for (int t = 0; t <= m; ++t) {
                BigInt c = binom_big(m, t);
                if (t & 1) c = -c;
                rhs[j + t] = rhs[j + t] + BigRat(2, 1) * bern[j] * BigRat(c, BigInt(1));
            }
        }
        req(rhs[0] == g_at_2, "Bernstein u^0 mismatch");
        for (int k = 1; k <= 5; ++k) {
            BigRat lhs_k = BigRat(-1, 1) * g_c[k] * BigRat(BigInt::pow_u(BigInt(2), k), BigInt(1));
            req(rhs[k] == lhs_k, "Bernstein u^" + std::to_string(k) + " mismatch");
        }

        BigRat g24_lb = S12_h0 / S12_u_min;
        BigRat g24_ub = g_at_2 / S12_u_min;
        req(g24_lb == BigRat(6968, 129) && g24_ub == BigRat(506, 9) && g24_ub < BigRat(64, 1),
            "Leech gamma^12 bounds fail");

        if (has_cert) {
            std::string l_obj = extract_json_object(cert_json, "leech");
            std::string subg = extract_json_object(l_obj, "golay_weight_enum");
            req(extract_json_int(subg, "0") == 1 && extract_json_int(subg, "8") == 759
                && extract_json_int(subg, "12") == 2576 && extract_json_int(subg, "16") == 759
                && extract_json_int(subg, "24") == 1, "Cert mismatch: golay_weight_enum");
            req(extract_json_int(l_obj, "leech_minimal_count") == 196560, "Cert mismatch: leech_minimal_count");
            auto cert_S = extract_json_int_array(l_obj, "S_unit_2_to_10");
            req(cert_S.size() == 5, "Cert mismatch: S_unit_2_to_10 length");
            for (int k = 0; k < 5; ++k) req(cert_S[k] == S_unit[k + 1], "Cert mismatch: S_unit_2_to_10[" + std::to_string(k) + "]");
            req(BigInt::from_string(extract_json_str(l_obj, "S12_v0")) == S12_v0.num, "Cert mismatch: S12_v0");
            req(BigInt::from_string(extract_json_str(l_obj, "S12_u_min")) == S12_u_min.num, "Cert mismatch: S12_u_min");
            req(BigInt::from_string(extract_json_str(l_obj, "S12_h0_A1_24")) == S12_h0.num, "Cert mismatch: S12_h0_A1_24");
            req(BigInt::from_string(extract_json_str(l_obj, "shell6_cs_lb")) == cs_shell6.num, "Cert mismatch: shell6_cs_lb");
            req(BigRat::from_string(extract_json_str(l_obj, "dist3_cs_lb")) == cs_dist3, "Cert mismatch: dist3_cs_lb");
            auto cert_roots = extract_json_str_array(l_obj, "sos_roots");
            req(cert_roots.size() == 2 && BigRat::from_string(cert_roots[0]) == BigRat(1, 2)
                && BigRat::from_string(cert_roots[1]) == BigRat(7, 4), "Cert mismatch: sos_roots");
            req(BigInt::from_string(extract_json_str(l_obj, "sos_g_at_2")) == g_at_2.num, "Cert mismatch: sos_g_at_2");
            auto cert_bern = extract_json_str_array(l_obj, "bernstein_positive_coeffs");
            req(cert_bern.size() == 5, "Cert mismatch: bernstein_positive_coeffs length");
            for (int j = 0; j < 5; ++j) {
                req(BigRat::from_string(cert_bern[j]) == bern[j], "Cert mismatch: bernstein_positive_coeffs[" + std::to_string(j) + "]");
            }
            req(BigRat::from_string(extract_json_str(l_obj, "gamma24_lb_pow12")) == g24_lb, "Cert mismatch: gamma24_lb_pow12");
            req(BigRat::from_string(extract_json_str(l_obj, "gamma24_ub_pow12")) == g24_ub, "Cert mismatch: gamma24_ub_pow12");
        }
        std::cout << "[verify_cpp] Thm 4 (Leech) OK: 196560 minimal vectors & all 24 coord holes exact, g(2)=979110, "
                  << "gamma^12 in [" << g24_lb.to_string() << ", " << g24_ub.to_string() << "] < 64\n";
    }

    std::cout << "[verify_cpp] ALL INDEPENDENT C++17 ZERO-FLOAT ASSERTIONS VERIFIED!\n";
    return 0;
}
