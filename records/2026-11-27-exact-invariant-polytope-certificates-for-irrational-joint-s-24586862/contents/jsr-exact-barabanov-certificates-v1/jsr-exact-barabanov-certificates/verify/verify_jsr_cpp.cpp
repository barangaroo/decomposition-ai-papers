// verify_jsr_cpp.cpp — Independent Clean-Room Exact Verifier V2 (C++20)
// for X-56 Exact Algebraic Q(lambda) Barabanov Invariant-Polytope JSR Certificates.
//
// ZERO FLOATING-POINT ARITHMETIC:
//   - Custom arbitrary-precision signed BigInt (base 10^9 limbs) and reduced BigRat.
//   - Strict recursive-descent JSON parser rejecting any decimal/scientific numeric literal.
//
// Independent Verification Architecture (Zero Shared Code or Logic with V1):
//   1. Companion-Matrix Representation:
//      Embeds K = Q[alpha]/(p(alpha)) faithfully into Q^{m x m} via Phi(g) = sum_{r=0}^{m-1} g_r C_p^r,
//      and embeds K[j]/(j^2 + D) into Q^{2m x 2m} via block matrices [[Phi(a), -Phi(D)Phi(b)], [Phi(b), Phi(a)]].
//      All matrix-vector products, eigenspace equations, linear decompositions, and full-rank interior
//      determinants det_K(V_S) != 0 / det_{K[j]}(Z_S) != 0 are verified via exact Gaussian rank & matrix
//      identities in Q^{dm x dm} and Q^{2dm x 2dm}!
//   2. Berlekamp Frobenius Nullity + Exhaustive Divisor Factor Search for Irreducibility:
//      - For `inert_prime` q: builds Berlekamp's m x m Frobenius matrix B_{r,c} = [x^r](x^{qc} mod p) over F_q,
//        verifies squarefreeness gcd(p, p') == 1 in F_q[x], and checks rank_{F_q}(B - I_m) == m - 1.
//      - For `kronecker_int` (degree <= 5): checks Gauss Rational Root Theorem over all divisor pairs
//        (r | c_0, s | c_m) plus exhaustive integer quadratic factor search (a2 x^2 + a1 x + a0)(b2 x^2 + b1 x + b0).
//   3. Exact Sturm Root Isolation + Interval & Tarski-Sturm Sign Certification.
//   4. Wavelet / Subdivision Two-Scale Difference Operator Audit + Niven Irrational-Angle Check.
//   5. Independent Positive Control + 10 Adversarial Tamper Rejection Tests.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// ============================================================================
// 1. Arbitrary-Precision BigInt & BigRat (Zero Floating-Point Types)
// ============================================================================

struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> limbs; // little-endian base 10^9

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) {
            sign = 0;
        } else {
            uint64_t mag = (v < 0) ? (static_cast<uint64_t>(-(v + 1)) + 1ULL) : static_cast<uint64_t>(v);
            sign = (v < 0) ? -1 : 1;
            while (mag > 0) {
                limbs.push_back(static_cast<uint32_t>(mag % BASE));
                mag /= BASE;
            }
        }
    }

    static BigInt from_string(const std::string& s) {
        if (s.empty()) throw std::runtime_error("Empty integer string");
        size_t pos = 0;
        int sgn = 1;
        if (s[0] == '-') { sgn = -1; pos = 1; }
        else if (s[0] == '+') { pos = 1; }
        if (pos >= s.size()) throw std::runtime_error("Invalid integer string: " + s);
        for (size_t i = pos; i < s.size(); ++i) {
            if (!std::isdigit(static_cast<unsigned char>(s[i])))
                throw std::runtime_error("Non-digit in integer string: " + s);
        }
        while (pos < s.size() && s[pos] == '0') ++pos;
        if (pos == s.size()) return BigInt(0);
        BigInt out;
        out.sign = sgn;
        for (size_t end = s.size(); end > pos; ) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t chunk = 0;
            for (size_t k = start; k < end; ++k) chunk = chunk * 10U + static_cast<uint32_t>(s[k] - '0');
            out.limbs.push_back(chunk);
            end = start;
        }
        out.normalize();
        return out;
    }

    void normalize() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
        if (limbs.empty()) sign = 0;
    }

    bool is_zero() const { return sign == 0; }
    BigInt abs_val() const { BigInt r = *this; if (r.sign < 0) r.sign = 1; return r; }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.limbs.size() != b.limbs.size()) return (a.limbs.size() < b.limbs.size()) ? -1 : 1;
        for (size_t i = a.limbs.size(); i > 0; --i) {
            if (a.limbs[i - 1] != b.limbs[i - 1]) return (a.limbs[i - 1] < b.limbs[i - 1]) ? -1 : 1;
        }
        return 0;
    }

    int cmp(const BigInt& o) const {
        if (sign != o.sign) return (sign < o.sign) ? -1 : 1;
        if (sign == 0) return 0;
        return sign * cmp_abs(*this, o);
    }

    bool operator==(const BigInt& o) const { return cmp(o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(o) != 0; }
    bool operator<(const BigInt& o) const { return cmp(o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(o) >= 0; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry + (i < a.limbs.size() ? a.limbs[i] : 0ULL) + (i < b.limbs.size() ? b.limbs[i] : 0ULL);
            r.limbs[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
        }
        if (carry) r.limbs.push_back(static_cast<uint32_t>(carry));
        r.sign = r.limbs.empty() ? 0 : 1;
        r.normalize();
        return r;
    }

    static BigInt sub_abs(const BigInt& a, const BigInt& b) { // assumes |a| >= |b|
        BigInt r;
        r.limbs.resize(a.limbs.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            int64_t cur = static_cast<int64_t>(a.limbs[i]) - (i < b.limbs.size() ? static_cast<int64_t>(b.limbs[i]) : 0LL) - borrow;
            if (cur < 0) { cur += BASE; borrow = 1; } else { borrow = 0; }
            r.limbs[i] = static_cast<uint32_t>(cur);
        }
        r.sign = 1;
        r.normalize();
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        if (sign == o.sign) {
            BigInt r = add_abs(*this, o);
            r.sign = sign;
            return r;
        }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) { BigInt r = sub_abs(*this, o); r.sign = sign; return r; }
        BigInt r = sub_abs(o, *this); r.sign = o.sign; return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.limbs.assign(limbs.size() + o.limbs.size(), 0);
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = limbs[i];
            for (size_t j = 0; j < o.limbs.size(); ++j) {
                uint64_t cur = r.limbs[i + j] + ai * o.limbs[j] + carry;
                r.limbs[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.limbs.size();
            while (carry > 0) {
                uint64_t cur = r.limbs[k] + carry;
                r.limbs[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.sign = sign * o.sign;
        r.normalize();
        return r;
    }

    static BigInt mul_u32(const BigInt& a, uint32_t m) {
        if (a.is_zero() || m == 0) return BigInt(0);
        BigInt r;
        r.limbs.resize(a.limbs.size(), 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(a.limbs[i]) * m + carry;
            r.limbs[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) r.limbs.push_back(static_cast<uint32_t>(carry));
        r.sign = 1;
        r.normalize();
        return r;
    }

    static std::pair<BigInt, BigInt> divmod(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        if (a.is_zero()) return {BigInt(0), BigInt(0)};
        BigInt ua = a.abs_val(), ub = b.abs_val();
        if (cmp_abs(ua, ub) < 0) {
            BigInt rem = ua;
            rem.sign = a.sign;
            rem.normalize();
            return {BigInt(0), rem};
        }
        BigInt q, rem(0);
        q.limbs.resize(ua.limbs.size(), 0);
        for (size_t i = ua.limbs.size(); i > 0; --i) {
            if (!rem.is_zero()) {
                rem.limbs.insert(rem.limbs.begin(), ua.limbs[i - 1]);
            } else if (ua.limbs[i - 1] != 0) {
                rem.limbs.push_back(ua.limbs[i - 1]);
                rem.sign = 1;
            }
            if (cmp_abs(rem, ub) < 0) {
                q.limbs[i - 1] = 0;
                continue;
            }
            // Binary search quotient digit in [1, BASE - 1]
            uint32_t lo = 1, hi = BASE - 1, best = 1;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = mul_u32(ub, mid);
                int c = cmp_abs(prod, rem);
                if (c <= 0) { best = mid; lo = mid + 1; }
                else { hi = mid - 1; }
            }
            q.limbs[i - 1] = best;
            rem = sub_abs(rem, mul_u32(ub, best));
        }
        q.sign = a.sign * b.sign;
        q.normalize();
        if (!rem.is_zero()) rem.sign = a.sign;
        rem.normalize();
        return {q, rem};
    }

    BigInt operator/(const BigInt& o) const { return divmod(*this, o).first; }
    BigInt operator%(const BigInt& o) const { return divmod(*this, o).second; }

    int64_t mod_i64(int64_t m) const {
        if (sign == 0) return 0;
        int64_t acc = 0;
        for (size_t i = limbs.size(); i > 0; --i) {
            acc = (acc * static_cast<int64_t>(BASE) + static_cast<int64_t>(limbs[i - 1])) % m;
        }
        if (sign < 0 && acc != 0) acc = m - acc;
        return acc;
    }

    int64_t to_i64_checked() const {
        if (sign == 0) return 0;
        if (limbs.size() > 2) throw std::runtime_error("BigInt exceeds i64 check bound");
        int64_t v = 0;
        for (size_t i = limbs.size(); i > 0; --i) v = v * static_cast<int64_t>(BASE) + limbs[i - 1];
        return sign * v;
    }

    std::string to_string() const {
        if (sign == 0) return "0";
        std::ostringstream oss;
        if (sign < 0) oss << '-';
        oss << limbs.back();
        for (size_t i = limbs.size() - 1; i > 0; --i) {
            std::string s = std::to_string(limbs[i - 1]);
            oss << std::string(9 - s.size(), '0') << s;
        }
        return oss.str();
    }
};

static BigInt bigint_gcd(BigInt a, BigInt b) {
    a = a.abs_val();
    b = b.abs_val();
    while (!b.is_zero()) {
        BigInt r = BigInt::divmod(a, b).second;
        a = std::move(b);
        b = std::move(r);
    }
    return a;
}

struct BigRat {
    BigInt num{0};
    BigInt den{1};

    BigRat() = default;
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(BigInt n, BigInt d = BigInt(1)) : num(std::move(n)), den(std::move(d)) { reduce(); }

    void reduce() {
        if (den.is_zero()) throw std::runtime_error("Rational zero denominator");
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den.sign < 0) { num = -num; den = -den; }
        BigInt g = bigint_gcd(num, den);
        if (g != BigInt(1)) {
            num = num / g;
            den = den / g;
        }
    }

    static BigRat from_string(const std::string& s) {
        if (s.find('.') != std::string::npos || s.find('e') != std::string::npos || s.find('E') != std::string::npos)
            throw std::runtime_error("Forbidden decimal/scientific literal in rational string: " + s);
        auto slash = s.find('/');
        if (slash == std::string::npos) return BigRat(BigInt::from_string(s), BigInt(1));
        if (s.find('/', slash + 1) != std::string::npos) throw std::runtime_error("Malformed rational: " + s);
        BigInt n = BigInt::from_string(s.substr(0, slash));
        BigInt d = BigInt::from_string(s.substr(slash + 1));
        if (d.sign <= 0) throw std::runtime_error("Non-positive rational denominator: " + s);
        return BigRat(std::move(n), std::move(d));
    }

    bool is_zero() const { return num.is_zero(); }
    BigRat operator-() const { BigRat r = *this; r.num = -r.num; return r; }
    BigRat operator+(const BigRat& o) const { return BigRat(num * o.den + o.num * den, den * o.den); }
    BigRat operator-(const BigRat& o) const { return BigRat(num * o.den - o.num * den, den * o.den); }
    BigRat operator*(const BigRat& o) const { return BigRat(num * o.num, den * o.den); }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat division by zero");
        return BigRat(num * o.den, den * o.num);
    }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return (num * o.den) < (o.num * den); }
    bool operator<=(const BigRat& o) const { return (num * o.den) <= (o.num * den); }
    bool operator>(const BigRat& o) const { return (num * o.den) > (o.num * den); }
    bool operator>=(const BigRat& o) const { return (num * o.den) >= (o.num * den); }
};

// ============================================================================
// 2. Strict Zero-Float Recursive-Descent JSON Parser
// ============================================================================

struct JsonVal {
    enum Kind { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } kind = J_NULL;
    bool b_val = false;
    BigInt i_val{0};
    std::string s_val;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
    bool contains(const std::string& k) const { return obj.find(k) != obj.end(); }
    int64_t as_i64() const {
        if (kind != J_INT) throw std::runtime_error("Expected JSON integer");
        return i_val.to_i64_checked();
    }
    const std::string& as_str() const {
        if (kind != J_STR) throw std::runtime_error("Expected JSON string");
        return s_val;
    }
    bool as_bool() const {
        if (kind != J_BOOL) throw std::runtime_error("Expected JSON bool");
        return b_val;
    }
    const std::vector<JsonVal>& as_arr() const {
        if (kind != J_ARR) throw std::runtime_error("Expected JSON array");
        return arr;
    }
};

class ZeroFloatJsonParser {
    const std::string& src;
    size_t pos = 0;

    void skip_ws() {
        while (pos < src.size() && std::isspace(static_cast<unsigned char>(src[pos]))) ++pos;
    }

    char peek() {
        skip_ws();
        if (pos >= src.size()) throw std::runtime_error("Unexpected EOF in JSON");
        return src[pos];
    }

    std::string parse_string() {
        if (src[pos] != '"') throw std::runtime_error("Expected '\"'");
        ++pos;
        std::string out;
        while (pos < src.size()) {
            char c = src[pos++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos >= src.size()) throw std::runtime_error("Unterminated escape");
                char e = src[pos++];
                if (e == '"' || e == '\\' || e == '/') out.push_back(e);
                else if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else if (e == 'r') out.push_back('\r');
                else throw std::runtime_error("Unsupported JSON escape");
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated JSON string");
    }

    JsonVal parse_number() {
        size_t start = pos;
        if (src[pos] == '-') ++pos;
        if (pos >= src.size() || !std::isdigit(static_cast<unsigned char>(src[pos])))
            throw std::runtime_error("Invalid numeric token in JSON");
        while (pos < src.size() && std::isdigit(static_cast<unsigned char>(src[pos]))) ++pos;
        if (pos < src.size() && (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E')) {
            throw std::runtime_error("FORBIDDEN non-integer numeric literal in JSON!");
        }
        JsonVal v;
        v.kind = JsonVal::J_INT;
        v.i_val = BigInt::from_string(src.substr(start, pos - start));
        return v;
    }

public:
    explicit ZeroFloatJsonParser(const std::string& s) : src(s) {}

    JsonVal parse_value() {
        char c = peek();
        if (c == '"') {
            JsonVal v; v.kind = JsonVal::J_STR; v.s_val = parse_string(); return v;
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) return parse_number();
        if (c == '[') {
            ++pos;
            JsonVal v; v.kind = JsonVal::J_ARR;
            if (peek() == ']') { ++pos; return v; }
            while (true) {
                v.arr.push_back(parse_value());
                char sep = peek();
                if (sep == ']') { ++pos; break; }
                if (sep != ',') throw std::runtime_error("Expected ',' or ']'");
                ++pos;
            }
            return v;
        }
        if (c == '{') {
            ++pos;
            JsonVal v; v.kind = JsonVal::J_OBJ;
            if (peek() == '}') { ++pos; return v; }
            while (true) {
                if (peek() != '"') throw std::runtime_error("Expected object key");
                std::string key = parse_string();
                if (peek() != ':') throw std::runtime_error("Expected ':'");
                ++pos;
                v.obj[key] = parse_value();
                char sep = peek();
                if (sep == '}') { ++pos; break; }
                if (sep != ',') throw std::runtime_error("Expected ',' or '}'");
                ++pos;
            }
            return v;
        }
        if (src.compare(pos, 4, "true") == 0) { pos += 4; JsonVal v; v.kind = JsonVal::J_BOOL; v.b_val = true; return v; }
        if (src.compare(pos, 5, "false") == 0) { pos += 5; JsonVal v; v.kind = JsonVal::J_BOOL; v.b_val = false; return v; }
        if (src.compare(pos, 4, "null") == 0) { pos += 4; JsonVal v; v.kind = JsonVal::J_NULL; return v; }
        throw std::runtime_error("Invalid token in JSON");
    }

    static JsonVal parse_full(const std::string& text) {
        ZeroFloatJsonParser p(text);
        JsonVal v = p.parse_value();
        p.skip_ws();
        if (p.pos != text.size()) throw std::runtime_error("Trailing garbage in JSON");
        return v;
    }
};

// ============================================================================
// 3. Independent Irreducibility (Berlekamp Matrix + Exhaustive Divisor Factor)
// ============================================================================

static int64_t mod_pow_i64(int64_t base, int64_t exp, int64_t mod) {
    int64_t r = 1;
    base = ((base % mod) + mod) % mod;
    while (exp > 0) {
        if (exp & 1) r = (r * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return r;
}

static bool is_prime_i64(int64_t n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (int64_t d = 3; d * d <= n; d += 2) if (n % d == 0) return false;
    return true;
}

static bool verify_irred_berlekamp_fq(const std::vector<BigInt>& poly_z, int64_t q) {
    if (!is_prime_i64(q)) return false;
    int m = static_cast<int>(poly_z.size()) - 1;
    if (m < 2) return false;
    int64_t lc_mod = poly_z.back().mod_i64(q);
    if (lc_mod == 0) return false;
    int64_t inv_lc = mod_pow_i64(lc_mod, q - 2, q);
    std::vector<int64_t> f(m + 1);
    for (int i = 0; i <= m; ++i) f[i] = (poly_z[i].mod_i64(q) * inv_lc) % q;

    auto strip_fq = [](std::vector<int64_t> a) {
        while (a.size() > 1 && a.back() == 0) a.pop_back();
        return a;
    };
    auto rem_fq = [&](std::vector<int64_t> a, const std::vector<int64_t>& b) {
        a = strip_fq(a);
        int db = static_cast<int>(b.size()) - 1;
        int64_t ilc = mod_pow_i64(b.back(), q - 2, q);
        for (int k = static_cast<int>(a.size()) - 1; k >= db; --k) {
            if (static_cast<int>(a.size()) - 1 < k) continue;
            int64_t c = (a[k] * ilc) % q;
            if (c != 0) {
                for (int j = 0; j <= db; ++j)
                    a[k - db + j] = (a[k - db + j] - c * b[j] % q + q) % q;
            }
            a = strip_fq(a);
        }
        return a;
    };
    auto gcd_fq = [&](std::vector<int64_t> a, std::vector<int64_t> b) {
        a = strip_fq(a); b = strip_fq(b);
        while (!(b.size() == 1 && b[0] == 0)) {
            auto r = rem_fq(a, b);
            a = std::move(b); b = std::move(r);
        }
        int64_t ilc = mod_pow_i64(a.back(), q - 2, q);
        for (auto& x : a) x = (x * ilc) % q;
        return a;
    };

    // 1. Squarefreeness: gcd(f, f') == 1 in F_q[x]
    std::vector<int64_t> df(m);
    for (int i = 1; i <= m; ++i) df[i - 1] = (i * f[i]) % q;
    df = strip_fq(df);
    if (df.size() == 1 && df[0] == 0) return false;
    auto g = gcd_fq(f, df);
    if (g.size() != 1 || g[0] != 1) return false;

    // 2. Berlekamp Frobenius matrix B in F_q^{m x m}: column c = x^{q*c} mod f(x)
    auto mul_mod_f = [&](const std::vector<int64_t>& a, const std::vector<int64_t>& b) {
        std::vector<int64_t> prod(a.size() + b.size() - 1, 0);
        for (size_t i = 0; i < a.size(); ++i)
            for (size_t j = 0; j < b.size(); ++j)
                prod[i + j] = (prod[i + j] + a[i] * b[j]) % q;
        return rem_fq(prod, f);
    };
    std::vector<int64_t> xq_base = {0, 1};
    std::vector<int64_t> xq = {1};
    for (int64_t e = q; e > 0; e >>= 1) {
        if (e & 1) xq = mul_mod_f(xq, xq_base);
        xq_base = mul_mod_f(xq_base, xq_base);
    }

    std::vector<std::vector<int64_t>> M(m, std::vector<int64_t>(m, 0));
    std::vector<int64_t> cur = {1};
    for (int col = 0; col < m; ++col) {
        for (size_t r = 0; r < cur.size(); ++r) M[r][col] = cur[r];
        M[col][col] = (M[col][col] - 1 + q) % q; // B - I_m
        cur = mul_mod_f(cur, xq);
    }

    // Compute rank_{F_q}(B - I_m): irreducible iff rank == m - 1!
    int rank = 0;
    for (int col = 0; col < m && rank < m; ++col) {
        int piv = -1;
        for (int r = rank; r < m; ++r) if (M[r][col] != 0) { piv = r; break; }
        if (piv < 0) continue;
        std::swap(M[rank], M[piv]);
        int64_t ip = mod_pow_i64(M[rank][col], q - 2, q);
        for (int c = col; c < m; ++c) M[rank][c] = (M[rank][c] * ip) % q;
        for (int r = 0; r < m; ++r) {
            if (r != rank && M[r][col] != 0) {
                int64_t fac = M[r][col];
                for (int c = col; c < m; ++c)
                    M[r][c] = (M[r][c] - fac * M[rank][c] % q + q) % q;
            }
        }
        ++rank;
    }
    return rank == m - 1;
}

static std::vector<int64_t> small_divisors(int64_t n) {
    n = std::abs(n);
    if (n == 0) return {0};
    std::vector<int64_t> out;
    for (int64_t d = 1; d * d <= n; ++d) {
        if (n % d == 0) {
            out.push_back(d); out.push_back(-d);
            if (d * d != n) { out.push_back(n / d); out.push_back(-(n / d)); }
        }
    }
    return out;
}

static bool verify_irred_divisor_factor_z(const std::vector<BigInt>& poly_z) {
    int m = static_cast<int>(poly_z.size()) - 1;
    if (m < 2 || m > 5) throw std::runtime_error("Divisor factor test expects 2 <= deg <= 5");
    if (poly_z[0].is_zero()) return false;
    int64_t c0 = poly_z[0].to_i64_checked();
    int64_t cm = poly_z[m].to_i64_checked();
    auto divs0 = small_divisors(c0);
    auto divsm = small_divisors(cm);

    // 1. Rational Root Theorem: r | c0, s | cm (s > 0)
    for (int64_t r : divs0) {
        for (int64_t s : divsm) {
            if (s <= 0) continue;
            BigRat cand{BigInt(r), BigInt(s)};
            BigRat acc(0);
            for (int i = m; i >= 0; --i) acc = acc * cand + BigRat(poly_z[i]);
            if (acc.is_zero()) return false;
        }
    }
    if (m <= 3) return true; // No linear factor => irreducible for deg 2 or 3!

    // 2. For deg 4 or 5: check if any quadratic factor a2 x^2 + a1 x + a0 in Z[x] divides poly_z!
    // Bound |a1| via Cauchy root bound: roots |z| <= 1 + max |c_i|/cm => |a1| <= 2 * a2 * (1 + max|c_i|).
    int64_t max_c = 0;
    for (int i = 0; i <= m; ++i) max_c = std::max(max_c, std::abs(poly_z[i].to_i64_checked()));
    for (int64_t a2 : divsm) {
        if (a2 <= 0) continue;
        int64_t bound_a1 = 2 * a2 * (1 + max_c) + 4;
        for (int64_t a0 : divs0) {
            for (int64_t a1 = -bound_a1; a1 <= bound_a1; ++a1) {
                // Synthetic division of poly_z by (a2 x^2 + a1 x + a0) over Q, checking integer quotient!
                std::vector<BigRat> rem(m + 1);
                for (int i = 0; i <= m; ++i) rem[i] = BigRat(poly_z[i]);
                bool int_quo = true;
                for (int k = m; k >= 2; --k) {
                    BigRat qk = rem[k] / BigRat(a2);
                    if (qk.den != BigInt(1)) { int_quo = false; break; }
                    rem[k] = BigRat(0);
                    rem[k - 1] = rem[k - 1] - qk * BigRat(a1);
                    rem[k - 2] = rem[k - 2] - qk * BigRat(a0);
                }
                if (int_quo && rem[0].is_zero() && rem[1].is_zero()) return false;
            }
        }
    }
    return true;
}

static void verify_primitive_irreducible_v2(const std::vector<BigInt>& poly_z, const JsonVal& witness) {
    if (poly_z.size() < 3) throw std::runtime_error("Polynomial degree < 2");
    if (poly_z.back().sign <= 0) throw std::runtime_error("Leading coeff <= 0");
    BigInt g(0);
    for (const auto& c : poly_z) g = bigint_gcd(g, c);
    if (g != BigInt(1)) throw std::runtime_error("Polynomial not primitive in Z[x]");
    std::string method = witness.at("method").as_str();
    if (method == "inert_prime") {
        int64_t q = witness.at("prime").as_i64();
        if (!verify_irred_berlekamp_fq(poly_z, q))
            throw std::runtime_error("Berlekamp F_q irreducibility failed");
    } else if (method == "kronecker_int") {
        if (!verify_irred_divisor_factor_z(poly_z))
            throw std::runtime_error("Divisor/quadratic irreducibility failed");
    } else {
        throw std::runtime_error("Unknown irreducibility method: " + method);
    }
}

// ============================================================================
// 4. Polynomials over BigRat + Sturm Isolation + Interval Sign Certifier
// ============================================================================

using PolyQ = std::vector<BigRat>;

static PolyQ strip_poly(PolyQ p) {
    while (p.size() > 1 && p.back().is_zero()) p.pop_back();
    return p;
}

static PolyQ mul_poly(const PolyQ& a, const PolyQ& b) {
    PolyQ r(a.size() + b.size() - 1, BigRat(0));
    for (size_t i = 0; i < a.size(); ++i)
        if (!a[i].is_zero())
            for (size_t j = 0; j < b.size(); ++j)
                r[i + j] = r[i + j] + a[i] * b[j];
    return strip_poly(std::move(r));
}

static PolyQ rem_poly(PolyQ a, const PolyQ& b_in) {
    PolyQ b = strip_poly(b_in);
    a = strip_poly(std::move(a));
    if (b.size() == 1 && b[0].is_zero()) throw std::runtime_error("Poly zero div");
    int db = static_cast<int>(b.size()) - 1;
    for (int k = static_cast<int>(a.size()) - 1; k >= db; --k) {
        if (static_cast<int>(a.size()) - 1 < k) continue;
        BigRat c = a[k] / b[db];
        if (!c.is_zero()) {
            for (int j = 0; j <= db; ++j) a[k - db + j] = a[k - db + j] - c * b[j];
        }
        a = strip_poly(std::move(a));
    }
    return a;
}

static PolyQ deriv_poly(const PolyQ& p) {
    if (p.size() <= 1) return {BigRat(0)};
    PolyQ d(p.size() - 1);
    for (size_t i = 1; i < p.size(); ++i) d[i - 1] = BigRat(static_cast<int64_t>(i)) * p[i];
    return strip_poly(std::move(d));
}

static BigRat eval_poly(const PolyQ& p, const BigRat& x) {
    BigRat acc(0);
    for (size_t i = p.size(); i > 0; --i) acc = acc * x + p[i - 1];
    return acc;
}

static std::vector<PolyQ> build_sturm(const PolyQ& p0, const PolyQ& p1) {
    std::vector<PolyQ> ch = {strip_poly(p0)};
    PolyQ s1 = strip_poly(p1);
    if (!(s1.size() == 1 && s1[0].is_zero())) ch.push_back(std::move(s1));
    while (ch.size() >= 2) {
        const PolyQ& last = ch.back();
        if (last.size() == 1 && !last[0].is_zero()) break;
        PolyQ r = rem_poly(ch[ch.size() - 2], last);
        if (r.size() == 1 && r[0].is_zero()) break;
        for (auto& c : r) c = -c;
        ch.push_back(std::move(r));
    }
    return ch;
}

static int sturm_vars(const std::vector<PolyQ>& ch, const BigRat& x) {
    std::vector<int> sgns;
    for (const auto& p : ch) {
        BigRat v = eval_poly(p, x);
        if (v.num.sign != 0) sgns.push_back(v.num.sign);
    }
    int v_cnt = 0;
    for (size_t i = 0; i + 1 < sgns.size(); ++i) if (sgns[i] * sgns[i + 1] < 0) ++v_cnt;
    return v_cnt;
}

static std::pair<BigRat, BigRat> interval_eval_pos(const PolyQ& p, const BigRat& lo, const BigRat& hi) {
    if (lo < BigRat(0) || hi < lo) throw std::runtime_error("Invalid positive interval");
    BigRat lo_s(0), hi_s(0), lo_p(1), hi_p(1);
    for (const auto& c : p) {
        if (c.num.sign >= 0) {
            lo_s = lo_s + c * lo_p;
            hi_s = hi_s + c * hi_p;
        } else {
            lo_s = lo_s + c * hi_p;
            hi_s = hi_s + c * lo_p;
        }
        lo_p = lo_p * lo;
        hi_p = hi_p * hi;
    }
    return {lo_s, hi_s};
}

static void verify_root_isolation_v2(const std::vector<BigInt>& poly_z, const BigRat& lo, const BigRat& hi) {
    if (lo <= BigRat(0) || lo >= hi) throw std::runtime_error("Root interval must satisfy 0 < lo < hi");
    PolyQ pq(poly_z.size());
    for (size_t i = 0; i < poly_z.size(); ++i) pq[i] = BigRat(poly_z[i]);
    BigRat vlo = eval_poly(pq, lo), vhi = eval_poly(pq, hi);
    if (vlo.num.sign * vhi.num.sign >= 0) throw std::runtime_error("Endpoints do not straddle root");
    PolyQ dp = deriv_poly(pq);
    auto ch = build_sturm(pq, dp);
    if (sturm_vars(ch, lo) - sturm_vars(ch, hi) != 1)
        throw std::runtime_error("Sturm root count != 1");
    auto [dlo, dhi] = interval_eval_pos(dp, lo, hi);
    if (!(dlo > BigRat(0) || dhi < BigRat(0)))
        throw std::runtime_error("Derivative interval contains zero");
}

// ============================================================================
// 5. Companion-Matrix Algebra Engine for K = Q[alpha]/(p(alpha))
// ============================================================================

using MatQ = std::vector<std::vector<BigRat>>;

static MatQ mat_zero_q(int r, int c) { return MatQ(r, std::vector<BigRat>(c, BigRat(0))); }

static MatQ mat_id_q(int n) {
    MatQ I = mat_zero_q(n, n);
    for (int i = 0; i < n; ++i) I[i][i] = BigRat(1);
    return I;
}

static MatQ mat_add_q(const MatQ& A, const MatQ& B) {
    int r = static_cast<int>(A.size()), c = static_cast<int>(A[0].size());
    MatQ R = mat_zero_q(r, c);
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < c; ++j) R[i][j] = A[i][j] + B[i][j];
    return R;
}

static MatQ mat_sub_q(const MatQ& A, const MatQ& B) {
    int r = static_cast<int>(A.size()), c = static_cast<int>(A[0].size());
    MatQ R = mat_zero_q(r, c);
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < c; ++j) R[i][j] = A[i][j] - B[i][j];
    return R;
}

static MatQ mat_scale_q(const BigRat& s, const MatQ& A) {
    int r = static_cast<int>(A.size()), c = static_cast<int>(A[0].size());
    MatQ R = mat_zero_q(r, c);
    if (s.is_zero()) return R;
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < c; ++j) R[i][j] = s * A[i][j];
    return R;
}

static MatQ mat_mul_q(const MatQ& A, const MatQ& B) {
    int r = static_cast<int>(A.size()), klen = static_cast<int>(B.size()), c = static_cast<int>(B[0].size());
    MatQ R = mat_zero_q(r, c);
    for (int i = 0; i < r; ++i) {
        for (int k = 0; k < klen; ++k) {
            if (!A[i][k].is_zero()) {
                for (int j = 0; j < c; ++j)
                    if (!B[k][j].is_zero()) R[i][j] = R[i][j] + A[i][k] * B[k][j];
            }
        }
    }
    return R;
}

static int mat_rank_q(MatQ M) {
    int rows = static_cast<int>(M.size());
    int cols = rows > 0 ? static_cast<int>(M[0].size()) : 0;
    int rk = 0;
    for (int col = 0; col < cols && rk < rows; ++col) {
        int piv = -1;
        for (int r = rk; r < rows; ++r) if (!M[r][col].is_zero()) { piv = r; break; }
        if (piv < 0) continue;
        std::swap(M[rk], M[piv]);
        BigRat pv = M[rk][col];
        for (int c = col; c < cols; ++c) M[rk][c] = M[rk][c] / pv;
        for (int r = 0; r < rows; ++r) {
            if (r != rk && !M[r][col].is_zero()) {
                BigRat f = M[r][col];
                for (int c = col; c < cols; ++c) M[r][c] = M[r][c] - f * M[rk][c];
            }
        }
        ++rk;
    }
    return rk;
}

struct CompanionFieldV2 {
    int deg = 0;
    PolyQ p_q, dp_q;
    BigRat lo, hi;
    std::vector<MatQ> C_pows; // I_m, C_p, ..., C_p^{m-1}

    CompanionFieldV2(const std::vector<BigInt>& poly_z, BigRat lo_in, BigRat hi_in)
        : deg(static_cast<int>(poly_z.size()) - 1), lo(std::move(lo_in)), hi(std::move(hi_in)) {
        p_q.resize(poly_z.size());
        for (size_t i = 0; i < poly_z.size(); ++i) p_q[i] = BigRat(poly_z[i]);
        dp_q = deriv_poly(p_q);

        MatQ C = mat_zero_q(deg, deg);
        for (int i = 0; i < deg - 1; ++i) C[i + 1][i] = BigRat(1);
        BigRat lc = p_q[deg];
        for (int i = 0; i < deg; ++i) C[i][deg - 1] = -(p_q[i] / lc);

        C_pows.resize(deg);
        C_pows[0] = mat_id_q(deg);
        for (int r = 1; r < deg; ++r) C_pows[r] = mat_mul_q(C_pows[r - 1], C);
    }

    // Represent element of K directly by its m x m companion matrix Phi(g) in Q^{m x m}!
    // Column 0 of Phi(g) recovers the exact polynomial coordinate vector (g_0, ..., g_{m-1})!
    MatQ parse_elem(const JsonVal& jv) const {
        const auto& arr = jv.as_arr();
        if (static_cast<int>(arr.size()) != deg) throw std::runtime_error("Bad K-elem length");
        MatQ M = mat_zero_q(deg, deg);
        for (int r = 0; r < deg; ++r) {
            BigRat c = BigRat::from_string(arr[r].as_str());
            if (!c.is_zero()) M = mat_add_q(M, mat_scale_q(c, C_pows[r]));
        }
        return M;
    }

    MatQ zero() const { return mat_zero_q(deg, deg); }
    MatQ one() const { return mat_id_q(deg); }
    MatQ from_q(const BigRat& q) const { return mat_scale_q(q, C_pows[0]); }

    bool is_zero(const MatQ& M) const {
        for (int i = 0; i < deg; ++i) if (!M[i][0].is_zero()) return false;
        return true;
    }

    bool is_rational(const MatQ& M) const {
        for (int i = 1; i < deg; ++i) if (!M[i][0].is_zero()) return false;
        return true;
    }

    PolyQ to_poly(const MatQ& M) const {
        PolyQ g(deg);
        for (int i = 0; i < deg; ++i) g[i] = M[i][0];
        return g;
    }

    MatQ pow_elem(MatQ base, int e) const {
        MatQ res = one();
        while (e > 0) {
            if (e & 1) res = mat_mul_q(res, base);
            base = mat_mul_q(base, base);
            e >>= 1;
        }
        return res;
    }

    MatQ eval_int_poly(const std::vector<BigInt>& pz, const MatQ& el) const {
        MatQ acc = zero();
        for (size_t i = pz.size(); i > 0; --i) {
            acc = mat_add_q(mat_mul_q(acc, el), from_q(BigRat(pz[i - 1])));
        }
        return acc;
    }

    void assert_pos(const MatQ& M, const std::string& tag) const {
        if (is_zero(M)) throw std::runtime_error("Expected > 0, got 0 at " + tag);
        PolyQ g = to_poly(M);
        auto [glo, ghi] = interval_eval_pos(g, lo, hi);
        (void)ghi;
        if (glo <= BigRat(0)) throw std::runtime_error("Interval positivity failed at " + tag);
        PolyQ rem_pg = rem_poly(mul_poly(dp_q, g), p_q);
        auto ts = build_sturm(p_q, rem_pg);
        if (sturm_vars(ts, lo) - sturm_vars(ts, hi) != 1)
            throw std::runtime_error("Tarski-Sturm Cauchy index != 1 at " + tag);
    }
};

// Assemble block matrix in Q^{(d*s) x (d*s)} from d x d grid of s x s rational blocks
static MatQ assemble_block_matrix(const std::vector<std::vector<MatQ>>& blocks, int d, int s) {
    MatQ B = mat_zero_q(d * s, d * s);
    for (int bi = 0; bi < d; ++bi)
        for (int bj = 0; bj < d; ++bj)
            for (int ri = 0; ri < s; ++ri)
                for (int rj = 0; rj < s; ++rj)
                    B[bi * s + ri][bj * s + rj] = blocks[bi][bj][ri][rj];
    return B;
}

static int64_t binom_i64(int n, int k) {
    if (k < 0 || k > n) return 0;
    int64_t r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - i + 1) / i;
    return r;
}

// ============================================================================
// 6. Full Certificate Verifier V2
// ============================================================================

struct CertSummary {
    std::string id;
    std::string mode;
    int d = 0;
    int deg = 0;
    int period = 0;
    int ties = 0;
};

static CertSummary verify_certificate_v2(const JsonVal& cert) {
    if (cert.at("schema").as_str() != "x56_jsr_barabanov_v1")
        throw std::runtime_error("Invalid schema");
    std::string cid = cert.at("id").as_str();
    int d = static_cast<int>(cert.at("dimension").as_i64());
    int k_num = static_cast<int>(cert.at("num_matrices").as_i64());
    if (d < 2 || k_num < 2) throw std::runtime_error("Invalid d or k");

    // 1. Field & Irrationality
    const JsonVal& f_obj = cert.at("field");
    std::vector<BigInt> f_poly;
    for (const auto& c : f_obj.at("minpoly_z").as_arr()) f_poly.push_back(c.i_val);
    int m = static_cast<int>(f_obj.at("degree").as_i64());
    if (static_cast<int>(f_poly.size()) - 1 != m) throw std::runtime_error("Field degree mismatch");
    verify_primitive_irreducible_v2(f_poly, f_obj.at("irred_witness"));
    BigRat alo = BigRat::from_string(f_obj.at("alpha_interval").at("lo").as_str());
    BigRat ahi = BigRat::from_string(f_obj.at("alpha_interval").at("hi").as_str());
    verify_root_isolation_v2(f_poly, alo, ahi);
    CompanionFieldV2 K(f_poly, alo, ahi);

    const JsonVal& jsr_obj = cert.at("jsr");
    MatQ lam = K.parse_elem(jsr_obj.at("lambda_elem"));
    K.assert_pos(lam, cid + ":lambda");
    std::vector<BigInt> lam_poly;
    for (const auto& c : jsr_obj.at("lambda_minpoly_z").as_arr()) lam_poly.push_back(c.i_val);
    int lam_deg = static_cast<int>(jsr_obj.at("lambda_degree").as_i64());
    if (lam_deg < 2 || static_cast<int>(lam_poly.size()) - 1 != lam_deg)
        throw std::runtime_error("JSR degree < 2");
    verify_primitive_irreducible_v2(lam_poly, jsr_obj.at("lambda_irred_witness"));
    if (!K.is_zero(K.eval_int_poly(lam_poly, lam)))
        throw std::runtime_error("lambda_elem does not annihilate lambda_minpoly_z");
    BigRat llo = BigRat::from_string(jsr_obj.at("lambda_interval").at("lo").as_str());
    BigRat lhi = BigRat::from_string(jsr_obj.at("lambda_interval").at("hi").as_str());
    verify_root_isolation_v2(lam_poly, llo, lhi);
    auto [elo, ehi] = interval_eval_pos(K.to_poly(lam), alo, ahi);
    BigRat max_lo = (llo > elo) ? llo : elo;
    BigRat min_hi = (lhi < ehi) ? lhi : ehi;
    if (max_lo >= min_hi) throw std::runtime_error("Disjoint lambda intervals");
    PolyQ lpq(lam_poly.size());
    for (size_t i = 0; i < lam_poly.size(); ++i) lpq[i] = BigRat(lam_poly[i]);
    if (eval_poly(lpq, max_lo).num.sign * eval_poly(lpq, min_hi).num.sign >= 0)
        throw std::runtime_error("Overlap interval does not straddle unique root of lambda_minpoly_z");

    // 2. Matrices (represented both as d x d of K-blocks and dm x dm rational block matrices!)
    bool rat_mats = cert.at("rational_matrices").as_bool();
    const auto& mats_arr = cert.at("matrices").as_arr();
    if (static_cast<int>(mats_arr.size()) != k_num) throw std::runtime_error("Matrix count mismatch");
    std::vector<std::vector<std::vector<MatQ>>> A_blocks(k_num, std::vector<std::vector<MatQ>>(d, std::vector<MatQ>(d)));
    std::vector<MatQ> A_big(k_num);
    for (int idx = 0; idx < k_num; ++idx) {
        const auto& rows = mats_arr[idx].as_arr();
        if (static_cast<int>(rows.size()) != d) throw std::runtime_error("Bad matrix rows");
        for (int r = 0; r < d; ++r) {
            const auto& cols = rows[r].as_arr();
            if (static_cast<int>(cols.size()) != d) throw std::runtime_error("Bad matrix cols");
            for (int c = 0; c < d; ++c) {
                A_blocks[idx][r][c] = K.parse_elem(cols[c]);
                if (rat_mats && !K.is_rational(A_blocks[idx][r][c]))
                    throw std::runtime_error("Non-rational matrix entry");
            }
        }
        A_big[idx] = assemble_block_matrix(A_blocks[idx], d, m);
    }

    if (cert.contains("base_field_extension")) {
        const auto& bf = cert.at("base_field_extension");
        MatQ h_el = K.parse_elem(bf.at("h_elem"));
        std::vector<BigInt> hp;
        for (const auto& c : bf.at("h_minpoly_z").as_arr()) hp.push_back(c.i_val);
        if (!K.is_zero(K.eval_int_poly(hp, h_el)))
            throw std::runtime_error("Base generator h_elem fails h_minpoly_z");
        K.assert_pos(h_el, cid + ":h_elem");
    }

    if (cert.contains("wavelet_subdivision_spec")) {
        const auto& ws = cert.at("wavelet_subdivision_spec");
        const auto& mask_arr = ws.at("mask").as_arr();
        int r_ord = static_cast<int>(ws.at("diff_order").as_i64());
        int M_len = static_cast<int>(mask_arr.size()) - 1;
        if (M_len - r_ord != d || k_num != 2) throw std::runtime_error("Mask dim mismatch");
        std::vector<MatQ> mask_k(M_len + 1);
        MatQ even_s = K.zero(), odd_s = K.zero();
        for (int i = 0; i <= M_len; ++i) {
            mask_k[i] = K.parse_elem(mask_arr[i]);
            if (i % 2 == 0) even_s = mat_add_q(even_s, mask_k[i]);
            else odd_s = mat_add_q(odd_s, mask_k[i]);
        }
        if (even_s != K.one() || odd_s != K.one())
            throw std::runtime_error("Refinement mask sum rules failed");
        auto get_m = [&](int idx) -> MatQ { return (0 <= idx && idx <= M_len) ? mask_k[idx] : K.zero(); };
        std::vector<std::vector<MatQ>> B0(M_len, std::vector<MatQ>(M_len)), B1(M_len, std::vector<MatQ>(M_len));
        for (int i = 0; i < M_len; ++i)
            for (int j = 0; j < M_len; ++j) {
                B0[i][j] = get_m(2 * i - j);
                B1[i][j] = get_m(2 * i + 1 - j);
            }
        std::vector<std::vector<MatQ>> D_op(M_len, std::vector<MatQ>(d, K.zero()));
        for (int col = 0; col < d; ++col)
            for (int s = 0; s <= r_ord; ++s)
                D_op[col + s][col] = K.from_q(BigRat(((s % 2 == 0) ? 1 : -1) * binom_i64(r_ord, s)));
        auto mul_kmats = [&](const auto& X, const auto& Y) {
            int xr = static_cast<int>(X.size()), xk = static_cast<int>(Y.size()), yc = static_cast<int>(Y[0].size());
            std::vector<std::vector<MatQ>> Z(xr, std::vector<MatQ>(yc, K.zero()));
            for (int i = 0; i < xr; ++i)
                for (int k = 0; k < xk; ++k)
                    for (int j = 0; j < yc; ++j)
                        Z[i][j] = mat_add_q(Z[i][j], mat_mul_q(X[i][k], Y[k][j]));
            return Z;
        };
        if (mul_kmats(B0, D_op) != mul_kmats(D_op, A_blocks[0]) ||
            mul_kmats(B1, D_op) != mul_kmats(D_op, A_blocks[1]))
            throw std::runtime_error("Wavelet two-scale difference restriction check failed");
    }

    // 3. Lower Bound Verification via dm x dm Rational Block Operators
    const JsonVal& lb = cert.at("lower_bound");
    int L = static_cast<int>(lb.at("period").as_i64());
    const auto& w_arr = lb.at("word").as_arr();
    if (L < 1 || static_cast<int>(w_arr.size()) != L) throw std::runtime_error("Bad word length");
    MatQ Aw_big = mat_id_q(d * m);
    for (int i = 0; i < L; ++i) {
        int wi = static_cast<int>(w_arr[i].as_i64());
        if (wi < 0 || wi >= k_num) throw std::runtime_error("Word index out of range");
        Aw_big = mat_mul_q(Aw_big, A_big[wi]);
    }

    auto diag_block = [&](const MatQ& blk) {
        std::vector<std::vector<MatQ>> G(d, std::vector<MatQ>(d, K.zero()));
        for (int i = 0; i < d; ++i) G[i][i] = blk;
        return assemble_block_matrix(G, d, m);
    };

    std::string lb_mode = lb.at("mode").as_str();
    if (lb_mode == "real_eig") {
        int64_t sgn = lb.at("eig_sign").as_i64();
        if (sgn != 1 && sgn != -1) throw std::runtime_error("Bad eig_sign");
        const auto& u_arr = lb.at("eig_vec").as_arr();
        if (static_cast<int>(u_arr.size()) != d) throw std::runtime_error("Bad eig_vec len");
        MatQ u_big = mat_zero_q(d * m, m);
        bool all_z = true;
        for (int i = 0; i < d; ++i) {
            MatQ ui = K.parse_elem(u_arr[i]);
            if (!K.is_zero(ui)) all_z = false;
            for (int r = 0; r < m; ++r)
                for (int c = 0; c < m; ++c) u_big[i * m + r][c] = ui[r][c];
        }
        if (all_z) throw std::runtime_error("Eigenvector is zero");
        MatQ mu = K.pow_elem(lam, L);
        if (sgn < 0) mu = mat_scale_q(BigRat(-1), mu);
        MatQ mu_big = diag_block(mu);
        if (mat_mul_q(Aw_big, u_big) != mat_mul_q(mu_big, u_big))
            throw std::runtime_error("A_w u != mu u in block representation");
        // Also check mu_big - Aw_big is rank-deficient (< d*m)
        if (mat_rank_q(mat_sub_q(mu_big, Aw_big)) >= d * m)
            throw std::runtime_error("mu I - A_w is nonsingular!");
    } else if (lb_mode == "complex_pair") {
        MatQ tau = K.parse_elem(lb.at("tau_elem"));
        MatQ D_el = K.parse_elem(lb.at("D_elem"));
        MatQ lam_2L = K.pow_elem(lam, 2 * L);
        MatQ exp_D = mat_sub_q(lam_2L, mat_scale_q(BigRat(BigInt(1), BigInt(4)), mat_mul_q(tau, tau)));
        if (D_el != exp_D) throw std::runtime_error("D_elem != lam^{2L} - tau^2/4");
        K.assert_pos(D_el, cid + ":D_elem");
        const auto& u_arr = lb.at("plane_vec").as_arr();
        if (static_cast<int>(u_arr.size()) != d) throw std::runtime_error("Bad plane_vec");
        MatQ u_big = mat_zero_q(d * m, m);
        bool all_z = true;
        for (int i = 0; i < d; ++i) {
            MatQ ui = K.parse_elem(u_arr[i]);
            if (!K.is_zero(ui)) all_z = false;
            for (int r = 0; r < m; ++r)
                for (int c = 0; c < m; ++c) u_big[i * m + r][c] = ui[r][c];
        }
        if (all_z) throw std::runtime_error("Plane vector is zero");
        MatQ Q_big = mat_add_q(
            mat_sub_q(mat_mul_q(Aw_big, Aw_big), mat_mul_q(diag_block(tau), Aw_big)),
            diag_block(lam_2L)
        );
        MatQ res_u = mat_mul_q(Q_big, u_big);
        for (int i = 0; i < d * m; ++i)
            for (int c = 0; c < m; ++c)
                if (!res_u[i][c].is_zero()) throw std::runtime_error("Quadratic plane eq failed");

        BigRat cos2t = BigRat::from_string(lb.at("niven_irrational_angle_cos2theta").as_str());
        // Check 2 * lam^{2L} * (cos2t + 1) == tau^2 in K (no inverse needed!)
        MatQ lhs_niv = mat_scale_q(BigRat(2) * (cos2t + BigRat(1)), lam_2L);
        if (lhs_niv != mat_mul_q(tau, tau)) throw std::runtime_error("Niven cos(2theta) mismatch");
        if (cos2t == BigRat(-1) || cos2t == BigRat(BigInt(-1), BigInt(2)) ||
            cos2t == BigRat(0) || cos2t == BigRat(BigInt(1), BigInt(2)) || cos2t == BigRat(1))
            throw std::runtime_error("Niven rational angle not excluded");
    } else {
        throw std::runtime_error("Unknown lb mode");
    }

    // 4. Upper Bound Verification
    const JsonVal& ub = cert.at("upper_bound");
    std::string pmode = cert.at("polytope_mode").as_str();
    int ties_cnt = 0;

    if (pmode == "real") {
        int mv = static_cast<int>(ub.at("num_vertices").as_i64());
        const auto& v_arr = ub.at("vertices").as_arr();
        if (static_cast<int>(v_arr.size()) != mv || mv < d) throw std::runtime_error("Bad vertices");
        std::vector<std::vector<MatQ>> V(mv, std::vector<MatQ>(d));
        for (int i = 0; i < mv; ++i) {
            const auto& coords = v_arr[i].as_arr();
            if (static_cast<int>(coords.size()) != d) throw std::runtime_error("Bad vertex dim");
            for (int r = 0; r < d; ++r) V[i][r] = K.parse_elem(coords[r]);
        }

        const auto& bas_arr = ub.at("basis_indices").as_arr();
        if (static_cast<int>(bas_arr.size()) != d) throw std::runtime_error("Bad basis size");
        std::vector<std::vector<MatQ>> VS_blk(d, std::vector<MatQ>(d));
        std::vector<bool> seen_b(mv, false);
        for (int c = 0; c < d; ++c) {
            int b = static_cast<int>(bas_arr[c].as_i64());
            if (b < 0 || b >= mv || seen_b[b]) throw std::runtime_error("Invalid basis index");
            seen_b[b] = true;
            for (int r = 0; r < d; ++r) VS_blk[r][c] = V[b][r];
        }
        MatQ VS_big = assemble_block_matrix(VS_blk, d, m);
        // Full-rank check in Q^{dm x dm}!
        if (mat_rank_q(VS_big) != d * m)
            throw std::runtime_error("Phi(V_S) is rank-deficient in Q^{dm x dm}!");

        const auto& winv_arr = ub.at("basis_inv").as_arr();
        std::vector<std::vector<MatQ>> W_blk(d, std::vector<MatQ>(d));
        for (int r = 0; r < d; ++r)
            for (int c = 0; c < d; ++c) W_blk[r][c] = K.parse_elem(winv_arr[r].as_arr()[c]);
        MatQ W_big = assemble_block_matrix(W_blk, d, m);
        MatQ Id_big = mat_id_q(d * m);
        if (mat_mul_q(VS_big, W_big) != Id_big || mat_mul_q(W_big, VS_big) != Id_big)
            throw std::runtime_error("Phi(V_S) * Phi(W) != I_{dm}");

        std::vector<std::vector<bool>> seen_pair(mv, std::vector<bool>(k_num, false));
        int pair_count = 0;
        for (const auto& entry : ub.at("decompositions").as_arr()) {
            int vi = static_cast<int>(entry.at("src_vertex").as_i64());
            int mj = static_cast<int>(entry.at("matrix_idx").as_i64());
            if (vi < 0 || vi >= mv || mj < 0 || mj >= k_num || seen_pair[vi][mj])
                throw std::runtime_error("Duplicate/bad (vi, mj)");
            seen_pair[vi][mj] = true;
            ++pair_count;

            std::vector<MatQ> lhs(d, K.zero()), rhs(d, K.zero());
            for (int r = 0; r < d; ++r)
                for (int c = 0; c < d; ++c)
                    lhs[r] = mat_add_q(lhs[r], mat_mul_q(A_blocks[mj][r][c], V[vi][c]));

            MatQ abs_sum = K.zero();
            std::vector<bool> used_v(mv, false);
            for (const auto& term : entry.at("terms").as_arr()) {
                int vl = static_cast<int>(term.at("vertex").as_i64());
                if (vl < 0 || vl >= mv || used_v[vl]) throw std::runtime_error("Bad target vertex");
                used_v[vl] = true;
                MatQ c_el = K.parse_elem(term.at("coeff"));
                int64_t sgn_c = term.at("sign").as_i64();
                if (sgn_c != 1 && sgn_c != -1) throw std::runtime_error("Bad term sign");
                MatQ sc = (sgn_c > 0) ? c_el : mat_scale_q(BigRat(-1), c_el);
                K.assert_pos(sc, cid + ":term_sign");
                abs_sum = mat_add_q(abs_sum, sc);
                for (int r = 0; r < d; ++r)
                    rhs[r] = mat_add_q(rhs[r], mat_mul_q(c_el, V[vl][r]));
            }
            for (int r = 0; r < d; ++r)
                if (lhs[r] != mat_mul_q(lam, rhs[r]))
                    throw std::runtime_error("Linear identity A_j v_i == lam * sum c_l v_l failed");

            MatQ slack = mat_sub_q(K.one(), abs_sum);
            bool claim_tie = entry.at("exact_boundary_tie").as_bool();
            if (K.is_zero(slack)) {
                if (!claim_tie) throw std::runtime_error("Unflagged exact boundary tie");
                ++ties_cnt;
            } else {
                if (claim_tie) throw std::runtime_error("False exact_boundary_tie claim");
                K.assert_pos(slack, cid + ":slack");
            }
        }
        if (pair_count != mv * k_num) throw std::runtime_error("Incomplete decomposition table");

    } else if (pmode == "elliptic") {
        MatQ D_el = K.parse_elem(lb.at("D_elem"));
        // Embed K[j]/(j^2 + D) -> Q^{2m x 2m}: Psi(a + j b) = [[a, -D*b], [b, a]]
        auto psi = [&](const MatQ& a, const MatQ& b) -> MatQ {
            MatQ P = mat_zero_q(2 * m, 2 * m);
            MatQ mDb = mat_scale_q(BigRat(-1), mat_mul_q(D_el, b));
            for (int r = 0; r < m; ++r) {
                for (int c = 0; c < m; ++c) {
                    P[r][c] = a[r][c];
                    P[r][m + c] = mDb[r][c];
                    P[m + r][c] = b[r][c];
                    P[m + r][m + c] = a[r][c];
                }
            }
            return P;
        };

        int md = static_cast<int>(ub.at("num_disks").as_i64());
        const auto& d_arr = ub.at("disks").as_arr();
        if (static_cast<int>(d_arr.size()) != md || 2 * md < d) throw std::runtime_error("Bad disks");
        // Store all 2*md complex generators as d-vectors of 2m x 2m Psi-matrices!
        std::vector<std::vector<MatQ>> Zcols(2 * md, std::vector<MatQ>(d));
        for (int i = 0; i < md; ++i) {
            const auto& coords = d_arr[i].as_arr();
            if (static_cast<int>(coords.size()) != d) throw std::runtime_error("Bad disk dim");
            for (int r = 0; r < d; ++r) {
                MatQ re = K.parse_elem(coords[r].at("re"));
                MatQ im = K.parse_elem(coords[r].at("im"));
                Zcols[2 * i][r] = psi(re, im);
                Zcols[2 * i + 1][r] = psi(re, mat_scale_q(BigRat(-1), im));
            }
        }

        const auto& bas_arr = ub.at("basis_indices").as_arr();
        if (static_cast<int>(bas_arr.size()) != d) throw std::runtime_error("Bad elliptic basis");
        std::vector<std::vector<MatQ>> ZS_blk(d, std::vector<MatQ>(d));
        std::vector<bool> seen_b(2 * md, false);
        for (int c = 0; c < d; ++c) {
            int b = static_cast<int>(bas_arr[c].as_i64());
            if (b < 0 || b >= 2 * md || seen_b[b]) throw std::runtime_error("Duplicate elliptic basis");
            seen_b[b] = true;
            for (int r = 0; r < d; ++r) ZS_blk[r][c] = Zcols[b][r];
        }
        MatQ ZS_big = assemble_block_matrix(ZS_blk, d, 2 * m);
        if (mat_rank_q(ZS_big) != 2 * d * m)
            throw std::runtime_error("Psi(Z_S) is rank-deficient in Q^{2dm x 2dm}!");

        const auto& winv_arr = ub.at("basis_inv_kj").as_arr();
        std::vector<std::vector<MatQ>> W_blk(d, std::vector<MatQ>(d));
        for (int r = 0; r < d; ++r) {
            for (int c = 0; c < d; ++c) {
                const auto& el = winv_arr[r].as_arr()[c];
                W_blk[r][c] = psi(K.parse_elem(el.at("re")), K.parse_elem(el.at("im")));
            }
        }
        MatQ W_big = assemble_block_matrix(W_blk, d, 2 * m);
        MatQ Id_big = mat_id_q(2 * d * m);
        if (mat_mul_q(ZS_big, W_big) != Id_big || mat_mul_q(W_big, ZS_big) != Id_big)
            throw std::runtime_error("Psi(Z_S) * Psi(W) != I_{2dm}");

        MatQ psi_lam = psi(lam, K.zero());
        std::vector<std::vector<bool>> seen_pair(md, std::vector<bool>(k_num, false));
        int pair_count = 0;
        for (const auto& entry : ub.at("decompositions").as_arr()) {
            int di = static_cast<int>(entry.at("src_disk").as_i64());
            int mj = static_cast<int>(entry.at("matrix_idx").as_i64());
            if (di < 0 || di >= md || mj < 0 || mj >= k_num || seen_pair[di][mj])
                throw std::runtime_error("Bad (src_disk, matrix_idx)");
            seen_pair[di][mj] = true;
            ++pair_count;

            std::vector<MatQ> lhs(d, mat_zero_q(2 * m, 2 * m)), rhs(d, mat_zero_q(2 * m, 2 * m));
            for (int r = 0; r < d; ++r)
                for (int c = 0; c < d; ++c)
                    lhs[r] = mat_add_q(lhs[r], mat_mul_q(psi(A_blocks[mj][r][c], K.zero()), Zcols[2 * di][c]));

            MatQ sum_t = K.zero();
            std::vector<bool> used_c(2 * md, false);
            for (const auto& term : entry.at("terms").as_arr()) {
                int c_idx = static_cast<int>(term.at("col_idx").as_i64());
                if (c_idx < 0 || c_idx >= 2 * md || used_c[c_idx])
                    throw std::runtime_error("Bad col_idx");
                used_c[c_idx] = true;
                MatQ z_re = K.parse_elem(term.at("zeta_re"));
                MatQ z_im = K.parse_elem(term.at("zeta_im"));
                MatQ t_up = K.parse_elem(term.at("t_upper"));
                K.assert_pos(t_up, cid + ":t_upper");
                MatQ n2 = mat_add_q(mat_mul_q(z_re, z_re), mat_mul_q(D_el, mat_mul_q(z_im, z_im)));
                MatQ gap = mat_sub_q(mat_mul_q(t_up, t_up), n2);
                if (!K.is_zero(gap)) K.assert_pos(gap, cid + ":mod_gap");
                sum_t = mat_add_q(sum_t, t_up);
                MatQ p_zeta = psi(z_re, z_im);
                for (int r = 0; r < d; ++r)
                    rhs[r] = mat_add_q(rhs[r], mat_mul_q(p_zeta, Zcols[c_idx][r]));
            }
            for (int r = 0; r < d; ++r)
                if (lhs[r] != mat_mul_q(psi_lam, rhs[r]))
                    throw std::runtime_error("Elliptic decomposition mismatch in Psi(K[j])");

            MatQ slack = mat_sub_q(K.one(), sum_t);
            bool claim_tie = entry.at("exact_boundary_tie").as_bool();
            if (K.is_zero(slack)) {
                if (!claim_tie) throw std::runtime_error("Unflagged elliptic boundary tie");
                ++ties_cnt;
            } else {
                if (claim_tie) throw std::runtime_error("False elliptic boundary tie claim");
                K.assert_pos(slack, cid + ":elliptic_slack");
            }
        }
        if (pair_count != md * k_num) throw std::runtime_error("Missing elliptic pairs");
    } else {
        throw std::runtime_error("Unknown polytope_mode");
    }

    if (ties_cnt != static_cast<int>(ub.at("num_exact_boundary_ties").as_i64()))
        throw std::runtime_error("Tie count mismatch");

    return {cid, pmode, d, lam_deg, L, ties_cnt};
}

// ============================================================================
// 7. Independent Positive Control & 10 Adversarial Tamper Tests in C++20
// ============================================================================

static std::pair<int, int> run_cpp_controls_and_tampers(const std::vector<JsonVal>& certs) {
    // Independent positive control: 2D sqrt(3) symmetric pair A_0 = [[0, 3], [1, 0]], A_1 = [[1, 0], [0, -1]]
    const std::string ctrl_json = R"({
      "schema": "x56_jsr_barabanov_v1",
      "id": "cpp_ctrl_sqrt3_2d",
      "category": "control",
      "title": "C++20 clean-room sqrt(3) positive control",
      "polytope_mode": "real",
      "dimension": 2,
      "num_matrices": 2,
      "rational_matrices": true,
      "field": {
        "minpoly_z": [-3, 0, 1],
        "degree": 2,
        "irred_witness": {"method": "inert_prime", "prime": 5},
        "alpha_interval": {"lo": "1732/1000", "hi": "1733/1000"}
      },
      "jsr": {
        "lambda_elem": ["0", "1"],
        "lambda_minpoly_z": [-3, 0, 1],
        "lambda_degree": 2,
        "lambda_irred_witness": {"method": "inert_prime", "prime": 5},
        "lambda_interval": {"lo": "1732/1000", "hi": "1733/1000"},
        "holder_diff_order": null
      },
      "matrices": [
        [[["0", "0"], ["3", "0"]], [["1", "0"], ["0", "0"]]],
        [[["1", "0"], ["0", "0"]], [["0", "0"], ["-1", "0"]]]
      ],
      "lower_bound": {
        "mode": "real_eig",
        "word": [0],
        "period": 1,
        "eig_sign": 1,
        "eig_vec": [["0", "1"], ["1", "0"]],
        "all_seeded_words": [{"word": [0], "eig_sign": 1}]
      },
      "upper_bound": {
        "num_vertices": 2,
        "num_symmetric_vertices": 4,
        "num_exact_boundary_ties": 2,
        "num_multivertex_boundary_ties": 0,
        "basis_indices": [0, 1],
        "basis_inv": [
          [["0", "1/6"], ["1/2", "0"]],
          [["0", "-1/6"], ["1/2", "0"]]
        ],
        "vertices": [[["0", "1"], ["1", "0"]], [["0", "-1"], ["1", "0"]]],
        "decompositions": [
          {"src_vertex": 0, "matrix_idx": 0, "exact_boundary_tie": true, "terms": [{"vertex": 0, "coeff": ["1", "0"], "sign": 1}]},
          {"src_vertex": 0, "matrix_idx": 1, "exact_boundary_tie": false, "terms": [{"vertex": 1, "coeff": ["0", "-1/3"], "sign": -1}]},
          {"src_vertex": 1, "matrix_idx": 0, "exact_boundary_tie": true, "terms": [{"vertex": 1, "coeff": ["-1", "0"], "sign": -1}]},
          {"src_vertex": 1, "matrix_idx": 1, "exact_boundary_tie": false, "terms": [{"vertex": 0, "coeff": ["0", "-1/3"], "sign": -1}]}
        ]
      }
    })";
    verify_certificate_v2(ZeroFloatJsonParser::parse_full(ctrl_json));

    int rejected = 0;
    auto expect_reject = [&](const std::string& name, const JsonVal& bad) {
        bool caught = false;
        try { verify_certificate_v2(bad); }
        catch (const std::exception&) { caught = true; }
        if (!caught) throw std::runtime_error("SECURITY FAILURE in V2: tamper not rejected: " + name);
        ++rejected;
    };

    // 1. Reducible cubic x^3 - 1 claiming inert prime
    {
        JsonVal t = certs[2];
        t.obj["field"].obj["minpoly_z"] = ZeroFloatJsonParser::parse_full("[-1, 0, 0, 1]");
        expect_reject("T1_reducible_cubic_berlekamp", t);
    }
    // 2. Reducible symmetric quartic (2x^2 - 3x + 1)(2x^2 + 3x + 1) = 4x^4 - 5x^2 + 1 claiming kronecker_int!
    {
        JsonVal t = certs[12];
        t.obj["field"].obj["minpoly_z"].arr[2].i_val = BigInt(-5);
        expect_reject("T2_reducible_symmetric_quartic", t);
    }
    // 3. Sturm interval containing 0 roots
    {
        JsonVal t = certs[0];
        t.obj["field"].obj["alpha_interval"].obj["lo"].s_val = "9/10";
        t.obj["field"].obj["alpha_interval"].obj["hi"].s_val = "19/20";
        expect_reject("T3_bad_sturm_interval", t);
    }
    // 4. Rank-deficient basis V_S
    {
        JsonVal t = certs[4];
        t.obj["upper_bound"].obj["vertices"].arr[1] = t.obj["upper_bound"].obj["vertices"].arr[0];
        expect_reject("T4_rank_deficient_VS", t);
    }
    // 5. Wrong basis_inv matrix
    {
        JsonVal t = certs[4];
        t.obj["upper_bound"].obj["basis_inv"].arr[0].arr[0].arr[0].s_val = "999";
        expect_reject("T5_corrupted_basis_inv", t);
    }
    // 6. Perturbed linear decomposition coeff
    {
        JsonVal t = certs[5];
        t.obj["upper_bound"].obj["decompositions"].arr[0].obj["terms"].arr[0].obj["coeff"].arr[0].s_val = "1001/1000";
        expect_reject("T6_perturbed_decomp_coeff", t);
    }
    // 7. Wrong wavelet refinement mask entry breaking B_0 D_r == D_r A_0
    {
        JsonVal t = certs[0];
        t.obj["wavelet_subdivision_spec"].obj["mask"].arr[3].arr[0].s_val = "99/100";
        expect_reject("T7_corrupted_wavelet_mask", t);
    }
    // 8. Corrupted periodic eigenvector in lower bound
    {
        JsonVal t = certs[7];
        t.obj["lower_bound"].obj["eig_vec"].arr[0].arr[0].s_val = "12345";
        expect_reject("T8_corrupted_eigenvector", t);
    }
    // 9. Corrupted elliptic complex basis rank
    {
        JsonVal t = certs[10];
        t.obj["upper_bound"].obj["disks"].arr[1] = t.obj["upper_bound"].obj["disks"].arr[0];
        expect_reject("T9_singular_elliptic_basis", t);
    }
    // 10. Non-integer numeric token in JSON parser
    {
        bool caught = false;
        try { ZeroFloatJsonParser::parse_full("{\"leak\": 3.14159}"); }
        catch (const std::exception&) { caught = true; }
        if (!caught) throw std::runtime_error("JSON parser failed to reject decimal literal!");
        ++rejected;
    }

    return {1, rejected};
}

int main(int argc, char** argv) {
    try {
        std::string path = (argc > 1)
            ? std::string(argv[1])
            : "02_DISCOVERIES/campaigns/x56-irrational-jsr-barabanov/certs/x56_jsr_suite.json";
        std::ifstream ifs(path);
        if (!ifs) {
            // fallback relative to campaign dir
            path = "certs/x56_jsr_suite.json";
            ifs.open(path);
            if (!ifs) throw std::runtime_error("Cannot open suite JSON");
        }
        std::ostringstream ss;
        ss << ifs.rdbuf();
        JsonVal root = ZeroFloatJsonParser::parse_full(ss.str());
        const auto& certs = root.at("certificates").as_arr();

        std::cout << "=== X-56 Clean-Room Verifier V2 (C++20 BigInt/BigRat + Companion Block Algebra + Berlekamp) ===\n";
        for (const auto& c : certs) {
            CertSummary s = verify_certificate_v2(c);
            std::cout << "  [PASS] " << s.id << std::string(std::max<int>(1, 41 - static_cast<int>(s.id.size())), ' ')
                      << "mode=" << s.mode << std::string(std::max<int>(1, 9 - static_cast<int>(s.mode.size())), ' ')
                      << "d=" << s.d << " deg=" << (s.deg < 10 ? " " : "") << s.deg
                      << " L=" << s.period << " exact_ties=" << (s.ties < 10 ? " " : "") << s.ties << "\n";
        }
        auto [n_ctrl, n_tamp] = run_cpp_controls_and_tampers(certs);
        std::cout << "  [PASS] Positive controls verified: " << n_ctrl << "/" << n_ctrl << "\n";
        std::cout << "  [PASS] Adversarial tamper tests REJECTED: " << n_tamp << "/" << n_tamp << "\n";
        std::cout << "=== V2 VERDICT: ALL " << certs.size() << " CERTIFICATES + "
                  << n_ctrl << " CONTROL + " << n_tamp << " TAMPERS PASSED (0 FLOATS) ===\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "[V2 ERROR] " << ex.what() << "\n";
        return 1;
    }
}
