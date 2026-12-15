// INDEPENDENT CLEAN-ROOM C++20 EXACT-Q POLAR-POLYTOPE FACET-ORBIT VERIFIER
// Zero external libraries (standard C++20 STL ONLY). Zero shared code with Python verifier.
// Zero floating-point arithmetic ANYWHERE in the entire binary (100% exact BigInt / BigRat,
// including 60-digit fixed-point BigInt decimal formatting of Theta and gamma!).
//
// Compile: c++ -O3 -std=c++20 -Wall -Wextra -Werror verify_polar_cpp.cpp -o verify_polar_cpp

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

// ===========================================================================
// 1. Exact Arbitrary-Precision Signed Integer (BigInt, base 10^9) & BigRat
// ===========================================================================

class BigInt {
public:
    static constexpr uint32_t BASE = 1000000000U;
    bool neg = false;
    std::vector<uint32_t> d; // little-endian limbs, normalized (no trailing zeros; 0 has empty d, neg=false)

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t uv = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            while (uv > 0) {
                d.push_back(static_cast<uint32_t>(uv % BASE));
                uv /= BASE;
            }
        } else if (v > 0) {
            uint64_t uv = static_cast<uint64_t>(v);
            while (uv > 0) {
                d.push_back(static_cast<uint32_t>(uv % BASE));
                uv /= BASE;
            }
        }
    }

    static BigInt from_string(const std::string& s) {
        BigInt r;
        size_t pos = 0;
        bool is_neg = false;
        if (pos < s.size() && (s[pos] == '-' || s[pos] == '+')) {
            is_neg = (s[pos] == '-');
            ++pos;
        }
        for (size_t i = s.size(); i > pos; ) {
            size_t start = (i > pos + 9) ? (i - 9) : pos;
            uint32_t chunk = 0;
            for (size_t j = start; j < i; ++j) {
                if (s[j] < '0' || s[j] > '9') throw std::runtime_error("Invalid BigInt string");
                chunk = chunk * 10U + static_cast<uint32_t>(s[j] - '0');
            }
            r.d.push_back(chunk);
            i = start;
        }
        r.neg = is_neg;
        r.trim();
        return r;
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) neg = false;
    }

    bool is_zero() const { return d.empty(); }
    bool is_one() const { return !neg && d.size() == 1 && d[0] == 1; }
    bool is_neg() const { return neg && !d.empty(); }

    BigInt abs_val() const {
        BigInt r = *this;
        r.neg = false;
        return r;
    }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg = !r.neg;
        return r;
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i > 0; --i) {
            if (a.d[i - 1] != b.d[i - 1]) return a.d[i - 1] < b.d[i - 1] ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.neg != b.neg) return a.neg ? -1 : 1;
        int c = cmp_abs(a, b);
        return a.neg ? -c : c;
    }

    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(*this, o) != 0; }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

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
        return r;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size());
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t diff = static_cast<int64_t>(a.d[i]) - borrow - (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0LL);
            if (diff < 0) {
                diff += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.d[i] = static_cast<uint32_t>(diff);
        }
        r.trim();
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) {
            BigInt r = add_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        } else {
            BigInt r = sub_abs(o, *this);
            r.neg = o.neg;
            r.trim();
            return r;
        }
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.d.size();
            while (carry > 0) {
                uint64_t cur = r.d[k] + carry;
                r.d[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    void mul_small_inplace(uint32_t m) {
        if (m == 0 || is_zero()) {
            d.clear();
            neg = false;
            return;
        }
        uint64_t carry = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(d[i]) * m + carry;
            d[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) d.push_back(static_cast<uint32_t>(carry));
    }

    void add_small_inplace(uint32_t addv) {
        uint64_t carry = addv;
        for (size_t i = 0; i < d.size() && carry > 0; ++i) {
            uint64_t cur = static_cast<uint64_t>(d[i]) + carry;
            d[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) d.push_back(static_cast<uint32_t>(carry));
    }

    // Truncated division (C++ semantics): a = q * b + r, |r| < |b|, sign(r) == sign(a)
    static std::pair<BigInt, BigInt> divmod(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a};
        if (c == 0) {
            BigInt q(1);
            q.neg = (a.neg != b.neg);
            return {q, BigInt(0)};
        }
        if (b.d.size() == 1) {
            uint32_t div = b.d[0];
            BigInt q;
            q.d.resize(a.d.size());
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i > 0; --i) {
                uint64_t cur = rem * BASE + a.d[i - 1];
                q.d[i - 1] = static_cast<uint32_t>(cur / div);
                rem = cur % div;
            }
            q.neg = (a.neg != b.neg);
            q.trim();
            BigInt r(static_cast<int64_t>(rem));
            if (!r.is_zero()) r.neg = a.neg;
            return {q, r};
        }

        // Knuth-style normalized limb long division
        uint32_t norm = BASE / (b.d.back() + 1U);
        BigInt x = a.abs_val();
        BigInt y = b.abs_val();
        x.mul_small_inplace(norm);
        y.mul_small_inplace(norm);

        BigInt q;
        q.d.assign(x.d.size(), 0);
        BigInt cur;
        uint64_t y_hi = y.d.back();
        uint64_t y_hi2 = y.d[y.d.size() - 2];

        for (size_t i = x.d.size(); i > 0; --i) {
            // cur = cur * BASE + x.d[i-1]
            if (!cur.is_zero()) {
                cur.d.insert(cur.d.begin(), x.d[i - 1]);
            } else if (x.d[i - 1] != 0) {
                cur.d.push_back(x.d[i - 1]);
            }
            uint64_t c_hi = (cur.d.size() > y.d.size()) ? cur.d[y.d.size()] : 0ULL;
            uint64_t c_lo = (cur.d.size() >= y.d.size()) ? cur.d[y.d.size() - 1] : 0ULL;
            uint64_t qhat = (c_hi * BASE + c_lo) / y_hi;
            if (qhat >= BASE) qhat = BASE - 1;
            // Refine qhat using second limb
            uint64_t rhat = (c_hi * BASE + c_lo) - qhat * y_hi;
            uint64_t c_third = (cur.d.size() >= y.d.size() - 1 && y.d.size() >= 2) ? cur.d[y.d.size() - 2] : 0ULL;
            while (rhat < BASE && qhat * y_hi2 > rhat * BASE + c_third) {
                --qhat;
                rhat += y_hi;
            }
            if (qhat > 0) {
                BigInt prod = y;
                prod.mul_small_inplace(static_cast<uint32_t>(qhat));
                while (cmp_abs(cur, prod) < 0) {
                    --qhat;
                    prod = prod - y;
                }
                cur = cur - prod;
                while (cmp_abs(cur, y) >= 0) {
                    ++qhat;
                    cur = cur - y;
                }
            }
            q.d[i - 1] = static_cast<uint32_t>(qhat);
        }
        q.neg = (a.neg != b.neg);
        q.trim();
        // Divide remainder by norm
        BigInt r;
        if (!cur.is_zero()) {
            r.d.resize(cur.d.size());
            uint64_t rem = 0;
            for (size_t i = cur.d.size(); i > 0; --i) {
                uint64_t v = rem * BASE + cur.d[i - 1];
                r.d[i - 1] = static_cast<uint32_t>(v / norm);
                rem = v % norm;
            }
            r.neg = a.neg;
            r.trim();
        }
        return {q, r};
    }

    BigInt operator/(const BigInt& o) const { return divmod(*this, o).first; }
    BigInt operator%(const BigInt& o) const { return divmod(*this, o).second; }

    BigInt& operator+=(const BigInt& o) { *this = *this + o; return *this; }
    BigInt& operator-=(const BigInt& o) { *this = *this - o; return *this; }
    BigInt& operator*=(const BigInt& o) { *this = *this * o; return *this; }

    // Floor division for positive denominator b > 0: floor(a / b)
    static BigInt floor_div_pos(const BigInt& a, const BigInt& b) {
        if (b <= BigInt(0)) throw std::runtime_error("floor_div_pos requires b > 0");
        auto [q, r] = divmod(a, b);
        if (r.is_neg()) q -= BigInt(1);
        return q;
    }

    // Exact ceiling division for positive denominator b > 0: ceil(a / b)
    static BigInt ceil_div_pos(const BigInt& a, const BigInt& b) {
        return -floor_div_pos(-a, b);
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs_val();
        b = b.abs_val();
        while (!b.is_zero()) {
            BigInt r = a % b;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    static BigInt lcm(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return BigInt(0);
        return (a.abs_val() / gcd(a, b)) * b.abs_val();
    }

    // Exact floor(sqrt(n)) for n >= 0 via Newton's method (100% exact BigInt!)
    static BigInt isqrt(const BigInt& n) {
        if (n.is_neg()) throw std::runtime_error("isqrt of negative BigInt");
        if (n.is_zero()) return BigInt(0);
        // Initial overestimate: 10^(ceil(digits/2)) ~ BASE^(ceil(limbs/2))
        size_t half_limbs = (n.d.size() + 1) / 2;
        BigInt x;
        x.d.assign(half_limbs + 1, 0);
        x.d[half_limbs] = 1;
        while (true) {
            BigInt nx = (x + n / x) / BigInt(2);
            if (nx >= x) break;
            x = std::move(nx);
        }
        // Final exactness guard
        while ((x + BigInt(1)) * (x + BigInt(1)) <= n) x += BigInt(1);
        while (x * x > n) x -= BigInt(1);
        return x;
    }

    int64_t to_int64() const {
        if (d.size() > 2) throw std::runtime_error("BigInt overflows int64");
        uint64_t v = 0;
        for (size_t i = d.size(); i > 0; --i) v = v * BASE + d[i - 1];
        if (!neg) {
            if (v > static_cast<uint64_t>(INT64_MAX)) throw std::runtime_error("BigInt overflows int64");
            return static_cast<int64_t>(v);
        } else {
            if (v > static_cast<uint64_t>(INT64_MAX) + 1ULL) throw std::runtime_error("BigInt underflows int64");
            if (v == static_cast<uint64_t>(INT64_MAX) + 1ULL) return INT64_MIN;
            return -static_cast<int64_t>(v);
        }
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        std::ostringstream oss;
        if (neg) oss << '-';
        oss << d.back();
        for (size_t i = d.size() - 1; i > 0; --i) {
            uint32_t v = d[i - 1];
            char buf[10];
            for (int k = 8; k >= 0; --k) {
                buf[k] = static_cast<char>('0' + (v % 10U));
                v /= 10U;
            }
            buf[9] = '\0';
            oss << buf;
        }
        return oss.str();
    }
};

struct BigRat {
    BigInt num;
    BigInt den; // always > 0, gcd(|num|, den) == 1

    BigRat() : num(0), den(1) {}
    BigRat(int64_t v) : num(v), den(1) {}
    BigRat(const BigInt& n) : num(n), den(1) {}
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
        if (den.is_neg()) {
            num = -num;
            den = -den;
        }
        if (num.is_zero()) {
            den = BigInt(1);
            return;
        }
        BigInt g = BigInt::gcd(num, den);
        if (!g.is_one()) {
            num = num / g;
            den = den / g;
        }
    }

    bool is_zero() const { return num.is_zero(); }
    BigRat abs_val() const { return BigRat(num.abs_val(), den); }
    BigRat operator-() const { return BigRat(-num, den); }

    BigRat operator+(const BigRat& o) const {
        BigInt g = BigInt::gcd(den, o.den);
        BigInt d1 = den / g;
        BigInt d2 = o.den / g;
        return BigRat(num * d2 + o.num * d1, d1 * o.den);
    }
    BigRat operator-(const BigRat& o) const { return *this + (-o); }
    BigRat operator*(const BigRat& o) const {
        BigInt g1 = BigInt::gcd(num, o.den);
        BigInt g2 = BigInt::gcd(o.num, den);
        return BigRat((num / g1) * (o.num / g2), (den / g2) * (o.den / g1));
    }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat division by zero");
        return *this * BigRat(o.den, o.num);
    }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return num * o.den < o.num * den; }
    bool operator<=(const BigRat& o) const { return num * o.den <= o.num * den; }
    bool operator>(const BigRat& o) const { return num * o.den > o.num * den; }
    bool operator>=(const BigRat& o) const { return num * o.den >= o.num * den; }

    BigInt nearest_int() const {
        return BigInt::floor_div_pos(num * BigInt(2) + den, den * BigInt(2));
    }

    std::string to_string() const { return num.to_string() + "/" + den.to_string(); }
};

// ===========================================================================
// 2. Minimal Exact Strict JSON Parser (integers stored as exact BigInt/int64)
// ===========================================================================

struct JsonVal {
    enum Type { J_NULL, J_BOOL, J_INT, J_NUM_RAW, J_STR, J_ARR, J_OBJ } type = J_NULL;
    bool bval = false;
    BigInt ival;
    std::string sval;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& k) const {
        if (type != J_OBJ) throw std::runtime_error("JSON expected object for key " + k);
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("JSON missing key: " + k);
        return it->second;
    }
    bool has(const std::string& k) const {
        return type == J_OBJ && obj.find(k) != obj.end();
    }
    int64_t as_i64(const std::string& ctx = "") const {
        if (type != J_INT) throw std::runtime_error("JSON expected exact integer: " + ctx);
        return ival.to_int64();
    }
    const BigInt& as_bigint(const std::string& ctx = "") const {
        if (type != J_INT) throw std::runtime_error("JSON expected exact integer: " + ctx);
        return ival;
    }
    const std::string& as_str(const std::string& ctx = "") const {
        if (type != J_STR) throw std::runtime_error("JSON expected string: " + ctx);
        return sval;
    }
    const std::vector<JsonVal>& as_arr(const std::string& ctx = "") const {
        if (type != J_ARR) throw std::runtime_error("JSON expected array: " + ctx);
        return arr;
    }
};

class JsonParser {
    const std::string& s;
    size_t p = 0;

    void skip_ws() {
        while (p < s.size() && (s[p] == ' ' || s[p] == '\t' || s[p] == '\r' || s[p] == '\n')) ++p;
    }

    char peek() {
        skip_ws();
        if (p >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        return s[p];
    }

    std::string parse_str() {
        if (peek() != '"') throw std::runtime_error("Expected '\"' in JSON");
        ++p;
        std::string out;
        while (p < s.size()) {
            char c = s[p++];
            if (c == '"') return out;
            if (c == '\\') {
                if (p >= s.size()) throw std::runtime_error("Bad escape in JSON");
                char e = s[p++];
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        if (p + 4 > s.size()) throw std::runtime_error("Bad \\u escape");
                        p += 4;
                        out.push_back('?');
                        break;
                    }
                    default: throw std::runtime_error("Unknown escape in JSON");
                }
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated string in JSON");
    }

    JsonVal parse_num() {
        skip_ws();
        size_t start = p;
        if (p < s.size() && s[p] == '-') ++p;
        if (p >= s.size() || s[p] < '0' || s[p] > '9') throw std::runtime_error("Invalid number in JSON");
        while (p < s.size() && s[p] >= '0' && s[p] <= '9') ++p;
        bool is_float = false;
        if (p < s.size() && s[p] == '.') {
            is_float = true;
            ++p;
            while (p < s.size() && s[p] >= '0' && s[p] <= '9') ++p;
        }
        if (p < s.size() && (s[p] == 'e' || s[p] == 'E')) {
            is_float = true;
            ++p;
            if (p < s.size() && (s[p] == '+' || s[p] == '-')) ++p;
            while (p < s.size() && s[p] >= '0' && s[p] <= '9') ++p;
        }
        JsonVal v;
        std::string tok = s.substr(start, p - start);
        if (!is_float) {
            v.type = JsonVal::J_INT;
            v.ival = BigInt::from_string(tok);
        } else {
            v.type = JsonVal::J_NUM_RAW;
            v.sval = tok;
        }
        return v;
    }

public:
    explicit JsonParser(const std::string& src) : s(src) {}

    JsonVal parse_val() {
        char c = peek();
        if (c == '"') {
            JsonVal v;
            v.type = JsonVal::J_STR;
            v.sval = parse_str();
            return v;
        }
        if (c == '{') {
            ++p;
            JsonVal v;
            v.type = JsonVal::J_OBJ;
            if (peek() == '}') { ++p; return v; }
            while (true) {
                std::string k = parse_str();
                if (peek() != ':') throw std::runtime_error("Expected ':' in JSON object");
                ++p;
                v.obj[std::move(k)] = parse_val();
                char nxt = peek();
                if (nxt == '}') { ++p; break; }
                if (nxt != ',') throw std::runtime_error("Expected ',' or '}' in JSON object");
                ++p;
            }
            return v;
        }
        if (c == '[') {
            ++p;
            JsonVal v;
            v.type = JsonVal::J_ARR;
            if (peek() == ']') { ++p; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                char nxt = peek();
                if (nxt == ']') { ++p; break; }
                if (nxt != ',') throw std::runtime_error("Expected ',' or ']' in JSON array");
                ++p;
            }
            return v;
        }
        if (c == 't' && s.compare(p, 4, "true") == 0) {
            p += 4;
            JsonVal v;
            v.type = JsonVal::J_BOOL;
            v.bval = true;
            return v;
        }
        if (c == 'f' && s.compare(p, 5, "false") == 0) {
            p += 5;
            JsonVal v;
            v.type = JsonVal::J_BOOL;
            v.bval = false;
            return v;
        }
        if (c == 'n' && s.compare(p, 4, "null") == 0) {
            p += 4;
            JsonVal v;
            v.type = JsonVal::J_NULL;
            return v;
        }
        return parse_num();
    }
};

// ===========================================================================
// 3. Dynamic Exact Bitset (supports arbitrarily large |V|, e.g. |V| = 1000+)
// ===========================================================================

struct BitMask {
    std::vector<uint64_t> w;

    BitMask() = default;
    explicit BitMask(size_t nbits) : w((nbits + 63) / 64, 0ULL) {}

    void set(size_t idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    void clear(size_t idx) { w[idx >> 6] &= ~(1ULL << (idx & 63)); }
    bool test(size_t idx) const { return (w[idx >> 6] >> (idx & 63)) & 1ULL; }

    size_t popcount() const {
        size_t s = 0;
        for (uint64_t x : w) s += static_cast<size_t>(__builtin_popcountll(x));
        return s;
    }

    bool empty() const {
        for (uint64_t x : w) if (x != 0ULL) return false;
        return true;
    }

    BitMask operator&(const BitMask& o) const {
        BitMask r;
        r.w.resize(w.size());
        for (size_t i = 0; i < w.size(); ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }

    BitMask operator|(const BitMask& o) const {
        BitMask r;
        r.w.resize(w.size());
        for (size_t i = 0; i < w.size(); ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }

    bool is_subset_of(const BitMask& o) const {
        for (size_t i = 0; i < w.size(); ++i) {
            if ((w[i] & o.w[i]) != w[i]) return false;
        }
        return true;
    }

    std::vector<size_t> to_indices() const {
        std::vector<size_t> out;
        for (size_t wi = 0; wi < w.size(); ++wi) {
            uint64_t x = w[wi];
            while (x) {
                unsigned bit = static_cast<unsigned>(__builtin_ctzll(x));
                out.push_back((wi << 6) + bit);
                x &= (x - 1ULL);
            }
        }
        return out;
    }

    bool operator==(const BitMask& o) const { return w == o.w; }
    bool operator!=(const BitMask& o) const { return w != o.w; }
    bool operator<(const BitMask& o) const { return w < o.w; }
};

// ===========================================================================
// 4. Exact Linear Algebra, Bareiss Det/LDL^T, Exact LLL, Fincke-Pohst
// ===========================================================================

using IntVec = std::vector<BigInt>;
using IntMat = std::vector<IntVec>;

BigInt gcd_vec(const IntVec& v) {
    BigInt g(0);
    for (const auto& x : v) g = BigInt::gcd(g, x);
    return g;
}

IntMat mat_mul(const IntMat& A, const IntMat& B) {
    size_t m = A.size(), klen = B.size(), n = B[0].size();
    IntMat C(m, IntVec(n, BigInt(0)));
    for (size_t i = 0; i < m; ++i) {
        for (size_t k = 0; k < klen; ++k) {
            if (A[i][k].is_zero()) continue;
            for (size_t j = 0; j < n; ++j) {
                if (!B[k][j].is_zero()) C[i][j] += A[i][k] * B[k][j];
            }
        }
    }
    return C;
}

IntMat mat_transpose(const IntMat& A) {
    size_t m = A.size(), n = A[0].size();
    IntMat T(n, IntVec(m));
    for (size_t i = 0; i < m; ++i)
        for (size_t j = 0; j < n; ++j)
            T[j][i] = A[i][j];
    return T;
}

BigInt quad_form(const IntMat& M, const IntVec& v) {
    size_t n = v.size();
    BigInt s(0);
    for (size_t i = 0; i < n; ++i) {
        if (v[i].is_zero()) continue;
        s += v[i] * v[i] * M[i][i];
        for (size_t j = i + 1; j < n; ++j) {
            if (!v[j].is_zero() && !M[i][j].is_zero()) {
                s += BigInt(2) * v[i] * v[j] * M[i][j];
            }
        }
    }
    return s;
}

BigInt bareiss_det(IntMat A) {
    size_t n = A.size();
    if (n == 0) return BigInt(1);
    int sign = 1;
    BigInt prev(1);
    for (size_t k = 0; k < n; ++k) {
        if (A[k][k].is_zero()) {
            size_t sw = n;
            for (size_t r = k + 1; r < n; ++r) {
                if (!A[r][k].is_zero()) { sw = r; break; }
            }
            if (sw == n) return BigInt(0);
            std::swap(A[k], A[sw]);
            sign = -sign;
        }
        BigInt piv = A[k][k];
        for (size_t i = k + 1; i < n; ++i) {
            BigInt aik = A[i][k];
            for (size_t j = k + 1; j < n; ++j) {
                BigInt num = A[i][j] * piv - aik * A[k][j];
                auto [q, rem] = BigInt::divmod(num, prev);
                if (!rem.is_zero()) throw std::runtime_error("Bareiss exact division failed");
                A[i][j] = std::move(q);
            }
            A[i][k] = BigInt(0);
        }
        prev = piv;
    }
    return sign < 0 ? -A[n - 1][n - 1] : A[n - 1][n - 1];
}

std::vector<BigRat> solve_linear_rat(std::vector<std::vector<BigRat>> A, std::vector<BigRat> b) {
    size_t n = A.size();
    for (size_t col = 0; col < n; ++col) {
        size_t piv = n;
        for (size_t r = col; r < n; ++r) {
            if (!A[r][col].is_zero()) { piv = r; break; }
        }
        if (piv == n) throw std::runtime_error("Singular matrix in exact linear solve");
        if (piv != col) {
            std::swap(A[col], A[piv]);
            std::swap(b[col], b[piv]);
        }
        BigRat pv = A[col][col];
        for (size_t j = col; j < n; ++j) A[col][j] = A[col][j] / pv;
        b[col] = b[col] / pv;
        for (size_t r = 0; r < n; ++r) {
            if (r != col && !A[r][col].is_zero()) {
                BigRat f = A[r][col];
                for (size_t j = col; j < n; ++j) A[r][j] = A[r][j] - f * A[col][j];
                b[r] = b[r] - f * b[col];
            }
        }
    }
    return b;
}

IntMat invert_unimodular(const IntMat& T) {
    size_t n = T.size();
    BigInt det = bareiss_det(T);
    if (!det.abs_val().is_one()) throw std::runtime_error("Matrix not unimodular");
    std::vector<std::vector<BigRat>> aug(n, std::vector<BigRat>(2 * n));
    for (size_t r = 0; r < n; ++r) {
        for (size_t c = 0; c < n; ++c) {
            aug[r][c] = BigRat(T[r][c]);
            aug[r][n + c] = BigRat(r == c ? 1 : 0);
        }
    }
    for (size_t col = 0; col < n; ++col) {
        size_t piv = n;
        for (size_t r = col; r < n; ++r) {
            if (!aug[r][col].is_zero()) { piv = r; break; }
        }
        if (piv == n) throw std::runtime_error("Singular unimodular matrix");
        if (piv != col) std::swap(aug[col], aug[piv]);
        BigRat pv = aug[col][col];
        for (size_t j = col; j < 2 * n; ++j) aug[col][j] = aug[col][j] / pv;
        for (size_t r = 0; r < n; ++r) {
            if (r != col && !aug[r][col].is_zero()) {
                BigRat f = aug[r][col];
                for (size_t j = col; j < 2 * n; ++j) aug[r][j] = aug[r][j] - f * aug[col][j];
            }
        }
    }
    IntMat Tinv(n, IntVec(n));
    for (size_t r = 0; r < n; ++r) {
        for (size_t c = 0; c < n; ++c) {
            if (!aug[r][n + c].den.is_one()) throw std::runtime_error("Unimodular inverse not integral");
            Tinv[r][c] = aug[r][n + c].num;
        }
    }
    IntMat prod = mat_mul(T, Tinv);
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j)
            if (prod[i][j] != BigInt(i == j ? 1 : 0))
                throw std::runtime_error("T * Tinv != I");
    return Tinv;
}

size_t exact_affine_rank(const std::vector<IntVec>& pts, size_t d) {
    if (pts.size() <= 1) return 0;
    const IntVec& p0 = pts[0];
    std::vector<IntVec> basis;
    std::vector<size_t> pcols;
    std::vector<BigInt> pvals;
    for (size_t idx = 1; idx < pts.size(); ++idx) {
        IntVec v(d);
        for (size_t c = 0; c < d; ++c) v[c] = pts[idx][c] - p0[c];
        for (size_t bi = 0; bi < basis.size(); ++bi) {
            size_t pc = pcols[bi];
            if (!v[pc].is_zero()) {
                BigInt g = BigInt::gcd(v[pc], pvals[bi]);
                BigInt a = pvals[bi] / g;
                BigInt b = v[pc] / g;
                for (size_t c = 0; c < d; ++c) {
                    v[c] = a * v[c] - b * basis[bi][c];
                }
            }
        }
        size_t pc = d;
        for (size_t c = 0; c < d; ++c) {
            if (!v[c].is_zero()) { pc = c; break; }
        }
        if (pc != d) {
            BigInt g(0);
            for (size_t c = pc; c < d; ++c) g = BigInt::gcd(g, v[c]);
            if (!g.is_zero() && !g.is_one()) {
                for (size_t c = pc; c < d; ++c) v[c] = v[c] / g;
            }
            if (v[pc].is_neg()) {
                for (size_t c = pc; c < d; ++c) v[c] = -v[c];
            }
            pcols.push_back(pc);
            pvals.push_back(v[pc]);
            basis.push_back(std::move(v));
            if (pcols.size() == d) return d;
        }
    }
    return pcols.size();
}

struct ExactFinckePohst {
    size_t n = 0;
    IntMat M, T, Tinv, M_red, R;
    BigInt D0, Q_lcm, det_M;
    IntVec deltas, mults;
    BigRat det_G;

    ExactFinckePohst(const IntMat& G_num, const BigInt& G_den) {
        if (G_den <= BigInt(0)) throw std::runtime_error("G_den must be positive");
        n = G_num.size();
        if (n < 2) throw std::runtime_error("dim must be >= 2");
        BigInt g = G_den;
        for (size_t i = 0; i < n; ++i) {
            if (G_num[i].size() != n) throw std::runtime_error("G_num not square");
            for (size_t j = 0; j < n; ++j) {
                if (G_num[i][j] != G_num[j][i]) throw std::runtime_error("G_num not symmetric");
                g = BigInt::gcd(g, G_num[i][j]);
            }
        }
        D0 = G_den / g;
        M.assign(n, IntVec(n));
        for (size_t i = 0; i < n; ++i)
            for (size_t j = 0; j < n; ++j)
                M[i][j] = G_num[i][j] / g;

        // Exact BigRat Gram-LLL preconditioning (ZERO floats!)
        exact_lll();

        // Exact Sylvester-Bareiss LDL^T on M_red
        exact_bareiss_ldl();
        det_M = deltas[n];
        if (det_M != bareiss_det(M)) throw std::runtime_error("det(M_red) != det(M)");
        BigInt dpow(1);
        for (size_t i = 0; i < n; ++i) dpow *= D0;
        det_G = BigRat(det_M, dpow);
    }

    void exact_lll() {
        std::vector<std::vector<BigRat>> G(n, std::vector<BigRat>(n));
        T.assign(n, IntVec(n, BigInt(0)));
        for (size_t i = 0; i < n; ++i) {
            T[i][i] = BigInt(1);
            for (size_t j = 0; j < n; ++j) G[i][j] = BigRat(M[i][j]);
        }
        BigRat delta(BigInt(99), BigInt(100));
        BigRat half(BigInt(1), BigInt(2));
        std::vector<std::vector<BigRat>> mu(n, std::vector<BigRat>(n));
        std::vector<BigRat> B(n);

        auto compute_gso = [&]() {
            for (size_t i = 0; i < n; ++i) {
                for (size_t j = 0; j < i; ++j) {
                    BigRat s = G[i][j];
                    for (size_t k = 0; k < j; ++k) s = s - mu[i][k] * mu[j][k] * B[k];
                    if (B[j] <= BigRat(0)) throw std::runtime_error("Gram matrix not PD in LLL");
                    mu[i][j] = s / B[j];
                }
                BigRat s = G[i][i];
                for (size_t k = 0; k < i; ++k) s = s - mu[i][k] * mu[i][k] * B[k];
                if (s <= BigRat(0)) throw std::runtime_error("Gram matrix not PD in LLL");
                B[i] = s;
            }
        };

        compute_gso();
        size_t k = 1;
        int steps = 0;
        while (k < n && steps < 1500) {
            ++steps;
            for (size_t jj = k; jj > 0; --jj) {
                size_t j = jj - 1;
                if (mu[k][j].abs_val() > half) {
                    BigInt q = mu[k][j].nearest_int();
                    if (!q.is_zero()) {
                        for (size_t r = 0; r < n; ++r) T[r][k] -= q * T[r][j];
                        BigRat qr(q);
                        BigRat Gkk = G[k][k] - BigRat(2) * qr * G[k][j] + qr * qr * G[j][j];
                        for (size_t r = 0; r < n; ++r) {
                            if (r != k) {
                                G[r][k] = G[r][k] - qr * G[r][j];
                                G[k][r] = G[r][k];
                            }
                        }
                        G[k][k] = Gkk;
                        compute_gso();
                    }
                }
            }
            if (B[k] < (delta - mu[k][k - 1] * mu[k][k - 1]) * B[k - 1]) {
                for (size_t r = 0; r < n; ++r) std::swap(T[r][k], T[r][k - 1]);
                std::swap(G[k], G[k - 1]);
                for (size_t r = 0; r < n; ++r) std::swap(G[r][k], G[r][k - 1]);
                compute_gso();
                k = (k > 1) ? (k - 1) : 1;
            } else {
                ++k;
            }
        }
        Tinv = invert_unimodular(T);
        M_red = mat_mul(mat_mul(mat_transpose(T), M), T);
    }

    void exact_bareiss_ldl() {
        IntMat A = M_red;
        deltas.clear();
        deltas.push_back(BigInt(1));
        R.assign(n, IntVec(n, BigInt(0)));
        for (size_t i = 0; i < n; ++i) {
            BigInt d_prev = deltas[i];
            BigInt d_cur = A[i][i];
            if (d_cur <= BigInt(0)) throw std::runtime_error("Gram matrix not PD: minor <= 0");
            deltas.push_back(d_cur);
            for (size_t j = i; j < n; ++j) R[i][j] = A[i][j];
            for (size_t r = i + 1; r < n; ++r) {
                for (size_t c = i + 1; c < n; ++c) {
                    BigInt num = d_cur * A[r][c] - A[i][r] * A[i][c];
                    auto [q, rem] = BigInt::divmod(num, d_prev);
                    if (!rem.is_zero()) throw std::runtime_error("Bareiss LDL^T exact division failed");
                    A[r][c] = std::move(q);
                }
            }
        }
        IntVec denoms(n);
        Q_lcm = BigInt(1);
        for (size_t i = 0; i < n; ++i) {
            denoms[i] = deltas[i] * deltas[i + 1];
            Q_lcm = BigInt::lcm(Q_lcm, denoms[i]);
        }
        mults.resize(n);
        BigInt g = Q_lcm;
        for (size_t i = 0; i < n; ++i) {
            mults[i] = Q_lcm / denoms[i];
            g = BigInt::gcd(g, mults[i]);
        }
        if (!g.is_one()) {
            Q_lcm = Q_lcm / g;
            for (size_t i = 0; i < n; ++i) mults[i] = mults[i] / g;
        }
        // Self-check identity on all e_k and e_k + e_l
        for (size_t k = 0; k < n; ++k) {
            BigInt lhs = Q_lcm * M_red[k][k];
            BigInt rhs(0);
            for (size_t i = 0; i <= k; ++i) rhs += mults[i] * R[i][k] * R[i][k];
            if (lhs != rhs) throw std::runtime_error("LDL^T self-check failed on e_k");
        }
        for (size_t k = 0; k < n; ++k) {
            for (size_t l = k + 1; l < n; ++l) {
                BigInt lhs = Q_lcm * (M_red[k][k] + BigInt(2) * M_red[k][l] + M_red[l][l]);
                BigInt rhs(0);
                for (size_t i = 0; i <= l; ++i) {
                    BigInt s = R[i][k] + R[i][l];
                    rhs += mults[i] * s * s;
                }
                if (lhs != rhs) throw std::runtime_error("LDL^T self-check failed on e_k+e_l");
            }
        }
    }

    struct EnumRes {
        std::vector<std::pair<IntVec, BigRat>> interior;
        std::vector<IntVec> boundary;
    };

    EnumRes enumerate_ellipsoid(const std::vector<BigRat>& center, const BigRat& r2_G, bool stop_on_interior) const {
        std::vector<BigRat> c_red(n);
        BigInt L(1);
        for (size_t i = 0; i < n; ++i) {
            BigRat s(0);
            for (size_t j = 0; j < n; ++j) s = s + BigRat(Tinv[i][j]) * center[j];
            c_red[i] = s;
            L = BigInt::lcm(L, s.den);
        }
        IntVec p(n);
        for (size_t i = 0; i < n; ++i) {
            BigRat sc = c_red[i] * BigRat(L);
            if (!sc.den.is_one()) throw std::runtime_error("Internal scaling error in FP");
            p[i] = sc.num;
        }
        BigRat r2_M = r2_G * BigRat(D0);
        BigInt rhs_num = Q_lcm * L * L * r2_M.num;
        auto [B_int, rhs_rem] = BigInt::divmod(rhs_num, r2_M.den);
        bool exact_boundary_possible = rhs_rem.is_zero();

        IntVec steps(n), dp(n);
        for (size_t i = 0; i < n; ++i) {
            steps[i] = deltas[i + 1] * L;
            dp[i] = deltas[i + 1] * p[i];
        }
        BigInt D0_L2 = D0 * L * L;

        EnumRes res;
        IntVec w(n, BigInt(0)), y(n, BigInt(0));
        bool aborted = false;

        auto rec = [&](auto&& self, int i, const BigInt& rem) -> void {
            if (aborted) return;
            BigInt off = -dp[i];
            for (size_t j = static_cast<size_t>(i + 1); j < n; ++j) {
                if (!R[i][j].is_zero() && !y[j].is_zero()) off += R[i][j] * y[j];
            }
            const BigInt& mi = mults[i];
            BigInt h = BigInt::isqrt(rem / mi);
            const BigInt& st = steps[i];
            BigInt z_min = BigInt::ceil_div_pos(-off - h, st);
            BigInt z_max = BigInt::floor_div_pos(-off + h, st);

            if (i == 0) {
                for (BigInt wi = z_min; wi <= z_max; wi += BigInt(1)) {
                    BigInt val = st * wi + off;
                    BigInt e_rem = rem - mi * val * val;
                    if (e_rem.is_neg()) continue;
                    w[0] = wi;
                    y[0] = L * wi - p[0];
                    IntVec z_orig(n, BigInt(0));
                    for (size_t r = 0; r < n; ++r) {
                        BigInt s(0);
                        for (size_t c = 0; c < n; ++c) s += T[r][c] * w[c];
                        z_orig[r] = std::move(s);
                    }
                    if (e_rem.is_zero() && exact_boundary_possible) {
                        res.boundary.push_back(std::move(z_orig));
                    } else {
                        BigInt d2_num = quad_form(M_red, y);
                        res.interior.push_back({std::move(z_orig), BigRat(d2_num, D0_L2)});
                        if (stop_on_interior) { aborted = true; return; }
                    }
                }
            } else {
                for (BigInt wi = z_min; wi <= z_max; wi += BigInt(1)) {
                    BigInt val = st * wi + off;
                    BigInt new_rem = rem - mi * val * val;
                    if (new_rem.is_neg()) continue;
                    w[i] = wi;
                    y[i] = L * wi - p[i];
                    self(self, i - 1, new_rem);
                    if (aborted) return;
                }
            }
        };

        rec(rec, static_cast<int>(n) - 1, B_int);
        return res;
    }

    std::pair<BigRat, size_t> find_exact_shortest_vectors() const {
        BigInt ub_M = M_red[0][0];
        for (size_t i = 1; i < n; ++i) {
            if (M_red[i][i] < ub_M) ub_M = M_red[i][i];
        }
        BigRat ub_G(ub_M, D0);
        std::vector<BigRat> zero_c(n, BigRat(0));
        auto er = enumerate_ellipsoid(zero_c, ub_G, false);

        auto is_zero_vec = [](const IntVec& z) {
            for (const auto& x : z) if (!x.is_zero()) return false;
            return true;
        };

        BigRat best_d2 = ub_G;
        std::vector<IntVec> best_vecs;
        for (const auto& [z, d2] : er.interior) {
            if (is_zero_vec(z)) continue;
            if (d2 < best_d2) {
                best_d2 = d2;
                best_vecs.clear();
                best_vecs.push_back(z);
            } else if (d2 == best_d2) {
                best_vecs.push_back(z);
            }
        }
        if (best_d2 == ub_G) {
            for (const auto& z : er.boundary) {
                if (!is_zero_vec(z)) best_vecs.push_back(z);
            }
        }
        for (const auto& z : best_vecs) {
            if (BigRat(quad_form(M, z), D0) != best_d2) {
                throw std::runtime_error("SVP verification mismatch");
            }
        }
        return {best_d2, best_vecs.size()};
    }
};

std::pair<std::vector<BigRat>, BigRat> exact_circumcenter_polytope(
    const std::vector<IntVec>& verts, const IntMat& M, const BigInt& D0) {
    size_t n = M.size();
    if (verts.size() < n + 1) throw std::runtime_error("Too few vertices for circumsphere");
    const IntVec& v0 = verts[0];
    std::vector<size_t> basis_idx = {0};
    std::vector<IntVec> basis;
    std::vector<size_t> pcols;
    std::vector<BigInt> pvals;

    for (size_t idx = 1; idx < verts.size(); ++idx) {
        IntVec v(n);
        for (size_t c = 0; c < n; ++c) v[c] = verts[idx][c] - v0[c];
        for (size_t bi = 0; bi < basis.size(); ++bi) {
            size_t pc = pcols[bi];
            if (!v[pc].is_zero()) {
                BigInt g = BigInt::gcd(v[pc], pvals[bi]);
                BigInt a = pvals[bi] / g;
                BigInt b = v[pc] / g;
                for (size_t c = 0; c < n; ++c) v[c] = a * v[c] - b * basis[bi][c];
            }
        }
        size_t pc = n;
        for (size_t c = 0; c < n; ++c) if (!v[c].is_zero()) { pc = c; break; }
        if (pc != n) {
            BigInt g(0);
            for (size_t c = pc; c < n; ++c) g = BigInt::gcd(g, v[c]);
            if (!g.is_zero() && !g.is_one()) {
                for (size_t c = pc; c < n; ++c) v[c] = v[c] / g;
            }
            if (v[pc].is_neg()) {
                for (size_t c = pc; c < n; ++c) v[c] = -v[c];
            }
            pcols.push_back(pc);
            pvals.push_back(v[pc]);
            basis.push_back(std::move(v));
            basis_idx.push_back(idx);
            if (basis_idx.size() == n + 1) break;
        }
    }
    if (basis_idx.size() != n + 1) throw std::runtime_error("Sphere points not full-dimensional");

    BigInt q0 = quad_form(M, v0);
    std::vector<std::vector<BigRat>> A(n, std::vector<BigRat>(n));
    std::vector<BigRat> b(n);
    for (size_t k = 0; k < n; ++k) {
        const IntVec& vk = verts[basis_idx[k + 1]];
        IntVec diff(n);
        for (size_t c = 0; c < n; ++c) diff[c] = vk[c] - v0[c];
        for (size_t c = 0; c < n; ++c) {
            BigInt s(0);
            for (size_t r = 0; r < n; ++r) s += diff[r] * M[r][c];
            A[k][c] = BigRat(s);
        }
        b[k] = BigRat(quad_form(M, vk) - q0, BigInt(2));
    }
    auto c_vec = solve_linear_rat(std::move(A), std::move(b));

    auto dist2_to_c = [&](const IntVec& v) -> BigRat {
        std::vector<BigRat> dc(n);
        for (size_t i = 0; i < n; ++i) dc[i] = BigRat(v[i]) - c_vec[i];
        BigRat s(0);
        for (size_t i = 0; i < n; ++i) {
            if (dc[i].is_zero()) continue;
            s = s + dc[i] * dc[i] * BigRat(M[i][i]);
            for (size_t j = i + 1; j < n; ++j) {
                if (!dc[j].is_zero() && !M[i][j].is_zero()) {
                    s = s + BigRat(2) * dc[i] * dc[j] * BigRat(M[i][j]);
                }
            }
        }
        return s / BigRat(D0);
    };

    BigRat r2 = dist2_to_c(v0);
    if (r2 <= BigRat(0)) throw std::runtime_error("Non-positive circumradius squared");
    for (size_t idx = 1; idx < verts.size(); ++idx) {
        if (dist2_to_c(verts[idx]) != r2) {
            throw std::runtime_error("Vertex does not lie on exact circumsphere");
        }
    }
    return {c_vec, r2};
}

// ===========================================================================
// 5. Exact Polar-Polytope Facet-Completeness Verifier (5 Modes)
// ===========================================================================

IntVec parse_int_vec(const JsonVal& jv, size_t n, const std::string& label) {
    const auto& arr = jv.as_arr(label);
    if (arr.size() != n) throw std::runtime_error(label + " wrong length");
    IntVec out(n);
    for (size_t i = 0; i < n; ++i) out[i] = arr[i].as_bigint(label);
    return out;
}

IntMat parse_int_mat(const JsonVal& jv, size_t n, const std::string& label) {
    const auto& rows = jv.as_arr(label);
    if (rows.size() != n) throw std::runtime_error(label + " wrong row count");
    IntMat M(n);
    for (size_t i = 0; i < n; ++i) M[i] = parse_int_vec(rows[i], n, label);
    return M;
}

BitMask apply_perm(const std::vector<size_t>* perm, const BitMask& mask, size_t nv) {
    if (!perm) return mask;
    BitMask out(nv);
    for (size_t idx : mask.to_indices()) out.set((*perm)[idx]);
    return out;
}

using MemoMap = std::map<std::pair<BitMask, size_t>, std::set<BitMask>>;

void verify_auto_complete_masks(
    const std::vector<IntVec>& V,
    const BitMask& V_Q_mask,
    const std::vector<BitMask>& facet_masks,
    size_t q,
    size_t d,
    MemoMap& memo) {
    size_t r = facet_masks.size();
    if (r == 0) throw std::runtime_error("Empty facet set in auto_complete");
    auto key = std::make_pair(V_Q_mask, q);
    std::set<BitMask> fset(facet_masks.begin(), facet_masks.end());
    auto mit = memo.find(key);
    if (mit != memo.end()) {
        if (mit->second != fset) throw std::runtime_error("Memoized face facet-set mismatch");
        return;
    }

    if (q == 1) {
        if (r != 2) throw std::runtime_error("1D face must have exactly 2 endpoints");
        memo[key] = std::move(fset);
        return;
    }

    size_t nv_q = V_Q_mask.popcount();
    if (nv_q == q + 1) {
        if (r != q + 1) throw std::runtime_error("Simplex facet count mismatch");
        memo[key] = std::move(fset);
        return;
    }

    if (q == 2) {
        std::map<size_t, int> deg;
        std::set<std::pair<size_t, size_t>> edges;
        for (const auto& fm : facet_masks) {
            auto idxs = fm.to_indices();
            size_t var_c = d;
            for (size_t c = 0; c < d; ++c) {
                BigInt mn = V[idxs[0]][c], mx = mn;
                for (size_t idx : idxs) {
                    if (V[idx][c] < mn) mn = V[idx][c];
                    if (V[idx][c] > mx) mx = V[idx][c];
                }
                if (mn < mx) { var_c = c; break; }
            }
            if (var_c == d) throw std::runtime_error("Degenerate 1D edge in 2D face");
            size_t u = idxs[0], w = idxs[0];
            for (size_t idx : idxs) {
                if (V[idx][var_c] < V[u][var_c]) u = idx;
                if (V[idx][var_c] > V[w][var_c]) w = idx;
            }
            if (u == w) throw std::runtime_error("Identical edge endpoints in 2D face");
            auto ep = (u < w) ? std::make_pair(u, w) : std::make_pair(w, u);
            if (!edges.insert(ep).second) throw std::runtime_error("Duplicate edge in 2D face");
            deg[u]++;
            deg[w]++;
        }
        if (deg.size() < 3) throw std::runtime_error("2D polygon has < 3 vertices");
        for (const auto& [v, cnt] : deg) {
            if (cnt != 2) throw std::runtime_error("2D polygon closure failed (vertex deg != 2)");
        }
        memo[key] = std::move(fset);
        return;
    }

    bool all_simp = true;
    for (const auto& fm : facet_masks) {
        if (fm.popcount() != q) { all_simp = false; break; }
    }
    if (all_simp) {
        std::map<BitMask, int> rcount;
        for (const auto& fm : facet_masks) {
            for (size_t idx : fm.to_indices()) {
                BitMask sub = fm;
                sub.clear(idx);
                rcount[sub]++;
            }
        }
        for (const auto& [rm, cnt] : rcount) {
            if (cnt != 2) throw std::runtime_error("Simplicial ridge closure failed (count != 2)");
        }
        memo[key] = std::move(fset);
        return;
    }

    for (size_t i = 0; i < r; ++i) {
        const BitMask& fi = facet_masks[i];
        size_t nfi = fi.popcount();
        if (nfi == q) {
            std::set<BitMask> needed, found;
            for (size_t idx : fi.to_indices()) {
                BitMask sub = fi;
                sub.clear(idx);
                needed.insert(std::move(sub));
            }
            for (size_t j = 0; j < r; ++j) {
                if (j == i) continue;
                BitMask inter = fi & facet_masks[j];
                if (needed.count(inter)) found.insert(std::move(inter));
            }
            if (found != needed) throw std::runtime_error("Simplicial facet missing ridges");
            continue;
        }

        std::set<BitMask> cands;
        for (size_t j = 0; j < r; ++j) {
            if (j == i) continue;
            BitMask inter = fi & facet_masks[j];
            if (inter.popcount() >= q - 1) cands.insert(std::move(inter));
        }
        std::vector<BitMask> cvec(cands.begin(), cands.end());
        std::sort(cvec.begin(), cvec.end(), [](const BitMask& a, const BitMask& b) {
            size_t pa = a.popcount(), pb = b.popcount();
            return pa != pb ? pa > pb : a < b;
        });

        std::vector<BitMask> ridges;
        for (const auto& cm : cvec) {
            bool sub = false;
            for (const auto& rm : ridges) {
                if (cm.is_subset_of(rm)) { sub = true; break; }
            }
            if (sub) continue;
            std::vector<IntVec> pts;
            for (size_t idx : cm.to_indices()) pts.push_back(V[idx]);
            if (exact_affine_rank(pts, d) == q - 2) {
                ridges.push_back(cm);
            }
        }
        if (ridges.empty()) throw std::runtime_error("Non-simplicial facet has zero verified ridges");
        verify_auto_complete_masks(V, fi, ridges, q - 1, d, memo);
    }

    memo[key] = std::move(fset);
}

std::pair<std::vector<BitMask>, size_t> verify_face_node(
    const std::vector<IntVec>& V,
    const BitMask& V_Q_mask,
    size_t q,
    size_t d,
    const std::vector<BitMask>& ancestor_masks,
    const std::vector<std::vector<size_t>>& aut_perms,
    const JsonVal& node,
    MemoMap& memo,
    bool is_top_level) {
    std::string mode = node.has("proof_mode") ? node.at("proof_mode").as_str("proof_mode") : "auto_complete";
    const auto& facets_json = node.at("facets").as_arr("facets");
    if (facets_json.empty()) throw std::runtime_error("Empty facets list");

    size_t N_v = V.size();
    auto Q_indices = V_Q_mask.to_indices();
    IntVec sum_V(d, BigInt(0));
    if (is_top_level) {
        for (size_t i = 0; i < N_v; ++i)
            for (size_t c = 0; c < d; ++c) sum_V[c] += V[i][c];
    }

    // Step 1: Verify every facet rep is a distinct genuine (q-1)-face of Q
    std::vector<BitMask> facet_masks;
    facet_masks.reserve(facets_json.size());
    std::set<BitMask> seen_masks;
    for (size_t fi = 0; fi < facets_json.size(); ++fi) {
        const auto& fac = facets_json[fi];
        IntVec a_int = parse_int_vec(fac.at("a_int"), d, "a_int");
        BigInt b_int = fac.at("b_int").as_bigint("b_int");
        BigInt g = gcd_vec(a_int);
        if (g.is_zero()) throw std::runtime_error("Zero facet normal");
        if (is_top_level && !g.is_one()) throw std::runtime_error("Top-level facet normal not primitive");

        BitMask tight(N_v);
        size_t strict_below = 0;
        for (size_t idx : Q_indices) {
            BigInt dot(0);
            for (size_t c = 0; c < d; ++c) dot += a_int[c] * V[idx][c];
            if (dot > b_int) throw std::runtime_error("Facet violates supporting inequality a.v <= b");
            if (dot == b_int) tight.set(idx);
            else ++strict_below;
        }
        if (strict_below == 0 || tight.empty()) throw std::runtime_error("Facet is not a proper face of Q");

        if (is_top_level) {
            BigInt dot_sum(0);
            for (size_t c = 0; c < d; ++c) dot_sum += a_int[c] * sum_V[c];
            if (BigInt(static_cast<int64_t>(N_v)) * b_int - dot_sum <= BigInt(0)) {
                throw std::runtime_error("Top-level facet fails polar interior-point check");
            }
        }
        if (!seen_masks.insert(tight).second) throw std::runtime_error("Duplicate facet tight-set");

        std::vector<IntVec> f_pts;
        for (size_t idx : tight.to_indices()) f_pts.push_back(V[idx]);
        if (exact_affine_rank(f_pts, d) != q - 1) {
            throw std::runtime_error("Facet affine dim != q - 1");
        }
        facet_masks.push_back(std::move(tight));
    }

    size_t r = facet_masks.size();
    size_t nodes_checked = 1;

    auto check_sym = [&](int64_t sym_id) -> const std::vector<size_t>* {
        if (sym_id == -1) return nullptr;
        if (sym_id < 0 || static_cast<size_t>(sym_id) >= aut_perms.size()) {
            throw std::runtime_error("sym_id out of range");
        }
        const auto* perm = &aut_perms[static_cast<size_t>(sym_id)];
        for (const auto& am : ancestor_masks) {
            if (apply_perm(perm, am, N_v) != am) {
                throw std::runtime_error("Symmetry does not stabilize ancestor face");
            }
        }
        return perm;
    };

    if (mode == "dim1") {
        if (q != 1) throw std::runtime_error("dim1 mode requires q == 1");
        size_t var_c = d;
        for (size_t c = 0; c < d; ++c) {
            BigInt mn = V[Q_indices[0]][c], mx = mn;
            for (size_t idx : Q_indices) {
                if (V[idx][c] < mn) mn = V[idx][c];
                if (V[idx][c] > mx) mx = V[idx][c];
            }
            if (mn < mx) { var_c = c; break; }
        }
        if (var_c == d) throw std::runtime_error("Degenerate 1D face");
        size_t i_min = Q_indices[0], i_max = Q_indices[0];
        for (size_t idx : Q_indices) {
            if (V[idx][var_c] < V[i_min][var_c]) i_min = idx;
            if (V[idx][var_c] > V[i_max][var_c]) i_max = idx;
        }
        BitMask m_min(N_v), m_max(N_v);
        m_min.set(i_min);
        m_max.set(i_max);
        std::set<BitMask> targets = {m_min, m_max};
        if (node.has("endpoint_witnesses")) {
            std::set<BitMask> covered;
            for (const auto& w : node.at("endpoint_witnesses").as_arr("endpoint_witnesses")) {
                int64_t rep = w.at("rep").as_i64("rep");
                int64_t sym = w.has("sym") ? w.at("sym").as_i64("sym") : -1;
                if (rep < 0 || static_cast<size_t>(rep) >= r) throw std::runtime_error("dim1 rep out of range");
                const auto* perm = check_sym(sym);
                covered.insert(apply_perm(perm, facet_masks[static_cast<size_t>(rep)], N_v));
            }
            for (const auto& t : targets) {
                if (!covered.count(t)) throw std::runtime_error("dim1 endpoint_witnesses incomplete");
            }
        } else {
            if (seen_masks != targets) throw std::runtime_error("dim1 facets do not match endpoints");
        }
    } else if (mode == "simplex") {
        if (Q_indices.size() != q + 1) throw std::runtime_error("simplex mode requires |V_Q| == q + 1");
        std::set<BitMask> targets;
        for (size_t idx : Q_indices) {
            BitMask m = V_Q_mask;
            m.clear(idx);
            targets.insert(std::move(m));
        }
        if (node.has("simplex_witnesses")) {
            std::set<BitMask> covered;
            for (const auto& w : node.at("simplex_witnesses").as_arr("simplex_witnesses")) {
                int64_t rep = w.at("rep").as_i64("rep");
                int64_t sym = w.has("sym") ? w.at("sym").as_i64("sym") : -1;
                if (rep < 0 || static_cast<size_t>(rep) >= r) throw std::runtime_error("simplex rep out of range");
                const auto* perm = check_sym(sym);
                covered.insert(apply_perm(perm, facet_masks[static_cast<size_t>(rep)], N_v));
            }
            for (const auto& t : targets) {
                if (!covered.count(t)) throw std::runtime_error("simplex_witnesses incomplete");
            }
        } else {
            if (r != q + 1 || seen_masks != targets) throw std::runtime_error("simplex facets incomplete");
        }
    } else if (mode == "pyramid") {
        if (q < 2) throw std::runtime_error("pyramid mode requires q >= 2");
        int64_t apex_i64 = node.at("apex").as_i64("apex");
        if (apex_i64 < 0 || static_cast<size_t>(apex_i64) >= N_v || !V_Q_mask.test(static_cast<size_t>(apex_i64))) {
            throw std::runtime_error("Invalid pyramid apex");
        }
        size_t apex = static_cast<size_t>(apex_i64);
        BitMask V_base_mask = V_Q_mask;
        V_base_mask.clear(apex);
        std::vector<IntVec> base_pts;
        for (size_t idx : V_base_mask.to_indices()) base_pts.push_back(V[idx]);
        if (exact_affine_rank(base_pts, d) != q - 1) throw std::runtime_error("Pyramid base dim != q - 1");

        const auto& bw = node.at("base_witness");
        int64_t brep = bw.at("rep").as_i64("base_witness.rep");
        int64_t bsym = bw.has("sym") ? bw.at("sym").as_i64("base_witness.sym") : -1;
        if (brep < 0 || static_cast<size_t>(brep) >= r) throw std::runtime_error("base_witness rep out of range");
        const auto* bperm = check_sym(bsym);
        if (apply_perm(bperm, facet_masks[static_cast<size_t>(brep)], N_v) != V_base_mask) {
            throw std::runtime_error("base_witness does not match V_base");
        }

        auto child_anc = ancestor_masks;
        child_anc.push_back(V_base_mask);
        auto [base_fmasks, sub_n] = verify_face_node(
            V, V_base_mask, q - 1, d, child_anc, aut_perms, node.at("base_proof"), memo, false);
        nodes_checked += sub_n;

        const auto& pwits = node.at("pyr_witnesses").as_arr("pyr_witnesses");
        if (pwits.size() != base_fmasks.size()) throw std::runtime_error("pyr_witnesses count mismatch");
        for (size_t mi = 0; mi < pwits.size(); ++mi) {
            int64_t prep = pwits[mi].at("rep").as_i64("pyr_witness.rep");
            int64_t psym = pwits[mi].has("sym") ? pwits[mi].at("sym").as_i64("pyr_witness.sym") : -1;
            if (prep < 0 || static_cast<size_t>(prep) >= r) throw std::runtime_error("pyr_witness rep out of range");
            const auto* pperm = check_sym(psym);
            BitMask exp_mask = base_fmasks[mi];
            exp_mask.set(apex);
            if (apply_perm(pperm, facet_masks[static_cast<size_t>(prep)], N_v) != exp_mask) {
                throw std::runtime_error("pyr_witness does not match R_m U {apex}");
            }
        }
    } else if (mode == "auto_complete") {
        verify_auto_complete_masks(V, V_Q_mask, facet_masks, q, d, memo);
    } else if (mode == "polar_dd") {
        // Exact Incremental Beneath-Beyond / Polar Double Description (BigInt, ZERO floats, ZERO recursion!)
        const auto& dd_arr = node.at("dd_order").as_arr("dd_order");
        if (dd_arr.size() != Q_indices.size()) throw std::runtime_error("polar_dd dd_order length mismatch");
        std::vector<size_t> dd_order;
        dd_order.reserve(dd_arr.size());
        BitMask seen_dd(N_v);
        for (const auto& jv : dd_arr) {
            int64_t idx_i64 = jv.as_i64("dd_order");
            if (idx_i64 < 0 || static_cast<size_t>(idx_i64) >= N_v) throw std::runtime_error("polar_dd index out of range");
            size_t idx = static_cast<size_t>(idx_i64);
            if (!V_Q_mask.test(idx) || seen_dd.test(idx)) throw std::runtime_error("polar_dd dd_order not permutation of V_Q");
            seen_dd.set(idx);
            dd_order.push_back(idx);
        }
        std::vector<size_t> basis_idx(dd_order.begin(), dd_order.begin() + static_cast<std::ptrdiff_t>(q + 1));
        std::vector<IntVec> bpts;
        bpts.reserve(q + 1);
        for (size_t idx : basis_idx) bpts.push_back(V[idx]);
        if (exact_affine_rank(bpts, d) != q) throw std::runtime_error("polar_dd initial q+1 vertices not affinely independent");

        struct DDFacet {
            IntVec a;
            BigInt b;
            BitMask m;
        };

        auto solve_init_facet = [&](size_t omit_pos) -> DDFacet {
            std::vector<size_t> f_idx;
            f_idx.reserve(q);
            for (size_t k = 0; k <= q; ++k) if (k != omit_pos) f_idx.push_back(basis_idx[k]);
            size_t w_idx = basis_idx[omit_pos];
            const IntVec& u0 = V[f_idx[0]];

            std::vector<std::vector<BigRat>> mat(q, std::vector<BigRat>(d + 1));
            for (size_t r_i = 0; r_i < q - 1; ++r_i) {
                const IntVec& v = V[f_idx[r_i + 1]];
                for (size_t c = 0; c < d; ++c) mat[r_i][c] = BigRat(v[c] - u0[c]);
                mat[r_i][d] = BigRat(0);
            }
            for (size_t c = 0; c < d; ++c) mat[q - 1][c] = BigRat(V[w_idx][c] - u0[c]);
            mat[q - 1][d] = BigRat(-1);

            std::vector<size_t> pcols;
            size_t rr = 0;
            for (size_t col = 0; col < d && rr < q; ++col) {
                size_t piv = q;
                for (size_t r2 = rr; r2 < q; ++r2) if (!mat[r2][col].is_zero()) { piv = r2; break; }
                if (piv == q) continue;
                if (piv != rr) std::swap(mat[rr], mat[piv]);
                BigRat pv = mat[rr][col];
                for (size_t c = col; c <= d; ++c) mat[rr][c] = mat[rr][c] / pv;
                for (size_t r2 = 0; r2 < q; ++r2) {
                    if (r2 != rr && !mat[r2][col].is_zero()) {
                        BigRat fac = mat[r2][col];
                        for (size_t c = col; c <= d; ++c) mat[r2][c] = mat[r2][c] - fac * mat[rr][c];
                    }
                }
                pcols.push_back(col);
                ++rr;
            }
            if (pcols.size() != q) throw std::runtime_error("polar_dd initial simplex singular");
            std::vector<BigRat> aq(d);
            for (size_t r_i = 0; r_i < q; ++r_i) aq[pcols[r_i]] = mat[r_i][d];
            BigInt cd(1);
            for (size_t c = 0; c < d; ++c) cd = BigInt::lcm(cd, aq[c].den);
            IntVec a_v(d);
            for (size_t c = 0; c < d; ++c) a_v[c] = aq[c].num * (cd / aq[c].den);
            BigInt g_v = gcd_vec(a_v);
            if (g_v.is_zero()) throw std::runtime_error("polar_dd zero initial normal");
            for (size_t c = 0; c < d; ++c) a_v[c] = a_v[c] / g_v;
            BigInt b_v(0);
            for (size_t c = 0; c < d; ++c) b_v += a_v[c] * u0[c];
            BigInt dotw(0);
            for (size_t c = 0; c < d; ++c) dotw += a_v[c] * V[w_idx][c];
            if (dotw >= b_v) throw std::runtime_error("polar_dd initial facet orientation error");
            BitMask mv(N_v);
            for (size_t idx : f_idx) mv.set(idx);
            return {std::move(a_v), std::move(b_v), std::move(mv)};
        };

        std::vector<DDFacet> cur_facs;
        cur_facs.reserve(q + 1);
        for (size_t k = 0; k <= q; ++k) cur_facs.push_back(solve_init_facet(k));

        for (size_t step = q + 1; step < dd_order.size(); ++step) {
            size_t vi = dd_order[step];
            const IntVec& v_pt = V[vi];
            std::vector<BigInt> vals(cur_facs.size());
            std::vector<size_t> pos_idx, neg_idx, zero_idx;
            for (size_t fi_i = 0; fi_i < cur_facs.size(); ++fi_i) {
                BigInt s = -cur_facs[fi_i].b;
                for (size_t c = 0; c < d; ++c) s += cur_facs[fi_i].a[c] * v_pt[c];
                vals[fi_i] = s;
                if (s > BigInt(0)) pos_idx.push_back(fi_i);
                else if (s < BigInt(0)) neg_idx.push_back(fi_i);
                else zero_idx.push_back(fi_i);
            }
            if (pos_idx.empty()) {
                for (size_t fi_i : zero_idx) cur_facs[fi_i].m.set(vi);
                continue;
            }
            size_t nf_cur = cur_facs.size();
            size_t nwords = (nf_cur + 63) / 64;
            std::vector<std::vector<uint64_t>> inc_facets(N_v);
            for (size_t idx : Q_indices) inc_facets[idx].assign(nwords, 0ULL);
            for (size_t ki = 0; ki < nf_cur; ++ki) {
                size_t wi = ki >> 6;
                uint64_t kb = 1ULL << (ki & 63);
                for (size_t u : cur_facs[ki].m.to_indices()) {
                    inc_facets[u][wi] |= kb;
                }
            }
            std::vector<DDFacet> next_facs;
            next_facs.reserve(neg_idx.size() + zero_idx.size() + pos_idx.size() * 2);
            for (size_t fi_i : neg_idx) next_facs.push_back(cur_facs[fi_i]);
            for (size_t fi_i : zero_idx) {
                DDFacet f = cur_facs[fi_i];
                f.m.set(vi);
                next_facs.push_back(std::move(f));
            }
            for (size_t ip : pos_idx) {
                const BitMask& mp = cur_facs[ip].m;
                const BigInt& sp = vals[ip];
                size_t w_ip = ip >> 6;
                uint64_t b_ip = 1ULL << (ip & 63);
                for (size_t in_i : neg_idx) {
                    BitMask Rm = mp & cur_facs[in_i].m;
                    if (Rm.popcount() < q - 1) continue;
                    auto rm_idx = Rm.to_indices();
                    size_t w_in = in_i >> 6;
                    uint64_t b_in = 1ULL << (in_i & 63);
                    bool adj_ok = true;
                    for (size_t wi = 0; wi < nwords; ++wi) {
                        uint64_t mask = ~0ULL;
                        for (size_t u : rm_idx) {
                            mask &= inc_facets[u][wi];
                            if (mask == 0ULL) break;
                        }
                        if (wi == w_ip) mask &= ~b_ip;
                        if (wi == w_in) mask &= ~b_in;
                        if (mask != 0ULL) { adj_ok = false; break; }
                    }
                    if (!adj_ok) continue;
                    BigInt sn = -vals[in_i];
                    BigInt g_s = BigInt::gcd(sp, sn);
                    BigInt cp = sn / g_s;
                    BigInt cn = sp / g_s;
                    IntVec a_new(d);
                    for (size_t c = 0; c < d; ++c) a_new[c] = cp * cur_facs[ip].a[c] + cn * cur_facs[in_i].a[c];
                    BigInt b_new = cp * cur_facs[ip].b + cn * cur_facs[in_i].b;
                    BigInt g_a = gcd_vec(a_new);
                    if (g_a.is_zero()) throw std::runtime_error("polar_dd zero new normal");
                    auto [bq, br] = BigInt::divmod(b_new, g_a);
                    if (!br.is_zero()) throw std::runtime_error("polar_dd non-exact rhs division");
                    for (size_t c = 0; c < d; ++c) a_new[c] = a_new[c] / g_a;
                    Rm.set(vi);
                    next_facs.push_back({std::move(a_new), std::move(bq), std::move(Rm)});
                }
            }
            cur_facs = std::move(next_facs);
        }

        std::set<BitMask> dd_masks;
        for (const auto& f : cur_facs) {
            BitMask tm(N_v);
            for (size_t idx : Q_indices) {
                BigInt dot(0);
                for (size_t c = 0; c < d; ++c) dot += f.a[c] * V[idx][c];
                if (dot > f.b) throw std::runtime_error("polar_dd final facet violates support");
                if (dot == f.b) tm.set(idx);
            }
            dd_masks.insert(std::move(tm));
        }

        if (node.has("dd_witnesses")) {
            std::set<BitMask> covered;
            for (const auto& w : node.at("dd_witnesses").as_arr("dd_witnesses")) {
                int64_t rep = w.at("rep").as_i64("dd_witness.rep");
                int64_t sym = w.has("sym") ? w.at("sym").as_i64("dd_witness.sym") : -1;
                if (rep < 0 || static_cast<size_t>(rep) >= r) throw std::runtime_error("polar_dd dd_witness rep out of range");
                const auto* perm = check_sym(sym);
                covered.insert(apply_perm(perm, facet_masks[static_cast<size_t>(rep)], N_v));
            }
            for (const auto& dm : dd_masks) {
                if (!covered.count(dm)) throw std::runtime_error("polar_dd dd_witnesses incomplete");
            }
        } else {
            if (seen_masks != dd_masks) throw std::runtime_error("polar_dd facet set mismatch");
        }
    } else if (mode == "equivariant") {
        if (q < 2) throw std::runtime_error("equivariant mode requires q >= 2");
        for (size_t fi = 0; fi < r; ++fi) {
            const auto& fac = facets_json[fi];
            const BitMask& fi_mask = facet_masks[fi];
            if (fac.has("ridge_proof")) {
                const auto& rp = fac.at("ridge_proof");
                auto child_anc = ancestor_masks;
                child_anc.push_back(fi_mask);
                auto [ridge_masks, sub_n] = verify_face_node(
                    V, fi_mask, q - 1, d, child_anc, aut_perms, rp, memo, false);
                nodes_checked += sub_n;
                const auto& rfacs = rp.at("facets").as_arr("ridge_proof.facets");
                for (size_t ri = 0; ri < ridge_masks.size(); ++ri) {
                    int64_t adj_j = rfacs[ri].at("adj_facet_rep").as_i64("adj_facet_rep");
                    int64_t adj_g = rfacs[ri].has("adj_sym_id") ? rfacs[ri].at("adj_sym_id").as_i64("adj_sym_id") : -1;
                    if (adj_j < 0 || static_cast<size_t>(adj_j) >= r) {
                        throw std::runtime_error("adj_facet_rep out of range");
                    }
                    const auto* perm = check_sym(adj_g);
                    BitMask img = apply_perm(perm, facet_masks[static_cast<size_t>(adj_j)], N_v);
                    if (img == fi_mask) throw std::runtime_error("equivariant adj witness maps facet to itself");
                    if ((fi_mask & img) != ridge_masks[ri]) {
                        throw std::runtime_error("equivariant adj witness intersection mismatch");
                    }
                }
            } else if (fac.has("simplex_adj_witnesses")) {
                if (fi_mask.popcount() != q) {
                    throw std::runtime_error("simplex_adj_witnesses on non-simplicial facet");
                }
                std::set<BitMask> needed, covered;
                for (size_t idx : fi_mask.to_indices()) {
                    BitMask sub = fi_mask;
                    sub.clear(idx);
                    needed.insert(std::move(sub));
                }
                for (const auto& sw : fac.at("simplex_adj_witnesses").as_arr("simplex_adj_witnesses")) {
                    int64_t adj_j = sw.at("adj_facet_rep").as_i64("adj_facet_rep");
                    int64_t adj_g = sw.has("adj_sym_id") ? sw.at("adj_sym_id").as_i64("adj_sym_id") : -1;
                    if (adj_j < 0 || static_cast<size_t>(adj_j) >= r) {
                        throw std::runtime_error("simplex_adj_witnesses adj_facet_rep out of range");
                    }
                    const auto* perm = check_sym(adj_g);
                    BitMask img = apply_perm(perm, facet_masks[static_cast<size_t>(adj_j)], N_v);
                    if (img == fi_mask) throw std::runtime_error("simplex_adj_witnesses maps facet to itself");
                    BitMask inter = fi_mask & img;
                    if (needed.count(inter)) covered.insert(std::move(inter));
                }
                if (covered != needed) throw std::runtime_error("simplex_adj_witnesses incomplete");
            } else {
                throw std::runtime_error("equivariant facet missing ridge_proof and simplex_adj_witnesses");
            }
        }
    } else {
        throw std::runtime_error("Unknown proof_mode: " + mode);
    }

    return {facet_masks, nodes_checked};
}

// ===========================================================================
// 6. Exact 50-Digit Fixed-Point BigInt Decimal Formatting (ZERO floats!)
// ===========================================================================

BigInt pow10_big(size_t exp) {
    std::string s(exp + 1, '0');
    s[0] = '1';
    return BigInt::from_string(s);
}

std::string format_scaled_15(const BigInt& val_scaled, size_t scale_digits) {
    // Round val_scaled / 10^(scale_digits - 15) to nearest integer (half-even / half-up)
    if (scale_digits < 15) throw std::runtime_error("scale_digits < 15");
    BigInt div = pow10_big(scale_digits - 15);
    auto [q, r] = BigInt::divmod(val_scaled, div);
    BigInt two_r = r * BigInt(2);
    if (two_r > div || (two_r == div && !(q % BigInt(2)).is_zero())) {
        q += BigInt(1);
    }
    std::string s = q.to_string();
    if (s.size() <= 15) s = std::string(16 - s.size(), '0') + s;
    return s.substr(0, s.size() - 15) + "." + s.substr(s.size() - 15);
}

std::pair<std::string, std::string> compute_exact_metrics_str(
    size_t n, const BigRat& det_G, const BigRat& r2, const BigRat& l1) {
    // pi * 10^50
    const BigInt PI_50 = BigInt::from_string("314159265358979323846264338327950288419716939937510");
    const BigInt TEN_50 = pow10_big(50);

    // Compute exact rational V_n_coeff * (pi)^p where:
    //   even n = 2m:  Theta = (pi^m / m!) * (r2^m) / sqrt(det_G)
    //   odd  n = 2k+1: Theta = (pi^k * 2^(k+1) / n!!) * (r2^k) * sqrt(r2 / det_G)
    // Put everything inside a single BigRat rad = A^2 * B -> sqrt(rad) scaled by 10^40!
    // Specifically, represent pi ~ PI_50 / TEN_50 (accurate to 10^-50, far beyond 15 decimals!).
    BigRat pi_rat(PI_50, TEN_50);
    BigRat pre(1);
    BigRat inside_sqrt(1);
    if (n % 2 == 0) {
        size_t m = n / 2;
        BigInt mfact(1);
        for (size_t i = 2; i <= m; ++i) mfact *= BigInt(static_cast<int64_t>(i));
        for (size_t i = 0; i < m; ++i) pre = pre * pi_rat * r2;
        pre = pre / BigRat(mfact);
        inside_sqrt = BigRat(1) / det_G;
    } else {
        size_t k = (n - 1) / 2;
        BigInt dblf(1);
        for (size_t i = 1; i <= n; i += 2) dblf *= BigInt(static_cast<int64_t>(i));
        BigInt pow2(1);
        for (size_t i = 0; i < k + 1; ++i) pow2 *= BigInt(2);
        for (size_t i = 0; i < k; ++i) pre = pre * pi_rat * r2;
        pre = pre * BigRat(pow2, dblf);
        inside_sqrt = r2 / det_G;
    }
    BigRat theta_sq = pre * pre * inside_sqrt;
    // Scale by 10^70 => isqrt(theta_sq * 10^70) gives Theta * 10^35!
    const size_t SC = 35;
    BigInt ten_2sc = pow10_big(2 * SC);
    BigInt th_scaled = BigInt::isqrt((theta_sq.num * ten_2sc) / theta_sq.den);
    std::string theta_s = format_scaled_15(th_scaled, SC);

    BigRat gamma2 = BigRat(4) * r2 / l1;
    BigInt ga_scaled = BigInt::isqrt((gamma2.num * ten_2sc) / gamma2.den);
    std::string gamma_s = format_scaled_15(ga_scaled, SC);
    return {theta_s, gamma_s};
}

// ===========================================================================
// 7. Top-Level Polar-Orbit Certificate Verifier
// ===========================================================================

void generate_combinations(
    const std::vector<IntVec>& s_eq,
    size_t start,
    size_t need,
    const IntVec& cur_sum,
    std::set<IntVec>& out) {
    if (need == 0) {
        out.insert(cur_sum);
        return;
    }
    size_t n = cur_sum.size();
    for (size_t i = start; i + need <= s_eq.size(); ++i) {
        IntVec nxt = cur_sum;
        for (size_t c = 0; c < n; ++c) nxt[c] += s_eq[i][c];
        generate_combinations(s_eq, i + 1, need - 1, nxt, out);
    }
}

struct VerifyReport {
    std::string cert_file;
    std::string ctype;
    size_t dim = 0;
    size_t k_fold = 1;
    std::string det_G_exact;
    size_t num_orbits = 0;
    size_t total_facet_reps = 0;
    size_t total_proof_nodes = 0;
    size_t total_aut_P = 0;
    size_t distinct_auts = 0;
    std::string R_cov2_exact;
    std::string lambda1_2_exact;
    size_t kissing = 0;
    std::string gamma2_exact;
    std::string theta_str;
    std::string gamma_str;
    int64_t elapsed_ms = 0;
};

VerifyReport verify_polar_cert(const std::string& path) {
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream ifs(path);
    if (!ifs) throw std::runtime_error("Cannot open file: " + path);
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string content = ss.str();

    JsonParser parser(content);
    JsonVal cert = parser.parse_val();

    std::string ctype = cert.at("certificate_type").as_str("certificate_type");
    if (ctype != "delaunay_polar_orbit" && ctype != "kfold_polar_orbit") {
        throw std::runtime_error("Unsupported certificate_type: " + ctype);
    }
    bool is_kfold = (ctype == "kfold_polar_orbit");
    int64_t n_i64 = cert.at("dim").as_i64("dim");
    if (n_i64 < 2) throw std::runtime_error("Invalid dim");
    size_t n = static_cast<size_t>(n_i64);

    size_t k_fold = 1;
    if (is_kfold) {
        int64_t k_i64 = cert.at("k").as_i64("k");
        if (k_i64 < 1) throw std::runtime_error("Invalid k");
        k_fold = static_cast<size_t>(k_i64);
    }

    IntMat G_num = parse_int_mat(cert.at("G_num"), n, "G_num");
    BigInt G_den = cert.at("G_den").as_bigint("G_den");
    ExactFinckePohst fp(G_num, G_den);
    const IntMat& M = fp.M;
    const BigInt& D0 = fp.D0;

    const JsonVal* orbits_jv = nullptr;
    if (cert.has("orbits")) orbits_jv = &cert.at("orbits");
    else if (cert.has("polytope_orbits")) orbits_jv = &cert.at("polytope_orbits");
    else if (cert.has("cell_orbits")) orbits_jv = &cert.at("cell_orbits");
    else throw std::runtime_error("Missing orbits array");

    const auto& orbits = orbits_jv->as_arr("orbits");
    if (orbits.empty()) throw std::runtime_error("Empty orbits array");
    size_t num_orbits = orbits.size();

    std::set<IntMat> verified_aut;
    auto check_aut = [&](const IntMat& U) {
        if (verified_aut.count(U)) return;
        if (!bareiss_det(U).abs_val().is_one()) throw std::runtime_error("witness_U not unimodular");
        if (mat_mul(mat_mul(mat_transpose(U), M), U) != M) {
            throw std::runtime_error("witness_U does not preserve Gram matrix");
        }
        verified_aut.insert(U);
    };

    std::vector<std::vector<IntVec>> orb_V(num_orbits);
    std::vector<std::set<IntVec>> orb_Vset(num_orbits);
    std::vector<std::vector<IntVec>> orb_Sin(num_orbits);
    std::vector<std::vector<IntVec>> orb_Seq(num_orbits);
    std::vector<BigRat> orb_r2(num_orbits);
    std::vector<std::vector<BitMask>> orb_fmasks(num_orbits);
    size_t total_proof_nodes = 0;
    size_t total_aut_P = 0;

    for (size_t oid = 0; oid < num_orbits; ++oid) {
        const auto& orb = orbits[oid];
        if (orb.has("orbit_id") && static_cast<size_t>(orb.at("orbit_id").as_i64("orbit_id")) != oid) {
            throw std::runtime_error("Orbit ID mismatch");
        }
        std::vector<IntVec> V;
        std::set<IntVec> vset;
        std::vector<IntVec> s_in_exact, s_eq_exact;
        BigRat r2;

        if (!is_kfold) {
            const auto& v_arr = orb.at("vertices_z").as_arr("vertices_z");
            V.reserve(v_arr.size());
            for (const auto& jv : v_arr) {
                IntVec v = parse_int_vec(jv, n, "vertex");
                if (!vset.insert(v).second) throw std::runtime_error("Duplicate vertex in orbit");
                V.push_back(std::move(v));
            }
            auto [c_vec, r2_val] = exact_circumcenter_polytope(V, M, D0);
            r2 = r2_val;
            auto er = fp.enumerate_ellipsoid(c_vec, r2, true);
            if (!er.interior.empty()) throw std::runtime_error("Empty-sphere VIOLATION: interior lattice point");
            std::set<IntVec> bset(er.boundary.begin(), er.boundary.end());
            if (bset != vset) throw std::runtime_error("Vertex set != exact sphere boundary");
            s_eq_exact.assign(vset.begin(), vset.end());
        } else {
            std::set<IntVec> sin_cert, seq_cert;
            if (orb.has("S_in_z")) {
                for (const auto& jv : orb.at("S_in_z").as_arr("S_in_z")) {
                    sin_cert.insert(parse_int_vec(jv, n, "S_in_z"));
                }
            }
            std::vector<IntVec> seq_vec;
            for (const auto& jv : orb.at("S_eq_z").as_arr("S_eq_z")) {
                IntVec z = parse_int_vec(jv, n, "S_eq_z");
                seq_cert.insert(z);
                seq_vec.push_back(std::move(z));
            }
            auto [c_vec, r2_val] = exact_circumcenter_polytope(seq_vec, M, D0);
            r2 = r2_val;
            auto er = fp.enumerate_ellipsoid(c_vec, r2, false);
            std::set<IntVec> sin_ex, seq_ex;
            for (const auto& [z, _d2] : er.interior) sin_ex.insert(z);
            for (const auto& z : er.boundary) seq_ex.insert(z);
            if (sin_ex.size() > k_fold - 1) throw std::runtime_error("Order-k violation: |S_in| > k-1");
            if (sin_ex.size() + seq_ex.size() < k_fold + 1) throw std::runtime_error("Order-k violation: |S_in|+|S_eq| < k+1");
            if (sin_ex != sin_cert) throw std::runtime_error("Order-k S_in mismatch");
            if (seq_ex != seq_cert) throw std::runtime_error("Order-k S_eq mismatch");
            s_in_exact.assign(sin_ex.begin(), sin_ex.end());
            s_eq_exact.assign(seq_ex.begin(), seq_ex.end());

            IntVec base_sum(n, BigInt(0));
            for (const auto& z : s_in_exact)
                for (size_t c = 0; c < n; ++c) base_sum[c] += z[c];
            size_t need = k_fold - s_in_exact.size();
            generate_combinations(s_eq_exact, 0, need, base_sum, vset);
            V.assign(vset.begin(), vset.end()); // canonical lexicographic order!
            if (exact_affine_rank(V, n) != n) throw std::runtime_error("Order-k cell not full-dimensional");
        }

        // Verify aut_P symmetries
        std::map<IntVec, size_t> v_to_idx;
        for (size_t i = 0; i < V.size(); ++i) v_to_idx[V[i]] = i;
        std::set<IntVec> sin_set(s_in_exact.begin(), s_in_exact.end());
        std::set<IntVec> seq_set(s_eq_exact.begin(), s_eq_exact.end());

        std::vector<std::vector<size_t>> aut_perms;
        if (orb.has("aut_P")) {
            const auto& ap = orb.at("aut_P").as_arr("aut_P");
            BigInt t_scale(static_cast<int64_t>(is_kfold ? k_fold : 1));
            for (const auto& sym : ap) {
                IntMat U = parse_int_mat(sym.at("U"), n, "aut_P.U");
                IntVec t = parse_int_vec(sym.at("t"), n, "aut_P.t");
                check_aut(U);
                if (is_kfold) {
                    std::set<IntVec> img_in, img_eq;
                    for (const auto& z : s_in_exact) {
                        IntVec uz(n, BigInt(0));
                        for (size_t r = 0; r < n; ++r) {
                            BigInt s = t[r];
                            for (size_t c = 0; c < n; ++c) s += U[r][c] * z[c];
                            uz[r] = std::move(s);
                        }
                        img_in.insert(std::move(uz));
                    }
                    for (const auto& z : s_eq_exact) {
                        IntVec uz(n, BigInt(0));
                        for (size_t r = 0; r < n; ++r) {
                            BigInt s = t[r];
                            for (size_t c = 0; c < n; ++c) s += U[r][c] * z[c];
                            uz[r] = std::move(s);
                        }
                        img_eq.insert(std::move(uz));
                    }
                    if (img_in != sin_set || img_eq != seq_set) {
                        throw std::runtime_error("aut_P symmetry does not preserve (S_in, S_eq)");
                    }
                }
                std::vector<size_t> perm(V.size());
                std::vector<bool> seen_dst(V.size(), false);
                for (size_t vi = 0; vi < V.size(); ++vi) {
                    IntVec img(n);
                    for (size_t r = 0; r < n; ++r) {
                        BigInt s = t_scale * t[r];
                        for (size_t c = 0; c < n; ++c) s += U[r][c] * V[vi][c];
                        img[r] = std::move(s);
                    }
                    auto it = v_to_idx.find(img);
                    if (it == v_to_idx.end() || seen_dst[it->second]) {
                        throw std::runtime_error("aut_P symmetry does not permute V bijectively");
                    }
                    seen_dst[it->second] = true;
                    perm[vi] = it->second;
                }
                aut_perms.push_back(std::move(perm));
                ++total_aut_P;
            }
        }

        BitMask full_mask(V.size());
        for (size_t i = 0; i < V.size(); ++i) full_mask.set(i);
        MemoMap memo;
        auto [fmasks, pnodes] = verify_face_node(
            V, full_mask, n, n, {full_mask}, aut_perms, orb, memo, true);
        total_proof_nodes += pnodes;

        orb_V[oid] = std::move(V);
        orb_Vset[oid] = std::move(vset);
        orb_Sin[oid] = std::move(s_in_exact);
        orb_Seq[oid] = std::move(s_eq_exact);
        orb_r2[oid] = r2;
        orb_fmasks[oid] = std::move(fmasks);
    }

    // Pass 2: Facet-to-facet lattice tiling closure
    std::vector<std::set<size_t>> adj(num_orbits);
    size_t tot_facet_reps = 0;
    BigInt t_scale(static_cast<int64_t>(is_kfold ? k_fold : 1));

    for (size_t oid = 0; oid < num_orbits; ++oid) {
        const auto& orb = orbits[oid];
        const auto& V = orb_V[oid];
        const auto& vset = orb_Vset[oid];
        const auto& fmasks = orb_fmasks[oid];
        const auto& facets_json = orb.at("facets").as_arr("facets");
        std::set<IntVec> s_in_cur(orb_Sin[oid].begin(), orb_Sin[oid].end());
        size_t m_k = k_fold - s_in_cur.size();

        for (size_t fi = 0; fi < facets_json.size(); ++fi) {
            const auto& fac = facets_json[fi];
            IntVec a_int = parse_int_vec(fac.at("a_int"), n, "a_int");
            BigInt b_int = fac.at("b_int").as_bigint("b_int");
            int64_t nb_i64 = fac.at("neighbor_orbit").as_i64("neighbor_orbit");
            if (nb_i64 < 0 || static_cast<size_t>(nb_i64) >= num_orbits) {
                throw std::runtime_error("neighbor_orbit out of range");
            }
            size_t nb_id = static_cast<size_t>(nb_i64);
            IntMat U = parse_int_mat(fac.at("witness_U"), n, "witness_U");
            IntVec t = parse_int_vec(fac.at("witness_t"), n, "witness_t");
            check_aut(U);

            std::set<IntVec> f_vtups;
            for (size_t idx : fmasks[fi].to_indices()) f_vtups.insert(V[idx]);

            std::set<IntVec> nb_img;
            for (const auto& w : orb_V[nb_id]) {
                IntVec img(n);
                for (size_t r = 0; r < n; ++r) {
                    BigInt s = t_scale * t[r];
                    for (size_t c = 0; c < n; ++c) s += U[r][c] * w[c];
                    img[r] = std::move(s);
                }
                nb_img.insert(std::move(img));
            }
            if (nb_img == vset) throw std::runtime_error("Neighbor image identical to self");
            for (const auto& fv : f_vtups) {
                if (!nb_img.count(fv)) throw std::runtime_error("Facet vertices not contained in neighbor");
            }
            size_t outside = 0;
            for (const auto& w : nb_img) {
                BigInt dot(0);
                for (size_t c = 0; c < n; ++c) dot += a_int[c] * w[c];
                if (f_vtups.count(w)) {
                    if (dot != b_int) throw std::runtime_error("Facet vertex off hyperplane");
                } else {
                    if (dot <= b_int) throw std::runtime_error("Neighbor vertex not strictly on opposite side");
                    ++outside;
                }
            }
            if (outside == 0) throw std::runtime_error("Degenerate neighbor");

            if (is_kfold) {
                std::vector<std::pair<BigInt, IntVec>> projs;
                for (const auto& z : orb_Seq[oid]) {
                    BigInt dot(0);
                    for (size_t c = 0; c < n; ++c) dot += a_int[c] * z[c];
                    projs.push_back({dot, z});
                }
                std::sort(projs.begin(), projs.end());
                BigInt c0 = projs[projs.size() - m_k].first;
                std::set<IntVec> e_plus, e_zero;
                for (const auto& [pr, z] : projs) {
                    if (pr > c0) e_plus.insert(z);
                    else if (pr == c0) e_zero.insert(z);
                }
                std::set<IntVec> sin_nb, emin_nb, ezero_nb;
                for (const auto& z : orb_Sin[nb_id]) {
                    IntVec uz(n);
                    for (size_t r = 0; r < n; ++r) {
                        BigInt s = t[r];
                        for (size_t c = 0; c < n; ++c) s += U[r][c] * z[c];
                        uz[r] = std::move(s);
                    }
                    sin_nb.insert(std::move(uz));
                }
                for (const auto& z : orb_Seq[nb_id]) {
                    IntVec uz(n);
                    for (size_t r = 0; r < n; ++r) {
                        BigInt s = t[r];
                        for (size_t c = 0; c < n; ++c) s += U[r][c] * z[c];
                        uz[r] = std::move(s);
                    }
                    BigInt dot(0);
                    for (size_t c = 0; c < n; ++c) dot += a_int[c] * uz[c];
                    if (dot < c0) emin_nb.insert(std::move(uz));
                    else if (dot == c0) ezero_nb.insert(std::move(uz));
                }
                if (ezero_nb != e_zero) throw std::runtime_error("Order-k E_0' != E_0");
                std::set<IntVec> lhs = sin_nb;
                lhs.insert(emin_nb.begin(), emin_nb.end());
                std::set<IntVec> rhs = s_in_cur;
                rhs.insert(e_plus.begin(), e_plus.end());
                if (lhs != rhs) throw std::runtime_error("Order-k (S_in' U E_-') != (S_in U E_+)");
            }

            adj[oid].insert(nb_id);
            ++tot_facet_reps;
        }
    }

    // Pass 3: Connectedness from orbit 0
    std::vector<bool> vis(num_orbits, false);
    std::vector<size_t> st = {0};
    vis[0] = true;
    size_t reached = 0;
    while (!st.empty()) {
        size_t u = st.back();
        st.pop_back();
        ++reached;
        for (size_t v : adj[u]) {
            if (!vis[v]) { vis[v] = true; st.push_back(v); }
        }
    }
    if (reached != num_orbits) throw std::runtime_error("Orbit graph disconnected");

    // Exact metrics
    BigRat max_r2 = orb_r2[0];
    for (size_t i = 1; i < num_orbits; ++i) {
        if (orb_r2[i] > max_r2) max_r2 = orb_r2[i];
    }
    auto [l1_2, kissing] = fp.find_exact_shortest_vectors();
    BigRat gamma2 = BigRat(4) * max_r2 / l1_2;
    auto [theta_s, gamma_s] = compute_exact_metrics_str(n, fp.det_G, max_r2, l1_2);

    auto t1 = std::chrono::steady_clock::now();
    VerifyReport rep;
    size_t slash = path.find_last_of('/');
    rep.cert_file = (slash == std::string::npos) ? path : path.substr(slash + 1);
    rep.ctype = ctype;
    rep.dim = n;
    rep.k_fold = k_fold;
    rep.det_G_exact = fp.det_G.to_string();
    rep.num_orbits = num_orbits;
    rep.total_facet_reps = tot_facet_reps;
    rep.total_proof_nodes = total_proof_nodes;
    rep.total_aut_P = total_aut_P;
    rep.distinct_auts = verified_aut.size();
    rep.R_cov2_exact = max_r2.to_string();
    rep.lambda1_2_exact = l1_2.to_string();
    rep.kissing = kissing;
    rep.gamma2_exact = gamma2.to_string();
    rep.theta_str = theta_s;
    rep.gamma_str = gamma_s;
    rep.elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    return rep;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: verify_polar_cpp <cert1.json> [cert2.json ...]\n";
        return 2;
    }
    bool all_ok = true;
    std::ostringstream jout;
    jout << "[\n";
    for (int i = 1; i < argc; ++i) {
        std::string p = argv[i];
        if (i > 1) jout << ",\n";
        try {
            VerifyReport r = verify_polar_cert(p);
            std::string ms_str = std::to_string(r.elapsed_ms % 1000);
            while (ms_str.size() < 3) ms_str = "0" + ms_str;
            std::cout << "[CPP-POLAR] PASS " << r.cert_file
                      << " | d=" << r.dim << " k=" << r.k_fold
                      << " | orbs=" << r.num_orbits
                      << " facets=" << r.total_facet_reps
                      << " nodes=" << r.total_proof_nodes
                      << " | R2=" << r.R_cov2_exact
                      << " l1_2=" << r.lambda1_2_exact
                      << " kiss=" << r.kissing
                      << " | Theta=" << r.theta_str
                      << " gamma=" << r.gamma_str
                      << " | t=" << (r.elapsed_ms / 1000) << "." << ms_str << "s\n";
            jout << "  {\n"
                 << "    \"verifier\": \"verify_polar_cpp\",\n"
                 << "    \"cert_file\": \"" << r.cert_file << "\",\n"
                 << "    \"certificate_type\": \"" << r.ctype << "\",\n"
                 << "    \"status\": \"PASS\",\n"
                 << "    \"dim\": " << r.dim << ",\n"
                 << "    \"k_fold\": " << r.k_fold << ",\n"
                 << "    \"det_G_exact\": \"" << r.det_G_exact << "\",\n"
                 << "    \"num_orbits\": " << r.num_orbits << ",\n"
                 << "    \"total_facet_reps_verified\": " << r.total_facet_reps << ",\n"
                 << "    \"total_proof_nodes_verified\": " << r.total_proof_nodes << ",\n"
                 << "    \"total_aut_P_verified\": " << r.total_aut_P << ",\n"
                 << "    \"distinct_automorphisms_verified\": " << r.distinct_auts << ",\n"
                 << "    \"R_cov2_exact\": \"" << r.R_cov2_exact << "\",\n"
                 << "    \"lambda1_2_exact\": \"" << r.lambda1_2_exact << "\",\n"
                 << "    \"kissing\": " << r.kissing << ",\n"
                 << "    \"gamma2_exact\": \"" << r.gamma2_exact << "\",\n"
                 << "    \"theta_str\": \"" << r.theta_str << "\",\n"
                 << "    \"gamma_str\": \"" << r.gamma_str << "\",\n"
                 << "    \"elapsed_ms\": " << r.elapsed_ms << "\n"
                 << "  }";
        } catch (const std::exception& e) {
            all_ok = false;
            size_t slash = p.find_last_of('/');
            std::string bn = (slash == std::string::npos) ? p : p.substr(slash + 1);
            std::cout << "[CPP-POLAR] FAIL " << bn << ": " << e.what() << "\n";
            jout << "  {\"verifier\": \"verify_polar_cpp\", \"cert_file\": \"" << bn
                 << "\", \"status\": \"FAIL\", \"error\": \"" << e.what() << "\"}";
        }
    }
    jout << "\n]\n";
    std::cout << jout.str();
    return all_ok ? 0 : 1;
}
