// Verifier 2 (Clean-Room Standalone C++17 — zero external libraries, zero floats)
// Independent exact verifier for Row 89c: Ramsey multiplicity constant of K_6 (c_6).
//
// Compile:
//   g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -pthread verify_89c_cpp.cpp -o verify_89c_cpp
//
// Design independence from Verifier 1 (verify_89c_py.py):
//   - Disjoint 61-bit prime set: ascending from 2^60 + 1 (V1 descends from 2^61 - 1)
//   - Independent 12-prime deterministic Miller-Rabin primality test
//   - Direct full-support tr((D A)^3) evaluation (u <= v <= w, no H-orbit compression on u)
//   - Standalone recursive-descent JSON parser rejecting duplicate keys, booleans, floats
//   - Clean-room base-10^9 BigUInt + Garner CRT + independent check prime

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using u64 = uint64_t;
using u128 = __uint128_t;

// ============================================================================
// Base-10^9 BigUInt (zero floats, exact arbitrary-precision unsigned integers)
// ============================================================================

struct BigUInt {
    static constexpr uint32_t BASE = 1000000000U; // 10^9
    std::vector<uint32_t> d; // little-endian limbs

    BigUInt() = default;
    explicit BigUInt(u64 v) {
        while (v > 0) {
            d.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
    }

    bool is_zero() const { return d.empty(); }
    bool is_even() const { return d.empty() || ((d[0] & 1U) == 0U); }

    bool fits_u64() const {
        static const BigUInt max_u64(UINT64_MAX);
        return *this <= max_u64;
    }

    u64 to_u64() const {
        if (!fits_u64()) throw std::overflow_error("BigUInt exceeds uint64_t");
        u64 res = 0;
        for (size_t i = d.size(); i-- > 0;) {
            res = res * BASE + d[i];
        }
        return res;
    }

    static BigUInt from_dec(const std::string& s) {
        if (s.empty()) throw std::invalid_argument("Empty decimal integer");
        for (char c : s) {
            if (c < '0' || c > '9') throw std::invalid_argument("Non-digit in BigUInt::from_dec");
        }
        BigUInt res;
        size_t pos = 0;
        while (pos < s.size() && s[pos] == '0') ++pos;
        if (pos == s.size()) return res;
        size_t n = s.size();
        for (size_t end = n; end > pos;) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t limb = 0;
            for (size_t i = start; i < end; ++i) {
                limb = limb * 10U + static_cast<uint32_t>(s[i] - '0');
            }
            res.d.push_back(limb);
            end = start;
        }
        res.trim();
        return res;
    }

    std::string to_dec() const {
        if (d.empty()) return "0";
        std::ostringstream oss;
        oss << d.back();
        for (size_t i = d.size() - 1; i-- > 0;) {
            oss << std::setw(9) << std::setfill('0') << d[i];
        }
        return oss.str();
    }

    static int cmp(const BigUInt& a, const BigUInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }

    bool operator==(const BigUInt& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const BigUInt& o) const { return cmp(*this, o) != 0; }
    bool operator<(const BigUInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigUInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigUInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigUInt& o) const { return cmp(*this, o) >= 0; }

    BigUInt operator+(const BigUInt& o) const {
        BigUInt r;
        size_t n = std::max(d.size(), o.d.size());
        r.d.resize(n, 0);
        u64 carry = 0;
        for (size_t i = 0; i < n; ++i) {
            u64 sum = carry + (i < d.size() ? d[i] : 0ULL) + (i < o.d.size() ? o.d[i] : 0ULL);
            r.d[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
        }
        if (carry > 0) r.d.push_back(static_cast<uint32_t>(carry));
        r.trim();
        return r;
    }

    void add_u64(u64 v) {
        if (v == 0) return;
        size_t i = 0;
        u64 carry = v;
        while (carry > 0) {
            if (i == d.size()) d.push_back(0);
            u64 sum = static_cast<u64>(d[i]) + carry;
            d[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
            ++i;
        }
    }

    BigUInt operator-(const BigUInt& o) const {
        if (*this < o) throw std::underflow_error("BigUInt subtraction underflow");
        BigUInt r;
        r.d.resize(d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            int64_t diff = static_cast<int64_t>(d[i]) - (i < o.d.size() ? static_cast<int64_t>(o.d[i]) : 0LL) - borrow;
            if (diff < 0) {
                diff += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.d[i] = static_cast<uint32_t>(diff);
        }
        if (borrow != 0) throw std::logic_error("BigUInt borrow invariant violated");
        r.trim();
        return r;
    }

    BigUInt mul_u64(u64 v) const {
        if (is_zero() || v == 0) return BigUInt();
        BigUInt r;
        r.d.resize(d.size(), 0);
        u128 carry = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            u128 prod = static_cast<u128>(d[i]) * v + carry;
            r.d[i] = static_cast<uint32_t>(prod % BASE);
            carry = prod / BASE;
        }
        while (carry > 0) {
            r.d.push_back(static_cast<uint32_t>(carry % BASE));
            carry /= BASE;
        }
        r.trim();
        return r;
    }

    BigUInt operator*(const BigUInt& o) const {
        if (is_zero() || o.is_zero()) return BigUInt();
        BigUInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            u64 carry = 0;
            u64 ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                u64 cur = r.d[i + j] + ai * static_cast<u64>(o.d[j]) + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.d.size();
            while (carry > 0) {
                if (k == r.d.size()) r.d.push_back(0);
                u64 cur = r.d[k] + carry;
                r.d[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    std::pair<BigUInt, u64> divmod_u64(u64 v) const {
        if (v == 0) throw std::invalid_argument("Division by zero");
        BigUInt q;
        q.d.resize(d.size(), 0);
        u128 rem = 0;
        for (size_t i = d.size(); i-- > 0;) {
            u128 cur = rem * BASE + d[i];
            q.d[i] = static_cast<uint32_t>(cur / v);
            rem = cur % v;
        }
        q.trim();
        return {q, static_cast<u64>(rem)};
    }

    u64 mod_u64(u64 v) const {
        if (v == 0) throw std::invalid_argument("Modulo by zero");
        u128 rem = 0;
        for (size_t i = d.size(); i-- > 0;) {
            rem = (rem * BASE + d[i]) % v;
        }
        return static_cast<u64>(rem);
    }

    void shift_limb_add(uint32_t limb) {
        if (is_zero()) {
            if (limb > 0) d.push_back(limb);
            return;
        }
        d.insert(d.begin(), limb);
    }

    std::pair<BigUInt, BigUInt> divmod(const BigUInt& b) const {
        if (b.is_zero()) throw std::invalid_argument("BigUInt division by zero");
        if (*this < b) return {BigUInt(), *this};
        if (b.d.size() == 1) {
            auto qr = divmod_u64(b.d[0]);
            return {qr.first, BigUInt(qr.second)};
        }
        BigUInt q;
        q.d.assign(d.size(), 0);
        BigUInt rem;
        for (size_t i = d.size(); i-- > 0;) {
            rem.shift_limb_add(d[i]);
            if (rem < b) {
                q.d[i] = 0;
                continue;
            }
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigUInt prod = b.mul_u64(mid);
                int c = cmp(prod, rem);
                if (c <= 0) {
                    best = mid;
                    lo = mid + 1;
                } else {
                    hi = mid - 1;
                }
            }
            q.d[i] = best;
            rem = rem - b.mul_u64(best);
        }
        q.trim();
        rem.trim();
        // Postcondition self-check
        if (!(q * b + rem == *this) || !(rem < b)) {
            throw std::logic_error("BigUInt::divmod postcondition failed");
        }
        return {q, rem};
    }

    static BigUInt pow_u64(BigUInt base, u64 exp) {
        BigUInt res(1);
        while (exp > 0) {
            if (exp & 1ULL) res = res * base;
            exp >>= 1;
            if (exp > 0) base = base * base;
        }
        return res;
    }

    static BigUInt pow10(u64 exp) {
        return pow_u64(BigUInt(10), exp);
    }

    static BigUInt gcd(BigUInt a, BigUInt b) {
        if (a.is_zero()) return b;
        if (b.is_zero()) return a;
        u64 shift = 0;
        while (a.is_even() && b.is_even()) {
            a = a.divmod_u64(2).first;
            b = b.divmod_u64(2).first;
            ++shift;
        }
        while (a.is_even()) a = a.divmod_u64(2).first;
        while (!b.is_zero()) {
            while (b.is_even()) b = b.divmod_u64(2).first;
            if (a > b) std::swap(a, b);
            b = b - a;
        }
        if (shift > 0) {
            a = a * pow_u64(BigUInt(2), shift);
        }
        return a;
    }
};

// ============================================================================
// Standalone strict JSON parser (rejects duplicate keys, booleans, floats)
// ============================================================================

struct JsonVal {
    enum class Kind { Null, Int, String, Array, Object };
    Kind kind = Kind::Null;
    bool int_neg = false;
    BigUInt int_abs;
    std::string str_val;
    std::vector<JsonVal> arr_val;
    std::map<std::string, JsonVal> obj_val;
};

class StrictJsonParser {
public:
    explicit StrictJsonParser(std::string src) : s_(std::move(src)), pos_(0) {}

    JsonVal parse() {
        skip_ws();
        JsonVal v = parse_value();
        skip_ws();
        if (pos_ != s_.size()) {
            throw std::runtime_error("Trailing characters after root JSON value");
        }
        return v;
    }

private:
    std::string s_;
    size_t pos_;

    void skip_ws() {
        while (pos_ < s_.size()) {
            char c = s_[pos_];
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                ++pos_;
            } else {
                break;
            }
        }
    }

    char peek() const {
        if (pos_ >= s_.size()) throw std::runtime_error("Unexpected end of JSON input");
        return s_[pos_];
    }

    char get() {
        char c = peek();
        ++pos_;
        return c;
    }

    static void append_utf8(std::string& out, uint32_t cp) {
        if (cp <= 0x7FU) {
            out.push_back(static_cast<char>(cp));
        } else if (cp <= 0x7FFU) {
            out.push_back(static_cast<char>(0xC0U | (cp >> 6)));
            out.push_back(static_cast<char>(0x80U | (cp & 0x3FU)));
        } else if (cp <= 0xFFFFU) {
            out.push_back(static_cast<char>(0xE0U | (cp >> 12)));
            out.push_back(static_cast<char>(0x80U | ((cp >> 6) & 0x3FU)));
            out.push_back(static_cast<char>(0x80U | (cp & 0x3FU)));
        } else {
            out.push_back(static_cast<char>(0xF0U | (cp >> 18)));
            out.push_back(static_cast<char>(0x80U | ((cp >> 12) & 0x3FU)));
            out.push_back(static_cast<char>(0x80U | ((cp >> 6) & 0x3FU)));
            out.push_back(static_cast<char>(0x80U | (cp & 0x3FU)));
        }
    }

    uint32_t parse_hex4() {
        uint32_t v = 0;
        for (int i = 0; i < 4; ++i) {
            char c = get();
            v <<= 4;
            if (c >= '0' && c <= '9') v |= static_cast<uint32_t>(c - '0');
            else if (c >= 'a' && c <= 'f') v |= static_cast<uint32_t>(10 + c - 'a');
            else if (c >= 'A' && c <= 'F') v |= static_cast<uint32_t>(10 + c - 'A');
            else throw std::runtime_error("Invalid hex digit in \\uXXXX escape");
        }
        return v;
    }

    std::string parse_string() {
        if (get() != '"') throw std::runtime_error("Expected '\"'");
        std::string out;
        while (true) {
            char c = get();
            if (c == '"') break;
            if (static_cast<unsigned char>(c) < 0x20U) {
                throw std::runtime_error("Unescaped control character in JSON string");
            }
            if (c == '\\') {
                char esc = get();
                switch (esc) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        uint32_t cp = parse_hex4();
                        if (cp >= 0xD800U && cp <= 0xDBFFU) {
                            if (pos_ + 2 > s_.size() || s_[pos_] != '\\' || s_[pos_ + 1] != 'u') {
                                throw std::runtime_error("Invalid surrogate pair in JSON string");
                            }
                            pos_ += 2;
                            uint32_t low = parse_hex4();
                            if (low < 0xDC00U || low > 0xDFFFU) {
                                throw std::runtime_error("Invalid low surrogate in JSON string");
                            }
                            cp = 0x10000U + (((cp - 0xD800U) << 10) | (low - 0xDC00U));
                        }
                        append_utf8(out, cp);
                        break;
                    }
                    default:
                        throw std::runtime_error("Invalid escape sequence in JSON string");
                }
            } else {
                out.push_back(c);
            }
        }
        return out;
    }

    JsonVal parse_number() {
        size_t start = pos_;
        bool neg = false;
        if (peek() == '-') {
            neg = true;
            ++pos_;
        }
        if (pos_ >= s_.size() || !std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
            throw std::runtime_error("Invalid JSON number");
        }
        size_t dig_start = pos_;
        if (s_[pos_] == '0') {
            ++pos_;
            if (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
                throw std::runtime_error("Leading zeros rejected in JSON number");
            }
        } else {
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
                ++pos_;
            }
        }
        if (pos_ < s_.size() && (s_[pos_] == '.' || s_[pos_] == 'e' || s_[pos_] == 'E')) {
            throw std::runtime_error("Floating-point literal rejected in certificate JSON");
        }
        std::string digits = s_.substr(dig_start, pos_ - dig_start);
        (void)start;
        JsonVal v;
        v.kind = JsonVal::Kind::Int;
        v.int_abs = BigUInt::from_dec(digits);
        v.int_neg = neg && !v.int_abs.is_zero();
        return v;
    }

    JsonVal parse_array() {
        if (get() != '[') throw std::runtime_error("Expected '['");
        JsonVal v;
        v.kind = JsonVal::Kind::Array;
        skip_ws();
        if (peek() == ']') {
            ++pos_;
            return v;
        }
        while (true) {
            skip_ws();
            v.arr_val.push_back(parse_value());
            skip_ws();
            char c = get();
            if (c == ']') break;
            if (c != ',') throw std::runtime_error("Expected ',' or ']' in JSON array");
        }
        return v;
    }

    JsonVal parse_object() {
        if (get() != '{') throw std::runtime_error("Expected '{'");
        JsonVal v;
        v.kind = JsonVal::Kind::Object;
        skip_ws();
        if (peek() == '}') {
            ++pos_;
            return v;
        }
        while (true) {
            skip_ws();
            std::string key = parse_string();
            if (v.obj_val.find(key) != v.obj_val.end()) {
                throw std::runtime_error("Duplicate JSON object key rejected: " + key);
            }
            skip_ws();
            if (get() != ':') throw std::runtime_error("Expected ':' in JSON object");
            skip_ws();
            v.obj_val.emplace(std::move(key), parse_value());
            skip_ws();
            char c = get();
            if (c == '}') break;
            if (c != ',') throw std::runtime_error("Expected ',' or '}' in JSON object");
        }
        return v;
    }

    JsonVal parse_value() {
        skip_ws();
        char c = peek();
        if (c == '{') return parse_object();
        if (c == '[') return parse_array();
        if (c == '"') {
            JsonVal v;
            v.kind = JsonVal::Kind::String;
            v.str_val = parse_string();
            return v;
        }
        if (c == '-' || (c >= '0' && c <= '9')) return parse_number();
        if (c == 'n') {
            if (s_.compare(pos_, 4, "null") == 0) {
                pos_ += 4;
                JsonVal v;
                v.kind = JsonVal::Kind::Null;
                return v;
            }
            throw std::runtime_error("Invalid token starting with 'n'");
        }
        if (c == 't' || c == 'f') {
            throw std::runtime_error("Boolean literal rejected in certificate JSON");
        }
        throw std::runtime_error(std::string("Unexpected JSON token starting with '") + c + "'");
    }
};

// ============================================================================
// Exact decimal bound parsing & 30-dp formatting (zero floats)
// ============================================================================

struct ExactRational {
    BigUInt num;
    BigUInt den; // >= 1
};

ExactRational parse_exact_decimal(const std::string& raw) {
    size_t i = 0, j = raw.size();
    while (i < j && std::isspace(static_cast<unsigned char>(raw[i]))) ++i;
    while (j > i && std::isspace(static_cast<unsigned char>(raw[j - 1]))) --j;
    if (i == j) throw std::runtime_error("Empty decimal string");
    std::string s = raw.substr(i, j - i);

    size_t pos = 0;
    if (s[pos] == '+') {
        ++pos;
    } else if (s[pos] == '-') {
        throw std::runtime_error("Negative bound string rejected: " + raw);
    }
    if (pos == s.size()) throw std::runtime_error("Invalid decimal string: " + raw);

    std::string digits;
    bool seen_dot = false;
    int64_t frac_len = 0;
    while (pos < s.size() && s[pos] != 'e' && s[pos] != 'E') {
        char c = s[pos];
        if (c == '.') {
            if (seen_dot) throw std::runtime_error("Multiple decimal points in: " + raw);
            seen_dot = true;
        } else if (c >= '0' && c <= '9') {
            digits.push_back(c);
            if (seen_dot) ++frac_len;
        } else {
            throw std::runtime_error("Invalid character in decimal string: " + raw);
        }
        ++pos;
    }
    if (digits.empty()) throw std::runtime_error("No digits in decimal string: " + raw);

    int64_t exp_val = 0;
    if (pos < s.size()) {
        ++pos; // skip e/E
        bool exp_neg = false;
        if (pos < s.size() && (s[pos] == '+' || s[pos] == '-')) {
            exp_neg = (s[pos] == '-');
            ++pos;
        }
        if (pos == s.size()) throw std::runtime_error("Missing exponent in: " + raw);
        while (pos < s.size()) {
            char c = s[pos];
            if (c < '0' || c > '9') throw std::runtime_error("Invalid exponent in: " + raw);
            if (exp_val > 1000000) throw std::runtime_error("Exponent magnitude too large in: " + raw);
            exp_val = exp_val * 10 + (c - '0');
            ++pos;
        }
        if (exp_neg) exp_val = -exp_val;
    }

    BigUInt d_int = BigUInt::from_dec(digits);
    if (d_int.is_zero()) return {BigUInt(0), BigUInt(1)};

    int64_t pow10 = exp_val - frac_len;
    BigUInt num, den;
    if (pow10 >= 0) {
        num = d_int * BigUInt::pow10(static_cast<u64>(pow10));
        den = BigUInt(1);
    } else {
        num = d_int;
        den = BigUInt::pow10(static_cast<u64>(-pow10));
    }
    BigUInt g = BigUInt::gcd(num, den);
    return {num.divmod(g).first, den.divmod(g).first};
}

std::pair<std::string, std::string> format_exact_decimal_dp(const BigUInt& num, const BigUInt& den, int dp = 30) {
    BigUInt scale = BigUInt::pow10(static_cast<u64>(dp));
    auto fmt_q = [&](const BigUInt& q) -> std::string {
        auto qr = q.divmod(scale);
        std::string frac = qr.second.to_dec();
        if (static_cast<int>(frac.size()) < dp) {
            frac = std::string(static_cast<size_t>(dp) - frac.size(), '0') + frac;
        }
        return qr.first.to_dec() + "." + frac;
    };
    BigUInt q_trunc = (num * scale).divmod(den).first;
    BigUInt q_round = ((num * scale).mul_u64(2) + den).divmod(den.mul_u64(2)).first;
    return {fmt_q(q_trunc), fmt_q(q_round)};
}

// ============================================================================
// Modular arithmetic & 61-bit CRT primes ascending from 2^60 + 1 (disjoint from V1)
// ============================================================================

inline u64 mul_mod(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 res = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) res = mul_mod(res, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return res;
}

// Sorenson-Webster (2015) deterministic 12-prime Miller-Rabin for all n < 3.317e24
bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 witnesses[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 sp : witnesses) {
        if (n == sp) return true;
        if (n % sp == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1ULL) == 0ULL) {
        d >>= 1;
        ++s;
    }
    for (u64 a : witnesses) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

std::pair<std::vector<u64>, u64> select_crt_primes_v2(const BigUInt& target_product) {
    std::vector<u64> primes;
    BigUInt prod(1);
    u64 cand = (1ULL << 60) + 1ULL; // ascending from 2^60 + 1 (disjoint from V1's descending 2^61-1)
    u64 safe_cap = (1ULL << 60) + (1ULL << 58); // ensures 65 * p^2 < 2^127 for overflow-free accumulation
    while (prod <= target_product) {
        while (cand < safe_cap && !is_prime_u64(cand)) cand += 2;
        if (cand >= safe_cap) throw std::runtime_error("Exhausted safe 61-bit ascending prime range");
        primes.push_back(cand);
        prod = prod.mul_u64(cand);
        cand += 2;
    }
    while (cand < safe_cap && !is_prime_u64(cand)) cand += 2;
    if (cand >= safe_cap) throw std::runtime_error("Exhausted safe 61-bit range for check prime");
    u64 check_prime = cand;
    return {primes, check_prime};
}

BigUInt crt_garner(const std::vector<u64>& residues, const std::vector<u64>& primes) {
    size_t k = primes.size();
    if (k == 0 || residues.size() != k) throw std::logic_error("CRT input size mismatch");
    // Garner's algorithm: compute mixed-radix digits v[i] in [0, primes[i])
    std::vector<u64> v(k, 0);
    for (size_t i = 0; i < k; ++i) {
        u64 pi = primes[i];
        u64 cur = 0;
        u64 pref = 1;
        for (size_t j = 0; j < i; ++j) {
            cur = (cur + mul_mod(v[j] % pi, pref, pi)) % pi;
            pref = mul_mod(pref, primes[j] % pi, pi);
        }
        u64 ri = residues[i] % pi;
        u64 diff = (ri >= cur) ? (ri - cur) : (pi - (cur - ri));
        u64 inv = pow_mod(pref, pi - 2, pi);
        v[i] = mul_mod(diff, inv, pi);
    }
    // Assemble BigUInt N = v[0] + v[1]*p0 + v[2]*p0*p1 + ...
    BigUInt x(0);
    BigUInt pref_big(1);
    for (size_t i = 0; i < k; ++i) {
        if (v[i] != 0) {
            x = x + pref_big.mul_u64(v[i]);
        }
        pref_big = pref_big.mul_u64(primes[i]);
    }
    // Self-check every CRT residue
    for (size_t i = 0; i < k; ++i) {
        if (x.mod_u64(primes[i]) != residues[i] % primes[i]) {
            throw std::logic_error("Garner CRT residue self-check failed");
        }
    }
    return x;
}

// ============================================================================
// Certificate schema validation & block-symmetry check
// ============================================================================

struct Certificate {
    std::string label;
    std::string representation;
    u64 m = 0;
    int n = -1; // for cayley_xor
    BigUInt denom;
    std::string claimed_relation;
    std::string claimed_factor_2m14_str;
    std::string claimed_upper_bound_str;
    ExactRational b1;
    ExactRational b2;

    // cayley_xor data
    std::vector<BigUInt> q;
    bool has_blocks = false;
    std::vector<std::vector<int>> sorted_blocks;

    // symmetric_matrix data
    std::vector<std::vector<BigUInt>> W;
};

const JsonVal& req_field(const std::map<std::string, JsonVal>& obj, const std::string& key) {
    auto it = obj.find(key);
    if (it == obj.end()) throw std::runtime_error("Missing required field: " + key);
    return it->second;
}

BigUInt req_nonneg_int(const JsonVal& v, const std::string& name) {
    if (v.kind != JsonVal::Kind::Int || v.int_neg) {
        throw std::runtime_error("Field '" + name + "' must be a non-negative integer");
    }
    return v.int_abs;
}

std::vector<std::vector<int>> verify_bit_blocks_on_q(
    const std::vector<BigUInt>& q,
    int n,
    const JsonVal& blk_val
) {
    if (blk_val.kind != JsonVal::Kind::Array) {
        throw std::runtime_error("'verified_bit_blocks' must be a list of lists of integers");
    }
    u64 m = 1ULL << n;
    if (n == 0) {
        if (!blk_val.arr_val.empty()) {
            throw std::runtime_error("For m=1 (n=0), verified_bit_blocks must be []");
        }
        return {};
    }
    if (blk_val.arr_val.empty()) {
        throw std::runtime_error("verified_bit_blocks cannot be empty when n >= 1");
    }

    std::vector<bool> seen(static_cast<size_t>(n), false);
    std::vector<std::vector<int>> sorted_blocks;
    for (size_t bi = 0; bi < blk_val.arr_val.size(); ++bi) {
        const JsonVal& b = blk_val.arr_val[bi];
        if (b.kind != JsonVal::Kind::Array || b.arr_val.empty()) {
            throw std::runtime_error("Each block in verified_bit_blocks must be a non-empty list");
        }
        std::vector<int> sb;
        for (const JsonVal& idx_v : b.arr_val) {
            BigUInt bi_val = req_nonneg_int(idx_v, "verified_bit_blocks entry");
            if (!bi_val.fits_u64()) throw std::runtime_error("Bit index out of range");
            u64 bidx = bi_val.to_u64();
            if (bidx >= static_cast<u64>(n)) {
                throw std::runtime_error("Bit index out of range [0, n-1]");
            }
            if (seen[static_cast<size_t>(bidx)]) {
                throw std::runtime_error("Duplicate bit index in verified_bit_blocks");
            }
            seen[static_cast<size_t>(bidx)] = true;
            sb.push_back(static_cast<int>(bidx));
        }
        std::sort(sb.begin(), sb.end());
        sorted_blocks.push_back(std::move(sb));
    }
    for (int i = 0; i < n; ++i) {
        if (!seen[static_cast<size_t>(i)]) {
            throw std::runtime_error("verified_bit_blocks does not cover all bits 0..n-1");
        }
    }

    std::vector<u64> bmasks;
    std::vector<std::vector<u64>> cmasks;
    for (const auto& sb : sorted_blocks) {
        u64 bm = 0;
        std::vector<u64> cm(1, 0);
        for (int b : sb) {
            bm |= (1ULL << b);
            cm.push_back(bm);
        }
        bmasks.push_back(bm);
        cmasks.push_back(std::move(cm));
    }

    for (u64 z = 0; z < m; ++z) {
        u64 cz = 0;
        for (size_t r = 0; r < sorted_blocks.size(); ++r) {
            int w = __builtin_popcountll(z & bmasks[r]);
            cz |= cmasks[r][static_cast<size_t>(w)];
        }
        if (q[static_cast<size_t>(z)] != q[static_cast<size_t>(cz)]) {
            throw std::runtime_error(
                "Block-symmetry violation at z=" + std::to_string(z) +
                " (canonical z=" + std::to_string(cz) + ")"
            );
        }
    }
    return sorted_blocks;
}

Certificate validate_certificate(const JsonVal& root) {
    if (root.kind != JsonVal::Kind::Object) {
        throw std::runtime_error("Certificate root must be a JSON object");
    }
    const auto& obj = root.obj_val;
    Certificate cert;

    const JsonVal& type_v = req_field(obj, "type");
    if (type_v.kind != JsonVal::Kind::String || type_v.str_val != "ramsey_k6_graphon") {
        throw std::runtime_error("Invalid certificate type (expected 'ramsey_k6_graphon')");
    }

    const JsonVal& label_v = req_field(obj, "label");
    if (label_v.kind != JsonVal::Kind::String || label_v.str_val.empty()) {
        throw std::runtime_error("Certificate 'label' must be a non-empty string");
    }
    cert.label = label_v.str_val;

    const JsonVal& rep_v = req_field(obj, "representation");
    if (rep_v.kind != JsonVal::Kind::String ||
        (rep_v.str_val != "cayley_xor" && rep_v.str_val != "symmetric_matrix")) {
        throw std::runtime_error("Invalid 'representation'");
    }
    cert.representation = rep_v.str_val;

    BigUInt m_big = req_nonneg_int(req_field(obj, "m"), "m");
    if (m_big.is_zero() || !m_big.fits_u64()) throw std::runtime_error("Invalid 'm'");
    cert.m = m_big.to_u64();

    cert.denom = req_nonneg_int(req_field(obj, "denom"), "denom");
    if (cert.denom.is_zero()) throw std::runtime_error("'denom' must be >= 1");

    const JsonVal& rel_v = req_field(obj, "claimed_relation");
    if (rel_v.kind != JsonVal::Kind::String ||
        (rel_v.str_val != "<" && rel_v.str_val != "<=")) {
        throw std::runtime_error("'claimed_relation' must be '<' or '<='");
    }
    cert.claimed_relation = rel_v.str_val;

    const JsonVal& f14_v = req_field(obj, "claimed_factor_2m14_str");
    const JsonVal& ub_v = req_field(obj, "claimed_upper_bound_str");
    if (f14_v.kind != JsonVal::Kind::String || ub_v.kind != JsonVal::Kind::String) {
        throw std::runtime_error("Claimed bounds must be exact decimal strings");
    }
    cert.claimed_factor_2m14_str = f14_v.str_val;
    cert.claimed_upper_bound_str = ub_v.str_val;
    cert.b1 = parse_exact_decimal(cert.claimed_factor_2m14_str);
    cert.b2 = parse_exact_decimal(cert.claimed_upper_bound_str);

    if (cert.representation == "cayley_xor") {
        auto it_w = obj.find("W");
        if (it_w != obj.end() && it_w->second.kind != JsonVal::Kind::Null) {
            throw std::runtime_error("'W' must not be present for cayley_xor");
        }
        if ((cert.m & (cert.m - 1ULL)) != 0ULL) {
            throw std::runtime_error("For cayley_xor, m must be a power of 2");
        }
        int n = 0;
        while ((1ULL << n) < cert.m) ++n;
        cert.n = n;
        auto it_n = obj.find("n");
        if (it_n != obj.end() && it_n->second.kind != JsonVal::Kind::Null) {
            BigUInt n_field = req_nonneg_int(it_n->second, "n");
            if (!n_field.fits_u64() || n_field.to_u64() != static_cast<u64>(n)) {
                throw std::runtime_error("Metadata mismatch between 'n' and 'm'");
            }
        }
        const JsonVal& q_v = req_field(obj, "q");
        if (q_v.kind != JsonVal::Kind::Array || q_v.arr_val.size() != cert.m) {
            throw std::runtime_error("Metadata mismatch: len(q) != m");
        }
        cert.q.reserve(static_cast<size_t>(cert.m));
        for (size_t i = 0; i < cert.m; ++i) {
            BigUInt val = req_nonneg_int(q_v.arr_val[i], "q[i]");
            if (val > cert.denom) {
                throw std::runtime_error("Entry q[" + std::to_string(i) + "] exceeds denom");
            }
            cert.q.push_back(std::move(val));
        }
        auto it_b = obj.find("verified_bit_blocks");
        if (it_b != obj.end() && it_b->second.kind != JsonVal::Kind::Null) {
            cert.has_blocks = true;
            cert.sorted_blocks = verify_bit_blocks_on_q(cert.q, n, it_b->second);
        }
    } else {
        auto it_q = obj.find("q");
        if (it_q != obj.end() && it_q->second.kind != JsonVal::Kind::Null) {
            throw std::runtime_error("'q' must not be present for symmetric_matrix");
        }
        auto it_b = obj.find("verified_bit_blocks");
        if (it_b != obj.end() && it_b->second.kind != JsonVal::Kind::Null) {
            throw std::runtime_error("'verified_bit_blocks' is invalid for symmetric_matrix");
        }
        const JsonVal& w_v = req_field(obj, "W");
        if (w_v.kind != JsonVal::Kind::Array || w_v.arr_val.size() != cert.m) {
            throw std::runtime_error("Metadata mismatch: len(W) != m");
        }
        cert.W.resize(static_cast<size_t>(cert.m));
        for (size_t i = 0; i < cert.m; ++i) {
            const JsonVal& row_v = w_v.arr_val[i];
            if (row_v.kind != JsonVal::Kind::Array || row_v.arr_val.size() != cert.m) {
                throw std::runtime_error("Metadata mismatch: len(W[i]) != m");
            }
            cert.W[i].reserve(static_cast<size_t>(cert.m));
            for (size_t j = 0; j < cert.m; ++j) {
                BigUInt val = req_nonneg_int(row_v.arr_val[j], "W[i][j]");
                if (val > cert.denom) {
                    throw std::runtime_error("Entry W[i][j] exceeds denom");
                }
                cert.W[i].push_back(std::move(val));
            }
        }
        for (size_t i = 0; i < cert.m; ++i) {
            for (size_t j = i + 1; j < cert.m; ++j) {
                if (cert.W[i][j] != cert.W[j][i]) {
                    throw std::runtime_error("Asymmetric matrix W detected");
                }
            }
        }
    }
    return cert;
}

// ============================================================================
// Orbit enumeration for (G x S_3) on pairs (x, y)
// ============================================================================

struct PairOrbit {
    u64 x;
    u64 y;
    BigUInt weight;
};

using BlockTuple = std::array<int, 4>;
using MultiBlockKey = std::vector<BlockTuple>;

MultiBlockKey canonical_s3_key(const MultiBlockKey& key) {
    static constexpr int perms[6][3] = {
        {1, 2, 3}, {2, 1, 3}, {1, 3, 2}, {3, 1, 2}, {3, 2, 1}, {2, 3, 1}
    };
    MultiBlockKey best = key;
    MultiBlockKey tmp(key.size());
    for (int p = 1; p < 6; ++p) {
        for (size_t r = 0; r < key.size(); ++r) {
            tmp[r] = {key[r][0], key[r][perms[p][0]], key[r][perms[p][1]], key[r][perms[p][2]]};
        }
        if (tmp < best) best = tmp;
    }
    return best;
}

std::vector<PairOrbit> enumerate_gs3_orbits(const std::vector<std::vector<int>>& sorted_blocks, u64 m) {
    if (sorted_blocks.empty()) {
        if (m != 1) throw std::logic_error("Empty blocks with m != 1");
        return {{0, 0, BigUInt(1)}};
    }
    size_t max_k = 0;
    for (const auto& b : sorted_blocks) max_k = std::max(max_k, b.size());
    std::vector<BigUInt> fact(max_k + 1, BigUInt(1));
    for (size_t i = 1; i <= max_k; ++i) fact[i] = fact[i - 1].mul_u64(i);

    std::vector<std::vector<std::pair<BlockTuple, BigUInt>>> per_block(sorted_blocks.size());
    for (size_t r = 0; r < sorted_blocks.size(); ++r) {
        int k = static_cast<int>(sorted_blocks[r].size());
        const BigUInt& fk = fact[static_cast<size_t>(k)];
        for (int c00 = 0; c00 <= k; ++c00) {
            for (int c01 = 0; c01 <= k - c00; ++c01) {
                for (int c10 = 0; c10 <= k - c00 - c01; ++c10) {
                    int c11 = k - c00 - c01 - c10;
                    BigUInt den = fact[static_cast<size_t>(c00)] * fact[static_cast<size_t>(c01)] *
                                  fact[static_cast<size_t>(c10)] * fact[static_cast<size_t>(c11)];
                    BigUInt w = fk.divmod(den).first;
                    per_block[r].push_back({BlockTuple{c00, c01, c10, c11}, std::move(w)});
                }
            }
        }
    }

    std::map<MultiBlockKey, BigUInt> orbit_map;
    MultiBlockKey cur(sorted_blocks.size());

    auto dfs = [&](auto&& self, size_t r, const BigUInt& cur_w) -> void {
        if (r == sorted_blocks.size()) {
            MultiBlockKey ck = canonical_s3_key(cur);
            auto it = orbit_map.find(ck);
            if (it == orbit_map.end()) orbit_map.emplace(std::move(ck), cur_w);
            else it->second = it->second + cur_w;
            return;
        }
        for (const auto& item : per_block[r]) {
            cur[r] = item.first;
            self(self, r + 1, cur_w * item.second);
        }
    };
    dfs(dfs, 0, BigUInt(1));

    BigUInt total_w(0);
    std::vector<PairOrbit> out;
    out.reserve(orbit_map.size());
    for (const auto& kv : orbit_map) {
        total_w = total_w + kv.second;
        u64 x_rep = 0, y_rep = 0;
        for (size_t r = 0; r < sorted_blocks.size(); ++r) {
            const auto& sb = sorted_blocks[r];
            const auto& cnt = kv.first[r];
            size_t pos = static_cast<size_t>(cnt[0]);
            for (int t = 0; t < cnt[1]; ++t) { y_rep |= (1ULL << sb[pos++]); }
            for (int t = 0; t < cnt[2]; ++t) { x_rep |= (1ULL << sb[pos++]); }
            for (int t = 0; t < cnt[3]; ++t) { x_rep |= (1ULL << sb[pos]); y_rep |= (1ULL << sb[pos]); ++pos; }
        }
        out.push_back({x_rep, y_rep, kv.second});
    }
    BigUInt m_sq = BigUInt(m) * BigUInt(m);
    if (total_w != m_sq) {
        throw std::logic_error("Orbit weight sum != m^2");
    }
    return out;
}

// ============================================================================
// Direct exact full-support tr((D A)^3) mod p (independent of V1's H-orbit)
// ============================================================================

u64 trace_cube_direct_mod_p(
    const std::vector<u64>& d,
    const std::vector<u64>& B, // flat s x s symmetric matrix mod p
    size_t s,
    u64 p,
    std::vector<u64>& W_buf // scratch buffer of size >= s
) {
    // Exact ordered triple decomposition a <= b <= c on support S:
    //   a == b == c (mult 1): d[a]^3 * B[a,a]^3
    //   a == b <  c (mult 3): 3 * d[a]^2 * B[a,a] * sum_{c>a} W[c] * B[a,c]
    //   a <  b == c (mult 3): 3 * d[a] * sum_{b>a} d[b] * W[b] * B[a,b] * B[b,b]
    //   a <  b <  c (mult 6): 6 * d[a] * sum_{b>a} W[b] * sum_{c>b} W[c] * B[b,c]
    // where W[c] = d[c] * B[a,c] mod p.
    // Every prime p < 1.25 * 2^60 => 65 * p^2 < 2^127 < 2^128 (overflow-free u128).
    u64 tr = 0;
    for (size_t a = 0; a < s; ++a) {
        u64 da = d[a];
        if (da == 0) continue;
        const u64* arow = &B[a * s];
        u64 baa = arow[a];
        u64 da2 = mul_mod(da, da, p);
        if (baa != 0) {
            u64 baa2 = mul_mod(baa, baa, p);
            u64 term1 = mul_mod(mul_mod(da2, da, p), mul_mod(baa2, baa, p), p);
            tr += term1;
            if (tr >= p) tr -= p;
        }
        if (a + 1 >= s) continue;

        for (size_t c = a + 1; c < s; ++c) {
            W_buf[c] = mul_mod(d[c], arow[c], p);
        }

        if (baa != 0) {
            u128 acc = 0;
            int cnt = 0;
            for (size_t c = a + 1; c < s; ++c) {
                acc += static_cast<u128>(W_buf[c]) * arow[c];
                if (++cnt == 64) {
                    acc %= p;
                    cnt = 0;
                }
            }
            u64 acc_mod = static_cast<u64>(acc % p);
            u64 coeff = mul_mod(mul_mod(3, da2, p), baa, p);
            tr = (tr + mul_mod(coeff, acc_mod, p)) % p;
        }

        u64 acc_vw = 0;
        u64 acc_lt = 0;
        for (size_t b = a + 1; b < s; ++b) {
            u64 wb = W_buf[b];
            if (wb == 0) continue;
            const u64* brow = &B[b * s];
            u64 bbb = brow[b];
            if (bbb != 0) {
                u64 t = mul_mod(mul_mod(d[b], wb, p), mul_mod(arow[b], bbb, p), p);
                acc_vw += t;
                if (acc_vw >= p) acc_vw -= p;
            }
            if (b + 1 < s) {
                u128 dot = 0;
                int cnt = 0;
                for (size_t c = b + 1; c < s; ++c) {
                    dot += static_cast<u128>(W_buf[c]) * brow[c];
                    if (++cnt == 64) {
                        dot %= p;
                        cnt = 0;
                    }
                }
                u64 dot_mod = static_cast<u64>(dot % p);
                acc_lt = (acc_lt + mul_mod(wb, dot_mod, p)) % p;
            }
        }
        tr = (tr + mul_mod(mul_mod(3, da, p), acc_vw, p)) % p;
        tr = (tr + mul_mod(mul_mod(6, da, p), acc_lt, p)) % p;
    }
    return tr;
}

// ============================================================================
// Multi-threaded CRT evaluation
// ============================================================================

struct ExactCounts {
    BigUInt N_red;
    BigUInt N_blue;
    BigUInt M_denom;
    std::vector<u64> crt_primes;
    u64 check_prime = 0;
};

ExactCounts compute_exact_counts_crt(const Certificate& cert, unsigned num_threads) {
    BigUInt m_big(cert.m);
    BigUInt M_denom = BigUInt::pow_u64(m_big, 6) * BigUInt::pow_u64(cert.denom, 15);
    BigUInt target_prod = M_denom.mul_u64(2);
    auto pr = select_crt_primes_v2(target_prod);
    std::vector<u64> crt_primes = std::move(pr.first);
    u64 check_prime = pr.second;

    std::vector<u64> all_primes = crt_primes;
    all_primes.push_back(check_prime);
    size_t num_p = all_primes.size();

    bool small_denom = (cert.denom < BigUInt(all_primes[0]));

    if (num_threads == 0) {
        num_threads = std::thread::hardware_concurrency();
        if (num_threads == 0) num_threads = 1;
    }

    std::vector<u64> total_red(num_p, 0);
    std::vector<u64> total_blue(num_p, 0);

    if (cert.representation == "cayley_xor") {
        size_t m = static_cast<size_t>(cert.m);
        std::vector<BigUInt> q_blue(m);
        for (size_t z = 0; z < m; ++z) q_blue[z] = cert.denom - cert.q[z];

        // Precompute q mod p for each prime (and non-zero flags)
        std::vector<uint8_t> nz_red(m, 0), nz_blue(m, 0);
        for (size_t z = 0; z < m; ++z) {
            nz_red[z] = cert.q[z].is_zero() ? 0 : 1;
            nz_blue[z] = q_blue[z].is_zero() ? 0 : 1;
        }
        std::vector<std::vector<u64>> q_red_p(num_p, std::vector<u64>(m, 0));
        std::vector<std::vector<u64>> q_blue_p(num_p, std::vector<u64>(m, 0));
        for (size_t pi = 0; pi < num_p; ++pi) {
            u64 p = all_primes[pi];
            for (size_t z = 0; z < m; ++z) {
                q_red_p[pi][z] = small_denom ? cert.q[z].to_u64() : cert.q[z].mod_u64(p);
                q_blue_p[pi][z] = small_denom ? q_blue[z].to_u64() : q_blue[z].mod_u64(p);
            }
        }

        std::vector<PairOrbit> orbits;
        if (cert.has_blocks) {
            orbits = enumerate_gs3_orbits(cert.sorted_blocks, cert.m);
        } else {
            // Direct root-fixed mode using exact S_3 symmetry of (0, x, y)
            std::map<std::pair<u64, u64>, u64> pair_map;
            for (u64 x = 0; x < cert.m; ++x) {
                for (u64 y = 0; y < cert.m; ++y) {
                    u64 xy = x ^ y;
                    std::pair<u64, u64> best = {x, y};
                    best = std::min(best, {y, x});
                    best = std::min(best, {x, xy});
                    best = std::min(best, {xy, x});
                    best = std::min(best, {y, xy});
                    best = std::min(best, {xy, y});
                    pair_map[best] += 1;
                }
            }
            u64 sum_w = 0;
            orbits.reserve(pair_map.size());
            for (const auto& kv : pair_map) {
                sum_w += kv.second;
                orbits.push_back({kv.first.first, kv.first.second, BigUInt(kv.second)});
            }
            if (sum_w != cert.m * cert.m) throw std::logic_error("Direct Cayley pair count mismatch");
        }

        // Precompute orbit weights mod each prime
        std::vector<std::vector<u64>> w_mod(orbits.size(), std::vector<u64>(num_p, 0));
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            for (size_t pi = 0; pi < num_p; ++pi) {
                w_mod[oi][pi] = orbits[oi].weight.mod_u64(all_primes[pi]);
            }
        }

        unsigned workers = std::min<unsigned>(num_threads, static_cast<unsigned>(std::max<size_t>(1, orbits.size())));
        std::atomic<size_t> next_idx(0);
        std::vector<std::vector<u64>> loc_red(workers, std::vector<u64>(num_p, 0));
        std::vector<std::vector<u64>> loc_blue(workers, std::vector<u64>(num_p, 0));

        auto worker_fn = [&](unsigned tid) {
            std::vector<size_t> S;
            std::vector<u64> d_p;
            std::vector<u64> B_mat;
            std::vector<u64> W_buf;
            S.reserve(m);
            d_p.reserve(m);
            W_buf.reserve(m);

            while (true) {
                size_t oi = next_idx.fetch_add(1, std::memory_order_relaxed);
                if (oi >= orbits.size()) break;
                size_t x = static_cast<size_t>(orbits[oi].x);
                size_t y = static_cast<size_t>(orbits[oi].y);
                size_t xy = x ^ y;

                for (int color = 0; color < 2; ++color) {
                    const auto& nz = (color == 0) ? nz_red : nz_blue;
                    if (!nz[x] || !nz[y] || !nz[xy]) continue;

                    S.clear();
                    for (size_t u = 0; u < m; ++u) {
                        if (nz[u] && nz[x ^ u] && nz[y ^ u]) S.push_back(u);
                    }
                    size_t s = S.size();
                    if (s == 0) continue;

                    const auto& q_mod_all = (color == 0) ? q_red_p : q_blue_p;
                    auto& target = (color == 0) ? loc_red[tid] : loc_blue[tid];

                    B_mat.resize(s * s);
                    d_p.resize(s);
                    W_buf.resize(s);

                    if (small_denom) {
                        const auto& qr = q_mod_all[0];
                        for (size_t a = 0; a < s; ++a) {
                            size_t sa = S[a];
                            u64* row = &B_mat[a * s];
                            for (size_t b = 0; b < s; ++b) {
                                row[b] = qr[sa ^ S[b]];
                            }
                        }
                    }

                    for (size_t pi = 0; pi < num_p; ++pi) {
                        u64 p = all_primes[pi];
                        const auto& qp = q_mod_all[pi];
                        u64 tri = mul_mod(mul_mod(qp[x], qp[y], p), qp[xy], p);
                        if (tri == 0) continue;

                        if (!small_denom) {
                            for (size_t a = 0; a < s; ++a) {
                                size_t sa = S[a];
                                u64* row = &B_mat[a * s];
                                for (size_t b = 0; b < s; ++b) {
                                    row[b] = qp[sa ^ S[b]];
                                }
                            }
                        }
                        for (size_t a = 0; a < s; ++a) {
                            size_t u = S[a];
                            d_p[a] = mul_mod(mul_mod(qp[u], qp[x ^ u], p), qp[y ^ u], p);
                        }
                        u64 tr = trace_cube_direct_mod_p(d_p, B_mat, s, p, W_buf);
                        u64 coeff = mul_mod(cert.m % p, w_mod[oi][pi], p);
                        u64 contrib = mul_mod(coeff, mul_mod(tri, tr, p), p);
                        target[pi] = (target[pi] + contrib) % p;
                    }
                }
            }
        };

        std::vector<std::thread> threads;
        for (unsigned t = 1; t < workers; ++t) threads.emplace_back(worker_fn, t);
        worker_fn(0);
        for (auto& th : threads) th.join();

        for (unsigned t = 0; t < workers; ++t) {
            for (size_t pi = 0; pi < num_p; ++pi) {
                u64 p = all_primes[pi];
                total_red[pi] = (total_red[pi] + loc_red[t][pi]) % p;
                total_blue[pi] = (total_blue[pi] + loc_blue[t][pi]) % p;
            }
        }
    } else {
        // symmetric_matrix
        size_t m = static_cast<size_t>(cert.m);
        std::vector<std::vector<uint8_t>> nz_red(m, std::vector<uint8_t>(m, 0));
        std::vector<std::vector<uint8_t>> nz_blue(m, std::vector<uint8_t>(m, 0));
        std::vector<std::vector<std::vector<u64>>> A_red_p(num_p, std::vector<std::vector<u64>>(m, std::vector<u64>(m, 0)));
        std::vector<std::vector<std::vector<u64>>> A_blue_p(num_p, std::vector<std::vector<u64>>(m, std::vector<u64>(m, 0)));

        for (size_t i = 0; i < m; ++i) {
            for (size_t j = 0; j < m; ++j) {
                BigUInt bv = cert.denom - cert.W[i][j];
                nz_red[i][j] = cert.W[i][j].is_zero() ? 0 : 1;
                nz_blue[i][j] = bv.is_zero() ? 0 : 1;
                for (size_t pi = 0; pi < num_p; ++pi) {
                    u64 p = all_primes[pi];
                    A_red_p[pi][i][j] = small_denom ? cert.W[i][j].to_u64() : cert.W[i][j].mod_u64(p);
                    A_blue_p[pi][i][j] = small_denom ? bv.to_u64() : bv.mod_u64(p);
                }
            }
        }

        // Build list of (i, j) pairs with i <= j for balanced parallel scheduling
        std::vector<std::pair<size_t, size_t>> ij_pairs;
        ij_pairs.reserve(m * (m + 1) / 2);
        for (size_t i = 0; i < m; ++i) {
            for (size_t j = i; j < m; ++j) ij_pairs.push_back({i, j});
        }

        unsigned workers = std::min<unsigned>(num_threads, static_cast<unsigned>(std::max<size_t>(1, ij_pairs.size())));
        std::atomic<size_t> next_idx(0);
        std::vector<std::vector<u64>> loc_red(workers, std::vector<u64>(num_p, 0));
        std::vector<std::vector<u64>> loc_blue(workers, std::vector<u64>(num_p, 0));

        auto worker_fn = [&](unsigned tid) {
            std::vector<size_t> S;
            std::vector<u64> d_p;
            std::vector<u64> B_mat;
            std::vector<u64> W_buf;
            S.reserve(m);
            d_p.reserve(m);
            W_buf.reserve(m);

            while (true) {
                size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
                if (idx >= ij_pairs.size()) break;
                size_t i = ij_pairs[idx].first;
                size_t j = ij_pairs[idx].second;

                for (int color = 0; color < 2; ++color) {
                    const auto& nz = (color == 0) ? nz_red : nz_blue;
                    if (!nz[i][j]) continue;
                    const auto& A_all = (color == 0) ? A_red_p : A_blue_p;
                    auto& target = (color == 0) ? loc_red[tid] : loc_blue[tid];

                    for (size_t k = j; k < m; ++k) {
                        if (!nz[i][k] || !nz[j][k]) continue;
                        u64 mult = (i == j && j == k) ? 1ULL : ((i == j || j == k) ? 3ULL : 6ULL);
                        S.clear();
                        for (size_t u = 0; u < m; ++u) {
                            if (nz[i][u] && nz[j][u] && nz[k][u]) S.push_back(u);
                        }
                        size_t s = S.size();
                        if (s == 0) continue;

                        B_mat.resize(s * s);
                        d_p.resize(s);
                        W_buf.resize(s);

                        if (small_denom) {
                            const auto& Ar = A_all[0];
                            for (size_t a = 0; a < s; ++a) {
                                const auto& row_src = Ar[S[a]];
                                u64* row_dst = &B_mat[a * s];
                                for (size_t b = 0; b < s; ++b) row_dst[b] = row_src[S[b]];
                            }
                        }

                        for (size_t pi = 0; pi < num_p; ++pi) {
                            u64 p = all_primes[pi];
                            const auto& Ap = A_all[pi];
                            u64 tri = mul_mod(mul_mod(Ap[i][j], Ap[i][k], p), Ap[j][k], p);
                            if (tri == 0) continue;

                            if (!small_denom) {
                                for (size_t a = 0; a < s; ++a) {
                                    const auto& row_src = Ap[S[a]];
                                    u64* row_dst = &B_mat[a * s];
                                    for (size_t b = 0; b < s; ++b) row_dst[b] = row_src[S[b]];
                                }
                            }
                            for (size_t a = 0; a < s; ++a) {
                                size_t u = S[a];
                                d_p[a] = mul_mod(mul_mod(Ap[i][u], Ap[j][u], p), Ap[k][u], p);
                            }
                            u64 tr = trace_cube_direct_mod_p(d_p, B_mat, s, p, W_buf);
                            u64 contrib = mul_mod(mul_mod(mult, tri, p), tr, p);
                            target[pi] = (target[pi] + contrib) % p;
                        }
                    }
                }
            }
        };

        std::vector<std::thread> threads;
        for (unsigned t = 1; t < workers; ++t) threads.emplace_back(worker_fn, t);
        worker_fn(0);
        for (auto& th : threads) th.join();

        for (unsigned t = 0; t < workers; ++t) {
            for (size_t pi = 0; pi < num_p; ++pi) {
                u64 p = all_primes[pi];
                total_red[pi] = (total_red[pi] + loc_red[t][pi]) % p;
                total_blue[pi] = (total_blue[pi] + loc_blue[t][pi]) % p;
            }
        }
    }

    std::vector<u64> red_crt(total_red.begin(), total_red.end() - 1);
    std::vector<u64> blue_crt(total_blue.begin(), total_blue.end() - 1);
    BigUInt N_red = crt_garner(red_crt, crt_primes);
    BigUInt N_blue = crt_garner(blue_crt, crt_primes);

    if (N_red.mod_u64(check_prime) != total_red.back()) {
        throw std::runtime_error("CRT check-prime MISMATCH for N_red");
    }
    if (N_blue.mod_u64(check_prime) != total_blue.back()) {
        throw std::runtime_error("CRT check-prime MISMATCH for N_blue");
    }
    if (N_red > M_denom || N_blue > M_denom || (N_red + N_blue) > M_denom) {
        throw std::runtime_error("Reconstructed counts outside [0, m^6 * D^15]");
    }

    return {std::move(N_red), std::move(N_blue), std::move(M_denom), std::move(crt_primes), check_prime};
}

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 2);
    for (char c : s) {
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else out.push_back(c);
    }
    return out;
}

} // namespace

int main(int argc, char** argv) {
    bool as_json = false;
    unsigned num_threads = 0;
    std::string path;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--json") {
            as_json = true;
        } else if (a == "--threads" && i + 1 < argc) {
            num_threads = static_cast<unsigned>(std::stoul(argv[++i]));
        } else if (!a.empty() && a[0] == '-') {
            std::cerr << "Unknown option: " << a << "\n";
            return 2;
        } else {
            if (!path.empty()) {
                std::cerr << "Usage: verify_89c_cpp [--json] [--threads N] <certificate.json>\n";
                return 2;
            }
            path = a;
        }
    }

    if (path.empty()) {
        std::cerr << "Usage: verify_89c_cpp [--json] [--threads N] <certificate.json>\n";
        return 2;
    }

    auto t0 = std::chrono::steady_clock::now();
    try {
        std::ifstream ifs(path);
        if (!ifs) throw std::runtime_error("Cannot open file: " + path);
        std::ostringstream ss;
        ss << ifs.rdbuf();
        StrictJsonParser parser(ss.str());
        JsonVal root = parser.parse();
        Certificate cert = validate_certificate(root);

        ExactCounts counts = compute_exact_counts_crt(cert, num_threads);
        BigUInt N_total = counts.N_red + counts.N_blue;
        BigUInt g = BigUInt::gcd(N_total, counts.M_denom);
        auto red_num_qr = N_total.divmod(g);
        auto red_den_qr = counts.M_denom.divmod(g);
        if (!red_num_qr.second.is_zero() || !red_den_qr.second.is_zero()) {
            throw std::logic_error("GCD division non-zero remainder");
        }
        const BigUInt& red_num = red_num_qr.first;
        const BigUInt& red_den = red_den_qr.first;

        auto c6_dp = format_exact_decimal_dp(N_total, counts.M_denom, 30);
        auto f14_dp = format_exact_decimal_dp(N_total.mul_u64(16384ULL), counts.M_denom, 30);

        // Exact cross-multiplied inequalities:
        // 1) c_6(W) rel B1 * 2^-14 <=> N_total * b1.den * 16384 rel b1.num * M_denom
        BigUInt lhs1 = (N_total * cert.b1.den).mul_u64(16384ULL);
        BigUInt rhs1 = cert.b1.num * counts.M_denom;
        bool pass1 = (cert.claimed_relation == "<") ? (lhs1 < rhs1) : (lhs1 <= rhs1);

        // 2) c_6(W) rel B2 <=> N_total * b2.den rel b2.num * M_denom
        BigUInt lhs2 = N_total * cert.b2.den;
        BigUInt rhs2 = cert.b2.num * counts.M_denom;
        bool pass2 = (cert.claimed_relation == "<") ? (lhs2 < rhs2) : (lhs2 <= rhs2);

        bool all_pass = pass1 && pass2;
        auto elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - t0
        ).count();

        if (as_json) {
            std::cout << "{\n"
                      << "  \"status\": \"" << (all_pass ? "PASS" : "FAIL") << "\",\n"
                      << "  \"verifier\": \"V2_cpp17_standalone\",\n"
                      << "  \"label\": \"" << json_escape(cert.label) << "\",\n"
                      << "  \"representation\": \"" << json_escape(cert.representation) << "\",\n"
                      << "  \"m\": " << cert.m << ",\n"
                      << "  \"denom\": " << cert.denom.to_dec() << ",\n"
                      << "  \"N_red\": \"" << counts.N_red.to_dec() << "\",\n"
                      << "  \"N_blue\": \"" << counts.N_blue.to_dec() << "\",\n"
                      << "  \"N_total\": \"" << N_total.to_dec() << "\",\n"
                      << "  \"M_denom\": \"" << counts.M_denom.to_dec() << "\",\n"
                      << "  \"reduced_num\": \"" << red_num.to_dec() << "\",\n"
                      << "  \"reduced_den\": \"" << red_den.to_dec() << "\",\n"
                      << "  \"c6_30dp_trunc\": \"" << c6_dp.first << "\",\n"
                      << "  \"c6_30dp_round\": \"" << c6_dp.second << "\",\n"
                      << "  \"c6_x2p14_30dp_trunc\": \"" << f14_dp.first << "\",\n"
                      << "  \"c6_x2p14_30dp_round\": \"" << f14_dp.second << "\",\n"
                      << "  \"crt_prime_count\": " << counts.crt_primes.size() << ",\n"
                      << "  \"crt_primes\": [";
            for (size_t i = 0; i < counts.crt_primes.size(); ++i) {
                if (i) std::cout << ", ";
                std::cout << "\"" << counts.crt_primes[i] << "\"";
            }
            std::cout << "],\n"
                      << "  \"check_prime\": \"" << counts.check_prime << "\",\n"
                      << "  \"check_prime_ok\": true,\n"
                      << "  \"claimed_relation\": \"" << cert.claimed_relation << "\",\n"
                      << "  \"claimed_factor_2m14_str\": \"" << json_escape(cert.claimed_factor_2m14_str) << "\",\n"
                      << "  \"ineq_factor_2m14\": \"" << (pass1 ? "PASS" : "FAIL") << "\",\n"
                      << "  \"claimed_upper_bound_str\": \"" << json_escape(cert.claimed_upper_bound_str) << "\",\n"
                      << "  \"ineq_upper_bound\": \"" << (pass2 ? "PASS" : "FAIL") << "\",\n"
                      << "  \"elapsed_ms\": " << elapsed_ms << "\n"
                      << "}\n";
        } else {
            std::cout << "STATUS=" << (all_pass ? "PASS" : "FAIL") << "\n"
                      << "VERIFIER=V2_cpp17_standalone\n"
                      << "LABEL=" << cert.label << "\n"
                      << "REPRESENTATION=" << cert.representation << "\n"
                      << "M=" << cert.m << "\n"
                      << "DENOM=" << cert.denom.to_dec() << "\n"
                      << "N_RED=" << counts.N_red.to_dec() << "\n"
                      << "N_BLUE=" << counts.N_blue.to_dec() << "\n"
                      << "N_TOTAL=" << N_total.to_dec() << "\n"
                      << "M_DENOM=" << counts.M_denom.to_dec() << "\n"
                      << "REDUCED_NUM=" << red_num.to_dec() << "\n"
                      << "REDUCED_DEN=" << red_den.to_dec() << "\n"
                      << "C6_30DP_TRUNC=" << c6_dp.first << "\n"
                      << "C6_30DP_ROUND=" << c6_dp.second << "\n"
                      << "C6_X2P14_30DP_TRUNC=" << f14_dp.first << "\n"
                      << "C6_X2P14_30DP_ROUND=" << f14_dp.second << "\n"
                      << "CRT_PRIME_COUNT=" << counts.crt_primes.size() << "\n"
                      << "CHECK_PRIME=" << counts.check_prime << "\n"
                      << "CHECK_PRIME_OK=True\n"
                      << "INEQ_FACTOR_2M14=" << (pass1 ? "PASS" : "FAIL")
                      << " (" << cert.claimed_relation << " " << cert.claimed_factor_2m14_str << " * 2^-14)\n"
                      << "INEQ_UPPER_BOUND=" << (pass2 ? "PASS" : "FAIL")
                      << " (" << cert.claimed_relation << " " << cert.claimed_upper_bound_str << ")\n"
                      << "ELAPSED_MS=" << elapsed_ms << "\n";
        }
        return all_pass ? 0 : 1;
    } catch (const std::exception& ex) {
        if (as_json) {
            std::cout << "{\n  \"status\": \"FAIL\",\n  \"verifier\": \"V2_cpp17_standalone\",\n"
                      << "  \"error\": \"" << json_escape(ex.what()) << "\"\n}\n";
        } else {
            std::cout << "STATUS=FAIL\nVERIFIER=V2_cpp17_standalone\nERROR=" << ex.what() << "\n";
        }
        return 1;
    }
}
