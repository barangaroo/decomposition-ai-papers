// verify_global_cpp.cpp — Independent Clean-Room Zero-Float C++20 Verifier
// Standard library ONLY (zero GMP, zero Boost, zero float/double anywhere in file).
// Independently verifies BOTH:
//   - Theorem A: Exact Global Minimax Optimality of N=4 OBS-F twins h_A^(4), h_B^(4) on R_+^4 over F_1(R^d) (d >= 5)
//   - Theorem B: Unconditional 1D-vs-5D Minimax Separation (Phi_4^(1)(h_1D) <= 62339/2000000 < C_4^{OBS-F})
//
// Compile: clang++ -O3 -std=c++20 -Wall -Wextra -o verify_global_cpp verify_global_cpp.cpp
// Run:     ./verify_global_cpp [certificates_dir]

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

// ============================================================================
// 1. EXACT ARBITRARY-PRECISION SIGNED INTEGER (BASE 10^9)
// ============================================================================
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d;

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) { sign = 0; return; }
        uint64_t u;
        if (v < 0) { sign = -1; u = static_cast<uint64_t>(-(v + 1)) + 1ULL; }
        else { sign = 1; u = static_cast<uint64_t>(v); }
        while (u > 0) {
            d.push_back(static_cast<uint32_t>(u % BASE));
            u /= BASE;
        }
    }

    static BigInt from_string(const std::string& s) {
        if (s.empty()) throw std::runtime_error("Empty integer string");
        size_t pos = 0;
        int sg = 1;
        if (s[pos] == '-') { sg = -1; ++pos; }
        else if (s[pos] == '+') { ++pos; }
        if (pos == s.size()) throw std::runtime_error("Invalid integer: " + s);
        BigInt res;
        for (size_t end = s.size(); end > pos; ) {
            size_t start = (end > pos + 9) ? (end - 9) : pos;
            uint32_t chunk = 0;
            for (size_t i = start; i < end; ++i) {
                if (s[i] < '0' || s[i] > '9') throw std::runtime_error("Bad digit in integer: " + s);
                chunk = chunk * 10U + static_cast<uint32_t>(s[i] - '0');
            }
            res.d.push_back(chunk);
            end = start;
        }
        res.sign = sg;
        res.trim();
        return res;
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }

    bool is_zero() const { return sign == 0; }
    bool is_one() const { return sign == 1 && d.size() == 1 && d[0] == 1; }
    BigInt abs() const { BigInt r = *this; if (r.sign < 0) r.sign = 1; return r; }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return (a.d.size() < b.d.size()) ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0; ) {
            if (a.d[i] != b.d[i]) return (a.d[i] < b.d[i]) ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.sign != b.sign) return (a.sign < b.sign) ? -1 : 1;
        if (a.sign == 0) return 0;
        return a.sign * cmp_abs(a, b);
    }

    bool operator==(const BigInt& o) const { return sign == o.sign && d == o.d; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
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
        // assumes |a| >= |b|
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t v = static_cast<int64_t>(a.d[i]) - borrow - (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0LL);
            if (v < 0) { v += BASE; borrow = 1; } else borrow = 0;
            r.d[i] = static_cast<uint32_t>(v);
        }
        r.sign = 1;
        r.trim();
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
        r.sign = sign * o.sign;
        r.trim();
        return r;
    }

    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a.abs()};
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint64_t bv = b.d[0];
            BigInt q;
            q.d.resize(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0; ) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / bv);
                rem = cur % bv;
            }
            q.sign = 1; q.trim();
            return {q, BigInt(static_cast<int64_t>(rem))};
        }
        // Knuth-style base-10^9 binary search per limb
        BigInt q, rem;
        q.d.assign(a.d.size(), 0);
        BigInt b_abs = b.abs();
        for (size_t i = a.d.size(); i-- > 0; ) {
            if (!rem.is_zero()) {
                rem.d.insert(rem.d.begin(), a.d[i]);
            } else if (a.d[i] != 0) {
                rem.d.push_back(a.d[i]);
                rem.sign = 1;
            }
            if (cmp_abs(rem, b_abs) < 0) continue;
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            // Tight estimate from top limbs
            if (rem.d.size() == b_abs.d.size()) {
                hi = std::min<uint32_t>(BASE - 1, rem.d.back() / b_abs.d.back() + 1);
            } else if (rem.d.size() == b_abs.d.size() + 1) {
                uint64_t top = static_cast<uint64_t>(rem.d.back()) * BASE + rem.d[rem.d.size() - 2];
                uint64_t est = top / b_abs.d.back();
                hi = (est >= BASE) ? (BASE - 1) : static_cast<uint32_t>(est + 1);
                uint64_t est_lo = top / (static_cast<uint64_t>(b_abs.d.back()) + 1ULL);
                lo = (est_lo > 0) ? static_cast<uint32_t>(std::min<uint64_t>(est_lo, BASE - 1)) : 1U;
            }
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = b_abs * BigInt(static_cast<int64_t>(mid));
                int cm = cmp_abs(prod, rem);
                if (cm <= 0) { best = mid; lo = mid + 1; }
                else { if (mid == 0) break; hi = mid - 1; }
            }
            q.d[i] = best;
            rem = sub_abs(rem, b_abs * BigInt(static_cast<int64_t>(best)));
        }
        q.sign = 1; q.trim();
        return {q, rem};
    }

    BigInt operator/(const BigInt& o) const {
        if (is_zero()) return BigInt(0);
        auto [q, r] = divmod_abs(*this, o);
        q.sign = q.is_zero() ? 0 : (sign * o.sign);
        return q;
    }

    BigInt operator%(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        if (!r.is_zero()) r.sign = sign;
        return r;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs(); b = b.abs();
        while (!b.is_zero()) {
            // Fast path when both fit in uint64
            if (a.d.size() <= 2 && b.d.size() <= 2) {
                auto to_u64 = [](const BigInt& x) -> uint64_t {
                    if (x.d.empty()) return 0;
                    if (x.d.size() == 1) return x.d[0];
                    return static_cast<uint64_t>(x.d[1]) * BASE + x.d[0];
                };
                uint64_t ua = to_u64(a), ub = to_u64(b);
                while (ub != 0) { uint64_t t = ua % ub; ua = ub; ub = t; }
                return BigInt(static_cast<int64_t>(ua));
            }
            BigInt r = divmod_abs(a, b).second;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    int64_t to_i64() const {
        if (sign == 0) return 0;
        if (d.size() > 2) throw std::runtime_error("BigInt overflows int64");
        uint64_t u = d[0] + (d.size() == 2 ? static_cast<uint64_t>(d[1]) * BASE : 0ULL);
        return sign < 0 ? -static_cast<int64_t>(u) : static_cast<int64_t>(u);
    }
};

// ============================================================================
// 2. EXACT RATIONAL BigRat
// ============================================================================
struct BigRat {
    BigInt num;
    BigInt den; // always > 0

    BigRat() : num(0), den(1) {}
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(int64_t n, int64_t d_) : num(n), den(d_) { norm(); }
    BigRat(BigInt n, BigInt d_) : num(std::move(n)), den(std::move(d_)) { norm(); }

    void norm() {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
        if (den.sign < 0) { num = -num; den = -den; }
        if (num.is_zero()) { den = BigInt(1); return; }
        if (!den.is_one() && !num.abs().is_one()) {
            BigInt g = BigInt::gcd(num, den);
            if (!g.is_one()) { num = num / g; den = den / g; }
        }
    }

    bool is_zero() const { return num.is_zero(); }
    int sgn() const { return num.sign; }
    BigRat abs() const { return BigRat(num.abs(), den); }
    BigRat operator-() const { BigRat r = *this; r.num = -r.num; return r; }

    BigRat operator+(const BigRat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        if (den == o.den) return BigRat(num + o.num, den);
        return BigRat(num * o.den + o.num * den, den * o.den);
    }
    BigRat operator-(const BigRat& o) const { return *this + (-o); }
    BigRat operator*(const BigRat& o) const {
        if (is_zero() || o.is_zero()) return BigRat(0);
        return BigRat(num * o.num, den * o.den);
    }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat div by zero");
        if (is_zero()) return BigRat(0);
        return BigRat(num * o.den, den * o.num);
    }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return (num * o.den) < (o.num * den); }
    bool operator<=(const BigRat& o) const { return (num * o.den) <= (o.num * den); }
    bool operator>(const BigRat& o) const { return o < *this; }
    bool operator>=(const BigRat& o) const { return o <= *this; }
};

// ============================================================================
// 3. STRICT ZERO-FLOAT JSON PARSER
// ============================================================================
struct JVal {
    enum Type { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } type = J_NULL;
    bool bval = false;
    BigInt ival;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        if (type != J_OBJ) throw std::runtime_error("Expected JSON object for key " + k);
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
    int64_t as_i64() const {
        if (type != J_INT) throw std::runtime_error("Expected JSON int");
        return ival.to_i64();
    }
    BigRat as_rat() const {
        if (type != J_ARR || arr.size() != 2 || arr[0].type != J_INT || arr[1].type != J_INT)
            throw std::runtime_error("Expected JSON rational pair [num, den]");
        if (arr[1].ival.sign <= 0) throw std::runtime_error("Non-positive rational denominator");
        return BigRat(arr[0].ival, arr[1].ival);
    }
};

void audit_json_no_floats(const std::string& raw, const std::string& fname) {
    bool in_str = false, esc = false;
    for (size_t i = 0; i < raw.size(); ++i) {
        char ch = raw[i];
        if (in_str) {
            if (esc) esc = false;
            else if (ch == '\\') esc = true;
            else if (ch == '"') in_str = false;
        } else {
            if (ch == '"') in_str = true;
            else if (ch == '.') throw std::runtime_error("[" + fname + "] Forbidden '.' at byte " + std::to_string(i));
            else if (ch == 'e' || ch == 'E') {
                bool ok = (i >= 3 && raw.substr(i - 3, 4) == "true") || (i >= 4 && raw.substr(i - 4, 5) == "false");
                if (!ok) throw std::runtime_error("[" + fname + "] Forbidden exponent at byte " + std::to_string(i));
            }
        }
    }
}

struct JsonParser {
    const std::string& s;
    size_t p = 0;

    void skip_ws() {
        while (p < s.size() && (s[p] == ' ' || s[p] == '\n' || s[p] == '\r' || s[p] == '\t')) ++p;
    }

    std::string parse_str() {
        if (p >= s.size() || s[p] != '"') throw std::runtime_error("Expected '\"'");
        ++p;
        std::string out;
        while (p < s.size() && s[p] != '"') {
            if (s[p] == '\\') {
                ++p;
                if (p >= s.size()) throw std::runtime_error("Unterminated escape");
                char c = s[p++];
                if (c == 'n') out.push_back('\n');
                else if (c == 't') out.push_back('\t');
                else if (c == 'r') out.push_back('\r');
                else out.push_back(c);
            } else {
                out.push_back(s[p++]);
            }
        }
        if (p >= s.size() || s[p] != '"') throw std::runtime_error("Unterminated string");
        ++p;
        return out;
    }

    JVal parse_val() {
        skip_ws();
        if (p >= s.size()) throw std::runtime_error("Unexpected EOF");
        char c = s[p];
        if (c == '"') { JVal v; v.type = JVal::J_STR; v.sval = parse_str(); return v; }
        if (c == '{') {
            ++p;
            JVal v; v.type = JVal::J_OBJ;
            skip_ws();
            if (p < s.size() && s[p] == '}') { ++p; return v; }
            while (true) {
                skip_ws();
                std::string k = parse_str();
                skip_ws();
                if (p >= s.size() || s[p] != ':') throw std::runtime_error("Expected ':'");
                ++p;
                v.obj.emplace(std::move(k), parse_val());
                skip_ws();
                if (p < s.size() && s[p] == ',') { ++p; continue; }
                if (p < s.size() && s[p] == '}') { ++p; break; }
                throw std::runtime_error("Expected ',' or '}'");
            }
            return v;
        }
        if (c == '[') {
            ++p;
            JVal v; v.type = JVal::J_ARR;
            skip_ws();
            if (p < s.size() && s[p] == ']') { ++p; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                skip_ws();
                if (p < s.size() && s[p] == ',') { ++p; continue; }
                if (p < s.size() && s[p] == ']') { ++p; break; }
                throw std::runtime_error("Expected ',' or ']'");
            }
            return v;
        }
        if (s.compare(p, 4, "true") == 0) { p += 4; JVal v; v.type = JVal::J_BOOL; v.bval = true; return v; }
        if (s.compare(p, 5, "false") == 0) { p += 5; JVal v; v.type = JVal::J_BOOL; v.bval = false; return v; }
        if (s.compare(p, 4, "null") == 0) { p += 4; JVal v; v.type = JVal::J_NULL; return v; }
        size_t st = p;
        if (s[p] == '-') ++p;
        while (p < s.size() && s[p] >= '0' && s[p] <= '9') ++p;
        if (p == st || (p == st + 1 && s[st] == '-')) throw std::runtime_error("Bad JSON token");
        JVal v; v.type = JVal::J_INT; v.ival = BigInt::from_string(s.substr(st, p - st));
        return v;
    }
};

JVal load_exact_json(const std::string& path, const std::string& name) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open file: " + path);
    std::ostringstream ss; ss << in.rdbuf();
    std::string raw = ss.str();
    audit_json_no_floats(raw, name);
    JsonParser parser{raw, 0};
    return parser.parse_val();
}

// ============================================================================
// 4. EXACT NUMBER FIELD K_4 = Q[t]/(t^8 + 22 t^4 - 7) WITH STURM ROOT ISOLATION
// ============================================================================
std::vector<BigRat> poly_trim(std::vector<BigRat> p) {
    while (!p.empty() && p.back().is_zero()) p.pop_back();
    return p;
}

BigRat poly_eval(const std::vector<BigRat>& p, const BigRat& x) {
    BigRat acc(0);
    for (size_t i = p.size(); i-- > 0; ) acc = acc * x + p[i];
    return acc;
}

std::vector<BigRat> poly_rem(std::vector<BigRat> a, std::vector<BigRat> b) {
    a = poly_trim(a); b = poly_trim(b);
    if (b.empty()) throw std::runtime_error("poly_rem by zero");
    while (a.size() >= b.size()) {
        size_t sh = a.size() - b.size();
        BigRat fac = a.back() / b.back();
        for (size_t i = 0; i < b.size(); ++i) a[sh + i] = a[sh + i] - fac * b[i];
        a = poly_trim(a);
    }
    return a;
}

struct K4Field {
    // P(t) = t^8 + 22 t^4 - 7, unique root in (lo, hi)
    std::vector<BigRat> mod;
    BigRat lo, hi;
    int lo_sign = 0;
    std::array<std::pair<BigRat, BigRat>, 8> pow_ivl;

    int pow_bits = 48;

    static BigRat outward_dyadic(const BigRat& r, int bits, bool is_hi) {
        // Compute floor (is_hi=false) or ceil (is_hi=true) of r * 2^bits divided by 2^bits
        // Use pow2 = 2^bits via repeated squaring
        BigInt scale(1);
        for (int i = 0; i < bits; ++i) scale = scale + scale;
        BigInt num = r.num * scale;
        auto [q, rem] = BigInt::divmod_abs(num, r.den);
        if (num.sign < 0) {
            q = -q;
            if (!is_hi && !rem.is_zero()) q = q - BigInt(1);
        } else {
            if (is_hi && !rem.is_zero()) q = q + BigInt(1);
        }
        return BigRat(q, scale);
    }

    void init(const std::vector<BigRat>& mod_in, BigRat lo_in, BigRat hi_in) {
        mod = poly_trim(mod_in);
        if (mod.size() != 9 || mod[8] != BigRat(1) || mod[4] != BigRat(22) || mod[0] != BigRat(-7))
            throw std::runtime_error("Unexpected K_4 minimal polynomial");
        for (int k : {1, 2, 3, 5, 6, 7}) if (!mod[k].is_zero()) throw std::runtime_error("Unexpected K_4 coeff");
        lo = lo_in; hi = hi_in;
        if (!(lo < hi) || poly_eval(mod, lo).is_zero() || poly_eval(mod, hi).is_zero())
            throw std::runtime_error("Invalid Sturm interval");
        std::vector<std::vector<BigRat>> chain;
        chain.push_back(mod);
        std::vector<BigRat> deriv(8);
        for (int i = 1; i <= 8; ++i) deriv[i - 1] = mod[i] * BigRat(i);
        chain.push_back(poly_trim(deriv));
        while (chain.back().size() > 1) {
            auto r = poly_rem(chain[chain.size() - 2], chain.back());
            if (r.empty()) throw std::runtime_error("Modulus not squarefree");
            for (auto& c : r) c = -c;
            chain.push_back(std::move(r));
        }
        auto sc = [&](const BigRat& x) {
            std::vector<int> nz;
            for (const auto& q : chain) {
                int s = poly_eval(q, x).sgn();
                if (s != 0) nz.push_back(s);
            }
            int cnt = 0;
            for (size_t i = 0; i + 1 < nz.size(); ++i) if (nz[i] != nz[i + 1]) ++cnt;
            return cnt;
        };
        if (sc(lo) - sc(hi) != 1) throw std::runtime_error("Sturm root count != 1");
        lo_sign = poly_eval(mod, lo).sgn();
        for (int i = 0; i < 20; ++i) refine();
        update_pows();
    }

    void refine() {
        BigRat mid = (lo + hi) * BigRat(1, 2);
        int sm = poly_eval(mod, mid).sgn();
        if (sm == 0) { lo = hi = mid; }
        else if (sm == lo_sign) lo = mid;
        else hi = mid;
    }

    void update_pows() {
        BigRat lp(1), hp(1);
        for (int k = 0; k < 8; ++k) {
            pow_ivl[k] = {outward_dyadic(lp, pow_bits, false), outward_dyadic(hp, pow_bits, true)};
            lp = lp * lo;
            hp = hp * hi;
        }
    }
};

// Fast common-denominator K_4 element: (sum_{k=0}^7 c[k] * t^k) / den, den > 0
struct K4 {
    std::array<BigInt, 8> c{};
    BigInt den{1};

    K4() = default;
    static K4 zero() { return K4(); }
    static K4 from_rat(const BigRat& r) {
        K4 e; e.c[0] = r.num; e.den = r.den; return e;
    }
    static K4 from_json(const JVal& arr) {
        if (arr.type != JVal::J_ARR || arr.arr.size() != 8) throw std::runtime_error("Expected 8-tuple K4 elem");
        std::array<BigRat, 8> rs;
        BigInt lcm_d(1);
        for (int i = 0; i < 8; ++i) {
            rs[i] = arr.arr[i].as_rat();
            BigInt g = BigInt::gcd(lcm_d, rs[i].den);
            lcm_d = (lcm_d / g) * rs[i].den;
        }
        K4 e; e.den = lcm_d;
        for (int i = 0; i < 8; ++i) e.c[i] = rs[i].num * (lcm_d / rs[i].den);
        e.reduce();
        return e;
    }

    void reduce() {
        if (den.sign < 0) {
            den = -den;
            for (auto& x : c) x = -x;
        }
        bool allz = true;
        for (const auto& x : c) if (!x.is_zero()) { allz = false; break; }
        if (allz) { den = BigInt(1); return; }
        BigInt g = den;
        for (const auto& x : c) {
            if (!x.is_zero()) {
                g = BigInt::gcd(g, x);
                if (g.is_one()) return;
            }
        }
        if (!g.is_one()) {
            den = den / g;
            for (auto& x : c) x = x / g;
        }
    }

    bool is_zero() const {
        for (const auto& x : c) if (!x.is_zero()) return false;
        return true;
    }

    bool operator==(const K4& o) const {
        if (den == o.den) return c == o.c;
        for (int i = 0; i < 8; ++i) if (c[i] * o.den != o.c[i] * den) return false;
        return true;
    }
    bool operator!=(const K4& o) const { return !(*this == o); }

    K4 operator-() const {
        K4 r = *this;
        for (auto& x : r.c) x = -x;
        return r;
    }

    K4 operator+(const K4& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        K4 r;
        if (den == o.den) {
            r.den = den;
            for (int i = 0; i < 8; ++i) r.c[i] = c[i] + o.c[i];
        } else {
            r.den = den * o.den;
            for (int i = 0; i < 8; ++i) r.c[i] = c[i] * o.den + o.c[i] * den;
        }
        r.reduce();
        return r;
    }

    K4 operator-(const K4& o) const { return *this + (-o); }

    K4 mul_rat(const BigRat& q) const {
        if (is_zero() || q.is_zero()) return K4::zero();
        K4 r;
        r.den = den * q.den;
        for (int i = 0; i < 8; ++i) r.c[i] = c[i] * q.num;
        r.reduce();
        return r;
    }

    K4 operator*(const K4& o) const {
        if (is_zero() || o.is_zero()) return K4::zero();
        std::array<BigInt, 15> p{};
        for (int i = 0; i < 8; ++i) {
            if (c[i].is_zero()) continue;
            for (int j = 0; j < 8; ++j) {
                if (o.c[j].is_zero()) continue;
                p[i + j] = p[i + j] + c[i] * o.c[j];
            }
        }
        // Reduce mod t^8 + 22 t^4 - 7: t^(8+k) = 7 t^k - 22 t^(4+k)
        for (int k = 14; k >= 8; --k) {
            if (!p[k].is_zero()) {
                p[k - 4] = p[k - 4] - p[k] * BigInt(22);
                p[k - 8] = p[k - 8] + p[k] * BigInt(7);
                p[k] = BigInt(0);
            }
        }
        K4 r;
        r.den = den * o.den;
        for (int i = 0; i < 8; ++i) r.c[i] = std::move(p[i]);
        r.reduce();
        return r;
    }

    K4 inv(const K4Field& F) const {
        if (is_zero()) throw std::runtime_error("K4 zero inverse");
        std::vector<BigRat> r0 = F.mod;
        std::vector<BigRat> r1(8);
        for (int i = 0; i < 8; ++i) r1[i] = BigRat(c[i], den);
        r1 = poly_trim(r1);
        std::vector<BigRat> s0{BigRat(0)}, s1{BigRat(1)};
        while (!r1.empty()) {
            std::vector<BigRat> rem = r0;
            std::vector<BigRat> q(r0.size() >= r1.size() ? (r0.size() - r1.size() + 1) : 0, BigRat(0));
            while (rem.size() >= r1.size()) {
                size_t sh = rem.size() - r1.size();
                BigRat fac = rem.back() / r1.back();
                q[sh] = q[sh] + fac;
                for (size_t i = 0; i < r1.size(); ++i) rem[sh + i] = rem[sh + i] - fac * r1[i];
                rem = poly_trim(rem);
            }
            std::vector<BigRat> qs1(q.size() + s1.size(), BigRat(0));
            for (size_t i = 0; i < q.size(); ++i)
                if (!q[i].is_zero())
                    for (size_t j = 0; j < s1.size(); ++j)
                        qs1[i + j] = qs1[i + j] + q[i] * s1[j];
            size_t L = std::max(s0.size(), qs1.size());
            std::vector<BigRat> sn(L, BigRat(0));
            for (size_t i = 0; i < L; ++i)
                sn[i] = (i < s0.size() ? s0[i] : BigRat(0)) - (i < qs1.size() ? qs1[i] : BigRat(0));
            r0 = std::move(r1); r1 = std::move(rem);
            s0 = std::move(s1); s1 = poly_trim(sn);
        }
        if (r0.size() != 1 || r0[0].is_zero()) throw std::runtime_error("K4 inverse GCD non-constant");
        std::array<BigRat, 8> rs{};
        for (size_t i = 0; i < s0.size() && i < 8; ++i) rs[i] = s0[i] / r0[0];
        BigInt lcm_d(1);
        for (int i = 0; i < 8; ++i) {
            BigInt g = BigInt::gcd(lcm_d, rs[i].den);
            lcm_d = (lcm_d / g) * rs[i].den;
        }
        K4 res; res.den = lcm_d;
        for (int i = 0; i < 8; ++i) res.c[i] = rs[i].num * (lcm_d / rs[i].den);
        res.reduce();
        return res;
    }

    std::pair<BigRat, BigRat> interval(const K4Field& F) const {
        BigRat lo_s(0), hi_s(0);
        for (int k = 0; k < 8; ++k) {
            if (c[k].sign > 0) {
                BigRat ck(c[k], den);
                lo_s = lo_s + ck * F.pow_ivl[k].first;
                hi_s = hi_s + ck * F.pow_ivl[k].second;
            } else if (c[k].sign < 0) {
                BigRat ck(c[k], den);
                lo_s = lo_s + ck * F.pow_ivl[k].second;
                hi_s = hi_s + ck * F.pow_ivl[k].first;
            }
        }
        return {lo_s, hi_s};
    }

    int sign(K4Field& F) const {
        if (is_zero()) return 0;
        for (int it = 0; it < 256; ++it) {
            BigRat lo_s(0), hi_s(0);
            for (int k = 0; k < 8; ++k) {
                if (c[k].sign > 0) {
                    BigRat ck(c[k], BigInt(1));
                    lo_s = lo_s + ck * F.pow_ivl[k].first;
                    hi_s = hi_s + ck * F.pow_ivl[k].second;
                } else if (c[k].sign < 0) {
                    BigRat ck(c[k], BigInt(1));
                    lo_s = lo_s + ck * F.pow_ivl[k].second;
                    hi_s = hi_s + ck * F.pow_ivl[k].first;
                }
            }
            if (lo_s.sgn() > 0) return 1;
            if (hi_s.sgn() < 0) return -1;
            F.refine();
            F.pow_bits += 16;
            F.update_pows();
        }
        throw std::runtime_error("K4 sign isolation failed");
    }

    K4 abs_val(K4Field& F) const { return (sign(F) < 0) ? -(*this) : *this; }
};

// ============================================================================
// 5. INDEPENDENT PD CHECK VIA SYLVESTER'S CRITERION (EXACT LEADING MINORS > 0)
// ============================================================================
BigRat exact_det_rat(std::vector<std::vector<BigRat>> A) {
    size_t n = A.size();
    BigRat det(1);
    for (size_t k = 0; k < n; ++k) {
        size_t piv = k;
        while (piv < n && A[piv][k].is_zero()) ++piv;
        if (piv == n) return BigRat(0);
        if (piv != k) { std::swap(A[piv], A[k]); det = -det; }
        det = det * A[k][k];
        BigRat inv = BigRat(1) / A[k][k];
        for (size_t i = k + 1; i < n; ++i) {
            if (A[i][k].is_zero()) continue;
            BigRat f = A[i][k] * inv;
            for (size_t j = k + 1; j < n; ++j) A[i][j] = A[i][j] - f * A[k][j];
        }
    }
    return det;
}

void assert_sylvester_pd_rat(const std::vector<std::vector<BigRat>>& M, const std::string& label) {
    size_t n = M.size();
    for (size_t i = 0; i < n; ++i)
        for (size_t j = i + 1; j < n; ++j)
            if (M[i][j] != M[j][i]) throw std::runtime_error(label + ": not symmetric");
    for (size_t k = 1; k <= n; ++k) {
        std::vector<std::vector<BigRat>> sub(k, std::vector<BigRat>(k));
        for (size_t i = 0; i < k; ++i)
            for (size_t j = 0; j < k; ++j) sub[i][j] = M[i][j];
        if (exact_det_rat(sub).sgn() <= 0)
            throw std::runtime_error(label + ": Sylvester leading minor " + std::to_string(k) + " <= 0");
    }
}

// Exact interval-enclosure + AM-GM diagonal-shift PD check via rational Sylvester minors!
// Since |M_ij(theta_4) - mid_ij| <= err_ij, x^T M(theta_4) x >= x^T (mid - diag(row_sum(err))) x.
// Verifying Sylvester's criterion on the pure rational shifted matrix proves M(theta_4) > 0 unconditionally!
void assert_sylvester_pd_k4(const std::vector<std::vector<K4>>& M, K4Field& F, const std::string& label) {
    size_t n = M.size();
    BigRat half(1, 2);
    for (int attempt = 0; attempt < 8; ++attempt) {
        std::vector<std::vector<BigRat>> mid(n, std::vector<BigRat>(n, BigRat(0)));
        std::vector<BigRat> rad(n, BigRat(0));
        for (size_t i = 0; i < n; ++i) {
            for (size_t j = i; j < n; ++j) {
                auto [lo_ij, hi_ij] = M[i][j].interval(F);
                BigRat lo_r = K4Field::outward_dyadic(lo_ij, F.pow_bits, false);
                BigRat hi_r = K4Field::outward_dyadic(hi_ij, F.pow_bits, true);
                BigRat m_ij = (lo_r + hi_r) * half;
                BigRat e_ij = (hi_r - lo_r) * half;
                mid[i][j] = mid[j][i] = m_ij;
                rad[i] = rad[i] + e_ij;
                if (i != j) rad[j] = rad[j] + e_ij;
            }
        }
        for (size_t i = 0; i < n; ++i) mid[i][i] = mid[i][i] - rad[i];
        try {
            assert_sylvester_pd_rat(mid, label);
            return;
        } catch (const std::exception&) {
            for (int r = 0; r < 16; ++r) F.refine();
            F.pow_bits += 16;
            F.update_pows();
        }
    }
    throw std::runtime_error(label + ": K4 interval-Sylvester PD check failed");
}

// ============================================================================
// 6. PEP MATRIX BUILDERS & EXACT PARTITION CHECKER
// ============================================================================
using Mat6K4 = std::array<std::array<K4, 6>, 6>;
using Mat5K4 = std::array<std::array<K4, 5>, 5>;
using PairList = std::vector<std::pair<int, int>>;

PairList all_pairs_6() {
    PairList ps;
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 6; ++j)
            if (i != j) ps.push_back({i, j});
    return ps;
}

std::vector<std::pair<int, int>> q_pairs_5() {
    std::vector<std::pair<int, int>> ps;
    for (int r = 0; r < 5; ++r)
        for (int c = r; c < 5; ++c)
            if (!(r == 0 && c == 0)) ps.push_back({r, c});
    return ps;
}

Mat6K4 make_M_k4(const std::array<K4, 4>& h, int i, int j) {
    K4 zero = K4::zero(), one = K4::from_rat(BigRat(1));
    std::array<std::array<K4, 6>, 6> X{}, G{};
    for (int k = 0; k < 5; ++k) {
        X[k + 1][0] = one;
        for (int m = 0; m < k; ++m) X[k + 1][m + 1] = -h[m];
        G[k + 1][k + 1] = one;
    }
    std::array<K4, 6> dx{}, dg{};
    for (int a = 0; a < 6; ++a) { dx[a] = X[i][a] - X[j][a]; dg[a] = G[i][a] - G[j][a]; }
    Mat6K4 M{};
    BigRat half(1, 2);
    for (int r = 0; r < 6; ++r)
        for (int c = 0; c < 6; ++c)
            M[r][c] = (G[j][r] * dx[c] + dx[r] * G[j][c] + dg[r] * dg[c]).mul_rat(half);
    return M;
}

Mat6K4 make_dM_k4(int m, int i, int j) {
    Mat6K4 M{};
    int ddx = (i >= m + 2 ? -1 : 0) - (j >= m + 2 ? -1 : 0);
    if (ddx != 0 && j >= 1) {
        K4 v = K4::from_rat(BigRat(ddx, 2));
        M[j][m + 1] = M[j][m + 1] + v;
        M[m + 1][j] = M[m + 1][j] + v;
    }
    return M;
}

struct N4Parsed {
    K4Field F;
    std::array<K4, 4> hA, hB;
    K4 C4;
    std::array<K4, 6> wA, wB;
};

N4Parsed verify_dual_grams(const JVal& gram) {
    if (gram.at("schema").sval != "x55-obsf-exact-gram-v1") throw std::runtime_error("Bad gram schema");
    N4Parsed res;
    bool first = true;
    for (const std::string key : {"N4_A", "N4_B"}) {
        const auto& sc = gram.at("schedules").at(key);
        if (sc.at("N").as_i64() != 4) throw std::runtime_error(key + ": N != 4");
        std::vector<BigRat> mod_c;
        for (const auto& p : sc.at("minpoly_coeffs").arr) mod_c.push_back(p.as_rat());
        BigRat lo = sc.at("root_interval").arr[0].as_rat();
        BigRat hi = sc.at("root_interval").arr[1].as_rat();
        if (first) { res.F.init(mod_c, lo, hi); first = false; }
        std::array<K4, 4> h;
        for (int m = 0; m < 4; ++m) {
            h[m] = K4::from_json(sc.at("stepsizes").arr[m]);
            if (h[m].sign(res.F) <= 0) throw std::runtime_error(key + ": non-positive h");
        }
        K4 Cs = K4::from_json(sc.at("rate_C_star"));
        if (Cs.sign(res.F) <= 0) throw std::runtime_error(key + ": non-positive C*");
        const auto& ap_arr = sc.at("active_pairs").arr;
        const auto& lm_arr = sc.at("multipliers_lambda").arr;
        if (ap_arr.size() != lm_arr.size()) throw std::runtime_error(key + ": lambda size mismatch");
        std::set<std::pair<int, int>> seen_p;
        std::vector<std::pair<int, int>> act_p;
        std::vector<K4> lams;
        for (size_t k = 0; k < ap_arr.size(); ++k) {
            int ip = static_cast<int>(ap_arr[k].arr[0].as_i64());
            int jp = static_cast<int>(ap_arr[k].arr[1].as_i64());
            if (ip < 0 || ip >= 6 || jp < 0 || jp >= 6 || ip == jp || !seen_p.insert({ip, jp}).second)
                throw std::runtime_error(key + ": bad active pair");
            act_p.push_back({ip, jp});
            K4 lk = K4::from_json(lm_arr[k]);
            if (lk.sign(res.F) <= 0) throw std::runtime_error(key + ": non-positive lambda");
            lams.push_back(lk);
        }
        std::array<K4, 6> w;
        for (int k = 0; k < 6; ++k) w[k] = K4::from_json(sc.at("rank1_vector_w").arr[k]);
        if (w[5] != K4::from_rat(BigRat(-1))) throw std::runtime_error(key + ": w[5] != -1");
        K4 prod = K4::from_rat(BigRat(1));
        for (int m = 0; m < 4; ++m) prod = prod * (h[m] - K4::from_rat(BigRat(1)));
        if ((prod * prod).mul_rat(BigRat(1, 2)) != Cs || w[0] != prod)
            throw std::runtime_error(key + ": quadratic identity failed");
        for (int node = 0; node < 6; ++node) {
            K4 net = K4::zero();
            for (size_t k = 0; k < act_p.size(); ++k) {
                if (act_p[k].second == node) net = net + lams[k];
                if (act_p[k].first == node) net = net - lams[k];
            }
            K4 exp = (node == 0) ? K4::from_rat(BigRat(-1)) : ((node == 5) ? K4::from_rat(BigRat(1)) : K4::zero());
            if (net != exp) throw std::runtime_error(key + ": flow failed");
        }
        std::vector<Mat6K4> Mact;
        for (auto [ip, jp] : act_p) Mact.push_back(make_M_k4(h, ip, jp));
        for (int r = 0; r < 6; ++r) {
            for (int c = r; c < 6; ++c) {
                K4 lhs = (r == 0 && c == 0) ? Cs : K4::zero();
                for (size_t k = 0; k < act_p.size(); ++k) lhs = lhs + lams[k] * Mact[k][r][c];
                if (lhs != (w[r] * w[c]).mul_rat(BigRat(1, 2)))
                    throw std::runtime_error(key + ": Gram identity failed");
            }
        }
        if (key == "N4_A") { res.hA = h; res.C4 = Cs; res.wA = w; }
        else { res.hB = h; res.wB = w; if (Cs != res.C4) throw std::runtime_error("C4 twin mismatch"); }
    }
    if (res.hB[0] != res.hA[1] || res.hB[1] != res.hA[0] || res.hB[2] != res.hA[2] || res.hB[3] != res.hA[3])
        throw std::runtime_error("N4_B not h0<->h1 twin of N4_A");
    return res;
}

void verify_theorem_b(const JVal& tb, N4Parsed& n4) {
    if (tb.at("schema").sval != "obsf-n4-theorem-b-1d-v1") throw std::runtime_error("Bad Theorem B schema");
    int64_t h_den = tb.at("h_den").as_i64();
    if (h_den <= 0 || tb.at("h_num").arr.size() != 4) throw std::runtime_error("Bad h_1D");
    std::array<BigRat, 4> h;
    for (int m = 0; m < 4; ++m) {
        h[m] = BigRat(tb.at("h_num").arr[m].as_i64(), h_den);
        if (h[m].sgn() <= 0) throw std::runtime_error("Non-positive h_1D");
    }
    BigRat U(tb.at("U_num").as_i64(), tb.at("U_den").as_i64());
    if ((n4.C4 - K4::from_rat(U)).sign(n4.F) <= 0)
        throw std::runtime_error("Theorem B: U is NOT strictly below C_4");

    std::set<std::array<int, 6>> expected, seen;
    std::array<int, 6> perm = {0, 1, 2, 3, 4, 5};
    do {
        int p0 = -1, p1 = -1;
        for (int i = 0; i < 6; ++i) { if (perm[i] == 0) p0 = i; if (perm[i] == 1) p1 = i; }
        if (p0 < p1) expected.insert(perm);
    } while (std::next_permutation(perm.begin(), perm.end()));

    std::array<std::array<BigRat, 6>, 6> X{}, G{};
    X[1][0] = BigRat(1);
    for (int k = 1; k < 6; ++k) {
        G[k][k] = BigRat(1);
        if (k >= 2) {
            X[k] = X[k - 1];
            X[k][k - 1] = X[k][k - 1] - h[k - 2];
        }
    }

    const auto& cells = tb.at("cells").arr;
    if (cells.size() != 360) throw std::runtime_error("Theorem B cell count != 360");
    BigRat half(1, 2);

    for (const auto& cell : cells) {
        std::array<int, 6> pi{};
        for (int i = 0; i < 6; ++i) pi[i] = static_cast<int>(cell.at("pi").arr[i].as_i64());
        if (!expected.count(pi) || !seen.insert(pi).second) throw std::runtime_error("Bad/dup perm in Theorem B");

        std::array<std::array<BigRat, 6>, 11> L{};
        L[0][0] = BigRat(1);
        for (int k = 0; k < 5; ++k) {
            int a = pi[k], b = pi[k + 1];
            for (int j = 0; j < 6; ++j) {
                BigRat dg = G[b][j] - G[a][j];
                BigRat dx = X[b][j] - X[a][j];
                L[1 + 2 * k][j] = dg;
                L[2 + 2 * k][j] = dx - dg;
            }
        }

        const std::string& kind = cell.at("kind").sval;
        if (kind == "farkas") {
            BigInt c0 = cell.at("c0").ival;
            if (c0.sign <= 0 || cell.at("alpha").arr.size() != 10) throw std::runtime_error("Bad Farkas");
            std::array<BigInt, 10> al{};
            for (int a = 0; a < 10; ++a) {
                al[a] = cell.at("alpha").arr[a].ival;
                if (al[a].sign < 0) throw std::runtime_error("Negative Farkas weight");
            }
            for (int j = 0; j < 6; ++j) {
                BigRat s = (j == 0) ? BigRat(c0, BigInt(1)) : BigRat(0);
                for (int a = 0; a < 10; ++a) s = s + L[1 + a][j] * BigRat(al[a], BigInt(1));
                if (!s.is_zero()) throw std::runtime_error("Farkas identity failed");
            }
        } else if (kind == "sos_rlt") {
            int p0 = -1, p5 = -1;
            for (int i = 0; i < 6; ++i) { if (pi[i] == 0) p0 = i; if (pi[i] == 5) p5 = i; }
            std::vector<std::vector<BigRat>> S(6, std::vector<BigRat>(6, BigRat(0)));
            S[0][0] = U;
            if (p5 > p0) {
                for (int k = p0; k < p5; ++k) {
                    int a = pi[k], b = pi[k + 1];
                    for (int r = 0; r < 6; ++r) {
                        BigRat dxr = X[b][r] - X[a][r], dgr = G[b][r] - G[a][r];
                        for (int c = 0; c < 6; ++c) {
                            BigRat dxc = X[b][c] - X[a][c], dgc = G[b][c] - G[a][c];
                            S[r][c] = S[r][c] - (G[b][r] * dxc + dxr * G[b][c] - dgr * dgc) * half;
                        }
                    }
                }
            } else {
                for (int k = p5; k < p0; ++k) {
                    int a = pi[k], b = pi[k + 1];
                    for (int r = 0; r < 6; ++r) {
                        BigRat dxr = X[b][r] - X[a][r], dgr = G[b][r] - G[a][r];
                        for (int c = 0; c < 6; ++c) {
                            BigRat dxc = X[b][c] - X[a][c], dgc = G[b][c] - G[a][c];
                            S[r][c] = S[r][c] - (-G[a][r] * dxc - dxr * G[a][c] - dgr * dgc) * half;
                        }
                    }
                }
            }
            BigInt c_den = cell.at("c_den").ival;
            if (c_den.sign <= 0) throw std::runtime_error("Non-positive c_den");
            for (const auto& t : cell.at("c_terms").arr) {
                int a = static_cast<int>(t.arr[0].as_i64());
                int b = static_cast<int>(t.arr[1].as_i64());
                BigInt num = t.arr[2].ival;
                if (a < 0 || b < a || b > 10 || (a == 0 && b == 0) || num.sign < 0)
                    throw std::runtime_error("Bad RLT term");
                BigRat wt = BigRat(num, c_den) * half;
                for (int r = 0; r < 6; ++r)
                    for (int c = 0; c < 6; ++c)
                        S[r][c] = S[r][c] - wt * (L[a][r] * L[b][c] + L[b][r] * L[a][c]);
            }
            assert_sylvester_pd_rat(S, "TheoremB SOS+RLT cell");
        } else {
            throw std::runtime_error("Unknown Theorem B cell kind: " + kind);
        }
    }
    if (seen != expected) throw std::runtime_error("Theorem B missing permutations");
}

template <int D>
struct BoxD {
    std::array<int64_t, D> lo, hi;
};

template <int D>
void verify_exact_partition(const std::vector<BoxD<D>>& boxes,
                            const std::array<int64_t, D>& rlo,
                            const std::array<int64_t, D>& rhi,
                            const std::string& label) {
    BigInt exp_vol(1), tot_vol(0);
    for (int m = 0; m < D; ++m) exp_vol = exp_vol * BigInt(rhi[m] - rlo[m]);
    for (const auto& b : boxes) {
        BigInt v(1);
        for (int m = 0; m < D; ++m) {
            if (!(rlo[m] <= b.lo[m] && b.lo[m] < b.hi[m] && b.hi[m] <= rhi[m]))
                throw std::runtime_error(label + ": box out of bounds");
            v = v * BigInt(b.hi[m] - b.lo[m]);
        }
        tot_vol = tot_vol + v;
    }
    if (tot_vol != exp_vol) throw std::runtime_error(label + ": exact volume mismatch");

    auto rec = [&](auto&& self, const std::vector<size_t>& idxs,
                   const std::array<int64_t, D>& alo, const std::array<int64_t, D>& ahi) -> void {
        if (idxs.empty()) throw std::runtime_error(label + ": gap detected");
        if (idxs.size() == 1) {
            const auto& b = boxes[idxs[0]];
            if (b.lo != alo || b.hi != ahi) throw std::runtime_error(label + ": single-leaf mismatch");
            return;
        }
        for (int m = 0; m < D; ++m) {
            if ((ahi[m] - alo[m]) % 2 != 0) continue;
            int64_t mid = (alo[m] + ahi[m]) / 2;
            std::vector<size_t> left, right;
            bool clean = true;
            for (size_t id : idxs) {
                if (boxes[id].hi[m] <= mid) left.push_back(id);
                else if (boxes[id].lo[m] >= mid) right.push_back(id);
                else { clean = false; break; }
            }
            if (clean && !left.empty() && !right.empty()) {
                auto ahi1 = ahi; ahi1[m] = mid;
                auto alo2 = alo; alo2[m] = mid;
                self(self, left, alo, ahi1);
                self(self, right, alo2, ahi);
                return;
            }
        }
        throw std::runtime_error(label + ": failed dyadic split (overlap/gap)");
    };
    std::vector<size_t> all_idx(boxes.size());
    for (size_t i = 0; i < boxes.size(); ++i) all_idx[i] = i;
    rec(rec, all_idx, rlo, rhi);
}

BigRat verify_global_boxes(const JVal& bulk, const JVal& intb, N4Parsed& n4) {
    if (bulk.at("schema").sval != "x55-obsf-n4-compact-cover-v1") throw std::runtime_error("Bad bulk schema");
    if (intb.at("schema").sval != "obsf-n4-theorem-a-interior-boxes-v1") throw std::runtime_error("Bad interior schema");
    BigRat q_star = bulk.at("threshold_q_star").as_rat();
    if (q_star != intb.at("threshold_q_star").as_rat()) throw std::runtime_error("q_star mismatch");
    if ((K4::from_rat(q_star) - n4.C4).sign(n4.F) <= 0) throw std::runtime_error("q_star <= C_4");

    BigRat rho = intb.at("rho").as_rat();
    if (rho.sgn() <= 0) throw std::runtime_error("rho <= 0");
    if (((n4.hA[0] - n4.hB[0]).abs_val(n4.F) - K4::from_rat(rho * BigRat(2))).sign(n4.F) <= 0)
        throw std::runtime_error("Collar balls not disjoint");

    int64_t b_scale = bulk.at("coord_scale_denom").as_i64();
    int64_t i_scale = intb.at("coord_scale_denom").as_i64();
    if (b_scale != 8 || i_scale != 256) throw std::runtime_error("Unexpected cover scales");
    int64_t mul = i_scale / b_scale;

    std::vector<BoxD<4>> all_b;
    for (const auto& lf : bulk.at("certified_leaves").arr) {
        BoxD<4> bx;
        for (int m = 0; m < 4; ++m) { bx.lo[m] = lf.at("lo8").arr[m].as_i64() * mul; bx.hi[m] = lf.at("hi8").arr[m].as_i64() * mul; }
        all_b.push_back(bx);
    }
    for (const auto& lf : intb.at("rank5_boxes").arr) {
        BoxD<4> bx;
        for (int m = 0; m < 4; ++m) { bx.lo[m] = lf.at("lo256").arr[m].as_i64(); bx.hi[m] = lf.at("hi256").arr[m].as_i64(); }
        all_b.push_back(bx);
    }
    for (const auto& lf : intb.at("collar_A_boxes").arr) {
        BoxD<4> bx;
        for (int m = 0; m < 4; ++m) { bx.lo[m] = lf.at("lo256").arr[m].as_i64(); bx.hi[m] = lf.at("hi256").arr[m].as_i64(); }
        all_b.push_back(bx);
    }
    for (const auto& lf : intb.at("collar_B_boxes").arr) {
        BoxD<4> bx;
        for (int m = 0; m < 4; ++m) { bx.lo[m] = lf.at("lo256").arr[m].as_i64(); bx.hi[m] = lf.at("hi256").arr[m].as_i64(); }
        all_b.push_back(bx);
    }
    verify_exact_partition<4>(all_b, {0, 0, 0, 0}, {4096 * i_scale, 4096 * i_scale, 4096 * i_scale, 4096 * i_scale}, "Global [0,4096]^4");

    // Verify 5,679 bulk 1D leaves
    std::vector<BigRat> mu_bank;
    for (const auto& x : bulk.at("mu_bank").arr) {
        BigRat mu = x.as_rat();
        if (mu.sgn() <= 0 || mu > BigRat(1)) throw std::runtime_error("Bad mu");
        mu_bank.push_back(mu);
    }
    std::vector<std::pair<BigRat, BigRat>> ab_bank;
    for (const auto& x : bulk.at("ab_huber_bank").arr) {
        BigRat a = x.arr[0].as_rat(), b = x.arr[1].as_rat();
        if (a.sgn() <= 0 || b.sgn() <= 0) throw std::runtime_error("Bad (a,b)");
        ab_bank.push_back({a, b});
    }
    BigRat S_cap = (BigRat(1) / (BigRat(2) * q_star) - BigRat(1)) * BigRat(1, 2);
    for (const auto& lf : bulk.at("certified_leaves").arr) {
        std::array<BigRat, 4> lo, hi;
        for (int m = 0; m < 4; ++m) { lo[m] = BigRat(lf.at("lo8").arr[m].as_i64(), b_scale); hi[m] = BigRat(lf.at("hi8").arr[m].as_i64(), b_scale); }
        const auto& w = lf.at("w");
        const std::string& wt = w.at("type").sval;
        if (wt == "sym_huber") {
            if (hi[0] + hi[1] + hi[2] + hi[3] > S_cap) throw std::runtime_error("sym_huber failed");
        } else if (wt == "asym_huber") {
            int m = static_cast<int>(w.at("m").as_i64());
            if (lo[m] <= BigRat(1)) throw std::runtime_error("asym_huber lo<=1");
            BigRat sp(0), sq(0);
            for (int k = 0; k < m; ++k) sp = sp + hi[k];
            for (int k = m + 1; k < 4; ++k) sq = sq + hi[k];
            BigRat lhs = (lo[m] - BigRat(1)) * (lo[m] - BigRat(1));
            BigRat rhs = BigRat(2) * q_star * (BigRat(1) + sp) * (BigRat(1) + sp) * (BigRat(1) + BigRat(2) * sq);
            if (lhs < rhs) throw std::runtime_error("asym_huber failed");
        } else if (wt == "quad") {
            BigRat mu = mu_bank[static_cast<size_t>(w.at("mu_idx").as_i64())];
            BigRat inv_mu = BigRat(1) / mu;
            BigRat vq = mu * BigRat(1, 2);
            for (int m = 0; m < 4; ++m) {
                if (lo[m] <= inv_mu && inv_mu <= hi[m]) throw std::runtime_error("quad straddles");
                BigRat d1 = (BigRat(1) - mu * lo[m]).abs();
                BigRat d2 = (BigRat(1) - mu * hi[m]).abs();
                BigRat dm = (d1 < d2) ? d1 : d2;
                vq = vq * dm * dm;
            }
            if (vq < q_star) throw std::runtime_error("quad < q_star");
        } else if (wt == "ab_huber") {
            auto [af, bf] = ab_bank[static_cast<size_t>(w.at("ab_idx").as_i64())];
            BigRat xl(1), xh(1);
            for (int m = 0; m < 4; ++m) {
                std::vector<BigRat> cands{xl, xh};
                if (xl <= -bf && -bf <= xh) cands.push_back(-bf);
                if (xl <= af && af <= xh) cands.push_back(af);
                bool init = false;
                BigRat nlo, nhi;
                for (const auto& u : cands) {
                    BigRat gu = (u <= -bf) ? -bf : ((u >= af) ? af : u);
                    for (const BigRat& hm : {lo[m], hi[m]}) {
                        BigRat v = u - hm * gu;
                        if (!init) { nlo = nhi = v; init = true; }
                        else { if (v < nlo) nlo = v; if (v > nhi) nhi = v; }
                    }
                }
                xl = nlo; xh = nhi;
            }
            BigRat xw = (xl.sgn() > 0) ? xl : ((xh.sgn() < 0) ? xh : BigRat(0));
            BigRat fx = (xw <= -bf) ? (-bf * xw - bf * bf * BigRat(1, 2))
                                    : ((xw >= af) ? (af * xw - af * af * BigRat(1, 2)) : (xw * xw * BigRat(1, 2)));
            if (fx < q_star) throw std::runtime_error("ab_huber < q_star");
        } else throw std::runtime_error("Unknown bulk witness");
    }

    // Verify all 3,592 Rank-<=5 PEP boxes using Sylvester's criterion + full dense M_{ij}(hc)
    const auto pairs = all_pairs_6();
    const auto qps = q_pairs_5();
    BigRat half(1, 2);
    for (size_t bi = 0; bi < intb.at("rank5_boxes").arr.size(); ++bi) {
        const auto& bx = intb.at("rank5_boxes").arr[bi];
        std::array<BigRat, 4> hc, delta;
        for (int m = 0; m < 4; ++m) {
            int64_t l = bx.at("lo256").arr[m].as_i64();
            int64_t h = bx.at("hi256").arr[m].as_i64();
            hc[m] = BigRat(l + h, 2 * i_scale);
            delta[m] = BigRat(h - l, 2 * i_scale);
        }
        int piv = static_cast<int>(bx.at("piv").as_i64());
        if (piv < 1 || piv > 5) throw std::runtime_error("Bad piv");
        int64_t v_den = bx.at("v_den").as_i64();
        int64_t den = bx.at("den").as_i64();
        if (v_den <= 0 || den <= 0) throw std::runtime_error("Bad box den");

        std::vector<std::vector<BigRat>> Q(5, std::vector<BigRat>(5, BigRat(0)));
        Q[0][0] = BigRat(1);
        for (size_t qi = 0; qi < 14; ++qi) {
            auto [r, c] = qps[qi];
            BigRat v(bx.at("Q_num").arr[qi].as_i64(), den);
            Q[r][c] = Q[c][r] = v;
        }
        assert_sylvester_pd_rat(Q, "Rank5 box Q");

        // Build U_v (6x5)
        std::array<std::array<BigRat, 5>, 6> U{};
        int ci = 0;
        for (int r = 0; r < 6; ++r) {
            if (r == piv) continue;
            U[r][ci] = BigRat(1);
            U[piv][ci] = BigRat(-bx.at("v_num").arr[ci].as_i64(), v_den);
            ++ci;
        }
        std::array<std::array<BigRat, 5>, 6> UQ{};
        for (int r = 0; r < 6; ++r)
            for (int c = 0; c < 5; ++c)
                for (int k = 0; k < 5; ++k) UQ[r][c] = UQ[r][c] + U[r][k] * Q[k][c];
        std::array<std::array<BigRat, 6>, 6> P{};
        for (int r = 0; r < 6; ++r)
            for (int c = 0; c < 6; ++c)
                for (int k = 0; k < 5; ++k) P[r][c] = P[r][c] + UQ[r][k] * U[c][k];
        if (P[0][0] != BigRat(1)) throw std::runtime_error("P[0][0] != 1");

        std::array<BigRat, 6> f{};
        std::array<std::array<BigRat, 4>, 6> g{};
        for (int i = 0; i < 5; ++i) {
            f[i + 1] = BigRat(bx.at("f_num").arr[i].as_i64(), den);
            for (int m = 0; m < 4; ++m) g[i + 1][m] = BigRat(bx.at("g_num").arr[i].arr[m].as_i64(), den);
        }
        BigRat omin = f[5];
        for (int m = 0; m < 4; ++m) omin = omin - delta[m] * g[5][m].abs();
        if (omin < q_star) throw std::runtime_error("Rank5 box obj < q_star");

        // Build X(hc) and G directly
        std::array<std::array<BigRat, 6>, 6> X{}, G{};
        for (int k = 0; k < 5; ++k) {
            X[k + 1][0] = BigRat(1);
            for (int m = 0; m < k; ++m) X[k + 1][m + 1] = -hc[m];
            G[k + 1][k + 1] = BigRat(1);
        }
        for (auto [i, j] : pairs) {
            // <M_{ij}(hc), P> directly from dx, dg!
            BigRat dotM(0);
            if (j >= 1) {
                for (int a = 0; a < 6; ++a) dotM = dotM + (X[i][a] - X[j][a]) * P[j][a];
            }
            BigRat dg2 = (i >= 1 ? P[i][i] : BigRat(0)) + (j >= 1 ? P[j][j] : BigRat(0))
                         - ((i >= 1 && j >= 1) ? BigRat(2) * P[i][j] : BigRat(0));
            BigRat c0 = f[i] - f[j] - (dotM + half * dg2);
            BigRat lip(0);
            for (int m = 0; m < 4; ++m) {
                int ddx = (i >= m + 2 ? -1 : 0) - (j >= m + 2 ? -1 : 0);
                BigRat dd = (ddx != 0 && j >= 1) ? BigRat(ddx) * P[j][m + 1] : BigRat(0);
                lip = lip + delta[m] * (g[i][m] - g[j][m] - dd).abs();
            }
            if ((c0 - lip).sgn() < 0) throw std::runtime_error("Rank5 box pair slack < 0");
        }
    }

    // Verify Collar A and Collar B box containment in exact K_4
    auto check_collar_boxes = [&](const JVal& arr, const std::array<K4, 4>& hs, const std::string& lbl) {
        for (const auto& b : arr.arr) {
            for (int m = 0; m < 4; ++m) {
                BigRat lr(b.at("lo256").arr[m].as_i64(), i_scale);
                BigRat hr(b.at("hi256").arr[m].as_i64(), i_scale);
                if (!(lr < hr)) throw std::runtime_error(lbl + ": empty box");
                if ((K4::from_rat(lr + rho) - hs[m]).sign(n4.F) < 0) throw std::runtime_error(lbl + ": lo outside ball");
                if ((hs[m] + K4::from_rat(rho - hr)).sign(n4.F) < 0) throw std::runtime_error(lbl + ": hi outside ball");
            }
        }
    };
    check_collar_boxes(intb.at("collar_A_boxes"), n4.hA, "Collar_A");
    check_collar_boxes(intb.at("collar_B_boxes"), n4.hB, "Collar_B");
    return rho;
}

void verify_collars(const JVal& col_data, N4Parsed& n4, const BigRat& expected_rho) {
    if (col_data.at("schema").sval != "obsf-n4-theorem-a-collars-v1") throw std::runtime_error("Bad collar schema");
    BigRat rho = col_data.at("rho").as_rat();
    if (rho != expected_rho) throw std::runtime_error("Collar rho mismatch");
    int64_t fscale = col_data.at("face_scale").as_i64();
    if (fscale != 32) throw std::runtime_error("Bad face_scale");

    const auto pairs = all_pairs_6();
    const auto qps = q_pairs_5();

    for (const std::string key : {"N4_A", "N4_B"}) {
        const auto& hs = (key == "N4_A") ? n4.hA : n4.hB;
        const auto& ws = (key == "N4_A") ? n4.wA : n4.wB;
        const auto& col = col_data.at("collars").at(key);
        if (col.at("rho").as_rat() != rho) throw std::runtime_error(key + ": rho mismatch");

        // Build U_w (6x5)
        std::array<std::array<K4, 5>, 6> Uw{};
        for (int i = 0; i < 5; ++i) Uw[i][i] = K4::from_rat(BigRat(1));
        for (int c = 0; c < 5; ++c) Uw[5][c] = ws[c];

        auto conj_Uw = [&](const Mat6K4& M) {
            std::array<std::array<K4, 5>, 6> MU{};
            for (int a = 0; a < 6; ++a)
                for (int c = 0; c < 5; ++c)
                    for (int b = 0; b < 6; ++b)
                        if (!M[a][b].is_zero() && !Uw[b][c].is_zero())
                            MU[a][c] = MU[a][c] + M[a][b] * Uw[b][c];
            Mat5K4 R{};
            for (int r = 0; r < 5; ++r)
                for (int c = 0; c < 5; ++c)
                    for (int a = 0; a < 6; ++a)
                        if (!Uw[a][r].is_zero() && !MU[a][c].is_zero())
                            R[r][c] = R[r][c] + Uw[a][r] * MU[a][c];
            return R;
        };

        std::vector<Mat5K4> Mq0(30);
        std::array<std::vector<Mat5K4>, 4> dMq;
        for (int m = 0; m < 4; ++m) dMq[m].resize(30);
        for (size_t p = 0; p < 30; ++p) {
            Mq0[p] = conj_Uw(make_M_k4(hs, pairs[p].first, pairs[p].second));
            for (int m = 0; m < 4; ++m)
                dMq[m][p] = conj_Uw(make_dM_k4(m, pairs[p].first, pairs[p].second));
        }

        std::array<K4, 18> x_part;
        for (int i = 0; i < 18; ++i) x_part[i] = K4::from_json(col.at("x_part").arr[i]);
        std::vector<std::array<K4, 18>> basis;
        for (const auto& bv : col.at("basis").arr) {
            std::array<K4, 18> v;
            for (int i = 0; i < 18; ++i) v[i] = K4::from_json(bv.arr[i]);
            basis.push_back(v);
        }

        const auto& cones = col.at("cones").arr;
        // 1. Exact 3D octree partition of ALL 8 faces of partial[-1, 1]^4
        for (int jc = 0; jc < 4; ++jc) {
            std::array<int, 3> om{};
            int oi = 0;
            for (int m = 0; m < 4; ++m) if (m != jc) om[oi++] = m;
            for (int sig : {-1, 1}) {
                std::vector<BoxD<3>> fbs;
                for (const auto& cn : cones) {
                    if (cn.at("jc").as_i64() == jc && cn.at("sig").as_i64() == sig) {
                        int64_t a32 = cn.at("a32").as_i64();
                        if (cn.at("u32").arr[jc].as_i64() != sig * fscale || a32 <= 0)
                            throw std::runtime_error(key + ": bad cone face coord");
                        BoxD<3> b;
                        for (int k = 0; k < 3; ++k) {
                            int64_t uk = cn.at("u32").arr[om[k]].as_i64();
                            b.lo[k] = uk - a32; b.hi[k] = uk + a32;
                        }
                        fbs.push_back(b);
                    }
                }
                verify_exact_partition<3>(fbs, {-fscale, -fscale, -fscale}, {fscale, fscale, fscale}, key + " face");
            }
        }

        auto dot_k4 = [](const Mat5K4& A, const std::vector<std::vector<K4>>& B) {
            K4 acc = K4::zero();
            for (int r = 0; r < 5; ++r)
                for (int c = 0; c < 5; ++c)
                    if (!A[r][c].is_zero() && !B[r][c].is_zero()) acc = acc + A[r][c] * B[r][c];
            return acc;
        };
        auto dot_k4_rat = [](const Mat5K4& A, const std::vector<std::vector<BigRat>>& B) {
            K4 acc = K4::zero();
            for (int r = 0; r < 5; ++r)
                for (int c = 0; c < 5; ++c)
                    if (!A[r][c].is_zero() && !B[r][c].is_zero()) acc = acc + A[r][c].mul_rat(B[r][c]);
            return acc;
        };

        // Precompute linear projections onto Q_part and Q_basis[k] (0 K4*K4 muls per cone!)
        size_t nb = basis.size();
        auto vec18_to_Q = [&](const std::array<K4, 18>& v, bool has_q00) {
            std::vector<std::vector<K4>> Q(5, std::vector<K4>(5, K4::zero()));
            if (has_q00) Q[0][0] = K4::from_rat(BigRat(1));
            for (size_t qi = 0; qi < 14; ++qi) {
                auto [r, c] = qps[qi];
                Q[r][c] = Q[c][r] = v[4 + qi];
            }
            return Q;
        };
        auto Q_part = vec18_to_Q(x_part, true);
        std::vector<std::vector<std::vector<K4>>> Q_bas(nb);
        for (size_t k = 0; k < nb; ++k) Q_bas[k] = vec18_to_Q(basis[k], false);
        std::vector<K4> dot_M0_part(30);
        std::vector<std::vector<K4>> dot_M0_bas(30, std::vector<K4>(nb));
        std::array<std::vector<K4>, 4> dot_dM_part;
        std::array<std::vector<std::vector<K4>>, 4> dot_dM_bas;
        for (int m = 0; m < 4; ++m) {
            dot_dM_part[m].resize(30);
            dot_dM_bas[m].assign(30, std::vector<K4>(nb));
        }
        for (size_t p = 0; p < 30; ++p) {
            dot_M0_part[p] = dot_k4(Mq0[p], Q_part);
            for (size_t k = 0; k < nb; ++k) dot_M0_bas[p][k] = dot_k4(Mq0[p], Q_bas[k]);
            for (int m = 0; m < 4; ++m) {
                dot_dM_part[m][p] = dot_k4(dMq[m][p], Q_part);
                for (size_t k = 0; k < nb; ++k) dot_dM_bas[m][p][k] = dot_k4(dMq[m][p], Q_bas[k]);
            }
        }

        // 2. Verify EVERY cone in exact K_4!
        for (size_t ci = 0; ci < cones.size(); ++ci) {
            const auto& cn = cones[ci];
            int jc = static_cast<int>(cn.at("jc").as_i64());
            int64_t a32 = cn.at("a32").as_i64();
            int64_t den = cn.at("den").as_i64();
            if (den <= 0) throw std::runtime_error("Non-positive cone den");
            std::array<BigRat, 4> u_fr;
            for (int m = 0; m < 4; ++m) u_fr[m] = BigRat(cn.at("u32").arr[m].as_i64(), fscale);
            BigRat alpha_fr(a32, fscale);
            std::array<int, 3> om{};
            int oi = 0; for (int m = 0; m < 4; ++m) if (m != jc) om[oi++] = m;

            std::vector<std::vector<BigRat>> Q1(5, std::vector<BigRat>(5, BigRat(0)));
            Q1[0][0] = BigRat(1);
            for (size_t qi = 0; qi < 14; ++qi) {
                auto [r, c] = qps[qi];
                Q1[r][c] = Q1[c][r] = BigRat(cn.at("Q1_num").arr[qi].as_i64(), den);
            }
            assert_sylvester_pd_rat(Q1, key + " cone Q1");

            std::array<BigRat, 6> fe{}, phi{};
            std::array<std::array<BigRat, 3>, 6> gam{};
            for (int i = 0; i < 5; ++i) {
                fe[i + 1] = BigRat(cn.at("fe_num").arr[i].as_i64(), den);
                phi[i + 1] = BigRat(cn.at("phi_num").arr[i].as_i64(), den);
                for (int ko = 0; ko < 3; ++ko) gam[i + 1][ko] = BigRat(cn.at("gam_num").arr[i].arr[ko].as_i64(), den);
            }
            BigRat abs_g5 = gam[5][0].abs() + gam[5][1].abs() + gam[5][2].abs();
            if ((K4::from_rat(fe[5] + phi[5] - alpha_fr * abs_g5) - n4.C4).sign(n4.F) <= 0)
                throw std::runtime_error(key + " cone obj tau=0 <= 0");
            if ((K4::from_rat(fe[5] - alpha_fr * abs_g5) - n4.C4).sign(n4.F) <= 0)
                throw std::runtime_error(key + " cone obj tau=1 <= 0");

            std::vector<BigRat> beta(nb);
            if (cn.at("beta_num").arr.size() != nb) throw std::runtime_error("beta size mismatch");
            std::array<K4, 18> xv = x_part;
            for (size_t k = 0; k < nb; ++k) {
                beta[k] = BigRat(cn.at("beta_num").arr[k].as_i64(), den);
                if (!beta[k].is_zero()) {
                    for (int i = 0; i < 18; ++i) xv[i] = xv[i] + basis[k][i].mul_rat(beta[k]);
                }
            }
            std::array<K4, 6> fb{K4::zero(), xv[0], xv[1], xv[2], xv[3], n4.C4};
            std::vector<std::vector<K4>> Q0(5, std::vector<K4>(5, K4::zero()));
            Q0[0][0] = K4::from_rat(BigRat(1));
            for (size_t qi = 0; qi < 14; ++qi) {
                auto [r, c] = qps[qi];
                Q0[r][c] = Q0[c][r] = xv[4 + qi];
            }
            assert_sylvester_pd_k4(Q0, n4.F, key + " cone Q0");

            for (size_t p = 0; p < 30; ++p) {
                int i = pairs[p].first, j = pairs[p].second;
                K4 m0_q0 = dot_M0_part[p];
                for (size_t k = 0; k < nb; ++k)
                    if (!beta[k].is_zero()) m0_q0 = m0_q0 + dot_M0_bas[p][k].mul_rat(beta[k]);
                K4 c0 = fb[i] - fb[j] - m0_q0;
                if (c0.sign(n4.F) < 0) throw std::runtime_error(key + " cone C0 < 0");

                std::array<K4, 4> dm_q0{}, dm_q1{};
                for (int m = 0; m < 4; ++m) {
                    K4 v0 = dot_dM_part[m][p];
                    for (size_t k = 0; k < nb; ++k)
                        if (!beta[k].is_zero()) v0 = v0 + dot_dM_bas[m][p][k].mul_rat(beta[k]);
                    dm_q0[m] = std::move(v0);
                    dm_q1[m] = dot_k4_rat(dMq[m][p], Q1);
                }
                K4 m0_q1 = dot_k4_rat(Mq0[p], Q1);
                K4 mend_q0 = m0_q0, mend_q1 = m0_q1;
                for (int m = 0; m < 4; ++m) {
                    if (u_fr[m].is_zero()) continue;
                    BigRat sc = rho * u_fr[m];
                    mend_q0 = mend_q0 + dm_q0[m].mul_rat(sc);
                    mend_q1 = mend_q1 + dm_q1[m].mul_rat(sc);
                }
                K4 slb = K4::zero(), sle = K4::zero();
                for (int ko = 0; ko < 3; ++ko) {
                    int k = om[ko];
                    K4 dg = K4::from_rat(gam[i][ko] - gam[j][ko]);
                    K4 lb = dg - dm_q0[k].mul_rat(rho);
                    K4 le = dg - dm_q1[k].mul_rat(rho);
                    slb = slb + lb.abs_val(n4.F);
                    sle = sle + le.abs_val(n4.F);
                }
                K4 b1 = fb[i] - fb[j] + K4::from_rat(fe[i] - fe[j] + phi[i] - phi[j])
                        - mend_q0 - m0_q1 - slb.mul_rat(alpha_fr);
                if (b1.sign(n4.F) <= 0) throw std::runtime_error(key + " cone B1 <= 0");
                K4 b2 = K4::from_rat(fe[i] - fe[j]) - mend_q1 - sle.mul_rat(alpha_fr);
                if (b2.sign(n4.F) <= 0) throw std::runtime_error(key + " cone B2 <= 0");
            }
        }
    }
}

int run_mutations(const JVal& gram, const JVal& bulk, const JVal& intb, const JVal& col, const JVal& tb,
                  N4Parsed& n4, const BigRat& rho) {
    int caught = 0;
    auto must_fail = [&](const std::string& name, auto fn) {
        try { fn(); }
        catch (const std::exception&) { ++caught; return; }
        throw std::runtime_error("MUTATION NOT REJECTED: " + name);
    };
    must_fail("M01_radix", []() { audit_json_no_floats("{\"x\": 0.1}", "t.json"); });
    must_fail("M02_sci", []() { audit_json_no_floats("{\"x\": 1e-3}", "t.json"); });
    must_fail("M03_lower_C4", [&]() {
        JVal g = gram; g.obj["schedules"].obj["N4_A"].obj["rate_C_star"].arr[0].arr[0].ival =
            g.obj["schedules"].obj["N4_A"].obj["rate_C_star"].arr[0].arr[0].ival - BigInt(1);
        verify_dual_grams(g);
    });
    must_fail("M04_tb_U_above_C4", [&]() {
        JVal t = tb; t.obj["U_num"].ival = BigInt(62340);
        verify_theorem_b(t, n4);
    });
    must_fail("M05_tb_drop_cell", [&]() {
        JVal t = tb; t.obj["cells"].arr.pop_back();
        verify_theorem_b(t, n4);
    });
    must_fail("M06_tb_neg_rlt", [&]() {
        JVal t = tb;
        for (auto& c : t.obj["cells"].arr) {
            if (c.obj["kind"].sval == "sos_rlt") { c.obj["c_terms"].arr[0].arr[2].ival = BigInt(-1); break; }
        }
        verify_theorem_b(t, n4);
    });
    must_fail("M07_drop_rank5_box", [&]() {
        JVal ib = intb; ib.obj["rank5_boxes"].arr.pop_back();
        verify_global_boxes(bulk, ib, n4);
    });
    must_fail("M08_non_pd_box", [&]() {
        JVal ib = intb; ib.obj["rank5_boxes"].arr[0].obj["Q_num"].arr[4].ival = BigInt(-1000000);
        verify_global_boxes(bulk, ib, n4);
    });
    must_fail("M09_collar_box_outside", [&]() {
        JVal ib = intb; ib.obj["collar_A_boxes"].arr[0].obj["hi256"].arr[0].ival =
            ib.obj["collar_A_boxes"].arr[0].obj["hi256"].arr[0].ival + BigInt(100);
        verify_global_boxes(bulk, ib, n4);
    });
    must_fail("M10_drop_collar_cone", [&]() {
        JVal cl = col; cl.obj["collars"].obj["N4_A"].obj["cones"].arr.pop_back();
        verify_collars(cl, n4, rho);
    });
    must_fail("M11_bad_cone_obj", [&]() {
        JVal cl = col; cl.obj["collars"].obj["N4_B"].obj["cones"].arr[0].obj["fe_num"].arr[4].ival = BigInt(0);
        verify_collars(cl, n4, rho);
    });
    must_fail("M12_bad_cone_Q1", [&]() {
        JVal cl = col; cl.obj["collars"].obj["N4_A"].obj["cones"].arr[0].obj["Q1_num"].arr[4].ival = BigInt(-1000000);
        verify_collars(cl, n4, rho);
    });
    return caught;
}

} // namespace

int main(int argc, char** argv) {
    using Clock = std::chrono::steady_clock;
    auto t0 = Clock::now();
    auto ms = [](auto a, auto b) {
        return std::chrono::duration_cast<std::chrono::milliseconds>(b - a).count();
    };
    try {
        std::string cert_dir = (argc >= 2) ? argv[1] : "../certificates";
        std::cout << "[V2-C++20] 1. Loading & zero-float auditing all 5 JSON certificate files...\n";
        JVal gram = load_exact_json(cert_dir + "/obsf_exact_gram_certificates.json", "gram");
        JVal bulk = load_exact_json(cert_dir + "/obsf_n4_compact_cover.json", "bulk");
        JVal intb = load_exact_json(cert_dir + "/theorem_a_interior_boxes.json", "int");
        JVal col  = load_exact_json(cert_dir + "/theorem_a_collars.json", "col");
        JVal tb   = load_exact_json(cert_dir + "/theorem_b_1d_certs.json", "tb");
        auto t1 = Clock::now();
        std::cout << "  OK (" << ms(t0, t1) << " ms): zero floating-point tokens across all 5 JSON files.\n";

        std::cout << "[V2-C++20] 2. Verifying Sturm root isolation & exact K_4 dual Gram upper bounds (N4_A, N4_B)...\n";
        N4Parsed n4 = verify_dual_grams(gram);
        auto t2 = Clock::now();
        std::cout << "  OK (" << ms(t1, t2) << " ms): N4_A and N4_B rank-1 Gram certificates verified.\n";

        std::cout << "[V2-C++20] 3. Verifying Theorem B (all 360 1D cells via Farkas + Sylvester PD criterion)...\n";
        verify_theorem_b(tb, n4);
        auto t3 = Clock::now();
        std::cout << "  OK (" << ms(t2, t3) << " ms): all 360 order polytopes verified.\n";

        std::cout << "[V2-C++20] 4. Verifying Theorem A global [0,4096]^4 cover (9,383 leaves, Sylvester PD)...\n";
        BigRat rho = verify_global_boxes(bulk, intb, n4);
        auto t4 = Clock::now();
        std::cout << "  OK (" << ms(t3, t4) << " ms): exact 4D partition & all 9,383 leaves verified.\n";

        std::cout << "[V2-C++20] 5. Verifying Theorem A exact K_4 Bernstein collars (884 cones, Sylvester PD)...\n";
        verify_collars(col, n4, rho);
        auto t5 = Clock::now();
        std::cout << "  OK (" << ms(t4, t5) << " ms): exact 8-face 3D octrees & all 884 K_4 cones verified.\n";

        std::cout << "[V2-C++20] 6. Running 12 adversarial negative mutation tests...\n";
        int caught = run_mutations(gram, bulk, intb, col, tb, n4, rho);
        auto t6 = Clock::now();
        std::cout << "  OK (" << ms(t5, t6) << " ms): " << caught << "/12 mutations rejected.\n";

        std::cout << "\n[V2-C++20] COMPLETE EXACT VERIFICATION SUCCEEDED in " << ms(t0, t6) << " ms (0 floats).\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "[V2-C++20] VERIFICATION FAILED: " << ex.what() << "\n";
        return 1;
    }
}
