// Exact verifier #2: a C++17 port of check.py (same algorithm and enumeration order) with its own big-integer and rational arithmetic; no external libraries, no floating point.
// Compile: c++ -O2 -std=c++17 -Wall -Wextra -Werror check_cpp.cpp -o check_cpp
//
// Zero floating-point arithmetic anywhere (no float, no double, no cmath).
// Verifies ALL FOUR certificates in certs/ from scratch:
//   1. Rejects any floating-point literal inside any JSON certificate file.
//   2. Independently certifies minimal-polynomial rational brackets for cos(2*pi*k/p) and cos(pi/p)
//      via exact BigRat sign changes of P_7(x) = x^3 + x^2 - 2x - 1 and P_9(x) = x^3 - 3x + 1.
//   3. Theorem 3 (cert_theorem3_c7_3_h5_dual.json):
//        - Exhaustive from-scratch enumeration of C_7^2 (4,821 orbits, 1,796,859 uncolored sets,
//          244,643,043 labeled colored boxes, 325,948 canonical colored boxes, 980 size-10 sets).
//        - Builds H_5(C_7^2) (60,760 vertices, 123,480 edges, 24 components = 18 bip + 6 non-bip),
//          verifies EXACT ODD GIRTH = 21 from ALL vertices of all 6 non-bipartite components, and
//          verifies pure-integer Z_7^2-Fourier embeddings over every vertex and edge.
//        - Exhaustive exact BigInt/BigRat dual verification of two-layer SDP + H_5 on C_7^3 (T=34) over
//          all 16 global orbits, all 1D boxes, and all 325,948 canonical 2D boxes -> U <= 34.642.
//        - Exact primal verification of uncolored planar LP on C_7^3 (T=34) -> LB >= 34.997 > U.
//   4. Theorem 4 (cert_theorem4_c7_barriers.json) & Theorem 5 (cert_theorem5_c9_barriers.json):
//        - Verifies all 6 instances (C_7^{3,4,5}, C_9^{4,5,6}): explicit box independence,
//          from-scratch Aut-canonicalization & Pascal profiles, exact == 0 Pascal equalities,
//          exact caps, global Fourier PSD with cosine lower bounds, exact BigRat LDL^T (all
//          pivots > 0) for 1D and 2D PSD matrices at r_p^{lo}, and exact OBJ > target_cap.
//   5. Theorem 6 (cert_theorem6_c7_4_3d_slices.json):
//        - Verifies all explicit 3D sets in C_7^3, 3D profiles, 17 3D equations, cap3 <= 7/230,
//          explicit induced 1D & 2D Pascal equations and caps at T=115, global Fourier PSD on
//          C_7^4, and exact OBJ > 115.

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

static void check(bool cond, const string& msg) {
    if (!cond) {
        cerr << "[FAIL] " << msg << "\n";
        exit(1);
    }
}

// =========================================================================
// 1. Exact Arbitrary-Precision BigInt (base 10^9) & BigRat
// =========================================================================

struct BigInt {
    static constexpr uint32_t BASE = 1000000000u;
    int sign = 0; // 0 for zero, +1 or -1
    vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) { sign = 0; return; }
        uint64_t u;
        if (v < 0) { sign = -1; u = (uint64_t)(-(v + 1)) + 1ULL; }
        else { sign = 1; u = (uint64_t)v; }
        while (u > 0) { d.push_back((uint32_t)(u % BASE)); u /= BASE; }
    }
    static BigInt from_string(const string& s) {
        check(!s.empty(), "Empty BigInt string");
        size_t pos = 0;
        int sg = 1;
        if (s[pos] == '-') { sg = -1; pos++; }
        else if (s[pos] == '+') { pos++; }
        check(pos < s.size(), "Malformed BigInt string: " + s);
        while (pos < s.size() && s[pos] == '0') pos++;
        if (pos == s.size()) return BigInt(0);
        BigInt r;
        r.sign = sg;
        for (size_t end = s.size(); end > pos; ) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t val = 0;
            for (size_t i = start; i < end; ++i) {
                check(s[i] >= '0' && s[i] <= '9', "Non-digit in BigInt: " + s);
                val = val * 10u + (uint32_t)(s[i] - '0');
            }
            r.d.push_back(val);
            end = start;
        }
        r.trim();
        return r;
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    bool is_zero() const { return sign == 0; }
    BigInt abs() const { BigInt r = *this; if (r.sign < 0) r.sign = 1; return r; }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0; ) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.sign != b.sign) return a.sign < b.sign ? -1 : 1;
        if (a.sign == 0) return 0;
        return a.sign * cmp_abs(a, b);
    }
    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(*this, o) != 0; }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0u) + (i < b.d.size() ? b.d[i] : 0u);
            if (s >= BASE) { r.d[i] = (uint32_t)(s - BASE); carry = 1; }
            else { r.d[i] = (uint32_t)s; carry = 0; }
        }
        if (carry) r.d.push_back((uint32_t)carry);
        r.sign = r.d.empty() ? 0 : 1;
        return r;
    }
    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t cur = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0) - borrow;
            if (cur < 0) { cur += BASE; borrow = 1; }
            else { borrow = 0; }
            r.d[i] = (uint32_t)cur;
        }
        r.sign = 1;
        r.trim();
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        if (sign == o.sign) { BigInt r = add_abs(*this, o); r.sign = sign; return r; }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) { BigInt r = sub_abs(*this, o); r.sign = sign; return r; }
        BigInt r = sub_abs(o, *this); r.sign = o.sign; return r;
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt& operator+=(const BigInt& o) { *this = *this + o; return *this; }
    BigInt& operator-=(const BigInt& o) { *this = *this - o; return *this; }

    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.d.size();
            while (carry > 0) {
                uint64_t cur = r.d[k] + carry;
                r.d[k] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
                k++;
            }
        }
        r.sign = sign * o.sign;
        r.trim();
        return r;
    }

    BigInt mul_u32(uint32_t m) const {
        if (sign == 0 || m == 0) return BigInt(0);
        BigInt r;
        r.d.resize(d.size());
        uint64_t carry = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t cur = (uint64_t)d[i] * m + carry;
            r.d[i] = (uint32_t)(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) r.d.push_back((uint32_t)carry);
        r.sign = sign;
        return r;
    }

    static pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        check(!b.is_zero(), "BigInt division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a.abs()};
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint32_t bv = b.d[0];
            BigInt q;
            q.d.resize(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0; ) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = (uint32_t)(cur / bv);
                rem = cur % bv;
            }
            q.sign = 1; q.trim();
            return {q, BigInt((int64_t)rem)};
        }
        // Knuth Algorithm D in base 10^9
        uint32_t norm = BASE / (b.d.back() + 1u);
        BigInt u = a.abs().mul_u32(norm);
        BigInt v = b.abs().mul_u32(norm);
        size_t n = v.d.size();
        size_t m = u.d.size() - n;
        u.d.push_back(0);
        BigInt q;
        q.d.assign(m + 1, 0);
        uint64_t vn1 = v.d[n - 1];
        uint64_t vn2 = v.d[n - 2];
        for (size_t j = m + 1; j-- > 0; ) {
            __uint128_t num = (__uint128_t)u.d[j + n] * BASE + u.d[j + n - 1];
            uint64_t qhat = (uint64_t)(num / vn1);
            uint64_t rhat = (uint64_t)(num % vn1);
            while (qhat >= BASE || (__uint128_t)qhat * vn2 > (__uint128_t)rhat * BASE + u.d[j + n - 2]) {
                qhat--;
                rhat += vn1;
                if (rhat >= BASE) break;
            }
            // Subtract qhat * v from u[j..j+n]
            uint64_t borrow = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t p = qhat * v.d[i] + borrow;
                uint32_t lo = (uint32_t)(p % BASE);
                borrow = p / BASE;
                if (u.d[j + i] < lo) { u.d[j + i] = u.d[j + i] + BASE - lo; borrow++; }
                else { u.d[j + i] -= lo; }
            }
            int64_t last = (int64_t)u.d[j + n] - (int64_t)borrow;
            if (last < 0) {
                // Add back v
                qhat--;
                uint64_t carry = 0;
                for (size_t i = 0; i < n; ++i) {
                    uint64_t s = (uint64_t)u.d[j + i] + v.d[i] + carry;
                    if (s >= BASE) { u.d[j + i] = (uint32_t)(s - BASE); carry = 1; }
                    else { u.d[j + i] = (uint32_t)s; carry = 0; }
                }
                u.d[j + n] = (uint32_t)(last + (int64_t)carry);
            } else {
                u.d[j + n] = (uint32_t)last;
            }
            q.d[j] = (uint32_t)qhat;
        }
        q.sign = 1; q.trim();
        BigInt r;
        r.d.assign(u.d.begin(), u.d.begin() + n);
        r.sign = 1; r.trim();
        // Unnormalize r by dividing by norm
        if (norm > 1 && !r.is_zero()) {
            uint64_t rem = 0;
            for (size_t i = r.d.size(); i-- > 0; ) {
                uint64_t cur = rem * BASE + r.d[i];
                r.d[i] = (uint32_t)(cur / norm);
                rem = cur % norm;
            }
            check(rem == 0, "BigInt divmod unnormalize failed");
            r.trim();
        }
        return {q, r};
    }

    BigInt operator/(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        if (!q.is_zero()) q.sign = sign * o.sign;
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
            BigInt r = a % b;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }
    static BigInt lcm(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return BigInt(0);
        return (a.abs() / gcd(a, b)) * b.abs();
    }
    int64_t to_i64() const {
        if (sign == 0) return 0;
        check(d.size() <= 3, "BigInt overflows int64");
        __int128 v = 0;
        for (size_t i = d.size(); i-- > 0; ) v = v * BASE + d[i];
        if (sign < 0) v = -v;
        check(v >= INT64_MIN && v <= INT64_MAX, "BigInt overflows int64");
        return (int64_t)v;
    }
    string to_string() const {
        if (sign == 0) return "0";
        ostringstream oss;
        if (sign < 0) oss << '-';
        oss << d.back();
        for (size_t i = d.size() - 1; i-- > 0; ) {
            string chunk = std::to_string(d[i]);
            for (size_t k = chunk.size(); k < 9; ++k) oss << '0';
            oss << chunk;
        }
        return oss.str();
    }
};

struct BigRat {
    BigInt num = BigInt(0);
    BigInt den = BigInt(1);

    BigRat() = default;
    BigRat(int64_t v) : num(v), den(1) {}
    BigRat(BigInt n, BigInt d = BigInt(1)) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        check(!den.is_zero(), "BigRat zero denominator");
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den.sign < 0) { num = -num; den = -den; }
        BigInt g = BigInt::gcd(num, den);
        if (g != BigInt(1)) { num = num / g; den = den / g; }
    }
    BigRat operator-() const { BigRat r = *this; r.num = -r.num; return r; }
    BigRat operator+(const BigRat& o) const {
        if (num.is_zero()) return o;
        if (o.num.is_zero()) return *this;
        if (den == o.den) return BigRat(num + o.num, den);
        BigInt g = BigInt::gcd(den, o.den);
        BigInt d1 = den / g, d2 = o.den / g;
        return BigRat(num * d2 + o.num * d1, d1 * o.den);
    }
    BigRat operator-(const BigRat& o) const { return *this + (-o); }
    BigRat operator*(const BigRat& o) const {
        if (num.is_zero() || o.num.is_zero()) return BigRat(0);
        BigInt g1 = BigInt::gcd(num, o.den);
        BigInt g2 = BigInt::gcd(o.num, den);
        return BigRat((num / g1) * (o.num / g2), (den / g2) * (o.den / g1));
    }
    BigRat operator/(const BigRat& o) const {
        check(!o.num.is_zero(), "BigRat division by zero");
        return (*this) * BigRat(o.den, o.num);
    }
    BigRat& operator+=(const BigRat& o) { *this = *this + o; return *this; }
    BigRat& operator-=(const BigRat& o) { *this = *this - o; return *this; }
    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return num * o.den < o.num * den; }
    bool operator<=(const BigRat& o) const { return num * o.den <= o.num * den; }
    bool operator>(const BigRat& o) const { return num * o.den > o.num * den; }
    bool operator>=(const BigRat& o) const { return num * o.den >= o.num * den; }

    string dec_str(int digits = 8) const {
        bool neg = num.sign < 0;
        BigInt n = num.abs();
        BigInt scale(1);
        for (int i = 0; i < digits; ++i) scale = scale * BigInt(10);
        auto [scaled, _rem] = BigInt::divmod_abs(n * scale, den);
        auto [whole, frac] = BigInt::divmod_abs(scaled, scale);
        string fs = frac.to_string();
        while ((int)fs.size() < digits) fs = "0" + fs;
        return (neg ? "-" : "") + whole.to_string() + "." + fs;
    }
};

// =========================================================================
// 2. Strict Zero-Float JSON Parser (Rejects any decimal/exponent numbers!)
// =========================================================================

struct Json {
    enum Type { JNULL, JBOOL, JINT, JSTR, JARR, JOBJ } type = JNULL;
    bool bval = false;
    BigInt ival = BigInt(0);
    string sval;
    vector<Json> arr;
    map<string, Json> obj;

    const Json& at(const string& k) const {
        check(type == JOBJ, "JSON expected object for key " + k);
        auto it = obj.find(k);
        check(it != obj.end(), "JSON missing key: " + k);
        return it->second;
    }
    bool has(const string& k) const { return type == JOBJ && obj.count(k) > 0; }
    int64_t as_i64() const { check(type == JINT, "JSON expected int"); return ival.to_i64(); }
    const BigInt& as_bigint() const { check(type == JINT, "JSON expected bigint"); return ival; }
    const string& as_str() const { check(type == JSTR, "JSON expected string"); return sval; }
    const vector<Json>& as_arr() const { check(type == JARR, "JSON expected array"); return arr; }
    BigRat as_rat() const {
        check(type == JARR && arr.size() == 2, "JSON expected [num, den] rational pair");
        check(arr[0].type == JINT && arr[1].type == JINT, "Rational pair elements must be ints");
        check(arr[1].ival > BigInt(0), "Rational denominator must be > 0");
        return BigRat(arr[0].ival, arr[1].ival);
    }
};

struct JsonParser {
    const string& s;
    size_t p = 0;
    void ws() { while (p < s.size() && (s[p] == ' ' || s[p] == '\t' || s[p] == '\n' || s[p] == '\r')) p++; }
    string parse_str() {
        check(p < s.size() && s[p] == '"', "Expected '\"'");
        p++;
        string out;
        while (p < s.size() && s[p] != '"') {
            if (s[p] == '\\') {
                p++;
                check(p < s.size(), "Unterminated escape");
                if (s[p] == '"' || s[p] == '\\' || s[p] == '/') out.push_back(s[p]);
                else if (s[p] == 'n') out.push_back('\n');
                else if (s[p] == 't') out.push_back('\t');
                else if (s[p] == 'r') out.push_back('\r');
                else check(false, "Unsupported escape");
                p++;
            } else {
                out.push_back(s[p++]);
            }
        }
        check(p < s.size() && s[p] == '"', "Unterminated string");
        p++;
        return out;
    }
    Json parse_val() {
        ws();
        check(p < s.size(), "Unexpected EOF in JSON");
        char c = s[p];
        if (c == '"') { Json j; j.type = Json::JSTR; j.sval = parse_str(); return j; }
        if (c == '[') {
            Json j; j.type = Json::JARR; p++; ws();
            if (p < s.size() && s[p] == ']') { p++; return j; }
            while (true) {
                j.arr.push_back(parse_val());
                ws();
                check(p < s.size(), "Unterminated array");
                if (s[p] == ']') { p++; break; }
                check(s[p] == ',', "Expected ',' in array");
                p++;
            }
            return j;
        }
        if (c == '{') {
            Json j; j.type = Json::JOBJ; p++; ws();
            if (p < s.size() && s[p] == '}') { p++; return j; }
            while (true) {
                ws();
                string key = parse_str();
                ws();
                check(p < s.size() && s[p] == ':', "Expected ':' in object");
                p++;
                j.obj[key] = parse_val();
                ws();
                check(p < s.size(), "Unterminated object");
                if (s[p] == '}') { p++; break; }
                check(s[p] == ',', "Expected ',' in object");
                p++;
            }
            return j;
        }
        if (c == 't') { check(s.compare(p, 4, "true") == 0, "Bad literal"); p += 4; Json j; j.type = Json::JBOOL; j.bval = true; return j; }
        if (c == 'f') { check(s.compare(p, 5, "false") == 0, "Bad literal"); p += 5; Json j; j.type = Json::JBOOL; j.bval = false; return j; }
        if (c == 'n') { check(s.compare(p, 4, "null") == 0, "Bad literal"); p += 4; Json j; j.type = Json::JNULL; return j; }
        // Integer ONLY (strictly reject '.' or 'e' or 'E'!)
        size_t st = p;
        if (s[p] == '-') p++;
        check(p < s.size() && s[p] >= '0' && s[p] <= '9', "Bad JSON token");
        while (p < s.size() && s[p] >= '0' && s[p] <= '9') p++;
        check(p == s.size() || (s[p] != '.' && s[p] != 'e' && s[p] != 'E'),
              "Zero-float JSON audit failed: floating-point literal encountered!");
        Json j; j.type = Json::JINT; j.ival = BigInt::from_string(s.substr(st, p - st));
        return j;
    }
};

static Json load_json(const string& path) {
    ifstream f(path);
    check(f.good(), "Cannot open file: " + path);
    ostringstream oss;
    oss << f.rdbuf();
    string s = oss.str();
    JsonParser parser{s, 0};
    Json j = parser.parse_val();
    parser.ws();
    check(parser.p == s.size(), "Trailing bytes in JSON: " + path);
    return j;
}

// =========================================================================
// 3. Combinatorics, Minimal-Polynomial Brackets, Fourier DP, Exact LDL^T
// =========================================================================

static int64_t factorial_i64(int n) {
    int64_t r = 1;
    for (int i = 2; i <= n; ++i) r *= i;
    return r;
}
static int64_t comb_i64(int n, int k) {
    if (k < 0 || k > n) return 0;
    return factorial_i64(n) / (factorial_i64(k) * factorial_i64(n - k));
}
static int64_t orbit_size_vec(const vector<int>& pr) {
    int n = (int)pr.size();
    int nz = 0;
    map<int, int> cnt;
    for (int v : pr) { if (v != 0) nz++; cnt[v]++; }
    int64_t res = factorial_i64(n) * (1LL << nz);
    for (auto& [k, c] : cnt) res /= factorial_i64(c);
    return res;
}

static BigRat eval_poly_rat(const vector<int>& coeffs, const BigRat& x) {
    BigRat acc(0);
    for (size_t i = coeffs.size(); i-- > 0; ) acc = acc * x + BigRat(coeffs[i]);
    return acc;
}

struct CosBrackets {
    vector<pair<BigRat, BigRat>> cos_2pi;
    BigRat r_lo, r_hi;
};

static CosBrackets verify_cosine_brackets(int p, const Json& bdict) {
    CosBrackets out;
    if (p == 7) {
        vector<int> P7 = {-1, -2, 1, 1};
        check(eval_poly_rat(P7, BigRat(-2)) < BigRat(0) && eval_poly_rat(P7, BigRat(-1)) > BigRat(0), "P7 root 3");
        check(eval_poly_rat(P7, BigRat(0)) < BigRat(0) && eval_poly_rat(P7, BigRat(2)) > BigRat(0), "P7 roots 1,2");
        const auto& raw = bdict.at("cos_2pi_k_over_7").as_arr();
        check(raw.size() == 4, "p=7 cos_2pi len");
        for (const auto& pr : raw) {
            check(pr.as_arr().size() == 2, "bracket pair");
            out.cos_2pi.push_back({pr.as_arr()[0].as_rat(), pr.as_arr()[1].as_rat()});
        }
        check(out.cos_2pi[0].first == BigRat(1) && out.cos_2pi[0].second == BigRat(1), "cos(0)=1");
        vector<pair<int, int>> ivals = {{1, 2}, {-1, 0}, {-2, -1}};
        for (int k = 1; k <= 3; ++k) {
            BigRat lo = out.cos_2pi[k].first, hi = out.cos_2pi[k].second;
            check(lo <= hi, "lo<=hi");
            BigRat a = lo * BigRat(2), b = hi * BigRat(2);
            check(BigRat(ivals[k - 1].first) < a && b < BigRat(ivals[k - 1].second), "p=7 bracket range");
            check(eval_poly_rat(P7, a) * eval_poly_rat(P7, b) < BigRat(0), "p=7 sign change");
        }
        const auto& rpi = bdict.at("cos_pi_over_7").as_arr();
        out.r_lo = rpi[0].as_rat(); out.r_hi = rpi[1].as_rat();
        check(out.r_lo <= out.r_hi, "r7 lo<=hi");
        BigRat a = -(out.r_hi * BigRat(2)), b = -(out.r_lo * BigRat(2));
        check(BigRat(-2) < a && b < BigRat(-1), "r7 range");
        check(eval_poly_rat(P7, a) * eval_poly_rat(P7, b) < BigRat(0), "r7 sign change");
    } else if (p == 9) {
        vector<int> P9 = {1, -3, 0, 1};
        check(eval_poly_rat(P9, BigRat(-2)) < BigRat(0) && eval_poly_rat(P9, BigRat(-1)) > BigRat(0), "P9 root 4");
        check(eval_poly_rat(P9, BigRat(0)) > BigRat(0) && eval_poly_rat(P9, BigRat(1)) < BigRat(0) && eval_poly_rat(P9, BigRat(2)) > BigRat(0), "P9 roots 1,2");
        const auto& raw = bdict.at("cos_2pi_k_over_9").as_arr();
        check(raw.size() == 5, "p=9 cos_2pi len");
        for (const auto& pr : raw) out.cos_2pi.push_back({pr.as_arr()[0].as_rat(), pr.as_arr()[1].as_rat()});
        check(out.cos_2pi[0].first == BigRat(1) && out.cos_2pi[0].second == BigRat(1), "cos(0)=1");
        check(out.cos_2pi[3].first == BigRat(-1, 2) && out.cos_2pi[3].second == BigRat(-1, 2), "cos(2pi/3)=-1/2");
        map<int, pair<int, int>> ivals = {{1, {1, 2}}, {2, {0, 1}}, {4, {-2, -1}}};
        for (auto& [k, iv] : ivals) {
            BigRat lo = out.cos_2pi[k].first, hi = out.cos_2pi[k].second;
            check(lo <= hi, "lo<=hi");
            BigRat a = lo * BigRat(2), b = hi * BigRat(2);
            check(BigRat(iv.first) < a && b < BigRat(iv.second), "p=9 bracket range");
            check(eval_poly_rat(P9, a) * eval_poly_rat(P9, b) < BigRat(0), "p=9 sign change");
        }
        const auto& rpi = bdict.at("cos_pi_over_9").as_arr();
        out.r_lo = rpi[0].as_rat(); out.r_hi = rpi[1].as_rat();
        check(out.r_lo <= out.r_hi, "r9 lo<=hi");
        BigRat a = -(out.r_hi * BigRat(2)), b = -(out.r_lo * BigRat(2));
        check(BigRat(-2) < a && b < BigRat(-1), "r9 range");
        check(eval_poly_rat(P9, a) * eval_poly_rat(P9, b) < BigRat(0), "r9 sign change");
    } else {
        check(false, "Unsupported p");
    }
    return out;
}

static void gen_cwr(int rmax, int n, int start, vector<int>& cur, vector<vector<int>>& out) {
    if ((int)cur.size() == n) { out.push_back(cur); return; }
    for (int v = start; v <= rmax; ++v) {
        cur.push_back(v);
        gen_cwr(rmax, n, v, cur, out);
        cur.pop_back();
    }
}

struct GlobalModel {
    vector<vector<int>> profiles, allowed, nonzeros;
    map<vector<int>, int> allowed_idx;
    vector<vector<vector<int64_t>>> mult; // [qi][pi][k]
};

static GlobalModel build_global_mult(int p, int n) {
    int rmax = (p - 1) / 2;
    GlobalModel gm;
    vector<int> cur;
    gen_cwr(rmax, n, 0, cur, gm.profiles);
    for (const auto& pr : gm.profiles) {
        if (pr.back() >= 2) {
            gm.allowed_idx[pr] = (int)gm.allowed.size();
            gm.allowed.push_back(pr);
        }
    }
    gm.nonzeros.assign(gm.profiles.begin() + 1, gm.profiles.end());
    gm.mult.resize(gm.nonzeros.size());
    for (size_t qi = 0; qi < gm.nonzeros.size(); ++qi) {
        map<vector<int>, array<int64_t, 9>> states;
        array<int64_t, 9> init{}; init[0] = 1;
        states[{}] = init;
        for (int coord : gm.nonzeros[qi]) {
            map<vector<int>, array<int64_t, 9>> nxt;
            for (const auto& [pref, cnts] : states) {
                for (int dist = 0; dist <= rmax; ++dist) {
                    vector<int> key = pref;
                    key.push_back(dist);
                    sort(key.begin(), key.end());
                    auto& bkt = nxt[key];
                    int steps[2] = {dist, p - dist};
                    int nst = (dist == 0) ? 1 : 2;
                    for (int si = 0; si < nst; ++si) {
                        int sh = (coord * steps[si]) % p;
                        for (int r = 0; r < p; ++r) {
                            if (cnts[r]) bkt[(r + sh) % p] += cnts[r];
                        }
                    }
                }
            }
            states = std::move(nxt);
        }
        gm.mult[qi].resize(gm.allowed.size());
        for (size_t pi = 0; pi < gm.allowed.size(); ++pi) {
            const auto& cnts = states[gm.allowed[pi]];
            vector<int64_t> folded(rmax + 1, 0);
            folded[0] = cnts[0];
            for (int k = 1; k <= rmax; ++k) folded[k] = cnts[k] + cnts[p - k];
            gm.mult[qi][pi] = std::move(folded);
        }
    }
    return gm;
}

static BigRat verify_ldlt_pd(const vector<vector<BigRat>>& M, const string& label) {
    size_t d = M.size();
    check(d > 0, label + ": empty matrix");
    for (size_t i = 0; i < d; ++i)
        for (size_t j = i + 1; j < d; ++j)
            check(M[i][j] == M[j][i], label + ": asymmetric");
    // Minimum-degree ordering for sparse exact LDL^T speed
    vector<set<size_t>> adj(d);
    for (size_t i = 0; i < d; ++i)
        for (size_t j = 0; j < d; ++j)
            if (i != j && !M[i][j].num.is_zero()) adj[i].insert(j);
    vector<bool> alive(d, true);
    vector<size_t> ord;
    ord.reserve(d);
    for (size_t step = 0; step < d; ++step) {
        size_t best = d;
        for (size_t i = 0; i < d; ++i) {
            if (!alive[i]) continue;
            if (best == d || adj[i].size() < adj[best].size()) best = i;
        }
        ord.push_back(best);
        alive[best] = false;
        vector<size_t> nbrs;
        for (size_t v : adj[best]) if (alive[v]) nbrs.push_back(v);
        for (size_t v : nbrs) adj[v].erase(best);
        for (size_t a = 0; a < nbrs.size(); ++a)
            for (size_t b = a + 1; b < nbrs.size(); ++b) {
                adj[nbrs[a]].insert(nbrs[b]);
                adj[nbrs[b]].insert(nbrs[a]);
            }
    }
    vector<vector<BigRat>> A(d, vector<BigRat>(d));
    for (size_t i = 0; i < d; ++i)
        for (size_t j = 0; j < d; ++j)
            A[i][j] = M[ord[i]][ord[j]];
    BigRat min_piv;
    bool has_min = false;
    for (size_t k = 0; k < d; ++k) {
        BigRat piv = A[k][k];
        check(piv > BigRat(0), label + ": LDL^T non-positive pivot at k=" + to_string(k) + " val=" + piv.dec_str(10));
        if (!has_min || piv < min_piv) { min_piv = piv; has_min = true; }
        for (size_t i = k + 1; i < d; ++i) {
            if (A[i][k].num.is_zero()) continue;
            BigRat fac = A[i][k] / piv;
            for (size_t j = i; j < d; ++j) {
                if (!A[k][j].num.is_zero()) {
                    A[i][j] -= fac * A[k][j];
                    A[j][i] = A[i][j];
                }
            }
        }
    }
    return min_piv;
}

// =========================================================================
// 4. Canonicalization & From-Scratch C_7^2 Enumeration
// =========================================================================

static uint16_t rot_mask(uint16_t m, int s, int p) {
    uint16_t full = (uint16_t)((1u << p) - 1u);
    return (uint16_t)(((m << s) | (m >> (p - s))) & full);
}
static uint16_t refl_mask(uint16_t m, int p) {
    uint16_t out = 0;
    for (int i = 0; i < p; ++i) if ((m >> i) & 1u) out |= (uint16_t)(1u << ((p - i) % p));
    return out;
}

static uint16_t canonical_1d(const vector<int>& pts, int p) {
    uint16_t mask = 0;
    for (int x : pts) {
        check(x >= 0 && x < p, "1D vertex out of range");
        check(!((mask >> x) & 1u), "Duplicate 1D vertex");
        mask |= (uint16_t)(1u << x);
    }
    uint16_t full = (uint16_t)((1u << p) - 1u);
    check((mask & (((mask << 1) | (mask >> (p - 1))) & full)) == 0, "Non-indep 1D layer");
    uint16_t best = (uint16_t)(1u << p);
    uint16_t bases[2] = {mask, refl_mask(mask, p)};
    for (uint16_t b : bases)
        for (int s = 0; s < p; ++s) {
            uint16_t v = rot_mask(b, s, p);
            if (v < best) best = v;
        }
    return best;
}

static array<uint16_t, 9> canonical_2d(const vector<pair<int, int>>& pts, int p) {
    array<uint16_t, 9> rows{}, rows_t{};
    for (auto [r, c] : pts) {
        rows[r] |= (uint16_t)(1u << c);
        rows_t[c] |= (uint16_t)(1u << r);
    }
    array<uint16_t, 9> best{};
    bool has = false;
    const array<uint16_t, 9>* srcs[2] = {&rows, &rows_t};
    for (const auto* src : srcs) {
        for (int s = 0; s < p; ++s) {
            for (int rf = 0; rf < 2; ++rf) {
                array<uint16_t, 9> ct{};
                for (int r = 0; r < p; ++r) {
                    uint16_t m = (*src)[r];
                    if (rf) m = refl_mask(m, p);
                    ct[r] = rot_mask(m, s, p);
                }
                for (int rs = 0; rs < p; ++rs) {
                    for (int dir : {1, p - 1}) {
                        array<uint16_t, 9> cand{};
                        for (int i = 0; i < p; ++i) cand[i] = ct[(rs + dir * i) % p];
                        if (!has || cand < best) { best = cand; has = true; }
                    }
                }
            }
        }
    }
    return best;
}

static pair<uint64_t, pair<int, int>> trans_canon_c7(uint64_t mask) {
    int pts[10], n = 0;
    for (int k = 0; k < 49; ++k) if ((mask >> k) & 1ULL) pts[n++] = k;
    uint64_t best = mask;
    pair<int, int> best_sh = {0, 0};
    for (int dr = 0; dr < 7; ++dr) {
        for (int dc = 0; dc < 7; ++dc) {
            uint64_t nm = 0;
            for (int i = 0; i < n; ++i) {
                int r = (pts[i] / 7 + dr) % 7;
                int c = (pts[i] % 7 + dc) % 7;
                nm |= 1ULL << (r * 7 + c);
            }
            if (nm < best) { best = nm; best_sh = {dr, dc}; }
        }
    }
    return {best, best_sh};
}

// =========================================================================
// 5. Verify Theorem 3 (C_7^3 H_5 Dual + Uncolored Primal)
// =========================================================================

static void verify_thm1(const string& path) {
    auto t0 = chrono::steady_clock::now();
    Json cert = load_json(path);
    check(cert.at("p").as_i64() == 7 && cert.at("n").as_i64() == 3 && cert.at("target_cap").as_i64() == 34, "Theorem 3 header");
    CosBrackets cb = verify_cosine_brackets(7, cert.at("cosine_brackets_p7"));

    // From-scratch enumeration of ALL 4,821 Aut(C_7^2)-orbits!
    vector<uint8_t> row_masks;
    for (int m = 0; m < 128; ++m)
        if ((m & (((m << 1) | (m >> 6)) & 127)) == 0) row_masks.push_back((uint8_t)m);
    check(row_masks.size() == 29, "29 row masks in C_7");

    vector<vector<uint8_t>> compat(128);
    for (uint8_t m1 : row_masks) {
        uint8_t blk = (uint8_t)(m1 | (((m1 << 1) | (m1 >> 6)) & 127) | (((m1 >> 1) | (m1 << 6)) & 127));
        for (uint8_t m2 : row_masks) if ((m2 & blk) == 0) compat[m1].push_back(m2);
    }
    uint8_t row_t[14][128];
    uint8_t c1_map[128];
    for (int m = 0; m < 128; ++m) {
        uint16_t rm = refl_mask((uint16_t)m, 7);
        uint8_t best = 128;
        for (int s = 0; s < 7; ++s) {
            row_t[s][m] = (uint8_t)rot_mask((uint16_t)m, s, 7);
            row_t[7 + s][m] = (uint8_t)rot_mask(rm, s, 7);
            best = min(best, min(row_t[s][m], row_t[7 + s][m]));
        }
        c1_map[m] = best;
    }
    vector<uint8_t> c1_reps;
    for (uint8_t m : row_masks) if (c1_map[m] == m) c1_reps.push_back(m);
    check(c1_reps.size() == 5, "5 canonical 1D masks");

    auto canon7 = [&](const array<uint8_t, 7>& tup) -> array<uint8_t, 7> {
        array<uint8_t, 7> tr{};
        for (int r = 0; r < 7; ++r)
            for (int c = 0; c < 7; ++c)
                if ((tup[r] >> c) & 1) tr[c] |= (uint8_t)(1u << r);
        array<uint8_t, 7> best = tup;
        const array<uint8_t, 7>* srcs[2] = {&tup, &tr};
        for (const auto* src : srcs) {
            for (int ti = 0; ti < 14; ++ti) {
                uint8_t ct[7];
                uint8_t mmin = 128;
                for (int r = 0; r < 7; ++r) { ct[r] = row_t[ti][(*src)[r]]; if (ct[r] < mmin) mmin = ct[r]; }
                if (mmin > best[0]) continue;
                for (int rs = 0; rs < 7; ++rs) {
                    if (ct[rs] != mmin) continue;
                    array<uint8_t, 7> f, b;
                    for (int i = 0; i < 7; ++i) {
                        f[i] = ct[(rs + i) % 7];
                        b[i] = ct[(rs + 7 - i) % 7];
                    }
                    if (f < best) best = f;
                    if (b < best) best = b;
                }
            }
        }
        return best;
    };

    set<array<uint8_t, 7>> orb_set;
    for (uint8_t m0 : c1_reps) {
        bool allow[128] = {false};
        for (uint8_t m : row_masks) if (c1_map[m] >= m0) allow[m] = true;
        vector<vector<uint8_t>> cs(128);
        bool c0[128] = {false};
        for (uint8_t m : row_masks) if (allow[m]) {
            for (uint8_t x : compat[m]) if (allow[x]) cs[m].push_back(x);
        }
        for (uint8_t x : cs[m0]) c0[x] = true;
        for (uint8_t m1 : cs[m0])
            for (uint8_t m2 : cs[m1])
                for (uint8_t m3 : cs[m2])
                    for (uint8_t m4 : cs[m3])
                        for (uint8_t m5 : cs[m4])
                            for (uint8_t m6 : cs[m5])
                                if (c0[m6]) orb_set.insert(canon7({m0, m1, m2, m3, m4, m5, m6}));
    }
    check(orb_set.size() == 4821, "Expected 4821 C_7^2 orbits");

    int64_t total_uncol = 0, total_col = 0;
    set<uint64_t> sets10;
    vector<array<uint8_t, 7>> orb_list(orb_set.begin(), orb_set.end());
    for (const auto& tup : orb_list) {
        int sz = 0;
        for (int r = 0; r < 7; ++r) sz += __builtin_popcount(tup[r]);
        array<uint8_t, 7> tr{};
        for (int r = 0; r < 7; ++r)
            for (int c = 0; c < 7; ++c)
                if ((tup[r] >> c) & 1) tr[c] |= (uint8_t)(1u << r);
        set<uint64_t> imgs;
        const array<uint8_t, 7>* srcs[2] = {&tup, &tr};
        for (const auto* src : srcs) {
            for (int ti = 0; ti < 14; ++ti) {
                uint8_t ct[7];
                for (int r = 0; r < 7; ++r) ct[r] = row_t[ti][(*src)[r]];
                for (int rs = 0; rs < 7; ++rs) {
                    uint64_t bf = 0, bb = 0;
                    for (int i = 0; i < 7; ++i) {
                        bf |= (uint64_t)ct[(rs + i) % 7] << (7 * i);
                        bb |= (uint64_t)ct[(rs + 7 - i) % 7] << (7 * i);
                    }
                    imgs.insert(bf); imgs.insert(bb);
                }
            }
        }
        int64_t osz = (int64_t)imgs.size();
        total_uncol += osz;
        total_col += osz * (1LL << sz);
        if (sz == 10) for (uint64_t im : imgs) sets10.insert(im);
    }
    check(total_uncol == 1796859, "Expected 1,796,859 uncolored C_7^2 sets");
    check(total_col == 244643043, "Expected 244,643,043 colored C_7^2 boxes");
    check(sets10.size() == 980, "Expected 980 size-10 sets");

    // Build H_5 graph
    unordered_map<uint64_t, int> mask_to_vid;
    vector<uint64_t> vid_to_mask;
    vector<vector<int>> adj;
    auto get_vid = [&](uint64_t m) -> int {
        auto it = mask_to_vid.find(m);
        if (it != mask_to_vid.end()) return it->second;
        int id = (int)vid_to_mask.size();
        mask_to_vid[m] = id;
        vid_to_mask.push_back(m);
        adj.emplace_back();
        return id;
    };
    int64_t n_edges = 0;
    for (uint64_t T : sets10) {
        uint64_t bits[10]; int nb = 0;
        for (int k = 0; k < 49; ++k) if ((T >> k) & 1ULL) bits[nb++] = 1ULL << k;
        check(nb == 10, "size 10");
        // All 126 half-masks of 10 bits with popcount 5 (A < B is checked explicitly below)
        for (int m = 0; m < 1024; ++m) {
            if (__builtin_popcount(m) != 5) continue;
            uint64_t A = 0;
            for (int i = 0; i < 10; ++i) if ((m >> i) & 1) A |= bits[i];
            uint64_t B = T ^ A;
            if (A < B) {
                int u = get_vid(A), v = get_vid(B);
                adj[u].push_back(v); adj[v].push_back(u);
                n_edges++;
            }
        }
    }
    check(vid_to_mask.size() == 60760, "Expected 60,760 H_5 vertices");
    check(n_edges == 123480, "Expected 123,480 H_5 edges");

    // Connected components + exact odd girth = 21 checked from ALL vertices of all 6 non-bipartite components!
    int nv_h5 = (int)vid_to_mask.size();
    vector<int> vis(nv_h5, -1), vert_comp(nv_h5, -1);
    map<pair<int, bool>, int> tmap = {{{4704, true}, 0}, {{2450, true}, 1}, {{2352, false}, 2}, {{1225, false}, 3}, {{245, false}, 4}};
    int comp_counts[5] = {0};
    map<uint64_t, pair<int, vector<int>>> nb_comps;
    for (int s = 0; s < nv_h5; ++s) {
        if (vis[s] != -1) continue;
        queue<int> q; q.push(s); vis[s] = 0;
        vector<int> nodes = {s};
        bool bip = true;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int w : adj[u]) {
                if (vis[w] == -1) { vis[w] = 1 - vis[u]; q.push(w); nodes.push_back(w); }
                else if (vis[w] == vis[u]) bip = false;
            }
        }
        auto it = tmap.find({(int)nodes.size(), bip});
        check(it != tmap.end(), "Unexpected H_5 component size/bipartiteness");
        int ct = it->second;
        comp_counts[ct]++;
        for (int u : nodes) vert_comp[u] = ct;
        if (!bip) {
            uint64_t mm = vid_to_mask[nodes[0]];
            for (int u : nodes) mm = min(mm, vid_to_mask[u]);
            nb_comps[mm] = {ct, std::move(nodes)};
        }
    }
    check(comp_counts[0] == 4 && comp_counts[1] == 14 && comp_counts[2] == 2 && comp_counts[3] == 2 && comp_counts[4] == 2,
          "Unexpected H_5 component counts");

    // Exact odd girth = 21 over EVERY vertex in all 6 non-bipartite components!
    vector<int> dist_arr(nv_h5, -1);
    vector<int> touched;
    for (const auto& [mm, pr] : nb_comps) {
        const auto& nodes = pr.second;
        int og = 1000000;
        for (int src : nodes) {
            touched.clear();
            queue<int> q; q.push(src); dist_arr[src] = 0; touched.push_back(src);
            int local_best = og;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                int du = dist_arr[u];
                if (2 * du + 1 >= local_best) break;
                for (int w : adj[u]) {
                    if (dist_arr[w] == -1) { dist_arr[w] = du + 1; touched.push_back(w); q.push(w); }
                    else if (((dist_arr[w] + du) & 1) == 0) {
                        int cyc = dist_arr[w] + du + 1;
                        if (cyc < local_best) local_best = cyc;
                    }
                }
            }
            for (int u : touched) dist_arr[u] = -1;
            if (local_best < og) og = local_best;
        }
        check(og == 21, "Expected exact odd girth 21, got " + to_string(og));
    }

    // Verify pure-integer Z_7^2-Fourier H_5 embeddings
    const Json& h5c = cert.at("h5_embeddings");
    const vector<string> exp_tnames = {"bip_4704", "bip_2450", "nb_2352", "nb_1225", "nb_245"};
    const auto& tn_arr = h5c.at("type_names").as_arr();
    check(tn_arr.size() == 5, "type_names len 5");
    for (int c = 0; c < 5; ++c) check(tn_arr[c].as_str() == exp_tnames[c], "type_names mismatch");
    const auto& om_arr = h5c.at("omega").as_arr();
    check(om_arr.size() == 7, "omega len 7");
    BigInt omega[7][2];
    for (int k = 0; k < 7; ++k) {
        check(om_arr[k].as_arr().size() == 2, "omega[k] len 2");
        omega[k][0] = om_arr[k].as_arr()[0].as_bigint();
        omega[k][1] = om_arr[k].as_arr()[1].as_bigint();
    }
    BigInt type_Mmax[5] = {BigInt(1), BigInt(1), BigInt(0), BigInt(0), BigInt(0)};
    BigRat type_emax[5];
    bool has_em[5] = {true, true, false, false, false};
    type_emax[0] = cb.r_hi - BigRat(1);
    type_emax[1] = cb.r_hi - BigRat(1);

    const auto& nb_list = h5c.at("nonbipartite_components").as_arr();
    check(nb_list.size() == 6, "6 non-bipartite components");
    set<uint64_t> seen_mm;
    for (const auto& nc : nb_list) {
        uint64_t mm = (uint64_t)nc.at("min_node_mask").as_i64();
        check(nb_comps.count(mm) && !seen_mm.count(mm), "Bad min_node_mask");
        seen_mm.insert(mm);
        int ct = nb_comps[mm].first;
        const auto& nodes = nb_comps[mm].second;
        check(nc.at("comp_type").as_i64() == ct && nc.at("type_name").as_str() == exp_tnames[ct]
              && nc.at("num_vertices").as_i64() == (int64_t)nodes.size(), "nb header mismatch");
        check(nc.at("xi").as_arr().size() == 2, "xi len 2");
        int xi1 = (int)nc.at("xi").as_arr()[0].as_i64();
        int xi2 = (int)nc.at("xi").as_arr()[1].as_i64();
        check(xi1 >= 0 && xi1 < 7 && xi2 >= 0 && xi2 < 7, "xi range");
        unordered_map<uint64_t, pair<BigInt, BigInt>> rep_map;
        for (const auto& rv : nc.at("rep_vectors").as_arr()) {
            check(rv.as_arr().size() == 3, "rep_vector len 3");
            uint64_t rm = (uint64_t)rv.as_arr()[0].as_i64();
            check(!rep_map.count(rm), "Duplicate rep_vectors entry");
            rep_map[rm] = {rv.as_arr()[1].as_bigint(), rv.as_arr()[2].as_bigint()};
        }
        check((int64_t)rep_map.size() == nc.at("num_z7_orbits").as_i64(), "z7 orbit count");
        unordered_map<int, array<BigInt, 3>> vec_u;
        BigInt c_mmax(0);
        for (int u : nodes) {
            auto [can, sh] = trans_canon_c7(vid_to_mask[u]);
            auto it = rep_map.find(can);
            check(it != rep_map.end(), "Missing rep vector");
            int pr = (7 - sh.first) % 7, pc = (7 - sh.second) % 7;
            int kk = (xi1 * pr + xi2 * pc) % 7;
            const BigInt& rx = it->second.first;
            const BigInt& ry = it->second.second;
            BigInt vx = rx * omega[kk][0] - ry * omega[kk][1];
            BigInt vy = rx * omega[kk][1] + ry * omega[kk][0];
            BigInt n2 = vx * vx + vy * vy;
            check(n2 > BigInt(0), "Zero embedding norm");
            if (n2 > c_mmax) c_mmax = n2;
            vec_u[u] = {std::move(vx), std::move(vy), std::move(n2)};
        }
        check(c_mmax == nc.at("exact_M_max").as_bigint(), "c_mmax mismatch");
        BigRat c_emax; bool has_ce = false;
        for (int u : nodes) {
            const auto& vu = vec_u[u];
            for (int w : adj[u]) {
                if (vid_to_mask[u] < vid_to_mask[w]) {
                    const auto& vw = vec_u[w];
                    BigRat val = cb.r_hi * BigRat(vu[2] + vw[2], BigInt(2))
                               + BigRat(vu[0] * vw[0] + vu[1] * vw[1]);
                    if (!has_ce || val > c_emax) { c_emax = val; has_ce = true; }
                }
            }
        }
        check(has_ce && c_emax < BigRat(0), "H_5 edge_max not < 0");
        check(c_emax == nc.at("exact_edge_max").as_rat(), "c_emax mismatch");
        if (c_mmax > type_Mmax[ct]) type_Mmax[ct] = c_mmax;
        if (!has_em[ct] || c_emax > type_emax[ct]) { type_emax[ct] = c_emax; has_em[ct] = true; }
    }
    check(h5c.at("type_M_max").as_arr().size() == 5 && h5c.at("type_edge_max").as_arr().size() == 5, "type arrays len 5");
    for (int c = 0; c < 5; ++c) {
        check(type_Mmax[c] == h5c.at("type_M_max").as_arr()[c].as_bigint(), "type_M_max mismatch");
        check(type_emax[c] == h5c.at("type_edge_max").as_arr()[c].as_rat(), "type_edge_max mismatch");
    }

    // Step 1B: Exhaustive Dual Verification of two-layer SDP + H_5 on C_7^3 (T=34)!
    const Json& dual = cert.at("two_layer_h5_dual");
    vector<BigRat> y_rat, a1_rat, a2_rat, mu_rat;
    for (const auto& x : dual.at("y_fourier").as_arr()) { BigRat r = x.as_rat(); check(r >= BigRat(0), "y>=0"); y_rat.push_back(r); }
    for (const auto& x : dual.at("a1_1d").as_arr()) a1_rat.push_back(x.as_rat());
    for (const auto& x : dual.at("a2_2d").as_arr()) a2_rat.push_back(x.as_rat());
    for (const auto& x : dual.at("mu_h5").as_arr()) { BigRat r = x.as_rat(); check(r >= BigRat(0), "mu>=0"); mu_rat.push_back(r); }
    BigRat c1_rat = dual.at("c1_cap").as_rat(), c2_rat = dual.at("c2_cap").as_rat();
    check(c1_rat >= BigRat(0) && c2_rat >= BigRat(0), "caps>=0");
    check(a1_rat.size() == 5 && a2_rat.size() == 15 && mu_rat.size() == 5, "dual dims");
    int64_t D_F = dual.at("gram_factor_denom").as_i64();
    check(D_F > 0, "D_F > 0");
    vector<vector<int64_t>> G1, G2;
    for (const auto& row : dual.at("G1_int").as_arr()) {
        check(row.as_arr().size() == 6, "G1 cols");
        vector<int64_t> r; for (const auto& v : row.as_arr()) r.push_back(v.as_i64());
        G1.push_back(std::move(r));
    }
    for (const auto& row : dual.at("G2_int").as_arr()) {
        check(row.as_arr().size() == 18, "G2 cols");
        vector<int64_t> r; for (const auto& v : row.as_arr()) r.push_back(v.as_i64());
        G2.push_back(std::move(r));
    }

    GlobalModel gm = build_global_mult(7, 3);
    size_t N = gm.allowed.size();
    check(y_rat.size() == gm.nonzeros.size(), "y len");
    vector<pair<int, int>> pairs7;
    map<pair<int, int>, int> p2_idx;
    for (int a = 0; a <= 3; ++a)
        for (int b = a; b <= 3; ++b)
            if (b >= 2) { p2_idx[{a, b}] = (int)pairs7.size(); pairs7.push_back({a, b}); }

    vector<vector<BigRat>> E1(5, vector<BigRat>(N, BigRat(0)));
    for (int di = 0; di < 2; ++di) {
        int dval = 2 + di;
        for (int j = 0; j < 2; ++j) {
            vector<int> pin = {0, 0, dval}; if (j == 1) pin[0] = 1; sort(pin.begin(), pin.end());
            vector<int> pex = {1, 0, dval}; if (j == 1) pex[1] = 1; sort(pex.begin(), pex.end());
            E1[1 + di][gm.allowed_idx[pin]] -= BigRat(comb_i64(1, j));
            E1[3 + di][gm.allowed_idx[pex]] -= BigRat(comb_i64(1, j));
        }
    }
    vector<vector<BigRat>> E2(15, vector<BigRat>(N, BigRat(0)));
    for (int qi = 0; qi < 7; ++qi) {
        vector<int> q = {pairs7[qi].first, pairs7[qi].second};
        int64_t oq = orbit_size_vec(q);
        vector<int> p0 = {q[0], q[1], 0}; sort(p0.begin(), p0.end());
        vector<int> p1 = {q[0], q[1], 1}; sort(p1.begin(), p1.end());
        E2[1 + qi][gm.allowed_idx[p0]] -= BigRat(oq, 2);
        E2[8 + qi][gm.allowed_idx[p1]] -= BigRat(oq, 2);
    }

    // Check all 16 global f_pi dual inequalities with C_{q,pi}^{hi}
    for (size_t pi = 0; pi < N; ++pi) {
        BigRat lhs(orbit_size_vec(gm.allowed[pi]));
        for (size_t qi = 0; qi < gm.nonzeros.size(); ++qi) {
            BigRat c_hi(0);
            for (int kk = 0; kk < 4; ++kk) c_hi += BigRat(gm.mult[qi][pi][kk]) * cb.cos_2pi[kk].second;
            lhs += y_rat[qi] * c_hi;
        }
        for (int r = 0; r < 5; ++r) lhs -= E1[r][pi] * a1_rat[r];
        for (int r = 0; r < 15; ++r) lhs -= E2[r][pi] * a2_rat[r];
        check(lhs <= BigRat(0), "Theorem 3 dual f_pi violated at pi=" + to_string(pi));
    }

    // Check all 1D colored boxes of C_7
    BigRat D_F2(BigInt(D_F) * BigInt(D_F));
    for (int m = 0; m < 128; ++m) {
        if (m & (((m << 1) | (m >> 6)) & 127)) continue;
        vector<int> pts;
        for (int i = 0; i < 7; ++i) if ((m >> i) & 1) pts.push_back(i);
        int sz = (int)pts.size();
        int lim = (sz == 0) ? 1 : (1 << (sz - 1));
        for (int hm = 0; hm < lim; ++hm) {
            vector<int> A, B;
            for (int i = 0; i < sz; ++i) ((hm >> i) & 1 ? A : B).push_back(pts[i]);
            int64_t pA[6] = {0}, pB[6] = {0}, hI[2] = {0};
            pA[A.size()] = 1; pB[B.size()] = 1;
            for (size_t i = 0; i < A.size(); ++i)
                for (size_t j = i + 1; j < A.size(); ++j) { int d = min((A[i]-A[j]+7)%7, (A[j]-A[i]+7)%7); pA[4 + d - 2]++; }
            for (size_t i = 0; i < B.size(); ++i)
                for (size_t j = i + 1; j < B.size(); ++j) { int d = min((B[i]-B[j]+7)%7, (B[j]-B[i]+7)%7); pB[4 + d - 2]++; }
            for (int a : A) for (int b : B) { int d = min((a-b+7)%7, (b-a+7)%7); hI[d - 2]++; }
            int64_t L1[5] = {sz, pA[4]+pB[4], pA[5]+pB[5], hI[0], hI[1]};
            BigRat qt(0);
            for (const auto& row : G1) {
                __int128 uA = 0, uB = 0;
                for (int k = 0; k < 6; ++k) { uA += (__int128)row[k] * pA[k]; uB += (__int128)row[k] * pB[k]; }
                BigInt bA = BigInt((int64_t)(uA / 1000000000LL)) * BigInt(1000000000LL) + BigInt((int64_t)(uA % 1000000000LL));
                BigInt bB = BigInt((int64_t)(uB / 1000000000LL)) * BigInt(1000000000LL) + BigInt((int64_t)(uB % 1000000000LL));
                qt += cb.r_hi * BigRat(bA * bA + bB * bB, BigInt(2)) + BigRat(bA * bB);
            }
            qt = qt / D_F2;
            BigRat sl = c1_rat - qt;
            for (int r = 0; r < 5; ++r) sl += BigRat(L1[r]) * a1_rat[r];
            check(sl >= BigRat(0), "Theorem 3 dual 1D box violated");
        }
    }

    // Check ALL 325,948 canonical 2D colored boxes over common BigInt denominator D_all!
    BigRat W_one = cb.r_hi / BigRat(2);
    BigRat w1_t[5], w2_t[5];
    for (int c = 0; c < 5; ++c) {
        w1_t[c] = mu_rat[c] * W_one;
        w2_t[c] = mu_rat[c] * (type_emax[c] / BigRat(type_Mmax[c]));
    }
    BigRat r_half_df2 = cb.r_hi / (BigRat(2) * D_F2);
    BigRat inv_df2 = BigRat(1) / D_F2;
    BigInt D_all = c2_rat.den;
    for (const auto& r : a2_rat) D_all = BigInt::lcm(D_all, r.den);
    for (int c = 0; c < 5; ++c) { D_all = BigInt::lcm(D_all, w1_t[c].den); D_all = BigInt::lcm(D_all, w2_t[c].den); }
    D_all = BigInt::lcm(D_all, r_half_df2.den);
    D_all = BigInt::lcm(D_all, inv_df2.den);

    auto scale_I = [&](const BigRat& r) -> BigInt { return r.num * (D_all / r.den); };
    BigInt c2_I = scale_I(c2_rat), r_I = scale_I(r_half_df2), dot_I = scale_I(inv_df2);
    BigInt a2_I[15], w1_I[5], w2_I[5];
    for (int i = 0; i < 15; ++i) a2_I[i] = scale_I(a2_rat[i]);
    for (int c = 0; c < 5; ++c) { w1_I[c] = scale_I(w1_t[c]); w2_I[c] = scale_I(w2_t[c]); }

    int pd49[49][49];
    for (int u = 0; u < 49; ++u)
        for (int v = 0; v < 49; ++v) {
            int d1 = min((u/7 - v/7 + 7)%7, (v/7 - u/7 + 7)%7);
            int d2 = min((u%7 - v%7 + 7)%7, (v%7 - u%7 + 7)%7);
            pd49[u][v] = (max(d1, d2) < 2) ? -1 : p2_idx[{min(d1, d2), max(d1, d2)}];
        }

    int64_t n_boxes = 0;
    set<array<uint8_t, 24>> seen_prof;
    for (const auto& tup : orb_list) {
        int pts[10], sz = 0;
        for (int r = 0; r < 7; ++r)
            for (int c = 0; c < 7; ++c)
                if ((tup[r] >> c) & 1) pts[sz++] = r * 7 + c;
        int lim = (sz == 0) ? 1 : (1 << (sz - 1));
        for (int hm = 0; hm < lim; ++hm) {
            n_boxes++;
            int idxA[10], idxB[10], sA = 0, sB = 0;
            for (int i = 0; i < sz; ++i) {
                if ((hm >> i) & 1) idxA[sA++] = pts[i];
                else idxB[sB++] = pts[i];
            }
            int tag = -1;
            if (sA == 5 || sB == 5) {
                uint64_t mA = 0, mB = 0;
                for (int i = 0; i < sA; ++i) mA |= 1ULL << idxA[i];
                for (int i = 0; i < sB; ++i) mB |= 1ULL << idxB[i];
                int cA = (sA == 5 && mask_to_vid.count(mA)) ? vert_comp[mask_to_vid[mA]] : -1;
                int cB = (sB == 5 && mask_to_vid.count(mB)) ? vert_comp[mask_to_vid[mB]] : -1;
                if (cA >= 0 && cB >= 0) { check(cA == cB, "H5 edge comp mismatch"); tag = 5 + cA; }
                else if (cA >= 0) tag = cA;
                else if (cB >= 0) tag = cB;
            }
            uint8_t hA[7] = {0}, hB[7] = {0}, hI[7] = {0};
            for (int i = 0; i < sA; ++i) for (int j = i + 1; j < sA; ++j) hA[pd49[idxA[i]][idxA[j]]]++;
            for (int i = 0; i < sB; ++i) for (int j = i + 1; j < sB; ++j) hB[pd49[idxB[i]][idxB[j]]]++;
            for (int i = 0; i < sA; ++i) for (int j = 0; j < sB; ++j) hI[pd49[idxA[i]][idxB[j]]]++;
            array<uint8_t, 24> key{};
            bool swap_ab = (sA > sB);
            if (sA == sB) {
                for (int q = 0; q < 7; ++q) if (hA[q] != hB[q]) { swap_ab = (hA[q] > hB[q]); break; }
            }
            key[0] = (uint8_t)(swap_ab ? sB : sA);
            key[1] = (uint8_t)(swap_ab ? sA : sB);
            for (int q = 0; q < 7; ++q) {
                key[2 + q] = swap_ab ? hB[q] : hA[q];
                key[9 + q] = swap_ab ? hA[q] : hB[q];
                key[16 + q] = hI[q];
            }
            key[23] = (uint8_t)(tag + 1);
            if (!seen_prof.insert(key).second) continue;

            BigInt lin = c2_I + a2_I[0] * BigInt(sz);
            for (int q = 0; q < 7; ++q) lin += a2_I[1 + q] * BigInt((int)hA[q] + (int)hB[q]) + a2_I[8 + q] * BigInt((int)hI[q]);
            if (tag >= 5) lin -= w2_I[tag - 5];
            else if (tag >= 0) lin -= w1_I[tag];
            int64_t pA[18] = {0}, pB[18] = {0};
            pA[sA] = 1; pB[sB] = 1;
            for (int q = 0; q < 7; ++q) { pA[11 + q] = hA[q]; pB[11 + q] = hB[q]; }
            bool small_g2 = true;
            for (const auto& row : G2) for (int64_t v : row) if (v > 1000000000000LL || v < -1000000000000LL) small_g2 = false;
            BigInt s_sq(0), s_dot(0);
            if (small_g2 && G2.size() <= 100) {
                __int128 sq128 = 0, dt128 = 0;
                for (const auto& row : G2) {
                    __int128 uA = 0, uB = 0;
                    for (int k = 0; k < 18; ++k) {
                        uA += (__int128)row[k] * pA[k];
                        uB += (__int128)row[k] * pB[k];
                    }
                    sq128 += uA * uA + uB * uB;
                    dt128 += uA * uB;
                }
                auto i128_to_big = [](__int128 x) -> BigInt {
                    if (x == 0) return BigInt(0);
                    bool neg = x < 0;
                    unsigned __int128 u = neg ? (unsigned __int128)(-(x + 1)) + 1 : (unsigned __int128)x;
                    BigInt res(0);
                    res.d.clear();
                    while (u > 0) { res.d.push_back((uint32_t)(u % 1000000000ULL)); u /= 1000000000ULL; }
                    res.sign = neg ? -1 : 1;
                    return res;
                };
                s_sq = i128_to_big(sq128);
                s_dot = i128_to_big(dt128);
            } else {
                for (const auto& row : G2) {
                    BigInt uA(0), uB(0);
                    for (int k = 0; k < 18; ++k) {
                        if (pA[k]) uA = uA + BigInt(row[k]) * BigInt(pA[k]);
                        if (pB[k]) uB = uB + BigInt(row[k]) * BigInt(pB[k]);
                    }
                    s_sq = s_sq + uA * uA + uB * uB;
                    s_dot = s_dot + uA * uB;
                }
            }
            BigInt sl = lin - r_I * s_sq - dot_I * s_dot;
            check(sl >= BigInt(0), "Theorem 3 dual 2D box violated!");
        }
    }
    check(n_boxes == 325948, "Expected 325,948 canonical boxes");
    BigRat cap1(49, 34 * 4), cap2(7, 34 * 2);
    BigRat U = BigRat(1) + a1_rat[0] + a2_rat[0] + c1_rat * cap1 + c2_rat * cap2;
    for (const auto& y : y_rat) U += y;
    check(U == dual.at("certified_upper_bound").as_rat(), "Theorem 3 U mismatch");
    check(U < BigRat(3465, 100), "Theorem 3 U >= 34.65");

    // Step 1C: Uncolored planar-slice primal lower bound on C_7^3 (T=34)
    const Json& pr1 = cert.at("uncolored_primal");
    check(pr1.at("p").as_i64() == 7 && pr1.at("n").as_i64() == 3 && pr1.at("target_cap").as_i64() == 34, "1C header mismatch");
    vector<BigRat> f_rat(N, BigRat(0));
    set<int> seen_pi1;
    for (const auto& item : pr1.at("f_weights").as_arr()) {
        check(item.as_arr().size() == 2, "1C f_weight pair");
        int pi = (int)item.as_arr()[0].as_i64();
        BigRat w = item.as_arr()[1].as_rat();
        check(pi >= 0 && pi < (int)N && !seen_pi1.count(pi) && w >= BigRat(0), "bad f_weight");
        seen_pi1.insert(pi);
        f_rat[pi] = w;
    }
    vector<vector<BigRat>> E1u(3, vector<BigRat>(N, BigRat(0))), E2u(8, vector<BigRat>(N, BigRat(0)));
    for (int di = 0; di < 2; ++di)
        for (int j = 0; j < 3; ++j) {
            vector<int> pr = {0, 0, 2 + di};
            for (int t = 0; t < j; ++t) pr[t] = 1;
            sort(pr.begin(), pr.end());
            E1u[1 + di][gm.allowed_idx[pr]] -= BigRat(comb_i64(2, j));
        }
    for (int qi = 0; qi < 7; ++qi) {
        int64_t oq = orbit_size_vec({pairs7[qi].first, pairs7[qi].second});
        for (int j = 0; j < 2; ++j) {
            vector<int> pr = {pairs7[qi].first, pairs7[qi].second, j};
            sort(pr.begin(), pr.end());
            E2u[1 + qi][gm.allowed_idx[pr]] -= BigRat(oq, 2);
        }
    }
    set<array<int, 3>> valid_1du;
    for (int m = 0; m < 128; ++m) {
        if (m & (((m << 1) | (m >> 6)) & 127)) continue;
        vector<int> pts; for (int i = 0; i < 7; ++i) if ((m >> i) & 1) pts.push_back(i);
        array<int, 3> pr = {(int)pts.size(), 0, 0};
        for (size_t i = 0; i < pts.size(); ++i)
            for (size_t j = i + 1; j < pts.size(); ++j)
                pr[1 + min((pts[i]-pts[j]+7)%7, (pts[j]-pts[i]+7)%7) - 2]++;
        valid_1du.insert(pr);
    }
    BigRat sum_z(0), lhs1[3];
    for (const auto& it : pr1.at("z_1d_uncolored").as_arr()) {
        const auto& pr_arr = it.at("profile").as_arr();
        check(pr_arr.size() == 3, "1C 1D profile len != 3");
        array<int, 3> pr = {(int)pr_arr[0].as_i64(), (int)pr_arr[1].as_i64(), (int)pr_arr[2].as_i64()};
        check(valid_1du.count(pr) > 0, "invalid 1D uncolored profile");
        BigRat w = it.at("weight").as_rat(); check(w >= BigRat(0), "z>=0");
        sum_z += w;
        for (int r = 0; r < 3; ++r) lhs1[r] += BigRat(pr[r]) * w;
    }
    check(sum_z <= cap1, "1C cap1");
    for (int r = 0; r < 3; ++r) {
        BigRat rhs(r == 0 ? 1 : 0);
        for (size_t pi = 0; pi < N; ++pi) rhs -= E1u[r][pi] * f_rat[pi];
        check(lhs1[r] == rhs, "1C 1D eq");
    }
    BigRat sum_x(0), lhs2[8];
    for (const auto& it : pr1.at("x_2d_uncolored").as_arr()) {
        vector<pair<int, int>> pts;
        for (const auto& v : it.at("points").as_arr()) {
            const auto& va = v.as_arr();
            check(va.size() == 2, "1C 2D point len != 2");
            pts.push_back({(int)va[0].as_i64(), (int)va[1].as_i64()});
        }
        int pr[8] = {(int)pts.size(), 0, 0, 0, 0, 0, 0, 0};
        for (size_t i = 0; i < pts.size(); ++i) {
            check(pts[i].first >= 0 && pts[i].first < 7 && pts[i].second >= 0 && pts[i].second < 7, "1C range");
            for (size_t j = i + 1; j < pts.size(); ++j) {
                int d1 = min((pts[i].first-pts[j].first+7)%7, (pts[j].first-pts[i].first+7)%7);
                int d2 = min((pts[i].second-pts[j].second+7)%7, (pts[j].second-pts[i].second+7)%7);
                check(max(d1, d2) >= 2, "1C 2D not indep");
                pr[1 + p2_idx[{min(d1, d2), max(d1, d2)}]]++;
            }
        }
        const auto& pr2_arr = it.at("profile").as_arr();
        check(pr2_arr.size() == 8, "1C 2D profile len != 8");
        for (int r = 0; r < 8; ++r) check(pr[r] == pr2_arr[r].as_i64(), "1C profile mismatch");
        BigRat w = it.at("weight").as_rat(); check(w >= BigRat(0), "x>=0");
        sum_x += w;
        for (int r = 0; r < 8; ++r) lhs2[r] += BigRat(pr[r]) * w;
    }
    check(sum_x <= cap2, "1C cap2");
    for (int r = 0; r < 8; ++r) {
        BigRat rhs(r == 0 ? 1 : 0);
        for (size_t pi = 0; pi < N; ++pi) rhs -= E2u[r][pi] * f_rat[pi];
        check(lhs2[r] == rhs, "1C 2D eq");
    }
    for (size_t qi = 0; qi < gm.nonzeros.size(); ++qi) {
        BigRat s(1);
        for (size_t pi = 0; pi < N; ++pi) {
            if (f_rat[pi].num.is_zero()) continue;
            BigRat c_lo(0);
            for (int kk = 0; kk < 4; ++kk) c_lo += BigRat(gm.mult[qi][pi][kk]) * cb.cos_2pi[kk].first;
            s += f_rat[pi] * c_lo;
        }
        check(s >= BigRat(0), "1C Fourier");
    }
    BigRat LB(1);
    for (size_t pi = 0; pi < N; ++pi) LB += BigRat(orbit_size_vec(gm.allowed[pi])) * f_rat[pi];
    check(LB == pr1.at("certified_lower_bound").as_rat(), "1C LB mismatch");
    check(LB > U + BigRat(35, 100), "Theorem 3 strict gap failed");

    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    cout << "[VERIFIED] Theorem 3 (C_7^3, T=34): two-layer+H_5 dual U = " << U.dec_str(8)
         << " < Uncolored LB = " << LB.dec_str(8) << " (all 325,948 boxes & H_5 odd girth 21 checked in "
         << ms << " ms)\n";
}

// =========================================================================
// 6. Verify Theorems 4 and 5 (C_7^{3,4,5} & C_9^{4,5,6} Primal Barriers)
// =========================================================================

static void verify_thm2_file(const string& path) {
    auto t0 = chrono::steady_clock::now();
    Json cert = load_json(path);
    int p = (int)cert.at("p").as_i64();
    int rmax = (p - 1) / 2;
    CosBrackets cb = verify_cosine_brackets(p, cert.at("cosine_brackets_p" + to_string(p)));

    vector<pair<int, int>> pairs2;
    map<pair<int, int>, int> p2_idx;
    for (int a = 0; a <= rmax; ++a)
        for (int b = a; b <= rmax; ++b)
            if (b >= 2) { p2_idx[{a, b}] = (int)pairs2.size(); pairs2.push_back({a, b}); }
    int np2 = (int)pairs2.size(), nd1 = rmax - 1;
    int neq1 = 1 + 2 * nd1, neq2 = 1 + 2 * np2;

    struct ExpSched { int p, n; int64_t target; string mode; };
    vector<ExpSched> exp_sched;
    if (p == 7) exp_sched = {{7,3,34,"complete_aut_orbit"}, {7,4,115,"complete_aut_orbit"}, {7,5,401,"complete_aut_orbit"}};
    else if (p == 9) exp_sched = {{9,4,348,"complete_aut_orbit"}, {9,5,1547,"hist_30x30"}, {9,6,6784,"hist_30x30"}};
    else check(false, "Unexpected p in Theorems 4-5 cert");
    const auto& inst_arr = cert.at("instances").as_arr();
    check(inst_arr.size() == exp_sched.size(), "Unexpected Theorems 4-5 instance count");

    for (size_t ii = 0; ii < inst_arr.size(); ++ii) {
        const auto& inst = inst_arr[ii];
        check(inst.at("p").as_i64() == p, "p mismatch");
        int n = (int)inst.at("n").as_i64();
        int64_t target = inst.at("target_cap").as_i64();
        string psd_mode = inst.has("psd_mode") ? inst.at("psd_mode").as_str() : "complete_aut_orbit";
        check(p == exp_sched[ii].p && n == exp_sched[ii].n && target == exp_sched[ii].target && psd_mode == exp_sched[ii].mode,
              "Unexpected Theorems 4-5 instance header");
        GlobalModel gm = build_global_mult(p, n);
        size_t N = gm.allowed.size();
        int k = n - 2;

        vector<BigRat> f_rat(N, BigRat(0));
        set<int> seen_pi;
        for (const auto& item : inst.at("f_weights").as_arr()) {
            check(item.as_arr().size() == 2, "f_weight pair");
            int pi = (int)item.as_arr()[0].as_i64();
            BigRat w = item.as_arr()[1].as_rat();
            check(pi >= 0 && pi < (int)N && !seen_pi.count(pi) && w >= BigRat(0), "bad f_weight");
            seen_pi.insert(pi);
            f_rat[pi] = w;
        }
        vector<vector<BigRat>> E1(neq1, vector<BigRat>(N, BigRat(0)));
        for (int di = 0; di < nd1; ++di) {
            int dval = 2 + di;
            for (int j = 0; j < n - 1; ++j) {
                vector<int> pin(n - 1 - j, 0); pin.insert(pin.end(), j, 1); pin.push_back(dval); sort(pin.begin(), pin.end());
                vector<int> pex(n - 2 - j, 0); pex.insert(pex.end(), j + 1, 1); pex.push_back(dval); sort(pex.begin(), pex.end());
                E1[1 + di][gm.allowed_idx[pin]] -= BigRat(comb_i64(n - 2, j));
                E1[1 + nd1 + di][gm.allowed_idx[pex]] -= BigRat(comb_i64(n - 2, j));
            }
        }
        vector<vector<BigRat>> E2(neq2, vector<BigRat>(N, BigRat(0)));
        for (int qi = 0; qi < np2; ++qi) {
            int64_t oq = orbit_size_vec({pairs2[qi].first, pairs2[qi].second});
            for (int j = 0; j < k; ++j) {
                vector<int> pin = {pairs2[qi].first, pairs2[qi].second};
                pin.insert(pin.end(), k - j, 0); pin.insert(pin.end(), j, 1); sort(pin.begin(), pin.end());
                vector<int> pex = {pairs2[qi].first, pairs2[qi].second};
                pex.insert(pex.end(), k - 1 - j, 0); pex.insert(pex.end(), j + 1, 1); sort(pex.begin(), pex.end());
                E2[1 + qi][gm.allowed_idx[pin]] -= BigRat(oq * comb_i64(k - 1, j), 2);
                E2[1 + np2 + qi][gm.allowed_idx[pex]] -= BigRat(oq * comb_i64(k - 1, j), 2);
            }
        }

        // Caps
        int64_t pn1 = 1, pn2 = 1;
        for (int i = 0; i < n - 1; ++i) pn1 *= p;
        for (int i = 0; i < n - 2; ++i) pn2 *= p;
        BigRat cap1(BigInt(pn1), BigInt(target) * BigInt(1LL << (n - 1)));
        BigRat cap2(BigInt(pn2), BigInt(target) * BigInt(1LL << (n - 2)));

        // 1D boxes
        vector<BigRat> lhs1(neq1, BigRat(0));
        BigRat sum_z(0);
        struct Box1 { uint16_t cA, cB; BigRat w; };
        vector<Box1> b1s;
        set<uint16_t> o1_set;
        for (const auto& b : inst.at("boxes_1d").as_arr()) {
            BigRat w = b.at("weight").as_rat(); check(w > BigRat(0), "1D w>0");
            vector<int> A, B;
            for (const auto& x : b.at("A").as_arr()) A.push_back((int)x.as_i64());
            for (const auto& x : b.at("B").as_arr()) B.push_back((int)x.as_i64());
            uint16_t cA = canonical_1d(A, p), cB = canonical_1d(B, p);
            // Check range, disjointness & union independence
            vector<int> U = A; U.insert(U.end(), B.begin(), B.end());
            for (size_t i = 0; i < U.size(); ++i) {
                check(U[i] >= 0 && U[i] < p, "1D box coord out of range");
                for (size_t j = i + 1; j < U.size(); ++j)
                    check(min((U[i]-U[j]+p)%p, (U[j]-U[i]+p)%p) >= 2, "1D box not indep/disjoint");
            }
            vector<int> L1(neq1, 0);
            L1[0] = (int)U.size();
            for (const auto& L : {A, B})
                for (size_t i = 0; i < L.size(); ++i)
                    for (size_t j = i + 1; j < L.size(); ++j)
                        L1[1 + min((L[i]-L[j]+p)%p, (L[j]-L[i]+p)%p) - 2]++;
            for (int a : A) for (int bb : B) L1[1 + nd1 + min((a-bb+p)%p, (bb-a+p)%p) - 2]++;
            sum_z += w;
            for (int r = 0; r < neq1; ++r) lhs1[r] += BigRat(L1[r]) * w;
            o1_set.insert(cA); o1_set.insert(cB);
            b1s.push_back({cA, cB, w});
        }
        check(sum_z <= cap1, "Theorems 4-5 cap1 violated");
        for (int r = 0; r < neq1; ++r) {
            BigRat rhs(r == 0 ? 1 : 0);
            for (size_t pi = 0; pi < N; ++pi) rhs -= E1[r][pi] * f_rat[pi];
            check(lhs1[r] == rhs, "Theorems 4-5 1D eq mismatch");
        }
        check((int64_t)o1_set.size() == inst.at("num_active_1d_orbits").as_i64(), "1D orbit count mismatch");
        map<uint16_t, size_t> o1_map;
        for (uint16_t u : o1_set) o1_map[u] = o1_map.size();
        size_t d1 = o1_map.size();
        vector<vector<BigRat>> M1(d1, vector<BigRat>(d1, BigRat(0)));
        for (const auto& b : b1s) {
            size_t ia = o1_map[b.cA], ib = o1_map[b.cB];
            BigRat hw = cb.r_lo * b.w / BigRat(2), w2 = b.w / BigRat(2);
            M1[ia][ia] += hw; M1[ib][ib] += hw; M1[ia][ib] += w2; M1[ib][ia] += w2;
        }
        BigRat piv1 = verify_ldlt_pd(M1, "C_" + to_string(p) + "^" + to_string(n) + " M1");

        // 2D boxes
        vector<BigRat> lhs2(neq2, BigRat(0));
        BigRat sum_x(0);
        struct Box2 { int sA, sB; vector<int> hA, hB; array<uint16_t, 9> cA, cB; BigRat w; };
        vector<Box2> b2s;
        set<array<uint16_t, 9>> o2_set;
        int64_t n_sl = 0;
        for (const auto& b : inst.at("boxes_2d").as_arr()) {
            BigRat w = b.at("weight").as_rat(); check(w > BigRat(0), "2D w>0");
            vector<pair<int, int>> A, B;
            for (const auto& pt : b.at("A").as_arr()) { check(pt.as_arr().size() == 2, "2D pt len"); A.push_back({(int)pt.as_arr()[0].as_i64(), (int)pt.as_arr()[1].as_i64()}); }
            for (const auto& pt : b.at("B").as_arr()) { check(pt.as_arr().size() == 2, "2D pt len"); B.push_back({(int)pt.as_arr()[0].as_i64(), (int)pt.as_arr()[1].as_i64()}); }
            vector<pair<int, int>> U = A; U.insert(U.end(), B.begin(), B.end());
            for (size_t i = 0; i < U.size(); ++i) {
                check(U[i].first >= 0 && U[i].first < p && U[i].second >= 0 && U[i].second < p, "2D range");
                for (size_t j = i + 1; j < U.size(); ++j) {
                    int d1_ = min((U[i].first-U[j].first+p)%p, (U[j].first-U[i].first+p)%p);
                    int d2_ = min((U[i].second-U[j].second+p)%p, (U[j].second-U[i].second+p)%p);
                    check(max(d1_, d2_) >= 2, "2D box not indep/disjoint");
                }
            }
            vector<int> hA(np2, 0), hB(np2, 0), hE(np2, 0);
            for (size_t i = 0; i < A.size(); ++i)
                for (size_t j = i + 1; j < A.size(); ++j) {
                    int d1_ = min((A[i].first-A[j].first+p)%p, (A[j].first-A[i].first+p)%p);
                    int d2_ = min((A[i].second-A[j].second+p)%p, (A[j].second-A[i].second+p)%p);
                    hA[p2_idx[{min(d1_, d2_), max(d1_, d2_)}]]++;
                }
            for (size_t i = 0; i < B.size(); ++i)
                for (size_t j = i + 1; j < B.size(); ++j) {
                    int d1_ = min((B[i].first-B[j].first+p)%p, (B[j].first-B[i].first+p)%p);
                    int d2_ = min((B[i].second-B[j].second+p)%p, (B[j].second-B[i].second+p)%p);
                    hB[p2_idx[{min(d1_, d2_), max(d1_, d2_)}]]++;
                }
            for (auto a : A) for (auto bb : B) {
                int d1_ = min((a.first-bb.first+p)%p, (bb.first-a.first+p)%p);
                int d2_ = min((a.second-bb.second+p)%p, (bb.second-a.second+p)%p);
                hE[p2_idx[{min(d1_, d2_), max(d1_, d2_)}]]++;
            }
            sum_x += w;
            lhs2[0] += BigRat((int)U.size()) * w;
            for (int q = 0; q < np2; ++q) {
                lhs2[1 + q] += BigRat(hA[q] + hB[q]) * w;
                lhs2[1 + np2 + q] += BigRat(hE[q]) * w;
            }
            auto cA = canonical_2d(A, p), cB = canonical_2d(B, p);
            if (cA == cB) n_sl++;
            o2_set.insert(cA); o2_set.insert(cB);
            b2s.push_back({(int)A.size(), (int)B.size(), std::move(hA), std::move(hB), cA, cB, w});
        }
        check(sum_x <= cap2, "Theorems 4-5 cap2 violated");
        check(n_sl == inst.at("num_selfloop_2d_boxes").as_i64(), "selfloop count mismatch");
        for (int r = 0; r < neq2; ++r) {
            BigRat rhs(r == 0 ? 1 : 0);
            for (size_t pi = 0; pi < N; ++pi) rhs -= E2[r][pi] * f_rat[pi];
            check(lhs2[r] == rhs, "Theorems 4-5 2D eq mismatch");
        }

        BigRat piv2;
        size_t d2 = 0;
        if (psd_mode == "complete_aut_orbit") {
            int64_t exp_d2 = inst.has("num_active_2d_orbits") ? inst.at("num_active_2d_orbits").as_i64() : inst.at("psd_2d_dim").as_i64();
            check((int64_t)o2_set.size() == exp_d2, "2D orbit count mismatch");
            map<array<uint16_t, 9>, size_t> o2_map;
            for (const auto& u : o2_set) o2_map[u] = o2_map.size();
            d2 = o2_map.size();
            vector<vector<BigRat>> M2(d2, vector<BigRat>(d2, BigRat(0)));
            for (const auto& b : b2s) {
                size_t ia = o2_map[b.cA], ib = o2_map[b.cB];
                BigRat hw = cb.r_lo * b.w / BigRat(2), w2 = b.w / BigRat(2);
                M2[ia][ia] += hw; M2[ib][ib] += hw; M2[ia][ib] += w2; M2[ib][ia] += w2;
            }
            piv2 = verify_ldlt_pd(M2, "C_" + to_string(p) + "^" + to_string(n) + " M2_orb");
        } else if (psd_mode == "hist_30x30") {
            check(p == 9 && inst.at("psd_2d_dim").as_i64() == 30, "expected 30x30");
            d2 = 30;
            vector<vector<BigRat>> M2(30, vector<BigRat>(30, BigRat(0)));
            for (const auto& b : b2s) {
                int sumA = 0, sumB = 0;
                for (int v : b.hA) sumA += v;
                for (int v : b.hB) sumB += v;
                check(sumA == b.sA * (b.sA - 1) / 2 && sumB == b.sB * (b.sB - 1) / 2, "span identity");
                int pA[30] = {0}, pB[30] = {0};
                pA[b.sA] = 1; pB[b.sB] = 1;
                for (int kk = 0; kk < 11; ++kk) { pA[19 + kk] = b.hA[kk]; pB[19 + kk] = b.hB[kk]; }
                vector<int> nzA, nzB;
                for (int i = 0; i < 30; ++i) { if (pA[i]) nzA.push_back(i); if (pB[i]) nzB.push_back(i); }
                BigRat hw = cb.r_lo * b.w / BigRat(2), w2 = b.w / BigRat(2);
                for (int i : nzA) for (int j : nzA) M2[i][j] += hw * BigRat(pA[i] * pA[j]);
                for (int i : nzB) for (int j : nzB) M2[i][j] += hw * BigRat(pB[i] * pB[j]);
                for (int i : nzA) for (int j : nzB) { BigRat v = w2 * BigRat(pA[i] * pB[j]); M2[i][j] += v; M2[j][i] += v; }
            }
            piv2 = verify_ldlt_pd(M2, "C_" + to_string(p) + "^" + to_string(n) + " M2_30x30");
        } else {
            check(false, "Unknown psd_mode: " + psd_mode);
        }

        // Global Fourier PSD with cos_2pi_lo
        for (size_t qi = 0; qi < gm.nonzeros.size(); ++qi) {
            BigRat s(1);
            for (size_t pi = 0; pi < N; ++pi) {
                if (f_rat[pi].num.is_zero()) continue;
                BigRat c_lo(0);
                for (int kk = 0; kk <= rmax; ++kk) c_lo += BigRat(gm.mult[qi][pi][kk]) * cb.cos_2pi[kk].first;
                s += f_rat[pi] * c_lo;
            }
            check(s >= BigRat(0), "Theorems 4-5 Fourier violated at qi=" + to_string(qi));
        }

        BigRat obj(1);
        for (size_t pi = 0; pi < N; ++pi) obj += BigRat(orbit_size_vec(gm.allowed[pi])) * f_rat[pi];
        check(obj == inst.at("certified_lower_bound").as_rat(), "Theorems 4-5 OBJ mismatch");
        check(obj > BigRat(target), "Theorems 4-5 OBJ <= target");

        cout << "[VERIFIED] Theorem " << (p == 7 ? 4 : 5) << " (C_" << p << "^" << n << ", T=" << target << ", " << psd_mode
             << "): OBJ = " << obj.dec_str(8) << " > " << target
             << " (1D dim=" << d1 << " piv=" << piv1.dec_str(9)
             << ", 2D dim=" << d2 << " piv=" << piv2.dec_str(9) << ")\n";
    }
    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    cout << "  -> " << path << " verified in " << ms << " ms\n";
}

// =========================================================================
// 7. Verify Theorem 6 (C_7^4 3D-slice LP and induced boxes)
// =========================================================================

static void verify_thm3(const string& path) {
    auto t0 = chrono::steady_clock::now();
    Json cert = load_json(path);
    check(cert.at("p").as_i64() == 7 && cert.at("n").as_i64() == 4 && cert.at("target_cap").as_i64() == 115 && cert.at("reigning_bound").as_i64() == 115, "Theorem 6 header");
    CosBrackets cb = verify_cosine_brackets(7, cert.at("cosine_brackets_p7"));

    GlobalModel gm = build_global_mult(7, 4);
    size_t N = gm.allowed.size();
    vector<vector<int>> p3_list;
    vector<int> tmp;
    gen_cwr(3, 3, 0, tmp, p3_list);
    vector<vector<int>> p3_allow;
    map<vector<int>, int> p3_idx;
    for (const auto& q : p3_list) if (q.back() >= 2) { p3_idx[q] = (int)p3_allow.size(); p3_allow.push_back(q); }
    check(p3_allow.size() == 16, "16 3D orbits");

    vector<BigRat> f_rat(N, BigRat(0));
    set<int> seen_pi3;
    for (const auto& item : cert.at("f_weights").as_arr()) {
        check(item.as_arr().size() == 2, "Theorem 6 f_weight pair");
        int pi = (int)item.as_arr()[0].as_i64();
        BigRat w = item.as_arr()[1].as_rat();
        check(pi >= 0 && pi < (int)N && !seen_pi3.count(pi) && w >= BigRat(0), "Theorem 6 f_weight");
        seen_pi3.insert(pi);
        f_rat[pi] = w;
    }

    vector<vector<BigRat>> E3(17, vector<BigRat>(N, BigRat(0)));
    for (int qi = 0; qi < 16; ++qi) {
        int64_t oq = orbit_size_vec(p3_allow[qi]);
        vector<int> p0 = p3_allow[qi]; p0.push_back(0); sort(p0.begin(), p0.end());
        vector<int> p1 = p3_allow[qi]; p1.push_back(1); sort(p1.begin(), p1.end());
        E3[1 + qi][gm.allowed_idx[p0]] -= BigRat(oq, 2);
        E3[1 + qi][gm.allowed_idx[p1]] -= BigRat(oq, 2);
    }

    BigRat cap3(7, 230);
    check(cap3 == cert.at("cap3_rhs").as_rat(), "cap3 mismatch");
    vector<BigRat> lhs3(17, BigRat(0));
    BigRat sum_y(0);
    vector<pair<vector<array<int, 3>>, BigRat>> sets_v;
    for (const auto& item : cert.at("sets_3d_c7").as_arr()) {
        vector<array<int, 3>> pts;
        set<array<int, 3>> seen_pt;
        for (const auto& v : item.at("points").as_arr()) {
            check(v.as_arr().size() == 3, "3D pt len");
            array<int, 3> pt = {(int)v.as_arr()[0].as_i64(), (int)v.as_arr()[1].as_i64(), (int)v.as_arr()[2].as_i64()};
            for (int c = 0; c < 3; ++c) check(pt[c] >= 0 && pt[c] < 7, "3D coord range");
            check(seen_pt.insert(pt).second, "Duplicate 3D vertex");
            pts.push_back(pt);
        }
        int pr[17] = {(int)pts.size()};
        for (size_t i = 0; i < pts.size(); ++i)
            for (size_t j = i + 1; j < pts.size(); ++j) {
                vector<int> ds = {
                    min((pts[i][0]-pts[j][0]+7)%7, (pts[j][0]-pts[i][0]+7)%7),
                    min((pts[i][1]-pts[j][1]+7)%7, (pts[j][1]-pts[i][1]+7)%7),
                    min((pts[i][2]-pts[j][2]+7)%7, (pts[j][2]-pts[i][2]+7)%7)
                };
                sort(ds.begin(), ds.end());
                check(ds[2] >= 2, "3D set not independent!");
                pr[1 + p3_idx[ds]]++;
            }
        const auto& pr3_arr = item.at("profile_3d").as_arr();
        check(pr3_arr.size() == 17, "3D profile len != 17");
        for (int r = 0; r < 17; ++r) check(pr[r] == pr3_arr[r].as_i64(), "3D profile mismatch");
        BigRat w = item.at("weight").as_rat(); check(w > BigRat(0), "y>0");
        sum_y += w;
        for (int r = 0; r < 17; ++r) lhs3[r] += BigRat(pr[r]) * w;
        sets_v.push_back({std::move(pts), w});
    }
    check(sum_y <= cap3, "Theorem 6 cap3 violated");
    for (int r = 0; r < 17; ++r) {
        BigRat rhs(r == 0 ? 1 : 0);
        for (size_t pi = 0; pi < N; ++pi) rhs -= E3[r][pi] * f_rat[pi];
        check(lhs3[r] == rhs, "Theorem 6 3D eq mismatch");
    }

    // Explicitly verify induced 2D & 1D Pascal equations and caps at T=115!
    vector<pair<int, int>> pairs2;
    map<pair<int, int>, int> p2_idx;
    for (int a = 0; a <= 3; ++a)
        for (int b = a; b <= 3; ++b)
            if (b >= 2) { p2_idx[{a, b}] = (int)pairs2.size(); pairs2.push_back({a, b}); }
    BigRat lhs2_sz(0), sum_x2(0), lhs1_sz(0), sum_z1(0);
    BigRat lhs2_in[7], lhs2_ex[7], lhs1_in[2], lhs1_ex[2];
    for (const auto& [pts, w] : sets_v) {
        BigRat wb2 = w / BigRat(6), wb1 = w / BigRat(24);
        for (int ax = 0; ax < 3; ++ax) {
            int o0 = (ax == 0 ? 1 : 0), o1 = (ax == 2 ? 1 : 2);
            vector<pair<int, int>> layers[7];
            for (const auto& pt : pts) layers[pt[ax]].push_back({pt[o0], pt[o1]});
            for (int t = 0; t < 7; ++t) {
                const auto& A = layers[t]; const auto& B = layers[(t + 1) % 7];
                sum_x2 += wb2;
                lhs2_sz += wb2 * BigRat((int)(A.size() + B.size()));
                for (const auto* L : {&A, &B})
                    for (size_t i = 0; i < L->size(); ++i)
                        for (size_t j = i + 1; j < L->size(); ++j) {
                            int d0 = min(((*L)[i].first-(*L)[j].first+7)%7, ((*L)[j].first-(*L)[i].first+7)%7);
                            int d1 = min(((*L)[i].second-(*L)[j].second+7)%7, ((*L)[j].second-(*L)[i].second+7)%7);
                            lhs2_in[p2_idx[{min(d0, d1), max(d0, d1)}]] += wb2;
                        }
                for (auto a : A) for (auto b : B) {
                    int d0 = min((a.first-b.first+7)%7, (b.first-a.first+7)%7);
                    int d1 = min((a.second-b.second+7)%7, (b.second-a.second+7)%7);
                    lhs2_ex[p2_idx[{min(d0, d1), max(d0, d1)}]] += wb2;
                }
            }
        }
        for (int free_ax = 0; free_ax < 3; ++free_ax) {
            int o0 = (free_ax == 0 ? 1 : 0), o1 = (free_ax == 2 ? 1 : 2);
            pair<int, int> ord_o[2] = {{o0, o1}, {o1, o0}};
            for (auto [step_ax, side_ax] : ord_o) {
                for (int sb = 0; sb < 7; ++sb) {
                    vector<int> lines[7];
                    for (const auto& pt : pts)
                        if (pt[side_ax] == sb || pt[side_ax] == (sb + 1) % 7) lines[pt[step_ax]].push_back(pt[free_ax]);
                    for (int t = 0; t < 7; ++t) {
                        const auto& A = lines[t]; const auto& B = lines[(t + 1) % 7];
                        sum_z1 += wb1;
                        lhs1_sz += wb1 * BigRat((int)(A.size() + B.size()));
                        for (const auto* L : {&A, &B})
                            for (size_t i = 0; i < L->size(); ++i)
                                for (size_t j = i + 1; j < L->size(); ++j)
                                    lhs1_in[min(((*L)[i]-(*L)[j]+7)%7, ((*L)[j]-(*L)[i]+7)%7) - 2] += wb1;
                        for (int a : A) for (int b : B)
                            lhs1_ex[min((a-b+7)%7, (b-a+7)%7) - 2] += wb1;
                    }
                }
            }
        }
    }
    check(lhs2_sz == BigRat(1) && sum_x2 <= BigRat(49, 4 * 115), "Induced 2D norm/cap");
    check(lhs1_sz == BigRat(1) && sum_z1 <= BigRat(343, 8 * 115), "Induced 1D norm/cap");
    for (int qi = 0; qi < 7; ++qi) {
        int64_t oq = orbit_size_vec({pairs2[qi].first, pairs2[qi].second});
        BigRat r_in(0), r_ex(0);
        for (int j = 0; j < 2; ++j) {
            vector<int> pin = {pairs2[qi].first, pairs2[qi].second}; pin.insert(pin.end(), 2 - j, 0); pin.insert(pin.end(), j, 1); sort(pin.begin(), pin.end());
            vector<int> pex = {pairs2[qi].first, pairs2[qi].second}; pex.insert(pex.end(), 1 - j, 0); pex.insert(pex.end(), j + 1, 1); sort(pex.begin(), pex.end());
            r_in += BigRat(oq * comb_i64(1, j), 2) * f_rat[gm.allowed_idx[pin]];
            r_ex += BigRat(oq * comb_i64(1, j), 2) * f_rat[gm.allowed_idx[pex]];
        }
        check(lhs2_in[qi] == r_in && lhs2_ex[qi] == r_ex, "Induced 2D Pascal mismatch");
    }
    for (int di = 0; di < 2; ++di) {
        BigRat r_in(0), r_ex(0);
        for (int j = 0; j < 3; ++j) {
            vector<int> pin(3 - j, 0); pin.insert(pin.end(), j, 1); pin.push_back(2 + di); sort(pin.begin(), pin.end());
            vector<int> pex(2 - j, 0); pex.insert(pex.end(), j + 1, 1); pex.push_back(2 + di); sort(pex.begin(), pex.end());
            r_in += BigRat(comb_i64(2, j)) * f_rat[gm.allowed_idx[pin]];
            r_ex += BigRat(comb_i64(2, j)) * f_rat[gm.allowed_idx[pex]];
        }
        check(lhs1_in[di] == r_in && lhs1_ex[di] == r_ex, "Induced 1D Pascal mismatch");
    }

    for (size_t qi = 0; qi < gm.nonzeros.size(); ++qi) {
        BigRat s(1);
        for (size_t pi = 0; pi < N; ++pi) {
            if (f_rat[pi].num.is_zero()) continue;
            BigRat c_lo(0);
            for (int kk = 0; kk < 4; ++kk) c_lo += BigRat(gm.mult[qi][pi][kk]) * cb.cos_2pi[kk].first;
            s += f_rat[pi] * c_lo;
        }
        check(s >= BigRat(0), "Theorem 6 Fourier violated");
    }
    BigRat obj(1);
    for (size_t pi = 0; pi < N; ++pi) obj += BigRat(orbit_size_vec(gm.allowed[pi])) * f_rat[pi];
    check(obj == cert.at("certified_lower_bound").as_rat(), "Theorem 6 OBJ mismatch");
    check(obj > BigRat(115), "Theorem 6 OBJ <= 115");

    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    cout << "[VERIFIED] Theorem 6 (C_7^4, T=115, 3D-slice LP and induced boxes): OBJ = " << obj.dec_str(8)
         << " > 115 (" << sets_v.size() << " sets, induced 1D & 2D Pascal exact), in " << ms << " ms\n";
}

int main(int argc, char** argv) {
    auto t0 = chrono::steady_clock::now();
    string cert_dir = (argc > 1) ? string(argv[1]) : "certs";
    string only = (argc > 2) ? string(argv[2]) : "all";
    check(only == "all" || only == "theorem3" || only == "theorem4" || only == "theorem5" || only == "theorem6",
          "Unknown verification tag: " + only);
    if (only == "all" || only == "theorem3") verify_thm1(cert_dir + "/cert_theorem3_c7_3_h5_dual.json");
    if (only == "all" || only == "theorem4") verify_thm2_file(cert_dir + "/cert_theorem4_c7_barriers.json");
    if (only == "all" || only == "theorem5") verify_thm2_file(cert_dir + "/cert_theorem5_c9_barriers.json");
    if (only == "all" || only == "theorem6") verify_thm3(cert_dir + "/cert_theorem6_c7_4_3d_slices.json");
    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    cout << "check_cpp: all checks held for the four certificates, in " << ms << " ms.\n";
    return 0;
}
