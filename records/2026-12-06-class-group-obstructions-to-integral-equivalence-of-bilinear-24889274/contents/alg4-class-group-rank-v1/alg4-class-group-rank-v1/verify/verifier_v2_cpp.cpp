// Clean-Room Verifier V2 (Standalone C++17, ZERO floating-point types/headers, ZERO shared code with V1).
// Implements exact arbitrary-precision BigInt / BigRat, strict integer-only JSON parser,
// all 4 theorem verification suites (including direct raw source_schemes.json cross-check),
// all 3 zero-SAT exhaustive F_2 lower-bound proofs, and 12/12 adversarial tamper/mutation tests (all must fail).
//
// Compile: clang++ -std=c++17 -O2 -Wall -Wextra -Werror verifier_v2_cpp.cpp -o /tmp/v2_alg4 && /tmp/v2_alg4
#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct VerifyFail : public std::runtime_error {
    explicit VerifyFail(const std::string& m) : std::runtime_error(m) {}
};
#define CHECK(cond, msg) do { if (!(cond)) throw VerifyFail(msg); } while (0)

// ---------------------------------------------------------------------------
// Arbitrary-precision exact BigInt (base 10^9) & BigRat
// ---------------------------------------------------------------------------
struct BigInt {
    static constexpr uint32_t BASE = 1000000000u;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) { sign = 0; return; }
        uint64_t u;
        if (v < 0) { sign = -1; u = (uint64_t)(-(v + 1)) + 1ull; }
        else { sign = 1; u = (uint64_t)v; }
        while (u > 0) { d.push_back((uint32_t)(u % BASE)); u /= BASE; }
    }
    static BigInt from_string(const std::string& s) {
        CHECK(!s.empty(), "empty integer string");
        size_t pos = 0;
        int sg = 1;
        if (s[pos] == '-') { sg = -1; ++pos; }
        else if (s[pos] == '+') { ++pos; }
        CHECK(pos < s.size(), "sign-only integer");
        BigInt res;
        for (; pos < s.size(); ++pos) {
            CHECK(std::isdigit((unsigned char)s[pos]), "non-digit in BigInt");
            res = res * BigInt(10) + BigInt((int64_t)(s[pos] - '0'));
        }
        if (res.sign != 0) res.sign = sg;
        return res;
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
        for (size_t i = a.d.size(); i-- > 0; )
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    bool operator==(const BigInt& o) const { return sign == o.sign && d == o.d; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const {
        if (sign != o.sign) return sign < o.sign;
        if (sign == 0) return false;
        return sign > 0 ? cmp_abs(*this, o) < 0 : cmp_abs(*this, o) > 0;
    }
    bool operator<=(const BigInt& o) const { return !(o < *this); }
    bool operator>(const BigInt& o) const { return o < *this; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            r.d[i] = (uint32_t)(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.d.push_back((uint32_t)carry);
        r.sign = r.d.empty() ? 0 : 1;
        return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        // assumes |a| >= |b|
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t diff = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0) - borrow;
            if (diff < 0) { diff += BASE; borrow = 1; } else borrow = 0;
            r.d[i] = (uint32_t)diff;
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
    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + (uint64_t)d[i] * o.d[j] + carry;
                r.d[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) r.d[i + o.d.size()] += (uint32_t)carry;
        }
        r.sign = sign * o.sign;
        r.trim();
        return r;
    }
    uint32_t mod_u32(uint32_t m) const {
        uint64_t rem = 0;
        for (size_t i = d.size(); i-- > 0; ) rem = (rem * BASE + d[i]) % m;
        return (uint32_t)rem;
    }
    BigInt div_u32(uint32_t m) const {
        BigInt q;
        q.d.resize(d.size(), 0);
        uint64_t rem = 0;
        for (size_t i = d.size(); i-- > 0; ) {
            uint64_t cur = rem * BASE + d[i];
            q.d[i] = (uint32_t)(cur / m);
            rem = cur % m;
        }
        q.sign = sign;
        q.trim();
        return q;
    }
    static void divmod(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
        CHECK(!b.is_zero(), "BigInt division by zero");
        BigInt A = a.abs(), B = b.abs();
        if (cmp_abs(A, B) < 0) { q = BigInt(0); r = a; return; }
        if (B.d.size() == 1) {
            q = A.div_u32(B.d[0]);
            r = BigInt((int64_t)A.mod_u32(B.d[0]));
            if (!q.is_zero()) q.sign = a.sign * b.sign;
            if (!r.is_zero()) r.sign = a.sign;
            return;
        }
        // Binary long division in base 10^9 limbs (simple, exact, fast for <= 300-bit integers)
        q = BigInt(0);
        r = BigInt(0);
        q.d.assign(A.d.size(), 0);
        for (size_t i = A.d.size(); i-- > 0; ) {
            // r = r * BASE + A.d[i]
            if (!r.is_zero()) r.d.insert(r.d.begin(), A.d[i]);
            else if (A.d[i] != 0) { r.d.push_back(A.d[i]); r.sign = 1; }
            uint32_t lo = 0, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = B * BigInt((int64_t)mid);
                if (cmp_abs(prod, r) <= 0) { best = mid; lo = mid + 1; }
                else { if (mid == 0) break; hi = mid - 1; }
            }
            q.d[i] = best;
            if (best > 0) r = sub_abs(r, B * BigInt((int64_t)best));
        }
        q.sign = a.sign * b.sign; q.trim();
        if (!r.is_zero()) r.sign = a.sign;
    }
    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs(); b = b.abs();
        while (!b.is_zero()) {
            BigInt q, r;
            divmod(a, b, q, r);
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }
    int64_t to_i64() const {
        CHECK(d.size() <= 2, "BigInt overflows i64");
        int64_t v = 0;
        for (size_t i = d.size(); i-- > 0; ) v = v * BASE + d[i];
        return sign < 0 ? -v : v;
    }
};

struct BigRat {
    BigInt num, den;
    BigRat() : num(0), den(1) {}
    BigRat(int64_t v) : num(v), den(1) {}
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { norm(); }
    void norm() {
        CHECK(!den.is_zero(), "BigRat zero denominator");
        if (den.sign < 0) { num = -num; den = -den; }
        if (num.is_zero()) { den = BigInt(1); return; }
        BigInt g = BigInt::gcd(num, den);
        if (g != BigInt(1)) {
            BigInt q, r;
            BigInt::divmod(num, g, q, r); num = q;
            BigInt::divmod(den, g, q, r); den = q;
        }
    }
    bool is_zero() const { return num.is_zero(); }
    bool is_int() const { return den == BigInt(1); }
    BigRat operator-() const { return BigRat(-num, den); }
    BigRat operator+(const BigRat& o) const { return BigRat(num * o.den + o.num * den, den * o.den); }
    BigRat operator-(const BigRat& o) const { return BigRat(num * o.den - o.num * den, den * o.den); }
    BigRat operator*(const BigRat& o) const { return BigRat(num * o.num, den * o.den); }
    BigRat operator/(const BigRat& o) const { return BigRat(num * o.den, den * o.num); }
    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
};

int vp_rat(const BigRat& q, uint32_t p) {
    if (q.is_zero()) return 1000000000;
    int v = 0;
    BigInt n = q.num.abs(), dn = q.den;
    while (n.mod_u32(p) == 0) { ++v; n = n.div_u32(p); }
    while (dn.mod_u32(p) == 0) { --v; dn = dn.div_u32(p); }
    return v;
}

BigRat pow_rat(BigRat base, int exp) {
    BigRat r(1);
    while (exp > 0) {
        if (exp & 1) r = r * base;
        base = base * base;
        exp >>= 1;
    }
    return r;
}

// ---------------------------------------------------------------------------
// Strict Integer-Only JSON Parser (rejects ANY floating-point token!)
// ---------------------------------------------------------------------------
struct Json {
    enum Type { NUL, BOOL, INT, STR, ARR, OBJ } type = NUL;
    bool bval = false;
    BigInt ival;
    std::string sval;
    std::vector<Json> arr;
    std::map<std::string, Json> obj;

    const Json& operator[](const std::string& k) const {
        CHECK(type == OBJ, "expected JSON object");
        auto it = obj.find(k);
        CHECK(it != obj.end(), "missing JSON key: " + k);
        return it->second;
    }
    Json& at_mut(const std::string& k) {
        CHECK(type == OBJ, "expected JSON object");
        return obj.at(k);
    }
    const Json& operator[](size_t i) const {
        CHECK(type == ARR && i < arr.size(), "JSON array index out of bounds");
        return arr[i];
    }
    int64_t as_i64() const { CHECK(type == INT, "expected JSON int"); return ival.to_i64(); }
    bool as_bool() const { CHECK(type == BOOL, "expected JSON bool"); return bval; }
    const std::string& as_str() const { CHECK(type == STR, "expected JSON str"); return sval; }
};

struct JsonParser {
    const std::string& s;
    size_t pos = 0;
    void skip_ws() { while (pos < s.size() && std::isspace((unsigned char)s[pos])) ++pos; }
    Json parse() {
        skip_ws();
        CHECK(pos < s.size(), "unexpected EOF in JSON");
        char c = s[pos];
        if (c == '{') return parse_obj();
        if (c == '[') return parse_arr();
        if (c == '"') { Json j; j.type = Json::STR; j.sval = parse_str(); return j; }
        if (c == 't') { CHECK(s.compare(pos, 4, "true") == 0, "bad true"); pos += 4; Json j; j.type = Json::BOOL; j.bval = true; return j; }
        if (c == 'f') { CHECK(s.compare(pos, 5, "false") == 0, "bad false"); pos += 5; Json j; j.type = Json::BOOL; j.bval = false; return j; }
        if (c == 'n') { CHECK(s.compare(pos, 4, "null") == 0, "bad null"); pos += 4; Json j; j.type = Json::NUL; return j; }
        return parse_int();
    }
    std::string parse_str() {
        CHECK(s[pos++] == '"', "expected quote");
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') {
                ++pos; CHECK(pos < s.size(), "bad escape");
                char e = s[pos++];
                if (e == '"' || e == '\\' || e == '/') out.push_back(e);
                else if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else out.push_back(e);
            } else out.push_back(s[pos++]);
        }
        CHECK(pos < s.size() && s[pos++] == '"', "unterminated string");
        return out;
    }
    Json parse_int() {
        size_t start = pos;
        if (s[pos] == '-') ++pos;
        CHECK(pos < s.size() && std::isdigit((unsigned char)s[pos]), "bad number");
        while (pos < s.size() && std::isdigit((unsigned char)s[pos])) ++pos;
        CHECK(pos >= s.size() || (s[pos] != '.' && s[pos] != 'e' && s[pos] != 'E'),
              "FORBIDDEN FLOAT TOKEN IN CERTIFICATE JSON");
        Json j; j.type = Json::INT; j.ival = BigInt::from_string(s.substr(start, pos - start));
        return j;
    }
    Json parse_arr() {
        ++pos;
        Json j; j.type = Json::ARR;
        skip_ws();
        if (pos < s.size() && s[pos] == ']') { ++pos; return j; }
        while (true) {
            j.arr.push_back(parse());
            skip_ws();
            CHECK(pos < s.size(), "unterminated array");
            if (s[pos] == ']') { ++pos; break; }
            CHECK(s[pos++] == ',', "expected comma in array");
        }
        return j;
    }
    Json parse_obj() {
        ++pos;
        Json j; j.type = Json::OBJ;
        skip_ws();
        if (pos < s.size() && s[pos] == '}') { ++pos; return j; }
        while (true) {
            skip_ws();
            std::string key = parse_str();
            skip_ws();
            CHECK(pos < s.size() && s[pos++] == ':', "expected colon");
            j.obj[key] = parse();
            skip_ws();
            CHECK(pos < s.size(), "unterminated object");
            if (s[pos] == '}') { ++pos; break; }
            CHECK(s[pos++] == ',', "expected comma in object");
        }
        return j;
    }
};

BigRat jrat(const Json& j) {
    CHECK(j.type == Json::ARR && j.arr.size() == 2, "expected [num, den]");
    CHECK(j.arr[1].ival > BigInt(0), "denominator must be > 0");
    return BigRat(j.arr[0].ival, j.arr[1].ival);
}

// ---------------------------------------------------------------------------
// Q(sqrt(-5)), O_H = Z[i, phi], Quaternions H, M_2(Q)
// ---------------------------------------------------------------------------
struct Q5 { BigRat a, b; };
Q5 q5_add(const Q5& x, const Q5& y) { return {x.a + y.a, x.b + y.b}; }
Q5 q5_sub(const Q5& x, const Q5& y) { return {x.a - y.a, x.b - y.b}; }
Q5 q5_mul(const Q5& x, const Q5& y) { return {x.a*y.a - BigRat(5)*x.b*y.b, x.a*y.b + x.b*y.a}; }
bool q5_eq(const Q5& x, const Q5& y) { return x.a == y.a && x.b == y.b; }
bool q5_in_OK(const Q5& x) { return x.a.is_int() && x.b.is_int(); }
bool q5_in_p2(const Q5& x) {
    if (!q5_in_OK(x)) return false;
    BigInt diff = x.a.num - x.b.num;
    return diff.mod_u32(2) == 0;
}
bool q5_in_p2_inv(const Q5& x) { return q5_in_p2({BigRat(2)*x.a, BigRat(2)*x.b}); }
Q5 j_q5(const Json& j) { return {jrat(j[0]), jrat(j[1])}; }
using M2Q5 = std::array<std::array<Q5, 2>, 2>;
M2Q5 j_m2q5(const Json& j) {
    M2Q5 M;
    for (int r=0;r<2;++r) for (int c=0;c<2;++c) M[r][c] = j_q5(j[r][c]);
    return M;
}
Q5 q5_det(const M2Q5& M) { return q5_sub(q5_mul(M[0][0], M[1][1]), q5_mul(M[0][1], M[1][0])); }
M2Q5 q5_mm2(const M2Q5& A, const M2Q5& B) {
    M2Q5 C;
    for (int r=0;r<2;++r) for (int c=0;c<2;++c)
        C[r][c] = q5_add(q5_mul(A[r][0], B[0][c]), q5_mul(A[r][1], B[1][c]));
    return C;
}
bool m2q5_eq(const M2Q5& A, const M2Q5& B) {
    for (int r=0;r<2;++r) for (int c=0;c<2;++c) if (!q5_eq(A[r][c], B[r][c])) return false;
    return true;
}
M2Q5 m2q5_neg(const M2Q5& A) {
    M2Q5 R;
    for (int r=0;r<2;++r) for (int c=0;c<2;++c) R[r][c] = {-A[r][c].a, -A[r][c].b};
    return R;
}
M2Q5 m2q5_subI(const M2Q5& A) {
    M2Q5 R = A;
    R[0][0] = q5_sub(R[0][0], {BigRat(1), BigRat(0)});
    R[1][1] = q5_sub(R[1][1], {BigRat(1), BigRat(0)});
    return R;
}
bool q5_generates_p2(const std::vector<Q5>& elems) {
    for (const auto& x : elems) if (!q5_in_p2(x)) return false;
    std::vector<std::pair<BigInt, BigInt>> vecs;
    for (const auto& x : elems) {
        vecs.push_back({x.a.num, x.b.num});
        vecs.push_back({BigInt(-5) * x.b.num, x.a.num});
    }
    BigInt g(0);
    for (size_t i=0;i<vecs.size();++i)
        for (size_t j=i+1;j<vecs.size();++j) {
            BigInt det = (vecs[i].first * vecs[j].second - vecs[i].second * vecs[j].first).abs();
            g = BigInt::gcd(g, det);
        }
    return g == BigInt(2);
}
bool q5_generates_p2_inv(const std::vector<Q5>& elems) {
    std::vector<Q5> scaled2;
    for (const auto& x : elems) scaled2.push_back({BigRat(2)*x.a, BigRat(2)*x.b});
    return q5_generates_p2(scaled2);
}
bool is_prime_u32(uint32_t n) {
    if (n < 2) return false;
    for (uint32_t d = 2; (uint64_t)d * d <= n; ++d) if (n % d == 0) return false;
    return true;
}

// O_H = Z[1, i, phi, i*phi]
using HF = std::array<BigRat, 4>;
HF q5_to_H(const Q5& x) { return {x.a, -x.b, BigRat(0), BigRat(2)*x.b}; }
HF hf_mul(const HF& x, const HF& y) {
    return {
        x[0]*y[0] - x[1]*y[1] + x[2]*y[2] - x[3]*y[3],
        x[0]*y[1] + x[1]*y[0] + x[2]*y[3] + x[3]*y[2],
        x[0]*y[2] - x[1]*y[3] + x[2]*y[0] - x[3]*y[1] + x[2]*y[2] - x[3]*y[3],
        x[0]*y[3] + x[1]*y[2] + x[2]*y[1] + x[3]*y[0] + x[2]*y[3] + x[3]*y[2]
    };
}
bool hf_is_int(const HF& x) { return x[0].is_int() && x[1].is_int() && x[2].is_int() && x[3].is_int(); }

// Quaternions H_Q
using Quat = std::array<BigRat, 4>;
Quat qmul(const Quat& a, const Quat& b) {
    return {
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0]
    };
}
BigRat trd(const Quat& a) { return BigRat(2) * a[0]; }
BigRat nrd(const Quat& a) { return a[0]*a[0] + a[1]*a[1] + a[2]*a[2] + a[3]*a[3]; }
Quat qinv(const Quat& a) {
    BigRat n = nrd(a); CHECK(!n.is_zero(), "zero quaternion inverse");
    return {a[0]/n, -a[1]/n, -a[2]/n, -a[3]/n};
}
Quat qsmul(const BigRat& c, const Quat& a) { return {c*a[0], c*a[1], c*a[2], c*a[3]}; }
Quat j_quat(const Json& j) { return {jrat(j[0]), jrat(j[1]), jrat(j[2]), jrat(j[3])}; }
int vpi(const Quat& a) { return vp_rat(nrd(a), 2); }
int ceil_div2(int x) { return (x >= 0) ? (x + 1) / 2 : x / 2; }

bool in_H_at_p(const Quat& q, uint32_t p) {
    if (p == 2) {
        return vp_rat(BigRat(2)*q[3], 2) >= 0 && vp_rat(q[0]-q[3], 2) >= 0 &&
               vp_rat(q[1]-q[3], 2) >= 0 && vp_rat(q[2]-q[3], 2) >= 0;
    }
    for (int i=0;i<4;++i) if (vp_rat(q[i], p) < 0) return false;
    return true;
}
bool in_H_dual_at_p(const Quat& o, uint32_t p) {
    const Quat BH[4] = {
        {BigRat(1),BigRat(0),BigRat(0),BigRat(0)},
        {BigRat(0),BigRat(1),BigRat(0),BigRat(0)},
        {BigRat(0),BigRat(0),BigRat(1),BigRat(0)},
        {BigRat(BigInt(1),BigInt(2)),BigRat(BigInt(1),BigInt(2)),BigRat(BigInt(1),BigInt(2)),BigRat(BigInt(1),BigInt(2))}
    };
    for (int i=0;i<4;++i) if (vp_rat(trd(qmul(o, BH[i])), p) < 0) return false;
    return true;
}

// 2x2 matrices over Q
using M2Q = std::array<std::array<BigRat, 2>, 2>;
M2Q m2_mul(const M2Q& A, const M2Q& B) {
    return {{{A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]},
             {A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]}}};
}
BigRat m2_tr(const M2Q& A) { return A[0][0] + A[1][1]; }
M2Q m2_inv(const M2Q& A) {
    BigRat d = A[0][0]*A[1][1] - A[0][1]*A[1][0]; CHECK(!d.is_zero(), "singular M2Q");
    return {{{A[1][1]/d, -A[0][1]/d}, {-A[1][0]/d, A[0][0]/d}}};
}
M2Q m2_smul(const BigRat& c, const M2Q& A) { return {{{c*A[0][0], c*A[0][1]}, {c*A[1][0], c*A[1][1]}}}; }
M2Q j_m2q(const Json& j) { return {{{jrat(j[0][0]), jrat(j[0][1])}, {jrat(j[1][0]), jrat(j[1][1])}}}; }

// ---------------------------------------------------------------------------
// Suite 1: Theorem 1B & 1C
// ---------------------------------------------------------------------------
void verify_q5_mm222(const std::vector<std::array<M2Q5, 3>>& terms) {
    for (int a=0;a<2;++a) for (int b=0;b<2;++b) for (int bp=0;bp<2;++bp)
      for (int c=0;c<2;++c) for (int cp=0;cp<2;++cp) for (int ap=0;ap<2;++ap) {
          Q5 acc{BigRat(0), BigRat(0)};
          for (const auto& t : terms)
              acc = q5_add(acc, q5_mul(q5_mul(t[0][a][b], t[1][bp][c]), t[2][cp][ap]));
          Q5 tgt{BigRat((b==bp && c==cp && a==ap) ? 1 : 0), BigRat(0)};
          CHECK(q5_eq(acc, tgt), "MM222 identity mismatch in Q(sqrt(-5))");
      }
}

void verify_suite_1(const Json& cert) {
    // Verify no a^2 + 5b^2 = 2
    for (int a=-2;a<=2;++a) for (int b=-2;b<=2;++b) CHECK(a*a + 5*b*b != 2, "p_2 principal?!");

    const Q5 q0{BigRat(0), BigRat(0)}, q1{BigRat(1), BigRat(0)}, qm1{BigRat(-1), BigRat(0)};
    const M2Q5 I2{{{q1, q0}, {q0, q1}}};
    const M2Q5 mI2{{{qm1, q0}, {q0, qm1}}};
    const M2Q5 E00{{{q1, q0}, {q0, q0}}};
    const M2Q5 E01{{{q0, q1}, {q0, q0}}};
    const M2Q5 E10{{{q0, q0}, {q1, q0}}};
    const M2Q5 E11{{{q0, q0}, {q0, q1}}};

    const Json& t1 = cert["theorem_1_dedekind_class_group"];
    const Json& s1b = t1["theorem_1b_scalar_obstruction"];
    CHECK(s1b["rank"].as_i64() == 14 && s1b["terms"].arr.size() == 14, "T1B rank");
    std::vector<std::array<M2Q5, 3>> p1b;
    for (const auto& tj : s1b["terms"].arr) p1b.push_back({j_m2q5(tj["O"]), j_m2q5(tj["P"]), j_m2q5(tj["Q"])});
    verify_q5_mm222(p1b);
    for (int idx : {8, 9, 10, 11})
        for (int k=0;k<3;++k) {
            Q5 dt = q5_det(p1b[idx][k]);
            CHECK(q5_eq(dt, q1) || q5_eq(dt, qm1), "T1B det != +-1");
            for (int r=0;r<2;++r) for (int c=0;c<2;++c) CHECK(q5_in_OK(p1b[idx][k][r][c]), "T1B not in O_K");
        }
    // Verify terms 8..11 lock Lambda_m=Lambda_n=Lambda_k and generate M_2(O_K)
    CHECK(m2q5_eq(p1b[8][0], I2) && m2q5_eq(p1b[8][1], I2) && m2q5_eq(p1b[8][2], I2), "T1B term 8 != (I,I,I)");
    CHECK(m2q5_eq(p1b[9][0], mI2) && m2q5_eq(p1b[9][1], I2) && m2q5_eq(p1b[9][2], I2), "T1B term 9 != (-I,I,I)");
    M2Q5 e01_1b = m2q5_subI(p1b[10][0]);
    M2Q5 e10_1b = m2q5_subI(p1b[10][1]);
    CHECK(m2q5_eq(p1b[10][2], I2) && m2q5_eq(e01_1b, E01) && m2q5_eq(e10_1b, E10), "T1B term 10 fails M_2(O_K) gen");
    CHECK(m2q5_eq(q5_mm2(e01_1b, e10_1b), E00) && m2q5_eq(q5_mm2(e10_1b, e01_1b), E11), "T1B E00/E11 gen");
    CHECK(m2q5_eq(p1b[11][0], m2q5_neg(p1b[10][0])) && m2q5_eq(p1b[11][1], p1b[10][1]) && m2q5_eq(p1b[11][2], p1b[10][2]), "T1B term 11");

    // Verify terms 12..13: O_* entries GENERATE p_2, P_* entries GENERATE p_2^{-1}, Q_* == I_2
    CHECK(q5_generates_p2({p1b[12][0][0][0], p1b[12][0][0][1], p1b[12][0][1][0], p1b[12][0][1][1]}), "T1B O_* fails to generate p_2");
    CHECK(q5_generates_p2_inv({p1b[12][1][0][0], p1b[12][1][0][1], p1b[12][1][1][0], p1b[12][1][1][1]}), "T1B P_* fails to generate p_2^-1");
    CHECK(m2q5_eq(p1b[12][2], I2), "T1B Q_* != I2");
    CHECK(m2q5_eq(p1b[13][0], m2q5_neg(p1b[12][0])) && m2q5_eq(p1b[13][1], p1b[12][1]) && m2q5_eq(p1b[13][2], p1b[12][2]), "T1B term 13");

    HF piH{BigRat(s1b["hcf_scalar_trivialization"]["pi_H_in_1_i_phi_iphi"][0].as_i64()),
           BigRat(s1b["hcf_scalar_trivialization"]["pi_H_in_1_i_phi_iphi"][1].as_i64()),
           BigRat(s1b["hcf_scalar_trivialization"]["pi_H_in_1_i_phi_iphi"][2].as_i64()),
           BigRat(s1b["hcf_scalar_trivialization"]["pi_H_in_1_i_phi_iphi"][3].as_i64())};
    CHECK(piH[0]==BigRat(1) && piH[1]==BigRat(1) && piH[2]==BigRat(0) && piH[3]==BigRat(0), "T1B piH");
    HF piH_inv{BigRat(BigInt(1), BigInt(2)), BigRat(BigInt(-1), BigInt(2)), BigRat(0), BigRat(0)};
    CHECK(hf_mul(piH, piH_inv) == (HF{BigRat(1),BigRat(0),BigRat(0),BigRat(0)}), "piH inv");
    std::set<size_t> sc_idx;
    for (const auto& sj : s1b["hcf_scalar_trivialization"]["scaled_indices"].arr) sc_idx.insert((size_t)sj.as_i64());
    CHECK(sc_idx == (std::set<size_t>{12, 13}), "T1B scaled_indices mismatch");
    for (size_t j=0;j<14;++j) {
        bool sc = sc_idx.count(j) > 0;
        for (int r=0;r<2;++r) for (int c=0;c<2;++c) {
            HF oh = q5_to_H(p1b[j][0][r][c]), ph = q5_to_H(p1b[j][1][r][c]), qh = q5_to_H(p1b[j][2][r][c]);
            if (sc) { oh = hf_mul(piH_inv, oh); ph = hf_mul(piH, ph); }
            CHECK(hf_is_int(oh) && hf_is_int(ph) && hf_is_int(qh), "T1B O_H integrality failed");
        }
    }

    const Json& s1c = t1["theorem_1c_steinitz_obstruction"];
    CHECK(s1c["rank"].as_i64() == 20 && s1c["terms"].arr.size() == 20, "T1C rank");
    std::vector<std::array<M2Q5, 3>> p1c;
    for (const auto& tj : s1c["terms"].arr) p1c.push_back({j_m2q5(tj["O"]), j_m2q5(tj["P"]), j_m2q5(tj["Q"])});
    verify_q5_mm222(p1c);
    for (size_t j=0;j<20;++j)
        for (int k=0;k<3;++k) {
            const auto& M = p1c[j][k];
            CHECK(q5_in_OK(M[0][0]) && q5_in_p2_inv(M[0][1]) && q5_in_p2(M[1][0]) && q5_in_OK(M[1][1]), "T1C outside A");
            if (j >= 14) {
                Q5 dt = q5_det(M);
                CHECK(q5_eq(dt, q1) || q5_eq(dt, qm1), "T1C det != +-1");
            }
        }
    // Verify terms 14..19 lock Lambda_m=Lambda_n=Lambda_k and generate the FULL maximal order A!
    CHECK(m2q5_eq(p1c[14][0], I2) && m2q5_eq(p1c[14][1], I2) && m2q5_eq(p1c[14][2], I2), "T1C term 14");
    CHECK(m2q5_eq(p1c[15][0], mI2) && m2q5_eq(p1c[15][1], I2) && m2q5_eq(p1c[15][2], I2), "T1C term 15");
    CHECK(m2q5_eq(p1c[18][1], I2) && m2q5_eq(p1c[18][2], I2), "T1C term 18 P,Q");
    M2Q5 e01 = m2q5_subI(p1c[16][0]);
    M2Q5 v01 = m2q5_subI(p1c[16][1]);
    M2Q5 w10_a = m2q5_subI(p1c[16][2]);
    M2Q5 w10_b = m2q5_subI(p1c[18][0]);
    CHECK(q5_eq(e01[0][0], q0) && q5_eq(e01[1][0], q0) && q5_eq(e01[1][1], q0), "T1C e01 shape");
    CHECK(q5_eq(v01[0][0], q0) && q5_eq(v01[1][0], q0) && q5_eq(v01[1][1], q0), "T1C v01 shape");
    CHECK(q5_eq(w10_a[0][0], q0) && q5_eq(w10_a[0][1], q0) && q5_eq(w10_a[1][1], q0), "T1C w10_a shape");
    CHECK(q5_eq(w10_b[0][0], q0) && q5_eq(w10_b[0][1], q0) && q5_eq(w10_b[1][1], q0), "T1C w10_b shape");
    CHECK(q5_generates_p2_inv({e01[0][1], v01[0][1]}), "T1C fails to generate p_2^-1 E01");
    CHECK(q5_generates_p2({w10_a[1][0], w10_b[1][0]}), "T1C fails to generate p_2 E10");
    // ((V1 - I) - sqrt(-5)*(U - I)) * (W2 - I) - (U - I)*(W1 - I) == E00!
    M2Q5 v01_bar;
    for (int r=0;r<2;++r) for (int c=0;c<2;++c)
        v01_bar[r][c] = q5_add(v01[r][c], q5_mul({BigRat(0), BigRat(-1)}, e01[r][c]));
    M2Q5 prod1 = q5_mm2(v01_bar, w10_b);
    M2Q5 prod2 = q5_mm2(e01, w10_a);
    M2Q5 diff_m;
    for (int r=0;r<2;++r) for (int c=0;c<2;++c) diff_m[r][c] = q5_sub(prod1[r][c], prod2[r][c]);
    CHECK(m2q5_eq(diff_m, E00), "T1C fails to generate E00");

    const auto& de = s1c["hcf_lattice_trivialization"]["diag_entries_in_1_i_phi_iphi"];
    HF d0{BigRat(de[0][0].as_i64()), BigRat(de[0][1].as_i64()), BigRat(de[0][2].as_i64()), BigRat(de[0][3].as_i64())};
    HF d1{BigRat(de[1][0].as_i64()), BigRat(de[1][1].as_i64()), BigRat(de[1][2].as_i64()), BigRat(de[1][3].as_i64())};
    CHECK(d0 == (HF{BigRat(1),BigRat(0),BigRat(0),BigRat(0)}), "T1C d0");
    CHECK(d1 == (HF{BigRat(1),BigRat(1),BigRat(0),BigRat(0)}), "T1C d1");
    for (size_t j=0;j<20;++j)
        for (int k=0;k<3;++k) {
            const auto& M = p1c[j][k];
            CHECK(hf_is_int(q5_to_H(M[0][0])) && hf_is_int(hf_mul(q5_to_H(M[0][1]), d1)) &&
                  hf_is_int(hf_mul(piH_inv, q5_to_H(M[1][0]))) && hf_is_int(q5_to_H(M[1][1])),
                  "T1C O_H integrality failed");
        }
}

// ---------------------------------------------------------------------------
// Suite 2: Theorem 2 (All 13 Q8 + All 13 D4 schemes)
// ---------------------------------------------------------------------------
void verify_q_tril(const std::vector<Quat>& O, const std::vector<Quat>& P, const std::vector<Quat>& Q) {
    const Quat B[4] = {{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}};
    for (int x=0;x<4;++x) for (int y=0;y<4;++y) {
        Quat xy = qmul(B[x], B[y]);
        for (int z=0;z<4;++z) {
            BigRat lhs = trd(qmul(xy, B[z])), rhs(0);
            for (size_t j=0;j<O.size();++j) rhs = rhs + trd(qmul(O[j], B[x])) * trd(qmul(P[j], B[y])) * trd(qmul(Q[j], B[z]));
            CHECK(lhs == rhs, "Quaternion trilinear identity failed");
        }
    }
}

void verify_m2_tril(const std::vector<M2Q>& O, const std::vector<M2Q>& P, const std::vector<M2Q>& Q) {
    const M2Q E[4] = {{{{1,0},{0,0}}}, {{{0,1},{0,0}}}, {{{0,0},{1,0}}}, {{{0,0},{0,1}}}};
    for (int x=0;x<4;++x) for (int y=0;y<4;++y) {
        M2Q xy = m2_mul(E[x], E[y]);
        for (int z=0;z<4;++z) {
            BigRat lhs = m2_tr(m2_mul(xy, E[z])), rhs(0);
            for (size_t j=0;j<O.size();++j) rhs = rhs + m2_tr(m2_mul(O[j], E[x])) * m2_tr(m2_mul(P[j], E[y])) * m2_tr(m2_mul(Q[j], E[z]));
            CHECK(lhs == rhs, "M2 trilinear identity failed");
        }
    }
}

using RatMat = std::vector<std::vector<BigRat>>;
RatMat j_rat_mat(const Json& jm) {
    RatMat M(jm.arr.size());
    for (size_t i=0;i<jm.arr.size();++i) {
        M[i].resize(jm.arr[i].arr.size());
        for (size_t j=0;j<jm.arr[i].arr.size();++j) {
            const Json& cell = jm.arr[i].arr[j];
            M[i][j] = (cell.type == Json::ARR) ? jrat(cell) : BigRat(cell.ival, BigInt(1));
        }
    }
    return M;
}
RatMat rat_mm(const RatMat& A, const RatMat& B) {
    size_t r = A.size(), kmax = B.size(), c = B[0].size();
    RatMat C(r, std::vector<BigRat>(c, BigRat(0)));
    for (size_t i=0;i<r;++i) for (size_t k=0;k<kmax;++k) if (!A[i][k].is_zero())
        for (size_t j=0;j<c;++j) C[i][j] = C[i][j] + A[i][k] * B[k][j];
    return C;
}
RatMat rat_mT(const RatMat& A) {
    size_t r = A.size(), c = A[0].size();
    RatMat T(c, std::vector<BigRat>(r, BigRat(0)));
    for (size_t i=0;i<r;++i) for (size_t j=0;j<c;++j) T[j][i] = A[i][j];
    return T;
}

static std::string g_data_dir = "data";

void verify_suite_2(const Json& cert, bool check_source = true) {
    const Json& t2 = cert["theorem_2_census"];

    std::map<std::string, std::array<std::vector<Quat>, 3>> raw_q8_by_tag;
    std::map<std::string, std::array<std::vector<M2Q>, 3>> raw_d4_by_tag;
    if (check_source) {
        std::string source_path = g_data_dir + "/source_schemes.json";
        std::ifstream fin(source_path);
        CHECK((bool)fin, "Cannot open raw source_schemes.json");
        std::ostringstream ss; ss << fin.rdbuf();
        std::string raw_source = ss.str();
        JsonParser xp{raw_source, 0};
        Json source = xp.parse();

        auto parse_div8 = [](const Json& jm) {
            RatMat M(jm.arr.size());
            for (size_t i=0;i<jm.arr.size();++i) {
                M[i].resize(jm.arr[i].arr.size());
                for (size_t j=0;j<jm.arr[i].arr.size();++j) M[i][j] = BigRat(jm.arr[i].arr[j].ival, BigInt(8));
            }
            return M;
        };
        RatMat Pq = j_rat_mat(source["q8_wedderburn"]["P_int"]);
        RatMat Pqinv = parse_div8(source["q8_wedderburn"]["Q8_inv_int"]);
        RatMat PqT = rat_mT(Pq);
        const BigRat half(BigInt(1), BigInt(2));
        for (const auto& s : source["q8_rational_schemes"].arr) {
            RatMat Uw = rat_mm(j_rat_mat(s["U"]), Pqinv);
            RatMat Vw = rat_mm(j_rat_mat(s["V"]), Pqinv);
            RatMat Ww = rat_mm(j_rat_mat(s["W"]), PqT);
            std::vector<Quat> rO, rP, rQ;
            for (size_t t=0;t<Uw.size();++t) {
                bool nonzero = false;
                for (int c=4;c<8;++c) if (!Uw[t][c].is_zero() || !Vw[t][c].is_zero() || !Ww[t][c].is_zero()) nonzero = true;
                if (!nonzero) continue;
                rO.push_back({Uw[t][4]*half, -(Uw[t][5]*half), -(Uw[t][6]*half), -(Uw[t][7]*half)});
                rP.push_back({Vw[t][4]*half, -(Vw[t][5]*half), -(Vw[t][6]*half), -(Vw[t][7]*half)});
                rQ.push_back({Ww[t][4], Ww[t][5], Ww[t][6], Ww[t][7]});
            }
            raw_q8_by_tag[s["tag"].as_str()] = {std::move(rO), std::move(rP), std::move(rQ)};
        }
        RatMat Pd = j_rat_mat(source["d4_wedderburn"]["P_int"]);
        RatMat Pdinv = parse_div8(source["d4_wedderburn"]["Q8_inv_int"]);
        RatMat PdT = rat_mT(Pd);
        for (const auto& s : source["d4_rational_schemes"].arr) {
            RatMat Uw = rat_mm(j_rat_mat(s["U"]), Pdinv);
            RatMat Vw = rat_mm(j_rat_mat(s["V"]), Pdinv);
            RatMat Ww = rat_mm(j_rat_mat(s["W"]), PdT);
            std::vector<M2Q> rO, rP, rQ;
            for (size_t t=0;t<Uw.size();++t) {
                bool nonzero = false;
                for (int c=4;c<8;++c) if (!Uw[t][c].is_zero() || !Vw[t][c].is_zero() || !Ww[t][c].is_zero()) nonzero = true;
                if (!nonzero) continue;
                rO.push_back({{{Uw[t][4], Uw[t][6]}, {Uw[t][5], Uw[t][7]}}});
                rP.push_back({{{Vw[t][4], Vw[t][6]}, {Vw[t][5], Vw[t][7]}}});
                rQ.push_back({{{Ww[t][4], Ww[t][5]}, {Ww[t][6], Ww[t][7]}}});
            }
            raw_d4_by_tag[s["tag"].as_str()] = {std::move(rO), std::move(rP), std::move(rQ)};
        }
    }

    const auto& q8s = t2["q8_hurwitz_census"].arr;
    CHECK(q8s.size() == 13, "expected 13 Q8 schemes");
    std::set<std::vector<uint32_t>> smin_sets;
    for (const auto& e : q8s) {
        std::vector<Quat> O, P, Q;
        for (size_t j=0;j<8;++j) { O.push_back(j_quat(e["O"][j])); P.push_back(j_quat(e["P"][j])); Q.push_back(j_quat(e["Q"][j])); }
        if (check_source) {
            auto it = raw_q8_by_tag.find(e["tag"].as_str());
            CHECK(it != raw_q8_by_tag.end(), "missing Q8 tag in source bundle");
            CHECK(it->second[0] == O && it->second[1] == P && it->second[2] == Q, "source bundle Q8 mismatch");
        }
        verify_q_tril(O, P, Q);
        int min_vs = 1000000;
        for (int j=0;j<8;++j) min_vs = std::min(min_vs, vpi(O[j]) + vpi(P[j]) + vpi(Q[j]));
        CHECK(min_vs == (int)e["min_vpi_sum"].as_i64(), "min_vpi_sum mismatch");
        bool h2_ok = false;
        for (int d1=0;d1<2;++d1) for (int d2=0;d2<2;++d2) {
            bool ok = true;
            for (int j=0;j<8;++j)
                if (ceil_div2(-1-vpi(O[j])-d1) + ceil_div2(-1-vpi(P[j])-d2) + ceil_div2(-vpi(Q[j])+d1+d2) > 0) ok = false;
            if (ok) h2_ok = true;
        }
        CHECK(h2_ok == e["h2_integrable"].as_bool(), "h2_integrable mismatch");

        std::vector<uint32_t> irr_vec;
        std::set<uint32_t> irr_set, irr_odd, cleared_set, init_odd_set;
        for (const auto& pj : e["irreducible_primes"].arr) {
            uint32_t p = (uint32_t)pj.as_i64();
            CHECK(is_prime_u32(p), "non-prime in irreducible_primes");
            irr_vec.push_back(p);
            irr_set.insert(p);
            if (p >= 3) irr_odd.insert(p);
        }
        for (const auto& pj : e["cleared_primes"].arr) {
            uint32_t p = (uint32_t)pj.as_i64();
            CHECK(is_prime_u32(p), "non-prime in cleared_primes");
            CHECK(!irr_set.count(p), "prime in both irreducible and cleared");
            cleared_set.insert(p);
        }
        for (const auto& pj : e["initial_odd_primes"].arr) {
            uint32_t p = (uint32_t)pj.as_i64();
            CHECK(p >= 3 && is_prime_u32(p), "bad prime in initial_odd_primes");
            init_odd_set.insert(p);
        }
        CHECK((irr_set.count(2) == 0) == h2_ok, "p=2 irreducible_primes vs h2_ok mismatch");

        // Verify odd Farkas obstructions match exact odd irreducible_primes
        std::set<uint32_t> obs_primes;
        for (const auto& fc : e["odd_farkas_obstructions"].arr) {
            uint32_t p = (uint32_t)fc["prime"].as_i64();
            CHECK(p >= 3 && irr_set.count(p), "Farkas prime not in odd irreducible_primes");
            obs_primes.insert(p);
            int bo[8]={}, bp[8]={}, bq[8]={};
            BigRat prod(1);
            for (const auto& fac : fc["factors"].arr) {
                int i = (int)fac["i"].as_i64(), j = (int)fac["j"].as_i64(), k = (int)fac["k"].as_i64();
                int deg = (int)fac["deg"].as_i64(), exp = (int)fac["exp"].as_i64();
                CHECK(exp > 0 && (deg == 1 || deg == 2), "bad Farkas factor");
                Quat W = qmul(qmul(Q[k], P[j]), O[i]);
                BigRat val = (deg == 1) ? trd(W) : nrd(W);
                CHECK(!val.is_zero(), "zero Farkas factor");
                prod = prod * pow_rat(val, exp);
                bo[i] += deg * exp; bp[j] += deg * exp; bq[k] += deg * exp;
            }
            for (int t=0;t<8;++t) CHECK(bo[t] == bp[t] && bp[t] == bq[t], "Farkas monomial unbalanced");
            CHECK(prod == jrat(fc["monomial_value"]), "Farkas monomial value mismatch");
            int tvp = vp_rat(prod, p);
            CHECK(tvp == (int)fc["total_vp"].as_i64() && tvp < 0, "Farkas v_p not negative");
        }
        CHECK(obs_primes == irr_odd, "Farkas obstructions do not match odd irreducible_primes");

        // Verify initial_odd_primes matches exact odd denominator primes of raw (O, P, Q)
        std::set<uint32_t> seen_init;
        for (const auto* arr : {&O, &P, &Q}) {
            for (const auto& q : *arr) {
                for (int c=0;c<4;++c) {
                    BigInt dn = q[c].den;
                    while (dn.mod_u32(2) == 0) dn = dn.div_u32(2);
                    for (uint32_t p : init_odd_set) {
                        if (dn.mod_u32(p) == 0) {
                            seen_init.insert(p);
                            while (dn.mod_u32(p) == 0) dn = dn.div_u32(p);
                        }
                    }
                    CHECK(dn == BigInt(1), "uncertified odd prime in raw Q8 denominators");
                }
            }
        }
        CHECK(seen_init == init_odd_set, "spurious prime in initial_odd_primes");

        // Verify constructive transform (or if null, that all raw odd primes are Farkas-certified!)
        const Json& tr = e["constructive_transform"];
        if (tr.type == Json::NUL) {
            CHECK(cleared_set.empty(), "cleared_primes non-empty with null transform");
            for (uint32_t p : init_odd_set) CHECK(irr_set.count(p) > 0, "uncertified odd prime with null transform");
        } else {
            for (uint32_t p : init_odd_set) CHECK(irr_set.count(p) > 0 || cleared_set.count(p) > 0, "raw odd prime missing");
            Quat a = j_quat(tr["a"]), b = j_quat(tr["b"]), c = j_quat(tr["c"]);
            Quat ai = qinv(a), bi = qinv(b), ci = qinv(c);
            std::vector<Quat> O2(8), P2(8), Q2(8);
            for (int j=0;j<8;++j) {
                BigRat al = jrat(tr["alpha"][j]), be = jrat(tr["beta"][j]), ga = jrat(tr["gamma"][j]);
                CHECK(al * be * ga == BigRat(1), "Q8 scalar product != 1");
                O2[j] = qsmul(al, qmul(qmul(bi, O[j]), a));
                P2[j] = qsmul(be, qmul(qmul(ci, P[j]), b));
                Q2[j] = qsmul(ga, qmul(qmul(ai, Q[j]), c));
            }
            verify_q_tril(O2, P2, Q2);
            std::set<uint32_t> check_cleared = cleared_set;
            if (h2_ok) check_cleared.insert(2);
            for (uint32_t p : check_cleared) {
                for (int j=0;j<8;++j)
                    CHECK(in_H_dual_at_p(O2[j], p) && in_H_dual_at_p(P2[j], p) && in_H_at_p(Q2[j], p),
                          "Q8 prime NOT cleared");
            }
            // Spurious-prime check: NO odd prime outside irreducible_primes may divide any denominator of O2, P2, Q2!
            for (const auto* arr : {&O2, &P2, &Q2}) {
                for (const auto& q : *arr) {
                    for (int k=0;k<4;++k) {
                        BigInt dn = q[k].den;
                        while (dn.mod_u32(2) == 0) dn = dn.div_u32(2);
                        for (uint32_t p : irr_odd) while (dn.mod_u32(p) == 0) dn = dn.div_u32(p);
                        CHECK(dn == BigInt(1), "Spurious prime introduced in Q8 constructive transform");
                    }
                }
            }
        }
        smin_sets.insert(irr_vec);
    }
    CHECK(smin_sets.size() == 6, "Expected 6 distinct S_min^H classes");

    // Verify all 13 D4 M_2(Z) clearings
    const auto& d4s = t2["d4_m2_core_census"].arr;
    CHECK(d4s.size() == 13, "expected 13 D4 schemes");
    for (const auto& e : d4s) {
        std::vector<M2Q> O, P, Q;
        for (size_t j=0;j<7;++j) { O.push_back(j_m2q(e["O"][j])); P.push_back(j_m2q(e["P"][j])); Q.push_back(j_m2q(e["Q"][j])); }
        if (check_source) {
            auto it = raw_d4_by_tag.find(e["tag"].as_str());
            CHECK(it != raw_d4_by_tag.end(), "missing D4 tag in source bundle");
            CHECK(it->second[0] == O && it->second[1] == P && it->second[2] == Q, "source bundle D4 mismatch");
        }
        verify_m2_tril(O, P, Q);
        M2Q X = j_m2q(e["X"]), Y = j_m2q(e["Y"]), Z = j_m2q(e["Z"]);
        M2Q Xi = m2_inv(X), Yi = m2_inv(Y), Zi = m2_inv(Z);
        std::vector<M2Q> O2(7), P2(7), Q2(7);
        for (int j=0;j<7;++j) {
            BigRat al = jrat(e["alpha"][j]), be = jrat(e["beta"][j]), ga = jrat(e["gamma"][j]);
            CHECK(al * be * ga == BigRat(1), "D4 scalar product != 1");
            O2[j] = m2_smul(al, m2_mul(m2_mul(Yi, O[j]), X));
            P2[j] = m2_smul(be, m2_mul(m2_mul(Zi, P[j]), Y));
            Q2[j] = m2_smul(ga, m2_mul(m2_mul(Xi, Q[j]), Z));
            for (int r=0;r<2;++r) for (int c=0;c<2;++c)
                CHECK(O2[j][r][c].is_int() && P2[j][r][c].is_int() && Q2[j][r][c].is_int(), "D4 non-integer after clearing");
        }
        verify_m2_tril(O2, P2, Q2);
    }
}

// ---------------------------------------------------------------------------
// Zero-SAT Exhaustive F_2 Lower-Bound Engine (C++17)
// ---------------------------------------------------------------------------
int f2_rank_masks(const std::vector<uint32_t>& rows) {
    std::vector<uint32_t> bas;
    for (uint32_t x : rows) {
        for (uint32_t b : bas) {
            int hb = 31 - __builtin_clz(b);
            if ((x >> hb) & 1u) x ^= b;
        }
        if (x) {
            bas.push_back(x);
            std::sort(bas.begin(), bas.end(), std::greater<uint32_t>());
        }
    }
    return (int)bas.size();
}

void gen_multicombs(int r, int start, std::vector<int>& cur, const int min_req[8], std::vector<std::vector<int>>& out) {
    if ((int)cur.size() == r) {
        for (int mask = 1; mask < 8; ++mask) {
            int w = 0;
            for (int u : cur) if (__builtin_parity(u & mask)) ++w;
            if (w < min_req[mask]) return;
        }
        out.push_back(cur);
        return;
    }
    for (int v = start; v < 8; ++v) {
        cur.push_back(v);
        gen_multicombs(r, v, cur, min_req, out);
        cur.pop_back();
    }
}

int exhaustive_3x3xn3_rank_cpp(const std::vector<std::array<std::array<std::array<int, 5>, 3>, 3>>& tensors, int n3, int r, bool stop_on_first = false) {
    int min_u[8], min_v[8];
    for (int m=0;m<8;++m) { min_u[m]=99; min_v[m]=99; }
    std::vector<std::vector<uint32_t>> Tcols_list;
    for (const auto& T : tensors) {
        for (int mask=1; mask<8; ++mask) {
            std::vector<uint32_t> rs(3, 0), rsp(3, 0);
            for (int j=0;j<3;++j) for (int k=0;k<n3;++k) {
                int val = 0; for (int i=0;i<3;++i) if ((mask>>i)&1) val ^= (T[i][j][k]&1);
                if (val) rs[j] |= (1u << k);
            }
            for (int i=0;i<3;++i) for (int k=0;k<n3;++k) {
                int val = 0; for (int j=0;j<3;++j) if ((mask>>j)&1) val ^= (T[i][j][k]&1);
                if (val) rsp[i] |= (1u << k);
            }
            min_u[mask] = std::min(min_u[mask], f2_rank_masks(rs));
            min_v[mask] = std::min(min_v[mask], f2_rank_masks(rsp));
        }
        std::vector<uint32_t> tcols(n3, 0);
        for (int k=0;k<n3;++k)
            for (int i=0;i<3;++i) for (int j=0;j<3;++j)
                if (T[i][j][k] & 1) tcols[k] |= (1u << (i*3 + j));
        Tcols_list.push_back(std::move(tcols));
    }
    std::vector<std::vector<int>> u_codes, v_codes;
    std::vector<int> tmp;
    gen_multicombs(r, 1, tmp, min_u, u_codes);
    gen_multicombs(r, 1, tmp, min_v, v_codes);
    int hits = 0;
    for (const auto& U : u_codes) {
        for (auto V : v_codes) {
            std::sort(V.begin(), V.end());
            do {
                uint32_t bas[9]; int bsz = 0;
                for (int t=0; t<r; ++t) {
                    uint32_t u = (uint32_t)U[t], v = (uint32_t)V[t];
                    uint32_t col = ((u&1u)?v:0u) | ((u&2u)?(v<<3):0u) | ((u&4u)?(v<<6):0u);
                    for (int b=0; b<bsz; ++b) {
                        int hb = 31 - __builtin_clz(bas[b]);
                        if ((col >> hb) & 1u) col ^= bas[b];
                    }
                    if (col) {
                        bas[bsz++] = col;
                        for (int b=bsz-1; b>0 && bas[b]>bas[b-1]; --b) std::swap(bas[b], bas[b-1]);
                    }
                }
                if (bsz < n3) continue;
                for (const auto& tcols : Tcols_list) {
                    bool ok = true;
                    for (uint32_t x : tcols) {
                        for (int b=0; b<bsz; ++b) {
                            int hb = 31 - __builtin_clz(bas[b]);
                            if ((x >> hb) & 1u) x ^= bas[b];
                        }
                        if (x) { ok = false; break; }
                    }
                    if (ok) { ++hits; if (stop_on_first) return hits; }
                }
            } while (std::next_permutation(V.begin(), V.end()));
        }
    }
    return hits;
}

// ---------------------------------------------------------------------------
// Suite 3 & Suite 4
// ---------------------------------------------------------------------------
void verify_int_tensor(const std::vector<std::vector<std::vector<int>>>& T,
                       const Json& U, const Json& V, const Json& W,
                       int n, int r, int mod, bool ternary) {
    CHECK((int)U.arr.size() == r && (int)V.arr.size() == r && (int)W.arr.size() == r, "rank mismatch");
    std::vector<std::vector<int>> Um(r, std::vector<int>(n)), Vm(r, std::vector<int>(n)), Wm(r, std::vector<int>(n));
    for (int t=0;t<r;++t) for (int i=0;i<n;++i) {
        Um[t][i] = (int)U[t][i].as_i64(); Vm[t][i] = (int)V[t][i].as_i64(); Wm[t][i] = (int)W[t][i].as_i64();
        if (ternary) CHECK(std::abs(Um[t][i])<=1 && std::abs(Vm[t][i])<=1 && std::abs(Wm[t][i])<=1, "non-ternary entry");
    }
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) for (int k=0;k<n;++k) {
        int s = 0;
        for (int t=0;t<r;++t) s += Um[t][i] * Vm[t][j] * Wm[t][k];
        if (mod > 0) CHECK(((s - T[i][j][k]) % mod + mod) % mod == 0, "mod tensor mismatch");
        else CHECK(s == T[i][j][k], "exact Z tensor mismatch");
    }
}

void verify_suite_3(const Json& cert) {
    const Json& t3 = cert["theorem_3_rank4_noncommutative_orders"];
    auto mk4 = []() { return std::vector<std::vector<std::vector<int>>>(4, std::vector<std::vector<int>>(4, std::vector<int>(4, 0))); };
    // Build T_L, T_H, T_D, T_G0 from scratch
    auto TL = mk4(), TH = mk4(), TD = mk4(), TG0 = mk4();
    // L = Z[i,j,k]
    const int ql[4][4][2] = {
        {{0,1},{1,1},{2,1},{3,1}}, {{1,1},{0,-1},{3,1},{2,-1}},
        {{2,1},{3,-1},{0,-1},{1,1}}, {{3,1},{2,1},{1,-1},{0,-1}}
    };
    for (int i=0;i<4;++i) for (int j=0;j<4;++j) TL[i][j][ql[i][j][0]] = ql[i][j][1];
    // H in basis [1, i, j, w] via exact quaternion arithmetic
    const Quat BH[4] = {{1,0,0,0},{0,1,0,0},{0,0,1,0},{BigRat(1,2),BigRat(1,2),BigRat(1,2),BigRat(1,2)}};
    for (int i=0;i<4;++i) for (int j=0;j<4;++j) {
        Quat p = qmul(BH[i], BH[j]);
        BigRat h[4] = {p[0]-p[3], p[1]-p[3], p[2]-p[3], BigRat(2)*p[3]};
        for (int k=0;k<4;++k) { CHECK(h[k].is_int(), "H table non-int"); TH[i][j][k] = (int)h[k].num.to_i64(); }
    }
    // D = Z[1, i, s, is]
    const int qd[4][4][2] = {
        {{0,1},{1,1},{2,1},{3,1}}, {{1,1},{0,-1},{3,1},{2,-1}},
        {{2,1},{3,-1},{0,1},{1,-1}}, {{3,1},{2,1},{1,1},{0,1}}
    };
    for (int i=0;i<4;++i) for (int j=0;j<4;++j) TD[i][j][qd[i][j][0]] = qd[i][j][1];
    // Gamma_0(2)
    TG0[0][0][0]=1; TG0[0][1][1]=1; TG0[1][2][0]=2; TG0[1][3][1]=1;
    TG0[2][0][2]=1; TG0[2][1][3]=2; TG0[3][2][2]=1; TG0[3][3][3]=1;

    auto check_t3_block = [&](const std::string& key, const std::vector<std::vector<std::vector<int>>>& Texp, int rexp, bool tern) {
        const Json& blk = t3[key];
        CHECK(blk["rank_Z"].as_i64() == rexp, "T3 rank_Z mismatch");
        for (int i=0;i<4;++i) for (int j=0;j<4;++j) for (int k=0;k<4;++k)
            CHECK((int)blk["T"][i][j][k].as_i64() == Texp[i][j][k], "T3 JSON T mismatch");
        verify_int_tensor(Texp, blk["U"], blk["V"], blk["W"], 4, rexp, 0, tern);
    };
    check_t3_block("lipschitz_L", TL, 8, true);
    check_t3_block("hurwitz_H", TH, 8, true);
    check_t3_block("dihedral_D", TD, 8, true);
    check_t3_block("eichler_Gamma0_2", TG0, 7, false);
    const Json& g0m = t3["eichler_Gamma0_2"]["mod2_rank_6_witness"];
    verify_int_tensor(TG0, g0m["U"], g0m["V"], g0m["W"], 4, 6, 2, false);
    // Zero-SAT exhaustive proof: D/2D = L/2L = F_2[x,y]/(x^2,y^2) has no rank-7 (4 shifted 3x3x4 at rank 5)
    std::vector<std::array<std::array<std::array<int, 5>, 3>, 3>> shL;
    for (int dx=0;dx<2;++dx) for (int dy=0;dy<2;++dy) {
        std::array<std::array<std::array<int, 5>, 3>, 3> T{};
        T[0][0][0]=1; T[0][1][1]=1; T[0][2][2]=1;
        T[1][0][1]=1; T[1][0][3]=dx; T[2][0][2]=1; T[2][0][3]=dy;
        T[1][2][3]=1; T[2][1][3]=1;
        shL.push_back(T);
    }
    CHECK(exhaustive_3x3xn3_rank_cpp(shL, 4, 5) == 0, "Zero-SAT D/2D >= 8 failed");
}

std::vector<std::vector<std::vector<int>>> compute_f2_quotient_mod_J3_cpp(const Json& jm, int exp_ord2) {
    CHECK(jm.type == Json::ARR && jm.arr.size() == 8, "group table must be 8x8");
    int m[8][8];
    for (int a=0;a<8;++a) {
        CHECK(jm.arr[a].type == Json::ARR && jm.arr[a].arr.size() == 8, "group table row != 8");
        for (int b=0;b<8;++b) {
            int64_t v = jm[a][b].as_i64();
            CHECK(v >= 0 && v < 8, "group element out of range");
            m[a][b] = (int)v;
        }
    }
    bool non_abelian = false;
    for (int a=0;a<8;++a) {
        CHECK(m[0][a] == a && m[a][0] == a, "0 is not identity");
        uint32_t row_mask = 0, col_mask = 0;
        for (int b=0;b<8;++b) {
            row_mask |= (1u << m[a][b]);
            col_mask |= (1u << m[b][a]);
            if (m[a][b] != m[b][a]) non_abelian = true;
            for (int c=0;c<8;++c) CHECK(m[m[a][b]][c] == m[a][m[b][c]], "group non-assoc");
        }
        CHECK(row_mask == 0xFFu && col_mask == 0xFFu, "group table not Latin square");
    }
    CHECK(non_abelian, "group table is abelian (e.g. C_8 rejected)");
    int ord2 = 0;
    for (int a=1;a<8;++a) if (m[a][a] == 0) ++ord2;
    CHECK(ord2 == exp_ord2, "group involution count mismatch");

    auto mv = [&](uint32_t x, uint32_t y) -> uint32_t {
        uint32_t res = 0;
        for (int i=0;i<8;++i) if ((x >> i) & 1u)
            for (int j=0;j<8;++j) if ((y >> j) & 1u)
                res ^= (1u << m[i][j]);
        return res;
    };
    auto f2_span = [](const std::vector<uint32_t>& vecs) {
        std::vector<uint32_t> bas;
        for (uint32_t x : vecs) {
            for (uint32_t b : bas) {
                int hb = 31 - __builtin_clz(b);
                if ((x >> hb) & 1u) x ^= b;
            }
            if (x) { bas.push_back(x); std::sort(bas.begin(), bas.end(), std::greater<uint32_t>()); }
        }
        return bas;
    };
    std::vector<uint32_t> j_gens;
    for (int i=1;i<8;++i) j_gens.push_back((1u << i) ^ 1u);
    auto J = f2_span(j_gens);
    std::vector<uint32_t> j2_raw, j3_raw;
    for (uint32_t a : J) for (uint32_t b : J) j2_raw.push_back(mv(a, b));
    auto J2 = f2_span(j2_raw);
    for (uint32_t a : J2) for (uint32_t b : J) { j3_raw.push_back(mv(a, b)); j3_raw.push_back(mv(b, a)); }
    auto J3 = f2_span(j3_raw);
    CHECK(J.size() == 7 && J2.size() == 5 && J3.size() == 3, "dim J, J^2, J^3 mismatch");

    auto reduce_J3 = [&](uint32_t v) -> uint32_t {
        for (uint32_t b : J3) {
            int hb = 31 - __builtin_clz(b);
            if ((v >> hb) & 1u) v ^= b;
        }
        return v;
    };

    uint32_t e0 = 1u, xg = (1u << 1) ^ 1u, yg = (1u << 2) ^ 1u;
    uint32_t basis[5] = {e0, xg, yg, mv(xg, xg), mv(xg, yg)};
    std::vector<uint32_t> all_vecs = J3;
    for (int i=0;i<5;++i) all_vecs.push_back(basis[i]);
    CHECK(f2_span(all_vecs).size() == 8, "Basis [1, x, y, x^2, xy] fails to span F_2[G]/J^3");

    std::map<uint32_t, int> lut;
    for (int mask=0;mask<32;++mask) {
        uint32_t v = 0;
        for (int k=0;k<5;++k) if ((mask >> k) & 1) v ^= basis[k];
        uint32_t rv = reduce_J3(v);
        CHECK(!lut.count(rv), "duplicate reduced basis element");
        lut[rv] = mask;
    }
    std::vector<std::vector<std::vector<int>>> Tq(5, std::vector<std::vector<int>>(5, std::vector<int>(5, 0)));
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) {
        uint32_t rv = reduce_J3(mv(basis[i], basis[j]));
        CHECK(lut.count(rv) > 0, "product not in reduced lookup");
        int mask = lut[rv];
        for (int k=0;k<5;++k) Tq[i][j][k] = (mask >> k) & 1;
    }
    return Tq;
}

std::vector<std::array<std::array<std::array<int, 5>, 3>, 3>> build_shifted_5d_from_T_cpp(const std::vector<std::vector<std::vector<int>>>& Tq) {
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int k=0;k<5;++k) {
        if (i == 0) CHECK(Tq[i][j][k] == (j == k ? 1 : 0), "Tq left identity failed");
        if (j == 0) CHECK(Tq[i][j][k] == (i == k ? 1 : 0), "Tq right identity failed");
        if ((i >= 3 && j >= 1) || (j >= 3 && i >= 1)) CHECK(Tq[i][j][k] == 0, "I*J != 0 or J*I != 0");
    }
    std::vector<std::array<std::array<std::array<int, 5>, 3>, 3>> out;
    for (int dx=0;dx<4;++dx) for (int dy=0;dy<4;++dy) {
        int vecs[3][5] = {{1,0,0,0,0}, {0,1,0,dx&1,(dx>>1)&1}, {0,0,1,dy&1,(dy>>1)&1}};
        std::array<std::array<std::array<int, 5>, 3>, 3> T{};
        for (int a=0;a<3;++a) for (int b=0;b<3;++b) for (int k=0;k<5;++k) {
            int s = 0;
            for (int p=0;p<5;++p) s ^= (vecs[a][p] & Tq[p][b][k]);
            T[a][b][k] = s;
        }
        out.push_back(T);
    }
    return out;
}

void verify_suite_4(const Json& cert) {
    const Json& t4 = cert["theorem_4_group_rings_D4_Q8"];
    auto j_tensor = [](const Json& jt, int n) {
        std::vector<std::vector<std::vector<int>>> T(n, std::vector<std::vector<int>>(n, std::vector<int>(n, 0)));
        for (int i=0;i<n;++i) for (int j=0;j<n;++j) for (int k=0;k<n;++k) T[i][j][k] = (int)jt[i][j][k].as_i64();
        return T;
    };
    auto Tq_D = compute_f2_quotient_mod_J3_cpp(t4["D4_mul_table_coset_basis"], 5);
    auto Tq_Q = compute_f2_quotient_mod_J3_cpp(t4["Q8_mul_table_coset_basis"], 1);

    const Json& bd = t4["B_D_quotient_F2_D4_mod_J3"];
    const Json& bq = t4["B_Q_quotient_F2_Q8_mod_J3"];
    CHECK(bd["exact_rank_F2"].as_i64() == 10 && bq["exact_rank_F2"].as_i64() == 11, "B_D/B_Q exact_rank_F2 mismatch");
    CHECK(j_tensor(bd["T"], 5) == Tq_D, "B_D['T'] does not match F_2[D_4]/J^3");
    CHECK(j_tensor(bq["T"], 5) == Tq_Q, "B_Q['T'] does not match F_2[Q_8]/J^3");
    verify_int_tensor(Tq_D, bd["U"], bd["V"], bd["W"], 5, 10, 2, false);
    verify_int_tensor(Tq_Q, bq["U"], bq["V"], bq["W"], 5, 11, 2, false);

    auto mul_to_T = [](const Json& jm) {
        std::vector<std::vector<std::vector<int>>> T(8, std::vector<std::vector<int>>(8, std::vector<int>(8, 0)));
        for (int i=0;i<8;++i) for (int j=0;j<8;++j) T[i][j][(int)jm[i][j].as_i64()] = 1;
        return T;
    };
    auto TD4 = mul_to_T(t4["D4_mul_table_coset_basis"]);
    auto TQ8 = mul_to_T(t4["Q8_mul_table_coset_basis"]);
    CHECK(t4["F2_D4_upper_bound"]["rank"].as_i64() == 22, "F2_D4 rank mismatch");
    CHECK(t4["F2_Q8_upper_bound"]["rank"].as_i64() == 21, "F2_Q8 rank mismatch");
    CHECK(t4["Z_D4_upper_bound"]["rank"].as_i64() == 25, "Z_D4 rank mismatch");
    CHECK(t4["Z_Q8_upper_bound"]["rank"].as_i64() == 25, "Z_Q8 rank mismatch");
    verify_int_tensor(TD4, t4["F2_D4_upper_bound"]["U"], t4["F2_D4_upper_bound"]["V"], t4["F2_D4_upper_bound"]["W"], 8, 22, 2, false);
    verify_int_tensor(TQ8, t4["F2_Q8_upper_bound"]["U"], t4["F2_Q8_upper_bound"]["V"], t4["F2_Q8_upper_bound"]["W"], 8, 21, 2, false);
    verify_int_tensor(TD4, t4["Z_D4_upper_bound"]["U"], t4["Z_D4_upper_bound"]["V"], t4["Z_D4_upper_bound"]["W"], 8, 25, 0, false);
    verify_int_tensor(TQ8, t4["Z_Q8_upper_bound"]["U"], t4["Z_Q8_upper_bound"]["V"], t4["Z_Q8_upper_bound"]["W"], 8, 25, 0, false);

    // Zero-SAT exhaustive proofs built directly from verified Tq_D and Tq_Q!
    CHECK(exhaustive_3x3xn3_rank_cpp(build_shifted_5d_from_T_cpp(Tq_D), 5, 5) == 0, "Zero-SAT B_D >= 10 failed");
    CHECK(exhaustive_3x3xn3_rank_cpp(build_shifted_5d_from_T_cpp(Tq_Q), 5, 6) == 0, "Zero-SAT B_Q >= 11 failed");
}

// ---------------------------------------------------------------------------
// Suite 5: 12/12 Adversarial Tamper / Mutation Tests
// ---------------------------------------------------------------------------
void run_tampers(const Json& cert) {
    int passed = 0;
    auto expect_fail = [&](const std::string& name, auto fn) {
        try { fn(); }
        catch (const VerifyFail&) {
            std::cout << "          - " << name << ": REJECTED (PASS)\n";
            ++passed; return;
        }
        std::cerr << "TAMPER FAILED TO REJECT: " << name << "\n";
        std::exit(1);
    };

    // T1: Theorem 1B tensor corruption
    {
        Json c = cert;
        c.at_mut("theorem_1_dedekind_class_group").at_mut("theorem_1b_scalar_obstruction")
         .at_mut("terms").arr[12].at_mut("O").arr[0].arr[0].arr[0].arr[0].ival = BigInt(3);
        expect_fail("T1_thm1b_tensor_corrupt", [&](){ verify_suite_1(c); });
    }
    // T2: Theorem 1C O_H conjugator corruption
    {
        Json c = cert;
        c.at_mut("theorem_1_dedekind_class_group").at_mut("theorem_1c_steinitz_obstruction")
         .at_mut("hcf_lattice_trivialization").at_mut("diag_entries_in_1_i_phi_iphi").arr[1].arr[0].ival = BigInt(2);
        expect_fail("T2_thm1c_hcf_conjugator_corrupt", [&](){ verify_suite_1(c); });
    }
    // T3: Theorem 2 seed_4 norm-41 Hurwitz prime corruption
    {
        Json c = cert;
        auto& q8s = c.at_mut("theorem_2_census").at_mut("q8_hurwitz_census").arr;
        for (auto& e : q8s) if (e["tag"].as_str().find("seed_4") != std::string::npos)
            e.at_mut("constructive_transform").at_mut("b").arr[0].arr[0].ival = BigInt(0);
        expect_fail("T3_thm2_seed4_norm41_corrupt", [&](){ verify_suite_2(c, false); });
    }
    // T4: Theorem 2 seed_1 Farkas p=7 unbalanced
    {
        Json c = cert;
        auto& q8s = c.at_mut("theorem_2_census").at_mut("q8_hurwitz_census").arr;
        for (auto& e : q8s) if (e["tag"].as_str().find("seed_1_") != std::string::npos)
            for (auto& fc : e.at_mut("odd_farkas_obstructions").arr) if (fc["prime"].as_i64() == 7)
                fc.at_mut("factors").arr[0].at_mut("exp").ival = fc["factors"][0]["exp"].ival + BigInt(1);
        expect_fail("T4_thm2_seed1_farkas_p7_unbalanced", [&](){ verify_suite_2(c, false); });
    }
    // T5: Theorem 2 D4 scalar product != 1
    {
        Json c = cert;
        c.at_mut("theorem_2_census").at_mut("d4_m2_core_census").arr[1]
         .at_mut("alpha").arr[0].arr[0].ival = BigInt(7);
        expect_fail("T5_thm2_d4_scalar_product_corrupt", [&](){ verify_suite_2(c, false); });
    }
    // T6: Theorem 3 Lipschitz ternary witness corruption
    {
        Json c = cert;
        auto& x = c.at_mut("theorem_3_rank4_noncommutative_orders").at_mut("lipschitz_L").at_mut("W").arr[0].arr[0].ival;
        x = x + BigInt(1);
        expect_fail("T6_thm3_lipschitz_witness_corrupt", [&](){ verify_suite_3(c); });
    }
    // T7: Theorem 4 zero-SAT positive control (B_D at rank 6 MUST find hits!)
    {
        auto Tq_D_ref = compute_f2_quotient_mod_J3_cpp(cert["theorem_4_group_rings_D4_Q8"]["D4_mul_table_coset_basis"], 5);
        expect_fail("T7_thm4_zerosat_positive_control_BD_rank6", [&](){
            CHECK(exhaustive_3x3xn3_rank_cpp(build_shifted_5d_from_T_cpp(Tq_D_ref), 5, 6, true) == 0, "positive control hit");
        });
    }
    // T8: Theorem 4 Z[Q8] rank-25 witness corruption
    {
        Json c = cert;
        auto& x = c.at_mut("theorem_4_group_rings_D4_Q8").at_mut("Z_Q8_upper_bound").at_mut("U").arr[0].arr[0].ival;
        x = x + BigInt(1);
        expect_fail("T8_thm4_ZQ8_witness_corrupt", [&](){ verify_suite_4(c); });
    }
    // T9 (Referee M1 regression): Zero out B_D['T'] and its witness (U, V, W = 0)
    {
        Json c = cert;
        Json& bd = c.at_mut("theorem_4_group_rings_D4_Q8").at_mut("B_D_quotient_F2_D4_mod_J3");
        for (auto& a : bd.at_mut("T").arr) for (auto& b : a.arr) for (auto& v : b.arr) v.ival = BigInt(0);
        for (const char* k : {"U", "V", "W"})
            for (auto& r : bd.at_mut(k).arr) for (auto& v : r.arr) v.ival = BigInt(0);
        expect_fail("T9_M1_zero_BD_tensor_and_witness", [&](){ verify_suite_4(c); });
    }
    // T10 (Referee M2 regression): Trivialize Theorem 1B terms 12-13 to integral matrices (still cancels, still in p_2 / p_2^-1!)
    {
        Json c = cert;
        auto& terms = c.at_mut("theorem_1_dedekind_class_group").at_mut("theorem_1b_scalar_obstruction").at_mut("terms").arr;
        auto mk_q5 = [](int64_t a, int64_t b) {
            Json q; q.type = Json::ARR;
            auto mk_r = [](int64_t n) {
                Json r; r.type = Json::ARR;
                Json jn; jn.type = Json::INT; jn.ival = BigInt(n);
                Json jd; jd.type = Json::INT; jd.ival = BigInt(1);
                r.arr = {jn, jd}; return r;
            };
            q.arr = {mk_r(a), mk_r(b)}; return q;
        };
        auto set_mat = [&](Json& M, int64_t a00) {
            M.arr[0].arr[0] = mk_q5(a00, 0); M.arr[0].arr[1] = mk_q5(0, 0);
            M.arr[1].arr[0] = mk_q5(0, 0);   M.arr[1].arr[1] = mk_q5(0, 0);
        };
        set_mat(terms[12].at_mut("O"), 2);
        set_mat(terms[13].at_mut("O"), -2);
        set_mat(terms[12].at_mut("P"), 1);
        set_mat(terms[13].at_mut("P"), 1);
        expect_fail("T10_M2_thm1b_trivialize_integral_Ostar_Pstar", [&](){ verify_suite_1(c); });
    }
    // T11 (Referee M3 regression): Inject spurious prime 101 into seed_4 constructive_transform
    {
        Json c = cert;
        auto& q8s = c.at_mut("theorem_2_census").at_mut("q8_hurwitz_census").arr;
        for (auto& e : q8s) if (e["tag"].as_str().find("seed_4") != std::string::npos) {
            auto& al0 = e.at_mut("constructive_transform").at_mut("alpha").arr[0].arr[0].ival;
            auto& be0 = e.at_mut("constructive_transform").at_mut("beta").arr[0].arr[1].ival;
            al0 = al0 * BigInt(101);
            be0 = be0 * BigInt(101);
        }
        expect_fail("T11_M3_seed4_spurious_prime_101", [&](){ verify_suite_2(c, false); });
    }
    // T12 (Non-abelian regression): Replace Q8 multiplication table by cyclic abelian C_8 (also ord2 == 1!)
    {
        Json c = cert;
        auto& qm = c.at_mut("theorem_4_group_rings_D4_Q8").at_mut("Q8_mul_table_coset_basis").arr;
        for (int i=0;i<8;++i) for (int j=0;j<8;++j) qm[i].arr[j].ival = BigInt((i + j) % 8);
        expect_fail("T12_thm4_C8_abelian_table_rejected", [&](){ verify_suite_4(c); });
    }
    CHECK(passed == 12, "expected 12 tamper passes");
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string path = (argc > 1) ? std::string(argv[1]) : std::string("data/alg4_certificates.json");
    std::ifstream fin(path);
    { auto sl = path.find_last_of("/"); g_data_dir = (sl == std::string::npos) ? std::string(".") : path.substr(0, sl); }
    if (!fin) { std::cerr << "Cannot open " << path << "\n"; return 1; }
    std::ostringstream ss; ss << fin.rdbuf();
    std::string raw = ss.str();

    try {
        JsonParser parser{raw, 0};
        Json cert = parser.parse();
        verify_suite_1(cert);
        std::cout << "[V2-CPP] Suite 1 (Theorem 1B rank-14 scalar + Theorem 1C rank-20 Steinitz over Q(sqrt(-5)) & O_H): PASS\n";
        verify_suite_2(cert, true);
        std::cout << "[V2-CPP] Suite 2 (Theorem 2: 13/13 Q8 Hurwitz census vs source bundle + norm-41 LLL clear + Farkas + 13/13 D4 M_2(Z)): PASS\n";
        verify_suite_3(cert);
        std::cout << "[V2-CPP] Suite 3 (Theorem 3: L, H, D rank-8 ternary + Gamma_0(2) rank-7/mod2-6 + zero-SAT D/2D>=8): PASS\n";
        verify_suite_4(cert);
        std::cout << "[V2-CPP] Suite 4 (Theorem 4: zero-SAT B_D=10 < B_Q=11 + D4/Q8 F_2 & Z witnesses): PASS\n";
        std::cout << "[V2-CPP] Suite 5 (Adversarial Tamper/Mutation Tests): running 12/12...\n";
        run_tampers(cert);
        auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[V2-CPP] ALL VERIFICATION CHECKS + 12/12 TAMPERS PASSED in " << ms << " ms (ZERO floats, ZERO SAT).\n";
    } catch (const std::exception& ex) {
        std::cerr << "[V2-CPP] FAIL: " << ex.what() << "\n";
        return 1;
    }
    return 0;
}
