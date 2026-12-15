// verify_obsf_cpp.cpp — Clean-Room Exact-Rational Verifier V2 (Standalone C++20)
// Campaign X-55: Variable-Stepsize Gradient Descent Minimax Conjecture (OBS-F, N=1..5)
//
// Zero shared code with V1. Strictly exact integer, rational, and number-field arithmetic.
// Implements arbitrary-precision ZInt (base 10^9), exact QRat, exact KField Q[t]/(P(t)),
// Sturm root isolation, exact-integer JSON parser, and full certificate + tamper verification.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace x55 {

// ============================================================================
// 1. ARBITRARY-PRECISION INTEGER ZInt (BASE 10^9)
// ============================================================================
struct ZInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0;                 // -1, 0, +1
    std::vector<uint32_t> limbs;  // little-endian base 10^9

    ZInt() = default;
    ZInt(int64_t v) {
        if (v == 0) {
            sign = 0;
            return;
        }
        uint64_t u = 0;
        if (v < 0) {
            sign = -1;
            u = static_cast<uint64_t>(-(v + 1)) + 1ULL;
        } else {
            sign = 1;
            u = static_cast<uint64_t>(v);
        }
        while (u > 0) {
            limbs.push_back(static_cast<uint32_t>(u % BASE));
            u /= BASE;
        }
    }

    static ZInt from_string(const std::string& s) {
        if (s.empty()) throw std::runtime_error("Empty integer string");
        size_t pos = 0;
        int sgn = 1;
        if (s[0] == '-') {
            sgn = -1;
            pos = 1;
        } else if (s[0] == '+') {
            pos = 1;
        }
        if (pos >= s.size()) throw std::runtime_error("Invalid integer: " + s);
        for (size_t i = pos; i < s.size(); ++i) {
            if (s[i] < '0' || s[i] > '9') {
                throw std::runtime_error("Forbidden non-digit in integer: " + s);
            }
        }
        ZInt out;
        out.sign = sgn;
        for (size_t end = s.size(); end > pos;) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t val = 0;
            for (size_t k = start; k < end; ++k) {
                val = val * 10U + static_cast<uint32_t>(s[k] - '0');
            }
            out.limbs.push_back(val);
            end = start;
        }
        out.trim();
        return out;
    }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
        if (limbs.empty()) sign = 0;
    }

    bool is_zero() const { return sign == 0; }
    ZInt abs_val() const {
        ZInt r = *this;
        if (r.sign < 0) r.sign = 1;
        return r;
    }
    ZInt operator-() const {
        ZInt r = *this;
        r.sign = -r.sign;
        return r;
    }

    static int cmp_abs(const ZInt& a, const ZInt& b) {
        if (a.limbs.size() != b.limbs.size()) {
            return (a.limbs.size() < b.limbs.size()) ? -1 : 1;
        }
        for (size_t i = a.limbs.size(); i > 0; --i) {
            if (a.limbs[i - 1] != b.limbs[i - 1]) {
                return (a.limbs[i - 1] < b.limbs[i - 1]) ? -1 : 1;
            }
        }
        return 0;
    }

    int cmp(const ZInt& b) const {
        if (sign != b.sign) return (sign < b.sign) ? -1 : 1;
        if (sign == 0) return 0;
        int ca = cmp_abs(*this, b);
        return (sign > 0) ? ca : -ca;
    }

    bool operator==(const ZInt& b) const { return cmp(b) == 0; }
    bool operator!=(const ZInt& b) const { return cmp(b) != 0; }
    bool operator<(const ZInt& b) const { return cmp(b) < 0; }
    bool operator<=(const ZInt& b) const { return cmp(b) <= 0; }
    bool operator>(const ZInt& b) const { return cmp(b) > 0; }
    bool operator>=(const ZInt& b) const { return cmp(b) >= 0; }

    static ZInt add_abs(const ZInt& a, const ZInt& b) {
        ZInt r;
        r.sign = 1;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry;
            if (i < a.limbs.size()) s += a.limbs[i];
            if (i < b.limbs.size()) s += b.limbs[i];
            r.limbs[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry > 0) r.limbs.push_back(static_cast<uint32_t>(carry));
        r.trim();
        return r;
    }

    static ZInt sub_abs(const ZInt& a, const ZInt& b) {
        // assumes |a| >= |b|
        ZInt r;
        r.sign = 1;
        r.limbs.resize(a.limbs.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            int64_t d = static_cast<int64_t>(a.limbs[i]) - borrow -
                        (i < b.limbs.size() ? static_cast<int64_t>(b.limbs[i]) : 0);
            if (d < 0) {
                d += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.limbs[i] = static_cast<uint32_t>(d);
        }
        r.trim();
        return r;
    }

    ZInt operator+(const ZInt& b) const {
        if (sign == 0) return b;
        if (b.sign == 0) return *this;
        if (sign == b.sign) {
            ZInt r = add_abs(*this, b);
            r.sign = sign;
            return r;
        }
        int ca = cmp_abs(*this, b);
        if (ca == 0) return ZInt(0);
        if (ca > 0) {
            ZInt r = sub_abs(*this, b);
            r.sign = sign;
            return r;
        } else {
            ZInt r = sub_abs(b, *this);
            r.sign = b.sign;
            return r;
        }
    }

    ZInt operator-(const ZInt& b) const { return *this + (-b); }

    ZInt operator*(const ZInt& b) const {
        if (sign == 0 || b.sign == 0) return ZInt(0);
        ZInt r;
        r.sign = sign * b.sign;
        r.limbs.assign(limbs.size() + b.limbs.size(), 0);
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = limbs[i];
            for (size_t j = 0; j < b.limbs.size(); ++j) {
                uint64_t cur = r.limbs[i + j] + ai * b.limbs[j] + carry;
                r.limbs[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t pos = i + b.limbs.size();
            while (carry > 0) {
                uint64_t cur = r.limbs[pos] + carry;
                r.limbs[pos] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++pos;
            }
        }
        r.trim();
        return r;
    }

    void mul_uint32(uint32_t m) {
        if (sign == 0 || m == 0) {
            sign = 0;
            limbs.clear();
            return;
        }
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs[i]) * m + carry;
            limbs[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry > 0) limbs.push_back(static_cast<uint32_t>(carry));
    }

    void shift_add_limb(uint32_t v) {
        if (sign == 0) {
            if (v > 0) {
                sign = 1;
                limbs.push_back(v);
            }
            return;
        }
        limbs.insert(limbs.begin(), v);
    }

    static std::pair<ZInt, ZInt> divmod_abs(const ZInt& a_in, const ZInt& b_in) {
        ZInt a = a_in.abs_val();
        ZInt b = b_in.abs_val();
        if (b.is_zero()) throw std::runtime_error("ZInt division by zero");
        if (cmp_abs(a, b) < 0) return {ZInt(0), a};
        ZInt q;
        q.sign = 1;
        q.limbs.resize(a.limbs.size(), 0);
        ZInt rem(0);
        for (size_t i = a.limbs.size(); i > 0; --i) {
            rem.shift_add_limb(a.limbs[i - 1]);
            if (cmp_abs(rem, b) < 0) {
                q.limbs[i - 1] = 0;
                continue;
            }
            // Tight O(1) __uint128_t quotient bracket [lo, hi] (at most 2 steps!)
            size_t m = b.limbs.size();
            __uint128_t rem_top = (rem.limbs.size() > m ? static_cast<__uint128_t>(rem.limbs[m]) * BASE : 0) +
                                  (rem.limbs.size() >= m ? static_cast<__uint128_t>(rem.limbs[m - 1]) : 0);
            uint64_t b_top = b.limbs[m - 1];
            uint32_t lo = static_cast<uint32_t>(std::max<__uint128_t>(1, rem_top / (b_top + 1)));
            uint32_t hi = static_cast<uint32_t>(std::min<__uint128_t>(BASE - 1, rem_top / b_top + 1));
            uint32_t best = lo;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                ZInt prod = b;
                prod.mul_uint32(mid);
                int c = cmp_abs(prod, rem);
                if (c <= 0) {
                    best = mid;
                    lo = mid + 1;
                } else {
                    hi = mid - 1;
                }
            }
            q.limbs[i - 1] = best;
            ZInt sub = b;
            sub.mul_uint32(best);
            rem = sub_abs(rem, sub);
        }
        q.trim();
        rem.trim();
        return {q, rem};
    }

    static ZInt gcd(ZInt a, ZInt b) {
        a = a.abs_val();
        b = b.abs_val();
        while (!b.is_zero()) {
            auto qr = divmod_abs(a, b);
            a = std::move(b);
            b = std::move(qr.second);
        }
        return a;
    }

    int64_t to_i64() const {
        if (sign == 0) return 0;
        if (limbs.size() > 2) throw std::runtime_error("ZInt overflow in to_i64");
        uint64_t v = limbs[0] + (limbs.size() == 2 ? static_cast<uint64_t>(limbs[1]) * BASE : 0ULL);
        return (sign < 0) ? -static_cast<int64_t>(v) : static_cast<int64_t>(v);
    }
};

// ============================================================================
// 2. EXACT RATIONAL QRat
// ============================================================================
struct QRat {
    ZInt n;
    ZInt d;

    QRat() : n(0), d(1) {}
    QRat(int64_t v) : n(v), d(1) {}
    QRat(ZInt num, ZInt den) : n(std::move(num)), d(std::move(den)) { normalize(); }

    void normalize() {
        if (d.is_zero()) throw std::runtime_error("QRat zero denominator");
        if (d.sign < 0) {
            n = -n;
            d = -d;
        }
        if (n.is_zero()) {
            d = ZInt(1);
            return;
        }
        ZInt g = ZInt::gcd(n, d);
        if (g != ZInt(1)) {
            n = ZInt::divmod_abs(n, g).first * ZInt(n.sign);
            d = ZInt::divmod_abs(d, g).first;
        }
    }

    bool is_zero() const { return n.is_zero(); }
    int sign() const { return n.sign; }
    QRat abs_val() const { return (n.sign < 0) ? QRat(-n, d) : *this; }
    QRat operator-() const { return QRat(-n, d); }

    QRat operator+(const QRat& b) const {
        if (is_zero()) return b;
        if (b.is_zero()) return *this;
        if (d == b.d) return QRat(n + b.n, d);
        return QRat(n * b.d + b.n * d, d * b.d);
    }
    QRat operator-(const QRat& b) const { return *this + (-b); }
    QRat operator*(const QRat& b) const {
        if (is_zero() || b.is_zero()) return QRat(0);
        ZInt g1 = ZInt::gcd(n, b.d);
        ZInt g2 = ZInt::gcd(b.n, d);
        ZInt n1 = ZInt::divmod_abs(n, g1).first * ZInt(n.sign);
        ZInt d2 = ZInt::divmod_abs(b.d, g1).first;
        ZInt n2 = ZInt::divmod_abs(b.n, g2).first * ZInt(b.n.sign);
        ZInt d1 = ZInt::divmod_abs(d, g2).first;
        QRat out;
        out.n = n1 * n2;
        out.d = d1 * d2;
        if (out.n.is_zero()) out.d = ZInt(1);
        return out;
    }
    QRat inv() const {
        if (is_zero()) throw std::runtime_error("QRat zero inverse");
        return QRat(d * ZInt(n.sign), n.abs_val());
    }
    QRat operator/(const QRat& b) const { return (*this) * b.inv(); }

    bool operator==(const QRat& b) const { return n == b.n && d == b.d; }
    bool operator!=(const QRat& b) const { return !(*this == b); }
    bool operator<(const QRat& b) const { return (n * b.d) < (b.n * d); }
    bool operator<=(const QRat& b) const { return (n * b.d) <= (b.n * d); }
    bool operator>(const QRat& b) const { return (n * b.d) > (b.n * d); }
    bool operator>=(const QRat& b) const { return (n * b.d) >= (b.n * d); }
};

// ============================================================================
// 3. STRICT EXACT-INTEGER RECURSIVE-DESCENT JSON PARSER
// ============================================================================
struct JVal {
    enum Type { JNULL, JBOOL, JINT, JSTR, JARR, JOBJ } type = JNULL;
    bool bval = false;
    ZInt ival;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
    const JVal& operator[](size_t i) const {
        if (i >= arr.size()) throw std::runtime_error("JSON array index OOB");
        return arr[i];
    }
    int64_t i64() const {
        if (type != JINT) throw std::runtime_error("Expected JSON int");
        return ival.to_i64();
    }
};

class ExactIntJsonParser {
    const std::string& s;
    size_t p = 0;

    void skip_ws() {
        while (p < s.size() && (s[p] == ' ' || s[p] == '\t' || s[p] == '\n' || s[p] == '\r')) ++p;
    }

public:
    explicit ExactIntJsonParser(const std::string& src) : s(src) {}

    JVal parse_all() {
        skip_ws();
        JVal v = parse_val();
        skip_ws();
        if (p != s.size()) throw std::runtime_error("Trailing characters in JSON");
        return v;
    }

    JVal parse_val() {
        skip_ws();
        if (p >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        char c = s[p];
        if (c == '"') {
            JVal v;
            v.type = JVal::JSTR;
            v.sval = parse_str();
            return v;
        }
        if (c == '[') {
            ++p;
            JVal v;
            v.type = JVal::JARR;
            skip_ws();
            if (p < s.size() && s[p] == ']') {
                ++p;
                return v;
            }
            while (true) {
                v.arr.push_back(parse_val());
                skip_ws();
                if (p < s.size() && s[p] == ',') {
                    ++p;
                } else if (p < s.size() && s[p] == ']') {
                    ++p;
                    break;
                } else {
                    throw std::runtime_error("Expected ',' or ']' in JSON array");
                }
            }
            return v;
        }
        if (c == '{') {
            ++p;
            JVal v;
            v.type = JVal::JOBJ;
            skip_ws();
            if (p < s.size() && s[p] == '}') {
                ++p;
                return v;
            }
            while (true) {
                skip_ws();
                std::string k = parse_str();
                skip_ws();
                if (p >= s.size() || s[p] != ':') throw std::runtime_error("Expected ':' in JSON object");
                ++p;
                v.obj[k] = parse_val();
                skip_ws();
                if (p < s.size() && s[p] == ',') {
                    ++p;
                } else if (p < s.size() && s[p] == '}') {
                    ++p;
                    break;
                } else {
                    throw std::runtime_error("Expected ',' or '}' in JSON object");
                }
            }
            return v;
        }
        if (s.compare(p, 4, "true") == 0) {
            p += 4;
            JVal v;
            v.type = JVal::JBOOL;
            v.bval = true;
            return v;
        }
        if (s.compare(p, 5, "false") == 0) {
            p += 5;
            JVal v;
            v.type = JVal::JBOOL;
            v.bval = false;
            return v;
        }
        if (s.compare(p, 4, "null") == 0) {
            p += 4;
            return JVal();
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            size_t start = p;
            if (s[p] == '-') ++p;
            if (p >= s.size() || s[p] < '0' || s[p] > '9') {
                throw std::runtime_error("Malformed integer token in JSON");
            }
            while (p < s.size() && s[p] >= '0' && s[p] <= '9') ++p;
            if (p < s.size() && (s[p] == '.' || s[p] == 'e' || s[p] == 'E')) {
                throw std::runtime_error("RADIX/EXPONENT TOKEN REJECTED BY EXACT-INTEGER PARSER!");
            }
            JVal v;
            v.type = JVal::JINT;
            v.ival = ZInt::from_string(s.substr(start, p - start));
            return v;
        }
        throw std::runtime_error(std::string("Unexpected JSON char: ") + c);
    }

    std::string parse_str() {
        if (s[p] != '"') throw std::runtime_error("Expected '\"'");
        ++p;
        std::string out;
        while (p < s.size()) {
            char c = s[p++];
            if (c == '"') return out;
            if (c == '\\') {
                if (p >= s.size()) throw std::runtime_error("Unterminated escape");
                char e = s[p++];
                if (e == '"' || e == '\\' || e == '/') out.push_back(e);
                else if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else if (e == 'r') out.push_back('\r');
                else out.push_back(e);
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated string");
    }
};

QRat jrat(const JVal& v) {
    if (v.type != JVal::JARR || v.arr.size() != 2 || v[0].type != JVal::JINT || v[1].type != JVal::JINT) {
        throw std::runtime_error("Malformed rational pair in JSON");
    }
    if (v[1].ival <= ZInt(0)) throw std::runtime_error("Non-positive rational denominator");
    return QRat(v[0].ival, v[1].ival);
}

// ============================================================================
// 4. POLYNOMIAL RING Q[t], STURM ISOLATION, AND KField = Q[t]/(P(t))
// ============================================================================
using QPoly = std::vector<QRat>;

QPoly qpoly_strip(QPoly p) {
    while (!p.empty() && p.back().is_zero()) p.pop_back();
    return p;
}

QRat qpoly_eval(const QPoly& p, const QRat& x) {
    QRat acc(0);
    for (size_t i = p.size(); i > 0; --i) {
        acc = acc * x + p[i - 1];
    }
    return acc;
}

QPoly qpoly_deriv(const QPoly& p) {
    QPoly d;
    for (size_t i = 1; i < p.size(); ++i) {
        d.push_back(p[i] * QRat(static_cast<int64_t>(i)));
    }
    return qpoly_strip(d);
}

std::pair<QPoly, QPoly> qpoly_divmod(QPoly a, QPoly b) {
    a = qpoly_strip(a);
    b = qpoly_strip(b);
    if (b.empty()) throw std::runtime_error("QPoly div by zero");
    if (a.size() < b.size()) return {{}, a};
    QPoly q(a.size() - b.size() + 1, QRat(0));
    QRat inv_lb = b.back().inv();
    while (a.size() >= b.size() && !a.empty()) {
        size_t sh = a.size() - b.size();
        QRat fac = a.back() * inv_lb;
        q[sh] = q[sh] + fac;
        for (size_t i = 0; i < b.size(); ++i) {
            a[sh + i] = a[sh + i] - fac * b[i];
        }
        a = qpoly_strip(a);
    }
    return {qpoly_strip(q), a};
}

void verify_sturm_unique(const QPoly& mod_in, const QRat& lo, const QRat& hi) {
    QPoly p = qpoly_strip(mod_in);
    size_t deg = p.size() - 1;
    if (deg == 1) {
        QRat rt = (-p[0]) / p[1];
        if (rt < lo || rt > hi) throw std::runtime_error("Deg-1 root out of range");
        return;
    }
    if (!(lo < hi)) throw std::runtime_error("Invalid Sturm bounds");
    if (qpoly_eval(p, lo).is_zero() || qpoly_eval(p, hi).is_zero()) {
        throw std::runtime_error("Endpoint is a root of minimal polynomial");
    }
    std::vector<QPoly> seq = {p, qpoly_deriv(p)};
    while (seq.back().size() > 1) {
        QPoly rem = qpoly_divmod(seq[seq.size() - 2], seq.back()).second;
        if (rem.empty()) throw std::runtime_error("Minimal polynomial not squarefree");
        for (auto& c : rem) c = -c;
        seq.push_back(std::move(rem));
    }
    auto count_var = [&](const QRat& x) -> int {
        std::vector<int> sgns;
        for (const auto& q : seq) {
            int s = qpoly_eval(q, x).sign();
            if (s != 0) sgns.push_back(s);
        }
        int changes = 0;
        for (size_t i = 0; i + 1 < sgns.size(); ++i) {
            if (sgns[i] != sgns[i + 1]) ++changes;
        }
        return changes;
    };
    int roots = count_var(lo) - count_var(hi);
    if (roots != 1) throw std::runtime_error("Sturm root count != 1");
}

struct KField {
    QPoly mod;
    std::vector<ZInt> mod_z;
    size_t deg = 1;
    QRat lo, hi;
    ZInt lo_num, hi_num, ivl_den;
    std::vector<ZInt> lo_pows, hi_pows;
    int p_lo_sign = 0;

    KField() = default;
    KField(QPoly m, QRat l, QRat h) : mod(std::move(m)), lo(std::move(l)), hi(std::move(h)) {
        if (mod.size() < 2 || mod.back() != QRat(1)) {
            throw std::runtime_error("Invalid monic minimal polynomial");
        }
        deg = mod.size() - 1;
        mod_z.resize(mod.size());
        for (size_t i = 0; i < mod.size(); ++i) {
            if (mod[i].d != ZInt(1)) {
                throw std::runtime_error("Minimal polynomial must have integer coefficients");
            }
            mod_z[i] = mod[i].n;
        }
        verify_sturm_unique(mod, lo, hi);
        p_lo_sign = qpoly_eval(mod, lo).sign();
        ZInt g = ZInt::gcd(lo.d, hi.d);
        ivl_den = ZInt::divmod_abs(lo.d, g).first * hi.d;
        lo_num = lo.n * ZInt::divmod_abs(ivl_den, lo.d).first;
        hi_num = hi.n * ZInt::divmod_abs(ivl_den, hi.d).first;
        rebuild_pows();
    }

    void rebuild_pows() {
        lo_pows.assign(deg, ZInt(1));
        hi_pows.assign(deg, ZInt(1));
        if (deg <= 1) return;
        std::vector<ZInt> d_pow(deg, ZInt(1));
        for (size_t k = 1; k < deg; ++k) d_pow[k] = d_pow[k - 1] * ivl_den;
        ZInt lp(1), hp(1);
        for (size_t k = 0; k < deg; ++k) {
            lo_pows[k] = lp * d_pow[deg - 1 - k];
            hi_pows[k] = hp * d_pow[deg - 1 - k];
            lp = lp * lo_num;
            hp = hp * hi_num;
        }
    }

    ZInt eval_mod_scaled(const ZInt& x_num, const ZInt& x_den) const {
        ZInt acc(0);
        ZInt d_pow(1);
        // Horner in homogeneous coordinates: sum_{k=0}^deg mod_z[k] * x_num^k * x_den^(deg-k)
        acc = mod_z[deg];
        for (size_t k = deg; k > 0; --k) {
            d_pow = d_pow * x_den;
            acc = acc * x_num + mod_z[k - 1] * d_pow;
        }
        return acc;
    }

    void bisect() {
        lo_num = lo_num * ZInt(2);
        hi_num = hi_num * ZInt(2);
        ivl_den = ivl_den * ZInt(2);
        ZInt mid_num = ZInt::divmod_abs(lo_num + hi_num, ZInt(2)).first *
                       ZInt((lo_num + hi_num).sign);
        int sm = eval_mod_scaled(mid_num, ivl_den).sign;
        if (sm == 0) {
            lo_num = mid_num;
            hi_num = mid_num;
        } else if (sm == p_lo_sign) {
            lo_num = mid_num;
        } else {
            hi_num = mid_num;
        }
        lo = QRat(lo_num, ivl_den);
        hi = QRat(hi_num, ivl_den);
        rebuild_pows();
    }
};

struct KElem {
    KField* kf = nullptr;
    std::vector<ZInt> num;
    ZInt den = ZInt(1);

    KElem() = default;
    KElem(KField* f, std::vector<ZInt> n_in, ZInt d_in)
        : kf(f), num(std::move(n_in)), den(std::move(d_in)) {
        reduce_and_normalize();
    }

    static KElem from_qpoly(KField* f, const QPoly& coeffs) {
        ZInt D(1);
        for (const auto& q : coeffs) {
            if (!q.is_zero() && q.d != D) {
                ZInt g = ZInt::gcd(D, q.d);
                D = ZInt::divmod_abs(D, g).first * q.d;
            }
        }
        std::vector<ZInt> ns(std::max(coeffs.size(), f->deg), ZInt(0));
        for (size_t i = 0; i < coeffs.size(); ++i) {
            if (!coeffs[i].is_zero()) {
                ns[i] = (coeffs[i].d == D) ? coeffs[i].n
                                           : coeffs[i].n * ZInt::divmod_abs(D, coeffs[i].d).first;
            }
        }
        return KElem(f, std::move(ns), std::move(D));
    }

    static KElem zero(KField* f) {
        return KElem(f, std::vector<ZInt>(f->deg, ZInt(0)), ZInt(1));
    }
    static KElem one(KField* f) {
        std::vector<ZInt> v(f->deg, ZInt(0));
        v[0] = ZInt(1);
        return KElem(f, std::move(v), ZInt(1));
    }
    static KElem rat(KField* f, const QRat& r) {
        std::vector<ZInt> v(f->deg, ZInt(0));
        v[0] = r.n;
        return KElem(f, std::move(v), r.d);
    }
    static KElem from_json(KField* f, const JVal& jv) {
        if (jv.type != JVal::JARR || jv.arr.size() != f->deg) {
            throw std::runtime_error("KElem coeff length mismatch");
        }
        QPoly v;
        v.reserve(f->deg);
        for (const auto& el : jv.arr) v.push_back(jrat(el));
        return from_qpoly(f, v);
    }

    void reduce_and_normalize() {
        if (den.is_zero()) throw std::runtime_error("KElem zero denominator");
        if (den.sign < 0) {
            den = -den;
            for (auto& x : num) x = -x;
        }
        while (num.size() > kf->deg) {
            ZInt top = std::move(num.back());
            num.pop_back();
            if (!top.is_zero()) {
                size_t off = num.size() - kf->deg;
                for (size_t i = 0; i < kf->deg; ++i) {
                    if (!kf->mod_z[i].is_zero()) {
                        num[off + i] = num[off + i] - top * kf->mod_z[i];
                    }
                }
            }
        }
        while (num.size() < kf->deg) num.push_back(ZInt(0));

        bool all_zero = true;
        for (const auto& x : num) {
            if (!x.is_zero()) {
                all_zero = false;
                break;
            }
        }
        if (all_zero) {
            den = ZInt(1);
            return;
        }
        if (den == ZInt(1)) return;

        ZInt g = den;
        for (const auto& x : num) {
            if (!x.is_zero()) {
                g = ZInt::gcd(g, x);
                if (g == ZInt(1)) break;
            }
        }
        if (g != ZInt(1)) {
            den = ZInt::divmod_abs(den, g).first;
            for (auto& x : num) {
                if (!x.is_zero()) {
                    x = ZInt::divmod_abs(x, g).first * ZInt(x.sign);
                }
            }
        }
    }

    bool is_zero() const {
        for (const auto& x : num) if (!x.is_zero()) return false;
        return true;
    }
    bool operator==(const KElem& b) const { return den == b.den && num == b.num; }
    bool operator!=(const KElem& b) const { return !(*this == b); }

    KElem operator-() const {
        KElem r = *this;
        for (auto& x : r.num) x = -x;
        return r;
    }
    KElem operator+(const KElem& b) const {
        if (is_zero()) return b;
        if (b.is_zero()) return *this;
        std::vector<ZInt> r(kf->deg);
        if (den == b.den) {
            for (size_t i = 0; i < kf->deg; ++i) r[i] = num[i] + b.num[i];
            return KElem(kf, std::move(r), den);
        }
        ZInt g = ZInt::gcd(den, b.den);
        ZInt da = ZInt::divmod_abs(b.den, g).first;
        ZInt db = ZInt::divmod_abs(den, g).first;
        for (size_t i = 0; i < kf->deg; ++i) {
            r[i] = num[i] * da + b.num[i] * db;
        }
        return KElem(kf, std::move(r), den * da);
    }
    KElem operator-(const KElem& b) const {
        if (b.is_zero()) return *this;
        if (is_zero()) return -b;
        std::vector<ZInt> r(kf->deg);
        if (den == b.den) {
            for (size_t i = 0; i < kf->deg; ++i) r[i] = num[i] - b.num[i];
            return KElem(kf, std::move(r), den);
        }
        ZInt g = ZInt::gcd(den, b.den);
        ZInt da = ZInt::divmod_abs(b.den, g).first;
        ZInt db = ZInt::divmod_abs(den, g).first;
        for (size_t i = 0; i < kf->deg; ++i) {
            r[i] = num[i] * da - b.num[i] * db;
        }
        return KElem(kf, std::move(r), den * da);
    }
    KElem operator*(const KElem& b) const {
        if (is_zero() || b.is_zero()) return zero(kf);
        std::vector<ZInt> p(2 * kf->deg - 1, ZInt(0));
        for (size_t i = 0; i < kf->deg; ++i) {
            if (!num[i].is_zero()) {
                for (size_t j = 0; j < kf->deg; ++j) {
                    if (!b.num[j].is_zero()) p[i + j] = p[i + j] + num[i] * b.num[j];
                }
            }
        }
        return KElem(kf, std::move(p), den * b.den);
    }
    KElem scale_rat(const QRat& r) const {
        if (r.is_zero() || is_zero()) return zero(kf);
        std::vector<ZInt> p(kf->deg);
        for (size_t i = 0; i < kf->deg; ++i) p[i] = num[i] * r.n;
        return KElem(kf, std::move(p), den * r.d);
    }
    KElem inv() const {
        QPoly r0 = kf->mod;
        QPoly c_poly(kf->deg);
        for (size_t i = 0; i < kf->deg; ++i) c_poly[i] = QRat(num[i], den);
        QPoly r1 = qpoly_strip(std::move(c_poly));
        if (r1.empty()) throw std::runtime_error("KElem zero inverse");
        QPoly s0 = {QRat(0)};
        QPoly s1 = {QRat(1)};
        while (!r1.empty()) {
            auto qr = qpoly_divmod(r0, r1);
            QPoly& q = qr.first;
            QPoly qs1(q.size() + s1.size(), QRat(0));
            for (size_t i = 0; i < q.size(); ++i) {
                for (size_t j = 0; j < s1.size(); ++j) {
                    qs1[i + j] = qs1[i + j] + q[i] * s1[j];
                }
            }
            size_t L = std::max(s0.size(), qs1.size());
            QPoly sn(L, QRat(0));
            for (size_t i = 0; i < L; ++i) {
                QRat a = (i < s0.size()) ? s0[i] : QRat(0);
                QRat b = (i < qs1.size()) ? qs1[i] : QRat(0);
                sn[i] = a - b;
            }
            r0 = std::move(r1);
            r1 = std::move(qr.second);
            s0 = std::move(s1);
            s1 = qpoly_strip(std::move(sn));
        }
        if (r0.size() != 1 || r0[0].is_zero()) throw std::runtime_error("Non-invertible KElem");
        QRat inv_c = r0[0].inv();
        for (auto& x : s0) x = x * inv_c;
        return from_qpoly(kf, s0);
    }

    int sign() const {
        if (is_zero()) return 0;
        if (kf->deg == 1) return num[0].sign;
        for (int iter = 0; iter < 256; ++iter) {
            if (kf->lo_num.sign >= 0) {
                ZInt lo_z(0), hi_z(0);
                for (size_t k = 0; k < kf->deg; ++k) {
                    if (num[k].sign > 0) {
                        lo_z = lo_z + num[k] * kf->lo_pows[k];
                        hi_z = hi_z + num[k] * kf->hi_pows[k];
                    } else if (num[k].sign < 0) {
                        lo_z = lo_z + num[k] * kf->hi_pows[k];
                        hi_z = hi_z + num[k] * kf->lo_pows[k];
                    }
                }
                if (lo_z.sign > 0) return 1;
                if (hi_z.sign < 0) return -1;
            } else {
                QRat lp(1), hp(1), lo_s(0), hi_s(0);
                for (size_t k = 0; k < kf->deg; ++k) {
                    if (!num[k].is_zero()) {
                        QRat ck(num[k], den);
                        QRat a = ck * lp;
                        QRat b = ck * hp;
                        if (a <= b) {
                            lo_s = lo_s + a;
                            hi_s = hi_s + b;
                        } else {
                            lo_s = lo_s + b;
                            hi_s = hi_s + a;
                        }
                    }
                    lp = lp * kf->lo;
                    hp = hp * kf->hi;
                }
                if (lo_s.sign() > 0) return 1;
                if (hi_s.sign() < 0) return -1;
            }
            kf->bisect();
        }
        throw std::runtime_error("KElem sign isolation exceeded 256 bisections");
    }

    KElem abs_val() const { return (sign() < 0) ? (-(*this)) : *this; }
};

// ============================================================================
// 5. INDEPENDENT PEP & CERTIFICATE VERIFICATION LOGIC
// ============================================================================
using KMat = std::vector<std::vector<KElem>>;

struct SchedCert {
    int N = 0;
    KField kf;
    std::vector<KElem> h;
    KElem C_star;
    std::vector<std::pair<int, int>> act_pairs;
    std::vector<KElem> lams;
    std::vector<KElem> w;
};

KMat make_pep_M(KField* kf, const std::vector<KElem>& h, int i, int j) {
    int n = static_cast<int>(h.size());
    int d = n + 2;
    KElem z = KElem::zero(kf);
    KElem one = KElem::one(kf);
    QRat half(ZInt(1), ZInt(2));

    auto get_X = [&](int row, int col) -> KElem {
        if (row == 0) return z;
        if (col == 0) return one;
        int k = row - 1;
        int m = col - 1;
        if (m < k) return -h[m];
        return z;
    };
    auto get_G = [&](int row, int col) -> KElem {
        if (row >= 1 && row == col) return one;
        return z;
    };

    std::vector<KElem> dx(d, z), dg(d, z);
    for (int c = 0; c < d; ++c) {
        dx[c] = get_X(i, c) - get_X(j, c);
        dg[c] = get_G(i, c) - get_G(j, c);
    }
    KMat M(d, std::vector<KElem>(d, z));
    for (int r = 0; r < d; ++r) {
        for (int c = 0; c < d; ++c) {
            KElem s = get_G(j, r) * dx[c] + dx[r] * get_G(j, c) + dg[r] * dg[c];
            M[r][c] = s.scale_rat(half);
        }
    }
    return M;
}

KMat make_pep_dM(KField* kf, int n, int m, int i, int j) {
    int d = n + 2;
    KElem z = KElem::zero(kf);
    KMat M(d, std::vector<KElem>(d, z));
    int sgn = ((i >= m + 2) ? -1 : 0) - ((j >= m + 2) ? -1 : 0);
    if (sgn != 0 && j >= 1) {
        KElem val = KElem::rat(kf, QRat(ZInt(sgn), ZInt(2)));
        M[j][m + 1] = M[j][m + 1] + val;
        M[m + 1][j] = M[m + 1][j] + val;
    }
    return M;
}

// (mat_inner replaced by zmat_inner above)

void verify_gram_all(const JVal& root, std::map<std::string, SchedCert>& out) {
    if (root.at("schema").sval != "x55-obsf-exact-gram-v1") throw std::runtime_error("Bad gram schema");
    const JVal& scheds = root.at("schedules");
    std::vector<std::string> req = {"N1", "N2", "N3", "N4_A", "N4_B", "N5"};
    out.clear();

    for (const auto& key : req) {
        const JVal& sc = scheds.at(key);
        SchedCert cert;
        cert.N = static_cast<int>(sc.at("N").i64());
        QPoly modp;
        for (const auto& mp : sc.at("minpoly_coeffs").arr) modp.push_back(jrat(mp));
        QRat lo = jrat(sc.at("root_interval")[0]);
        QRat hi = jrat(sc.at("root_interval")[1]);
        cert.kf = KField(modp, lo, hi);

        auto& ins = out[key] = std::move(cert);
        KField* kf = &ins.kf;

        for (const auto& hj : sc.at("stepsizes").arr) {
            KElem hk = KElem::from_json(kf, hj);
            if (hk.sign() <= 0) throw std::runtime_error(key + ": non-positive h");
            ins.h.push_back(std::move(hk));
        }
        if (static_cast<int>(ins.h.size()) != ins.N) throw std::runtime_error(key + ": h len");

        ins.C_star = KElem::from_json(kf, sc.at("rate_C_star"));
        if (ins.C_star.sign() <= 0) throw std::runtime_error(key + ": C_star <= 0");

        std::set<std::pair<int, int>> uniq_p;
        for (const auto& pj : sc.at("active_pairs").arr) {
            int i = static_cast<int>(pj[0].i64());
            int j = static_cast<int>(pj[1].i64());
            ins.act_pairs.push_back({i, j});
            uniq_p.insert({i, j});
        }
        if (uniq_p.size() != ins.act_pairs.size()) throw std::runtime_error(key + ": dup pairs");

        for (const auto& lj : sc.at("multipliers_lambda").arr) {
            KElem lk = KElem::from_json(kf, lj);
            if (lk.sign() <= 0) throw std::runtime_error(key + ": lambda <= 0");
            ins.lams.push_back(std::move(lk));
        }
        if (ins.lams.size() != ins.act_pairs.size()) throw std::runtime_error(key + ": lam len");

        for (const auto& wj : sc.at("rank1_vector_w").arr) {
            ins.w.push_back(KElem::from_json(kf, wj));
        }
        int d = ins.N + 2;
        if (static_cast<int>(ins.w.size()) != d) throw std::runtime_error(key + ": w len");

        // Quadratic identity & w endpoints
        KElem prod = KElem::one(kf);
        for (const auto& hk : ins.h) prod = prod * (hk - KElem::one(kf));
        QRat half(ZInt(1), ZInt(2));
        if ((prod * prod).scale_rat(half) != ins.C_star) throw std::runtime_error(key + ": quad != C*");
        if (ins.w[0] != prod || ins.w[d - 1] != -KElem::one(kf)) throw std::runtime_error(key + ": w end");

        // Flow conservation
        for (int v = 0; v < d; ++v) {
            KElem net = KElem::zero(kf);
            for (size_t k = 0; k < ins.act_pairs.size(); ++k) {
                int ip = ins.act_pairs[k].first, jp = ins.act_pairs[k].second;
                if (ip < 0 || ip >= d || jp < 0 || jp >= d || ip == jp) throw std::runtime_error("bad pair");
                if (jp == v) net = net + ins.lams[k];
                if (ip == v) net = net - ins.lams[k];
            }
            KElem exp_v = (v == 0) ? (-KElem::one(kf)) : ((v == d - 1) ? KElem::one(kf) : KElem::zero(kf));
            if (net != exp_v) throw std::runtime_error(key + ": flow failed");
        }

        // Rank-1 PSD Gram identity
        std::vector<KMat> M_list;
        for (const auto& pr : ins.act_pairs) M_list.push_back(make_pep_M(kf, ins.h, pr.first, pr.second));
        for (int r = 0; r < d; ++r) {
            for (int c = r; c < d; ++c) {
                KElem lhs = (r == 0 && c == 0) ? ins.C_star : KElem::zero(kf);
                for (size_t k = 0; k < ins.lams.size(); ++k) {
                    lhs = lhs + ins.lams[k] * M_list[k][r][c];
                }
                KElem rhs = (ins.w[r] * ins.w[c]).scale_rat(half);
                if (lhs != rhs) throw std::runtime_error(key + ": Gram entry mismatch");
            }
        }
    }

    // Twin check N4_A vs N4_B
    const auto& A = out.at("N4_A");
    const auto& B = out.at("N4_B");
    if (A.C_star != B.C_star || A.h[0] != B.h[1] || A.h[1] != B.h[0] ||
        A.h[2] != B.h[2] || A.h[3] != B.h[3]) {
        throw std::runtime_error("N4_A / N4_B twin mismatch");
    }
}

using ZPoly = std::vector<ZInt>;

ZInt z_lcm(const ZInt& a, const ZInt& b) {
    if (a.is_zero() || b.is_zero()) return ZInt(0);
    ZInt g = ZInt::gcd(a, b);
    return ZInt::divmod_abs(a, g).first * b.abs_val();
}

ZPoly zpoly_zero(size_t deg) { return ZPoly(deg, ZInt(0)); }

bool zpoly_is_zero(const ZPoly& a) {
    for (const auto& x : a) if (!x.is_zero()) return false;
    return true;
}

ZPoly zpoly_neg(const ZPoly& a) {
    ZPoly r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = -a[i];
    return r;
}

ZPoly zpoly_add(const ZPoly& a, const ZPoly& b) {
    ZPoly r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = a[i] + b[i];
    return r;
}

ZPoly zpoly_sub(const ZPoly& a, const ZPoly& b) {
    ZPoly r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = a[i] - b[i];
    return r;
}

ZPoly zpoly_scale(const ZPoly& a, const ZInt& s) {
    ZPoly r(a.size(), ZInt(0));
    if (s.is_zero()) return r;
    for (size_t i = 0; i < a.size(); ++i) {
        if (!a[i].is_zero()) r[i] = a[i] * s;
    }
    return r;
}

ZPoly zpoly_mul(KField* kf, const ZPoly& a, const ZPoly& b) {
    size_t deg = kf->deg;
    if (zpoly_is_zero(a) || zpoly_is_zero(b)) return zpoly_zero(deg);
    ZPoly p(2 * deg - 1, ZInt(0));
    for (size_t i = 0; i < deg; ++i) {
        if (!a[i].is_zero()) {
            for (size_t j = 0; j < deg; ++j) {
                if (!b[j].is_zero()) p[i + j] = p[i + j] + a[i] * b[j];
            }
        }
    }
    while (p.size() > deg) {
        ZInt top = std::move(p.back());
        p.pop_back();
        if (!top.is_zero()) {
            size_t off = p.size() - deg;
            for (size_t i = 0; i < deg; ++i) {
                if (!kf->mod_z[i].is_zero()) p[off + i] = p[off + i] - top * kf->mod_z[i];
            }
        }
    }
    return p;
}

int zpoly_sign(KField* kf, const ZPoly& a) {
    if (zpoly_is_zero(a)) return 0;
    if (kf->deg == 1) return a[0].sign;
    for (int iter = 0; iter < 256; ++iter) {
        if (kf->lo_num.sign >= 0) {
            ZInt lo_z(0), hi_z(0);
            for (size_t k = 0; k < kf->deg; ++k) {
                if (a[k].sign > 0) {
                    lo_z = lo_z + a[k] * kf->lo_pows[k];
                    hi_z = hi_z + a[k] * kf->hi_pows[k];
                } else if (a[k].sign < 0) {
                    lo_z = lo_z + a[k] * kf->hi_pows[k];
                    hi_z = hi_z + a[k] * kf->lo_pows[k];
                }
            }
            if (lo_z.sign > 0) return 1;
            if (hi_z.sign < 0) return -1;
        } else {
            KElem tmp(kf, a, ZInt(1));
            return tmp.sign();
        }
        kf->bisect();
    }
    throw std::runtime_error("zpoly_sign isolation exceeded 256 bisections");
}

ZPoly zpoly_abs(KField* kf, const ZPoly& a) {
    return (zpoly_sign(kf, a) < 0) ? zpoly_neg(a) : a;
}

using ZMat = std::vector<std::vector<ZPoly>>;

ZPoly zmat_inner(KField* kf, const ZMat& A, const ZMat& B) {
    ZPoly acc = zpoly_zero(kf->deg);
    for (size_t r = 0; r < A.size(); ++r) {
        for (size_t c = 0; c < A[r].size(); ++c) {
            if (!zpoly_is_zero(A[r][c]) && !zpoly_is_zero(B[r][c])) {
                acc = zpoly_add(acc, zpoly_mul(kf, A[r][c], B[r][c]));
            }
        }
    }
    return acc;
}

void verify_cones_all(const JVal& root, std::map<std::string, SchedCert>& grams) {
    if (root.at("schema").sval != "x55-obsf-local-cones-v1") throw std::runtime_error("Bad cone schema");
    const JVal& collars = root.at("collars");
    for (const std::string& key : {"N3", "N4_A", "N4_B", "N5"}) {
        const JVal& col = collars.at(key);
        SchedCert& sc = grams.at(key);
        KField* kf = &sc.kf;
        size_t deg = kf->deg;
        int n = sc.N;
        if (static_cast<int>(col.at("N").i64()) != n) throw std::runtime_error("cone N mismatch");
        QRat rho = jrat(col.at("collar_radius"));
        if (rho.sign() <= 0) throw std::runtime_error("rho <= 0");

        int d = n + 2, r_dim = n + 1;
        std::vector<std::pair<int, int>> all_p;
        std::vector<KMat> M_all;
        ZInt D_M(1);
        for (int i = 0; i < d; ++i) {
            for (int j = 0; j < d; ++j) {
                if (i != j) {
                    all_p.push_back({i, j});
                    KMat Mp = make_pep_M(kf, sc.h, i, j);
                    for (int r = 0; r < d; ++r)
                        for (int c = 0; c < d; ++c) D_M = z_lcm(D_M, Mp[r][c].den);
                    M_all.push_back(std::move(Mp));
                }
            }
        }
        std::vector<ZMat> M_z(all_p.size(), ZMat(d, std::vector<ZPoly>(d, zpoly_zero(deg))));
        for (size_t pidx = 0; pidx < all_p.size(); ++pidx) {
            for (int r = 0; r < d; ++r) {
                for (int c = 0; c < d; ++c) {
                    ZInt mul = ZInt::divmod_abs(D_M, M_all[pidx][r][c].den).first;
                    M_z[pidx][r][c] = zpoly_scale(M_all[pidx][r][c].num, mul);
                }
            }
        }

        auto dm_trace = [&](int m, int ip, int jp, const ZMat& B) -> ZPoly {
            int sgn = ((ip >= m + 2) ? -1 : 0) - ((jp >= m + 2) ? -1 : 0);
            if (sgn == 0 || jp == 0) return zpoly_zero(deg);
            // 2 * <dM_m, B> = sgn * (B[jp][m+1] + B[m+1][jp])
            ZPoly s = zpoly_add(B[jp][m + 1], B[m + 1][jp]);
            return (sgn > 0) ? s : zpoly_neg(s);
        };

        std::set<std::pair<int, int>> seen;
        for (const auto& cj : col.at("cones").arr) {
            int jc = static_cast<int>(cj.at("j_coord").i64());
            int sig = static_cast<int>(cj.at("sigma").i64());
            if (jc < 0 || jc >= n || (sig != -1 && sig != 1)) throw std::runtime_error("bad cone idx");
            seen.insert({jc, sig});

            std::vector<KElem> f_base;
            ZInt L_F(1);
            for (const auto& fj : cj.at("f_base").arr) {
                KElem fk = KElem::from_json(kf, fj);
                L_F = z_lcm(L_F, fk.den);
                f_base.push_back(std::move(fk));
            }
            if (static_cast<int>(f_base.size()) != d || !f_base[0].is_zero() || f_base[d - 1] != sc.C_star) {
                throw std::runtime_error("bad f_base");
            }
            std::vector<ZPoly> f_z(d);
            for (int i = 0; i < d; ++i) {
                f_z[i] = zpoly_scale(f_base[i].num, ZInt::divmod_abs(L_F, f_base[i].den).first);
            }

            KMat W0(d, std::vector<KElem>(r_dim));
            for (int r = 0; r < d; ++r) {
                for (int c = 0; c < r_dim; ++c) W0[r][c] = KElem::from_json(kf, cj.at("W0")[r][c]);
            }
            for (int c = 0; c < r_dim; ++c) {
                if (W0[0][c] != (c == 0 ? KElem::one(kf) : KElem::zero(kf))) {
                    throw std::runtime_error("W0 row 0 != e_0");
                }
            }

            std::vector<KElem> D0;
            ZInt L_D(1);
            for (const auto& dj : cj.at("D0").arr) {
                KElem dk = KElem::from_json(kf, dj);
                if (dk.sign() <= 0) throw std::runtime_error("D0 <= 0");
                L_D = z_lcm(L_D, dk.den);
                D0.push_back(std::move(dk));
            }
            if (static_cast<int>(D0.size()) != r_dim) throw std::runtime_error("D0 len");
            if (D0[0] != KElem::one(kf)) throw std::runtime_error("D0[0] != 1");
            std::vector<ZPoly> D0_z(r_dim);
            for (int k = 0; k < r_dim; ++k) {
                D0_z[k] = zpoly_scale(D0[k].num, ZInt::divmod_abs(L_D, D0[k].den).first);
            }

            ZInt den_z = cj.at("dyadic_denom").ival;
            if (den_z <= ZInt(0)) throw std::runtime_error("dyadic_denom <= 0");

            std::vector<std::vector<ZInt>> Gamma_z(n + 1, std::vector<ZInt>(n));
            for (int ir = 0; ir <= n; ++ir) {
                for (int m = 0; m < n; ++m) {
                    Gamma_z[ir][m] = cj.at("Gamma_num")[ir][m].ival;
                }
            }
            std::vector<std::vector<std::vector<ZInt>>> Delta_z(
                n, std::vector<std::vector<ZInt>>(d, std::vector<ZInt>(r_dim)));
            for (int m = 0; m < n; ++m) {
                for (int r = 0; r < d; ++r) {
                    for (int c = 0; c < r_dim; ++c) {
                        Delta_z[m][r][c] = cj.at("Delta_num")[m][r][c].ival;
                        if (r == 0 && !Delta_z[m][r][c].is_zero()) throw std::runtime_error("Delta row 0 != 0");
                    }
                }
            }

            ZInt obj_s = (sig == 1 ? Gamma_z[n][jc] : -Gamma_z[n][jc]);
            for (int k = 0; k < n; ++k) if (k != jc) obj_s = obj_s - Gamma_z[n][k].abs_val();
            if (obj_s.sign <= 0) throw std::runtime_error("obj_s <= 0");

            KElem z = KElem::zero(kf);
            KMat WD(d, std::vector<KElem>(r_dim, z));
            ZInt L_WD(1);
            for (int r = 0; r < d; ++r) {
                for (int k = 0; k < r_dim; ++k) {
                    WD[r][k] = W0[r][k] * D0[k];
                    L_WD = z_lcm(L_WD, WD[r][k].den);
                }
            }
            ZMat WD_z(d, std::vector<ZPoly>(r_dim));
            for (int r = 0; r < d; ++r) {
                for (int k = 0; k < r_dim; ++k) {
                    WD_z[r][k] = zpoly_scale(WD[r][k].num, ZInt::divmod_abs(L_WD, WD[r][k].den).first);
                }
            }

            KMat P_star_k(d, std::vector<KElem>(d, z));
            ZInt L_star(1);
            for (int r = 0; r < d; ++r) {
                for (int c = r; c < d; ++c) {
                    KElem acc = z;
                    for (int k = 0; k < r_dim; ++k) acc = acc + WD[r][k] * W0[c][k];
                    P_star_k[r][c] = acc;
                    P_star_k[c][r] = acc;
                    L_star = z_lcm(L_star, acc.den);
                }
            }
            ZMat P_star_z(d, std::vector<ZPoly>(d));
            for (int r = 0; r < d; ++r) {
                for (int c = 0; c < d; ++c) {
                    P_star_z[r][c] = zpoly_scale(P_star_k[r][c].num, ZInt::divmod_abs(L_star, P_star_k[r][c].den).first);
                }
            }

            // P1_z has exact denominator D_P1 = L_WD * den_z
            ZInt D_P1 = L_WD * den_z;
            std::vector<ZMat> P1_z(n, ZMat(d, std::vector<ZPoly>(d, zpoly_zero(deg))));
            for (int m = 0; m < n; ++m) {
                for (int r = 0; r < d; ++r) {
                    for (int c = r; c < d; ++c) {
                        ZPoly acc = zpoly_zero(deg);
                        for (int k = 0; k < r_dim; ++k) {
                            if (!Delta_z[m][c][k].is_zero())
                                acc = zpoly_add(acc, zpoly_scale(WD_z[r][k], Delta_z[m][c][k]));
                            if (!Delta_z[m][r][k].is_zero())
                                acc = zpoly_add(acc, zpoly_scale(WD_z[c][k], Delta_z[m][r][k]));
                        }
                        P1_z[m][r][c] = acc;
                        P1_z[m][c][r] = acc;
                    }
                }
            }

            // P2_z has exact denominator D_P2 = 2 * L_D * den_z^2
            ZInt D_P2 = ZInt(2) * L_D * den_z * den_z;
            std::vector<std::vector<ZMat>> P2_z(n, std::vector<ZMat>(n, ZMat(d, std::vector<ZPoly>(d, zpoly_zero(deg)))));
            for (int m1 = 0; m1 < n; ++m1) {
                for (int m2 = m1; m2 < n; ++m2) {
                    for (int r = 0; r < d; ++r) {
                        for (int c = r; c < d; ++c) {
                            ZPoly acc = zpoly_zero(deg);
                            for (int k = 0; k < r_dim; ++k) {
                                ZInt w12 = Delta_z[m1][r][k] * Delta_z[m2][c][k] +
                                           Delta_z[m2][r][k] * Delta_z[m1][c][k];
                                if (!w12.is_zero()) acc = zpoly_add(acc, zpoly_scale(D0_z[k], w12));
                            }
                            P2_z[m1][m2][r][c] = acc;
                            P2_z[m1][m2][c][r] = acc;
                            P2_z[m2][m1][r][c] = acc;
                            P2_z[m2][m1][c][r] = acc;
                        }
                    }
                }
            }

            // Precompute cleared-denominator integer scales for c0, c1, C2, C3:
            ZInt U0 = z_lcm(L_F, D_M * L_star);
            ZInt mul0_f = ZInt::divmod_abs(U0, L_F).first;
            ZInt mul0_mp = ZInt::divmod_abs(U0, D_M * L_star).first;

            ZInt U1 = z_lcm(den_z, z_lcm(D_M * D_P1, ZInt(2) * L_star));
            ZInt mul1_g = ZInt::divmod_abs(U1, den_z).first;
            ZInt mul1_mp1 = ZInt::divmod_abs(U1, D_M * D_P1).first;
            ZInt mul1_dmp = ZInt::divmod_abs(U1, ZInt(2) * L_star).first;

            ZInt U2 = z_lcm(D_M * D_P2, ZInt(2) * D_P1);
            ZInt mul2_mp2 = ZInt::divmod_abs(U2, D_M * D_P2).first;
            ZInt mul2_dmp1 = ZInt::divmod_abs(U2, ZInt(2) * D_P1).first;

            ZInt U3 = ZInt(2) * D_P2;

            ZInt rn = rho.n, rd = rho.d;
            ZInt rd2 = rd * rd, rd3 = rd2 * rd;
            ZInt rn2 = rn * rn, rn3 = rn2 * rn;

            ZInt U_tight = z_lcm(U1, z_lcm(rd * U2, rd2 * U3));
            ZInt mt_1 = ZInt::divmod_abs(U_tight, U1).first;
            ZInt mt_2 = rn * ZInt::divmod_abs(U_tight, rd * U2).first;
            ZInt mt_3 = rn2 * ZInt::divmod_abs(U_tight, rd2 * U3).first;

            ZInt U_slack = z_lcm(U0, z_lcm(rd * U1, z_lcm(rd2 * U2, rd3 * U3)));
            ZInt ms_0 = ZInt::divmod_abs(U_slack, U0).first;
            ZInt ms_1 = rn * ZInt::divmod_abs(U_slack, rd * U1).first;
            ZInt ms_2 = rn2 * ZInt::divmod_abs(U_slack, rd2 * U2).first;
            ZInt ms_3 = rn3 * ZInt::divmod_abs(U_slack, rd3 * U3).first;

            for (size_t pidx = 0; pidx < all_p.size(); ++pidx) {
                int ip = all_p[pidx].first, jp = all_p[pidx].second;
                ZPoly c0_u = zpoly_sub(
                    zpoly_scale(zpoly_sub(f_z[ip], f_z[jp]), mul0_f),
                    zpoly_scale(zmat_inner(kf, M_z[pidx], P_star_z), mul0_mp));
                int s0 = zpoly_sign(kf, c0_u);
                if (s0 < 0) throw std::runtime_error("cone c0 < 0");

                std::vector<ZPoly> c1_u(n, zpoly_zero(deg));
                for (int m = 0; m < n; ++m) {
                    ZInt gi = (ip > 0) ? Gamma_z[ip - 1][m] : ZInt(0);
                    ZInt gj = (jp > 0) ? Gamma_z[jp - 1][m] : ZInt(0);
                    ZPoly g_term = zpoly_zero(deg);
                    g_term[0] = (gi - gj) * mul1_g;
                    ZPoly mp1 = zpoly_scale(zmat_inner(kf, M_z[pidx], P1_z[m]), mul1_mp1);
                    ZPoly dmp = zpoly_scale(dm_trace(m, ip, jp, P_star_z), mul1_dmp);
                    c1_u[m] = zpoly_sub(zpoly_sub(g_term, mp1), dmp);
                }

                // Precompute <M_z[pidx], P2_z[m1][m2]> exploiting symmetry in (m1, m2)
                std::vector<std::vector<ZPoly>> mp2_tbl(n, std::vector<ZPoly>(n));
                for (int m1 = 0; m1 < n; ++m1) {
                    for (int m2 = m1; m2 < n; ++m2) {
                        ZPoly v = zpoly_scale(zmat_inner(kf, M_z[pidx], P2_z[m1][m2]), mul2_mp2);
                        mp2_tbl[m1][m2] = v;
                        mp2_tbl[m2][m1] = v;
                    }
                }

                ZPoly C2_u = zpoly_zero(deg);
                for (int m1 = 0; m1 < n; ++m1) {
                    for (int m2 = 0; m2 < n; ++m2) {
                        ZPoly dmp1 = zpoly_scale(dm_trace(m1, ip, jp, P1_z[m2]), mul2_dmp1);
                        ZPoly val2 = zpoly_neg(zpoly_add(mp2_tbl[m1][m2], dmp1));
                        C2_u = zpoly_add(C2_u, zpoly_abs(kf, val2));
                    }
                }

                ZPoly C3_u = zpoly_zero(deg);
                for (int m0 = 0; m0 < n; ++m0) {
                    int sgn_m0 = ((ip >= m0 + 2) ? -1 : 0) - ((jp >= m0 + 2) ? -1 : 0);
                    if (sgn_m0 == 0 || jp == 0) continue;
                    for (int m1 = 0; m1 < n; ++m1) {
                        for (int m2 = 0; m2 < n; ++m2) {
                            ZPoly val3 = zpoly_neg(dm_trace(m0, ip, jp, P2_z[m1][m2]));
                            if (m1 == m2) {
                                C3_u = zpoly_add(C3_u, zpoly_abs(kf, val3));
                            } else if (m1 < m2) {
                                C3_u = zpoly_add(C3_u, zpoly_scale(zpoly_abs(kf, val3), ZInt(2)));
                            }
                        }
                    }
                }

                if (s0 == 0) {
                    ZPoly s1_u = (sig == 1) ? c1_u[jc] : zpoly_neg(c1_u[jc]);
                    for (int k = 0; k < n; ++k) {
                        if (k != jc) s1_u = zpoly_sub(s1_u, zpoly_abs(kf, c1_u[k]));
                    }
                    if (zpoly_sign(kf, s1_u) <= 0) throw std::runtime_error("tight cone s1 <= 0");
                    ZPoly rem_u = zpoly_sub(
                        zpoly_sub(zpoly_scale(s1_u, mt_1), zpoly_scale(C2_u, mt_2)),
                        zpoly_scale(C3_u, mt_3));
                    if (zpoly_sign(kf, rem_u) <= 0) throw std::runtime_error("tight cone rem <= 0");
                } else {
                    ZPoly C1_u = zpoly_zero(deg);
                    for (int m = 0; m < n; ++m) C1_u = zpoly_add(C1_u, zpoly_abs(kf, c1_u[m]));
                    ZPoly rem_u = zpoly_sub(
                        zpoly_sub(
                            zpoly_sub(zpoly_scale(c0_u, ms_0), zpoly_scale(C1_u, ms_1)),
                            zpoly_scale(C2_u, ms_2)),
                        zpoly_scale(C3_u, ms_3));
                    if (zpoly_sign(kf, rem_u) <= 0) throw std::runtime_error("slack cone rem <= 0");
                }
            }
        }
        if (static_cast<int>(seen.size()) != 2 * n) throw std::runtime_error("incomplete cones");
    }
}

void verify_gap_and_barrier(const JVal& root, std::map<std::string, SchedCert>& grams) {
    if (root.at("schema").sval != "x55-obsf-n4-1d-gap-and-barrier-v1") throw std::runtime_error("Bad gap schema");
    SchedCert& A = grams.at("N4_A");
    SchedCert& B = grams.at("N4_B");
    KField* kf = &A.kf;
    int d = 6;
    KElem z = KElem::zero(kf), one = KElem::one(kf);
    QRat half(ZInt(1), ZInt(2));

    std::map<std::pair<int, int>, KMat> M_map;
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            if (i != j) M_map[{i, j}] = make_pep_M(kf, A.h, i, j);

    // 1. Check Q_(5,4) identity on ker(w^T)
    const JVal& g1d = root.at("1d_dimensional_gap");
    std::vector<KElem> mu54;
    for (const auto& mj : g1d.at("ker_w_pair_54_weights").arr) mu54.push_back(KElem::from_json(kf, mj));
    if (mu54.size() != A.act_pairs.size()) throw std::runtime_error("mu54 len");

    auto ker_form = [&](int ip, int jp) {
        const KMat& Mp = M_map.at({ip, jp});
        std::vector<KElem> fc(4, z);
        if (1 <= ip && ip <= 4) fc[ip - 1] = fc[ip - 1] + one;
        if (1 <= jp && jp <= 4) fc[jp - 1] = fc[jp - 1] - one;
        KElem f5c = (ip == 5 ? one : z) - (jp == 5 ? one : z);
        KMat Qm(5, std::vector<KElem>(5, z));
        for (int ra = 0; ra < 5; ++ra) {
            for (int cb = 0; cb < 5; ++cb) {
                Qm[ra][cb] = -(Mp[ra][cb] + A.w[ra] * Mp[5][cb] + Mp[ra][5] * A.w[cb] +
                               A.w[ra] * A.w[cb] * Mp[5][5]);
            }
        }
        Qm[0][0] = Qm[0][0] + f5c * A.C_star;
        return std::make_pair(fc, Qm);
    };

    auto [f54, Q54] = ker_form(5, 4);
    std::vector<KElem> fsum(4, z);
    KMat Qsum(5, std::vector<KElem>(5, z));
    for (size_t k = 0; k < mu54.size(); ++k) {
        auto [fp, Qp] = ker_form(A.act_pairs[k].first, A.act_pairs[k].second);
        for (int i = 0; i < 4; ++i) fsum[i] = fsum[i] + mu54[k] * fp[i];
        for (int ra = 0; ra < 5; ++ra)
            for (int cb = 0; cb < 5; ++cb) Qsum[ra][cb] = Qsum[ra][cb] + mu54[k] * Qp[ra][cb];
    }
    if (fsum != f54 || Qsum != Q54) throw std::runtime_error("Q_(5,4) ker(w) failed");

    // 2. Check all 8 branches
    std::vector<int64_t> vZ;
    for (const auto& x : g1d.at("descent_direction_v_Z").arr) vZ.push_back(x.i64());
    if (vZ.size() != 4) throw std::runtime_error("vZ len");

    std::set<std::vector<int>> seen_b;
    int valid_cnt = 0;
    for (const auto& br : g1d.at("branches").arr) {
        int b1 = static_cast<int>(br.at("branch_bits")[0].i64());
        int b2 = static_cast<int>(br.at("branch_bits")[1].i64());
        int b3 = static_cast<int>(br.at("branch_bits")[2].i64());
        seen_b.insert({b1, b2, b3});

        KElem v1 = one;
        KElem v2 = (b2 == 0) ? one : (one - A.h[1]);
        KElem v0 = (b1 == 0) ? v2 : (-(A.h[1] * v1 + v2) * (A.h[0] - one).inv());
        KElem S0 = A.w[0];
        KElem S1 = A.w[1] * v0 + A.w[2] * v1 + A.w[3] * v2;
        KElem a3 = (b3 == 0) ? S0.scale_rat(half) : S0.scale_rat(QRat(2));
        KElem d3 = (b3 == 0) ? S1.scale_rat(half) : S1.scale_rat(QRat(2));
        KElem a4 = (b3 == 0) ? S0.scale_rat(half) : (-S0);
        KElem d4 = (b3 == 0) ? S1.scale_rat(half) : (-S1);

        std::vector<KElem> u0 = {one, z, z, z, a3, a4};
        std::vector<KElem> u1 = {z, v0, v1, v2, d3, d4};

        auto qu = [&](const KMat& Mp) {
            KElem q0 = z, q1 = z, q2 = z;
            for (int r = 0; r < d; ++r) {
                for (int c = 0; c < d; ++c) {
                    q0 = q0 + u0[r] * Mp[r][c] * u0[c];
                    q1 = q1 + u0[r] * Mp[r][c] * u1[c] + u1[r] * Mp[r][c] * u0[c];
                    q2 = q2 + u1[r] * Mp[r][c] * u1[c];
                }
            }
            return std::make_tuple(q0, q1, q2);
        };

        std::vector<std::tuple<KElem, KElem, KElem>> fp(d, {z, z, z});
        for (int nd = 1; nd <= 4; ++nd) {
            auto [q0, q1, q2] = qu(M_map.at({0, nd}));
            fp[nd] = {-q0, -q1, -q2};
        }
        fp[5] = {A.C_star, z, z};

        auto [q0_05, q1_05, q2_05] = qu(M_map.at({0, 5}));
        if ((-A.C_star - q0_05).is_zero()) throw std::runtime_error("t=0 root unexpected");

        // Polynomial GCD over K_4[t]
        auto pstrip = [](std::vector<KElem> p) {
            while (!p.empty() && p.back().is_zero()) p.pop_back();
            return p;
        };
        auto pmonic = [&](std::vector<KElem> p) {
            p = pstrip(std::move(p));
            if (p.empty()) return p;
            KElem inv_l = p.back().inv();
            for (auto& c : p) c = c * inv_l;
            return p;
        };
        auto pgcd = [&](std::vector<KElem> pa, std::vector<KElem> pb) {
            pa = pmonic(std::move(pa));
            pb = pmonic(std::move(pb));
            while (!pb.empty()) {
                while (pa.size() >= pb.size() && !pa.empty()) {
                    size_t sh = pa.size() - pb.size();
                    KElem ld = pa.back();
                    for (size_t k = 0; k < pb.size(); ++k) pa[sh + k] = pa[sh + k] - ld * pb[k];
                    pa = pstrip(std::move(pa));
                }
                pa = std::exchange(pb, pmonic(std::move(pa)));
            }
            return pa;
        };

        std::vector<KElem> gpol;
        for (const auto& pr : A.act_pairs) {
            if (pr.first == 0 && pr.second <= 4) continue;
            auto [q0, q1, q2] = qu(M_map.at(pr));
            auto [fi0, fi1, fi2] = fp[pr.first];
            auto [fj0, fj1, fj2] = fp[pr.second];
            gpol = pgcd(std::move(gpol), {fi0 - fj0 - q0, fi1 - fj1 - q1, fi2 - fj2 - q2});
        }
        int deg_g = static_cast<int>(gpol.size()) - 1;
        if (deg_g != static_cast<int>(br.at("gcd_degree").i64())) throw std::runtime_error("gcd deg");
        const auto& rts = br.at("roots").arr;
        if (static_cast<int>(rts.size()) != deg_g) throw std::runtime_error("rts len");
        if (deg_g == 0) continue;

        std::vector<KElem> tvals;
        for (const auto& rj : rts) tvals.push_back(KElem::from_json(kf, rj.at("t_val")));
        if (deg_g == 1) {
            if (!(tvals[0] + gpol[0]).is_zero()) throw std::runtime_error("deg 1 root");
        } else if (deg_g == 2) {
            if (tvals[0] == tvals[1] || -(tvals[0] + tvals[1]) != gpol[1] || (tvals[0] * tvals[1]) != gpol[0]) {
                throw std::runtime_error("deg 2 Vieta failed");
            }
        }

        for (size_t ri = 0; ri < rts.size(); ++ri) {
            KElem tv = tvals[ri];
            std::vector<KElem> us(d), fs(d);
            for (int k = 0; k < d; ++k) {
                us[k] = u0[k] + tv * u1[k];
                auto [f0, f1, f2] = fp[k];
                fs[k] = f0 + tv * f1 + tv * tv * f2;
            }
            std::string outc = rts[ri].at("outcome").sval;
            if (outc == "violates_cocoercivity") {
                int vip = static_cast<int>(rts[ri].at("violated_pair")[0].i64());
                int vjp = static_cast<int>(rts[ri].at("violated_pair")[1].i64());
                const KMat& Mp = M_map.at({vip, vjp});
                KElem uMu = z;
                for (int r = 0; r < d; ++r)
                    for (int c = 0; c < d; ++c) uMu = uMu + us[r] * Mp[r][c] * us[c];
                KElem sl = fs[vip] - fs[vjp] - uMu;
                if (sl != KElem::from_json(kf, rts[ri].at("violated_slack")) || sl.sign() >= 0) {
                    throw std::runtime_error("cocoercivity violation check failed");
                }
            } else if (outc == "valid_1d_adversary") {
                ++valid_cnt;
                for (const auto& [pr, Mp] : M_map) {
                    KElem uMu = z;
                    for (int r = 0; r < d; ++r)
                        for (int c = 0; c < d; ++c) uMu = uMu + us[r] * Mp[r][c] * us[c];
                    if ((fs[pr.first] - fs[pr.second] - uMu).sign() < 0) {
                        throw std::runtime_error("valid 1d adversary invalid");
                    }
                }
                KElem dd = z;
                for (int m = 0; m < 4; ++m) {
                    KElem gm = z;
                    for (size_t k = 0; k < A.act_pairs.size(); ++k) {
                        KMat dMp = make_pep_dM(kf, 4, m, A.act_pairs[k].first, A.act_pairs[k].second);
                        KElem du = z;
                        for (int r = 0; r < d; ++r)
                            for (int c = 0; c < d; ++c) du = du + us[r] * dMp[r][c] * us[c];
                        gm = gm - A.lams[k] * du;
                    }
                    dd = dd + gm.scale_rat(QRat(vZ[m]));
                }
                if (dd != KElem::from_json(kf, rts[ri].at("directional_deriv_vZ")) || dd.sign() >= 0) {
                    throw std::runtime_error("1D directional derivative >= 0");
                }
            } else {
                throw std::runtime_error("unknown 1d outcome");
            }
        }
    }
    if (seen_b.size() != 8 || valid_cnt != 3) throw std::runtime_error("branch count mismatch");

    // 3. Midpoint barrier
    const JVal& mb = root.at("midpoint_nonconvex_barrier");
    KElem w_mid = one;
    for (int m = 0; m < 4; ++m) {
        KElem hm = (A.h[m] + B.h[m]).scale_rat(half);
        if (hm != KElem::from_json(kf, mb.at("h_mid")[m])) throw std::runtime_error("h_mid mismatch");
        w_mid = w_mid * (hm - one);
    }
    KElem r_mid = (w_mid * w_mid).scale_rat(half);
    QRat q_low = jrat(mb.at("rational_lower_bound"));
    if (r_mid != KElem::from_json(kf, mb.at("exact_rate_K4"))) throw std::runtime_error("r_mid mismatch");
    if ((r_mid - KElem::rat(kf, q_low)).sign() <= 0 || (KElem::rat(kf, q_low) - A.C_star).sign() <= 0) {
        throw std::runtime_error("midpoint barrier failed");
    }
}

struct Box8 {
    int64_t lo[4];
    int64_t hi[4];
};

void check_kd_partition(const std::vector<Box8>& boxes, const std::vector<size_t>& idxs,
                        const Box8& bnd) {
    if (idxs.empty()) throw std::runtime_error("Gap detected in dyadic cover!");
    if (idxs.size() == 1) {
        const Box8& b = boxes[idxs[0]];
        for (int m = 0; m < 4; ++m) {
            if (b.lo[m] != bnd.lo[m] || b.hi[m] != bnd.hi[m]) {
                throw std::runtime_error("Leaf mismatch with partition cell (gap/overlap)!");
            }
        }
        return;
    }
    for (int m = 0; m < 4; ++m) {
        if ((bnd.hi[m] - bnd.lo[m]) % 2 != 0) continue;
        int64_t mid = (bnd.lo[m] + bnd.hi[m]) / 2;
        std::vector<size_t> left, right;
        bool clean = true;
        for (size_t id : idxs) {
            if (boxes[id].hi[m] <= mid) left.push_back(id);
            else if (boxes[id].lo[m] >= mid) right.push_back(id);
            else {
                clean = false;
                break;
            }
        }
        if (clean && !left.empty() && !right.empty()) {
            Box8 b1 = bnd, b2 = bnd;
            b1.hi[m] = mid;
            b2.lo[m] = mid;
            check_kd_partition(boxes, left, b1);
            check_kd_partition(boxes, right, b2);
            return;
        }
    }
    throw std::runtime_error("Boxes do not form an exact dyadic partition!");
}

void verify_cover_all(const JVal& root, std::map<std::string, SchedCert>& grams) {
    if (root.at("schema").sval != "x55-obsf-n4-compact-cover-v1") throw std::runtime_error("Bad cover schema");
    SchedCert& A = grams.at("N4_A");
    KField* kf = &A.kf;
    int64_t sc_d = root.at("coord_scale_denom").i64();
    QRat q_star = jrat(root.at("threshold_q_star"));
    if ((KElem::rat(kf, q_star) - A.C_star).sign() <= 0) throw std::runtime_error("q_star <= C_4*");

    std::vector<QRat> mu_bank;
    for (const auto& mj : root.at("mu_bank").arr) {
        QRat m = jrat(mj);
        if (m.sign() <= 0 || m > QRat(1)) throw std::runtime_error("bad mu");
        mu_bank.push_back(m);
    }
    std::vector<std::pair<QRat, QRat>> ab_bank;
    for (const auto& abj : root.at("ab_huber_bank").arr) {
        QRat af = jrat(abj[0]), bf = jrat(abj[1]);
        if (af.sign() <= 0 || bf.sign() <= 0) throw std::runtime_error("bad ab");
        ab_bank.push_back({af, bf});
    }

    Box8 root_b;
    ZInt exp_vol(1);
    for (int m = 0; m < 4; ++m) {
        root_b.lo[m] = root.at("root_box")[m][0].i64() * sc_d;
        root_b.hi[m] = root.at("root_box")[m][1].i64() * sc_d;
        if (root_b.lo[m] != 0 || root_b.hi[m] != 4096 * sc_d) throw std::runtime_error("bad root_box");
        exp_vol = exp_vol * ZInt(root_b.hi[m] - root_b.lo[m]);
    }

    const auto& cert_arr = root.at("certified_leaves").arr;
    const auto& core_arr = root.at("inner_basin_leaves").arr;
    std::vector<Box8> all_b;
    all_b.reserve(cert_arr.size() + core_arr.size());
    ZInt sum_vol(0);

    auto add_b = [&](const JVal& lf) {
        Box8 b;
        ZInt v(1);
        for (int m = 0; m < 4; ++m) {
            b.lo[m] = lf.at("lo8")[m].i64();
            b.hi[m] = lf.at("hi8")[m].i64();
            if (b.lo[m] < root_b.lo[m] || b.lo[m] >= b.hi[m] || b.hi[m] > root_b.hi[m]) {
                throw std::runtime_error("invalid box bounds");
            }
            v = v * ZInt(b.hi[m] - b.lo[m]);
        }
        sum_vol = sum_vol + v;
        all_b.push_back(b);
    };
    for (const auto& lf : cert_arr) add_b(lf);
    for (const auto& lf : core_arr) add_b(lf);

    if (sum_vol != exp_vol) throw std::runtime_error("Exact ZInt hypervolume mismatch!");
    std::vector<size_t> idxs(all_b.size());
    for (size_t i = 0; i < idxs.size(); ++i) idxs[i] = i;
    check_kd_partition(all_b, idxs, root_b);

    // Check all 5,679 rational witnesses
    QRat inv_sc(ZInt(1), ZInt(sc_d));
    QRat half(ZInt(1), ZInt(2));
    QRat S_cap = ((QRat(1) / (q_star * QRat(2))) - QRat(1)) * half;

    for (const auto& lf : cert_arr) {
        QRat lo[4], hi[4];
        for (int m = 0; m < 4; ++m) {
            lo[m] = QRat(lf.at("lo8")[m].ival, ZInt(sc_d));
            hi[m] = QRat(lf.at("hi8")[m].ival, ZInt(sc_d));
        }
        const JVal& w = lf.at("w");
        const std::string& tp = w.at("type").sval;
        if (tp == "sym_huber") {
            if (hi[0] + hi[1] + hi[2] + hi[3] > S_cap) throw std::runtime_error("sym_huber fail");
        } else if (tp == "asym_huber") {
            int m = static_cast<int>(w.at("m").i64());
            if (lo[m] <= QRat(1)) throw std::runtime_error("asym lo<=1");
            QRat spre(0), spost(0);
            for (int k = 0; k < m; ++k) spre = spre + hi[k];
            for (int k = m + 1; k < 4; ++k) spost = spost + hi[k];
            QRat dm = lo[m] - QRat(1);
            QRat rhs = q_star * QRat(2) * (QRat(1) + spre) * (QRat(1) + spre) * (QRat(1) + spost * QRat(2));
            if (dm * dm < rhs) throw std::runtime_error("asym_huber fail");
        } else if (tp == "quad") {
            const QRat& mu = mu_bank.at(static_cast<size_t>(w.at("mu_idx").i64()));
            QRat inv_m = mu.inv();
            QRat vq = mu * half;
            for (int m = 0; m < 4; ++m) {
                if (lo[m] <= inv_m && inv_m <= hi[m]) throw std::runtime_error("quad straddle");
                QRat d1 = (QRat(1) - mu * lo[m]).abs_val();
                QRat d2 = (QRat(1) - mu * hi[m]).abs_val();
                QRat dm = (d1 < d2) ? d1 : d2;
                vq = vq * dm * dm;
            }
            if (vq < q_star) throw std::runtime_error("quad fail");
        } else if (tp == "ab_huber") {
            auto [af, bf] = ab_bank.at(static_cast<size_t>(w.at("ab_idx").i64()));
            QRat nbf = -bf;
            QRat xl(1), xh(1);
            for (int m = 0; m < 4; ++m) {
                std::vector<QRat> cs = {xl, xh};
                if (xl <= nbf && nbf <= xh) cs.push_back(nbf);
                if (xl <= af && af <= xh) cs.push_back(af);
                bool first = true;
                QRat nxl, nxh;
                for (const auto& u : cs) {
                    QRat gu = (u <= nbf) ? nbf : ((u >= af) ? af : u);
                    QRat v1 = u - lo[m] * gu;
                    QRat v2 = u - hi[m] * gu;
                    if (first) {
                        nxl = (v1 < v2) ? v1 : v2;
                        nxh = (v1 > v2) ? v1 : v2;
                        first = false;
                    } else {
                        if (v1 < nxl) nxl = v1;
                        if (v2 < nxl) nxl = v2;
                        if (v1 > nxh) nxh = v1;
                        if (v2 > nxh) nxh = v2;
                    }
                }
                xl = nxl;
                xh = nxh;
            }
            QRat xw = (xl.sign() > 0) ? xl : ((xh.sign() < 0) ? xh : QRat(0));
            QRat fval = (xw <= nbf) ? (nbf * xw - bf * bf * half)
                                    : ((xw >= af) ? (af * xw - af * af * half) : (xw * xw * half));
            if (fval < q_star) throw std::runtime_error("ab_huber fail");
        } else {
            throw std::runtime_error("unknown cover witness");
        }
    }
}

std::string slurp(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) throw std::runtime_error("Cannot open file: " + path);
    std::ostringstream oss;
    oss << ifs.rdbuf();
    return oss.str();
}

}  // namespace x55

int main(int argc, char** argv) {
    using namespace x55;
    try {
        std::string cert_dir = "certificates";
        if (argc >= 2) cert_dir = argv[1];

        std::cout << "[V2-C++20] Parsing certificate JSONs with strict exact-integer lexer...\n";
        JVal j_gram = ExactIntJsonParser(slurp(cert_dir + "/obsf_exact_gram_certificates.json")).parse_all();
        JVal j_cone = ExactIntJsonParser(slurp(cert_dir + "/obsf_local_cone_collars.json")).parse_all();
        JVal j_gap  = ExactIntJsonParser(slurp(cert_dir + "/obsf_n4_1d_gap_and_barrier.json")).parse_all();
        JVal j_cov  = ExactIntJsonParser(slurp(cert_dir + "/obsf_n4_compact_cover.json")).parse_all();
        std::cout << "  [PASS] All 4 JSON bundles parsed (100% exact integers).\n";

        std::cout << "[V2-C++20] Verifying Sturm isolation & exact rank-1 PEP Gram certificates (N=1..5)...\n";
        std::map<std::string, SchedCert> grams;
        verify_gram_all(j_gram, grams);
        std::cout << "  [PASS] All 6 schedules verified (N=1,2,3 controls + N=4A,4B,5).\n";

        std::cout << "[V2-C++20] Verifying all 32 local l_inf-cone collars over exact K_N...\n";
        verify_cones_all(j_cone, grams);
        std::cout << "  [PASS] All 32 local cones verified (rho_3=1/256, rho_4A=rho_4B=rho_5=1/512).\n";

        std::cout << "[V2-C++20] Verifying 8-branch 1D-vs-2D dimensional gap & midpoint barrier...\n";
        verify_gap_and_barrier(j_gap, grams);
        std::cout << "  [PASS] Exact 8-branch K_4 classification & midpoint barrier verified.\n";

        std::cout << "[V2-C++20] Verifying exact ZInt 32768^4 volume, k-d partition & 5,679 rational leaves...\n";
        verify_cover_all(j_cov, grams);
        std::cout << "  [PASS] Complete [0, 4096]^4 k-d partition & all 5,679 rational witnesses verified.\n";

        std::cout << "[V2-C++20] Running C++20 negative tamper rejection suite...\n";
        int tamp_ok = 0;
        auto expect_throw = [&](const char* label, auto&& fn) {
            bool caught = false;
            try { fn(); } catch (const std::exception&) { caught = true; }
            if (!caught) throw std::runtime_error(std::string("TAMPER NOT CAUGHT: ") + label);
            ++tamp_ok;
        };
        expect_throw("radix-token", [&]() { ExactIntJsonParser("{\"a\": 3.14}").parse_all(); });
        expect_throw("exp-token", [&]() { ExactIntJsonParser("{\"a\": 2e5}").parse_all(); });
        expect_throw("bad-lambda", [&]() {
            JVal bad = j_gram;
            bad.obj["schedules"].obj["N4_A"].obj["multipliers_lambda"].arr[0].arr[0].arr[0].ival =
                bad.obj["schedules"].obj["N4_A"].obj["multipliers_lambda"].arr[0].arr[0].arr[0].ival + ZInt(1);
            std::map<std::string, SchedCert> g2;
            verify_gram_all(bad, g2);
        });
        expect_throw("bad-C4", [&]() {
            JVal bad = j_gram;
            bad.obj["schedules"].obj["N4_B"].obj["rate_C_star"].arr[0].arr[0].ival =
                bad.obj["schedules"].obj["N4_B"].obj["rate_C_star"].arr[0].arr[0].ival - ZInt(1);
            std::map<std::string, SchedCert> g2;
            verify_gram_all(bad, g2);
        });
        expect_throw("bad-collar-rho", [&]() {
            JVal bad = j_cone;
            bad.obj["collars"].obj["N4_A"].obj["collar_radius"].arr[1].ival = ZInt(4);
            verify_cones_all(bad, grams);
        });
        expect_throw("bad-delta-row0", [&]() {
            JVal bad = j_cone;
            bad.obj["collars"].obj["N5"].obj["cones"].arr[0].obj["Delta_num"].arr[0].arr[0].arr[0].ival = ZInt(1);
            verify_cones_all(bad, grams);
        });
        expect_throw("bad-1d-deriv", [&]() {
            JVal bad = j_gap;
            auto& dv = bad.obj["1d_dimensional_gap"].obj["branches"].arr[0].obj["roots"].arr[0].obj["directional_deriv_vZ"];
            for (auto& p : dv.arr) p.arr[0].ival = -p.arr[0].ival;
            verify_gap_and_barrier(bad, grams);
        });
        expect_throw("bad-midpoint", [&]() {
            JVal bad = j_gap;
            bad.obj["midpoint_nonconvex_barrier"].obj["rational_lower_bound"].arr[0].ival = ZInt(4000);
            verify_gap_and_barrier(bad, grams);
        });
        expect_throw("dropped-leaf", [&]() {
            JVal bad = j_cov;
            bad.obj["certified_leaves"].arr.pop_back();
            verify_cover_all(bad, grams);
        });
        expect_throw("wrong-leaf-witness", [&]() {
            JVal bad = j_cov;
            bad.obj["certified_leaves"].arr.back().obj["w"].obj["type"].sval = "sym_huber";
            verify_cover_all(bad, grams);
        });
        expect_throw("bad-D0-0", [&]() {
            JVal bad = j_cone;
            bad.obj["collars"].obj["N4_A"].obj["cones"].arr[0].obj["D0"].arr[0].arr[0].arr[0].ival = ZInt(2);
            verify_cones_all(bad, grams);
        });
        std::cout << "  [PASS] All " << tamp_ok << "/11 C++20 tamper tests caught and rejected.\n";

        std::cout << "\n[V2-C++20] ALL VERIFICATION CHECKS PASSED (100% EXACT RATIONAL / ALGEBRAIC ARITHMETIC).\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "[V2-C++20] VERIFICATION FAILED: " << ex.what() << "\n";
        return 1;
    }
}
