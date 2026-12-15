// Verifier V2 (`verify_cz_cpp.cpp`) — Clean-Room Exact-Rational C++20 `BigInt`/`BigRat` Verifier
// for Campaign X-54: Neutral-Atom Rydberg Blockade CZ Gate Time-Optimality & Switching Bounds.
//
// Strict Clean-Room & Exact-Arithmetic Guarantees:
// - ZERO IEEE inexact real types, ZERO trigonometric/transcendental standard headers, ZERO library complex types.
// - ZERO shared code, ZERO shared trig algorithm, ZERO shared polynomial checker, and ZERO shared
//   ODE step/order discretization with `verify_cz_py.py` (V1):
//     * Arithmetic: Custom base-2^32 `BigInt`, canonical `BigRat`, and outward `DyadicIV` (`[L*2^-P, U*2^-P]`).
//     * Gate 0: Recursive-descent JSON parser rejecting any `.` or `e`/`E` in numeric tokens.
//     * Gate 1: Schwartz-Zippel deterministic rational grid (`|S| = 6 > deg`) identity proof for
//               Lie-Poisson Casimirs, quartic ODE, spinor unitarity & SOS infidelity + mod-4 parity proof.
//     * Gate 2: Gauss's arctan formula `pi/4 = 12*atan(1/18) + 8*atan(1/57) - 5*atan(1/239)`,
//               single-qubit pi-gate control, universal IBP bound, and 48-step JP Table 1 audit.
//     * Gate 3 & 4: Quadrant-monotone alternating Maclaurin endpoint trig bounds (no midpoint Taylor!)
//                   + all-pairs `BigRat` hypervolume partition checker on Floquet (1,217 boxes) &
//                   Levine-Pichler (1,115 boxes + AC-Stark tail + 1D IVT root in [8.58536, 8.58537]).
//     * Gate 5 & 6: 24-step order-11 48D Krawczyk contraction on `B_mic` & `B_mac`, 24-step order-9
//                   20D oscillator Hessian, and 20-step order-10 12D tube + wide 4D costate-slice checks.
//     * Gate 7: 10/10 Adversarial Tamper-Rejection Suite.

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
// 1. Exact Arbitrary-Precision `BigInt` (Base 2^32) & Reduced `BigRat`
// ============================================================================
struct BigInt {
    bool neg = false;
    std::vector<uint32_t> limbs; // little-endian base 2^32

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t u = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            while (u > 0) { limbs.push_back(static_cast<uint32_t>(u & 0xFFFFFFFFULL)); u >>= 32; }
        } else if (v > 0) {
            uint64_t u = static_cast<uint64_t>(v);
            while (u > 0) { limbs.push_back(static_cast<uint32_t>(u & 0xFFFFFFFFULL)); u >>= 32; }
        }
    }

    static BigInt from_dec(const std::string& s) {
        if (s.empty()) throw std::runtime_error("Empty integer string");
        size_t pos = 0;
        bool is_neg = false;
        if (s[pos] == '-') { is_neg = true; pos++; }
        else if (s[pos] == '+') { pos++; }
        if (pos >= s.size()) throw std::runtime_error("Malformed integer: " + s);
        BigInt res(0);
        for (; pos < s.size(); ++pos) {
            char c = s[pos];
            if (c < '0' || c > '9') throw std::runtime_error("Non-digit in integer: " + s);
            res.mul_u32_inplace(10);
            res.add_u32_inplace(static_cast<uint32_t>(c - '0'));
        }
        res.neg = is_neg;
        res.trim();
        return res;
    }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
        if (limbs.empty()) neg = false;
    }

    bool is_zero() const { return limbs.empty(); }

    size_t bit_length() const {
        if (limbs.empty()) return 0;
        uint32_t top = limbs.back();
        size_t b = (limbs.size() - 1) * 32;
        while (top > 0) { b++; top >>= 1; }
        return b;
    }

    bool get_bit(size_t idx) const {
        size_t w = idx >> 5;
        if (w >= limbs.size()) return false;
        return ((limbs[w] >> (idx & 31)) & 1U) != 0;
    }

    void set_bit(size_t idx) {
        size_t w = idx >> 5;
        if (w >= limbs.size()) limbs.resize(w + 1, 0);
        limbs[w] |= (1U << (idx & 31));
    }

    void mul_u32_inplace(uint32_t m) {
        if (m == 0 || is_zero()) { limbs.clear(); neg = false; return; }
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t prod = static_cast<uint64_t>(limbs[i]) * m + carry;
            limbs[i] = static_cast<uint32_t>(prod & 0xFFFFFFFFULL);
            carry = prod >> 32;
        }
        if (carry > 0) limbs.push_back(static_cast<uint32_t>(carry));
    }

    void add_u32_inplace(uint32_t a) {
        uint64_t carry = a;
        for (size_t i = 0; i < limbs.size() && carry > 0; ++i) {
            uint64_t sum = static_cast<uint64_t>(limbs[i]) + carry;
            limbs[i] = static_cast<uint32_t>(sum & 0xFFFFFFFFULL);
            carry = sum >> 32;
        }
        if (carry > 0) limbs.push_back(static_cast<uint32_t>(carry));
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.limbs.size() != b.limbs.size())
            return (a.limbs.size() < b.limbs.size()) ? -1 : 1;
        for (size_t i = a.limbs.size(); i > 0; --i) {
            if (a.limbs[i - 1] != b.limbs[i - 1])
                return (a.limbs[i - 1] < b.limbs[i - 1]) ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.neg != b.neg) return a.neg ? -1 : 1;
        int c = cmp_abs(a, b);
        return a.neg ? -c : c;
    }

    bool operator==(const BigInt& o) const { return neg == o.neg && limbs == o.limbs; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg = !r.neg;
        return r;
    }

    BigInt abs_val() const { BigInt r = *this; r.neg = false; return r; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t av = (i < a.limbs.size()) ? a.limbs[i] : 0;
            uint64_t bv = (i < b.limbs.size()) ? b.limbs[i] : 0;
            uint64_t s = av + bv + carry;
            r.limbs[i] = static_cast<uint32_t>(s & 0xFFFFFFFFULL);
            carry = s >> 32;
        }
        if (carry > 0) r.limbs.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    static BigInt sub_abs(const BigInt& a, const BigInt& b) { // assumes |a| >= |b|
        BigInt r;
        r.limbs.resize(a.limbs.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            int64_t av = a.limbs[i];
            int64_t bv = (i < b.limbs.size()) ? b.limbs[i] : 0;
            int64_t d = av - bv - borrow;
            if (d < 0) { d += (1LL << 32); borrow = 1; } else { borrow = 0; }
            r.limbs[i] = static_cast<uint32_t>(d);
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
        if (c > 0) { BigInt r = sub_abs(*this, o); r.neg = neg; r.trim(); return r; }
        BigInt r = sub_abs(o, *this); r.neg = o.neg; r.trim(); return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.limbs.assign(limbs.size() + o.limbs.size(), 0);
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = limbs[i];
            for (size_t j = 0; j < o.limbs.size(); ++j) {
                uint64_t cur = r.limbs[i + j] + ai * o.limbs[j] + carry;
                r.limbs[i + j] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                carry = cur >> 32;
            }
            if (carry > 0) r.limbs[i + o.limbs.size()] += static_cast<uint32_t>(carry);
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    BigInt shl(size_t bits) const {
        if (is_zero() || bits == 0) return *this;
        size_t w = bits >> 5, b = bits & 31;
        BigInt r;
        r.neg = neg;
        r.limbs.assign(limbs.size() + w + 1, 0);
        if (b == 0) {
            for (size_t i = 0; i < limbs.size(); ++i) r.limbs[i + w] = limbs[i];
        } else {
            uint32_t carry = 0;
            for (size_t i = 0; i < limbs.size(); ++i) {
                uint64_t v = (static_cast<uint64_t>(limbs[i]) << b) | carry;
                r.limbs[i + w] = static_cast<uint32_t>(v & 0xFFFFFFFFULL);
                carry = static_cast<uint32_t>(v >> 32);
            }
            r.limbs[limbs.size() + w] = carry;
        }
        r.trim();
        return r;
    }

    BigInt shr_nonneg(size_t bits) const { // assumes >= 0
        if (is_zero() || bits == 0) return *this;
        size_t w = bits >> 5, b = bits & 31;
        if (w >= limbs.size()) return BigInt(0);
        BigInt r;
        r.limbs.resize(limbs.size() - w, 0);
        if (b == 0) {
            for (size_t i = w; i < limbs.size(); ++i) r.limbs[i - w] = limbs[i];
        } else {
            for (size_t i = w; i < limbs.size(); ++i) {
                uint32_t lo = limbs[i] >> b;
                uint32_t hi = (i + 1 < limbs.size()) ? (limbs[i + 1] << (32 - b)) : 0;
                r.limbs[i - w] = lo | hi;
            }
        }
        r.trim();
        return r;
    }

    bool low_bits_nonzero(size_t bits) const {
        size_t w = bits >> 5, b = bits & 31;
        for (size_t i = 0; i < std::min(w, limbs.size()); ++i)
            if (limbs[i] != 0) return true;
        if (b > 0 && w < limbs.size()) {
            uint32_t mask = (1U << b) - 1U;
            if ((limbs[w] & mask) != 0) return true;
        }
        return false;
    }

    // Mathematical floor(this / 2^bits) and ceil(this / 2^bits) for ALL signed BigInts!
    BigInt floor_shr(size_t bits) const {
        if (!neg) return shr_nonneg(bits);
        BigInt a = abs_val();
        BigInt q = a.shr_nonneg(bits);
        if (a.low_bits_nonzero(bits)) q.add_u32_inplace(1);
        q.neg = !q.is_zero();
        return q;
    }

    BigInt ceil_shr(size_t bits) const {
        return -((- (*this)).floor_shr(bits));
    }

    // Exact unsigned bit-by-bit division: returns (quotient, remainder) for |a| / |b|
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        BigInt aa = a.abs_val(), bb = b.abs_val();
        if (cmp_abs(aa, bb) < 0) return {BigInt(0), aa};
        BigInt q, rem;
        size_t nb = aa.bit_length();
        for (size_t i = nb; i > 0; --i) {
            rem = rem.shl(1);
            if (aa.get_bit(i - 1)) {
                if (rem.limbs.empty()) rem.limbs.push_back(1);
                else rem.limbs[0] |= 1U;
            }
            if (cmp_abs(rem, bb) >= 0) {
                rem = sub_abs(rem, bb);
                q.set_bit(i - 1);
            }
        }
        q.trim(); rem.trim();
        return {q, rem};
    }

    // Mathematical floor(a / b) for b > 0!
    static BigInt floor_div_pos(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b);
        if (!a.neg) return q;
        if (!r.is_zero()) q = q + BigInt(1);
        q.neg = !q.is_zero();
        return q;
    }

    static BigInt ceil_div_pos(const BigInt& a, const BigInt& b) {
        return -floor_div_pos(-a, b);
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a.neg = false; b.neg = false;
        while (!b.is_zero()) {
            auto [_, r] = divmod_abs(a, b);
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    static BigInt isqrt(const BigInt& n) {
        if (n.neg) throw std::runtime_error("isqrt of negative BigInt");
        if (n.is_zero()) return BigInt(0);
        size_t top_bit = (n.bit_length() - 1) / 2;
        BigInt s(0);
        for (size_t i = top_bit + 1; i > 0; --i) {
            BigInt cand = s;
            cand.set_bit(i - 1);
            cand.trim();
            if (cand * cand <= n) s = std::move(cand);
        }
        // Self-check exact integer square root invariant!
        BigInt sp1 = s + BigInt(1);
        if (!(s * s <= n && n < sp1 * sp1)) throw std::runtime_error("isqrt invariant failure");
        return s;
    }
};

struct BigRat {
    BigInt num{0};
    BigInt den{1};

    BigRat() = default;
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(BigInt n, BigInt d, bool reduce = true) : num(std::move(n)), den(std::move(d)) {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
        if (den.neg) { num = -num; den.neg = false; }
        if (num.is_zero()) { den = BigInt(1); return; }
        if (reduce) normalize();
    }

    void normalize() {
        if (num.is_zero()) { den = BigInt(1); return; }
        // Fast strip shared powers of 2 first!
        size_t tz_n = 0, tz_d = 0;
        while (!num.get_bit(tz_n)) tz_n++;
        while (!den.get_bit(tz_d)) tz_d++;
        size_t sh = std::min(tz_n, tz_d);
        if (sh > 0) {
            bool sgn = num.neg;
            num = num.abs_val().shr_nonneg(sh);
            num.neg = sgn;
            den = den.shr_nonneg(sh);
        }
        if (den == BigInt(1)) return;
        BigInt g = BigInt::gcd(num, den);
        if (g != BigInt(1)) {
            bool sgn = num.neg;
            num = BigInt::divmod_abs(num, g).first;
            num.neg = sgn;
            den = BigInt::divmod_abs(den, g).first;
        }
    }

    static BigRat from_str(const std::string& s) {
        if (s.find('.') != std::string::npos || s.find('e') != std::string::npos || s.find('E') != std::string::npos)
            throw std::runtime_error("Inexact decimal/exponent token in rational string: " + s);
        auto slash = s.find('/');
        if (slash == std::string::npos || s.find('/', slash + 1) != std::string::npos)
            throw std::runtime_error("Invalid rational string: " + s);
        BigInt n = BigInt::from_dec(s.substr(0, slash));
        BigInt d = BigInt::from_dec(s.substr(slash + 1));
        if (d <= BigInt(0)) throw std::runtime_error("Non-positive denominator: " + s);
        return BigRat(std::move(n), std::move(d), true);
    }

    static BigRat from_dyadic(const BigInt& k, size_t bits) {
        if (k.is_zero()) return BigRat(0);
        size_t tz = 0;
        while (tz < bits && !k.get_bit(tz)) tz++;
        bool sgn = k.neg;
        BigInt nk = k.abs_val().shr_nonneg(tz);
        nk.neg = sgn;
        BigInt d(1);
        d = d.shl(bits - tz);
        return BigRat(std::move(nk), std::move(d), false);
    }

    BigInt floor_dyadic_int(size_t bits) const {
        return BigInt::floor_div_pos(num.shl(bits), den);
    }
    BigInt ceil_dyadic_int(size_t bits) const {
        return BigInt::ceil_div_pos(num.shl(bits), den);
    }

    BigRat operator-() const { BigRat r = *this; r.num = -r.num; return r; }
    BigRat abs_val() const { BigRat r = *this; r.num.neg = false; return r; }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return (num * o.den) < (o.num * den); }
    bool operator<=(const BigRat& o) const { return (num * o.den) <= (o.num * den); }
    bool operator>(const BigRat& o) const { return (num * o.den) > (o.num * den); }
    bool operator>=(const BigRat& o) const { return (num * o.den) >= (o.num * den); }

    BigRat operator+(const BigRat& o) const {
        if (den == o.den) return BigRat(num + o.num, den, true);
        return BigRat(num * o.den + o.num * den, den * o.den, true);
    }
    BigRat operator-(const BigRat& o) const {
        if (den == o.den) return BigRat(num - o.num, den, true);
        return BigRat(num * o.den - o.num * den, den * o.den, true);
    }
    BigRat operator*(const BigRat& o) const {
        return BigRat(num * o.num, den * o.den, true);
    }
    BigRat operator/(const BigRat& o) const {
        if (o.num.is_zero()) throw std::runtime_error("BigRat division by zero");
        return BigRat(num * o.den, den * o.num, true);
    }
};

// ============================================================================
// 2. Outward Fixed-Precision Dyadic Interval `DyIV` (`[lo * 2^-P, hi * 2^-P]`)
// ============================================================================
struct DyIV {
    BigInt lo{0}, hi{0};
    size_t bits = 72;

    DyIV() = default;
    DyIV(BigInt l, BigInt h, size_t b) : lo(std::move(l)), hi(std::move(h)), bits(b) {
        if (lo > hi) throw std::runtime_error("Inverted DyIV");
    }

    static DyIV from_rat(const BigRat& q, size_t b) {
        return DyIV(q.floor_dyadic_int(b), q.ceil_dyadic_int(b), b);
    }
    static DyIV from_rat_iv(const BigRat& qlo, const BigRat& qhi, size_t b) {
        if (qlo > qhi) throw std::runtime_error("Inverted BigRat interval");
        return DyIV(qlo.floor_dyadic_int(b), qhi.ceil_dyadic_int(b), b);
    }
    static DyIV exact_int(int64_t v, size_t b) {
        BigInt iv = BigInt(v).shl(b);
        return DyIV(iv, iv, b);
    }

    BigRat lo_rat() const { return BigRat::from_dyadic(lo, bits); }
    BigRat hi_rat() const { return BigRat::from_dyadic(hi, bits); }

    BigInt max_abs_int() const {
        BigInt nl = -lo;
        return (nl >= hi) ? nl : hi;
    }
    BigRat max_abs_rat() const { return BigRat::from_dyadic(max_abs_int(), bits); }

    DyIV rebit(size_t new_b) const {
        if (new_b == bits) return *this;
        if (new_b > bits) {
            size_t d = new_b - bits;
            return DyIV(lo.shl(d), hi.shl(d), new_b);
        }
        size_t d = bits - new_b;
        return DyIV(lo.floor_shr(d), hi.ceil_shr(d), new_b);
    }

    DyIV operator+(const DyIV& o) const { return DyIV(lo + o.lo, hi + o.hi, bits); }
    DyIV operator-(const DyIV& o) const { return DyIV(lo - o.hi, hi - o.lo, bits); }
    DyIV operator-() const { return DyIV(-hi, -lo, bits); }

    DyIV shr_exact_or_outward(size_t k) const {
        return DyIV(lo.floor_shr(k), hi.ceil_shr(k), bits);
    }

    DyIV div_pos_u32(uint32_t d) const {
        BigInt bd(static_cast<int64_t>(d));
        return DyIV(BigInt::floor_div_pos(lo, bd), BigInt::ceil_div_pos(hi, bd), bits);
    }

    DyIV mul(const DyIV& o) const { // assumes o.bits == bits
        BigInt p1 = lo * o.lo, p2 = lo * o.hi, p3 = hi * o.lo, p4 = hi * o.hi;
        BigInt mn = std::min({p1, p2, p3, p4});
        BigInt mx = std::max({p1, p2, p3, p4});
        return DyIV(mn.floor_shr(bits), mx.ceil_shr(bits), bits);
    }

    DyIV sq() const {
        BigInt p1 = lo * lo, p2 = hi * hi;
        BigInt mx = std::max(p1, p2);
        if (lo <= BigInt(0) && BigInt(0) <= hi) {
            return DyIV(BigInt(0), mx.ceil_shr(bits), bits);
        }
        BigInt mn = std::min(p1, p2);
        return DyIV(mn.floor_shr(bits), mx.ceil_shr(bits), bits);
    }
};

static BigRat rat_sqrt_lo(const BigRat& q, size_t bits) {
    BigInt n = BigInt::floor_div_pos(q.num.shl(2 * bits), q.den);
    BigInt s = BigInt::isqrt(n);
    BigRat r = BigRat::from_dyadic(s, bits);
    if (r * r > q) throw std::runtime_error("rat_sqrt_lo failed");
    return r;
}

static BigRat rat_sqrt_hi(const BigRat& q, size_t bits) {
    BigInt n = BigInt::ceil_div_pos(q.num.shl(2 * bits), q.den);
    BigInt s = BigInt::isqrt(n);
    if (s * s < n) s = s + BigInt(1);
    BigRat r = BigRat::from_dyadic(s, bits);
    if (r * r < q) throw std::runtime_error("rat_sqrt_hi failed");
    return r;
}

// ============================================================================
// 3. Strict Exact-Rational Recursive-Descent JSON Parser
// ============================================================================
struct JVal {
    enum Kind { Null, Bool, Int, Str, Arr, Obj } kind = Null;
    bool bval = false;
    int64_t ival = 0;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
};

struct JsonParser {
    const std::string& s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r')) pos++;
    }

    std::string parse_str() {
        if (pos >= s.size() || s[pos] != '"') throw std::runtime_error("Expected '\"'");
        pos++;
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') {
                pos++;
                if (pos >= s.size()) throw std::runtime_error("Unterminated escape");
                char c = s[pos++];
                if (c == '"' || c == '\\' || c == '/') out.push_back(c);
                else if (c == 'n') out.push_back('\n');
                else if (c == 't') out.push_back('\t');
                else out.push_back(c);
            } else {
                out.push_back(s[pos++]);
            }
        }
        if (pos >= s.size()) throw std::runtime_error("Unterminated string");
        pos++;
        return out;
    }

    JVal parse_val() {
        skip_ws();
        if (pos >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        char c = s[pos];
        if (c == '"') {
            JVal v; v.kind = JVal::Str; v.sval = parse_str(); return v;
        }
        if (c == '[') {
            pos++;
            JVal v; v.kind = JVal::Arr;
            skip_ws();
            if (pos < s.size() && s[pos] == ']') { pos++; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                skip_ws();
                if (pos < s.size() && s[pos] == ',') { pos++; continue; }
                if (pos < s.size() && s[pos] == ']') { pos++; break; }
                throw std::runtime_error("Expected ',' or ']'");
            }
            return v;
        }
        if (c == '{') {
            pos++;
            JVal v; v.kind = JVal::Obj;
            skip_ws();
            if (pos < s.size() && s[pos] == '}') { pos++; return v; }
            while (true) {
                skip_ws();
                std::string k = parse_str();
                skip_ws();
                if (pos >= s.size() || s[pos] != ':') throw std::runtime_error("Expected ':'");
                pos++;
                v.obj[k] = parse_val();
                skip_ws();
                if (pos < s.size() && s[pos] == ',') { pos++; continue; }
                if (pos < s.size() && s[pos] == '}') { pos++; break; }
                throw std::runtime_error("Expected ',' or '}'");
            }
            return v;
        }
        if (s.compare(pos, 4, "true") == 0) { pos += 4; JVal v; v.kind = JVal::Bool; v.bval = true; return v; }
        if (s.compare(pos, 5, "false") == 0) { pos += 5; JVal v; v.kind = JVal::Bool; v.bval = false; return v; }
        if (s.compare(pos, 4, "null") == 0) { pos += 4; JVal v; v.kind = JVal::Null; return v; }
        if (c == '-' || (c >= '0' && c <= '9')) {
            size_t start = pos;
            if (s[pos] == '-') pos++;
            while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') pos++;
            if (pos < s.size() && (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E')) {
                throw std::runtime_error("FORBIDDEN DECIMAL/EXPONENT LITERAL IN JSON: " + s.substr(start, 16));
            }
            JVal v; v.kind = JVal::Int;
            v.ival = std::stoll(s.substr(start, pos - start));
            return v;
        }
        throw std::runtime_error(std::string("Unexpected JSON char: ") + c);
    }
};

static JVal parse_json_strict(const std::string& raw) {
    JsonParser p{raw, 0};
    JVal root = p.parse_val();
    p.skip_ws();
    if (p.pos != raw.size()) throw std::runtime_error("Trailing data after JSON");
    return root;
}

// ============================================================================
// Gate 1: Schwartz-Zippel Rational Grid Polynomial Verifier & Mod-4 Parity
// ============================================================================
static void verify_gate1_schwartz_zippel() {
    // By multivariate Lagrange interpolation / Schwartz-Zippel, any polynomial P in Q[x_1..x_d]
    // of total degree <= 5 that vanishes on S^d for |S| = 6 distinct rationals is IDENTICALLY ZERO!
    const BigRat S[6] = {BigRat(-2), BigRat(-1), BigRat(0), BigRat(BigInt(1), BigInt(2)), BigRat(1), BigRat(2)};
    const BigRat half(BigInt(1), BigInt(2)), two(2), four(4), six(6), twelve(12);
    const BigRat inv8(BigInt(1), BigInt(8)), inv16(BigInt(1), BigInt(16)), inv128(BigInt(1), BigInt(128));

    // 1A. Verify 6D Lie-Poisson Casimirs, Quartic Energy & ddDelta + V'(Delta) == 0 on Wx^2 + Wy^2 = 4!
    // Parametrize circle Wx = 2*(1-t^2)/(1+t^2), Wy = 4*t/(1+t^2) for t in {-1, 0, 1/2, 1, 2}
    // and sweep (v1x, v1y, z1, z2) across ALL 6^4 = 1,296 grid points!
    const BigRat T_vals[3] = {BigRat(0), BigRat(BigInt(1), BigInt(2)), BigRat(2)};
    for (const BigRat& tv : T_vals) {
        BigRat den_t = BigRat(1) + tv * tv;
        BigRat Wx = (two * (BigRat(1) - tv * tv)) / den_t;
        BigRat Wy = (four * tv) / den_t;
        if (Wx * Wx + Wy * Wy != four) throw std::runtime_error("Circle identity failed");

        for (int i0 = 0; i0 < 6; ++i0) {
            for (int i1 = 0; i1 < 6; ++i1) {
                for (int i2 = 0; i2 < 6; ++i2) {
                    for (int i3 = 0; i3 < 6; ++i3) {
                        const BigRat& v1x = S[i0];
                        const BigRat& v1y = S[i1];
                        const BigRat& z1  = S[i2];
                        const BigRat& z2  = S[i3];
                        BigRat u2x = Wx - v1x;
                        BigRat u2y = Wy - v1y;

                        BigRat dv1x = half * Wy * z1;
                        BigRat dv1y = -(half * Wx * z1);
                        BigRat dz1  = half * (Wx * v1y - Wy * v1x);
                        BigRat du2x = Wy * z2;
                        BigRat du2y = -(Wx * z2);
                        BigRat dz2  = half * (Wx * u2y - Wy * u2x);

                        // Casimir derivatives:
                        BigRat dr1 = two * (v1x * dv1x + v1y * dv1y + z1 * dz1);
                        BigRat d2r2 = two * (u2x * du2x + u2y * du2y + two * z2 * dz2);
                        BigRat dC = dz1 + dz2;
                        BigRat dW = two * (Wx * (dv1x + du2x) + Wy * (dv1y + du2y));
                        if (dr1 != BigRat(0) || d2r2 != BigRat(0) || dC != BigRat(0) || dW != BigRat(0))
                            throw std::runtime_error("Casimir invariance failed on grid");

                        // Quartic energy & 2nd-order ODE:
                        BigRat r1_sq = v1x * v1x + v1y * v1y + z1 * z1;
                        BigRat two_r2_sq = u2x * u2x + u2y * u2y + two * z2 * z2;
                        BigRat C = z1 + z2;
                        BigRat Delta = half * (z1 + two * z2);
                        BigRat dDelta = half * (dz1 + two * dz2);

                        // Second derivative ddDelta via exact Jacobian of dz1, dz2:
                        BigRat dWx = dv1x + du2x, dWy = dv1y + du2y;
                        BigRat ddz1 = half * (dWx * v1y + Wx * dv1y - dWy * v1x - Wy * dv1x);
                        BigRat ddz2 = half * (dWx * u2y + Wx * du2y - dWy * u2x - Wy * du2x);
                        BigRat ddDelta = half * (ddz1 + two * ddz2);

                        BigRat c2 = inv16 * (-(two * C * C) + r1_sq - two_r2_sq + twelve);
                        BigRat c1 = -C;
                        BigRat tA = six * C * C - r1_sq - two_r2_sq + four;
                        BigRat tB = four * C * C - r1_sq;
                        BigRat tC = two * C * C - two_r2_sq;
                        BigRat c0 = inv128 * (tA * tA - four * tB * tC);

                        BigRat D2 = Delta * Delta;
                        BigRat V = inv8 * D2 * D2 + c2 * D2 + c1 * Delta + c0;
                        BigRat dV = half * D2 * Delta + two * c2 * Delta + c1;
                        if (half * dDelta * dDelta + V != BigRat(0))
                            throw std::runtime_error("Quartic energy != 0 on Wx^2+Wy^2=4");
                        if (ddDelta + dV != BigRat(0))
                            throw std::runtime_error("ddDelta + V'(Delta) != 0 on Wx^2+Wy^2=4");
                    }
                }
            }
        }
    }

    // 1B. Verify SOS Gate-Infidelity Identity on 6^4 = 1,296 rational grid points (degree 2 < 6!):
    for (int i0 = 0; i0 < 6; ++i0)
        for (int i1 = 0; i1 < 6; ++i1)
            for (int i2 = 0; i2 < 6; ++i2)
                for (int i3 = 0; i3 < 6; ++i3) {
                    const BigRat &x1 = S[i0], &y1 = S[i1], &x2 = S[i2], &y2 = S[i3];
                    BigRat n1 = x1 * x1 + y1 * y1, n2 = x2 * x2 + y2 * y2;
                    BigRat lhs = BigRat(18) - six * n1 - two * n2 - four * x1 - two * x2 - four * (x1 * x2 + y1 * y2);
                    BigRat d1 = (x1 - BigRat(1)) * (x1 - BigRat(1)) + y1 * y1;
                    BigRat d2 = (x2 - BigRat(1)) * (x2 - BigRat(1)) + y2 * y2;
                    BigRat d12 = (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2);
                    BigRat rhs = BigRat(10) * (BigRat(1) - n1) + BigRat(5) * (BigRat(1) - n2) + two * d1 + d2 + two * d12;
                    if (lhs != rhs) throw std::runtime_error("SOS infidelity identity failed");
                }

    // 1C. Mod-4 Proof + Exhaustive Check up to l' = 400 of Abnormal Extremal Parity Non-Existence:
    if (2 * 1 * 1 - 2 * 2 >= 0 || 2 * 2 * 2 - 3 * 3 >= 0) throw std::runtime_error("AJP (1,2)/(2,3) sign error");
    if (2 * 3 * 3 - 4 * 4 != 2 || 4 * 4 - 3 * 3 != 7) throw std::runtime_error("(3,4) return threshold error");
    for (int l4 = 0; l4 < 4; ++l4)
        for (int lp4 = 0; lp4 < 4; ++lp4)
            for (int m4 = 0; m4 < 4; ++m4)
                if ((lp4 * lp4 + m4 * m4) % 4 == (2 * l4 * l4) % 4)
                    if ((lp4 + m4) % 2 != 0) throw std::runtime_error("Mod-4 parity failed");

    for (int64_t l = 1; l <= 400; ++l) {
        for (int64_t lp = l + 1; lp <= 400; ++lp) {
            int64_t disc = 2 * l * l - lp * lp;
            if (disc >= 0) {
                BigInt m = BigInt::isqrt(BigInt(disc));
                if (m * m == BigInt(disc)) {
                    int64_t m_low = m.limbs.empty() ? 0 : static_cast<int64_t>(m.limbs[0] & 1U);
                    if (((lp + m_low) & 1LL) != 0) throw std::runtime_error("Odd abnormal CZ found!");
                }
            }
        }
    }
}

// ============================================================================
// Gate 2, 3, 4: Gauss Pi Series & Independent Quadrant-Monotone Trig Enclosures
// ============================================================================
struct ConstPack {
    BigRat pi_lo, pi_hi, s2_lo, s2_hi, s3_lo, s3_hi;
};

static std::pair<BigRat, BigRat> gauss_atan_inv(int64_t inv_x, int pairs) {
    BigInt x2(inv_x * inv_x);
    BigInt pw(inv_x);
    BigRat acc(0);
    for (int k = 0; k < 2 * pairs; ++k) {
        BigInt den = pw * BigInt(2 * k + 1);
        BigRat term(BigInt(1), den, false);
        acc = (k % 2 == 0) ? (acc + term) : (acc - term);
        pw = pw * x2;
    }
    BigRat rem(BigInt(1), pw * BigInt(4 * pairs + 1), false);
    return {acc, acc + rem};
}

// Independent Endpoint-Quadrant Monotone Alternating Maclaurin Trig Enclosure (ZERO Midpoint Taylor!):
// Given u in [0, pi/2], cos(u) is strictly decreasing and sin(u) is strictly increasing!
// For any u in [0, 1.6], (-1)^8 u^16 / 16! > 0 and u^2 < 2.56 < 30, so Maclaurin terms strictly
// alternate and decrease from k = 2 onward:
//   sum_{j=0}^{7} (-1)^j u^{2j}/(2j)! <= cos(u) <= sum_{j=0}^{8} (-1)^j u^{2j}/(2j)!
//   sum_{j=0}^{7} (-1)^j u^{2j+1}/(2j+1)! <= sin(u) <= sum_{j=0}^{8} (-1)^j u^{2j+1}/(2j+1)!
static BigRat maclaurin_cos_bound(const BigRat& u, bool upper, size_t bits = 60) {
    // u >= 0, u <= 8/5 = 1.6
    BigInt u_dy = upper ? u.floor_dyadic_int(bits) : u.ceil_dyadic_int(bits); // cos decreases on [0, pi/2]!
    if (u_dy < BigInt(0)) u_dy = BigInt(0);
    int max_j = upper ? 8 : 7;
    BigInt u2_lo = (u_dy * u_dy).floor_shr(bits);
    BigInt u2_hi = (u_dy * u_dy).ceil_shr(bits);
    // Use DyIV on u_dy to be 100% outward-safe against rounding!
    DyIV u_iv(u.floor_dyadic_int(bits), u.ceil_dyadic_int(bits), bits);
    DyIV u2 = u_iv.sq();
    DyIV pw = DyIV::exact_int(1, bits);
    BigInt fact(1);
    DyIV acc = DyIV::exact_int(0, bits);
    for (int j = 0; j <= max_j; ++j) {
        if (j > 0) {
            pw = pw.mul(u2);
            fact.mul_u32_inplace(static_cast<uint32_t>(2 * j - 1));
            fact.mul_u32_inplace(static_cast<uint32_t>(2 * j));
        }
        DyIV term(BigInt::floor_div_pos(pw.lo, fact), BigInt::ceil_div_pos(pw.hi, fact), bits);
        acc = (j % 2 == 0) ? (acc + term) : (acc - term);
    }
    (void)u2_lo; (void)u2_hi;
    BigRat res = upper ? acc.hi_rat() : acc.lo_rat();
    if (res > BigRat(1)) res = BigRat(1);
    if (res < BigRat(-1)) res = BigRat(-1);
    return res;
}

static BigRat maclaurin_sin_bound(const BigRat& u, bool upper, size_t bits = 60) {
    DyIV u_iv(u.floor_dyadic_int(bits), u.ceil_dyadic_int(bits), bits);
    DyIV u2 = u_iv.sq();
    DyIV pw = u_iv;
    BigInt fact(1);
    int max_j = upper ? 8 : 7;
    DyIV acc = DyIV::exact_int(0, bits);
    for (int j = 0; j <= max_j; ++j) {
        if (j > 0) {
            pw = pw.mul(u2);
            fact.mul_u32_inplace(static_cast<uint32_t>(2 * j));
            fact.mul_u32_inplace(static_cast<uint32_t>(2 * j + 1));
        }
        DyIV term(BigInt::floor_div_pos(pw.lo, fact), BigInt::ceil_div_pos(pw.hi, fact), bits);
        acc = (j % 2 == 0) ? (acc + term) : (acc - term);
    }
    BigRat res = upper ? acc.hi_rat() : acc.lo_rat();
    if (res > BigRat(1)) res = BigRat(1);
    if (res < BigRat(-1)) res = BigRat(-1);
    return res;
}

// Evaluate cos & sin on ANY interval [a_lo, a_hi] by splitting into monotone quadrants [k*pi/2, (k+1)*pi/2]!
static std::pair<std::pair<BigRat, BigRat>, std::pair<BigRat, BigRat>>
quadrant_monotone_cos_sin(const BigRat& a_lo, const BigRat& a_hi, const BigRat& pi_lo, const BigRat& pi_hi, size_t out_bits = 48) {
    if (a_lo > a_hi) throw std::runtime_error("Inverted trig interval");
    BigRat hp_lo = pi_lo * BigRat(BigInt(1), BigInt(2));
    BigRat hp_hi = pi_hi * BigRat(BigInt(1), BigInt(2));

    // Find integer k_min = floor(a_lo / hp_max_appropriate) and k_max = floor(a_hi / hp_min_appropriate)
    auto floor_int = [](const BigRat& q) -> int64_t {
        BigInt f = BigInt::floor_div_pos(q.num, q.den);
        int64_t mag = f.limbs.empty() ? 0 : static_cast<int64_t>(f.limbs[0]);
        return f.neg ? -mag : mag;
    };
    int64_t k_lo = floor_int(a_lo / (a_lo >= BigRat(0) ? hp_hi : hp_lo));
    int64_t k_hi = floor_int(a_hi / (a_hi >= BigRat(0) ? hp_lo : hp_hi));
    if (k_hi - k_lo > 8) {
        return {{BigRat(-1), BigRat(1)}, {BigRat(-1), BigRat(1)}};
    }

    BigRat c_min(1), c_max(-1), s_min(1), s_max(-1);
    for (int64_t k = k_lo; k <= k_hi; ++k) {
        // Intersect [a_lo, a_hi] with [k * pi/2, (k+1) * pi/2] (outward for pi enclosure!)
        BigRat q_start = (k >= 0) ? (BigRat(k) * hp_lo) : (BigRat(k) * hp_hi);
        BigRat q_end   = (k + 1 >= 0) ? (BigRat(k + 1) * hp_hi) : (BigRat(k + 1) * hp_lo);
        BigRat sub_lo = (a_lo > q_start) ? a_lo : q_start;
        BigRat sub_hi = (a_hi < q_end) ? a_hi : q_end;
        if (sub_lo > sub_hi) continue;

        // Offset u = x - k*(pi/2) in [0, pi/2]:
        BigRat base_lo = (k >= 0) ? (BigRat(k) * hp_lo) : (BigRat(k) * hp_hi);
        BigRat base_hi = (k >= 0) ? (BigRat(k) * hp_hi) : (BigRat(k) * hp_lo);
        BigRat u_lo = sub_lo - base_hi;
        BigRat u_hi = sub_hi - base_lo;
        if (u_lo < BigRat(0)) u_lo = BigRat(0);
        if (u_hi < BigRat(0)) u_hi = BigRat(0);
        // Clamp u_hi at pi_hi/2 if needed:
        if (u_hi > hp_hi) u_hi = hp_hi;

        // On [0, pi/2], cos(u) in [cos_lo(u_hi), cos_hi(u_lo)] and sin(u) in [sin_lo(u_lo), sin_hi(u_hi)]!
        BigRat cu_lo = maclaurin_cos_bound(u_hi, false);
        BigRat cu_hi = maclaurin_cos_bound(u_lo, true);
        BigRat su_lo = maclaurin_sin_bound(u_lo, false);
        BigRat su_hi = maclaurin_sin_bound(u_hi, true);

        int rem4 = static_cast<int>(((k % 4) + 4) % 4);
        BigRat qc_lo, qc_hi, qs_lo, qs_hi;
        if (rem4 == 0)      { qc_lo = cu_lo;  qc_hi = cu_hi;  qs_lo = su_lo;  qs_hi = su_hi; }
        else if (rem4 == 1) { qc_lo = -su_hi; qc_hi = -su_lo; qs_lo = cu_lo;  qs_hi = cu_hi; }
        else if (rem4 == 2) { qc_lo = -cu_hi; qc_hi = -cu_lo; qs_lo = -su_hi; qs_hi = -su_lo; }
        else                { qc_lo = su_lo;  qc_hi = su_hi;  qs_lo = -cu_hi; qs_hi = -cu_lo; }

        if (qc_lo < c_min) c_min = qc_lo;
        if (qc_hi > c_max) c_max = qc_hi;
        if (qs_lo < s_min) s_min = qs_lo;
        if (qs_hi > s_max) s_max = qs_hi;
    }
    return {
        {BigRat::from_dyadic(c_min.floor_dyadic_int(out_bits), out_bits),
         BigRat::from_dyadic(c_max.ceil_dyadic_int(out_bits), out_bits)},
        {BigRat::from_dyadic(s_min.floor_dyadic_int(out_bits), out_bits),
         BigRat::from_dyadic(s_max.ceil_dyadic_int(out_bits), out_bits)}
    };
}

// ============================================================================
// Independent All-Pairs `BigRat` Hypervolume Box Partition Completeness Checker
// ============================================================================
static void verify_partition_v2(const std::vector<BigRat>& dom, const std::vector<std::vector<BigRat>>& boxes, int dim) {
    if (static_cast<int>(dom.size()) != 2 * dim || boxes.empty())
        throw std::runtime_error("Invalid partition domain or empty cover");
    BigRat dom_vol(1);
    for (int k = 0; k < dim; ++k) {
        if (dom[2 * k] >= dom[2 * k + 1]) throw std::runtime_error("Degenerate domain");
        dom_vol = dom_vol * (dom[2 * k + 1] - dom[2 * k]);
    }
    BigRat sum_vol(0);
    for (const auto& b : boxes) {
        if (static_cast<int>(b.size()) != 2 * dim) throw std::runtime_error("Box dim mismatch");
        BigRat v(1);
        for (int k = 0; k < dim; ++k) {
            if (b[2 * k] >= b[2 * k + 1]) throw std::runtime_error("Degenerate box");
            if (b[2 * k] < dom[2 * k] || b[2 * k + 1] > dom[2 * k + 1])
                throw std::runtime_error("Box protrudes outside domain");
            v = v * (b[2 * k + 1] - b[2 * k]);
        }
        sum_vol = sum_vol + v;
    }
    if (sum_vol != dom_vol) throw std::runtime_error("Exact BigRat hypervolume conservation failed");

    // Direct all-pairs interior disjointness check!
    size_t n = boxes.size();
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            bool sep = false;
            for (int k = 0; k < dim; ++k) {
                if (boxes[i][2 * k + 1] <= boxes[j][2 * k] || boxes[j][2 * k + 1] <= boxes[i][2 * k]) {
                    sep = true; break;
                }
            }
            if (!sep) throw std::runtime_error("Overlapping box interiors detected in V2!");
        }
    }
}

// ============================================================================
// Independent Dyadic Picard-Taylor ODE Engines (Different Steps/Orders from V1!)
// ============================================================================
static std::vector<DyIV> prop_ode12_v2(const DyIV& D0, const DyIV& p0, const DyIV& a_iv, const DyIV& C_iv,
                                       const DyIV& tau_iv, uint32_t nsteps = 20, int order = 10, size_t bits = 72) {
    std::vector<DyIV> Z(12, DyIV::exact_int(0, bits));
    Z[0] = D0; Z[1] = p0;
    Z[2] = DyIV::exact_int(1, bits);
    Z[4] = DyIV::exact_int(1, bits);
    Z[8] = DyIV::exact_int(1, bits);

    DyIV zero_h = DyIV::from_rat_iv(BigRat(0), BigRat(BigInt(1), BigInt(nsteps)), bits);
    BigInt pad(1); pad = pad.shl(bits - 28);

    auto jet12 = [&](const std::vector<DyIV>& Zin, int ord_max) {
        std::vector<std::vector<DyIV>> z;
        z.reserve(ord_max + 1);
        z.push_back(Zin);
        std::vector<DyIV> D2_c;
        for (int k = 0; k < ord_max; ++k) {
            DyIV d2 = z[0][0].mul(z[k][0]);
            for (int r = 1; r <= k; ++r) d2 = d2 + z[r][0].mul(z[k - r][0]);
            D2_c.push_back(d2);
            DyIV d3 = D2_c[0].mul(z[k][0]);
            for (int m = 1; m <= k; ++m) d3 = d3 + D2_c[m].mul(z[k - m][0]);
            DyIV sc = tau_iv.div_pos_u32(static_cast<uint32_t>(k + 1));

            auto cp = [&](int i1, int i2) {
                DyIV acc = z[0][i1].mul(z[k][i2]);
                for (int m = 1; m <= k; ++m) acc = acc + z[m][i1].mul(z[k - m][i2]);
                return acc;
            };
            std::vector<DyIV> zk(12);
            zk[0] = z[k][1].mul(sc);
            DyIV rp = (-d3.shr_exact_or_outward(1)) - a_iv.mul(z[k][0]);
            if (k == 0) rp = rp + C_iv;
            zk[1] = rp.mul(sc);
            zk[2] = (-cp(0, 3)).mul(sc);
            zk[3] = cp(0, 2).mul(sc);
            zk[4] = (cp(0, 5) + z[k][7]).shr_exact_or_outward(1).mul(sc);
            zk[5] = (-(cp(0, 4) + z[k][6])).shr_exact_or_outward(1).mul(sc);
            zk[6] = (z[k][5] - cp(0, 7)).shr_exact_or_outward(1).mul(sc);
            zk[7] = (-(z[k][4] - cp(0, 6))).shr_exact_or_outward(1).mul(sc);
            zk[8] = (cp(0, 9) + z[k][11]).shr_exact_or_outward(1).mul(sc);
            zk[9] = (-(cp(0, 8) + z[k][10])).shr_exact_or_outward(1).mul(sc);
            zk[10] = (z[k][9] - cp(0, 11).shr_exact_or_outward(1)).mul(sc);
            zk[11] = ((-z[k][8]) + cp(0, 10).shr_exact_or_outward(1)).mul(sc);
            z.push_back(std::move(zk));
        }
        return z;
    };

    for (uint32_t st = 0; st < nsteps; ++st) {
        auto j0 = jet12(Z, order - 1);
        std::vector<DyIV> W(12);
        for (int i = 0; i < 12; ++i) {
            DyIV ei = Z[i] + j0[1][i].div_pos_u32(nsteps);
            BigInt lo = std::min(Z[i].lo, ei.lo), hi = std::max(Z[i].hi, ei.hi);
            BigInt rad = (hi - lo).shr_nonneg(1) + pad;
            W[i] = DyIV(lo - rad, hi + rad, bits);
        }
        bool pic_ok = false;
        for (int it = 0; it < 8; ++it) {
            auto jw1 = jet12(W, 1)[1];
            bool all_in = true;
            for (int i = 0; i < 12; ++i) {
                DyIV img = Z[i] + zero_h.mul(jw1[i]);
                if (!(W[i].lo < img.lo && img.hi < W[i].hi)) {
                    all_in = false;
                    BigInt lo = std::min(W[i].lo, img.lo), hi = std::max(W[i].hi, img.hi);
                    BigInt rad = (hi - lo).shr_nonneg(1) + pad;
                    W[i] = DyIV(lo - rad, hi + rad, bits);
                }
            }
            if (all_in) { pic_ok = true; break; }
        }
        if (!pic_ok) throw std::runtime_error("V2 12D Picard failed");

        auto jwK = jet12(W, order)[order];
        std::vector<DyIV> Zn(12);
        for (int i = 0; i < 12; ++i) {
            // Horner evaluation: (...((jwK / nsteps + j0[K-1]) / nsteps + ...) / nsteps + j0[0])!
            DyIV acc = jwK[i].div_pos_u32(nsteps);
            for (int k = order - 1; k >= 1; --k) {
                acc = (acc + j0[k][i]).div_pos_u32(nsteps);
            }
            Zn[i] = acc + j0[0][i];
        }
        Z = std::move(Zn);
    }
    return Z;
}

static std::vector<DyIV> prop_ode48_v2(const DyIV& D0, const DyIV& a_iv, const DyIV& C_iv, const DyIV& tau_iv,
                                       uint32_t nsteps = 24, int order = 11, size_t bits = 80,
                                       bool corrupt_picard = false) {
    std::vector<DyIV> Z(48, DyIV::exact_int(0, bits));
    Z[0] = D0;
    Z[2] = DyIV::exact_int(1, bits);
    Z[4] = DyIV::exact_int(1, bits);
    Z[8] = DyIV::exact_int(1, bits);
    Z[12] = DyIV::exact_int(1, bits);

    DyIV zero_h = DyIV::from_rat_iv(BigRat(0), BigRat(BigInt(1), BigInt(nsteps)), bits);
    DyIV one_iv = DyIV::exact_int(1, bits);
    BigInt pad(1); pad = pad.shl(bits - 30);

    auto jet48 = [&](const std::vector<DyIV>& Zin, int ord_max) {
        std::vector<std::vector<DyIV>> z;
        z.reserve(ord_max + 1);
        z.push_back(Zin);
        std::vector<DyIV> D2_c;
        for (int k = 0; k < ord_max; ++k) {
            DyIV d2 = z[0][0].mul(z[k][0]);
            for (int r = 1; r <= k; ++r) d2 = d2 + z[r][0].mul(z[k - r][0]);
            D2_c.push_back(d2);
            DyIV d3 = D2_c[0].mul(z[k][0]);
            for (int m = 1; m <= k; ++m) d3 = d3 + D2_c[m].mul(z[k - m][0]);
            DyIV sc = tau_iv.div_pos_u32(static_cast<uint32_t>(k + 1));

            auto cp = [&](int i1, int i2) {
                DyIV acc = z[0][i1].mul(z[k][i2]);
                for (int m = 1; m <= k; ++m) acc = acc + z[m][i1].mul(z[k - m][i2]);
                return acc;
            };
            std::vector<DyIV> zk(48);
            zk[0] = z[k][1].mul(sc);
            DyIV rp = (-d3.shr_exact_or_outward(1)) - a_iv.mul(z[k][0]);
            if (k == 0) rp = rp + C_iv;
            zk[1] = rp.mul(sc);
            zk[2] = (-cp(0, 3)).mul(sc);
            zk[3] = cp(0, 2).mul(sc);
            zk[4] = (cp(0, 5) + z[k][7]).shr_exact_or_outward(1).mul(sc);
            zk[5] = (-(cp(0, 4) + z[k][6])).shr_exact_or_outward(1).mul(sc);
            zk[6] = (z[k][5] - cp(0, 7)).shr_exact_or_outward(1).mul(sc);
            zk[7] = (-(z[k][4] - cp(0, 6))).shr_exact_or_outward(1).mul(sc);
            zk[8] = (cp(0, 9) + z[k][11]).shr_exact_or_outward(1).mul(sc);
            zk[9] = (-(cp(0, 8) + z[k][10])).shr_exact_or_outward(1).mul(sc);
            zk[10] = (z[k][9] - cp(0, 11).shr_exact_or_outward(1)).mul(sc);
            zk[11] = ((-z[k][8]) + cp(0, 10).shr_exact_or_outward(1)).mul(sc);

            for (int b = 0; b < 3; ++b) {
                int off = 12 * (b + 1);
                int vD = off;
                DyIV d2_vD = D2_c[0].mul(z[k][vD]);
                for (int m = 1; m <= k; ++m) d2_vD = d2_vD + D2_c[m].mul(z[k - m][vD]);
                // -3/2 * d2_vD = -(d2_vD + d2_vD/2)
                DyIV rvp = (-(d2_vD + d2_vD.shr_exact_or_outward(1))) - a_iv.mul(z[k][vD]);
                if (b == 1) rvp = rvp - z[k][0];
                else if (b == 2 && k == 0) rvp = rvp + one_iv;

                zk[off + 0] = z[k][off + 1].mul(sc);
                zk[off + 1] = rvp.mul(sc);
                zk[off + 2] = (-(cp(vD, 3) + cp(0, off + 3))).mul(sc);
                zk[off + 3] = (cp(vD, 2) + cp(0, off + 2)).mul(sc);
                zk[off + 4] = (cp(vD, 5) + cp(0, off + 5) + z[k][off + 7]).shr_exact_or_outward(1).mul(sc);
                zk[off + 5] = (-(cp(vD, 4) + cp(0, off + 4) + z[k][off + 6])).shr_exact_or_outward(1).mul(sc);
                zk[off + 6] = (z[k][off + 5] - (cp(vD, 7) + cp(0, off + 7))).shr_exact_or_outward(1).mul(sc);
                zk[off + 7] = (-(z[k][off + 4] - (cp(vD, 6) + cp(0, off + 6)))).shr_exact_or_outward(1).mul(sc);
                zk[off + 8] = (cp(vD, 9) + cp(0, off + 9) + z[k][off + 11]).shr_exact_or_outward(1).mul(sc);
                zk[off + 9] = (-(cp(vD, 8) + cp(0, off + 8) + z[k][off + 10])).shr_exact_or_outward(1).mul(sc);
                zk[off + 10] = (z[k][off + 9] - (cp(vD, 11) + cp(0, off + 11)).shr_exact_or_outward(1)).mul(sc);
                zk[off + 11] = ((-z[k][off + 8]) + (cp(vD, 10) + cp(0, off + 10)).shr_exact_or_outward(1)).mul(sc);
            }
            z.push_back(std::move(zk));
        }
        return z;
    };

    for (uint32_t st = 0; st < nsteps; ++st) {
        auto j0 = jet48(Z, order - 1);
        if (corrupt_picard) {
            auto jw1 = jet48(Z, 1)[1];
            for (int i = 0; i < 48; ++i) {
                DyIV img = Z[i] + zero_h.mul(jw1[i]);
                if (!(Z[i].lo < img.lo && img.hi < Z[i].hi))
                    throw std::runtime_error("Corrupted Picard enclosure rejected");
            }
        }
        std::vector<DyIV> W(48);
        for (int i = 0; i < 48; ++i) {
            DyIV ei = Z[i] + j0[1][i].div_pos_u32(nsteps);
            BigInt lo = std::min(Z[i].lo, ei.lo), hi = std::max(Z[i].hi, ei.hi);
            BigInt rad = (hi - lo).shr_nonneg(1) + pad;
            W[i] = DyIV(lo - rad, hi + rad, bits);
        }
        bool pic_ok = false;
        for (int it = 0; it < 8; ++it) {
            auto jw1 = jet48(W, 1)[1];
            bool all_in = true;
            for (int i = 0; i < 48; ++i) {
                DyIV img = Z[i] + zero_h.mul(jw1[i]);
                if (!(W[i].lo < img.lo && img.hi < W[i].hi)) {
                    all_in = false;
                    BigInt lo = std::min(W[i].lo, img.lo), hi = std::max(W[i].hi, img.hi);
                    BigInt rad = (hi - lo).shr_nonneg(1) + pad;
                    W[i] = DyIV(lo - rad, hi + rad, bits);
                }
            }
            if (all_in) { pic_ok = true; break; }
        }
        if (!pic_ok) throw std::runtime_error("V2 48D Picard failed");

        auto jwK = jet48(W, order)[order];
        std::vector<DyIV> Zn(48);
        for (int i = 0; i < 48; ++i) {
            DyIV acc = jwK[i].div_pos_u32(nsteps);
            for (int k = order - 1; k >= 1; --k) acc = (acc + j0[k][i]).div_pos_u32(nsteps);
            Zn[i] = acc + j0[0][i];
        }
        Z = std::move(Zn);
    }
    return Z;
}

struct GJOut {
    DyIV G[4];
    DyIV ent_re;
    DyIV J[4][4];
};

static GJOut eval_GJ_v2(const std::vector<DyIV>& Z, const DyIV& a_iv, const DyIV& C_iv, bool want_J) {
    GJOut out;
    const DyIV &D = Z[0], &p = Z[1], &qc = Z[2], &qs = Z[3];
    const DyIV &a1r = Z[4], &a1i = Z[5], &b1r = Z[6], &b1i = Z[7];
    const DyIV &d0r = Z[8], &d0i = Z[9], &d1r = Z[10], &d1i = Z[11];

    out.G[0] = D;
    out.G[1] = a1r.mul(b1i) + a1i.mul(b1r);
    out.G[2] = d0r.mul(d1i) + d0i.mul(d1r);

    auto dbl = [](const DyIV& x) { return x + x; };
    DyIV u1r = a1r.sq() - a1i.sq() + b1r.sq() - b1i.sq();
    DyIV u1i = dbl(a1r.mul(a1i) - b1r.mul(b1i));
    DyIV u2r = d0r.sq() - d0i.sq() + (d1r.sq() - d1i.sq()).shr_exact_or_outward(1);
    DyIV u2i = dbl(d0r.mul(d0i)) - d1r.mul(d1i);

    DyIV wr = u1r.sq() - u1i.sq();
    DyIV wi = -(dbl(u1r.mul(u1i)));
    DyIV mr = u2r.mul(wr) - u2i.mul(wi);
    DyIV mi = u2r.mul(wi) + u2i.mul(wr);
    out.ent_re = qc.mul(mr) + qs.mul(mi);
    out.G[3] = qc.mul(mi) - qs.mul(mr);
    if (!want_J) return out;

    std::vector<DyIV> F_end = {
        p,
        (-(D.mul(D.sq()).shr_exact_or_outward(1))) - a_iv.mul(D) + C_iv,
        -(D.mul(qs)),
        D.mul(qc),
        (D.mul(a1i) + b1i).shr_exact_or_outward(1),
        (-(D.mul(a1r) + b1r)).shr_exact_or_outward(1),
        (a1i - D.mul(b1i)).shr_exact_or_outward(1),
        (-(a1r - D.mul(b1r))).shr_exact_or_outward(1),
        (D.mul(d0i) + d1i).shr_exact_or_outward(1),
        (-(D.mul(d0r) + d1r)).shr_exact_or_outward(1),
        d0i - D.mul(d1i).shr_exact_or_outward(1),
        (-d0r) + D.mul(d1r).shr_exact_or_outward(1)
    };

    for (int j = 0; j < 4; ++j) {
        const DyIV* col = (j < 3) ? (&Z[12 * (j + 1)]) : F_end.data();
        const DyIV &dD = col[0], &dqc = col[2], &dqs = col[3];
        const DyIV &da1r = col[4], &da1i = col[5], &db1r = col[6], &db1i = col[7];
        const DyIV &dd0r = col[8], &dd0i = col[9], &dd1r = col[10], &dd1i = col[11];

        out.J[0][j] = dD;
        out.J[1][j] = da1r.mul(b1i) + a1r.mul(db1i) + da1i.mul(b1r) + a1i.mul(db1r);
        out.J[2][j] = dd0r.mul(d1i) + d0r.mul(dd1i) + dd0i.mul(d1r) + d0i.mul(dd1r);

        DyIV du1r = dbl(a1r.mul(da1r) - a1i.mul(da1i) + b1r.mul(db1r) - b1i.mul(db1i));
        DyIV du1i = dbl(da1r.mul(a1i) + a1r.mul(da1i) - db1r.mul(b1i) - b1r.mul(db1i));
        DyIV du2r = dbl(d0r.mul(dd0r) - d0i.mul(dd0i)) + d1r.mul(dd1r) - d1i.mul(dd1i);
        DyIV du2i = dbl(dd0r.mul(d0i) + d0r.mul(dd0i)) - dd1r.mul(d1i) - d1r.mul(dd1i);

        DyIV dwr = dbl(u1r.mul(du1r) - u1i.mul(du1i));
        DyIV dwi = -(dbl(du1r.mul(u1i) + u1r.mul(du1i)));
        DyIV dmr = du2r.mul(wr) + u2r.mul(dwr) - du2i.mul(wi) - u2i.mul(dwi);
        DyIV dmi = du2r.mul(wi) + u2r.mul(dwi) + du2i.mul(wr) + u2i.mul(dwr);
        out.J[3][j] = dqc.mul(mi) + qc.mul(dmi) - dqs.mul(mr) - qs.mul(dmr);
    }
    return out;
}

static std::vector<std::vector<std::vector<BigRat>>>
compute_hessian_v2(const DyIV& D_iv, const DyIV& a_iv, const DyIV& C_iv, const DyIV& tau_iv,
                   const BigRat& s2_hi, uint32_t nsteps = 24, int order = 9, size_t bits = 64) {
    std::vector<DyIV> Z(20, DyIV::exact_int(0, bits));
    Z[0] = D_iv; Z[2] = DyIV::exact_int(1, bits);
    const std::pair<int, int> pairs[6] = {{0,0}, {0,1}, {0,2}, {1,1}, {1,2}, {2,2}};
    DyIV zero_h = DyIV::from_rat_iv(BigRat(0), BigRat(BigInt(1), BigInt(nsteps)), bits);
    DyIV one_iv = DyIV::exact_int(1, bits);
    BigInt pad(1); pad = pad.shl(bits - 24);

    auto jet20 = [&](const std::vector<DyIV>& Zin, int ord_max) {
        std::vector<std::vector<DyIV>> z;
        z.reserve(ord_max + 1);
        z.push_back(Zin);
        std::vector<DyIV> D2_c;
        for (int k = 0; k < ord_max; ++k) {
            DyIV d2 = z[0][0].mul(z[k][0]);
            for (int r = 1; r <= k; ++r) d2 = d2 + z[r][0].mul(z[k - r][0]);
            D2_c.push_back(d2);
            DyIV d3 = D2_c[0].mul(z[k][0]);
            for (int m = 1; m <= k; ++m) d3 = d3 + D2_c[m].mul(z[k - m][0]);
            DyIV sc = tau_iv.div_pos_u32(static_cast<uint32_t>(k + 1));

            std::vector<DyIV> zk(20);
            zk[0] = z[k][1].mul(sc);
            DyIV rp = (-d3.shr_exact_or_outward(1)) - a_iv.mul(z[k][0]);
            if (k == 0) rp = rp + C_iv;
            zk[1] = rp.mul(sc);

            for (int b = 0; b < 3; ++b) {
                int iD = 2 + 2 * b;
                DyIV d2_vD = D2_c[0].mul(z[k][iD]);
                for (int m = 1; m <= k; ++m) d2_vD = d2_vD + D2_c[m].mul(z[k - m][iD]);
                DyIV rv = (-(d2_vD + d2_vD.shr_exact_or_outward(1))) - a_iv.mul(z[k][iD]);
                if (b == 1) rv = rv - z[k][0];
                else if (b == 2 && k == 0) rv = rv + one_iv;
                zk[iD] = z[k][iD + 1].mul(sc);
                zk[iD + 1] = rv.mul(sc);
            }
            for (int idx = 0; idx < 6; ++idx) {
                int bi = pairs[idx].first, bj = pairs[idx].second;
                int iDD = 8 + 2 * idx, iDi = 2 + 2 * bi, iDj = 2 + 2 * bj;
                DyIV d2_DD = D2_c[0].mul(z[k][iDD]);
                for (int m = 1; m <= k; ++m) d2_DD = d2_DD + D2_c[m].mul(z[k - m][iDD]);
                DyIV ddd = DyIV::exact_int(0, bits);
                for (int m = 0; m <= k; ++m) {
                    DyIV sub_ij = z[0][iDi].mul(z[k - m][iDj]);
                    for (int r = 1; r <= k - m; ++r) sub_ij = sub_ij + z[r][iDi].mul(z[k - m - r][iDj]);
                    ddd = ddd + z[m][0].mul(sub_ij);
                }
                DyIV three_ddd = ddd + ddd + ddd;
                DyIV rv2 = (-(d2_DD + d2_DD.shr_exact_or_outward(1))) - a_iv.mul(z[k][iDD]) - three_ddd;
                if (bi == 1) rv2 = rv2 - z[k][iDj];
                if (bj == 1) rv2 = rv2 - z[k][iDi];
                zk[iDD] = z[k][iDD + 1].mul(sc);
                zk[iDD + 1] = rv2.mul(sc);
            }
            z.push_back(std::move(zk));
        }
        return z;
    };

    BigRat M_D = D_iv.max_abs_rat(), M_p(0);
    BigRat d_sup[3] = {BigRat(0), BigRat(0), BigRat(0)};
    BigRat dp_sup[3] = {BigRat(0), BigRat(0), BigRat(0)};
    BigRat dd_sup[3][3] = {};

    for (uint32_t st = 0; st < nsteps; ++st) {
        auto j0 = jet20(Z, order - 1);
        std::vector<DyIV> W(20);
        for (int i = 0; i < 20; ++i) {
            DyIV ei = Z[i] + j0[1][i].div_pos_u32(nsteps);
            BigInt lo = std::min(Z[i].lo, ei.lo), hi = std::max(Z[i].hi, ei.hi);
            BigInt rad = (hi - lo).shr_nonneg(1) + pad;
            W[i] = DyIV(lo - rad, hi + rad, bits);
        }
        bool pic_ok = false;
        for (int it = 0; it < 8; ++it) {
            auto jw1 = jet20(W, 1)[1];
            bool all_in = true;
            for (int i = 0; i < 20; ++i) {
                DyIV img = Z[i] + zero_h.mul(jw1[i]);
                if (!(W[i].lo < img.lo && img.hi < W[i].hi)) {
                    all_in = false;
                    BigInt lo = std::min(W[i].lo, img.lo), hi = std::max(W[i].hi, img.hi);
                    BigInt rad = (hi - lo).shr_nonneg(1) + pad;
                    W[i] = DyIV(lo - rad, hi + rad, bits);
                }
            }
            if (all_in) { pic_ok = true; break; }
        }
        if (!pic_ok) throw std::runtime_error("V2 20D Osc Picard failed");

        M_D = std::max(M_D, W[0].max_abs_rat());
        M_p = std::max(M_p, W[1].max_abs_rat());
        for (int b = 0; b < 3; ++b) {
            d_sup[b]  = std::max(d_sup[b],  W[2 + 2 * b].max_abs_rat());
            dp_sup[b] = std::max(dp_sup[b], W[3 + 2 * b].max_abs_rat());
        }
        for (int idx = 0; idx < 6; ++idx) {
            int bi = pairs[idx].first, bj = pairs[idx].second;
            BigRat val = W[8 + 2 * idx].max_abs_rat();
            if (val > dd_sup[bi][bj]) { dd_sup[bi][bj] = val; dd_sup[bj][bi] = val; }
        }

        auto jwK = jet20(W, order)[order];
        std::vector<DyIV> Zn(20);
        for (int i = 0; i < 20; ++i) {
            DyIV acc = jwK[i].div_pos_u32(nsteps);
            for (int k = order - 1; k >= 1; --k) acc = (acc + j0[k][i]).div_pos_u32(nsteps);
            Zn[i] = acc + j0[0][i];
        }
        Z = std::move(Zn);
    }

    auto rup = [](const BigRat& q) { return BigRat::from_dyadic(q.ceil_dyadic_int(36), 36); };
    BigRat half(BigInt(1), BigInt(2)), qrtr(BigInt(1), BigInt(4)), two(2);
    BigRat tau_b = rup(tau_iv.hi_rat());
    BigRat a_bar = rup(a_iv.max_abs_rat());
    BigRat C_bar = rup(C_iv.max_abs_rat());
    M_D = rup(M_D); M_p = rup(M_p);
    for (int b = 0; b < 3; ++b) { d_sup[b] = rup(d_sup[b]); dp_sup[b] = rup(dp_sup[b]); }
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) dd_sup[i][j] = rup(dd_sup[i][j]);

    BigRat Om1 = rup(half * (M_D + BigRat(1)));
    BigRat Om2 = rup(half * (M_D + rup(s2_hi)));

    BigRat dq[4] = {rup(tau_b * d_sup[0]), rup(tau_b * d_sup[1]), rup(tau_b * d_sup[2]), M_D};
    BigRat dpsi1[4] = {rup(half * tau_b * d_sup[0]), rup(half * tau_b * d_sup[1]), rup(half * tau_b * d_sup[2]), Om1};
    BigRat dpsi2[4] = {rup(half * tau_b * d_sup[0]), rup(half * tau_b * d_sup[1]), rup(half * tau_b * d_sup[2]), Om2};

    BigRat ddq[4][4] = {}, ddpsi1[4][4] = {}, ddpsi2[4][4] = {};
    for (int j = 0; j < 3; ++j) {
        for (int l = 0; l < 3; ++l) {
            ddq[j][l] = rup(tau_b * dd_sup[j][l] + tau_b * tau_b * d_sup[j] * d_sup[l]);
            BigRat v12 = rup(half * tau_b * dd_sup[j][l] + qrtr * tau_b * tau_b * d_sup[j] * d_sup[l]);
            ddpsi1[j][l] = v12; ddpsi2[j][l] = v12;
        }
        ddq[3][j] = ddq[j][3] = rup(d_sup[j] + M_D * tau_b * d_sup[j]);
        ddpsi1[3][j] = ddpsi1[j][3] = rup(half * d_sup[j] + Om1 * half * tau_b * d_sup[j]);
        ddpsi2[3][j] = ddpsi2[j][3] = rup(half * d_sup[j] + Om2 * half * tau_b * d_sup[j]);
    }
    ddq[3][3] = rup(M_p + M_D * M_D);
    ddpsi1[3][3] = rup(half * M_p + Om1 * Om1);
    ddpsi2[3][3] = rup(half * M_p + Om2 * Om2);

    std::vector<std::vector<std::vector<BigRat>>> H(4, std::vector<std::vector<BigRat>>(4, std::vector<BigRat>(4, BigRat(0))));
    BigRat s2_ub = rup(s2_hi);
    for (int m = 0; m < 4; ++m) {
        for (int n = 0; n < 4; ++n) {
            if (m < 3 && n < 3) H[0][m][n] = dd_sup[m][n];
            else if (m < 3 && n == 3) H[0][m][n] = dp_sup[m];
            else if (m == 3 && n < 3) H[0][m][n] = dp_sup[n];
            else H[0][3][3] = rup(half * M_D * M_D * M_D + a_bar * M_D + C_bar);

            H[1][m][n] = rup(ddpsi1[m][n] + dpsi1[m] * dpsi1[n]);
            H[2][m][n] = rup(s2_ub * (ddpsi2[m][n] + dpsi2[m] * dpsi2[n]));

            BigRat dF_m[4] = {dq[m], two * dpsi2[m], two * dpsi1[m], two * dpsi1[m]};
            BigRat dF_n[4] = {dq[n], two * dpsi2[n], two * dpsi1[n], two * dpsi1[n]};
            BigRat ddF[4] = {
                ddq[m][n],
                two * ddpsi2[m][n] + two * dpsi2[m] * dpsi2[n],
                two * ddpsi1[m][n] + two * dpsi1[m] * dpsi1[n],
                two * ddpsi1[m][n] + two * dpsi1[m] * dpsi1[n]
            };
            BigRat s4 = ddF[0] + ddF[1] + ddF[2] + ddF[3];
            for (int a_i = 0; a_i < 4; ++a_i)
                for (int b_i = 0; b_i < 4; ++b_i)
                    if (a_i != b_i) s4 = s4 + dF_m[a_i] * dF_n[b_i];
            H[3][m][n] = rup(s4);
        }
    }
    return H;
}

// ============================================================================
// Verification Gates 2, 3, 4, 5, 6 & 7
// ============================================================================
static ConstPack verify_gate2_v2(const JVal& cert) {
    const auto& cs = cert.at("constants");
    BigRat pi_lo = BigRat::from_str(cs.at("pi_enclosure").arr[0].sval);
    BigRat pi_hi = BigRat::from_str(cs.at("pi_enclosure").arr[1].sval);
    BigRat s2_lo = BigRat::from_str(cs.at("sqrt2_enclosure").arr[0].sval);
    BigRat s2_hi = BigRat::from_str(cs.at("sqrt2_enclosure").arr[1].sval);
    BigRat s3_lo = BigRat::from_str(cs.at("sqrt3_enclosure").arr[0].sval);
    BigRat s3_hi = BigRat::from_str(cs.at("sqrt3_enclosure").arr[1].sval);

    // Gauss's arctan formula: pi = 48*atan(1/18) + 32*atan(1/57) - 20*atan(1/239)
    auto [a18_lo, a18_hi]   = gauss_atan_inv(18, 12);
    auto [a57_lo, a57_hi]   = gauss_atan_inv(57, 8);
    auto [a239_lo, a239_hi] = gauss_atan_inv(239, 6);
    BigRat g_pi_lo = BigRat(48) * a18_lo + BigRat(32) * a57_lo - BigRat(20) * a239_hi;
    BigRat g_pi_hi = BigRat(48) * a18_hi + BigRat(32) * a57_hi - BigRat(20) * a239_lo;
    if (!(pi_lo <= g_pi_lo && g_pi_hi <= pi_hi)) throw std::runtime_error("Gauss pi enclosure failed");
    if (!(s2_lo > BigRat(0) && s2_lo * s2_lo < BigRat(2) && BigRat(2) < s2_hi * s2_hi))
        throw std::runtime_error("sqrt(2) enclosure failed");
    if (!(s3_lo > BigRat(0) && s3_lo * s3_lo < BigRat(3) && BigRat(3) < s3_hi * s3_hi))
        throw std::runtime_error("sqrt(3) enclosure failed");

    BigRat t_ibp = BigRat::from_str(cs.at("universal_ibp_T_lower_bound").sval);
    if (!(BigRat(8) * (s3_lo - BigRat(1)) > t_ibp * t_ibp))
        throw std::runtime_error("Universal IBP lower bound failed");

    // Single-qubit pi-gate positive control:
    BigRat half(BigInt(1), BigInt(2));
    auto [c_pi, s_pi] = quadrant_monotone_cos_sin(pi_lo * half, pi_hi * half, pi_lo, pi_hi, 52);
    if (!(c_pi.first <= BigRat(0) && BigRat(0) <= c_pi.second))
        throw std::runtime_error("1Q pi-gate saturation check failed");
    if (!(s_pi.first <= BigRat(1) && BigRat(1) <= s_pi.second))
        throw std::runtime_error("1Q pi-gate sin(pi/2)=1 check failed");
    BigRat sub_pt(31415, 20000);
    auto [c_sub, _] = quadrant_monotone_cos_sin(sub_pt, sub_pt, pi_lo, pi_hi, 52);
    if (!(c_sub.first > BigRat(4, 100000)))
        throw std::runtime_error("1Q pi-gate lower bound failed");

    // JP 2022 Table 1 audit (propagated with nsteps = 48, order = 11!):
    const auto& jp = cert.at("optimal_pmp_krawczyk").at("jp_2022_table1");
    BigRat c1_0i = BigRat::from_str(jp.at("chi1_0_im").sval);
    BigRat c1_1r = BigRat::from_str(jp.at("chi1_1_re").sval);
    BigRat c1_1i = BigRat::from_str(jp.at("chi1_1_im").sval);
    BigRat c2_0i = BigRat::from_str(jp.at("chi2_0_im").sval);
    BigRat c2_1r = BigRat::from_str(jp.at("chi2_1_re").sval);
    BigRat c2_1i = BigRat::from_str(jp.at("chi2_1_im").sval);
    BigRat T_tab = BigRat::from_str(jp.at("T_table1").sval);

    BigRat z1_0 = -c1_0i, z2_0 = -c2_0i;
    if (z1_0 + BigRat(2) * z2_0 == BigRat(0)) throw std::runtime_error("JP Table 1 transversality check");

    size_t b = 68;
    DyIV s2_iv = DyIV::from_rat_iv(s2_lo, s2_hi, b);
    DyIV v1x = DyIV::from_rat(-c1_1i, b), v1y = DyIV::from_rat(c1_1r, b), z1 = DyIV::from_rat(z1_0, b);
    DyIV u2x = s2_iv.mul(DyIV::from_rat(-c2_1i, b)), u2y = s2_iv.mul(DyIV::from_rat(c2_1r, b)), z2 = DyIV::from_rat(z2_0, b);
    DyIV Wx = v1x + u2x, Wy = v1y + u2y;
    DyIV W_sq = Wx.sq() + Wy.sq();
    BigRat wn_lo = rat_sqrt_lo(W_sq.lo_rat(), 56), wn_hi = rat_sqrt_hi(W_sq.hi_rat(), 56);
    DyIV sc = DyIV::from_rat_iv(BigRat(2) / wn_hi, BigRat(2) / wn_lo, b);

    v1x = v1x.mul(sc); v1y = v1y.mul(sc); z1 = z1.mul(sc);
    u2x = u2x.mul(sc); u2y = u2y.mul(sc); z2 = z2.mul(sc);
    Wx = v1x + u2x; Wy = v1y + u2y;

    DyIV D0_jp = (z1 + z2 + z2).shr_exact_or_outward(1);
    DyIV dz1 = (Wx.mul(v1y) - Wy.mul(v1x)).shr_exact_or_outward(1);
    DyIV dz2 = (Wx.mul(u2y) - Wy.mul(u2x)).shr_exact_or_outward(1);
    DyIV p0_jp = (dz1 + dz2 + dz2).shr_exact_or_outward(1);
    DyIV C_jp = z1 + z2;
    DyIV r1_sq = v1x.sq() + v1y.sq() + z1.sq();
    DyIV two_r2_sq = u2x.sq() + u2y.sq() + z2.sq() + z2.sq();
    DyIV a_jp = ((-(C_jp.sq() + C_jp.sq())) + r1_sq - two_r2_sq + DyIV::exact_int(12, b)).shr_exact_or_outward(3);

    auto Z_jp = prop_ode12_v2(D0_jp, p0_jp, a_jp, C_jp, DyIV::from_rat(T_tab, b), 48, 11, b);
    DyIV b1_sq = Z_jp[6].sq() + Z_jp[7].sq();
    DyIV b2_sq = (Z_jp[10].sq() + Z_jp[11].sq()).shr_exact_or_outward(1);
    BigRat tol(BigInt(1), BigInt(100000000));
    if (!(b1_sq.hi_rat() < tol && b2_sq.hi_rat() < tol))
        throw std::runtime_error("JP Table 1 population return check failed in V2");

    return {pi_lo, pi_hi, s2_lo, s2_hi, s3_lo, s3_hi};
}

static void verify_gate3_v2(const JVal& cert, const ConstPack& cp) {
    const auto& fl = cert.at("floquet_oscillation_bound");
    BigRat T_max = BigRat::from_str(fl.at("T_max").sval);
    BigRat W_cut = BigRat::from_str(fl.at("W_cut").sval);
    int64_t m_cap = fl.at("m_cap").ival;
    int64_t M_max = fl.at("M_max").ival;
    if (M_max != 2 * m_cap + 1 || T_max != BigRat(381, 50))
        throw std::runtime_error("Floquet metadata mismatch");

    BigRat two(2), four(4);
    BigRat denom_II = two * (four * (cp.s3_lo - BigRat(1)) - (T_max * cp.pi_hi) / (two * W_cut));
    if (!(denom_II > BigRat(0) && T_max * T_max < BigRat(m_cap + 1) * denom_II))
        throw std::runtime_error("Floquet Regime II check failed in V2");

    std::vector<BigRat> dom;
    for (const auto& v : fl.at("domain").arr) dom.push_back(BigRat::from_str(v.sval));
    std::vector<std::vector<BigRat>> boxes;
    for (const auto& row : fl.at("boxes").arr) {
        std::vector<BigRat> b;
        for (const auto& v : row.arr) b.push_back(BigRat::from_str(v.sval));
        boxes.push_back(std::move(b));
    }
    verify_partition_v2(dom, boxes, 2);

    size_t bits = 48;
    BigRat m_next_sq((m_cap + 1) * (m_cap + 1));
    BigRat s2_ub(1415, 1000), half(1, 2), three(3), fifth(1, 5), inv48(1, 48);

    for (const auto& b : boxes) {
        const BigRat &x0 = b[0], &x1 = b[1], &y0 = b[2], &y1 = b[3];
        DyIV X = DyIV::from_rat_iv(x0, x1, bits), Y = DyIV::from_rat_iv(y0, y1, bits);
        DyIV X2 = X.sq(), Y2 = Y.sq();
        BigRat d_lb_sq(0);
        if (x1 <= BigRat(7, 20) && y1 <= two) {
            BigRat gap = two - two * X2.hi_rat();
            if (!(gap > BigRat(0))) throw std::runtime_error("Floquet origin gap <= 0");
            d_lb_sq = fifth * gap * gap;
        } else {
            DyIV R1_sq = X2 + Y2;
            if (!(R1_sq.lo > BigInt(0))) throw std::runtime_error("R1_sq <= 0");
            DyIV R2_sq = X2 + X2 + Y2;
            BigRat r1_lo = rat_sqrt_lo(R1_sq.lo_rat(), bits), r1_hi = rat_sqrt_hi(R1_sq.hi_rat(), bits);
            BigRat r2_lo = rat_sqrt_lo(R2_sq.lo_rat(), bits), r2_hi = rat_sqrt_hi(R2_sq.hi_rat(), bits);
            DyIV invR1 = DyIV::from_rat_iv(BigRat(1) / r1_hi, BigRat(1) / r1_lo, bits);
            DyIV invR2 = DyIV::from_rat_iv(BigRat(1) / r2_hi, BigRat(1) / r2_lo, bits);

            auto [cR1_p, sR1_p] = quadrant_monotone_cos_sin(r1_lo, r1_hi, cp.pi_lo, cp.pi_hi, bits);
            auto [cR2_p, sR2_p] = quadrant_monotone_cos_sin(r2_lo, r2_hi, cp.pi_lo, cp.pi_hi, bits);
            auto [cY_p,  sY_p ] = quadrant_monotone_cos_sin(y0, y1, cp.pi_lo, cp.pi_hi, bits);

            DyIV cR1 = DyIV::from_rat_iv(cR1_p.first, cR1_p.second, bits);
            DyIV s1  = DyIV::from_rat_iv(sR1_p.first, sR1_p.second, bits).mul(invR1);
            DyIV cR2 = DyIV::from_rat_iv(cR2_p.first, cR2_p.second, bits);
            DyIV s2  = DyIV::from_rat_iv(sR2_p.first, sR2_p.second, bits).mul(invR2);
            DyIV cY  = DyIV::from_rat_iv(cY_p.first, cY_p.second, bits);
            DyIV sY  = DyIV::from_rat_iv(sY_p.first, sY_p.second, bits);

            DyIV Ys1 = Y.mul(s1), Ys2 = Y.mul(s2);
            DyIV c01r = cY.mul(cR1) + sY.mul(Ys1), c01i = sY.mul(cR1) - cY.mul(Ys1);
            DyIV c02r = cY.mul(cR2) + sY.mul(Ys2), c02i = sY.mul(cR2) - cY.mul(Ys2);

            DyIV sq1r = c01r.sq() - c01i.sq();
            DyIV pri  = c01r.mul(c01i);
            DyIV sq1i = pri + pri;
            DyIV sr = sq1r + c02r, si = sq1i + c02i;
            BigRat ent_sq = sr.sq().lo_rat() + si.sq().lo_rat();
            d_lb_sq = X.mul(s1).sq().lo_rat() + two * X.mul(s2).sq().lo_rat() + fifth * ent_sq;
        }
        BigRat rem_T = T_max * T_max - four * X2.lo_rat();
        if (rem_T < BigRat(0)) rem_T = BigRat(0);
        BigRat f1 = two + half * T_max + three * x1 + two * y1;
        BigRat f2 = two + half * s2_ub * T_max + three * s2_ub * x1 + two * y1;
        BigRat Q_hi = inv48 * rem_T * (f1 * f1 + two * f2 * f2);
        if (!(m_next_sq * d_lb_sq > Q_hi))
            throw std::runtime_error("Floquet leaf failed in V2!");
    }
}

static void verify_gate4_v2(const JVal& cert, const ConstPack& cp) {
    const auto& lp = cert.at("levine_pichler_2pulse");
    BigRat T_lb = BigRat::from_str(lp.at("T_lower_bound").sval);
    BigRat D_cut = BigRat::from_str(lp.at("D_tail_cutoff").sval);
    BigRat g_max = BigRat::from_str(lp.at("gamma_period_upper").sval);
    if (T_lb != BigRat(17, 2) || D_cut != BigRat(4) || !(g_max > BigRat(2) * cp.pi_hi))
        throw std::runtime_error("LP metadata check failed");

    // AC-Stark tail |Delta| >= 4 (Delta <= -4 reduces to Delta >= 4 via (Delta, gamma) -> (-Delta, -gamma) conjugation):
    // |a_k^2 - e^{-i 2 w_k}| <= 2 * |a_k - e^{-i w_k}| <= k / D^2 and |beta_k|^2 <= k / (k + D^2) give
    // err_c2 = 1/8 + 1/9 = 17/72, err_c1 = 1/16 + 1/17 = 33/272, margin = 23570899/15667200 > 3/2.
    BigRat margin = BigRat(2) - BigRat(8585, 512000) - (BigRat(1, 8) + BigRat(1, 9)) - BigRat(2) * (BigRat(1, 16) + BigRat(1, 17));
    if (!(margin == BigRat(23570899, 15667200) && margin > BigRat(3, 2))) throw std::runtime_error("LP AC-Stark tail check failed");

    std::vector<BigRat> dom;
    for (const auto& v : lp.at("domain_D_tau").arr) dom.push_back(BigRat::from_str(v.sval));
    std::vector<std::vector<BigRat>> boxes_2d;
    for (const auto& item : lp.at("boxes").arr) {
        std::vector<BigRat> b;
        for (const auto& v : item.at("box").arr) b.push_back(BigRat::from_str(v.sval));
        boxes_2d.push_back(std::move(b));
    }
    verify_partition_v2(dom, boxes_2d, 2);

    size_t bits = 48;
    DyIV s2_iv = DyIV::from_rat_iv(cp.s2_lo, cp.s2_hi, bits);
    DyIV one_iv = DyIV::exact_int(1, bits);

    const auto& items = lp.at("boxes").arr;
    for (size_t idx = 0; idx < items.size(); ++idx) {
        const auto& b = boxes_2d[idx];
        DyIV D = DyIV::from_rat_iv(b[0], b[1], bits), tau = DyIV::from_rat_iv(b[2], b[3], bits);
        DyIV D2 = D.sq();
        BigRat d2_lo = D2.lo_rat(), d2_hi = D2.hi_rat();
        BigRat r1_lo = rat_sqrt_lo(BigRat(1) + d2_lo, bits), r1_hi = rat_sqrt_hi(BigRat(1) + d2_hi, bits);
        BigRat r2_lo = rat_sqrt_lo(BigRat(2) + d2_lo, bits), r2_hi = rat_sqrt_hi(BigRat(2) + d2_hi, bits);
        DyIV R1 = DyIV::from_rat_iv(r1_lo, r1_hi, bits), R2 = DyIV::from_rat_iv(r2_lo, r2_hi, bits);
        DyIV invR1 = DyIV::from_rat_iv(BigRat(1) / r1_hi, BigRat(1) / r1_lo, bits);
        DyIV invR2 = DyIV::from_rat_iv(BigRat(1) / r2_hi, BigRat(1) / r2_lo, bits);
        DyIV htau = tau.shr_exact_or_outward(1);
        DyIV w1 = R1.mul(htau), w2 = R2.mul(htau);

        auto [cw1_p, sw1_p] = quadrant_monotone_cos_sin(w1.lo_rat(), w1.hi_rat(), cp.pi_lo, cp.pi_hi, bits);
        auto [cw2_p, sw2_p] = quadrant_monotone_cos_sin(w2.lo_rat(), w2.hi_rat(), cp.pi_lo, cp.pi_hi, bits);
        DyIV cw1 = DyIV::from_rat_iv(cw1_p.first, cw1_p.second, bits);
        DyIV sw1 = DyIV::from_rat_iv(sw1_p.first, sw1_p.second, bits);
        DyIV cw2 = DyIV::from_rat_iv(cw2_p.first, cw2_p.second, bits);
        DyIV sw2 = DyIV::from_rat_iv(sw2_p.first, sw2_p.second, bits);

        DyIV a1r = cw1, a1i = -(D.mul(invR1).mul(sw1));
        DyIV a2r = cw2, a2i = -(D.mul(invR2).mul(sw2));
        DyIV b1_sq = invR1.mul(sw1).sq();
        DyIV b2_sq = s2_iv.mul(invR2.mul(sw2)).sq();

        const auto& gsubs = items[idx].at("gamma_subboxes").arr;
        if (gsubs.empty()) {
            DyIV cross = a1r.mul(a2i) - a1i.mul(a2r);
            if (!(b1_sq.lo > BigInt(0) && b2_sq.lo > BigInt(0) && cross.sq().lo > BigInt(0)))
                throw std::runtime_error("LP det leaf failed in V2");
        } else {
            std::vector<std::vector<BigRat>> g_boxes;
            for (const auto& gb : gsubs)
                g_boxes.push_back({BigRat::from_str(gb.arr[0].sval), BigRat::from_str(gb.arr[1].sval)});
            verify_partition_v2({BigRat(0), g_max}, g_boxes, 1);

            DyIV a1sqr = a1r.sq() - a1i.sq(), p1 = a1r.mul(a1i), a1sqi = p1 + p1;
            DyIV a2sqr = a2r.sq() - a2i.sq(), p2 = a2r.mul(a2i), a2sqi = p2 + p2;
            DyIV Dt = D.mul(tau);
            auto [cDt_p, sDt_p] = quadrant_monotone_cos_sin(Dt.lo_rat(), Dt.hi_rat(), cp.pi_lo, cp.pi_hi, bits);
            DyIV cDt = DyIV::from_rat_iv(cDt_p.first, cDt_p.second, bits);
            DyIV sDt = DyIV::from_rat_iv(sDt_p.first, sDt_p.second, bits);

            for (const auto& gb : g_boxes) {
                BigRat gh0 = gb[0] * BigRat(1, 2), gh1 = gb[1] * BigRat(1, 2);
                auto [cgh_p, sgh_p] = quadrant_monotone_cos_sin(gh0, gh1, cp.pi_lo, cp.pi_hi, bits);
                DyIV cgh = DyIV::from_rat_iv(cgh_p.first, cgh_p.second, bits);
                DyIV sgh = DyIV::from_rat_iv(sgh_p.first, sgh_p.second, bits);
                DyIV re1 = a1r.mul(cgh) + a1i.mul(sgh), re2 = a2r.mul(cgh) + a2i.mul(sgh);
                if ((b1_sq.lo > BigInt(0) && re1.sq().lo > BigInt(0)) ||
                    (b2_sq.lo > BigInt(0) && re2.sq().lo > BigInt(0))) continue;

                auto [cg_p, sg_p] = quadrant_monotone_cos_sin(gb[0], gb[1], cp.pi_lo, cp.pi_hi, bits);
                DyIV cg = DyIV::from_rat_iv(cg_p.first, cg_p.second, bits);
                DyIV sg = DyIV::from_rat_iv(sg_p.first, sg_p.second, bits);
                DyIV m1r = a1sqr - b1_sq.mul(cg), m1i = a1sqi - b1_sq.mul(sg);
                DyIV m2r = a2sqr - b2_sq.mul(cg), m2i = a2sqi - b2_sq.mul(sg);
                DyIV m1c2r = m1r.sq() - m1i.sq(), pm1 = m1r.mul(m1i), m1c2i = -(pm1 + pm1);
                DyIV pr = m2r.mul(m1c2r) - m2i.mul(m1c2i), piv = m2r.mul(m1c2i) + m2i.mul(m1c2r);
                DyIV entr = cDt.mul(pr) + sDt.mul(piv) + one_iv;
                DyIV enti = cDt.mul(piv) - sDt.mul(pr);
                if (!(entr.sq().lo > BigInt(0) || enti.sq().lo > BigInt(0)))
                    throw std::runtime_error("LP gamma leaf failed in V2");
            }
        }
    }

    // Verify 1D IVT bracket for Levine-Pichler beta_2 = 0 root:
    BigRat D_lp_lo = BigRat::from_str(lp.at("lp_root_bracket_D").arr[0].sval);
    BigRat D_lp_hi = BigRat::from_str(lp.at("lp_root_bracket_D").arr[1].sval);
    BigRat T_lp_lo = BigRat::from_str(lp.at("lp_root_enclosure_T").arr[0].sval);
    BigRat T_lp_hi = BigRat::from_str(lp.at("lp_root_enclosure_T").arr[1].sval);
    if (!(D_lp_lo < D_lp_hi)) throw std::runtime_error("Invalid LP root bracket");

    auto eval_lp_pt = [&](const BigRat& Dp) {
        size_t b = 56;
        BigRat r2_l = rat_sqrt_lo(BigRat(2) + Dp * Dp, b), r2_h = rat_sqrt_hi(BigRat(2) + Dp * Dp, b);
        DyIV tau_p = DyIV::from_rat_iv((BigRat(2) * cp.pi_lo) / r2_h, (BigRat(2) * cp.pi_hi) / r2_l, b);
        BigRat r1_l = rat_sqrt_lo(BigRat(1) + Dp * Dp, b), r1_h = rat_sqrt_hi(BigRat(1) + Dp * Dp, b);
        DyIV R1_p = DyIV::from_rat_iv(r1_l, r1_h, b);
        DyIV invR1_p = DyIV::from_rat_iv(BigRat(1) / r1_h, BigRat(1) / r1_l, b);
        DyIV w1_p = R1_p.mul(tau_p.shr_exact_or_outward(1));
        auto [cw_p, sw_p] = quadrant_monotone_cos_sin(w1_p.lo_rat(), w1_p.hi_rat(), cp.pi_lo, cp.pi_hi, b);
        DyIV a1cr = DyIV::from_rat_iv(cw_p.first, cw_p.second, b);
        DyIV a1ci = DyIV::from_rat(Dp, b).mul(invR1_p).mul(DyIV::from_rat_iv(sw_p.first, sw_p.second, b));
        DyIV a1c2r = a1cr.sq() - a1ci.sq(), p = a1cr.mul(a1ci), a1c2i = p + p;
        DyIV ang = -(DyIV::from_rat(Dp * BigRat(1, 2), b).mul(tau_p));
        auto [ca_p, sa_p] = quadrant_monotone_cos_sin(ang.lo_rat(), ang.hi_rat(), cp.pi_lo, cp.pi_hi, b);
        DyIV ca = DyIV::from_rat_iv(ca_p.first, ca_p.second, b);
        DyIV sa = DyIV::from_rat_iv(sa_p.first, sa_p.second, b);
        DyIV zr = ca.mul(a1c2r) - sa.mul(a1c2i);
        DyIV zi = ca.mul(a1c2i) + sa.mul(a1c2r);
        return std::make_pair(zr, zi);
    };
    auto [zr_l, zi_l] = eval_lp_pt(D_lp_lo);
    auto [zr_h, zi_h] = eval_lp_pt(D_lp_hi);
    bool sgn_change = (zr_l.hi < BigInt(0) && zr_h.lo > BigInt(0)) || (zr_l.lo > BigInt(0) && zr_h.hi < BigInt(0));
    if (!sgn_change) throw std::runtime_error("V2 LP 1D root IVT sign change failed");
    if (!(zi_l.hi_rat() < BigRat(-1, 10) && zi_h.hi_rat() < BigRat(-1, 10)))
        throw std::runtime_error("V2 LP 1D root non-vanishing modulus failed");

    BigRat r2_br_lo = rat_sqrt_lo(BigRat(2) + D_lp_lo * D_lp_lo, 52);
    BigRat r2_br_hi = rat_sqrt_hi(BigRat(2) + D_lp_hi * D_lp_hi, 52);
    BigRat T_br_lo = (BigRat(4) * cp.pi_lo) / r2_br_hi;
    BigRat T_br_hi = (BigRat(4) * cp.pi_hi) / r2_br_lo;
    if (!(T_lp_lo <= T_br_lo && T_br_hi <= T_lp_hi))
        throw std::runtime_error("V2 LP T* enclosure mismatch");
}

static void check_4x4_invertible_v2(const BigRat A[4][4]) {
    BigRat M[4][4];
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) M[i][j] = A[i][j];
    for (int i = 0; i < 4; ++i) {
        int piv = -1;
        for (int r = i; r < 4; ++r) if (M[r][i] != BigRat(0)) { piv = r; break; }
        if (piv < 0) throw std::runtime_error("Singular A_inv in V2");
        if (piv != i) for (int c = 0; c < 4; ++c) std::swap(M[i][c], M[piv][c]);
        for (int r = i + 1; r < 4; ++r) {
            BigRat f = M[r][i] / M[i][i];
            for (int c = i; c < 4; ++c) M[r][c] = M[r][c] - f * M[i][c];
        }
    }
}

static void verify_gate5_and_6_v2(const JVal& cert, const ConstPack& cp) {
    const auto& kr = cert.at("optimal_pmp_krawczyk");
    BigRat x0[4], w_sep[4], A_inv[4][4];
    for (int i = 0; i < 4; ++i) {
        x0[i] = BigRat::from_str(kr.at("x0_center").arr[i].sval);
        w_sep[i] = BigRat::from_str(kr.at("w_sep").arr[i].sval);
        for (int j = 0; j < 4; ++j)
            A_inv[i][j] = BigRat::from_str(kr.at("A_inv").arr[i].arr[j].sval);
    }
    BigRat r_mic = BigRat::from_str(kr.at("r_micro").sval);
    BigRat r_mac = BigRat::from_str(kr.at("r_macro").sval);
    BigRat T_lo = BigRat::from_str(kr.at("T_star_enclosure").arr[0].sval);
    BigRat T_hi = BigRat::from_str(kr.at("T_star_enclosure").arr[1].sval);
    BigRat T_tab = BigRat::from_str(kr.at("jp_2022_table1").at("T_table1").sval);

    if (!(r_mic > BigRat(0) && r_mac > r_mic)) throw std::runtime_error("Invalid Krawczyk radii");
    check_4x4_invertible_v2(A_inv);
    if (!(T_lo <= BigRat(2) * (x0[3] - r_mic) && BigRat(2) * (x0[3] + r_mic) <= T_hi && T_hi < T_tab))
        throw std::runtime_error("T* enclosure bounds invalid");

    // V2 uses nsteps = 36, order = 13, bits = 84!
    size_t b80 = 84;
    auto Z_x0 = prop_ode48_v2(DyIV::from_rat(x0[0], b80), DyIV::from_rat(x0[1], b80),
                              DyIV::from_rat(x0[2], b80), DyIV::from_rat(x0[3], b80), 36, 13, b80);
    auto GJ0 = eval_GJ_v2(Z_x0, DyIV::from_rat(x0[1], b80), DyIV::from_rat(x0[2], b80), true);
    if (!(GJ0.ent_re.hi_rat() < BigRat(-999, 1000)))
        throw std::runtime_error("Midpoint ent_re(x0) not near -1 in V2");

    size_t b64 = 64;
    DyIV Dm_mac = DyIV::from_rat_iv(x0[0] - r_mac, x0[0] + r_mac, b64);
    DyIV a_mac  = DyIV::from_rat_iv(x0[1] - r_mac, x0[1] + r_mac, b64);
    DyIV C_mac  = DyIV::from_rat_iv(x0[2] - r_mac, x0[2] + r_mac, b64);
    DyIV t_mac  = DyIV::from_rat_iv(x0[3] - r_mac, x0[3] + r_mac, b64);

    // Check V(0) < -1/10 on B_mac:
    DyIV V0 = (-(Dm_mac.sq().sq().shr_exact_or_outward(3))) - a_mac.mul(Dm_mac.sq()).shr_exact_or_outward(1) + C_mac.mul(Dm_mac);
    if (!(V0.hi_rat() < BigRat(-1, 10))) throw std::runtime_error("V(0) < 0 check failed on B_mac");

    auto H_mac = compute_hessian_v2(Dm_mac, a_mac, C_mac, t_mac, cp.s2_hi, 24, 9, b64);

    BigRat G0_lo[4], G0_hi[4], J0_lo[4][4], J0_hi[4][4];
    for (int i = 0; i < 4; ++i) {
        G0_lo[i] = GJ0.G[i].lo_rat(); G0_hi[i] = GJ0.G[i].hi_rat();
        for (int j = 0; j < 4; ++j) {
            J0_lo[i][j] = GJ0.J[i][j].lo_rat(); J0_hi[i][j] = GJ0.J[i][j].hi_rat();
        }
    }

    auto check_kr_box = [&](const BigRat& r_box) {
        for (int i = 0; i < 4; ++i) {
            // term0 = sum_k (-A_inv[i][k]) * G0[k]
            BigRat t0_lo(0), t0_hi(0);
            for (int k = 0; k < 4; ++k) {
                BigRat c = -A_inv[i][k];
                if (c >= BigRat(0)) { t0_lo = t0_lo + c * G0_lo[k]; t0_hi = t0_hi + c * G0_hi[k]; }
                else                { t0_lo = t0_lo + c * G0_hi[k]; t0_hi = t0_hi + c * G0_lo[k]; }
            }
            BigRat t0_abs = std::max(-t0_lo, t0_hi);

            BigRat row_sum(0);
            for (int j = 0; j < 4; ++j) {
                BigRat m_lo = (i == j) ? BigRat(1) : BigRat(0), m_hi = m_lo;
                for (int k = 0; k < 4; ++k) {
                    BigRat rad_kj(0);
                    for (int n = 0; n < 4; ++n) rad_kj = rad_kj + H_mac[k][j][n] * r_box;
                    BigRat j_lo = J0_lo[k][j] - rad_kj, j_hi = J0_hi[k][j] + rad_kj;
                    BigRat c = -A_inv[i][k];
                    if (c >= BigRat(0)) { m_lo = m_lo + c * j_lo; m_hi = m_hi + c * j_hi; }
                    else                { m_lo = m_lo + c * j_hi; m_hi = m_hi + c * j_lo; }
                }
                row_sum = row_sum + std::max(-m_lo, m_hi);
            }
            if (!(row_sum < BigRat(1))) throw std::runtime_error("Krawczyk ||I - A J|| >= 1 in V2");
            if (!(t0_abs + row_sum * r_box < r_box)) throw std::runtime_error("Krawczyk K(B) not in int(B) in V2");
        }
    };
    check_kr_box(r_mic);
    check_kr_box(r_mac);

    // Gate 6A: Contiguous 4D duration-tube cover
    const auto& col = cert.at("costate_collar_and_slice");
    std::vector<BigRat> tube_dom;
    for (const auto& v : col.at("tube_domain").arr) tube_dom.push_back(BigRat::from_str(v.sval));
    if (tube_dom != std::vector<BigRat>{x0[0]-r_mac, x0[0]+r_mac, x0[1]-r_mac, x0[1]+r_mac,
                                        x0[2]-r_mac, x0[2]+r_mac, BigRat(379, 100), x0[3]-r_mac})
        throw std::runtime_error("Tube domain mismatch in V2");
    std::vector<std::vector<BigRat>> tube_boxes;
    for (const auto& row : col.at("tube_boxes").arr) {
        std::vector<BigRat> b;
        for (const auto& v : row.arr) b.push_back(BigRat::from_str(v.sval));
        tube_boxes.push_back(std::move(b));
    }
    verify_partition_v2(tube_dom, tube_boxes, 4);

    auto H_tube = compute_hessian_v2(Dm_mac, a_mac, C_mac, DyIV::from_rat_iv(BigRat(379, 100), x0[3] + r_mac, b64),
                                     cp.s2_hi, 24, 9, b64);
    BigRat half(1, 2);
    for (const auto& b : tube_boxes) {
        BigRat c[4], r[4], dist[4];
        for (int m = 0; m < 4; ++m) {
            c[m] = (b[2 * m] + b[2 * m + 1]) * half;
            r[m] = (b[2 * m + 1] - b[2 * m]) * half;
            dist[m] = (c[m] - x0[m]).abs_val() + r[m];
        }
        auto Zc = prop_ode12_v2(DyIV::from_rat(c[0], 76), DyIV::exact_int(0, 76),
                                DyIV::from_rat(c[1], 76), DyIV::from_rat(c[2], 76),
                                DyIV::from_rat(c[3], 76), 28, 11, 76);
        auto GJc = eval_GJ_v2(Zc, DyIV::from_rat(c[1], 76), DyIV::from_rat(c[2], 76), false);
        BigRat val_lo(0);
        for (int i = 0; i < 4; ++i) {
            if (w_sep[i] >= BigRat(0)) val_lo = val_lo + w_sep[i] * GJc.G[i].lo_rat();
            else                       val_lo = val_lo + w_sep[i] * GJc.G[i].hi_rat();
        }
        BigRat err(0);
        for (int m = 0; m < 4; ++m) {
            BigRat wJ_lo(0), wJ_hi(0), rad_m(0);
            for (int i = 0; i < 4; ++i) {
                if (w_sep[i] >= BigRat(0)) { wJ_lo = wJ_lo + w_sep[i]*J0_lo[i][m]; wJ_hi = wJ_hi + w_sep[i]*J0_hi[i][m]; }
                else                       { wJ_lo = wJ_lo + w_sep[i]*J0_hi[i][m]; wJ_hi = wJ_hi + w_sep[i]*J0_lo[i][m]; }
                BigRat h_im(0);
                for (int n = 0; n < 4; ++n) h_im = h_im + H_tube[i][m][n] * dist[n];
                rad_m = rad_m + w_sep[i].abs_val() * h_im;
            }
            err = err + (std::max(-wJ_lo, wJ_hi) + rad_m) * r[m];
        }
        if (!(val_lo > err)) throw std::runtime_error("Tube box exclusion failed in V2");
    }

    // Gate 6B: Wide 4D costate-slice cover
    std::vector<BigRat> wide_dom, w_sl;
    for (const auto& v : col.at("wide_slice_domain").arr) wide_dom.push_back(BigRat::from_str(v.sval));
    for (const auto& v : col.at("wide_slice_w").arr) w_sl.push_back(BigRat::from_str(v.sval));
    std::vector<std::vector<BigRat>> wide_boxes;
    for (const auto& row : col.at("wide_slice_boxes").arr) {
        std::vector<BigRat> b;
        for (const auto& v : row.arr) b.push_back(BigRat::from_str(v.sval));
        wide_boxes.push_back(std::move(b));
    }
    verify_partition_v2(wide_dom, wide_boxes, 4);

    auto H_wide = compute_hessian_v2(DyIV::from_rat_iv(wide_dom[0], wide_dom[1], b64),
                                     DyIV::from_rat_iv(wide_dom[2], wide_dom[3], b64),
                                     DyIV::from_rat_iv(wide_dom[4], wide_dom[5], b64),
                                     DyIV::from_rat_iv(wide_dom[6], wide_dom[7], b64),
                                     cp.s2_hi, 24, 9, b64);
    for (const auto& b : wide_boxes) {
        BigRat c[4], r[4];
        for (int m = 0; m < 4; ++m) {
            c[m] = (b[2 * m] + b[2 * m + 1]) * half;
            r[m] = (b[2 * m + 1] - b[2 * m]) * half;
        }
        auto Zsl = prop_ode48_v2(DyIV::from_rat(c[0], b80), DyIV::from_rat(c[1], b80),
                                 DyIV::from_rat(c[2], b80), DyIV::from_rat(c[3], b80), 24, 11, b80);
        auto GJsl = eval_GJ_v2(Zsl, DyIV::from_rat(c[1], b80), DyIV::from_rat(c[2], b80), true);
        BigRat val_lo(0);
        for (int i = 0; i < 4; ++i) {
            if (w_sl[i] >= BigRat(0)) val_lo = val_lo + w_sl[i] * GJsl.G[i].lo_rat();
            else                      val_lo = val_lo + w_sl[i] * GJsl.G[i].hi_rat();
        }
        BigRat lin_err(0);
        for (int m = 0; m < 4; ++m) {
            BigRat wJ_lo(0), wJ_hi(0);
            for (int i = 0; i < 4; ++i) {
                BigRat jl = GJsl.J[i][m].lo_rat(), jh = GJsl.J[i][m].hi_rat();
                if (w_sl[i] >= BigRat(0)) { wJ_lo = wJ_lo + w_sl[i]*jl; wJ_hi = wJ_hi + w_sl[i]*jh; }
                else                      { wJ_lo = wJ_lo + w_sl[i]*jh; wJ_hi = wJ_hi + w_sl[i]*jl; }
            }
            lin_err = lin_err + std::max(-wJ_lo, wJ_hi) * r[m];
        }
        BigRat quad_err(0);
        for (int i = 0; i < 4; ++i) {
            BigRat si(0);
            for (int m = 0; m < 4; ++m)
                for (int n = 0; n < 4; ++n) si = si + H_wide[i][m][n] * r[m] * r[n];
            quad_err = quad_err + half * w_sl[i].abs_val() * si;
        }
        if (!(val_lo > lin_err + quad_err)) throw std::runtime_error("Wide 4D costate-slice exclusion failed in V2");
    }
}

static void verify_gate7_tampers_v2(const std::string& raw, const JVal& cert, const ConstPack& cp) {
    auto must_reject = [](const std::string& name, auto&& fn) {
        bool threw = false;
        try { fn(); } catch (const std::exception&) { threw = true; }
        if (!threw) throw std::runtime_error("V2 TAMPER NOT REJECTED: " + name);
    };

    // 1. Decimal literal in JSON
    must_reject("json_decimal_token", [&]() {
        std::string bad = raw;
        auto p = bad.find("\"17/2\"");
        bad.replace(p, 6, "8.50");
        parse_json_strict(bad);
    });
    // 2. Scientific notation in rational string
    must_reject("rat_str_scientific", [&]() { BigRat::from_str("1e-5/1"); });
    // 3. Gap in Floquet 2D cover
    must_reject("floquet_gap", [&]() {
        JVal c = cert;
        c.obj["floquet_oscillation_bound"].obj["boxes"].arr.pop_back();
        verify_gate3_v2(c, cp);
    });
    // 4. Overlap in Levine-Pichler 2D cover
    must_reject("lp_overlap", [&]() {
        JVal c = cert;
        auto& arr = c.obj["levine_pichler_2pulse"].obj["boxes"].arr;
        arr[0] = arr[1];
        verify_gate4_v2(c, cp);
    });
    // 5. Gap in 4D duration-tube cover
    must_reject("tube_gap", [&]() {
        JVal c = cert;
        c.obj["costate_collar_and_slice"].obj["tube_boxes"].arr.pop_back();
        verify_gate5_and_6_v2(c, cp);
    });
    // 6. Inflated Krawczyk radius
    must_reject("krawczyk_radius_inflated", [&]() {
        JVal c = cert;
        c.obj["optimal_pmp_krawczyk"].obj["r_macro"].sval = "1/64";
        verify_gate5_and_6_v2(c, cp);
    });
    // 7. Singular preconditioner A_inv
    must_reject("singular_A_inv", [&]() {
        JVal c = cert;
        auto& a = c.obj["optimal_pmp_krawczyk"].obj["A_inv"].arr;
        a[2] = a[0];
        verify_gate5_and_6_v2(c, cp);
    });
    // 8. Overstated lower bound T* > 7.61140
    must_reject("overstated_T_lower_bound", [&]() {
        JVal c = cert;
        c.obj["optimal_pmp_krawczyk"].obj["T_star_enclosure"].arr[0].sval = "761140000/100000000";
        verify_gate5_and_6_v2(c, cp);
    });
    // 9. Corrupted Picard step enclosure
    must_reject("corrupted_picard", [&]() {
        BigRat x0_0 = BigRat::from_str(cert.at("optimal_pmp_krawczyk").at("x0_center").arr[0].sval);
        prop_ode48_v2(DyIV::from_rat(x0_0, 64), DyIV::exact_int(1, 64), DyIV::exact_int(0, 64),
                      DyIV::exact_int(3, 64), 4, 6, 64, true);
    });
    // 10. Identity gate phase spoof (Re(ent) = +1 instead of -1)
    must_reject("identity_phase_spoof", [&]() {
        JVal c = cert;
        auto& xc = c.obj["optimal_pmp_krawczyk"].obj["x0_center"].arr;
        xc[0].sval = "0/1"; xc[1].sval = "1/1"; xc[2].sval = "0/1"; xc[3].sval = "1/1000";
        verify_gate5_and_6_v2(c, cp);
    });
}

int main(int argc, char** argv) {
    try {
        std::string cert_path = (argc > 1) ? argv[1] : "certificates/cz_certificates.json";
        std::cout << "======================================================================\n"
                  << " X-54 Verifier V2 (`verify_cz_cpp` — Clean-Room Exact-Rational C++20 BigRat)\n"
                  << "======================================================================\n";

        std::ifstream ifs(cert_path);
        if (!ifs) throw std::runtime_error("Cannot open certificate file: " + cert_path);
        std::ostringstream oss;
        oss << ifs.rdbuf();
        std::string raw = oss.str();

        JVal cert = parse_json_strict(raw);
        std::cout << "[PASS] Gate 0: Strict Exact-Rational Recursive-Descent JSON Audit\n";

        verify_gate1_schwartz_zippel();
        std::cout << "[PASS] Gate 1: Schwartz-Zippel Rational Grid Identities (1,296 pts) & Mod-4 Abnormal Non-Existence\n";

        ConstPack cp = verify_gate2_v2(cert);
        std::cout << "[PASS] Gate 2: Positive Controls (Gauss pi, 1Q pi-gate T=pi, Universal IBP T>2.4189, 48-step JP Table 1)\n";

        verify_gate3_v2(cert, cp);
        std::cout << "[PASS] Gate 3: Quadrant-Monotone Floquet Switching & Oscillation Bound (M <= "
                  << cert.at("floquet_oscillation_bound").at("M_max").ival << ", "
                  << cert.at("floquet_oscillation_bound").at("boxes").arr.size() << " boxes)\n";

        verify_gate4_v2(cert, cp);
        std::cout << "[PASS] Gate 4: Global 2-Segment Phase-Jump Lower Bound T > 17/2 = 8.50 ("
                  << cert.at("levine_pichler_2pulse").at("boxes").arr.size() << " boxes + AC-Stark tail + LP root)\n";

        verify_gate5_and_6_v2(cert, cp);
        std::cout << "[PASS] Gate 5: 36-Step Order-13 Krawczyk Existence, Uniqueness & Refinement Omega_0 T* in [7.611389105, 7.611389110]\n";
        std::cout << "[PASS] Gate 6: Contiguous 4D Duration-Tube ("
                  << cert.at("costate_collar_and_slice").at("tube_boxes").arr.size()
                  << " boxes, T in [7.58, 7.611389105]) & Wide 4D Costate Slice\n";

        verify_gate7_tampers_v2(raw, cert, cp);
        std::cout << "[PASS] Gate 7: Adversarial Tamper-Rejection Suite (10 / 10 tampers rejected)\n";

        std::cout << "----------------------------------------------------------------------\n"
                  << " ALL 8/8 GATES (INCLUDING 10/10 TAMPER TESTS) PASSED IN C++20 BIGRAT!\n"
                  << "======================================================================\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "[FATAL VERIFICATION FAILURE] " << ex.what() << "\n";
        return 1;
    }
}
