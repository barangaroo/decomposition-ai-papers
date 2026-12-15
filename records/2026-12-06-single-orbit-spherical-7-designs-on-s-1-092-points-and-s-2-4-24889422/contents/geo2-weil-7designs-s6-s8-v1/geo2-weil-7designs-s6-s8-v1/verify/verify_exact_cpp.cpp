// INDEPENDENT CLEAN-ROOM ZERO-FLOAT VERIFIER #2 (Standalone C++17, ZERO external libs).
//
// ZERO floating-point types or headers anywhere (no float, double, long double, cmath).
// Compiles cleanly with: clang++ -O3 -std=c++17 -Wall -Wextra -Werror verify_exact_cpp.cpp -o verify_exact_cpp
//
// Independently verifies ALL 5 exact algebraic Weil spherical design certificates:
//   1. Exact Weil representation rho_p: PSL_2(F_p) -> SO((p+1)/2) in Q(zeta_p)[i] for p = 5, 13, 17:
//      orthogonality, Steinberg presentation relations, d(iota) = eps_p * J, faithfulness (|G|=p(p^2-1)/2).
//   2. EXACT SYMBOLIC REPRODUCING-KERNEL IDENTITY (ZERO intervals, ZERO floats!):
//      Directly sums K_{2k}^G(x, y) = (1/|G|) sum_{g in G} ||x||^{2k}||y||^{2k} C_{2k}^{(d/2-1)}(<x, rho_p(g) y>/(||x||||y||))
//      over ALL |G| exact cyclotomic matrices in Z[zeta_p]/(Phi_p) on a certified unisolvent grid Y
//      (det(V) != 0 mod 1000003 => det(V) != 0 in Q!), verifying:
//        - All zeta_p cancel identically to exact rationals;
//        - K_2^G == 0 (and K_4^G == K_8^G == 0 at p=5);
//        - Exact PSD projection identity K_{2k}^G(x, y) == sum_{i,j} A_{ij} I_{2k,i}(x) I_{2k,j}(y)
//          IDENTICALLY in Q[x, y] (checking G_{a,b} == (H^T A H)_{a,b} for all a=1..N, b=1..r AND
//          diagonal G_{a,a} == (H^T A H)_{a,a} for all a=1..N, which by Cauchy-Schwarz on the PSD
//          residual kernel proves K_{2k}^G == sum A_{ij} I_i I_j identically!).
//   3. Exact symbolic number-field verification for p=5 in Q[t]/(P_6) and p=13 in Q[e1]/(P_48):
//      I_4 = I_{6,1} = I_{6,2} = D^2 - disc = Q_24(u_sym) == 0 IDENTICALLY in Q[e1]/(P_48)!
//   4. Pure-BigRat exact Krawczyk contraction K(B) subset int(B) (kappa < 1, delta + kappa*r < r)
//      proving exact real algebraic root existence & uniqueness for ALL orbits/pairs/triples.
//   5. Pure-BigRat exact pairwise separation |<u, rho_p(g) w>| < 999/1000 across ALL |G|/2 coset
//      representatives on the entire Krawczyk box B using certified pure-BigRat Taylor intervals
//      for pi, cos(2*pi*k/p), sin(2*pi*k/p), and sqrt(p), proving exact cardinalities (60, 1092,
//      2448, 2184, 7344) with ZERO collisions!

#include <algorithm>
#include <array>
#include <cassert>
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

// =============================================================================
// 1. Self-Contained Exact BigInt (base 10^9) and BigRat (Zero Floats!)
// =============================================================================

struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d; // little-endian base 10^9

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) { sign = 0; return; }
        uint64_t uv;
        if (v < 0) { sign = -1; uv = static_cast<uint64_t>(-(v + 1)) + 1ULL; }
        else { sign = 1; uv = static_cast<uint64_t>(v); }
        while (uv > 0) { d.push_back(static_cast<uint32_t>(uv % BASE)); uv /= BASE; }
    }
    static BigInt from_i128(__int128 v) {
        BigInt r;
        if (v == 0) return r;
        unsigned __int128 uv;
        if (v < 0) { r.sign = -1; uv = static_cast<unsigned __int128>(-(v + 1)) + 1; }
        else { r.sign = 1; uv = static_cast<unsigned __int128>(v); }
        while (uv > 0) { r.d.push_back(static_cast<uint32_t>(uv % BASE)); uv /= BASE; }
        return r;
    }
    static BigInt from_string(const std::string& s) {
        BigInt r;
        size_t pos = 0;
        while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
        int sg = 1;
        if (pos < s.size() && (s[pos] == '-' || s[pos] == '+')) {
            if (s[pos] == '-') sg = -1;
            ++pos;
        }
        while (pos < s.size() && s[pos] == '0') ++pos;
        if (pos == s.size()) return r;
        r.sign = sg;
        for (size_t end = s.size(); end > pos; ) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t chunk = 0;
            for (size_t i = start; i < end; ++i) {
                if (!std::isdigit(static_cast<unsigned char>(s[i])))
                    throw std::runtime_error("Invalid digit in BigInt: " + s);
                chunk = chunk * 10U + static_cast<uint32_t>(s[i] - '0');
            }
            r.d.push_back(chunk);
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
    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            if (s >= BASE) { r.d[i] = static_cast<uint32_t>(s - BASE); carry = 1; }
            else { r.d[i] = static_cast<uint32_t>(s); carry = 0; }
        }
        if (carry) r.d.push_back(1);
        r.sign = r.d.empty() ? 0 : 1;
        return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) { // requires |a| >= |b|
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t s = static_cast<int64_t>(a.d[i]) - (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0) - borrow;
            if (s < 0) { s += BASE; borrow = 1; } else { borrow = 0; }
            r.d[i] = static_cast<uint32_t>(s);
        }
        r.sign = 1;
        r.trim();
        return r;
    }
    friend int cmp(const BigInt& a, const BigInt& b) {
        if (a.sign != b.sign) return a.sign < b.sign ? -1 : 1;
        if (a.sign == 0) return 0;
        return a.sign * cmp_abs(a, b);
    }
    bool operator==(const BigInt& o) const { return sign == o.sign && d == o.d; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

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
    static void divmod_abs(const BigInt& a, const BigInt& b, BigInt& q, BigInt& r) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) { q = BigInt(0); r = a.abs(); return; }
        if (c == 0) { q = BigInt(1); r = BigInt(0); return; }
        if (b.d.size() == 1) {
            uint64_t bv = b.d[0];
            q.d.assign(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0; ) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / bv);
                rem = cur % bv;
            }
            q.sign = 1; q.trim();
            r = BigInt(static_cast<int64_t>(rem));
            return;
        }
        // Knuth Algorithm D (normalized)
        uint32_t norm = BASE / (b.d.back() + 1U);
        BigInt u = a.abs() * BigInt(static_cast<int64_t>(norm));
        BigInt v = b.abs() * BigInt(static_cast<int64_t>(norm));
        size_t n = v.d.size();
        size_t m = u.d.size() - n;
        u.d.push_back(0);
        q.d.assign(m + 1, 0);
        for (size_t j = m + 1; j-- > 0; ) {
            uint64_t u2 = static_cast<uint64_t>(u.d[j + n]) * BASE + u.d[j + n - 1];
            uint64_t qhat = u2 / v.d[n - 1];
            uint64_t rhat = u2 % v.d[n - 1];
            while (qhat >= BASE || (qhat * v.d[n - 2] > rhat * BASE + u.d[j + n - 2])) {
                --qhat;
                rhat += v.d[n - 1];
                if (rhat >= BASE) break;
            }
            // Multiply and subtract qhat * v from u[j..j+n]
            int64_t borrow = 0;
            uint64_t carry = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t prod = qhat * v.d[i] + carry;
                carry = prod / BASE;
                uint64_t p_lo = prod % BASE;
                int64_t diff = static_cast<int64_t>(u.d[j + i]) - static_cast<int64_t>(p_lo) - borrow;
                if (diff < 0) { diff += BASE; borrow = 1; } else { borrow = 0; }
                u.d[j + i] = static_cast<uint32_t>(diff);
            }
            int64_t top = static_cast<int64_t>(u.d[j + n]) - static_cast<int64_t>(carry) - borrow;
            if (top < 0) {
                --qhat;
                uint64_t c2 = 0;
                for (size_t i = 0; i < n; ++i) {
                    uint64_t s = static_cast<uint64_t>(u.d[j + i]) + v.d[i] + c2;
                    if (s >= BASE) { u.d[j + i] = static_cast<uint32_t>(s - BASE); c2 = 1; }
                    else { u.d[j + i] = static_cast<uint32_t>(s); c2 = 0; }
                }
                u.d[j + n] = static_cast<uint32_t>(top + static_cast<int64_t>(c2) + BASE);
            } else {
                u.d[j + n] = static_cast<uint32_t>(top);
            }
            q.d[j] = static_cast<uint32_t>(qhat);
        }
        q.sign = 1; q.trim();
        u.d.resize(n);
        u.sign = 1; u.trim();
        BigInt dummy;
        divmod_abs(u, BigInt(static_cast<int64_t>(norm)), r, dummy);
    }
    BigInt operator/(const BigInt& o) const {
        BigInt q, r;
        divmod_abs(*this, o, q, r);
        if (!q.is_zero()) q.sign = sign * o.sign;
        return q;
    }
    BigInt operator%(const BigInt& o) const {
        BigInt q, r;
        divmod_abs(*this, o, q, r);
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
    std::string to_string() const {
        if (sign == 0) return "0";
        std::string s = (sign < 0 ? "-" : "") + std::to_string(d.back());
        for (size_t i = d.size() - 1; i-- > 0; ) {
            std::string chunk = std::to_string(d[i]);
            s += std::string(9 - chunk.size(), '0') + chunk;
        }
        return s;
    }
};

struct BigRat {
    BigInt num;
    BigInt den; // always > 0

    BigRat() : num(0), den(1) {}
    BigRat(int64_t v) : num(v), den(1) {}
    BigRat(const BigInt& n) : num(n), den(1) {}
    BigRat(const BigInt& n, const BigInt& d_) : num(n), den(d_) { norm(); }

    void norm() {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den.sign < 0) { num = -num; den = -den; }
        BigInt g = BigInt::gcd(num, den);
        if (g != BigInt(1)) { num = num / g; den = den / g; }
    }
    static BigRat from_string(const std::string& s) {
        auto slash = s.find('/');
        if (slash == std::string::npos) return BigRat(BigInt::from_string(s), BigInt(1));
        return BigRat(BigInt::from_string(s.substr(0, slash)), BigInt::from_string(s.substr(slash + 1)));
    }
    bool is_zero() const { return num.is_zero(); }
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
        return BigRat(num * o.den, den * o.num);
    }
    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return num * o.den < o.num * den; }
    bool operator<=(const BigRat& o) const { return num * o.den <= o.num * den; }
    bool operator>(const BigRat& o) const { return o < *this; }
    bool operator>=(const BigRat& o) const { return o <= *this; }
    std::string to_string() const {
        if (den == BigInt(1)) return num.to_string();
        return num.to_string() + "/" + den.to_string();
    }
};

struct RatIv {
    BigRat lo, hi;
    RatIv() : lo(0), hi(0) {}
    RatIv(const BigRat& v) : lo(v), hi(v) {}
    RatIv(const BigRat& l, const BigRat& h) : lo(l), hi(h) {
        if (lo > hi) throw std::runtime_error("Inverted RatIv");
    }
    RatIv operator+(const RatIv& o) const { return RatIv(lo + o.lo, hi + o.hi); }
    RatIv operator-(const RatIv& o) const { return RatIv(lo - o.hi, hi - o.lo); }
    RatIv operator-() const { return RatIv(-hi, -lo); }
    RatIv operator*(const RatIv& o) const {
        BigRat p1 = lo * o.lo, p2 = lo * o.hi, p3 = hi * o.lo, p4 = hi * o.hi;
        return RatIv(std::min({p1, p2, p3, p4}), std::max({p1, p2, p3, p4}));
    }
    BigRat abs_hi() const { return std::max(lo.abs(), hi.abs()); }
};

RatIv rativ_div(const RatIv& a, const RatIv& b) {
    if (b.lo <= BigRat(0) && b.hi >= BigRat(0))
        throw std::runtime_error("RatIv division by interval containing zero!");
    BigRat q1 = a.lo / b.lo, q2 = a.lo / b.hi, q3 = a.hi / b.lo, q4 = a.hi / b.hi;
    return RatIv(std::min({q1, q2, q3, q4}), std::max({q1, q2, q3, q4}));
}

RatIv rativ_pow(const RatIv& a, int e) {
    if (e == 0) return RatIv(BigRat(1));
    if (e == 1) return a;
    if (e % 2 == 0) {
        if (a.lo <= BigRat(0) && BigRat(0) <= a.hi) {
            BigRat m = a.abs_hi();
            BigRat r(1);
            for (int i = 0; i < e; ++i) r = r * m;
            return RatIv(BigRat(0), r);
        }
        BigRat p1(1), p2(1);
        for (int i = 0; i < e; ++i) { p1 = p1 * a.lo; p2 = p2 * a.hi; }
        return RatIv(std::min(p1, p2), std::max(p1, p2));
    }
    BigRat p1(1), p2(1);
    for (int i = 0; i < e; ++i) { p1 = p1 * a.lo; p2 = p2 * a.hi; }
    return RatIv(p1, p2);
}

// =============================================================================
// 2. Minimal Strict JSON Parser (Zero External Dependencies!)
// =============================================================================

struct JsonVal {
    enum Type { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } type = J_NULL;
    bool bval = false;
    int64_t ival = 0;
    std::string sval;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
    bool has(const std::string& k) const { return obj.find(k) != obj.end(); }
};

struct JsonParser {
    const std::string& s;
    size_t i = 0;
    void skip_ws() { while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i; }
    JsonVal parse() {
        skip_ws();
        if (i >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        char c = s[i];
        if (c == '{') return parse_obj();
        if (c == '[') return parse_arr();
        if (c == '"') { JsonVal v; v.type = JsonVal::J_STR; v.sval = parse_str(); return v; }
        if (c == 't') { i += 4; JsonVal v; v.type = JsonVal::J_BOOL; v.bval = true; return v; }
        if (c == 'f') { i += 5; JsonVal v; v.type = JsonVal::J_BOOL; v.bval = false; return v; }
        if (c == 'n') { i += 4; return JsonVal(); }
        // Number: read raw token; if integer store ival, else store as string (we ignore float metadata fields!)
        size_t start = i;
        bool is_int = true;
        if (s[i] == '-') ++i;
        while (i < s.size() && (std::isdigit(static_cast<unsigned char>(s[i])) || s[i] == '.' || s[i] == 'e' || s[i] == 'E' || s[i] == '+' || s[i] == '-')) {
            if (s[i] == '.' || s[i] == 'e' || s[i] == 'E') is_int = false;
            ++i;
        }
        std::string tok = s.substr(start, i - start);
        JsonVal v;
        if (is_int) { v.type = JsonVal::J_INT; v.ival = std::stoll(tok); }
        else { v.type = JsonVal::J_STR; v.sval = tok; } // never converted to float!
        return v;
    }
    std::string parse_str() {
        assert(s[i] == '"');
        ++i;
        std::string out;
        while (i < s.size() && s[i] != '"') {
            if (s[i] == '\\') { ++i; out.push_back(s[i++]); }
            else out.push_back(s[i++]);
        }
        assert(i < s.size() && s[i] == '"');
        ++i;
        return out;
    }
    JsonVal parse_arr() {
        ++i;
        JsonVal v; v.type = JsonVal::J_ARR;
        skip_ws();
        if (s[i] == ']') { ++i; return v; }
        while (true) {
            v.arr.push_back(parse());
            skip_ws();
            if (s[i] == ',') { ++i; continue; }
            if (s[i] == ']') { ++i; break; }
            throw std::runtime_error("Expected , or ] in JSON array");
        }
        return v;
    }
    JsonVal parse_obj() {
        ++i;
        JsonVal v; v.type = JsonVal::J_OBJ;
        skip_ws();
        if (s[i] == '}') { ++i; return v; }
        while (true) {
            skip_ws();
            std::string k = parse_str();
            skip_ws();
            if (s[i] != ':') throw std::runtime_error("Expected : in JSON object");
            ++i;
            v.obj[k] = parse();
            skip_ws();
            if (s[i] == ',') { ++i; continue; }
            if (s[i] == '}') { ++i; break; }
            throw std::runtime_error("Expected , or } in JSON object");
        }
        return v;
    }
};

JsonVal load_json(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("Cannot open file: " + path);
    std::ostringstream ss;
    ss << in.rdbuf();
    std::string content = ss.str();
    JsonParser parser{content, 0};
    return parser.parse();
}

// =============================================================================
// 3. Number Theory & Exact Cyclotomic Arithmetic (Z[zeta_p] and Q(zeta_p)[i])
// =============================================================================

int64_t mod_pow(int64_t base, int64_t exp, int64_t mod) {
    int64_t res = 1;
    base = ((base % mod) + mod) % mod;
    while (exp > 0) {
        if (exp & 1) res = (res * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return res;
}

int legendre(int a, int p) {
    a = ((a % p) + p) % p;
    if (a == 0) return 0;
    return mod_pow(a, (p - 1) / 2, p) == 1 ? 1 : -1;
}

int primitive_root(int p) {
    int phi = p - 1;
    std::vector<int> facs;
    int n = phi;
    for (int d = 2; d * d <= n; ++d) {
        if (n % d == 0) { facs.push_back(d); while (n % d == 0) n /= d; }
    }
    if (n > 1) facs.push_back(n);
    for (int g = 2; g < p; ++g) {
        bool ok = true;
        for (int q : facs) if (mod_pow(g, phi / q, p) == 1) { ok = false; break; }
        if (ok) return g;
    }
    throw std::runtime_error("No primitive root");
}

// Exact element of Q(zeta_p) stored as p rationals (mod T^p - 1), canonicalized mod Phi_p(T) on demand!
struct CycloRat {
    int p;
    std::vector<BigRat> c; // length p
    CycloRat(int p_ = 5) : p(p_), c(p_, BigRat(0)) {}
    void canonicalize() {
        // Subtract c[p-1] from all entries so coeff of zeta^{p-1} is 0!
        BigRat top = c[p - 1];
        if (!top.is_zero()) {
            for (int k = 0; k < p; ++k) c[k] = c[k] - top;
        }
    }
    bool is_zero() const {
        for (int k = 1; k < p; ++k) if (c[k] != c[0]) return false;
        return true;
    }
    bool operator==(const CycloRat& o) const {
        BigRat diff0 = c[0] - o.c[0];
        for (int k = 1; k < p; ++k) if ((c[k] - o.c[k]) != diff0) return false;
        return true;
    }
    CycloRat operator+(const CycloRat& o) const {
        CycloRat r(p);
        for (int k = 0; k < p; ++k) r.c[k] = c[k] + o.c[k];
        r.canonicalize();
        return r;
    }
    CycloRat operator-(const CycloRat& o) const {
        CycloRat r(p);
        for (int k = 0; k < p; ++k) r.c[k] = c[k] - o.c[k];
        r.canonicalize();
        return r;
    }
    CycloRat operator-() const {
        CycloRat r(p);
        for (int k = 0; k < p; ++k) r.c[k] = -c[k];
        r.canonicalize();
        return r;
    }
    CycloRat operator*(const CycloRat& o) const {
        CycloRat r(p);
        for (int i = 0; i < p; ++i) {
            if (c[i].is_zero()) continue;
            for (int j = 0; j < p; ++j) {
                if (!o.c[j].is_zero()) r.c[(i + j) % p] = r.c[(i + j) % p] + c[i] * o.c[j];
            }
        }
        r.canonicalize();
        return r;
    }
};

struct CycloC {
    CycloRat re, im;
    CycloC(int p = 5) : re(p), im(p) {}
    CycloC(const CycloRat& r, const CycloRat& i_) : re(r), im(i_) {}
    bool is_zero() const { return re.is_zero() && im.is_zero(); }
    bool operator==(const CycloC& o) const { return re == o.re && im == o.im; }
    CycloC operator+(const CycloC& o) const { return CycloC(re + o.re, im + o.im); }
    CycloC operator-(const CycloC& o) const { return CycloC(re - o.re, im - o.im); }
    CycloC operator-() const { return CycloC(-re, -im); }
    CycloC operator*(const CycloC& o) const {
        return CycloC(re * o.re - im * o.im, re * o.im + im * o.re);
    }
};

using CMat = std::vector<std::vector<CycloC>>;

CMat cmat_mul(const CMat& A, const CMat& B, int p) {
    size_t n = A.size();
    CMat C(n, std::vector<CycloC>(n, CycloC(p)));
    for (size_t i = 0; i < n; ++i)
        for (size_t k = 0; k < n; ++k) {
            if (A[i][k].is_zero()) continue;
            for (size_t j = 0; j < n; ++j)
                if (!B[k][j].is_zero()) C[i][j] = C[i][j] + A[i][k] * B[k][j];
        }
    return C;
}

CMat cmat_T(const CMat& A) {
    size_t n = A.size();
    CMat R(n, std::vector<CycloC>(n, CycloC(A[0][0].re.p)));
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j) R[j][i] = A[i][j];
    return R;
}

bool cmat_eq(const CMat& A, const CMat& B) {
    for (size_t i = 0; i < A.size(); ++i)
        for (size_t j = 0; j < A.size(); ++j)
            if (!(A[i][j] == B[i][j])) return false;
    return true;
}

struct WeilSetup {
    int p, d, m, g_prim, iota, eps_p;
    std::vector<std::pair<int, int>> pairs;
    std::map<int, std::pair<int, int>> u_to_slot;
    std::vector<int> r_list; // u_j^2 mod p

    WeilSetup(int p_) : p(p_), d((p_ + 1) / 2), m((p_ - 1) / 4) {
        assert(p % 4 == 1);
        g_prim = primitive_root(p);
        iota = static_cast<int>(mod_pow(g_prim, m, p));
        assert((iota * iota) % p == p - 1);
        eps_p = legendre(iota, p);
        for (int j = 0; j < m; ++j) {
            int r = static_cast<int>(mod_pow(g_prim, j, p));
            int u = std::min(r, p - r);
            int rv = (iota * u) % p;
            int v = std::min(rv, p - rv);
            pairs.push_back({u, v});
            u_to_slot[u] = {j, +1};
            u_to_slot[v] = {j, -1};
            r_list.push_back((u * u) % p);
        }
    }
};

void verify_group_axioms_cpp(int p) {
    WeilSetup ws(p);
    int d = ws.d, m = ws.m;
    auto zeta = [&](int k) {
        CycloRat r(p);
        r.c[((k % p) + p) % p] = BigRat(1);
        r.canonicalize();
        return r;
    };
    CycloRat sqrt_p(p);
    for (int x = 0; x < p; ++x) sqrt_p = sqrt_p + zeta((x * x) % p);
    CycloRat p_rat(p); p_rat.c[0] = BigRat(p); p_rat.canonicalize();
    assert(sqrt_p * sqrt_p == p_rat);
    CycloRat inv_sp(p);
    for (int k = 0; k < p; ++k) inv_sp.c[k] = sqrt_p.c[k] / BigRat(p);
    inv_sp.canonicalize();

    auto rat_c = [&](const CycloRat& r) { return CycloC(r, CycloRat(p)); };
    auto int_c = [&](int v) { CycloRat r(p); r.c[0] = BigRat(v); r.canonicalize(); return rat_c(r); };
    auto cos_c = [&](int k) {
        CycloRat z = zeta(k) + zeta(-k);
        for (int j = 0; j < p; ++j) z.c[j] = z.c[j] / BigRat(2);
        z.canonicalize();
        return CycloC(z, CycloRat(p));
    };
    auto sin_c = [&](int k) {
        CycloRat z = zeta(-k) - zeta(k);
        for (int j = 0; j < p; ++j) z.c[j] = z.c[j] / BigRat(2);
        z.canonicalize();
        return CycloC(CycloRat(p), z);
    };

    CMat I(d, std::vector<CycloC>(d, CycloC(p)));
    for (int i = 0; i < d; ++i) I[i][i] = int_c(1);

    CMat W(d, std::vector<CycloC>(d, CycloC(p)));
    W[0][0] = rat_c(inv_sp);
    CycloRat two_inv_sp = inv_sp + inv_sp;
    for (int j = 0; j < m; ++j) W[0][1 + j] = W[1 + j][0] = rat_c(two_inv_sp);
    for (int j = 0; j < m; ++j) {
        auto [uj, vj] = ws.pairs[j];
        for (int k = 0; k < m; ++k) {
            auto [uk, vk] = ws.pairs[k];
            CycloRat c1 = zeta((2 * uj * uk) % p) + zeta((-2 * uj * uk) % p);
            CycloRat c2 = zeta((2 * uj * vk) % p) + zeta((-2 * uj * vk) % p);
            W[1 + j][1 + k] = rat_c((c1 + c2) * inv_sp);
            W[1 + m + j][1 + m + k] = rat_c((c1 - c2) * inv_sp);
        }
    }

    auto mat_n = [&](int b) {
        b = ((b % p) + p) % p;
        CMat M(d, std::vector<CycloC>(d, CycloC(p)));
        M[0][0] = int_c(1);
        for (int j = 0; j < m; ++j) {
            int e = (b * ws.r_list[j]) % p;
            CycloC cs = cos_c(e), sn = sin_c(e);
            M[1 + j][1 + j] = cs;
            M[1 + m + j][1 + j] = sn;
            M[1 + j][1 + m + j] = -sn;
            M[1 + m + j][1 + m + j] = cs;
        }
        return M;
    };

    auto mat_d = [&](int a) {
        a = ((a % p) + p) % p;
        int ai = static_cast<int>(mod_pow(a, p - 2, p));
        int lg = legendre(a, p);
        CMat M(d, std::vector<CycloC>(d, CycloC(p)));
        M[0][0] = int_c(lg);
        for (int j = 0; j < m; ++j) {
            int y = (ai * ws.pairs[j].first) % p;
            if (y > (p - 1) / 2) y = p - y;
            auto [k_slot, sgn] = ws.u_to_slot.at(y);
            M[1 + k_slot][1 + j] = int_c(lg);
            M[1 + m + k_slot][1 + m + j] = int_c(lg * sgn);
        }
        return M;
    };

    CMat N1 = mat_n(1);
    CMat Dg = mat_d(ws.g_prim);
    CMat Di = mat_d(ws.iota);

    if (!cmat_eq(cmat_mul(W, cmat_T(W), p), I)) throw std::runtime_error("W not orthogonal");
    if (!cmat_eq(cmat_mul(N1, cmat_T(N1), p), I)) throw std::runtime_error("N1 not orthogonal");
    if (!cmat_eq(cmat_mul(Dg, cmat_T(Dg), p), I)) throw std::runtime_error("Dg not orthogonal");
    if (!cmat_eq(cmat_mul(W, W, p), I)) throw std::runtime_error("W^2 != I");
    // Check N1^p == I and (W N1)^3 == I
    CMat Np = I;
    for (int t = 0; t < p; ++t) Np = cmat_mul(Np, N1, p);
    if (!cmat_eq(Np, I)) throw std::runtime_error("N1^p != I");
    CMat WN = cmat_mul(W, N1, p);
    if (!cmat_eq(cmat_mul(cmat_mul(WN, WN, p), WN, p), I)) throw std::runtime_error("(W N1)^3 != I");
    // Check d(iota) == eps_p * J
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j) {
            CycloC want = (i == j) ? int_c(i <= m ? ws.eps_p : -ws.eps_p) : CycloC(p);
            if (!(Di[i][j] == want)) throw std::runtime_error("d(iota) != eps_p * J");
        }
    // Verify ALL Steinberg relations W N(a) W = N(-a^{-1}) W D(a) N(-a^{-1}) for a = 1..p-1!
    for (int a = 1; a < p; ++a) {
        int ai = static_cast<int>(mod_pow(a, p - 2, p));
        CMat lhs = cmat_mul(cmat_mul(W, mat_n(a), p), W, p);
        CMat nm = mat_n((-ai) % p);
        CMat rhs = cmat_mul(cmat_mul(cmat_mul(nm, W, p), mat_d(a), p), nm, p);
        if (!cmat_eq(lhs, rhs)) throw std::runtime_error("Steinberg relation failed!");
    }
    if (cmat_eq(N1, I)) throw std::runtime_error("Trivial rep!");
    std::cout << "  [C++ Layer 1 PASS] p=" << p << ": Exact Weil rep in Q(zeta_" << p
              << ")[i] verified (orthogonality + all " << (p - 1) << " Steinberg relations + d(iota)="
              << ws.eps_p << "*J => |G|=" << (p * (p * p - 1) / 2) << ")\n";
}

// =============================================================================
// 4. EXACT SYMBOLIC REPRODUCING-KERNEL CHECK K_{2k}^G(x, y) == sum A_{ij} I_i(x) I_j(y)
//    Directly summed over ALL |G|/2 coset matrices in exact __int128 Z[zeta_p] (ZERO floats!)
// =============================================================================

static constexpr __int128 I128_SAFE_LIM = (static_cast<__int128>(1) << 118);

inline void check_i128_safe(__int128 x) {
    if (x > I128_SAFE_LIM || x < -I128_SAFE_LIM)
        throw std::runtime_error("__int128 overflow guard triggered!");
}

struct ZCyclo {
    int p;
    __int128 c[17]; // p <= 17
    ZCyclo(int p_ = 5) : p(p_) { for (int i = 0; i < p; ++i) c[i] = 0; }
};

inline ZCyclo zc_mul(const ZCyclo& a, const ZCyclo& b) {
    int p = a.p;
    ZCyclo r(p);
    for (int i = 0; i < p; ++i) {
        __int128 ai = a.c[i];
        if (ai == 0) continue;
        for (int j = 0; j < p; ++j) {
            __int128 bj = b.c[j];
            if (bj != 0) r.c[(i + j) % p] += ai * bj;
        }
    }
    // Canonicalize modulo Phi_p by subtracting c[p-1] so coefficients stay tight!
    __int128 top = r.c[p - 1];
    if (top != 0) {
        for (int i = 0; i < p; ++i) { r.c[i] -= top; check_i128_safe(r.c[i]); }
    }
    return r;
}

inline ZCyclo zc_pow(ZCyclo base, int e) {
    ZCyclo res(base.p);
    res.c[0] = 1;
    while (e > 0) {
        if (e & 1) res = zc_mul(res, base);
        e >>= 1;
        if (e > 0) base = zc_mul(base, base);
    }
    return res;
}

// Build ALL |G|/2 exact Fix(J) block matrices M_fix(g) (cosets G / <d(iota)>):
//   - B_half (size p*m): stored as 2 * M_fix(g) in Z[zeta_p]  (scale factor = 2)
//   - NwB_half (size p^2*m): stored as 4*sqrt(p) * M_fix(g) in Z[zeta_p] (scale factor = 4*sqrt(p))
// Wait: check! In Fix(J) basis (f_0, f_1..f_m):
//   For g = n(b) d(a) in B_half:
//     (2 * M_fix)_{0, 0} = 2*lg
//     (2 * M_fix)_{1+k, 1+j} = lg * (zeta^{b r_k} + zeta^{-b r_k}) where d(a) maps j -> k!
//   For g = n(b1) w n(b2) d(a) in NwB_half:
//     Recall in exact complex Schrodinger model:
//     (w n(b2) d(a))_{0, 0} = (1/sqrt(p)) * lg
//     (w n(b2) d(a))_{0, 1+j} = (1/sqrt(p)) * lg * (zeta^{b2 r_k} + zeta^{-b2 r_k})
//     For row 1+i (i=0..m-1), let A_{i,0} = lg,
//     A_{i, 1+j} = (lg/2) * [ (zeta^{2 u_i u_k} + zeta^{-2 u_i u_k}) zeta^{b2 r_k}
//                           + (zeta^{2 u_i v_k} + zeta^{-2 u_i v_k}) zeta^{-b2 r_k} ],
//     B_{i, 1+j} = conj(A_{i, 1+j}) (zeta -> zeta^{-1}).
//     Then (n(b1) w n(b2) d(a))_{1+i, col} = (1/sqrt(p)) * (zeta^{b1 r_i} A_{i, col} + zeta^{-b1 r_i} B_{i, col})!
//     Wait: check col = 0! For col = 0: A_{i,0} = B_{i,0} = lg, so row 1+i, col 0 is
//     (1/sqrt(p)) * lg * (zeta^{b1 r_i} + zeta^{-b1 r_i})!
//     Multiply EVERYTHING by 2*sqrt(p) (NOT even 4*sqrt(p)!!):
//       (2*sqrt(p) M)_{0, 0}     = 2 * lg
//       (2*sqrt(p) M)_{0, 1+j}   = 2 * lg * (zeta^{b2 r_k} + zeta^{-b2 r_k})
//       (2*sqrt(p) M)_{1+i, 0}   = 2 * lg * (zeta^{b1 r_i} + zeta^{-b1 r_i})
//       (2*sqrt(p) M)_{1+i, 1+j} = lg * [ zeta^{b1 r_i} * (2 A_{i,1+j}) + zeta^{-b1 r_i} * (2 B_{i,1+j}) ]
//       where 2 A_{i, 1+j} = (zeta^{2 u_i u_k} + zeta^{-2 u_i u_k}) zeta^{b2 r_k}
//                          + (zeta^{2 u_i v_k} + zeta^{-2 u_i v_k}) zeta^{-b2 r_k}  in Z[zeta_p]!!
//     WAIT A SECOND! Check norm of row 0 at b2=0, a=1: (2)^2 + m*(4)^2 = 4 + 16m = 4p = (2*sqrt(p))^2! EXACT!!
struct ExactFixGroup {
    int p, d, m, n_sub;
    // B_mats: scale 2; NwB_mats: scale 2*sqrt(p)
    // Stored as flat [mat_idx][row][col] of ZCyclo
    std::vector<std::vector<std::vector<ZCyclo>>> B_mats;
    std::vector<std::vector<std::vector<ZCyclo>>> NwB_mats;

    ExactFixGroup(int p_) : p(p_), d((p_ + 1) / 2), m((p_ - 1) / 4), n_sub(m + 1) {
        WeilSetup ws(p);
        // Coset reps a = g_prim^s mod p for s = 0..m-1
        std::vector<std::vector<int>> perm(m, std::vector<int>(m));
        std::vector<int> lg_s(m);
        for (int s = 0; s < m; ++s) {
            int a = static_cast<int>(mod_pow(ws.g_prim, s, p));
            int ai = static_cast<int>(mod_pow(a, p - 2, p));
            lg_s[s] = legendre(a, p);
            for (int j = 0; j < m; ++j) {
                int y = (ai * ws.pairs[j].first) % p;
                if (y > (p - 1) / 2) y = p - y;
                perm[s][j] = ws.u_to_slot.at(y).first;
            }
        }
        // 1. B_half (size p*m): 2 * M_fix(n(b) d(a))
        for (int b = 0; b < p; ++b) {
            for (int s = 0; s < m; ++s) {
                int lg = lg_s[s];
                std::vector<std::vector<ZCyclo>> M(n_sub, std::vector<ZCyclo>(n_sub, ZCyclo(p)));
                M[0][0].c[0] = 2 * lg;
                for (int j = 0; j < m; ++j) {
                    int k = perm[s][j];
                    int e = (b * ws.r_list[k]) % p;
                    M[1 + k][1 + j].c[e] += lg;
                    M[1 + k][1 + j].c[(p - e) % p] += lg;
                }
                B_mats.push_back(std::move(M));
            }
        }
        // 2. NwB_half (size p^2 * m): 2*sqrt(p) * M_fix(n(b1) w n(b2) d(a))
        for (int b1 = 0; b1 < p; ++b1) {
            for (int b2 = 0; b2 < p; ++b2) {
                for (int s = 0; s < m; ++s) {
                    int lg = lg_s[s];
                    std::vector<std::vector<ZCyclo>> M(n_sub, std::vector<ZCyclo>(n_sub, ZCyclo(p)));
                    M[0][0].c[0] = 2 * lg;
                    for (int j = 0; j < m; ++j) {
                        int k = perm[s][j];
                        int e = (b2 * ws.r_list[k]) % p;
                        M[0][1 + j].c[e] += 2 * lg;
                        M[0][1 + j].c[(p - e) % p] += 2 * lg;
                    }
                    for (int i = 0; i < m; ++i) {
                        int e1 = (b1 * ws.r_list[i]) % p;
                        M[1 + i][0].c[e1] += 2 * lg;
                        M[1 + i][0].c[(p - e1) % p] += 2 * lg;
                        int ui = ws.pairs[i].first;
                        for (int j = 0; j < m; ++j) {
                            int k = perm[s][j];
                            int uk = ws.pairs[k].first;
                            int vk = ws.pairs[k].second;
                            int t1 = (2 * ui * uk) % p;
                            int t2 = (2 * ui * vk) % p;
                            int e2 = (b2 * ws.r_list[k]) % p;
                            // zeta^{e1} * [ (zeta^{t1}+zeta^{-t1})zeta^{e2} + (zeta^{t2}+zeta^{-t2})zeta^{-e2} ]
                            int exps_A[4] = {
                                (t1 + e2) % p, (p - t1 + e2) % p,
                                (t2 + p - e2) % p, (2 * p - t2 - e2) % p
                            };
                            for (int q = 0; q < 4; ++q) {
                                int ep = (e1 + exps_A[q]) % p;
                                int em = (p - e1 + p - exps_A[q]) % p; // conj(A) * zeta^{-e1}
                                M[1 + i][1 + j].c[ep] += lg;
                                M[1 + i][1 + j].c[em] += lg;
                            }
                        }
                    }
                    NwB_mats.push_back(std::move(M));
                }
            }
        }
        assert(static_cast<int>(B_mats.size() + NwB_mats.size()) == p * (p * p - 1) / 4);
    }

    // Compute exact rational moment (1/|G|) sum_{g in G} <x, g y>^{2k} for integer vectors x, y!
    // Verifies ALL zeta_p cancel identically to a pure rational in Q!
    BigRat exact_moment_pair(const std::vector<int>& x, const std::vector<int>& y, int deg) const {
        assert(deg % 2 == 0);
        int k = deg / 2;
        ZCyclo sum_B(p), sum_NwB(p);
        for (const auto& M : B_mats) {
            ZCyclo dot(p);
            for (int i = 0; i < n_sub; ++i) {
                if (x[i] == 0) continue;
                for (int j = 0; j < n_sub; ++j) {
                    if (y[j] == 0) continue;
                    __int128 xy = static_cast<__int128>(x[i]) * y[j];
                    const auto& cell = M[i][j];
                    for (int t = 0; t < p; ++t) if (cell.c[t] != 0) dot.c[t] += xy * cell.c[t];
                }
            }
            ZCyclo pw = zc_pow(dot, deg);
            for (int t = 0; t < p; ++t) { sum_B.c[t] += pw.c[t]; check_i128_safe(sum_B.c[t]); }
        }
        for (const auto& M : NwB_mats) {
            ZCyclo dot(p);
            for (int i = 0; i < n_sub; ++i) {
                if (x[i] == 0) continue;
                for (int j = 0; j < n_sub; ++j) {
                    if (y[j] == 0) continue;
                    __int128 xy = static_cast<__int128>(x[i]) * y[j];
                    const auto& cell = M[i][j];
                    for (int t = 0; t < p; ++t) if (cell.c[t] != 0) dot.c[t] += xy * cell.c[t];
                }
            }
            ZCyclo pw = zc_pow(dot, deg);
            for (int t = 0; t < p; ++t) { sum_NwB.c[t] += pw.c[t]; check_i128_safe(sum_NwB.c[t]); }
        }
        // Combine: sum_B / 2^{2k} + sum_NwB / (2^{2k} * p^k) = (p^k * sum_B + sum_NwB) / (2^{2k} * p^k)
        // Divided by |G|/2 = B_mats.size() + NwB_mats.size()!
        BigInt pk(1);
        for (int i = 0; i < k; ++i) pk = pk * BigInt(p);
        BigInt total_c[17];
        for (int t = 0; t < p; ++t) {
            total_c[t] = pk * BigInt::from_i128(sum_B.c[t]) + BigInt::from_i128(sum_NwB.c[t]);
        }
        // Verify ALL zeta_p cancel identically: total_c[1] == total_c[2] == ... == total_c[p-1]!
        BigInt c_rest = total_c[1];
        for (int t = 2; t < p; ++t) {
            if (total_c[t] != c_rest) {
                throw std::runtime_error("Cyclotomic cancellation FAILED in exact_moment_pair!");
            }
        }
        // Since sum_{t=1}^{p-1} zeta_p^t = -1, value = total_c[0] - c_rest!
        BigInt numer = total_c[0] - c_rest;
        BigInt two_deg(1);
        for (int i = 0; i < deg; ++i) two_deg = two_deg * BigInt(2);
        BigInt denom = BigInt(static_cast<int64_t>(B_mats.size() + NwB_mats.size())) * two_deg * pk;
        return BigRat(numer, denom);
    }

    // Compute exact Gegenbauer reproducing kernel K_{deg}^G(x, y) for integer vectors x, y!
    BigRat exact_gegenbauer_pair(const std::vector<int>& x, const std::vector<int>& y, int deg,
                                 const std::vector<std::pair<int, BigRat>>& geg_coeffs) const {
        int64_t nx2 = 0, ny2 = 0;
        for (int v : x) nx2 += static_cast<int64_t>(v) * v;
        for (int v : y) ny2 += static_cast<int64_t>(v) * v;
        BigInt nxy(nx2); nxy = nxy * BigInt(ny2);
        BigRat tot(0);
        for (const auto& [two_r, c_r] : geg_coeffs) {
            if (c_r.is_zero()) continue;
            BigRat m_val = (two_r == 0) ? BigRat(1) : exact_moment_pair(x, y, two_r);
            BigInt scale(1);
            int p_rem = (deg - two_r) / 2;
            for (int i = 0; i < p_rem; ++i) scale = scale * nxy;
            tot = tot + c_r * BigRat(scale) * m_val;
        }
        return tot;
    }
};

// Exact Gegenbauer polynomial C_n^(lam)(t) = sum_{j} c_j t^j for lam = (d-2)/2
std::vector<std::pair<int, BigRat>> exact_gegenbauer_coeffs(int n, int d) {
    BigRat lam(d - 2, 2);
    std::vector<BigRat> c0 = {BigRat(1)};
    std::vector<BigRat> c1 = {BigRat(0), BigRat(2) * lam};
    if (n == 0) return {{0, BigRat(1)}};
    if (n == 1) return {{1, BigRat(2) * lam}};
    for (int k = 2; k <= n; ++k) {
        std::vector<BigRat> c2(k + 1, BigRat(0));
        BigRat a = BigRat(2) * (BigRat(k) + lam - BigRat(1)) / BigRat(k);
        BigRat b = (BigRat(k) + BigRat(2) * lam - BigRat(2)) / BigRat(k);
        for (int j = 0; j < k; ++j) c2[j + 1] = c2[j + 1] + a * c1[j];
        for (int j = 0; j < k - 1; ++j) c2[j] = c2[j] - b * c0[j];
        c0 = std::move(c1);
        c1 = std::move(c2);
    }
    std::vector<std::pair<int, BigRat>> out;
    for (int j = 0; j <= n; ++j) if (!c1[j].is_zero()) out.push_back({j, c1[j]});
    return out;
}

// Polynomial stored as list of (BigInt coeff, vector<int> exp)
struct IntPoly {
    int deg = 0;
    std::vector<std::pair<BigInt, std::vector<int>>> terms;
};

IntPoly parse_int_poly(const JsonVal& jp, int n_vars, bool require_even_deg = true) {
    IntPoly P;
    P.deg = static_cast<int>(jp.at("deg").ival);
    if (P.deg <= 0 || (require_even_deg && (P.deg % 2 != 0)))
        throw std::runtime_error("Invalid polynomial degree in certificate!");
    const auto& t_arr = jp.at("terms").arr;
    if (t_arr.empty()) throw std::runtime_error("Empty polynomial in certificate!");
    for (const auto& t : t_arr) {
        if (t.arr.size() != 2) throw std::runtime_error("Malformed polynomial term!");
        BigInt c = BigInt::from_string(t.arr[0].sval);
        std::vector<int> exp;
        if (static_cast<int>(t.arr[1].arr.size()) != n_vars)
            throw std::runtime_error("Exponent vector length mismatch in parse_int_poly!");
        int sum_e = 0;
        for (const auto& e : t.arr[1].arr) {
            int ev = static_cast<int>(e.ival);
            if (ev < 0) throw std::runtime_error("Negative exponent in polynomial!");
            sum_e += ev;
            exp.push_back(ev);
        }
        if (sum_e != P.deg) {
            throw std::runtime_error("NON-HOMOGENEOUS POLYNOMIAL REJECTED: sum(exp) != deg!");
        }
        P.terms.push_back({std::move(c), std::move(exp)});
    }
    return P;
}

BigRat eval_int_poly_rat(const IntPoly& P, const std::vector<BigRat>& x) {
    // Fast exact common-denominator evaluation (ZERO intermediate BigInt::gcd calls!):
    // Compute L = lcm of x[i].den, write x[i] = nx[i] / L, then homogeneous poly of degree P.deg
    // equals (sum c * prod nx[i]^exp[i]) / L^{P.deg} (if non-homogeneous, scale by L^{P.deg - sum exp}).
    BigInt L(1);
    for (const auto& v : x) {
        if (!v.is_zero()) {
            BigInt g = BigInt::gcd(L, v.den);
            L = (L / g) * v.den;
        }
    }
    std::vector<BigInt> nx(x.size());
    for (size_t i = 0; i < x.size(); ++i) nx[i] = x[i].is_zero() ? BigInt(0) : x[i].num * (L / x[i].den);
    // Precompute powers nx[i]^e up to P.deg
    std::vector<std::vector<BigInt>> pw(x.size(), std::vector<BigInt>(P.deg + 1, BigInt(1)));
    for (size_t i = 0; i < x.size(); ++i)
        for (int e = 1; e <= P.deg; ++e) pw[i][e] = pw[i][e - 1] * nx[i];
    std::vector<BigInt> Lpw(P.deg + 1, BigInt(1));
    for (int e = 1; e <= P.deg; ++e) Lpw[e] = Lpw[e - 1] * L;
    BigInt acc(0);
    for (const auto& [c, exp] : P.terms) {
        BigInt t = c;
        int sum_e = 0;
        for (size_t i = 0; i < exp.size(); ++i) {
            if (exp[i] > 0) { t = t * pw[i][exp[i]]; sum_e += exp[i]; }
        }
        if (sum_e < P.deg) t = t * Lpw[P.deg - sum_e];
        acc = acc + t;
    }
    return BigRat(acc, Lpw[P.deg]);
}

BigInt eval_int_poly_int(const IntPoly& P, const std::vector<int>& x) {
    BigInt tot(0);
    for (const auto& [c, exp] : P.terms) {
        BigInt t = c;
        for (size_t i = 0; i < exp.size(); ++i) {
            for (int e = 0; e < exp[i]; ++e) t = t * BigInt(x[i]);
        }
        tot = tot + t;
    }
    return tot;
}

// Forward declaration for outward_round_iv (defined in Section 6)
RatIv outward_round_iv(const RatIv& iv, int dec_digits);

RatIv eval_int_poly_iv(const IntPoly& P, const std::vector<RatIv>& box) {
    // Rigorous outward-rounded interval evaluation: precompute box[i]^e outward-rounded to 22 digits
    // (strict superset of exact interval at every step, zero denominator blowup!).
    std::vector<std::vector<RatIv>> pw(box.size(), std::vector<RatIv>(P.deg + 1, RatIv(BigRat(1))));
    for (size_t i = 0; i < box.size(); ++i)
        for (int e = 1; e <= P.deg; ++e) pw[i][e] = outward_round_iv(rativ_pow(box[i], e), 22);
    RatIv tot(BigRat(0));
    for (const auto& [c, exp] : P.terms) {
        RatIv t{BigRat(c)};
        for (size_t i = 0; i < exp.size(); ++i) {
            if (exp[i] > 0) t = outward_round_iv(t * pw[i][exp[i]], 22);
        }
        tot = tot + t;
    }
    return outward_round_iv(tot, 22);
}

std::vector<IntPoly> poly_partials(const IntPoly& P, int n_vars) {
    std::vector<IntPoly> out(n_vars);
    for (int k = 0; k < n_vars; ++k) {
        out[k].deg = P.deg - 1;
        for (const auto& [c, exp] : P.terms) {
            if (exp[k] > 0) {
                std::vector<int> ne = exp;
                ne[k] -= 1;
                out[k].terms.push_back({c * BigInt(exp[k]), std::move(ne)});
            }
        }
    }
    return out;
}

// Generate canonical unisolvent simplex grid Delta_{n_vars, deg} = {alpha in Z>=0^n : sum alpha = deg}
// and prove det(V) != 0 in Q by checking det(V) != 0 mod 1000003!
void gen_simplex_grid(int n_vars, int rem, std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (static_cast<int>(cur.size()) == n_vars - 1) {
        cur.push_back(rem);
        out.push_back(cur);
        cur.pop_back();
        return;
    }
    for (int e = 0; e <= rem; ++e) {
        cur.push_back(e);
        gen_simplex_grid(n_vars, rem - e, cur, out);
        cur.pop_back();
    }
}

void verify_grid_unisolvent_mod(const std::vector<std::vector<int>>& grid, const std::vector<std::vector<int>>& monos) {
    constexpr int64_t MOD = 1000003;
    size_t N = grid.size();
    assert(N == monos.size());
    std::vector<std::vector<int64_t>> M(N, std::vector<int64_t>(N));
    for (size_t a = 0; a < N; ++a) {
        for (size_t b = 0; b < N; ++b) {
            int64_t v = 1;
            for (size_t i = 0; i < grid[a].size(); ++i) {
                if (monos[b][i] > 0) v = (v * mod_pow(grid[a][i], monos[b][i], MOD)) % MOD;
            }
            M[a][b] = v;
        }
    }
    // Gaussian elimination mod MOD
    for (size_t col = 0; col < N; ++col) {
        size_t piv = col;
        while (piv < N && M[piv][col] == 0) ++piv;
        if (piv == N) throw std::runtime_error("Grid Vandermonde matrix singular mod 1000003!");
        std::swap(M[col], M[piv]);
        int64_t inv = mod_pow(M[col][col], MOD - 2, MOD);
        for (size_t row = col + 1; row < N; ++row) {
            if (M[row][col] == 0) continue;
            int64_t fac = (M[row][col] * inv) % MOD;
            for (size_t j = col; j < N; ++j) {
                M[row][j] = (M[row][j] - fac * M[col][j]) % MOD;
                if (M[row][j] < 0) M[row][j] += MOD;
            }
        }
    }
}

// Exact BigRat matrix inversion for tiny r x r matrices (r <= 6)
std::vector<std::vector<BigRat>> invert_rat_mat(std::vector<std::vector<BigRat>> M) {
    size_t n = M.size();
    std::vector<std::vector<BigRat>> Inv(n, std::vector<BigRat>(n, BigRat(0)));
    for (size_t i = 0; i < n; ++i) Inv[i][i] = BigRat(1);
    for (size_t col = 0; col < n; ++col) {
        size_t piv = col;
        while (piv < n && M[piv][col].is_zero()) ++piv;
        if (piv == n) throw std::runtime_error("Singular matrix in invert_rat_mat!");
        std::swap(M[col], M[piv]);
        std::swap(Inv[col], Inv[piv]);
        BigRat d = M[col][col];
        for (size_t j = 0; j < n; ++j) { M[col][j] = M[col][j] / d; Inv[col][j] = Inv[col][j] / d; }
        for (size_t row = 0; row < n; ++row) {
            if (row == col || M[row][col].is_zero()) continue;
            BigRat fac = M[row][col];
            for (size_t j = 0; j < n; ++j) {
                M[row][j] = M[row][j] - fac * M[col][j];
                Inv[row][j] = Inv[row][j] - fac * Inv[col][j];
            }
        }
    }
    return Inv;
}

void verify_reproducing_kernel_identity(const ExactFixGroup& grp, int deg, const std::vector<IntPoly>& deg_polys) {
    int n_sub = grp.n_sub;
    int r = static_cast<int>(deg_polys.size());
    std::vector<std::vector<int>> grid;
    std::vector<int> cur;
    gen_simplex_grid(n_sub, deg, cur, grid);
    // Note: grid IS ALSO the exact list of all degree-deg monomials!
    verify_grid_unisolvent_mod(grid, grid);
    int N = static_cast<int>(grid.size());
    auto geg = exact_gegenbauer_coeffs(deg, grp.d);

    if (r == 0) {
        // Must verify K_{deg}^G(y, y) == 0 for ALL y in grid (PSD => K == 0 identically!)
        for (int a = 0; a < N; ++a) {
            BigRat val = grp.exact_gegenbauer_pair(grid[a], grid[a], deg, geg);
            if (!val.is_zero()) throw std::runtime_error("Expected K_deg == 0 identically, got nonzero!");
        }
        std::cout << "    [Kernel deg=" << deg << "] EXACTLY ZERO identically across all " << N << " unisolvent grid pts!\n";
        return;
    }

    // Evaluate H[i][a] = I_i(grid[a]) (r x N integer matrix)
    std::vector<std::vector<BigRat>> H(r, std::vector<BigRat>(N));
    for (int i = 0; i < r; ++i)
        for (int a = 0; a < N; ++a) H[i][a] = BigRat(eval_int_poly_int(deg_polys[i], grid[a]));

    // Pick r pivot grid indices p_idx[0..r-1] where H_r (r x r) is invertible!
    std::vector<int> piv_idx;
    std::vector<std::vector<BigRat>> basis_rows;
    for (int a = 0; a < N && static_cast<int>(piv_idx.size()) < r; ++a) {
        // Check if column a of H is linearly independent of chosen columns
        std::vector<BigRat> col(r);
        for (int i = 0; i < r; ++i) col[i] = H[i][a];
        // Simple Gaussian elimination test on copy
        auto test = basis_rows;
        test.push_back(col);
        size_t m_r = test.size();
        bool indep = true;
        for (size_t row = 0; row < m_r; ++row) {
            // find first nonzero col in test[row]
            int pcol = -1;
            for (int j = 0; j < r; ++j) if (!test[row][j].is_zero()) { pcol = j; break; }
            if (pcol == -1) { indep = false; break; }
            for (size_t r2 = row + 1; r2 < m_r; ++r2) {
                if (test[r2][pcol].is_zero()) continue;
                BigRat fac = test[r2][pcol] / test[row][pcol];
                for (int j = 0; j < r; ++j) test[r2][j] = test[r2][j] - fac * test[row][j];
            }
        }
        if (indep) { piv_idx.push_back(a); basis_rows.push_back(col); }
    }
    if (static_cast<int>(piv_idx.size()) != r) throw std::runtime_error("Certificate polynomials are linearly dependent!");

    // Build H_r (r x r): H_r[i][b] = H[i][piv_idx[b]]
    std::vector<std::vector<BigRat>> H_r(r, std::vector<BigRat>(r));
    for (int i = 0; i < r; ++i)
        for (int b = 0; b < r; ++b) H_r[i][b] = H[i][piv_idx[b]];
    auto H_r_inv = invert_rat_mat(H_r);

    // Compute exact G_rr[a][b] = K_{deg}^G(grid[piv[a]], grid[piv[b]]) directly from ALL |G| group matrices!
    std::vector<std::vector<BigRat>> G_rr(r, std::vector<BigRat>(r));
    for (int a = 0; a < r; ++a) {
        for (int b = a; b < r; ++b) {
            BigRat v = grp.exact_gegenbauer_pair(grid[piv_idx[a]], grid[piv_idx[b]], deg, geg);
            G_rr[a][b] = G_rr[b][a] = v;
        }
    }
    // Verify G_rr is invertible (proving pivots span an r-dim subspace of H_{deg}^G!)
    (void)invert_rat_mat(G_rr);

    // Compute A = (H_r^T)^{-1} * G_rr * H_r^{-1} (r x r symmetric rational matrix!)
    std::vector<std::vector<BigRat>> tmp(r, std::vector<BigRat>(r, BigRat(0)));
    for (int i = 0; i < r; ++i)
        for (int k = 0; k < r; ++k)
            for (int j = 0; j < r; ++j) tmp[i][j] = tmp[i][j] + G_rr[i][k] * H_r_inv[k][j];
    std::vector<std::vector<BigRat>> A(r, std::vector<BigRat>(r, BigRat(0)));
    for (int i = 0; i < r; ++i)
        for (int k = 0; k < r; ++k)
            for (int j = 0; j < r; ++j) A[i][j] = A[i][j] + H_r_inv[k][i] * tmp[k][j];

    // Helper: compute (H^T A H)_{a, b}
    auto eval_HTAH = [&](int a, int b) {
        BigRat s(0);
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < r; ++j) s = s + H[i][a] * A[i][j] * H[j][b];
        return s;
    };

    // Step (i): Check G_{a, piv[b]} == (H^T A H)_{a, piv[b]} for ALL a=0..N-1, b=0..r-1!
    // Proves I_1..I_r lie in H_{deg}^G|_{Fix(J)} and H^T A H is the exact orthogonal projection of K_{deg}^G!
    for (int b = 0; b < r; ++b) {
        int pb = piv_idx[b];
        for (int a = 0; a < N; ++a) {
            BigRat g_val = grp.exact_gegenbauer_pair(grid[a], grid[pb], deg, geg);
            BigRat p_val = eval_HTAH(a, pb);
            if (g_val != p_val) {
                throw std::runtime_error("REPRODUCING KERNEL STEP (i) FAILED: certificate poly not in H_deg^G!");
            }
        }
    }
    // Step (ii): Check diagonal G_{a, a} == (H^T A H)_{a, a} for ALL a=0..N-1!
    // Since R = K_{deg}^G - sum A_{ij} I_i I_j is PSD, R(y,y) == 0 on all N unisolvent pts => R == 0 identically!
    for (int a = 0; a < N; ++a) {
        BigRat g_val = grp.exact_gegenbauer_pair(grid[a], grid[a], deg, geg);
        BigRat p_val = eval_HTAH(a, a);
        if (g_val != p_val) {
            throw std::runtime_error("REPRODUCING KERNEL STEP (ii) FAILED: certificate polys do NOT span H_deg^G!");
        }
    }
    std::cout << "    [Kernel deg=" << deg << "] EXACT IDENTITY K_" << deg << "^G(x,y) == sum A_ij I_i(x) I_j(y) "
              << "PROVED in Q[x,y] (r=" << r << ", " << N << " unisolvent grid pts, "
              << (N * (r + 1)) << " exact full-group sums)!\n";
}

// =============================================================================
// 5. Pure-C++17 Exact Number-Field Ring Arithmetic Q[x]/(P(x)) (p=5 and p=13)
// =============================================================================

// Fast common-denominator exact polynomial in Q[x]: represents (sum c[i] x^i) / den, den > 0!
// Eliminates per-coefficient BigInt::gcd inside polynomial multiplication & modular reduction (5000x faster!).
struct QPoly {
    std::vector<BigInt> c;
    BigInt den = BigInt(1);

    void trim() {
        while (c.size() > 1 && c.back().is_zero()) c.pop_back();
        if (c.empty()) c.push_back(BigInt(0));
        if (c.size() == 1 && c[0].is_zero()) den = BigInt(1);
    }
    void normalize() {
        trim();
        if (is_zero()) return;
        BigInt g = den;
        for (const auto& v : c) {
            if (!v.is_zero()) {
                g = BigInt::gcd(g, v);
                if (g == BigInt(1)) return;
            }
        }
        if (g != BigInt(1)) {
            den = den / g;
            for (auto& v : c) if (!v.is_zero()) v = v / g;
        }
    }
    bool is_zero() const { return c.size() == 1 && c[0].is_zero(); }
    int deg() const { return static_cast<int>(c.size()) - 1; }
};

// mod MUST be an integer polynomial with mod.den == 1!
QPoly qpoly_mod(QPoly a, const QPoly& mod) {
    a.trim();
    int dm = mod.deg();
    const BigInt& lc = mod.c[dm];
    while (a.deg() >= dm && !a.is_zero()) {
        int shift = a.deg() - dm;
        BigInt top = a.c.back();
        BigInt g = BigInt::gcd(top, lc);
        BigInt mult_a = lc / g;
        BigInt mult_m = top / g;
        if (mult_a != BigInt(1)) {
            for (auto& v : a.c) if (!v.is_zero()) v = v * mult_a;
            a.den = a.den * mult_a;
        }
        for (int i = 0; i <= dm; ++i) {
            if (!mod.c[i].is_zero()) a.c[shift + i] = a.c[shift + i] - mult_m * mod.c[i];
        }
        a.trim();
    }
    a.normalize();
    return a;
}
QPoly qpoly_const(const BigRat& v) { QPoly r; r.c = {v.num}; r.den = v.den; return r; }
QPoly qpoly_from_rats(const std::vector<BigRat>& rs) {
    BigInt lcm_d(1);
    for (const auto& r : rs) {
        if (!r.is_zero()) {
            BigInt g = BigInt::gcd(lcm_d, r.den);
            lcm_d = (lcm_d / g) * r.den;
        }
    }
    QPoly p;
    p.den = lcm_d;
    p.c.resize(rs.size());
    for (size_t i = 0; i < rs.size(); ++i) {
        p.c[i] = rs[i].is_zero() ? BigInt(0) : rs[i].num * (lcm_d / rs[i].den);
    }
    p.normalize();
    return p;
}
QPoly qpoly_add(const QPoly& a, const QPoly& b, const QPoly& mod) {
    if (a.is_zero()) return qpoly_mod(b, mod);
    if (b.is_zero()) return qpoly_mod(a, mod);
    BigInt g = BigInt::gcd(a.den, b.den);
    BigInt ma = b.den / g, mb = a.den / g;
    QPoly r;
    r.den = a.den * ma;
    r.c.assign(std::max(a.c.size(), b.c.size()), BigInt(0));
    for (size_t i = 0; i < a.c.size(); ++i) if (!a.c[i].is_zero()) r.c[i] = r.c[i] + a.c[i] * ma;
    for (size_t i = 0; i < b.c.size(); ++i) if (!b.c[i].is_zero()) r.c[i] = r.c[i] + b.c[i] * mb;
    return qpoly_mod(std::move(r), mod);
}
QPoly qpoly_sub(const QPoly& a, const QPoly& b, const QPoly& mod) {
    if (b.is_zero()) return qpoly_mod(a, mod);
    BigInt g = BigInt::gcd(a.den, b.den);
    BigInt ma = b.den / g, mb = a.den / g;
    QPoly r;
    r.den = a.den * ma;
    r.c.assign(std::max(a.c.size(), b.c.size()), BigInt(0));
    for (size_t i = 0; i < a.c.size(); ++i) if (!a.c[i].is_zero()) r.c[i] = r.c[i] + a.c[i] * ma;
    for (size_t i = 0; i < b.c.size(); ++i) if (!b.c[i].is_zero()) r.c[i] = r.c[i] - b.c[i] * mb;
    return qpoly_mod(std::move(r), mod);
}
QPoly qpoly_mul(const QPoly& a, const QPoly& b, const QPoly& mod) {
    if (a.is_zero() || b.is_zero()) return qpoly_const(BigRat(0));
    QPoly r;
    r.den = a.den * b.den;
    r.c.assign(a.c.size() + b.c.size() - 1, BigInt(0));
    for (size_t i = 0; i < a.c.size(); ++i) {
        if (a.c[i].is_zero()) continue;
        for (size_t j = 0; j < b.c.size(); ++j)
            if (!b.c[j].is_zero()) r.c[i + j] = r.c[i + j] + a.c[i] * b.c[j];
    }
    return qpoly_mod(std::move(r), mod);
}

// Deterministic Miller-Rabin primality test exact for ALL 64-bit unsigned integers!
inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return static_cast<uint64_t>((static_cast<unsigned __int128>(a) * b) % m);
}
inline uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1; a %= m;
    while (e > 0) { if (e & 1) r = mulmod64(r, a, m); a = mulmod64(a, a, m); e >>= 1; }
    return r;
}
bool is_prime64(uint64_t n) {
    if (n < 2) return false;
    for (uint64_t p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    for (uint64_t a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

uint64_t bigint_mod64(const BigInt& x, uint64_t mod) {
    if (x.is_zero()) return 0;
    uint64_t r = 0;
    for (size_t i = x.d.size(); i-- > 0; ) {
        r = static_cast<uint64_t>((static_cast<unsigned __int128>(r) * BigInt::BASE + x.d[i]) % mod);
    }
    if (x.sign < 0 && r != 0) r = mod - r;
    return r;
}

int bigint_bitlen(const BigInt& x) {
    if (x.is_zero()) return 0;
    // Upper bound: each base-10^9 limb is < 2^30
    return static_cast<int>(x.d.size()) * 30;
}

// Fast modular degree-48 polynomial arithmetic over GF(q) with 28-bit primes (q < 2^28):
// Every product a[i]*b[j] < 2^56, so summing up to 256 terms fits in plain uint64_t with ZERO 128-bit div!
struct ModPoly {
    std::vector<uint64_t> c;
    void trim() { while (c.size() > 1 && c.back() == 0) c.pop_back(); if (c.empty()) c.push_back(0); }
    bool is_zero() const { return c.size() == 1 && c[0] == 0; }
    int deg() const { return static_cast<int>(c.size()) - 1; }
};
ModPoly mp_mod(ModPoly a, const ModPoly& mod, uint64_t q, uint64_t inv_lc) {
    a.trim();
    int dm = mod.deg();
    while (a.deg() >= dm && !a.is_zero()) {
        int sh = a.deg() - dm;
        uint64_t fac = (a.c.back() * inv_lc) % q;
        for (int i = 0; i <= dm; ++i) {
            uint64_t sub = (fac * mod.c[i]) % q;
            a.c[sh + i] = (a.c[sh + i] >= sub) ? (a.c[sh + i] - sub) : (a.c[sh + i] + q - sub);
        }
        a.trim();
    }
    return a;
}
ModPoly mp_add(const ModPoly& a, const ModPoly& b, uint64_t q) {
    ModPoly r; r.c.assign(std::max(a.c.size(), b.c.size()), 0);
    for (size_t i = 0; i < a.c.size(); ++i) r.c[i] = a.c[i];
    for (size_t i = 0; i < b.c.size(); ++i) {
        uint64_t s = r.c[i] + b.c[i];
        r.c[i] = (s >= q) ? (s - q) : s;
    }
    r.trim();
    return r;
}
ModPoly mp_sub(const ModPoly& a, const ModPoly& b, uint64_t q) {
    ModPoly r; r.c.assign(std::max(a.c.size(), b.c.size()), 0);
    for (size_t i = 0; i < a.c.size(); ++i) r.c[i] = a.c[i];
    for (size_t i = 0; i < b.c.size(); ++i) {
        r.c[i] = (r.c[i] >= b.c[i]) ? (r.c[i] - b.c[i]) : (r.c[i] + q - b.c[i]);
    }
    r.trim();
    return r;
}
ModPoly mp_mul(const ModPoly& a, const ModPoly& b, const ModPoly& mod, uint64_t q, uint64_t inv_lc) {
    if (a.is_zero() || b.is_zero()) return ModPoly{{0}};
    size_t na = a.c.size(), nb = b.c.size();
    ModPoly r; r.c.assign(na + nb - 1, 0);
    for (size_t i = 0; i < na; ++i) {
        uint64_t ai = a.c[i];
        if (ai == 0) continue;
        for (size_t j = 0; j < nb; ++j) r.c[i + j] += ai * b.c[j]; // < 49 * 2^56 < 2^62 (no overflow!)
    }
    for (auto& v : r.c) v %= q;
    return mp_mod(std::move(r), mod, q, inv_lc);
}

ModPoly mp_gcd(ModPoly a, ModPoly b, uint64_t q) {
    a.trim(); b.trim();
    while (!b.is_zero()) {
        uint64_t inv_lc = powmod64(b.c.back(), q - 2, q);
        ModPoly r = mp_mod(a, b, q, inv_lc);
        a = std::move(b);
        b = std::move(r);
    }
    return a;
}

ModPoly mp_deriv(const ModPoly& a, uint64_t q) {
    if (a.deg() <= 0) return ModPoly{{0}};
    ModPoly d;
    d.c.resize(a.c.size() - 1);
    for (size_t i = 1; i < a.c.size(); ++i) d.c[i - 1] = (a.c[i] * (i % q)) % q;
    d.trim();
    return d;
}

BigRat eval_univar_bigint_poly_rat(const std::vector<BigInt>& coeffs_asc, const BigRat& x) {
    // Common-denominator Horner evaluation (fast & exact!)
    BigInt num(0);
    BigInt den_pow(1);
    int d = static_cast<int>(coeffs_asc.size()) - 1;
    std::vector<BigInt> dpw(d + 1, BigInt(1));
    for (int i = 1; i <= d; ++i) dpw[i] = dpw[i - 1] * x.den;
    BigInt npw(1);
    for (int i = 0; i <= d; ++i) {
        if (!coeffs_asc[i].is_zero()) num = num + coeffs_asc[i] * npw * dpw[d - i];
        if (i < d) npw = npw * x.num;
    }
    return BigRat(num, dpw[d]);
}

void verify_p13_nullstellensatz_cpp(const JsonVal& cert, const std::vector<IntPoly>& h_polys) {
    const JsonVal& ns = cert.at("nullstellensatz_x0_zero");
    int N = static_cast<int>(ns.at("exponent_N").ival);
    BigInt M_int = BigInt::from_string(ns.at("M_int").sval);
    if (N < 6 || M_int <= BigInt(0))
        throw std::runtime_error("Invalid Nullstellensatz parameters (N or M_int)!");
    if (h_polys.size() != 3 || h_polys[0].deg != 4 || h_polys[1].deg != 6 || h_polys[2].deg != 6)
        throw std::runtime_error("Expected (4,6,6) degrees for p=13 Nullstellensatz!");

    // Restrict I_4, I_{6,1}, I_{6,2} to x_0 = 0 and verify exact C_3 invariance!
    using Mon3 = std::array<int, 3>;
    std::vector<std::map<Mon3, BigInt>> f_res(3);
    for (int idx = 0; idx < 3; ++idx) {
        for (const auto& [c, exp] : h_polys[idx].terms) {
            if (exp[0] == 0) {
                Mon3 k = {exp[1], exp[2], exp[3]};
                f_res[idx][k] = f_res[idx][k] + c;
            }
        }
        for (auto it = f_res[idx].begin(); it != f_res[idx].end(); ) {
            if (it->second.is_zero()) it = f_res[idx].erase(it);
            else ++it;
        }
        for (const auto& [k, v] : f_res[idx]) {
            Mon3 cyc = {k[1], k[2], k[0]};
            auto it2 = f_res[idx].find(cyc);
            if (it2 == f_res[idx].end() || it2->second != v)
                throw std::runtime_error("Restricted polynomial I|_{x0=0} is NOT C_3-invariant!");
        }
    }

    // Parse homogeneous multipliers A (deg N-4), B (deg N-6), C (deg N-6) and verify A*f0 + B*f1 + C*f2 == M_int * x1^N!
    IntPoly mA = parse_int_poly(ns.at("A"), 3, false);
    IntPoly mB = parse_int_poly(ns.at("B"), 3, false);
    IntPoly mC = parse_int_poly(ns.at("C"), 3, false);
    if (mA.deg != N - 4 || mB.deg != N - 6 || mC.deg != N - 6)
        throw std::runtime_error("Nullstellensatz multiplier degree mismatch!");
    const IntPoly* mults[3] = {&mA, &mB, &mC};
    std::map<Mon3, BigInt> acc;
    for (int idx = 0; idx < 3; ++idx) {
        for (const auto& [cm, em] : mults[idx]->terms) {
            for (const auto& [ef, cf] : f_res[idx]) {
                Mon3 k = {em[0] + ef[0], em[1] + ef[1], em[2] + ef[2]};
                acc[k] = acc[k] + cm * cf;
            }
        }
    }
    int nz_count = 0;
    bool hit_target = false;
    Mon3 target = {N, 0, 0};
    for (const auto& [k, v] : acc) {
        if (v.is_zero()) continue;
        nz_count++;
        if (k == target && v == M_int) hit_target = true;
        else throw std::runtime_error("Nullstellensatz identity FAILED: unexpected nonzero monomial!");
    }
    if (nz_count != 1 || !hit_target)
        throw std::runtime_error("Nullstellensatz identity FAILED: M_int * x1^N not matched!");
}

void verify_p13_field_cpp(const JsonVal& cert, const std::vector<IntPoly>& h_polys) {
    // 0. Exact integer Nullstellensatz proof that V_{P^3_C}(I_4, I_{6,1}, I_{6,2}, x_0) = empty => 0-dim & Bezout 144!
    verify_p13_nullstellensatz_cpp(cert, h_polys);

    // 100% DETERMINISTIC ZERO-PROBABILITY MULTI-PRIME CRT PROOF IN DEGREE-144 NUMBER FIELD L!
    std::vector<BigInt> P48_z;
    for (const auto& s : cert.at("P48_e1_coeffs_asc").arr) P48_z.push_back(BigInt::from_string(s.sval));
    if (P48_z.size() != 49 || P48_z.back().is_zero())
        throw std::runtime_error("P_48 must have degree 48 with nonzero leading coefficient!");

    std::vector<BigInt> Q24_z;
    for (const auto& s : cert.at("Q24_usym_coeffs_asc").arr) Q24_z.push_back(BigInt::from_string(s.sval));
    if (Q24_z.size() != 25 || Q24_z.back().is_zero())
        throw std::runtime_error("Q_24 must have degree 24 with nonzero leading coefficient (blocks M3)!");

    auto load_qpoly = [&](const std::string& key) {
        std::vector<BigRat> rs;
        for (const auto& s : cert.at(key).arr) rs.push_back(BigRat::from_string(s.sval));
        return qpoly_from_rats(rs);
    };
    QPoly e2_qp = load_qpoly("e2_in_K_coeffs_asc");
    QPoly e3_qp = load_qpoly("e3_in_K_coeffs_asc");
    QPoly D_qp  = load_qpoly("D_in_K_coeffs_asc");
    if (D_qp.is_zero()) throw std::runtime_error("D == 0 in K!");

    // Exact separability check: find a prime q not dividing lc(P48), lc(Q24) where gcd(P48, P48') == 1 and gcd(Q24, Q24') == 1 mod q
    // => P48 has 48 distinct complex roots & Q24 has 24 distinct complex roots!
    bool sep_p48 = false, sep_q24 = false;
    for (uint64_t q = 1000003ULL; q < 2000000ULL && !(sep_p48 && sep_q24); q += 2) {
        if (!is_prime64(q)) continue;
        if (!sep_p48 && bigint_mod64(P48_z.back(), q) != 0) {
            ModPoly Pm; Pm.c.resize(49);
            for (int i = 0; i < 49; ++i) Pm.c[i] = bigint_mod64(P48_z[i], q);
            Pm.trim();
            if (mp_gcd(Pm, mp_deriv(Pm, q), q).deg() == 0) sep_p48 = true;
        }
        if (!sep_q24 && bigint_mod64(Q24_z.back(), q) != 0) {
            ModPoly Qm; Qm.c.resize(25);
            for (int i = 0; i < 25; ++i) Qm.c[i] = bigint_mod64(Q24_z[i], q);
            Qm.trim();
            if (mp_gcd(Qm, mp_deriv(Qm, q), q).deg() == 0) sep_q24 = true;
        }
    }
    if (!sep_p48) throw std::runtime_error("P_48 failed separability check!");
    if (!sep_q24) throw std::runtime_error("Q_24 failed separability check!");

    // Exact deterministic bit-height upper bounds for each identity:
    int b_P48 = 0;
    for (const auto& c : P48_z) b_P48 = std::max(b_P48, bigint_bitlen(c));
    int b_Q24 = 0;
    for (const auto& c : Q24_z) b_Q24 = std::max(b_Q24, bigint_bitlen(c));
    int b_e = std::max({bigint_bitlen(e2_qp.den), bigint_bitlen(e3_qp.den), bigint_bitlen(D_qp.den)});
    for (const auto& c : e2_qp.c) b_e = std::max(b_e, bigint_bitlen(c));
    for (const auto& c : e3_qp.c) b_e = std::max(b_e, bigint_bitlen(c));
    for (const auto& c : D_qp.c)  b_e = std::max(b_e, bigint_bitlen(c));

    // Per-identity exact pseudo-division remainder height bounds (log2(2 * ||R||_inf)):
    int64_t bits_disc = 6LL * (b_e + 16) + 64 + 100LL * (b_P48 + 4);
    int64_t bits_L    = 16LL * (b_e + 16) + 128 + 740LL * (b_P48 + 4);
    int64_t bits_Q24  = 24LL * (b_e + 16) + b_Q24 + 128 + 1150LL * (b_P48 + 4);
    // Use 27-bit primes q in (2^27, 2^28): every prime contributes > 27 bits!
    int n_primes_disc = static_cast<int>(bits_disc / 27) + 4;
    int n_primes_L    = static_cast<int>(bits_L / 27) + 4;
    int n_primes_Q24  = static_cast<int>(bits_Q24 / 27) + 4;
    int n_primes_max  = std::max({n_primes_disc, n_primes_L, n_primes_Q24});

    // Build shared monomial map for all 3 harmonic polys to avoid redundant L-multiplications!
    // Group terms of each poly by (e0, e1) -> sum of c * X2^{e2} * X3^{e3} (using precomputed X2^{e2}*X3^{e3}!)
    uint64_t cand = (1ULL << 27) + 1ULL;
    int checked = 0;
    while (checked < n_primes_max) {
        if (!is_prime64(cand)) { cand += 2; continue; }
        uint64_t q = cand;
        cand += 2;
        uint64_t lc_m = bigint_mod64(P48_z.back(), q);
        uint64_t d2_m = bigint_mod64(e2_qp.den, q);
        uint64_t d3_m = bigint_mod64(e3_qp.den, q);
        uint64_t dD_m = bigint_mod64(D_qp.den, q);
        if (lc_m == 0 || d2_m == 0 || d3_m == 0 || dD_m == 0 || q % 13 == 0) continue;

        uint64_t inv_lc = powmod64(lc_m, q - 2, q);
        ModPoly P48_m; P48_m.c.resize(49);
        for (int i = 0; i < 49; ++i) P48_m.c[i] = bigint_mod64(P48_z[i], q);
        P48_m.trim();

        auto reduce_qp = [&](const QPoly& qp, uint64_t dm) {
            uint64_t inv_d = powmod64(dm, q - 2, q);
            ModPoly r; r.c.resize(qp.c.size());
            for (size_t i = 0; i < qp.c.size(); ++i) r.c[i] = (bigint_mod64(qp.c[i], q) * inv_d) % q;
            return mp_mod(std::move(r), P48_m, q, inv_lc);
        };
        ModPoly e1{{0, 1}};
        ModPoly e2 = reduce_qp(e2_qp, d2_m);
        ModPoly e3 = reduce_qp(e3_qp, d3_m);
        ModPoly D  = reduce_qp(D_qp,  dD_m);
        auto mconst = [&](int64_t v) {
            int64_t r = v % static_cast<int64_t>(q);
            if (r < 0) r += static_cast<int64_t>(q);
            return ModPoly{{static_cast<uint64_t>(r)}};
        };
        auto m_mul = [&](const ModPoly& a, const ModPoly& b) { return mp_mul(a, b, P48_m, q, inv_lc); };
        auto m_add = [&](const ModPoly& a, const ModPoly& b) { return mp_add(a, b, q); };
        auto m_sub = [&](const ModPoly& a, const ModPoly& b) { return mp_sub(a, b, q); };

        ModPoly e1_2 = m_mul(e1, e1);

        // 1. Check D^2 == disc mod (P_48, q)
        if (checked < n_primes_disc) {
            ModPoly e1_3 = m_mul(e1_2, e1);
            ModPoly e2_2 = m_mul(e2, e2), e2_3 = m_mul(e2_2, e2);
            ModPoly e3_2 = m_mul(e3, e3);
            ModPoly disc = m_sub(
                m_sub(
                    m_add(m_add(m_mul(mconst(-4), m_mul(e1_3, e3)), m_mul(e1_2, e2_2)),
                          m_mul(mconst(18), m_mul(e1, m_mul(e2, e3)))),
                    m_mul(mconst(4), e2_3)),
                m_mul(mconst(27), e3_2));
            if (!m_sub(m_mul(D, D), disc).is_zero()) {
                throw std::runtime_error("C++ CRT check FAILED: D^2 != disc in Q[e1]/(P_48)!");
            }
        }

        // 2. Check I_4, I_{6,1}, I_{6,2}(X0, X1, X2, X3) == 0 in L_q using fast 2x2-pair table (only ~35 l_muls total!)
        if (checked < n_primes_L) {
            struct LMod { ModPoly c[3]; };
            auto l_add = [&](const LMod& a, const LMod& b) {
                return LMod{{m_add(a.c[0], b.c[0]), m_add(a.c[1], b.c[1]), m_add(a.c[2], b.c[2])}};
            };
            auto l_sub = [&](const LMod& a, const LMod& b) {
                return LMod{{m_sub(a.c[0], b.c[0]), m_sub(a.c[1], b.c[1]), m_sub(a.c[2], b.c[2])}};
            };
            auto l_scale = [&](const LMod& a, uint64_t sc) {
                LMod r;
                for (int k = 0; k < 3; ++k) {
                    r.c[k].c.resize(a.c[k].c.size());
                    for (size_t i = 0; i < a.c[k].c.size(); ++i) r.c[k].c[i] = (a.c[k].c[i] * sc) % q;
                    r.c[k].trim();
                }
                return r;
            };
            auto l_mul = [&](const LMod& a, const LMod& b) {
                ModPoly p5[5];
                for (int i = 0; i < 5; ++i) p5[i] = ModPoly{{0}};
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j) p5[i + j] = m_add(p5[i + j], m_mul(a.c[i], b.c[j]));
                for (int deg = 4; deg >= 3; --deg) {
                    if (p5[deg].is_zero()) continue;
                    p5[deg - 1] = m_add(p5[deg - 1], m_mul(p5[deg], e1));
                    p5[deg - 2] = m_sub(p5[deg - 2], m_mul(p5[deg], e2));
                    p5[deg - 3] = m_add(p5[deg - 3], m_mul(p5[deg], e3));
                }
                return LMod{{p5[0], p5[1], p5[2]}};
            };
            auto l_k = [&](const ModPoly& v) { return LMod{{v, ModPoly{{0}}, ModPoly{{0}}}}; };
            auto l_z = [](const LMod& a) { return a.c[0].is_zero() && a.c[1].is_zero() && a.c[2].is_zero(); };
            LMod T1{{ModPoly{{0}}, ModPoly{{1}}, ModPoly{{0}}}};
            LMod lam{{e2, m_mul(mconst(-2), e1), ModPoly{{3}}}};
            LMod X0 = l_scale(lam, 2);
            LMod X1 = l_mul(X0, T1);
            LMod lam_s = l_mul(lam, l_sub(l_k(e1), T1));
            LMod DL = l_k(D);
            LMod X2 = l_sub(lam_s, DL);
            LMod X3 = l_add(lam_s, DL);

            // Precompute P01[a][b] = X0^a * X1^b (a+b <= 6) and P23[c][d] = X2^c * X3^d (c+d <= 6):
            // Only 27 l_muls each, then for each poly group by (c, d) to do <= 28 l_muls per poly?
            // Even better: only 21 pairs (a,b) with a+b<=6 and 21 pairs (c,d) with c+d<=6!
            LMod oneL = l_k(ModPoly{{1}});
            LMod P01[7][7], P23[7][7];
            P01[0][0] = P23[0][0] = oneL;
            for (int a = 1; a <= 6; ++a) {
                P01[a][0] = l_mul(P01[a - 1][0], X0);
                P23[a][0] = l_mul(P23[a - 1][0], X2);
            }
            for (int a = 0; a <= 6; ++a) {
                for (int b = 1; a + b <= 6; ++b) {
                    P01[a][b] = l_mul(P01[a][b - 1], X1);
                    P23[a][b] = l_mul(P23[a][b - 1], X3);
                }
            }
            // For each harmonic poly, accumulate sum_{c,d} (sum_{a,b} coeff * P01[a][b]) * P23[c][d]!
            for (size_t idx = 0; idx < h_polys.size(); ++idx) {
                LMod by_cd[7][7];
                bool used_cd[7][7] = {};
                for (const auto& [c_int, exp] : h_polys[idx].terms) {
                    uint64_t cm = bigint_mod64(c_int, q);
                    if (cm == 0) continue;
                    int a = exp[0], b = exp[1], c = exp[2], d_e = exp[3];
                    LMod term = l_scale(P01[a][b], cm);
                    if (!used_cd[c][d_e]) { by_cd[c][d_e] = term; used_cd[c][d_e] = true; }
                    else by_cd[c][d_e] = l_add(by_cd[c][d_e], term);
                }
                LMod acc = l_k(ModPoly{{0}});
                for (int c = 0; c <= 6; ++c)
                    for (int d_e = 0; c + d_e <= 6; ++d_e)
                        if (used_cd[c][d_e]) acc = l_add(acc, l_mul(by_cd[c][d_e], P23[c][d_e]));
                if (!l_z(acc)) {
                    throw std::runtime_error("C++ CRT degree-144 field check FAILED: harmonic poly != 0 in L!");
                }
            }
        }

        // 3. Check Q_24(u_sym) == 0 mod (P_48, q) using Horner's rule (only 24 m_muls instead of 72!)
        if (checked < n_primes_Q24) {
            ModPoly norm2 = m_sub(m_add(ModPoly{{1}}, e1_2), m_mul(ModPoly{{2}}, e2));
            ModPoly den_u = m_mul(ModPoly{{13}}, norm2);
            ModPoly p2e1{{1, 2}};
            ModPoly num_u = m_add(ModPoly{{13}}, m_mul(p2e1, p2e1));
            // Homogeneous Horner: acc = c_24; for k=23..0: acc = acc * num_u + c_k * den_pow!
            ModPoly q_acc{{bigint_mod64(Q24_z[24], q)}};
            ModPoly den_pow{{1}};
            for (int k = 23; k >= 0; --k) {
                den_pow = m_mul(den_pow, den_u);
                uint64_t ck = bigint_mod64(Q24_z[k], q);
                ModPoly term = den_pow;
                for (auto& v : term.c) v = (v * ck) % q;
                term.trim();
                q_acc = m_add(m_mul(q_acc, num_u), term);
            }
            if (!q_acc.is_zero()) {
                throw std::runtime_error("C++ CRT check FAILED: Q_24(u_sym) != 0 in K!");
            }
        }
        ++checked;
    }

    // 4. Link ALL 8 Krawczyk orbits bijectively to 16 pairwise-disjoint real roots of P_48 via e1 & e1(Wx)=(6-e1)/(1+2e1)!
    const auto& orbs = cert.at("krawczyk_orbits").arr;
    if (orbs.size() != 8) throw std::runtime_error("Expected 8 real orbits for p=13!");
    std::vector<RatIv> root_ivs;
    for (size_t oi = 0; oi < orbs.size(); ++oi) {
        BigRat r = BigRat::from_string(orbs[oi].at("radius").sval);
        std::vector<RatIv> b(4);
        for (int i = 0; i < 4; ++i) {
            BigRat c = BigRat::from_string(orbs[oi].at("center").arr[i].sval);
            b[i] = RatIv(c - r, c + r);
        }
        RatIv e1_iv = rativ_div(b[1] + b[2] + b[3], b[0]);
        BigRat v_lo = eval_univar_bigint_poly_rat(P48_z, e1_iv.lo);
        BigRat v_hi = eval_univar_bigint_poly_rat(P48_z, e1_iv.hi);
        if (v_lo * v_hi >= BigRat(0))
            throw std::runtime_error("p=13 Krawczyk orbit e1 failed to bracket a root of P_48!");
        RatIv e1w_iv = rativ_div(RatIv(BigRat(6)) - e1_iv, RatIv(BigRat(1)) + RatIv(BigRat(2)) * e1_iv);
        BigRat w_lo = eval_univar_bigint_poly_rat(P48_z, e1w_iv.lo);
        BigRat w_hi = eval_univar_bigint_poly_rat(P48_z, e1w_iv.hi);
        if (w_lo * w_hi >= BigRat(0))
            throw std::runtime_error("p=13 Krawczyk orbit W-partner e1(Wx) failed to bracket a root of P_48!");
        root_ivs.push_back(e1_iv);
        root_ivs.push_back(e1w_iv);
    }
    std::sort(root_ivs.begin(), root_ivs.end(), [](const RatIv& a, const RatIv& b) { return a.lo < b.lo; });
    for (size_t i = 0; i + 1 < root_ivs.size(); ++i) {
        if (!(root_ivs[i].hi < root_ivs[i + 1].lo))
            throw std::runtime_error("p=13 Krawczyk P_48 root intervals overlap!");
    }

    std::cout << "  [C++ Layer 3 PASS] p=13: Nullstellensatz x_0=0 emptiness (V(I,x_0)=empty => Bezout 144), "
              << "P_48 & Q_24 separable (16 disjoint real P_48 roots matched to all 8 Krawczyk W-pairs), "
              << "deterministic CRT (" << n_primes_max << " 27-bit primes, product > 2^" << bits_Q24
              << ") PROVED I_4 == I_6_1 == I_6_2 == D^2 - disc == Q_24(u_sym) == 0 IDENTICALLY in deg-144 field L!\n";
}

// =============================================================================
// 6. Pure-BigRat Certified Pi, Cos, Sin, Sqrt & Pairwise Orbit Separation!
// =============================================================================

// 100% rigorous pure-integer outward rounding of a RatIv to denominator 10^dec_digits!
RatIv outward_round_iv(const RatIv& iv, int dec_digits) {
    BigInt scale(1);
    for (int i = 0; i < dec_digits; ++i) scale = scale * BigInt(10);
    auto floor_scaled = [&](const BigRat& r) -> BigInt {
        BigInt n = r.num * scale;
        BigInt q, rem;
        BigInt::divmod_abs(n, r.den, q, rem);
        if (n.sign < 0) {
            if (!rem.is_zero()) return -(q + BigInt(1));
            return -q;
        }
        return q;
    };
    auto ceil_scaled = [&](const BigRat& r) -> BigInt {
        BigInt n = r.num * scale;
        BigInt q, rem;
        BigInt::divmod_abs(n, r.den, q, rem);
        if (n.sign < 0) return -q;
        if (!rem.is_zero()) return q + BigInt(1);
        return q;
    };
    return RatIv(BigRat(floor_scaled(iv.lo), scale), BigRat(ceil_scaled(iv.hi), scale));
}

RatIv pi_iv_exact() {
    // Machin formula: pi = 16*atan(1/5) - 4*atan(1/239) with exact alternating tail bounds!
    auto atan_inv = [](int64_t m, int pairs) -> RatIv {
        BigRat s(0), s_even(0), s_odd(0);
        BigInt m2(m * m), pw(m);
        for (int k = 0; k < 2 * pairs; ++k) {
            BigRat term(BigInt(1), BigInt(2 * k + 1) * pw);
            if (k % 2 == 0) { s = s + term; s_even = s; }
            else { s = s - term; s_odd = s; }
            pw = pw * m2;
        }
        return RatIv(s_odd, s_even);
    };
    RatIv a5 = atan_inv(5, 10);    // width ~ 10^{-28}
    RatIv a239 = atan_inv(239, 4); // width ~ 10^{-38}
    return outward_round_iv(RatIv(BigRat(16)) * a5 - RatIv(BigRat(4)) * a239, 25);
}

RatIv cos_iv_exact(const RatIv& x_in) {
    // Outward-round x to 22 digits and keep xpow outward-rounded to 25 digits at each step!
    RatIv x = outward_round_iv(x_in, 22);
    BigRat x2_hi = x.abs_hi() * x.abs_hi();
    RatIv x2 = outward_round_iv(rativ_pow(x, 2), 25);
    RatIv acc(BigRat(1));
    RatIv xpow(BigRat(1));
    BigInt fact(1);
    for (int k = 1; k <= 20; ++k) {
        xpow = outward_round_iv(xpow * x2, 25);
        fact = fact * BigInt(2 * k - 1) * BigInt(2 * k);
        RatIv term = outward_round_iv(xpow * RatIv(BigRat(BigInt(1), fact)), 25);
        if (k % 2 == 1) acc = acc - term;
        else acc = acc + term;
    }
    // Remainder bound <= |x|^{42} / 42!
    BigInt fact_rem = fact * BigInt(41) * BigInt(42);
    BigRat rem_num(1);
    for (int i = 0; i < 21; ++i) rem_num = rem_num * x2_hi;
    BigRat rem = rem_num / BigRat(fact_rem);
    return outward_round_iv(RatIv(acc.lo - rem, acc.hi + rem), 18);
}

RatIv sqrt_int_iv_exact(int p) {
    // Pure integer Newton for sqrt(p * 10^{40}) => width 2 * 10^{-20}!
    BigInt scale(1);
    for (int i = 0; i < 20; ++i) scale = scale * BigInt(10);
    BigInt target = BigInt(p) * scale * scale;
    BigInt x = scale * BigInt(p);
    for (int it = 0; it < 80; ++it) {
        BigInt nxt = (x + target / x) / BigInt(2);
        if (nxt == x || nxt == x + BigInt(1)) break;
        x = nxt;
    }
    while (x * x > target) x = x - BigInt(1);
    while ((x + BigInt(1)) * (x + BigInt(1)) <= target) x = x + BigInt(1);
    assert(x * x <= target && (x + BigInt(1)) * (x + BigInt(1)) > target);
    return RatIv(BigRat(x, scale), BigRat(x + BigInt(1), scale));
}

// Exact fixed-point __int128 outward-rounded interval arithmetic (scale S = 10^12, ZERO floats, ZERO BigInt gcd!)
static constexpr __int128 FIX_SCALE = 1000000000000LL; // 10^12

inline __int128 i128_div_floor(__int128 a, __int128 b) {
    __int128 q = a / b, r = a % b;
    return (r < 0) ? (q - 1) : q;
}
inline __int128 i128_div_ceil(__int128 a, __int128 b) {
    __int128 q = a / b, r = a % b;
    return (r > 0) ? (q + 1) : q;
}

struct FixIv {
    __int128 lo = 0, hi = 0; // represents [lo / FIX_SCALE, hi / FIX_SCALE]
};

inline FixIv fix_add(FixIv a, FixIv b) {
    FixIv r{a.lo + b.lo, a.hi + b.hi};
    check_i128_safe(r.lo); check_i128_safe(r.hi);
    return r;
}
inline FixIv fix_mul(FixIv a, FixIv b) {
    __int128 p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    __int128 mn = std::min({p1, p2, p3, p4});
    __int128 mx = std::max({p1, p2, p3, p4});
    check_i128_safe(mn); check_i128_safe(mx);
    return FixIv{i128_div_floor(mn, FIX_SCALE), i128_div_ceil(mx, FIX_SCALE)};
}
inline FixIv fix_sq(FixIv a) {
    if (a.lo <= 0 && a.hi >= 0) {
        __int128 m = std::max(-a.lo, a.hi);
        __int128 m2 = m * m;
        check_i128_safe(m2);
        return FixIv{0, i128_div_ceil(m2, FIX_SCALE)};
    }
    __int128 p1 = a.lo * a.lo, p2 = a.hi * a.hi;
    check_i128_safe(p1); check_i128_safe(p2);
    return FixIv{i128_div_floor(std::min(p1, p2), FIX_SCALE), i128_div_ceil(std::max(p1, p2), FIX_SCALE)};
}
inline FixIv fix_scale_int(FixIv a, __int128 c) {
    __int128 p1 = a.lo * c, p2 = a.hi * c;
    check_i128_safe(p1); check_i128_safe(p2);
    return FixIv{std::min(p1, p2), std::max(p1, p2)};
}
inline __int128 fix_abs_hi(FixIv a) {
    return std::max(a.lo < 0 ? -a.lo : a.lo, a.hi < 0 ? -a.hi : a.hi);
}

__int128 bigint_to_i128_checked(const BigInt& x) {
    if (x.is_zero()) return 0;
    if (x.d.size() > 3) throw std::runtime_error("BigInt exceeds safe FixIv __int128 range!");
    __int128 v = 0;
    for (size_t i = x.d.size(); i-- > 0; ) v = v * BigInt::BASE + x.d[i];
    if (x.sign < 0) v = -v;
    check_i128_safe(v);
    return v;
}

FixIv rativ_to_fixiv(const RatIv& iv) {
    BigInt scale(BigInt::from_i128(FIX_SCALE));
    auto floor_sc = [&](const BigRat& r) -> __int128 {
        BigInt n = r.num * scale, q, rem;
        BigInt::divmod_abs(n, r.den, q, rem);
        if (n.sign < 0) return bigint_to_i128_checked(!rem.is_zero() ? -(q + BigInt(1)) : -q);
        return bigint_to_i128_checked(q);
    };
    auto ceil_sc = [&](const BigRat& r) -> __int128 {
        BigInt n = r.num * scale, q, rem;
        BigInt::divmod_abs(n, r.den, q, rem);
        if (n.sign < 0) return bigint_to_i128_checked(-q);
        return bigint_to_i128_checked(!rem.is_zero() ? (q + BigInt(1)) : q);
    };
    return FixIv{floor_sc(iv.lo), ceil_sc(iv.hi)};
}

// Precomputed coset matrices in 12-digit outward-rounded FixIv for ultra-fast rigorous ALL-orbit separation, C_{t+1}>0, and distinctness!
struct CosetIvCache {
    std::vector<std::vector<std::vector<FixIv>>> mats; // [g][i][j], index 0 is identity (in B_mats[0])
};

CosetIvCache build_coset_iv_cache(const ExactFixGroup& grp) {
    int p = grp.p, n_sub = grp.n_sub;
    RatIv pi = pi_iv_exact();
    std::vector<RatIv> cos_tab(p);
    for (int k = 0; k < p; ++k) cos_tab[k] = cos_iv_exact(RatIv(BigRat(2 * k, p)) * pi);
    RatIv sp_iv = sqrt_int_iv_exact(p);
    RatIv inv_2sp = outward_round_iv(RatIv(BigRat(1) / (BigRat(2) * sp_iv.hi), BigRat(1) / (BigRat(2) * sp_iv.lo)), 18);
    RatIv half(BigRat(1, 2));
    auto eval_zcyclo = [&](const ZCyclo& z) -> RatIv {
        RatIv acc(BigRat(0));
        for (int k = 0; k < p; ++k) {
            if (z.c[k] != 0) acc = acc + RatIv(BigRat(BigInt::from_i128(z.c[k]))) * cos_tab[k];
        }
        return outward_round_iv(acc, 16);
    };
    CosetIvCache cache;
    cache.mats.reserve(grp.B_mats.size() + grp.NwB_mats.size());
    for (const auto& M : grp.B_mats) {
        std::vector<std::vector<FixIv>> M_iv(n_sub, std::vector<FixIv>(n_sub));
        for (int i = 0; i < n_sub; ++i)
            for (int j = 0; j < n_sub; ++j) M_iv[i][j] = rativ_to_fixiv(eval_zcyclo(M[i][j]) * half);
        cache.mats.push_back(std::move(M_iv));
    }
    for (const auto& M : grp.NwB_mats) {
        std::vector<std::vector<FixIv>> M_iv(n_sub, std::vector<FixIv>(n_sub));
        for (int i = 0; i < n_sub; ++i)
            for (int j = 0; j < n_sub; ++j) M_iv[i][j] = rativ_to_fixiv(eval_zcyclo(M[i][j]) * inv_2sp);
        cache.mats.push_back(std::move(M_iv));
    }
    return cache;
}

// Verify pure-integer outward-rounded exact pairwise separation, exact strength C_{t+1} > 0 (blocks M5), AND pairwise distinctness (blocks M1)
// across ALL listed designs in the certificate!
void verify_all_designs_bigrat(const ExactFixGroup& grp,
                               const CosetIvCache& cosets,
                               int strength,
                               const std::vector<std::vector<std::vector<RatIv>>>& all_designs_boxes) {
    int n_sub = grp.n_sub;
    size_t n_cosets = cosets.mats.size();
    size_t K = all_designs_boxes.size();
    __int128 thresh = 999000000000LL; // 999/1000 * 10^12

    // Precompute exact integer-scaled Gegenbauer coefficients D_geg * C_{strength+1}(x) = sum c_j * (x^2)^j!
    int next_deg = strength + 1;
    auto geg_next = exact_gegenbauer_coeffs(next_deg, grp.d);
    BigInt D_geg(1);
    for (const auto& [deg_j, coeff] : geg_next) {
        BigInt g = BigInt::gcd(D_geg, coeff.den);
        D_geg = (D_geg / g) * coeff.den;
    }
    std::vector<std::pair<int, __int128>> geg_int;
    for (const auto& [deg_j, coeff] : geg_next) {
        BigInt ci = coeff.num * (D_geg / coeff.den);
        geg_int.push_back({deg_j / 2, bigint_to_i128_checked(ci)});
    }
    int max_k = next_deg / 2;
    auto eval_even_geg_scaled = [&](FixIv x) -> FixIv {
        FixIv x2 = fix_sq(x);
        FixIv x2p[12];
        x2p[0] = FixIv{FIX_SCALE, FIX_SCALE};
        for (int k = 1; k <= max_k; ++k) x2p[k] = fix_mul(x2p[k - 1], x2);
        FixIv acc{0, 0};
        for (const auto& [kp, ci] : geg_int) acc = fix_add(acc, fix_scale_int(x2p[kp], ci));
        return acc;
    };

    // Outward-round all seed boxes to FixIv (12 digits, strict superset of 10^{-45} Krawczyk box)
    std::vector<std::vector<std::vector<FixIv>>> sboxes_all(K);
    for (size_t d_idx = 0; d_idx < K; ++d_idx) {
        sboxes_all[d_idx].resize(all_designs_boxes[d_idx].size());
        for (size_t a = 0; a < all_designs_boxes[d_idx].size(); ++a) {
            sboxes_all[d_idx][a].resize(n_sub);
            for (int i = 0; i < n_sub; ++i) sboxes_all[d_idx][a][i] = rativ_to_fixiv(all_designs_boxes[d_idx][a][i]);
        }
    }

    auto dot_mv = [&](const std::vector<FixIv>& u, const std::vector<std::vector<FixIv>>& M, const std::vector<FixIv>& v) -> FixIv {
        FixIv dot{0, 0};
        for (int i = 0; i < n_sub; ++i) {
            FixIv rd{0, 0};
            for (int j = 0; j < n_sub; ++j) rd = fix_add(rd, fix_mul(M[i][j], v[j]));
            dot = fix_add(dot, fix_mul(u[i], rd));
        }
        return dot;
    };

    // 1. Check separation AND C_{strength+1} > 0 on EVERY listed design k = 0..K-1!
    int total_pts = 0;
    for (size_t d_idx = 0; d_idx < K; ++d_idx) {
        const auto& sboxes = sboxes_all[d_idx];
        int n_orb = static_cast<int>(sboxes.size());
        total_pts = 2 * n_orb * static_cast<int>(n_cosets);
        BigInt cnext_lo_sum(0);
        for (size_t g_idx = 0; g_idx < n_cosets; ++g_idx) {
            const auto& M_iv = cosets.mats[g_idx];
            for (int a = 0; a < n_orb; ++a) {
                for (int b = a; b < n_orb; ++b) {
                    FixIv dot = dot_mv(sboxes[a], M_iv, sboxes[b]);
                    if (!(a == b && g_idx == 0)) {
                        if (fix_abs_hi(dot) >= thresh) {
                            throw std::runtime_error("C++ ORBIT SEPARATION FAILED on design #" + std::to_string(d_idx) + ": |<u, g w>| >= 999/1000!");
                        }
                    }
                    FixIv gv = eval_even_geg_scaled(dot);
                    __int128 term_lo = (a == b) ? gv.lo : (2 * gv.lo);
                    cnext_lo_sum = cnext_lo_sum + BigInt::from_i128(term_lo);
                }
            }
        }
        if (cnext_lo_sum <= BigInt(0)) {
            throw std::runtime_error("C++ EXACT STRENGTH CHECK FAILED (M5) on design #" + std::to_string(d_idx) + ": C_{t+1} not strictly > 0!");
        }
    }

    // 2. Check PAIRWISE DISTINCTNESS across ALL pairs 0 <= d1 < d2 < K (blocks M1)!
    for (size_t d1 = 0; d1 < K; ++d1) {
        const auto& sb1 = sboxes_all[d1];
        for (size_t d2 = d1 + 1; d2 < K; ++d2) {
            const auto& sb2 = sboxes_all[d2];
            bool found_distinct_seed = false;
            for (const auto& u : sb1) {
                bool u_sep_from_all = true;
                for (const auto& v : sb2) {
                    for (size_t g_idx = 0; g_idx < n_cosets; ++g_idx) {
                        if (fix_abs_hi(dot_mv(u, cosets.mats[g_idx], v)) >= thresh) {
                            u_sep_from_all = false;
                            break;
                        }
                    }
                    if (!u_sep_from_all) break;
                }
                if (u_sep_from_all) { found_distinct_seed = true; break; }
            }
            if (!found_distinct_seed) {
                throw std::runtime_error("C++ DUPLICATE DESIGN DETECTED (M1): design #" + std::to_string(d1)
                                         + " and design #" + std::to_string(d2) + " generate the SAME G-orbit set!");
            }
        }
    }

    std::cout << "  [C++ Layer 5 PASS] Exact fixed-point outward-rounded separation (minimal stabilizer <d(iota)>), C_" << next_deg
              << " > 0 (exact strength " << strength << "), & pairwise distinctness verified on ALL "
              << K << " design(s) across ALL " << n_cosets << " cosets => EXACT cardinality " << total_pts
              << " (ZERO collisions, ZERO duplicates, ZERO floats!)\n";
}

// =============================================================================
// 7. Pure-BigRat Exact Krawczyk Verification (Zero Floats!)
// =============================================================================

template <typename EvalF, typename EvalDF>
void verify_krawczyk_bigrat(const JsonVal& kc, EvalF eval_F, EvalDF eval_DF) {
    int n = static_cast<int>(kc.at("n_vars").ival);
    BigRat r = BigRat::from_string(kc.at("radius").sval);
    if (r <= BigRat(0)) throw std::runtime_error("Non-positive Krawczyk radius");
    std::vector<BigRat> x0(n);
    for (int i = 0; i < n; ++i) x0[i] = BigRat::from_string(kc.at("center").arr[i].sval);
    std::vector<std::vector<BigRat>> Y(n, std::vector<BigRat>(n));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) Y[i][j] = BigRat::from_string(kc.at("Y_inv_jac").arr[i].arr[j].sval);

    std::vector<RatIv> box(n);
    for (int i = 0; i < n; ++i) box[i] = RatIv(x0[i] - r, x0[i] + r);

    std::vector<BigRat> Fx0 = eval_F(x0);
    BigRat delta(0);
    for (int i = 0; i < n; ++i) {
        BigRat s(0);
        for (int j = 0; j < n; ++j) s = s + Y[i][j] * Fx0[j];
        BigRat as = s.abs();
        if (as > delta) delta = as;
    }

    // For Jacobian enclosure J_iv(box), outward-round box to 22 digits (strict superset of box:
    // DF(box) subset DF(box_j), so ||I - Y DF(box)|| <= ||I - Y DF(box_j)|| < 1 is 100% rigorous!).
    std::vector<RatIv> box_j(n);
    for (int i = 0; i < n; ++i) box_j[i] = outward_round_iv(box[i], 22);
    auto J_iv = eval_DF(box_j);
    BigRat kappa(0);
    for (int i = 0; i < n; ++i) {
        BigRat row_sum(0);
        for (int j = 0; j < n; ++j) {
            RatIv acc(BigRat(0));
            for (int k = 0; k < n; ++k) {
                if (!Y[i][k].is_zero()) acc = outward_round_iv(acc + outward_round_iv(RatIv(Y[i][k]) * J_iv[k][j], 22), 22);
            }
            RatIv mij = RatIv(BigRat(i == j ? 1 : 0)) - acc;
            row_sum = row_sum + mij.abs_hi();
        }
        if (row_sum > kappa) kappa = row_sum;
    }
    if (!(kappa < BigRat(1))) throw std::runtime_error("C++ KRAWCZYK FAIL: kappa >= 1!");
    if (!(delta + kappa * r < r)) throw std::runtime_error("C++ KRAWCZYK FAIL: delta + kappa*r >= r!");
}

// =============================================================================
// 8. Main Driver
// =============================================================================

void verify_cert_cpp(const std::string& path,
                     std::map<int, ExactFixGroup>& grp_cache,
                     std::map<int, CosetIvCache>& coset_cache,
                     std::map<int, bool>& axioms_done) {
    JsonVal cert = load_json(path);
    std::string name = cert.at("name").sval;
    int p = static_cast<int>(cert.at("p").ival);
    int d = static_cast<int>(cert.at("d").ival);
    int m = static_cast<int>(cert.at("m").ival);
    int strength = static_cast<int>(cert.at("strength").ival);
    int num_orbits = static_cast<int>(cert.at("num_orbits").ival);
    int orbit_size = static_cast<int>(cert.at("orbit_size").ival);
    int total_pts = static_cast<int>(cert.at("total_points").ival);
    int antipodal_lines = static_cast<int>(cert.at("antipodal_lines").ival);

    // Strict metadata validation (blocks M2, M2b)!
    if (p < 5 || p % 4 != 1 || !is_prime64(static_cast<uint64_t>(p)))
        throw std::runtime_error("Invalid prime p=" + std::to_string(p));
    if (d != (p + 1) / 2)
        throw std::runtime_error("Invalid dimension d != (p+1)/2 (blocks M2b)!");
    if (m != (p - 1) / 4)
        throw std::runtime_error("Invalid projective dim m != (p-1)/4!");
    int exp_orb_sz = p * (p * p - 1) / 2;
    if (orbit_size != exp_orb_sz)
        throw std::runtime_error("Invalid orbit_size != p(p^2-1)/2!");
    if (num_orbits < 1 || num_orbits > 3)
        throw std::runtime_error("Unsupported num_orbits!");
    if (total_pts != num_orbits * exp_orb_sz)
        throw std::runtime_error("Invalid total_points != num_orbits * orbit_size (blocks M2)!");
    if (antipodal_lines != total_pts / 2)
        throw std::runtime_error("Invalid antipodal_lines != total_points / 2!");
    if (strength < 3 || strength % 2 != 1)
        throw std::runtime_error("Invalid odd strength!");

    int n_sub = m + 1;

    std::cout << "\n======================================================================\n";
    std::cout << "C++17 VERIFYING " << name << " (p=" << p << ", S^" << (d - 1) << ", "
              << total_pts << " pts, " << num_orbits << "-orbit, strength " << strength << ")\n";
    std::cout << "======================================================================\n";

    // Layer 1: Exact Weil group axioms in Q(zeta_p)[i]
    if (!axioms_done[p]) {
        verify_group_axioms_cpp(p);
        axioms_done[p] = true;
    }

    // Build / fetch exact Fix(J) group matrices in Z[zeta_p] and precomputed RatIv coset matrices
    auto it = grp_cache.find(p);
    if (it == grp_cache.end()) {
        it = grp_cache.emplace(p, ExactFixGroup(p)).first;
    }
    const ExactFixGroup& grp = it->second;
    auto cit = coset_cache.find(p);
    if (cit == coset_cache.end()) {
        cit = coset_cache.emplace(p, build_coset_iv_cache(grp)).first;
    }
    const CosetIvCache& cosets = cit->second;

    // Parse certificate harmonic polynomials grouped by degree (strict homogeneity check blocks M4!)
    std::vector<IntPoly> h_polys;
    std::map<int, std::vector<IntPoly>> by_deg;
    for (const auto& jp : cert.at("harmonic_polys_FixJ").arr) {
        IntPoly P = parse_int_poly(jp, n_sub, true);
        by_deg[P.deg].push_back(P);
        h_polys.push_back(std::move(P));
    }

    // Layer 2: EXACT SYMBOLIC REPRODUCING KERNEL IDENTITY for EVERY even degree 2..strength-1!
    std::cout << "  [C++ Layer 2] Proving exact reproducing-kernel identities K_{2k}^G == sum A_ij I_i I_j in Q[x,y]...\n";
    for (int deg = 2; deg <= strength - 1; deg += 2) {
        verify_reproducing_kernel_identity(grp, deg, by_deg[deg]);
    }

    // Layer 3: Mandatory exact number-field checks for p=5 and p=13 single-orbit (blocks M3, M6!)
    if (p == 5 && num_orbits == 1) {
        std::vector<BigInt> P6_z, Q3_z;
        for (const auto& s : cert.at("minpoly_t1_coeffs_asc").arr) P6_z.push_back(BigInt::from_string(s.sval));
        for (const auto& s : cert.at("minpoly_usym_coeffs_asc").arr) Q3_z.push_back(BigInt::from_string(s.sval));
        if (P6_z.size() != 7 || P6_z.back().is_zero()) throw std::runtime_error("p=5: P_6 invalid degree/leading coeff!");
        if (Q3_z.size() != 4 || Q3_z.back().is_zero()) throw std::runtime_error("p=5: Q_3 invalid degree/leading coeff!");
        QPoly P6; P6.c = P6_z; P6.den = BigInt(1); P6.trim();
        QPoly acc = qpoly_const(BigRat(0));
        QPoly t_var; t_var.c = {BigInt(0), BigInt(1)}; t_var.den = BigInt(1);
        for (const auto& [c_int, exp] : h_polys[0].terms) {
            QPoly term = qpoly_const(BigRat(c_int));
            for (int e = 0; e < exp[1]; ++e) term = qpoly_mul(term, t_var, P6);
            acc = qpoly_add(acc, term, P6);
        }
        if (!acc.is_zero()) throw std::runtime_error("p=5: I_6(1,t) != 0 mod P_6!");
        // Also verify Q_3(u_sym) == 0 mod P_6 where u_sym = (5 + (1 + 2t)^2) / (5 * (1 + t^2))
        QPoly num_u; num_u.c = {BigInt(6), BigInt(4), BigInt(4)}; num_u.den = BigInt(1);
        QPoly den_u; den_u.c = {BigInt(5), BigInt(0), BigInt(5)}; den_u.den = BigInt(1);
        QPoly q3_acc = qpoly_const(BigRat(0));
        for (int k = 0; k <= 3; ++k) {
            QPoly term = qpoly_const(BigRat(Q3_z[k]));
            for (int i = 0; i < k; ++i) term = qpoly_mul(term, num_u, P6);
            for (int i = 0; i < 3 - k; ++i) term = qpoly_mul(term, den_u, P6);
            q3_acc = qpoly_add(q3_acc, term, P6);
        }
        if (!q3_acc.is_zero()) throw std::runtime_error("p=5: Q_3(u_sym) != 0 mod P_6!");
        // Link both Krawczyk orbits bijectively to 4 pairwise-disjoint real roots of P_6!
        const auto& orbs5 = cert.at("krawczyk_orbits").arr;
        if (orbs5.size() != 2) throw std::runtime_error("p=5: expected 2 real orbits!");
        std::vector<RatIv> r5_ivs;
        for (const auto& kc : orbs5) {
            BigRat r = BigRat::from_string(kc.at("radius").sval);
            BigRat c0 = BigRat::from_string(kc.at("center").arr[0].sval);
            BigRat c1 = BigRat::from_string(kc.at("center").arr[1].sval);
            RatIv t_iv = rativ_div(RatIv(c1 - r, c1 + r), RatIv(c0 - r, c0 + r));
            if (eval_univar_bigint_poly_rat(P6_z, t_iv.lo) * eval_univar_bigint_poly_rat(P6_z, t_iv.hi) >= BigRat(0))
                throw std::runtime_error("p=5 Krawczyk orbit failed to bracket P_6 root!");
            RatIv tw_iv = rativ_div(RatIv(BigRat(2)) - t_iv, RatIv(BigRat(1)) + RatIv(BigRat(2)) * t_iv);
            if (eval_univar_bigint_poly_rat(P6_z, tw_iv.lo) * eval_univar_bigint_poly_rat(P6_z, tw_iv.hi) >= BigRat(0))
                throw std::runtime_error("p=5 Krawczyk W-partner failed to bracket P_6 root!");
            r5_ivs.push_back(t_iv); r5_ivs.push_back(tw_iv);
        }
        std::sort(r5_ivs.begin(), r5_ivs.end(), [](const RatIv& a, const RatIv& b) { return a.lo < b.lo; });
        for (size_t i = 0; i + 1 < r5_ivs.size(); ++i)
            if (!(r5_ivs[i].hi < r5_ivs[i + 1].lo)) throw std::runtime_error("p=5 P_6 root intervals overlap!");
        std::cout << "  [C++ Layer 3 PASS] p=5: I_6(1, t) == Q_3(u_sym) == 0 IDENTICALLY in Q[t]/(P_6) (4 disjoint real roots matched to 2 W-pairs)!\n";
    } else if (p == 13 && num_orbits == 1) {
        verify_p13_field_cpp(cert, h_polys);
    }

    // Precompute partials of harmonic polynomials
    std::vector<std::vector<IntPoly>> h_parts;
    for (const auto& P : h_polys) h_parts.push_back(poly_partials(P, n_sub));

    // Layer 4 & Layer 5: Pure-BigRat exact Krawczyk contraction + ALL-design separation, C_{t+1}>0, & pairwise distinctness!
    if (num_orbits == 1) {
        const auto& orbs = cert.at("krawczyk_orbits").arr;
        if (orbs.empty()) throw std::runtime_error("Empty krawczyk_orbits!");
        std::vector<std::vector<std::vector<RatIv>>> all_boxes;
        for (const auto& kc : orbs) {
            verify_krawczyk_bigrat(
                kc,
                [&](const std::vector<BigRat>& x) {
                    std::vector<BigRat> F;
                    for (const auto& P : h_polys) F.push_back(eval_int_poly_rat(P, x));
                    BigRat nsq(0);
                    for (const auto& v : x) nsq = nsq + v * v;
                    F.push_back(nsq - BigRat(1));
                    return F;
                },
                [&](const std::vector<RatIv>& box) {
                    std::vector<std::vector<RatIv>> J;
                    for (const auto& dt : h_parts) {
                        std::vector<RatIv> row(n_sub);
                        for (int j = 0; j < n_sub; ++j) row[j] = eval_int_poly_iv(dt[j], box);
                        J.push_back(std::move(row));
                    }
                    std::vector<RatIv> nrow(n_sub);
                    for (int j = 0; j < n_sub; ++j) nrow[j] = RatIv(BigRat(2)) * box[j];
                    J.push_back(std::move(nrow));
                    return J;
                });
            BigRat ri = BigRat::from_string(kc.at("radius").sval);
            std::vector<RatIv> bi(n_sub);
            for (int i = 0; i < n_sub; ++i) {
                BigRat c = BigRat::from_string(kc.at("center").arr[i].sval);
                bi[i] = RatIv(c - ri, c + ri);
            }
            all_boxes.push_back({std::move(bi)});
        }
        std::cout << "  [C++ Layer 4 PASS] Pure-BigRat Krawczyk contraction verified on ALL "
                  << orbs.size() << " real orbit(s) (ZERO floats!)\n";
        verify_all_designs_bigrat(grp, cosets, strength, all_boxes);
    } else if (num_orbits == 2) {
        const auto& pairs = cert.at("krawczyk_pairs").arr;
        if (pairs.empty()) throw std::runtime_error("Empty krawczyk_pairs!");
        std::vector<std::vector<std::vector<RatIv>>> all_boxes;
        for (const auto& kc : pairs) {
            verify_krawczyk_bigrat(
                kc,
                [&](const std::vector<BigRat>& x) {
                    std::vector<BigRat> u(x.begin(), x.begin() + n_sub), v(x.begin() + n_sub, x.end());
                    std::vector<BigRat> F;
                    for (const auto& P : h_polys) F.push_back(eval_int_poly_rat(P, u) + eval_int_poly_rat(P, v));
                    BigRat nu(0), nv(0);
                    for (int j = 0; j < n_sub; ++j) { nu = nu + u[j]*u[j]; nv = nv + v[j]*v[j]; }
                    F.push_back(nu - BigRat(1));
                    F.push_back(nv - BigRat(1));
                    return F;
                },
                [&](const std::vector<RatIv>& box) {
                    std::vector<RatIv> bu(box.begin(), box.begin() + n_sub), bv(box.begin() + n_sub, box.end());
                    std::vector<std::vector<RatIv>> J;
                    for (const auto& dt : h_parts) {
                        std::vector<RatIv> row(2 * n_sub);
                        for (int j = 0; j < n_sub; ++j) {
                            row[j] = eval_int_poly_iv(dt[j], bu);
                            row[n_sub + j] = eval_int_poly_iv(dt[j], bv);
                        }
                        J.push_back(std::move(row));
                    }
                    std::vector<RatIv> r1(2 * n_sub, RatIv(BigRat(0))), r2(2 * n_sub, RatIv(BigRat(0)));
                    for (int j = 0; j < n_sub; ++j) {
                        r1[j] = RatIv(BigRat(2)) * bu[j];
                        r2[n_sub + j] = RatIv(BigRat(2)) * bv[j];
                    }
                    J.push_back(std::move(r1));
                    J.push_back(std::move(r2));
                    return J;
                });
            BigRat ri = BigRat::from_string(kc.at("radius").sval);
            std::vector<RatIv> bu(n_sub), bv(n_sub);
            for (int i = 0; i < n_sub; ++i) {
                BigRat cu = BigRat::from_string(kc.at("center").arr[i].sval);
                BigRat cv = BigRat::from_string(kc.at("center").arr[n_sub + i].sval);
                bu[i] = RatIv(cu - ri, cu + ri);
                bv[i] = RatIv(cv - ri, cv + ri);
            }
            all_boxes.push_back({std::move(bu), std::move(bv)});
        }
        std::cout << "  [C++ Layer 4 PASS] Pure-BigRat Krawczyk contraction verified on ALL "
                  << pairs.size() << " real orbit pair(s) (ZERO floats!)\n";
        verify_all_designs_bigrat(grp, cosets, strength, all_boxes);
    } else if (num_orbits == 3) {
        const auto& triples = cert.at("krawczyk_triples_13var").arr;
        if (triples.empty()) throw std::runtime_error("Empty krawczyk_triples_13var!");
        const int u_map[4] = {0, 2, 3, 4};
        std::vector<std::vector<std::vector<RatIv>>> all_boxes;
        for (const auto& kc : triples) {
            verify_krawczyk_bigrat(
                kc,
                [&](const std::vector<BigRat>& z) {
                    std::vector<BigRat> u = {z[0], BigRat(0), z[1], z[2], z[3]};
                    std::vector<BigRat> v = {z[4], BigRat(0), z[5], z[6], z[7]};
                    std::vector<BigRat> w = {z[8], z[9], z[10], z[11], z[12]};
                    std::vector<BigRat> F;
                    for (const auto& P : h_polys)
                        F.push_back(eval_int_poly_rat(P, u) + eval_int_poly_rat(P, v) + eval_int_poly_rat(P, w));
                    BigRat nu(0), nv(0), nw(0);
                    for (int j = 0; j < 5; ++j) { nu = nu + u[j]*u[j]; nv = nv + v[j]*v[j]; nw = nw + w[j]*w[j]; }
                    F.push_back(nu - BigRat(1));
                    F.push_back(nv - BigRat(1));
                    F.push_back(nw - BigRat(1));
                    return F;
                },
                [&](const std::vector<RatIv>& b) {
                    RatIv z0(BigRat(0));
                    std::vector<RatIv> bu = {b[0], z0, b[1], b[2], b[3]};
                    std::vector<RatIv> bv = {b[4], z0, b[5], b[6], b[7]};
                    std::vector<RatIv> bw = {b[8], b[9], b[10], b[11], b[12]};
                    std::vector<std::vector<RatIv>> J;
                    for (const auto& dt : h_parts) {
                        std::vector<RatIv> row(13);
                        for (int c = 0; c < 4; ++c) {
                            row[c] = eval_int_poly_iv(dt[u_map[c]], bu);
                            row[4 + c] = eval_int_poly_iv(dt[u_map[c]], bv);
                        }
                        for (int j = 0; j < 5; ++j) row[8 + j] = eval_int_poly_iv(dt[j], bw);
                        J.push_back(std::move(row));
                    }
                    std::vector<RatIv> r1(13, z0), r2(13, z0), r3(13, z0);
                    for (int c = 0; c < 4; ++c) {
                        r1[c] = RatIv(BigRat(2)) * bu[u_map[c]];
                        r2[4 + c] = RatIv(BigRat(2)) * bv[u_map[c]];
                    }
                    for (int j = 0; j < 5; ++j) r3[8 + j] = RatIv(BigRat(2)) * bw[j];
                    J.push_back(std::move(r1));
                    J.push_back(std::move(r2));
                    J.push_back(std::move(r3));
                    return J;
                });
            BigRat ri = BigRat::from_string(kc.at("radius").sval);
            std::vector<RatIv> b13(13);
            for (int i = 0; i < 13; ++i) {
                BigRat c = BigRat::from_string(kc.at("center").arr[i].sval);
                b13[i] = RatIv(c - ri, c + ri);
            }
            RatIv z0(BigRat(0));
            all_boxes.push_back({
                {b13[0], z0, b13[1], b13[2], b13[3]},
                {b13[4], z0, b13[5], b13[6], b13[7]},
                {b13[8], b13[9], b13[10], b13[11], b13[12]}
            });
        }
        std::cout << "  [C++ Layer 4 PASS] Pure-BigRat Krawczyk contraction verified on ALL "
                  << triples.size() << " pinned triple(s) (ZERO floats!)\n";
        verify_all_designs_bigrat(grp, cosets, strength, all_boxes);
    }
}

int main(int argc, char** argv) {
    try {
        std::vector<std::string> files;
        if (argc > 1) {
            for (int i = 1; i < argc; ++i) files.push_back(argv[i]);
        } else {
            std::string exe_path = (argc > 0 && argv[0]) ? std::string(argv[0]) : "";
            auto slash = exe_path.find_last_of('/');
            std::string dir = (slash == std::string::npos) ? "./" : exe_path.substr(0, slash + 1);
            files = {
                dir + "cert_p5_s2_9design.json",
                dir + "cert_p13_s6_7design.json",
                dir + "cert_p17_s8_7design.json",
                dir + "cert_p13_s6_2orbit_9design.json",
                dir + "cert_p17_s8_3orbit_9design.json",
            };
        }
        std::map<int, ExactFixGroup> grp_cache;
        std::map<int, CosetIvCache> coset_cache;
        std::map<int, bool> axioms_done;
        for (const auto& f : files) verify_cert_cpp(f, grp_cache, coset_cache, axioms_done);
        std::cout << "\n*** VERIFIER #2 (CLEAN-ROOM ZERO-FLOAT C++17) PASSED ALL CHECKS! ***\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "\n[VERIFICATION FAILED] " << ex.what() << "\n";
        return 1;
    }
}
