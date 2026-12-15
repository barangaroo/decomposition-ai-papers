// Clean-Room Exact Rational Verifier V2 (`verify_x58_cpp.cpp`) for Campaign X-58:
// Lian-Xue Minimal Lattice Covering Boundary Vertex Conjecture (arXiv:2606.14584 Conj. 3.3 / v3 Conj. 3.4).
//
// STRICT PROOF STANDARDS (GEMINI.md 1-7):
// - 100% self-contained arbitrary-precision `BigInt` + `BigRat` over uint32_t/uint64_t limbs.
// - ZERO inexact numeric types, decimal literals, headers, or operations anywhere in this file.
// - Strict exact recursive-descent JSON parser (rejects '.', 'e', 'E' in numbers and rational strings).
// - ZERO shared code and ZERO shared geometric/optimization algorithms with `verify_x58_py.py`:
//   * Uses Two-Phase Bland-Rule Dictionary Simplex LP over `BigRat` for recession-cone boundedness,
//     pure H-representation Chebyshev-ball [0,1]^n covering subdivision, and Conjecture 3.3/3.4 testing.
//   * Uses (n-1)-facet Gauss-Jordan 1D line parameterization to enumerate exact extreme vertices V(K).

#include <algorithm>
#include <cctype>
#include <chrono>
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

// ============================================================================
// 1. Custom Arbitrary-Precision Signed Integer (`BigInt`) & Rational (`BigRat`)
// ============================================================================

struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0;                 // 0 for zero, +1 for positive, -1 for negative
    std::vector<uint32_t> limbs;  // little-endian base 10^9

    BigInt() : sign(0) {}
    explicit BigInt(int64_t v) {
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

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
        if (limbs.empty()) sign = 0;
    }

    bool is_zero() const { return sign == 0; }

    static BigInt from_string(const std::string& raw) {
        size_t l = 0, r = raw.size();
        while (l < r && std::isspace(static_cast<unsigned char>(raw[l]))) ++l;
        while (r > l && std::isspace(static_cast<unsigned char>(raw[r - 1]))) --r;
        if (l >= r) throw std::runtime_error("Empty integer string");
        for (size_t i = l; i < r; ++i) {
            if (raw[i] == '.' || raw[i] == 'e' || raw[i] == 'E')
                throw std::runtime_error("Decimal/scientific notation forbidden: " + raw);
        }
        int sgn = 1;
        if (raw[l] == '-') { sgn = -1; ++l; }
        else if (raw[l] == '+') { ++l; }
        if (l >= r) throw std::runtime_error("Sign-only integer string: " + raw);
        for (size_t i = l; i < r; ++i) {
            if (!std::isdigit(static_cast<unsigned char>(raw[i])))
                throw std::runtime_error("Invalid digit in integer string: " + raw);
        }
        while (l < r && raw[l] == '0') ++l;
        if (l == r) return BigInt(0);
        BigInt out;
        out.sign = sgn;
        for (size_t pos = r; pos > l;) {
            size_t chunk_l = (pos >= l + 9) ? (pos - 9) : l;
            uint32_t val = 0;
            for (size_t k = chunk_l; k < pos; ++k) val = val * 10U + static_cast<uint32_t>(raw[k] - '0');
            out.limbs.push_back(val);
            pos = chunk_l;
        }
        out.trim();
        return out;
    }

    std::string str() const {
        if (sign == 0) return "0";
        std::string s = (sign < 0) ? "-" : "";
        s += std::to_string(limbs.back());
        for (size_t i = limbs.size() - 1; i > 0; --i) {
            std::string part = std::to_string(limbs[i - 1]);
            if (part.size() < 9) s.append(9 - part.size(), '0');
            s += part;
        }
        return s;
    }

    int64_t to_i64() const {
        if (sign == 0) return 0;
        if (limbs.size() > 3) throw std::runtime_error("BigInt too large for int64_t");
        uint64_t mag = 0;
        for (size_t i = limbs.size(); i > 0; --i) {
            mag = mag * BASE + limbs[i - 1];
        }
        return (sign < 0) ? -static_cast<int64_t>(mag) : static_cast<int64_t>(mag);
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.limbs.size() != b.limbs.size()) return (a.limbs.size() < b.limbs.size()) ? -1 : 1;
        for (size_t i = a.limbs.size(); i > 0; --i) {
            if (a.limbs[i - 1] != b.limbs[i - 1]) return (a.limbs[i - 1] < b.limbs[i - 1]) ? -1 : 1;
        }
        return 0;
    }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt res;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        res.limbs.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry;
            if (i < a.limbs.size()) sum += a.limbs[i];
            if (i < b.limbs.size()) sum += b.limbs[i];
            res.limbs[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
        }
        if (carry > 0) res.limbs.push_back(static_cast<uint32_t>(carry));
        res.sign = res.limbs.empty() ? 0 : 1;
        return res;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt res;
        res.limbs.resize(a.limbs.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            int64_t diff = static_cast<int64_t>(a.limbs[i]) - borrow - (i < b.limbs.size() ? static_cast<int64_t>(b.limbs[i]) : 0);
            if (diff < 0) { diff += BASE; borrow = 1; } else { borrow = 0; }
            res.limbs[i] = static_cast<uint32_t>(diff);
        }
        res.sign = 1;
        res.trim();
        return res;
    }

    BigInt abs_val() const {
        BigInt r = *this;
        if (r.sign < 0) r.sign = 1;
        return r;
    }

    BigInt operator-() const {
        BigInt r = *this;
        r.sign = -r.sign;
        return r;
    }

    bool operator==(const BigInt& o) const { return sign == o.sign && limbs == o.limbs; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const {
        if (sign != o.sign) return sign < o.sign;
        if (sign == 0) return false;
        int c = cmp_abs(*this, o);
        return (sign > 0) ? (c < 0) : (c > 0);
    }
    bool operator<=(const BigInt& o) const { return *this < o || *this == o; }
    bool operator>(const BigInt& o) const { return o < *this; }
    bool operator>=(const BigInt& o) const { return o <= *this; }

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
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.sign = sign;
            return r;
        }
        BigInt r = sub_abs(o, *this);
        r.sign = o.sign;
        return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt mul_u32(uint32_t m) const {
        if (sign == 0 || m == 0) return BigInt(0);
        BigInt r;
        r.sign = sign;
        r.limbs.resize(limbs.size(), 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t prod = static_cast<uint64_t>(limbs[i]) * m + carry;
            r.limbs[i] = static_cast<uint32_t>(prod % BASE);
            carry = prod / BASE;
        }
        if (carry > 0) r.limbs.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.sign = sign * o.sign;
        r.limbs.assign(limbs.size() + o.limbs.size(), 0);
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < o.limbs.size(); ++j) {
                uint64_t cur = r.limbs[i + j] + static_cast<uint64_t>(limbs[i]) * o.limbs[j] + carry;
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
        r.trim();
        return r;
    }

    // Truncating division and remainder on magnitudes: |a| = q * |b| + rem, 0 <= rem < |b|
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.sign == 0) throw std::runtime_error("BigInt division by zero");
        BigInt aa = a.abs_val(), bb = b.abs_val();
        int c = cmp_abs(aa, bb);
        if (c < 0) return {BigInt(0), aa};
        if (c == 0) return {BigInt(1), BigInt(0)};
        BigInt q, rem;
        q.limbs.resize(aa.limbs.size(), 0);
        for (size_t idx = aa.limbs.size(); idx > 0; --idx) {
            uint32_t d = aa.limbs[idx - 1];
            if (!rem.is_zero()) {
                rem.limbs.insert(rem.limbs.begin(), d);
            } else if (d != 0) {
                rem.limbs.push_back(d);
                rem.sign = 1;
            }
            if (cmp_abs(rem, bb) < 0) {
                q.limbs[idx - 1] = 0;
                continue;
            }
            uint32_t lo = 1, hi = BASE - 1, best = 1;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = bb.mul_u32(mid);
                int cmp = cmp_abs(prod, rem);
                if (cmp <= 0) { best = mid; lo = mid + 1; }
                else { hi = mid - 1; }
            }
            q.limbs[idx - 1] = best;
            rem = sub_abs(rem, bb.mul_u32(best));
        }
        q.sign = 1;
        q.trim();
        return {q, rem};
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs_val();
        b = b.abs_val();
        while (!b.is_zero()) {
            auto qr = divmod_abs(a, b);
            a = std::move(b);
            b = std::move(qr.second);
        }
        return a;
    }
};

struct BigRat {
    BigInt n;
    BigInt d;

    BigRat() : n(0), d(1) {}
    explicit BigRat(int64_t v) : n(v), d(1) {}
    BigRat(int64_t num, int64_t den) : n(num), d(den) { normalize(); }
    BigRat(BigInt num, BigInt den) : n(std::move(num)), d(std::move(den)) { normalize(); }

    void normalize() {
        if (d.is_zero()) throw std::runtime_error("Zero denominator in BigRat");
        if (d.sign < 0) { n.sign = -n.sign; d.sign = 1; }
        if (n.is_zero()) { d = BigInt(1); return; }
        BigInt g = BigInt::gcd(n, d);
        if (g != BigInt(1)) {
            int s = n.sign;
            n = BigInt::divmod_abs(n, g).first;
            n.sign = s;
            d = BigInt::divmod_abs(d, g).first;
        }
    }

    static BigRat from_string(const std::string& s) {
        for (char ch : s) {
            if (ch == '.' || ch == 'e' || ch == 'E')
                throw std::runtime_error("Decimal/exponent token forbidden in rational string: " + s);
        }
        size_t slash = s.find('/');
        if (slash == std::string::npos) {
            return BigRat(BigInt::from_string(s), BigInt(1));
        }
        if (s.find('/', slash + 1) != std::string::npos)
            throw std::runtime_error("Malformed rational string: " + s);
        return BigRat(BigInt::from_string(s.substr(0, slash)), BigInt::from_string(s.substr(slash + 1)));
    }

    bool is_zero() const { return n.is_zero(); }
    int sign() const { return n.sign; }

    bool operator==(const BigRat& o) const { return n == o.n && d == o.d; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const {
        if (n.sign != o.n.sign) return n.sign < o.n.sign;
        if (n.sign == 0) return false;
        return (n * o.d) < (o.n * d);
    }
    bool operator<=(const BigRat& o) const { return *this < o || *this == o; }
    bool operator>(const BigRat& o) const { return o < *this; }
    bool operator>=(const BigRat& o) const { return o <= *this; }

    BigRat operator-() const {
        BigRat r = *this;
        r.n.sign = -r.n.sign;
        return r;
    }
    BigRat operator+(const BigRat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        BigInt g = BigInt::gcd(d, o.d);
        BigInt d_div_g = BigInt::divmod_abs(d, g).first;
        BigInt od_div_g = BigInt::divmod_abs(o.d, g).first;
        return BigRat(n * od_div_g + o.n * d_div_g, d_div_g * o.d);
    }
    BigRat operator-(const BigRat& o) const { return *this + (-o); }
    BigRat operator*(const BigRat& o) const {
        if (is_zero() || o.is_zero()) return BigRat(0);
        BigInt g1 = BigInt::gcd(n, o.d);
        BigInt g2 = BigInt::gcd(o.n, d);
        BigInt n1 = BigInt::divmod_abs(n, g1).first; n1.sign = n.sign;
        BigInt n2 = BigInt::divmod_abs(o.n, g2).first; n2.sign = o.n.sign;
        BigInt d1 = BigInt::divmod_abs(d, g2).first;
        BigInt d2 = BigInt::divmod_abs(o.d, g1).first;
        BigRat r;
        r.n = n1 * n2;
        r.d = d1 * d2;
        return r;
    }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat division by zero");
        BigRat inv;
        inv.n = o.d;
        inv.n.sign = o.n.sign;
        inv.d = o.n.abs_val();
        return (*this) * inv;
    }

    int64_t floor_i64() const {
        if (n.sign == 0) return 0;
        if (n.sign > 0) return BigInt::divmod_abs(n, d).first.to_i64();
        BigInt num_up = n.abs_val() + d - BigInt(1);
        return -BigInt::divmod_abs(num_up, d).first.to_i64();
    }

    int64_t ceil_i64() const {
        if (n.sign == 0) return 0;
        if (n.sign > 0) {
            BigInt num_up = n + d - BigInt(1);
            return BigInt::divmod_abs(num_up, d).first.to_i64();
        }
        return -BigInt::divmod_abs(n.abs_val(), d).first.to_i64();
    }

    std::string str() const {
        return (d == BigInt(1)) ? n.str() : (n.str() + "/" + d.str());
    }
};

using Vec = std::vector<BigRat>;

static BigRat dot(const Vec& a, const Vec& b) {
    BigRat s(0);
    for (size_t i = 0; i < a.size(); ++i)
        if (!a[i].is_zero() && !b[i].is_zero()) s = s + a[i] * b[i];
    return s;
}

static BigRat dot_int(const Vec& a, const std::vector<int>& z) {
    BigRat s(0);
    for (size_t i = 0; i < a.size(); ++i)
        if (!a[i].is_zero() && z[i] != 0) s = s + a[i] * BigRat(z[i]);
    return s;
}

// ============================================================================
// 2. Strict Exact Recursive-Descent JSON Parser
// ============================================================================

struct JVal {
    enum Kind { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } kind = J_NULL;
    bool bval = false;
    BigInt ival;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
};

class StrictJsonParser {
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
    char get() {
        char c = peek();
        ++pos;
        return c;
    }

    std::string parse_string_raw() {
        if (get() != '"') throw std::runtime_error("Expected '\"'");
        std::string out;
        while (pos < src.size()) {
            char c = src[pos++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos >= src.size()) throw std::runtime_error("Unterminated escape in JSON string");
                char esc = src[pos++];
                if (esc == '"' || esc == '\\' || esc == '/') out.push_back(esc);
                else if (esc == 'n') out.push_back('\n');
                else if (esc == 'r') out.push_back('\r');
                else if (esc == 't') out.push_back('\t');
                else throw std::runtime_error("Unsupported JSON escape");
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated JSON string");
    }

public:
    explicit StrictJsonParser(const std::string& s) : src(s), pos(0) {}

    JVal parse_value() {
        char c = peek();
        if (c == '"') {
            JVal v; v.kind = JVal::J_STR; v.sval = parse_string_raw(); return v;
        }
        if (c == '[') {
            get();
            JVal v; v.kind = JVal::J_ARR;
            if (peek() == ']') { get(); return v; }
            while (true) {
                v.arr.push_back(parse_value());
                char sep = get();
                if (sep == ']') break;
                if (sep != ',') throw std::runtime_error("Expected ',' or ']' in JSON array");
            }
            return v;
        }
        if (c == '{') {
            get();
            JVal v; v.kind = JVal::J_OBJ;
            if (peek() == '}') { get(); return v; }
            while (true) {
                std::string k = parse_string_raw();
                if (get() != ':') throw std::runtime_error("Expected ':' in JSON object");
                v.obj[k] = parse_value();
                char sep = get();
                if (sep == '}') break;
                if (sep != ',') throw std::runtime_error("Expected ',' or '}' in JSON object");
            }
            return v;
        }
        if (c == 't') {
            if (src.substr(pos, 4) != "true") throw std::runtime_error("Invalid token");
            pos += 4; JVal v; v.kind = JVal::J_BOOL; v.bval = true; return v;
        }
        if (c == 'f') {
            if (src.substr(pos, 5) != "false") throw std::runtime_error("Invalid token");
            pos += 5; JVal v; v.kind = JVal::J_BOOL; v.bval = false; return v;
        }
        if (c == 'n') {
            if (src.substr(pos, 4) != "null") throw std::runtime_error("Invalid token");
            pos += 4; JVal v; v.kind = JVal::J_NULL; return v;
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            size_t start = pos;
            if (src[pos] == '-') ++pos;
            while (pos < src.size() && (std::isdigit(static_cast<unsigned char>(src[pos])) ||
                   src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E' || src[pos] == '+' || src[pos] == '-')) {
                if (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E')
                    throw std::runtime_error("Decimal/exponent literal forbidden in exact JSON");
                if ((src[pos] == '+' || src[pos] == '-') && pos > start) break;
                ++pos;
            }
            JVal v; v.kind = JVal::J_INT; v.ival = BigInt::from_string(src.substr(start, pos - start));
            return v;
        }
        throw std::runtime_error(std::string("Unexpected JSON character: ") + c);
    }

    static JVal parse_full(const std::string& text) {
        StrictJsonParser p(text);
        JVal root = p.parse_value();
        p.skip_ws();
        if (p.pos != text.size()) throw std::runtime_error("Trailing data after JSON root");
        return root;
    }
};

// ============================================================================
// 3. Exact Two-Phase Bland-Rule Dictionary Simplex LP Solver (`BigRat`)
// ============================================================================

enum class LPStatus { OPTIMAL, INFEASIBLE, UNBOUNDED };

struct LPResult {
    LPStatus status = LPStatus::INFEASIBLE;
    BigRat opt_val;
    Vec y;
};

// Solves: maximize c^T y  subject to  P y <= q,  y >= 0.
static LPResult solve_lp_max(const std::vector<Vec>& P, const Vec& q, const Vec& c) {
    const int m = static_cast<int>(P.size());
    const int n = static_cast<int>(c.size());

    if (m == 0) {
        for (int j = 0; j < n; ++j) if (c[j].sign() > 0) return {LPStatus::UNBOUNDED, BigRat(0), {}};
        return {LPStatus::OPTIMAL, BigRat(0), Vec(n, BigRat(0))};
    }

    // Dictionary: x_{B[i]} = b[i] + sum_{j=0}^{nb-1} D[i][j] * x_{N[j]}
    // Objective:  z        = z0   + sum_{j=0}^{nb-1} d[j]    * x_{N[j]}
    std::vector<int> B(m), N_var(n);
    for (int j = 0; j < n; ++j) N_var[j] = j;
    for (int i = 0; i < m; ++i) B[i] = n + i;

    Vec b = q;
    std::vector<Vec> D(m, Vec(n));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < n; ++j) D[i][j] = -P[i][j];

    BigRat z0(0);
    Vec d(n, BigRat(0));

    auto pivot = [&](int r, int e) {
        int nb = static_cast<int>(N_var.size());
        BigRat inv_p = BigRat(1) / D[r][e];
        BigRat neg_inv_p = -inv_p;

        b[r] = b[r] * neg_inv_p;
        for (int j = 0; j < nb; ++j) {
            if (j == e) D[r][j] = inv_p;
            else if (!D[r][j].is_zero()) D[r][j] = D[r][j] * neg_inv_p;
        }

        for (int i = 0; i < m; ++i) {
            if (i == r || D[i][e].is_zero()) continue;
            BigRat alpha = D[i][e];
            b[i] = b[i] + alpha * b[r];
            for (int j = 0; j < nb; ++j) {
                if (j == e) D[i][j] = alpha * D[r][e];
                else if (!D[r][j].is_zero()) D[i][j] = D[i][j] + alpha * D[r][j];
            }
        }

        if (!d[e].is_zero()) {
            BigRat alpha = d[e];
            z0 = z0 + alpha * b[r];
            for (int j = 0; j < nb; ++j) {
                if (j == e) d[j] = alpha * D[r][e];
                else if (!D[r][j].is_zero()) d[j] = d[j] + alpha * D[r][j];
            }
        }
        std::swap(B[r], N_var[e]);
    };

    auto run_bland = [&]() -> LPStatus {
        int nb = static_cast<int>(N_var.size());
        while (true) {
            int enter_col = -1;
            int best_enter_id = -1;
            for (int j = 0; j < nb; ++j) {
                if (d[j].sign() > 0) {
                    if (enter_col < 0 || N_var[j] < best_enter_id) {
                        enter_col = j;
                        best_enter_id = N_var[j];
                    }
                }
            }
            if (enter_col < 0) return LPStatus::OPTIMAL;

            int leave_row = -1;
            BigRat best_ratio;
            int best_leave_id = -1;
            for (int i = 0; i < m; ++i) {
                if (D[i][enter_col].sign() < 0) {
                    BigRat ratio = b[i] / (-D[i][enter_col]);
                    if (leave_row < 0 || ratio < best_ratio || (ratio == best_ratio && B[i] < best_leave_id)) {
                        leave_row = i;
                        best_ratio = ratio;
                        best_leave_id = B[i];
                    }
                }
            }
            if (leave_row < 0) return LPStatus::UNBOUNDED;
            pivot(leave_row, enter_col);
        }
    };

    // Check if Phase I is needed (any b[i] < 0)
    int min_r = -1;
    for (int i = 0; i < m; ++i) {
        if (b[i].sign() < 0) {
            if (min_r < 0 || b[i] < b[min_r] || (b[i] == b[min_r] && B[i] < B[min_r])) min_r = i;
        }
    }

    if (min_r >= 0) {
        const int aux_id = n + m;
        N_var.push_back(aux_id);
        for (int i = 0; i < m; ++i) D[i].push_back(BigRat(1));
        z0 = BigRat(0);
        d.assign(n + 1, BigRat(0));
        d[n] = BigRat(-1); // Maximize -y_aux

        pivot(min_r, n);
        LPStatus st1 = run_bland();
        if (st1 != LPStatus::OPTIMAL || z0.sign() < 0) {
            return {LPStatus::INFEASIBLE, BigRat(0), {}};
        }
        // If aux_id is still basic (with b[r] == 0), pivot it into non-basic variables
        for (int i = 0; i < m; ++i) {
            if (B[i] == aux_id) {
                int piv_c = -1;
                for (int j = 0; j < static_cast<int>(N_var.size()); ++j) {
                    if (!D[i][j].is_zero()) { piv_c = j; break; }
                }
                if (piv_c >= 0) pivot(i, piv_c);
                break;
            }
        }
        // Drop the non-basic column holding aux_id
        int aux_col = -1;
        for (int j = 0; j < static_cast<int>(N_var.size()); ++j) {
            if (N_var[j] == aux_id) { aux_col = j; break; }
        }
        if (aux_col >= 0) {
            N_var.erase(N_var.begin() + aux_col);
            for (int i = 0; i < m; ++i) D[i].erase(D[i].begin() + aux_col);
        }
    }

    // Set up Phase II objective: z = sum_{j=0}^{n-1} c[j] y_j
    int nb = static_cast<int>(N_var.size());
    z0 = BigRat(0);
    d.assign(nb, BigRat(0));
    for (int j = 0; j < n; ++j) {
        if (c[j].is_zero()) continue;
        bool placed = false;
        for (int col = 0; col < nb; ++col) {
            if (N_var[col] == j) { d[col] = d[col] + c[j]; placed = true; break; }
        }
        if (!placed) {
            for (int row = 0; row < m; ++row) {
                if (B[row] == j) {
                    z0 = z0 + c[j] * b[row];
                    for (int col = 0; col < nb; ++col)
                        if (!D[row][col].is_zero()) d[col] = d[col] + c[j] * D[row][col];
                    break;
                }
            }
        }
    }

    LPStatus st2 = run_bland();
    if (st2 != LPStatus::OPTIMAL) return {st2, BigRat(0), {}};

    Vec y_sol(n, BigRat(0));
    for (int i = 0; i < m; ++i) {
        if (B[i] < n) y_sol[B[i]] = b[i];
    }
    return {LPStatus::OPTIMAL, z0, y_sol};
}

// ============================================================================
// 4. Independent H-Representation Polytope & Conjecture 3.3 Verification
// ============================================================================

struct Facet {
    Vec a;
    BigRat b;
};

struct RayCert {
    Vec w;
    Vec u;
    BigRat t_max;
};

static int affine_rank_v2(const std::vector<Vec>& pts, int dim) {
    if (static_cast<int>(pts.size()) <= 1) return 0;
    int m = static_cast<int>(pts.size()) - 1;
    std::vector<Vec> mat(m, Vec(dim));
    for (int i = 0; i < m; ++i)
        for (int c = 0; c < dim; ++c) mat[i][c] = pts[i + 1][c] - pts[0][c];
    int rk = 0;
    for (int col = 0; col < dim && rk < m; ++col) {
        int piv = -1;
        for (int i = rk; i < m; ++i) if (!mat[i][col].is_zero()) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(mat[rk], mat[piv]);
        BigRat inv = BigRat(1) / mat[rk][col];
        for (int c = col; c < dim; ++c) mat[rk][c] = mat[rk][c] * inv;
        for (int i = 0; i < m; ++i) {
            if (i != rk && !mat[i][col].is_zero()) {
                BigRat f = mat[i][col];
                for (int c = col; c < dim; ++c) mat[i][c] = mat[i][c] - f * mat[rk][c];
            }
        }
        ++rk;
        if (rk == dim) return dim;
    }
    return rk;
}

// Solves Chebyshev ball LP inside [-shift_bound, shift_bound]^dim:
// maximize eps  s.t.  M x + eps * 1 <= rhs,  x in [-B, B]^dim,  0 <= eps <= 1.
static bool chebyshev_interior_point(const std::vector<Facet>& sys, int dim, int shift_bound,
                                     BigRat& out_eps, Vec& out_pt) {
    // Variables: y_0 .. y_{dim-1} >= 0 (with x_c = y_c - B, y_c <= 2B), and y_dim = eps >= 0 (eps <= 1).
    const BigRat B(shift_bound);
    const BigRat twoB(2 * shift_bound);
    int m = static_cast<int>(sys.size()) + dim + 1;
    std::vector<Vec> P;
    Vec q;
    P.reserve(m);
    q.reserve(m);

    for (const auto& f : sys) {
        Vec row(dim + 1);
        BigRat ab(0);
        for (int c = 0; c < dim; ++c) {
            row[c] = f.a[c];
            ab = ab + f.a[c] * B;
        }
        row[dim] = BigRat(1);
        P.push_back(std::move(row));
        q.push_back(f.b + ab);
    }
    for (int c = 0; c < dim; ++c) {
        Vec row(dim + 1, BigRat(0));
        row[c] = BigRat(1);
        P.push_back(std::move(row));
        q.push_back(twoB);
    }
    {
        Vec row(dim + 1, BigRat(0));
        row[dim] = BigRat(1);
        P.push_back(std::move(row));
        q.push_back(BigRat(1));
    }
    Vec obj(dim + 1, BigRat(0));
    obj[dim] = BigRat(1);

    LPResult res = solve_lp_max(P, q, obj);
    if (res.status != LPStatus::OPTIMAL || res.opt_val.sign() <= 0) {
        out_eps = BigRat(0);
        return false;
    }
    out_eps = res.opt_val;
    out_pt.resize(dim);
    for (int c = 0; c < dim; ++c) out_pt[c] = res.y[c] - B;
    return true;
}

// Certifies true boundedness of K = {A x <= b} in R^dim via recession-cone Simplex LPs:
// K (once nonempty) is bounded iff {v in [-1, 1]^dim : A v <= 0} == {0}.
// Also enumerates all exact extreme vertices V(K) by intersecting all 1D lines of (dim - 1)
// linearly independent facet equations A_T x = b_T with A x <= b!
static bool enumerate_extreme_vertices_v2(const std::vector<Facet>& facets, int dim,
                                          std::vector<Vec>& out_verts, std::string& err) {
    out_verts.clear();
    BigRat eps0;
    Vec p_int;
    if (!chebyshev_interior_point(facets, dim, 35, eps0, p_int)) {
        err = "Polytope has empty interior";
        return false;
    }

    // Check recession cone {v in [-1, 1]^dim : A v <= 0} == {0} via 2*dim Simplex LPs (y = v + 1 in [0, 2]^dim)
    std::vector<Vec> P_rec;
    Vec q_rec;
    for (const auto& f : facets) {
        BigRat sum_a(0);
        for (int c = 0; c < dim; ++c) sum_a = sum_a + f.a[c];
        P_rec.push_back(f.a);
        q_rec.push_back(sum_a);
    }
    for (int c = 0; c < dim; ++c) {
        Vec row(dim, BigRat(0));
        row[c] = BigRat(1);
        P_rec.push_back(std::move(row));
        q_rec.push_back(BigRat(2));
    }
    for (int c = 0; c < dim; ++c) {
        for (int sgn : {-1, 1}) {
            Vec obj(dim, BigRat(0));
            obj[c] = BigRat(sgn);
            LPResult r = solve_lp_max(P_rec, q_rec, obj);
            // Since v_c = y_c - 1, v = 0 corresponds to y = (1,...,1), where sgn * y_c = sgn!
            if (r.status != LPStatus::OPTIMAL || r.opt_val != BigRat(sgn)) {
                err = "Polytope is unbounded (recession cone is nontrivial)";
                return false;
            }
        }
    }

    // Recursive (dim - 1)-row Gauss-Jordan RREF enumerator to parameterize every 1D edge line x(t) = x0 + t * dir
    const int nf = static_cast<int>(facets.size());
    std::set<Vec> vset;
    std::vector<Vec> rref_rows;       // Each row has length dim + 1 (augmented [a | b])
    std::vector<int> piv_cols;

    auto rec_lines = [&](auto& self, int start_f) -> void {
        int cur_rk = static_cast<int>(rref_rows.size());
        if (cur_rk == dim - 1) {
            // Find the unique free column `free_c` not in piv_cols
            int free_c = -1;
            for (int c = 0; c < dim; ++c) {
                bool is_piv = false;
                for (int pc : piv_cols) if (pc == c) { is_piv = true; break; }
                if (!is_piv) { free_c = c; break; }
            }
            // Particular solution x0 (with x0[free_c] = 0) and direction dir (with dir[free_c] = 1)
            Vec x0(dim, BigRat(0)), dir(dim, BigRat(0));
            dir[free_c] = BigRat(1);
            for (int r = 0; r < dim - 1; ++r) {
                int pc = piv_cols[r];
                x0[pc] = rref_rows[r][dim];
                dir[pc] = -rref_rows[r][free_c];
            }
            bool has_lo = false, has_hi = false;
            BigRat t_lo, t_hi;
            for (int i = 0; i < nf; ++i) {
                BigRat ad = dot(facets[i].a, dir);
                BigRat rhs = facets[i].b - dot(facets[i].a, x0);
                if (ad.is_zero()) {
                    if (rhs.sign() < 0) return; // Line is strictly infeasible
                } else if (ad.sign() > 0) {
                    BigRat bound = rhs / ad;
                    if (!has_hi || bound < t_hi) { t_hi = bound; has_hi = true; }
                } else {
                    BigRat bound = rhs / ad; // Both negative or rhs/ad flips inequality to t >= bound
                    if (!has_lo || bound > t_lo) { t_lo = bound; has_lo = true; }
                }
            }
            if (has_lo && has_hi && t_lo <= t_hi) {
                Vec v_lo(dim), v_hi(dim);
                for (int c = 0; c < dim; ++c) {
                    v_lo[c] = x0[c] + t_lo * dir[c];
                    v_hi[c] = x0[c] + t_hi * dir[c];
                }
                vset.insert(std::move(v_lo));
                vset.insert(std::move(v_hi));
            }
            return;
        }

        for (int f_idx = start_f; f_idx <= nf - (dim - 1 - cur_rk); ++f_idx) {
            Vec aug(dim + 1);
            for (int c = 0; c < dim; ++c) aug[c] = facets[f_idx].a[c];
            aug[dim] = facets[f_idx].b;

            for (int r = 0; r < cur_rk; ++r) {
                int pc = piv_cols[r];
                if (!aug[pc].is_zero()) {
                    BigRat factor = aug[pc];
                    for (int c = 0; c <= dim; ++c) aug[c] = aug[c] - factor * rref_rows[r][c];
                }
            }
            int new_pc = -1;
            for (int c = 0; c < dim; ++c) {
                if (!aug[c].is_zero()) { new_pc = c; break; }
            }
            if (new_pc < 0) continue; // Linearly dependent row; prune entire subtree!

            BigRat inv = BigRat(1) / aug[new_pc];
            for (int c = 0; c <= dim; ++c) aug[c] = aug[c] * inv;

            auto saved_rows = rref_rows;
            for (int r = 0; r < cur_rk; ++r) {
                if (!rref_rows[r][new_pc].is_zero()) {
                    BigRat factor = rref_rows[r][new_pc];
                    for (int c = 0; c <= dim; ++c) rref_rows[r][c] = rref_rows[r][c] - factor * aug[c];
                }
            }
            rref_rows.push_back(std::move(aug));
            piv_cols.push_back(new_pc);

            self(self, f_idx + 1);

            piv_cols.pop_back();
            rref_rows = std::move(saved_rows);
        }
    };

    rec_lines(rec_lines, 0);
    out_verts.assign(vset.begin(), vset.end());
    if (static_cast<int>(out_verts.size()) <= dim || affine_rank_v2(out_verts, dim) < dim) {
        err = "Enumerated extreme vertices do not span R^dim";
        return false;
    }
    return true;
}

static void enum_int_box(int c, int dim, const std::vector<int>& lo, const std::vector<int>& hi,
                         std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (c == dim) { out.push_back(cur); return; }
    for (int v = lo[c]; v <= hi[c]; ++v) {
        cur[c] = v;
        enum_int_box(c + 1, dim, lo, hi, cur, out);
    }
}

// Pure H-representation Chebyshev Simplex verification of K + Z^dim = R^dim on [0, 1]^dim!
// Variables x_0..x_{dim-1} >= 0 already lie in [0, 1]^dim, so no coordinate shift is needed.
static bool chebyshev_cell_01(const std::vector<Facet>& extra_ineqs, int dim, Vec& out_pt) {
    std::vector<Vec> P;
    Vec q;
    P.reserve(extra_ineqs.size() + 2 * dim + 1);
    q.reserve(extra_ineqs.size() + 2 * dim + 1);

    // 0 <= x_c <= 1 with Chebyshev margin eps: -x_c + eps <= 0 and x_c + eps <= 1
    for (int c = 0; c < dim; ++c) {
        Vec r1(dim + 1, BigRat(0)); r1[c] = BigRat(-1); r1[dim] = BigRat(1);
        P.push_back(std::move(r1)); q.push_back(BigRat(0));

        Vec r2(dim + 1, BigRat(0)); r2[c] = BigRat(1); r2[dim] = BigRat(1);
        P.push_back(std::move(r2)); q.push_back(BigRat(1));
    }
    for (const auto& f : extra_ineqs) {
        Vec row(dim + 1);
        for (int c = 0; c < dim; ++c) row[c] = f.a[c];
        row[dim] = BigRat(1);
        P.push_back(std::move(row));
        q.push_back(f.b);
    }
    {
        Vec row(dim + 1, BigRat(0)); row[dim] = BigRat(1);
        P.push_back(std::move(row)); q.push_back(BigRat(1));
    }
    Vec obj(dim + 1, BigRat(0)); obj[dim] = BigRat(1);

    LPResult res = solve_lp_max(P, q, obj);
    if (res.status != LPStatus::OPTIMAL || res.opt_val.sign() <= 0) return false;
    out_pt.assign(res.y.begin(), res.y.begin() + dim);
    return true;
}

static bool verify_z_covering_simplex_rec(const std::vector<Facet>& extra_ineqs,
                                          const std::vector<Facet>& facets,
                                          const std::vector<std::vector<int>>& rem_shifts,
                                          int dim, std::string& err) {
    Vec p_star;
    if (!chebyshev_cell_01(extra_ineqs, dim, p_star)) {
        return true; // Cell has empty interior (measure 0), covered!
    }
    // Choose shift z0 in rem_shifts containing p_star with largest minimum facet slack
    int best_idx = -1;
    BigRat best_min_slack(-1);
    for (size_t k = 0; k < rem_shifts.size(); ++k) {
        bool ok = true;
        BigRat min_sl;
        for (size_t fi = 0; fi < facets.size(); ++fi) {
            BigRat sl = facets[fi].b + dot_int(facets[fi].a, rem_shifts[k]) - dot(facets[fi].a, p_star);
            if (sl.sign() < 0) { ok = false; break; }
            if (fi == 0 || sl < min_sl) min_sl = sl;
        }
        if (ok && (best_idx < 0 || min_sl > best_min_slack)) {
            best_idx = static_cast<int>(k);
            best_min_slack = min_sl;
        }
    }
    if (best_idx < 0) {
        std::ostringstream oss;
        oss << "Uncovered interior point in [0,1]^" << dim << ": (";
        for (int c = 0; c < dim; ++c) oss << p_star[c].str() << (c + 1 < dim ? ", " : ")");
        err = oss.str();
        return false;
    }

    std::vector<std::vector<int>> next_shifts;
    next_shifts.reserve(rem_shifts.size() - 1);
    for (size_t k = 0; k < rem_shifts.size(); ++k)
        if (static_cast<int>(k) != best_idx) next_shifts.push_back(rem_shifts[k]);

    const auto& z0 = rem_shifts[best_idx];
    std::vector<Facet> cur_ineqs = extra_ineqs;
    for (const auto& f : facets) {
        BigRat rhs = f.b + dot_int(f.a, z0);
        // Branch outside facet f of K + z0: -f.a . x <= -rhs
        Vec neg_a(dim);
        for (int c = 0; c < dim; ++c) neg_a[c] = -f.a[c];
        cur_ineqs.push_back({std::move(neg_a), -rhs});
        if (!verify_z_covering_simplex_rec(cur_ineqs, facets, next_shifts, dim, err)) return false;
        cur_ineqs.pop_back();

        // Restrict remaining portion to f.a . x <= rhs
        cur_ineqs.push_back({f.a, rhs});
        Vec probe;
        if (!chebyshev_cell_01(cur_ineqs, dim, probe)) break;
    }
    return true;
}

static bool verify_z_covering_v2(const std::vector<Facet>& facets, const std::vector<Vec>& verts,
                                 int dim, std::string& err) {
    Vec xmin(dim), xmax(dim);
    for (int c = 0; c < dim; ++c) {
        xmin[c] = verts[0][c]; xmax[c] = verts[0][c];
        for (const auto& v : verts) {
            if (v[c] < xmin[c]) xmin[c] = v[c];
            if (v[c] > xmax[c]) xmax[c] = v[c];
        }
    }
    std::vector<int> lo(dim), hi(dim), cur(dim);
    for (int c = 0; c < dim; ++c) {
        lo[c] = static_cast<int>((-xmax[c]).floor_i64());
        hi[c] = static_cast<int>((BigRat(1) - xmin[c]).ceil_i64());
    }
    std::vector<std::vector<int>> raw, shifts;
    enum_int_box(0, dim, lo, hi, cur, raw);
    for (const auto& z : raw) {
        bool ok = true;
        for (int c = 0; c < dim; ++c)
            if (xmax[c] + BigRat(z[c]) <= BigRat(0) || xmin[c] + BigRat(z[c]) >= BigRat(1)) { ok = false; break; }
        if (ok) shifts.push_back(z);
    }
    std::vector<Facet> empty_ineqs;
    return verify_z_covering_simplex_rec(empty_ineqs, facets, shifts, dim, err);
}

static bool verify_open_ray_minimality_v2(const std::vector<Facet>& facets, const std::vector<Vec>& comp_verts,
                                          const std::vector<RayCert>& rays, int dim, std::string& err) {
    if (rays.size() != comp_verts.size()) {
        err = "Ray certificate count != extreme vertex count";
        return false;
    }
    std::map<Vec, std::pair<Vec, BigRat>> rmap;
    for (const auto& rc : rays) {
        if (rmap.count(rc.w)) { err = "Duplicate vertex in ray certificates"; return false; }
        rmap[rc.w] = {rc.u, rc.t_max};
    }
    for (const auto& v : comp_verts) {
        if (!rmap.count(v)) { err = "Extreme vertex missing from ray certificates"; return false; }
    }

    Vec kmin(dim), kmax(dim);
    for (int c = 0; c < dim; ++c) {
        kmin[c] = comp_verts[0][c]; kmax[c] = comp_verts[0][c];
        for (const auto& v : comp_verts) {
            if (v[c] < kmin[c]) kmin[c] = v[c];
            if (v[c] > kmax[c]) kmax[c] = v[c];
        }
    }

    for (const auto& w : comp_verts) {
        const auto& [u, t_max] = rmap[w];
        if (t_max.sign() <= 0) { err = "Non-positive t_max"; return false; }
        bool u_nz = false;
        for (const auto& x : u) if (!x.is_zero()) u_nz = true;
        if (!u_nz) { err = "Zero ray direction u"; return false; }

        Vec end_pt(dim);
        for (int c = 0; c < dim; ++c) end_pt[c] = w[c] + t_max * u[c];
        for (const auto& f : facets) {
            if (dot(f.a, w) > f.b) { err = "Vertex w outside K"; return false; }
            if (dot(f.a, end_pt) > f.b) { err = "Ray endpoint w + t_max*u exits K"; return false; }
        }

        std::vector<int> lo(dim), hi(dim), cur(dim);
        for (int c = 0; c < dim; ++c) {
            BigRat smin = std::min(w[c], end_pt[c]);
            BigRat smax = std::max(w[c], end_pt[c]);
            lo[c] = static_cast<int>((smin - kmax[c]).floor_i64()) - 1;
            hi[c] = static_cast<int>((smax - kmin[c]).ceil_i64()) + 1;
        }
        std::vector<std::vector<int>> z_list;
        enum_int_box(0, dim, lo, hi, cur, z_list);
        for (const auto& z : z_list) {
            bool z_nz = false;
            for (int zc : z) if (zc != 0) z_nz = true;
            if (!z_nz) continue;

            bool sep = false;
            for (const auto& f : facets) {
                BigRat g0 = dot(f.a, w) - dot_int(f.a, z) - f.b;
                BigRat au = dot(f.a, u);
                BigRat gt = g0 + t_max * au;
                if ((g0.is_zero() && au.sign() > 0) || (g0.sign() > 0 && gt.sign() > 0)) {
                    sep = true;
                    break;
                }
            }
            if (!sep) {
                err = "Open ray fails strict separation from nonzero translate K + z";
                return false;
            }
        }
    }
    return true;
}

// Pure H-representation Chebyshev Simplex LP test of whether there exists t in int(K)
// such that t + u_r in K for ALL u_r in chosen_u!
// Solves: max eps  s.t.  A t + eps * 1 <= b,  A t + 0 * eps <= b - A u_r (forall r),  0 <= eps <= 1.
static bool shifts_admit_interior_anchor_lp(const std::vector<Facet>& facets,
                                            const std::vector<std::vector<int>>& chosen_u,
                                            int dim, int shift_bound = 35) {
    const BigRat B(shift_bound);
    const BigRat twoB(2 * shift_bound);
    std::vector<Vec> P;
    Vec q;
    P.reserve(facets.size() * (1 + chosen_u.size()) + dim + 1);
    q.reserve(facets.size() * (1 + chosen_u.size()) + dim + 1);

    // t in int(K): A t + eps * 1 <= b
    for (const auto& f : facets) {
        Vec row(dim + 1);
        BigRat ab(0);
        for (int c = 0; c < dim; ++c) { row[c] = f.a[c]; ab = ab + f.a[c] * B; }
        row[dim] = BigRat(1);
        P.push_back(std::move(row));
        q.push_back(f.b + ab);
    }
    // t + u_r in K: A t <= b - A u_r  (note eps coefficient is 0 since boundary contact at t + u_r is allowed!)
    for (const auto& u : chosen_u) {
        for (const auto& f : facets) {
            Vec row(dim + 1);
            BigRat ab(0);
            for (int c = 0; c < dim; ++c) { row[c] = f.a[c]; ab = ab + f.a[c] * B; }
            row[dim] = BigRat(0);
            P.push_back(std::move(row));
            q.push_back(f.b - dot_int(f.a, u) + ab);
        }
    }
    for (int c = 0; c < dim; ++c) {
        Vec row(dim + 1, BigRat(0)); row[c] = BigRat(1);
        P.push_back(std::move(row)); q.push_back(twoB);
    }
    {
        Vec row(dim + 1, BigRat(0)); row[dim] = BigRat(1);
        P.push_back(std::move(row)); q.push_back(BigRat(1));
    }
    Vec obj(dim + 1, BigRat(0)); obj[dim] = BigRat(1);

    LPResult res = solve_lp_max(P, q, obj);
    return res.status == LPStatus::OPTIMAL && res.opt_val.sign() > 0;
}

static void verify_conj33_simplex(const std::vector<Facet>& facets, const std::vector<Vec>& verts,
                                  int dim, bool& out_holds, int& out_num_u, int& out_max_dim) {
    Vec xmin(dim), xmax(dim);
    for (int c = 0; c < dim; ++c) {
        xmin[c] = verts[0][c]; xmax[c] = verts[0][c];
        for (const auto& v : verts) {
            if (v[c] < xmin[c]) xmin[c] = v[c];
            if (v[c] > xmax[c]) xmax[c] = v[c];
        }
    }
    std::vector<int> lo(dim), hi(dim), cur(dim);
    for (int c = 0; c < dim; ++c) {
        lo[c] = static_cast<int>((xmin[c] - xmax[c]).ceil_i64()) - 1;
        hi[c] = static_cast<int>((xmax[c] - xmin[c]).floor_i64()) + 1;
    }
    std::vector<std::vector<int>> raw_u, cand_u;
    enum_int_box(0, dim, lo, hi, cur, raw_u);
    for (const auto& u : raw_u) {
        bool nz = false;
        for (int c : u) if (c != 0) nz = true;
        if (!nz) continue;
        if (shifts_admit_interior_anchor_lp(facets, {u}, dim)) cand_u.push_back(u);
    }

    out_num_u = static_cast<int>(cand_u.size());
    out_max_dim = cand_u.empty() ? 0 : 1;
    out_holds = true;

    std::vector<std::vector<int>> chosen;
    auto rec = [&](auto& self, size_t start_i) -> void {
        if (!out_holds) return;
        if (!chosen.empty()) {
            std::vector<Vec> pts(chosen.size() + 1, Vec(dim, BigRat(0)));
            for (size_t k = 0; k < chosen.size(); ++k)
                for (int c = 0; c < dim; ++c) pts[k + 1][c] = BigRat(chosen[k][c]);
            int rk = affine_rank_v2(pts, dim);
            if (rk > out_max_dim) out_max_dim = rk;
            if (rk == dim) {
                out_holds = false;
                return;
            }
        }
        if (static_cast<int>(chosen.size()) == dim) return;
        for (size_t i = start_i; i < cand_u.size(); ++i) {
            chosen.push_back(cand_u[i]);
            if (shifts_admit_interior_anchor_lp(facets, chosen, dim)) {
                self(self, i + 1);
            }
            chosen.pop_back();
            if (!out_holds) return;
        }
    };
    rec(rec, 0);
}

// ============================================================================
// 5. Certificate Loader, Controls, & Adversarial Tamper Suite
// ============================================================================

struct ParsedCert {
    std::string id;
    int dim = 0;
    int expected_num_u = 0;
    int expected_max_dim = 0;
    std::vector<Facet> facets;
    std::vector<Vec> verts;
    std::vector<RayCert> rays;
};

static BigRat jval_to_rat(const JVal& v) {
    if (v.kind == JVal::J_INT) return BigRat(v.ival, BigInt(1));
    if (v.kind == JVal::J_STR) return BigRat::from_string(v.sval);
    throw std::runtime_error("Expected string or int rational in JSON");
}

static ParsedCert parse_cert_jval(const JVal& raw) {
    ParsedCert pc;
    pc.id = raw.obj.count("id") ? raw.at("id").sval : "unnamed";
    pc.dim = static_cast<int>(raw.at("dim").ival.to_i64());
    if (raw.obj.count("expected_num_int_shifts"))
        pc.expected_num_u = static_cast<int>(raw.at("expected_num_int_shifts").ival.to_i64());
    if (raw.obj.count("expected_max_simul_dim"))
        pc.expected_max_dim = static_cast<int>(raw.at("expected_max_simul_dim").ival.to_i64());

    for (const auto& jf : raw.at("facets").arr) {
        Facet f;
        for (const auto& c : jf.at("a").arr) f.a.push_back(jval_to_rat(c));
        if (static_cast<int>(f.a.size()) != pc.dim) throw std::runtime_error("Facet dimension mismatch");
        f.b = jval_to_rat(jf.at("b"));
        pc.facets.push_back(std::move(f));
    }
    for (const auto& jv : raw.at("vertices").arr) {
        Vec v;
        for (const auto& c : jv.arr) v.push_back(jval_to_rat(c));
        if (static_cast<int>(v.size()) != pc.dim) throw std::runtime_error("Vertex dimension mismatch");
        pc.verts.push_back(std::move(v));
    }
    for (const auto& jr : raw.at("vertex_rays").arr) {
        RayCert rc;
        for (const auto& c : jr.at("w").arr) rc.w.push_back(jval_to_rat(c));
        for (const auto& c : jr.at("u").arr) rc.u.push_back(jval_to_rat(c));
        rc.t_max = jval_to_rat(jr.at("t_max"));
        if (static_cast<int>(rc.w.size()) != pc.dim || static_cast<int>(rc.u.size()) != pc.dim)
            throw std::runtime_error("Ray dimension mismatch");
        pc.rays.push_back(std::move(rc));
    }
    return pc;
}

static bool verify_parsed_cert(const ParsedCert& pc, std::string& msg, int& out_nu, int& out_mdim) {
    if (static_cast<int>(pc.facets.size()) < 2 * pc.dim) {
        msg = "Facet count < 2*dim (violates Codenotti-Freyer-Krivokuca)";
        return false;
    }
    std::vector<Vec> comp_verts;
    if (!enumerate_extreme_vertices_v2(pc.facets, pc.dim, comp_verts, msg)) return false;

    std::set<Vec> s_comp(comp_verts.begin(), comp_verts.end());
    std::set<Vec> s_cert(pc.verts.begin(), pc.verts.end());
    if (pc.verts.size() != comp_verts.size() || s_comp != s_cert) {
        msg = "Extreme vertex set mismatch vs certificate";
        return false;
    }

    if (!verify_z_covering_v2(pc.facets, comp_verts, pc.dim, msg)) return false;
    if (!verify_open_ray_minimality_v2(pc.facets, comp_verts, pc.rays, pc.dim, msg)) return false;

    bool holds = false;
    verify_conj33_simplex(pc.facets, comp_verts, pc.dim, holds, out_nu, out_mdim);
    if (!holds) {
        msg = "Conjecture 3.3 VIOLATED";
        return false;
    }
    msg = "OK";
    return true;
}

static void run_controls(int& passed, int& total) {
    auto require_ctrl = [&](bool cond, const std::string& desc) {
        ++total;
        if (!cond) throw std::runtime_error("Control FAILED: " + desc);
        ++passed;
        std::cout << "  [PASS] Control " << total << ": " << desc << "\n";
    };

    // Control 1: Mandatory Negative Control - Fary's 2D Triangle T = conv{(1,0),(0,1),(-1,-1)}
    {
        std::vector<Facet> fary2 = {
            {{BigRat(1), BigRat(1)}, BigRat(1)},
            {{BigRat(-2), BigRat(1)}, BigRat(1)},
            {{BigRat(1), BigRat(-2)}, BigRat(1)}
        };
        std::vector<Vec> fv2;
        std::string err;
        bool bdd = enumerate_extreme_vertices_v2(fary2, 2, fv2, err);
        bool cov = bdd && verify_z_covering_v2(fary2, fv2, 2, err);
        bool holds = true; int nu = 0, mdim = 0;
        verify_conj33_simplex(fary2, fv2, 2, holds, nu, mdim);
        std::vector<RayCert> bogus;
        for (const auto& v : fv2) bogus.push_back({v, {-v[0], -v[1]}, BigRat(1, 10)});
        bool min_ok = verify_open_ray_minimality_v2(fary2, fv2, bogus, 2, err);
        require_ctrl(bdd && cov && !holds && mdim == 2 && !min_ok,
                     "Mandatory Fary 2D triangle covers Z^2, embeds unimodular simplex w/ interior vertex, and is REJECTED (" + err + ")");
    }

    // Control 2: Mandatory Negative Control - 3D Fary Prism T x [-1/3, 1]
    {
        std::vector<Facet> fary3 = {
            {{BigRat(1), BigRat(1), BigRat(0)}, BigRat(1)},
            {{BigRat(-2), BigRat(1), BigRat(0)}, BigRat(1)},
            {{BigRat(1), BigRat(-2), BigRat(0)}, BigRat(1)},
            {{BigRat(0), BigRat(0), BigRat(-1)}, BigRat(1, 3)},
            {{BigRat(0), BigRat(0), BigRat(1)}, BigRat(1)}
        };
        std::vector<Vec> fv3;
        std::string err;
        bool bdd = enumerate_extreme_vertices_v2(fary3, 3, fv3, err);
        bool cov = bdd && verify_z_covering_v2(fary3, fv3, 3, err);
        bool holds = true; int nu = 0, mdim = 0;
        verify_conj33_simplex(fary3, fv3, 3, holds, nu, mdim);
        std::vector<RayCert> bogus;
        for (const auto& v : fv3) bogus.push_back({v, {-v[0], -v[1], BigRat(1, 3) - v[2]}, BigRat(1, 10)});
        bool min_ok = verify_open_ray_minimality_v2(fary3, fv3, bogus, 3, err);
        require_ctrl(bdd && cov && !holds && mdim == 3 && !min_ok,
                     "3D Fary prism T x [-1/3,1] covers Z^3, embeds 3D unimodular simplex w/ interior vertex, and is REJECTED");
    }

    // Control 3: Over-inflated 6-facet 2D hexagon {|x|<=2/3, |y|<=2/3, |x+y|<=2/3} (area 4/3 > 1)
    {
        std::vector<Facet> overhex = {
            {{BigRat(1), BigRat(0)}, BigRat(2, 3)}, {{BigRat(-1), BigRat(0)}, BigRat(2, 3)},
            {{BigRat(0), BigRat(1)}, BigRat(2, 3)}, {{BigRat(0), BigRat(-1)}, BigRat(2, 3)},
            {{BigRat(1), BigRat(1)}, BigRat(2, 3)}, {{BigRat(-1), BigRat(-1)}, BigRat(2, 3)}
        };
        std::vector<Vec> ov; std::string err;
        bool bdd = enumerate_extreme_vertices_v2(overhex, 2, ov, err);
        bool cov = bdd && verify_z_covering_v2(overhex, ov, 2, err);
        std::vector<RayCert> bogus;
        for (const auto& v : ov) bogus.push_back({v, {-v[0], -v[1]}, BigRat(1, 10)});
        bool min_ok = verify_open_ray_minimality_v2(overhex, ov, bogus, 2, err);
        require_ctrl(bdd && cov && !min_ok, "Over-inflated 6-facet 2D hexagon (area 4/3) rejected (" + err + ")");
    }

    // Control 4: Unbounded Prism Rejection Control (missing upper x_2 <= 1 facet!)
    {
        std::vector<Facet> unbdd = {
            {{BigRat(-1), BigRat(0), BigRat(0)}, BigRat(0)}, {{BigRat(1), BigRat(0), BigRat(0)}, BigRat(1)},
            {{BigRat(0), BigRat(-1), BigRat(0)}, BigRat(0)}, {{BigRat(0), BigRat(1), BigRat(0)}, BigRat(1)},
            {{BigRat(0), BigRat(0), BigRat(-1)}, BigRat(0)}
        };
        std::vector<Vec> uv; std::string err;
        bool bdd = enumerate_extreme_vertices_v2(unbdd, 3, uv, err);
        require_ctrl(!bdd, "Unbounded half-cylinder [0,1]^2 x [0,+inf) rejected by recession-cone LP (" + err + ")");
    }

    // Control 5: Positive Control - Exact 2D Tiling Hexagon
    {
        std::vector<Facet> hex = {
            {{BigRat(2), BigRat(1)}, BigRat(1)}, {{BigRat(-2), BigRat(-1)}, BigRat(1)},
            {{BigRat(1), BigRat(2)}, BigRat(1)}, {{BigRat(-1), BigRat(-2)}, BigRat(1)},
            {{BigRat(1), BigRat(-1)}, BigRat(1)}, {{BigRat(-1), BigRat(1)}, BigRat(1)}
        };
        std::vector<Vec> hv; std::string err;
        bool bdd = enumerate_extreme_vertices_v2(hex, 2, hv, err);
        bool cov = bdd && verify_z_covering_v2(hex, hv, 2, err);
        std::vector<RayCert> hrays;
        for (const auto& v : hv) hrays.push_back({v, {-v[0], -v[1]}, BigRat(1, 4)});
        bool min_ok = verify_open_ray_minimality_v2(hex, hv, hrays, 2, err);
        bool holds = false; int nu = -1, mdim = -1;
        verify_conj33_simplex(hex, hv, 2, holds, nu, mdim);
        require_ctrl(bdd && cov && min_ok && holds && nu == 0 && mdim == 0,
                     "Positive Control: 2D tiling hexagon passes Simplex covering, U_0(K) minimality, and Conj. 3.3");
    }

    // Control 6: Positive Control - 3D Unit Cube [0, 1]^3
    {
        std::vector<Facet> cube3 = {
            {{BigRat(-1), BigRat(0), BigRat(0)}, BigRat(0)}, {{BigRat(1), BigRat(0), BigRat(0)}, BigRat(1)},
            {{BigRat(0), BigRat(-1), BigRat(0)}, BigRat(0)}, {{BigRat(0), BigRat(1), BigRat(0)}, BigRat(1)},
            {{BigRat(0), BigRat(0), BigRat(-1)}, BigRat(0)}, {{BigRat(0), BigRat(0), BigRat(1)}, BigRat(1)}
        };
        std::vector<Vec> cv; std::string err;
        bool bdd = enumerate_extreme_vertices_v2(cube3, 3, cv, err);
        bool cov = bdd && verify_z_covering_v2(cube3, cv, 3, err);
        std::vector<RayCert> crays;
        for (const auto& v : cv)
            crays.push_back({v, {BigRat(1, 2) - v[0], BigRat(1, 2) - v[1], BigRat(1, 2) - v[2]}, BigRat(1, 2)});
        bool min_ok = verify_open_ray_minimality_v2(cube3, cv, crays, 3, err);
        bool holds = false; int nu = -1, mdim = -1;
        verify_conj33_simplex(cube3, cv, 3, holds, nu, mdim);
        require_ctrl(bdd && cov && min_ok && holds && nu == 0,
                     "Positive Control: 3D unit cube [0,1]^3 passes Simplex covering, U_0(K) minimality, and Conj. 3.3");
    }
}

static void run_tampers(const JVal& raw_sample, const ParsedCert& sample, int& passed, int& total) {
    auto expect_fail = [&](const ParsedCert& mut, const std::string& desc) {
        ++total;
        std::string msg; int nu = 0, md = 0;
        if (verify_parsed_cert(mut, msg, nu, md))
            throw std::runtime_error("Tamper NOT rejected: " + desc);
        ++passed;
        std::cout << "  [PASS] Tamper " << total << " rejected (" << desc << "): " << msg << "\n";
    };

    // Tamper 1: Shrink facet 0 RHS inward by 1/10 (breaks Z^n covering!)
    {
        ParsedCert t1 = sample;
        t1.facets[0].b = t1.facets[0].b - BigRat(1, 10);
        std::string dummy;
        enumerate_extreme_vertices_v2(t1.facets, t1.dim, t1.verts, dummy);
        expect_fail(t1, "Shrunk facet RHS breaking Z^n covering");
    }

    // Tamper 2: Inflate all facets by +1 (breaks minimality!)
    {
        ParsedCert t2 = sample;
        for (auto& f : t2.facets) f.b = f.b + BigRat(1);
        std::string dummy;
        enumerate_extreme_vertices_v2(t2.facets, t2.dim, t2.verts, dummy);
        t2.rays.clear();
        for (const auto& v : t2.verts) {
            Vec u(t2.dim);
            for (int c = 0; c < t2.dim; ++c) u[c] = v[c].is_zero() ? BigRat(1) : -v[c];
            t2.rays.push_back({v, u, BigRat(1, 20)});
        }
        expect_fail(t2, "Inflated non-minimal covering body");
    }

    // Tamper 3: Zero ray vector u = 0
    {
        ParsedCert t3 = sample;
        t3.rays[0].u.assign(t3.dim, BigRat(0));
        expect_fail(t3, "Zero ray direction u = 0");
    }

    // Tamper 4: Zero t_max = 0
    {
        ParsedCert t4 = sample;
        t4.rays[0].t_max = BigRat(0);
        expect_fail(t4, "Zero ray length t_max = 0");
    }

    // Tamper 5: Negative t_max = -1/4
    {
        ParsedCert t5 = sample;
        t5.rays[0].t_max = BigRat(-1, 4);
        expect_fail(t5, "Negative ray length t_max = -1/4");
    }

    // Tamper 6: Oversized t_max = 100
    {
        ParsedCert t6 = sample;
        t6.rays[0].t_max = BigRat(100);
        expect_fail(t6, "Oversized t_max = 100 exiting U_0(K)");
    }

    // Tamper 7: Flipped outward ray -u
    {
        ParsedCert t7 = sample;
        for (auto& x : t7.rays[0].u) x = -x;
        expect_fail(t7, "Flipped outward ray -u");
    }

    // Tamper 8: Dropped extreme vertex
    {
        ParsedCert t8 = sample;
        t8.verts.pop_back();
        t8.rays.pop_back();
        expect_fail(t8, "Dropped extreme vertex in certificate");
    }

    // Tamper 9: Decimal string literal "0.5" in JSON rational field
    {
        ++total;
        JVal jmut = raw_sample;
        jmut.obj["facets"].arr[0].obj["b"].kind = JVal::J_STR;
        jmut.obj["facets"].arr[0].obj["b"].sval = "0.5";
        bool caught = false;
        try {
            (void)parse_cert_jval(jmut);
        } catch (const std::exception&) {
            caught = true;
        }
        if (!caught) throw std::runtime_error("Decimal string literal '0.5' was not rejected");
        ++passed;
        std::cout << "  [PASS] Tamper " << total << " rejected (Decimal string literal '0.5' in rational field)\n";
    }

    // Tamper 10: Raw JSON decimal token rejected by StrictJsonParser
    {
        ++total;
        bool caught = false;
        try {
            (void)StrictJsonParser::parse_full("{\"x\": 0.25}");
        } catch (const std::exception&) {
            caught = true;
        }
        if (!caught) throw std::runtime_error("Raw JSON decimal token was not rejected");
        ++passed;
        std::cout << "  [PASS] Tamper " << total << " rejected (Raw JSON decimal token 0.25)\n";
    }
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string cert_path = "certs/x58_certificates.json";
    if (argc > 1) cert_path = argv[1];

    std::cout << "=================================================================\n";
    std::cout << "X-58 Clean-Room Exact Rational Verifier V2 (`verify_x58_cpp.cpp`)\n";
    std::cout << "Arithmetic: Custom Arbitrary-Precision `BigInt` / `BigRat` ONLY\n";
    std::cout << "Algorithms: Two-Phase Bland Simplex LP + (n-1)-Facet RREF Lines\n";
    std::cout << "=================================================================\n";

    std::cout << "\n[1/3] Running Positive & Mandatory Negative Controls...\n";
    int c_pass = 0, c_tot = 0;
    run_controls(c_pass, c_tot);

    std::cout << "\n[2/3] Loading & Verifying Benchmark Certificates from " << cert_path << "...\n";
    std::ifstream in(cert_path);
    if (!in) {
        std::cerr << "Failed to open certificate file: " << cert_path << "\n";
        return 1;
    }
    std::ostringstream buf;
    buf << in.rdbuf();
    JVal root = StrictJsonParser::parse_full(buf.str());
    const auto& jcerts = root.at("certificates").arr;
    if (jcerts.empty()) {
        std::cerr << "Certificate list is empty!\n";
        return 1;
    }

    int cert_pass = 0;
    ParsedCert first_parsed;
    for (size_t i = 0; i < jcerts.size(); ++i) {
        ParsedCert pc = parse_cert_jval(jcerts[i]);
        if (i == 0) first_parsed = pc;
        std::string msg;
        int nu = 0, mdim = 0;
        if (!verify_parsed_cert(pc, msg, nu, mdim)) {
            std::cerr << "Certificate " << pc.id << " FAILED V2 verification: " << msg << "\n";
            return 1;
        }
        if (nu != pc.expected_num_u || mdim != pc.expected_max_dim) {
            std::cerr << "Certificate " << pc.id << " invariant mismatch: V2 got (|u|=" << nu
                      << ", max_dim=" << mdim << ") vs expected (" << pc.expected_num_u
                      << ", " << pc.expected_max_dim << ")\n";
            return 1;
        }
        ++cert_pass;
        std::cout << "  [PASS] Cert #" << (cert_pass < 10 ? "0" : "") << cert_pass << " `" << pc.id
                  << "` (dim=" << pc.dim << ", |F|=" << pc.facets.size() << ", |V|=" << pc.verts.size()
                  << ", |u|=" << nu << ", max_simul_dim=" << mdim << " < " << pc.dim << ")\n" << std::flush;
    }

    std::cout << "\n[3/3] Running Adversarial Tamper-Rejection Suite...\n";
    int t_pass = 0, t_tot = 0;
    run_tampers(jcerts[0], first_parsed, t_pass, t_tot);

    int64_t ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "\n=================================================================\n";
    std::cout << "VERIFIER V2 RESULT: PASS (" << c_pass << "/" << c_tot << " controls, "
              << cert_pass << "/" << jcerts.size() << " certificates, "
              << t_pass << "/" << t_tot << " tampers rejected in " << ms << " ms)\n";
    std::cout << "=================================================================\n";
    return 0;
}
