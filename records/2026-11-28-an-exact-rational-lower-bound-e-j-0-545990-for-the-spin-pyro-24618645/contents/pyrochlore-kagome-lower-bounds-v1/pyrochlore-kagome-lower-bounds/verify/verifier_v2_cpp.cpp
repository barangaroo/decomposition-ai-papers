// Clean-Room Verifier V2 (Standalone C++20 BigInt / BigRat — Zero Inexact Types)
// Campaign X-82: Frustrated Spin-1/2 Lattice Ground-State Energy Lower Bounds
//   (3D Pyrochlore Heisenberg Antiferromagnet & 2D Kagome Heisenberg Antiferromagnet)
// Compile: /usr/bin/clang++ -std=c++20 -O2 -Wall -Wextra -Werror verifier_v2_cpp.cpp -o verifier_v2_cpp

#include <algorithm>
#include <array>
#include <cctype>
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
#include <utility>
#include <vector>

namespace {

constexpr uint32_t BASE = 1000000000U;

struct BigInt {
    bool neg = false;
    std::vector<uint32_t> limbs;

    BigInt() = default;

    explicit BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t uv = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            while (uv > 0) {
                limbs.push_back(static_cast<uint32_t>(uv % BASE));
                uv /= BASE;
            }
        } else if (v > 0) {
            uint64_t uv = static_cast<uint64_t>(v);
            while (uv > 0) {
                limbs.push_back(static_cast<uint32_t>(uv % BASE));
                uv /= BASE;
            }
        }
    }

    static BigInt from_u128(unsigned __int128 uv, bool is_neg) {
        BigInt res;
        while (uv > 0) {
            res.limbs.push_back(static_cast<uint32_t>(uv % BASE));
            uv /= BASE;
        }
        res.neg = is_neg && !res.limbs.empty();
        return res;
    }

    static BigInt from_i128(__int128 v) {
        if (v < 0) {
            unsigned __int128 uv = static_cast<unsigned __int128>(-(v + 1)) + 1U;
            return from_u128(uv, true);
        }
        return from_u128(static_cast<unsigned __int128>(v), false);
    }

    static BigInt from_string(const std::string& s) {
        if (s.empty()) throw std::runtime_error("empty BigInt string");
        size_t pos = 0;
        bool is_n = false;
        if (s[pos] == '-') {
            is_n = true;
            ++pos;
        } else if (s[pos] == '+') {
            ++pos;
        }
        if (pos >= s.size()) throw std::runtime_error("bad BigInt sign");
        BigInt res;
        for (size_t i = s.size(); i > pos;) {
            size_t start = (i >= pos + 9) ? (i - 9) : pos;
            uint32_t chunk = 0;
            for (size_t k = start; k < i; ++k) {
                if (!std::isdigit(static_cast<unsigned char>(s[k]))) {
                    throw std::runtime_error("non-digit in BigInt");
                }
                chunk = chunk * 10U + static_cast<uint32_t>(s[k] - '0');
            }
            res.limbs.push_back(chunk);
            i = start;
        }
        res.neg = is_n;
        res.trim();
        return res;
    }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0U) {
            limbs.pop_back();
        }
        if (limbs.empty()) neg = false;
    }

    bool is_zero() const { return limbs.empty(); }
    bool is_neg() const { return neg && !limbs.empty(); }
    bool is_pos() const { return !neg && !limbs.empty(); }

    BigInt abs_val() const {
        BigInt r = *this;
        r.neg = false;
        return r;
    }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.limbs.empty()) r.neg = !r.neg;
        return r;
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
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

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n, 0U);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry;
            if (i < a.limbs.size()) sum += a.limbs[i];
            if (i < b.limbs.size()) sum += b.limbs[i];
            r.limbs[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
        }
        if (carry > 0) r.limbs.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.limbs.resize(a.limbs.size(), 0U);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            int64_t diff = static_cast<int64_t>(a.limbs[i]) - borrow;
            if (i < b.limbs.size()) diff -= static_cast<int64_t>(b.limbs[i]);
            if (diff < 0) {
                diff += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.limbs[i] = static_cast<uint32_t>(diff);
        }
        r.trim();
        return r;
    }

    bool operator==(const BigInt& o) const { return neg == o.neg && limbs == o.limbs; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }

    bool operator<(const BigInt& o) const {
        if (neg != o.neg) return neg;
        int c = cmp_abs(*this, o);
        return neg ? (c > 0) : (c < 0);
    }
    bool operator<=(const BigInt& o) const { return (*this < o) || (*this == o); }
    bool operator>(const BigInt& o) const { return o < *this; }
    bool operator>=(const BigInt& o) const { return !(*this < o); }

    BigInt operator+(const BigInt& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        if (neg == o.neg) {
            BigInt r = add_abs(*this, o);
            r.neg = neg;
            return r;
        }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.neg = neg;
            return r;
        }
        BigInt r = sub_abs(o, *this);
        r.neg = o.neg;
        return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt& operator+=(const BigInt& o) { *this = *this + o; return *this; }
    BigInt& operator-=(const BigInt& o) { *this = *this - o; return *this; }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.limbs.assign(limbs.size() + o.limbs.size(), 0U);
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = limbs[i];
            for (size_t j = 0; j < o.limbs.size(); ++j) {
                uint64_t cur = r.limbs[i + j] + ai * o.limbs[j] + carry;
                r.limbs[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            if (carry > 0) {
                r.limbs[i + o.limbs.size()] += static_cast<uint32_t>(carry);
            }
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    BigInt mul_u32(uint32_t m) const {
        if (is_zero() || m == 0U) return BigInt(0);
        BigInt r;
        r.limbs.resize(limbs.size(), 0U);
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs[i]) * m + carry;
            r.limbs[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry > 0) r.limbs.push_back(static_cast<uint32_t>(carry));
        r.neg = neg;
        return r;
    }

    bool fits_u128() const { return limbs.size() <= 4; }

    unsigned __int128 to_u128_abs() const {
        unsigned __int128 v = 0;
        for (size_t i = limbs.size(); i > 0; --i) {
            v = v * BASE + limbs[i - 1];
        }
        return v;
    }

    int64_t to_i64() const {
        if (limbs.size() > 3) throw std::runtime_error("BigInt overflow in to_i64");
        unsigned __int128 uv = to_u128_abs();
        if (!neg) {
            if (uv > static_cast<unsigned __int128>(INT64_MAX)) throw std::runtime_error("to_i64 > max");
            return static_cast<int64_t>(uv);
        }
        unsigned __int128 lim = static_cast<unsigned __int128>(INT64_MAX) + 1U;
        if (uv > lim) throw std::runtime_error("to_i64 < min");
        if (uv == lim) return INT64_MIN;
        return -static_cast<int64_t>(uv);
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        std::ostringstream oss;
        if (neg) oss << '-';
        oss << limbs.back();
        for (size_t i = limbs.size() - 1; i > 0; --i) {
            std::string s = std::to_string(limbs[i - 1]);
            if (s.size() < 9) oss << std::string(9 - s.size(), '0');
            oss << s;
        }
        return oss.str();
    }

    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        int cmp = cmp_abs(a, b);
        if (cmp < 0) return {BigInt(0), a.abs_val()};
        if (cmp == 0) return {BigInt(1), BigInt(0)};
        if (a.fits_u128() && b.fits_u128()) {
            unsigned __int128 ua = a.to_u128_abs();
            unsigned __int128 ub = b.to_u128_abs();
            return {from_u128(ua / ub, false), from_u128(ua % ub, false)};
        }
        BigInt b_abs = b.abs_val();
        BigInt quot;
        quot.limbs.assign(a.limbs.size(), 0U);
        BigInt rem;
        for (size_t idx = a.limbs.size(); idx > 0; --idx) {
            uint32_t d = a.limbs[idx - 1];
            if (!rem.is_zero()) {
                rem.limbs.insert(rem.limbs.begin(), d);
            } else if (d != 0U) {
                rem.limbs.push_back(d);
            }
            if (cmp_abs(rem, b_abs) < 0) {
                quot.limbs[idx - 1] = 0U;
                continue;
            }
            uint32_t lo = 1U, hi = BASE - 1U, best = 0U;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2U;
                BigInt prod = b_abs.mul_u32(mid);
                if (cmp_abs(prod, rem) <= 0) {
                    best = mid;
                    lo = mid + 1U;
                } else {
                    hi = mid - 1U;
                }
            }
            quot.limbs[idx - 1] = best;
            rem = sub_abs(rem, b_abs.mul_u32(best));
        }
        quot.trim();
        rem.trim();
        return {quot, rem};
    }

    static BigInt div_exact(const BigInt& a, const BigInt& b_pos) {
        if (a.is_zero()) return BigInt(0);
        auto [q, r] = divmod_abs(a, b_pos.abs_val());
        if (!r.is_zero()) throw std::runtime_error("inexact division in div_exact");
        q.neg = (a.neg != b_pos.neg);
        return q;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a.neg = false;
        b.neg = false;
        while (!b.is_zero()) {
            if (a.fits_u128() && b.fits_u128()) {
                unsigned __int128 ua = a.to_u128_abs();
                unsigned __int128 ub = b.to_u128_abs();
                while (ub != 0) {
                    unsigned __int128 t = ua % ub;
                    ua = ub;
                    ub = t;
                }
                return from_u128(ua, false);
            }
            auto [q, r] = divmod_abs(a, b);
            (void)q;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    static BigInt lcm(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return BigInt(0);
        BigInt g = gcd(a, b);
        return div_exact(a.abs_val(), g) * b.abs_val();
    }
};

struct BigRat {
    BigInt num{0};
    BigInt den{1};

    BigRat() = default;
    explicit BigRat(int64_t n) : num(n), den(1) {}
    BigRat(int64_t n, int64_t d) : num(n), den(d) { normalize(); }
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
        if (den.neg) {
            den.neg = false;
            if (!num.is_zero()) num.neg = !num.neg;
        }
        if (num.is_zero()) {
            den = BigInt(1);
            return;
        }
        BigInt g = BigInt::gcd(num, den);
        if (g != BigInt(1)) {
            num = BigInt::div_exact(num, g);
            den = BigInt::div_exact(den, g);
        }
    }

    bool is_zero() const { return num.is_zero(); }
    bool is_neg() const { return num.is_neg(); }
    bool is_pos() const { return num.is_pos(); }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return (num * o.den) < (o.num * den); }
    bool operator>(const BigRat& o) const { return o < *this; }

    BigRat operator+(const BigRat& o) const { return BigRat(num * o.den + o.num * den, den * o.den); }
    BigRat operator-(const BigRat& o) const { return BigRat(num * o.den - o.num * den, den * o.den); }
    BigRat operator*(const BigRat& o) const { return BigRat(num * o.num, den * o.den); }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat div by zero");
        return BigRat(num * o.den, den * o.num);
    }
};

// ============================================================================
// Pure-Integer JSON Parser (Rejects Decimal / Exponent Tokens)
// ============================================================================

struct JsonVal {
    enum Kind { Null, Bool, Int, Str, Arr, Obj } kind = Null;
    bool bval = false;
    BigInt ival;
    std::string sval;
    std::vector<JsonVal> aval;
    std::map<std::string, JsonVal> oval;

    const JsonVal& at(const std::string& k) const {
        auto it = oval.find(k);
        if (it == oval.end()) throw std::runtime_error("missing JSON key: " + k);
        return it->second;
    }
    int64_t as_i64() const {
        if (kind != Int) throw std::runtime_error("expected JSON integer");
        return ival.to_i64();
    }
    const BigInt& as_bigint() const {
        if (kind != Int) throw std::runtime_error("expected JSON BigInt");
        return ival;
    }
    const std::string& as_str() const {
        if (kind != Str) throw std::runtime_error("expected JSON string");
        return sval;
    }
    const std::vector<JsonVal>& as_arr() const {
        if (kind != Arr) throw std::runtime_error("expected JSON array");
        return aval;
    }
};

class PureIntJsonParser {
    const std::string& src;
    size_t pos = 0;

    void skip_ws() {
        while (pos < src.size() && std::isspace(static_cast<unsigned char>(src[pos]))) ++pos;
    }

    std::string parse_str() {
        if (src[pos] != '"') throw std::runtime_error("expected '\"'");
        ++pos;
        std::string out;
        while (pos < src.size()) {
            char c = src[pos++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos >= src.size()) throw std::runtime_error("unterminated escape");
                char e = src[pos++];
                if (e == '"' || e == '\\' || e == '/') out.push_back(e);
                else if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else if (e == 'r') out.push_back('\r');
                else out.push_back(e);
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("unterminated JSON string");
    }

public:
    explicit PureIntJsonParser(const std::string& s) : src(s) {}

    JsonVal parse_val() {
        skip_ws();
        if (pos >= src.size()) throw std::runtime_error("unexpected EOF in JSON");
        char c = src[pos];
        if (c == '"') {
            JsonVal v;
            v.kind = JsonVal::Str;
            v.sval = parse_str();
            return v;
        }
        if (c == '[') {
            ++pos;
            JsonVal v;
            v.kind = JsonVal::Arr;
            skip_ws();
            if (pos < src.size() && src[pos] == ']') { ++pos; return v; }
            while (true) {
                v.aval.push_back(parse_val());
                skip_ws();
                if (pos < src.size() && src[pos] == ',') { ++pos; continue; }
                if (pos < src.size() && src[pos] == ']') { ++pos; break; }
                throw std::runtime_error("expected ',' or ']' in array");
            }
            return v;
        }
        if (c == '{') {
            ++pos;
            JsonVal v;
            v.kind = JsonVal::Obj;
            skip_ws();
            if (pos < src.size() && src[pos] == '}') { ++pos; return v; }
            while (true) {
                skip_ws();
                std::string k = parse_str();
                skip_ws();
                if (pos >= src.size() || src[pos] != ':') throw std::runtime_error("expected ':'");
                ++pos;
                v.oval[k] = parse_val();
                skip_ws();
                if (pos < src.size() && src[pos] == ',') { ++pos; continue; }
                if (pos < src.size() && src[pos] == '}') { ++pos; break; }
                throw std::runtime_error("expected ',' or '}' in object");
            }
            return v;
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            size_t start = pos;
            if (src[pos] == '-') ++pos;
            if (pos >= src.size() || !std::isdigit(static_cast<unsigned char>(src[pos]))) {
                throw std::runtime_error("malformed integer token");
            }
            while (pos < src.size() && std::isdigit(static_cast<unsigned char>(src[pos]))) ++pos;
            if (pos < src.size() && (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E')) {
                throw std::runtime_error("rejected non-integer numeric token in JSON");
            }
            JsonVal v;
            v.kind = JsonVal::Int;
            v.ival = BigInt::from_string(src.substr(start, pos - start));
            return v;
        }
        if (src.compare(pos, 4, "true") == 0) {
            pos += 4;
            JsonVal v; v.kind = JsonVal::Bool; v.bval = true; return v;
        }
        if (src.compare(pos, 5, "false") == 0) {
            pos += 5;
            JsonVal v; v.kind = JsonVal::Bool; v.bval = false; return v;
        }
        if (src.compare(pos, 4, "null") == 0) {
            pos += 4;
            JsonVal v; v.kind = JsonVal::Null; return v;
        }
        throw std::runtime_error("unexpected character in JSON");
    }

    void ensure_eof() {
        skip_ws();
        if (pos != src.size()) throw std::runtime_error("trailing data after JSON root");
    }
};

JsonVal load_pure_integer_json_file(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) throw std::runtime_error("cannot open file: " + path);
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string raw = ss.str();

    bool in_str = false;
    bool esc = false;
    for (size_t i = 0; i < raw.size(); ++i) {
        char ch = raw[i];
        if (in_str) {
            if (esc) esc = false;
            else if (ch == '\\') esc = true;
            else if (ch == '"') in_str = false;
        } else {
            if (ch == '"') in_str = true;
            else if (ch == '.' || ch == 'e' || ch == 'E') {
                throw std::runtime_error("non-integer token char found outside JSON string");
            }
        }
    }

    PureIntJsonParser parser(raw);
    JsonVal root = parser.parse_val();
    parser.ensure_eof();
    if (root.kind != JsonVal::Obj) throw std::runtime_error("JSON root must be object");
    return root;
}

// ============================================================================
// Lattice & Space-Group Specifications
// ============================================================================

using Coord = std::vector<int64_t>;
using Perm = std::vector<int>;
using Pairing = std::vector<std::pair<int, int>>;
using CoordPairingKey = std::vector<std::pair<Coord, Coord>>;

struct AffineOp {
    std::vector<std::vector<int64_t>> mat;
    Coord shift;
};

struct LatticeSpec {
    std::string name;
    int dim = 0;
    std::vector<Coord> basis;
    std::vector<AffineOp> point_ops;
    int64_t nn_dist2 = 0;
    int64_t bonds_per_site = 0;

    bool is_trans(const Coord& d) const {
        if (name == "Pyrochlore3D") {
            if (d[0] % 4 != 0 || d[1] % 4 != 0 || d[2] % 4 != 0) return false;
            int64_t s = (d[0] / 4) + (d[1] / 4) + (d[2] / 4);
            return (s % 2 == 0);
        }
        return (d[0] % 2 == 0) && (d[1] % 2 == 0);
    }

    bool is_valid_site(const Coord& pt) const {
        if (static_cast<int>(pt.size()) != dim) return false;
        if (name == "Pyrochlore3D") {
            for (const auto& b : basis) {
                if (is_trans({pt[0] - b[0], pt[1] - b[1], pt[2] - b[2]})) return true;
            }
            return false;
        }
        return (pt[0] % 2 != 0) || (pt[1] % 2 != 0);
    }

    int64_t dist2(const Coord& u, const Coord& v) const {
        if (name == "Pyrochlore3D") {
            int64_t dx = u[0] - v[0], dy = u[1] - v[1], dz = u[2] - v[2];
            return dx * dx + dy * dy + dz * dz;
        }
        int64_t du = u[0] - v[0], dv = u[1] - v[1];
        return du * du + du * dv + dv * dv;
    }
};

Coord apply_affine(const AffineOp& op, const Coord& pt) {
    int d = static_cast<int>(op.shift.size());
    Coord out(d, 0);
    for (int r = 0; r < d; ++r) {
        int64_t s = op.shift[r];
        for (int c = 0; c < d; ++c) s += op.mat[r][c] * pt[c];
        out[r] = s;
    }
    return out;
}

LatticeSpec get_lattice_spec(const std::string& name) {
    LatticeSpec spec;
    spec.name = name;
    if (name == "Pyrochlore3D") {
        spec.dim = 3;
        spec.basis = {{-1, -1, -1}, {-1, 1, 1}, {1, -1, 1}, {1, 1, -1}};
        spec.nn_dist2 = 8;
        spec.bonds_per_site = 3;
        std::array<int, 3> p = {0, 1, 2};
        do {
            for (int s0 : {-1, 1}) {
                for (int s1 : {-1, 1}) {
                    for (int s2 : {-1, 1}) {
                        if (s0 * s1 * s2 == 1) {
                            std::vector<std::vector<int64_t>> m(3, std::vector<int64_t>(3, 0));
                            m[0][p[0]] = s0; m[1][p[1]] = s1; m[2][p[2]] = s2;
                            spec.point_ops.push_back({m, {0, 0, 0}});
                            std::vector<std::vector<int64_t>> nm(3, std::vector<int64_t>(3, 0));
                            for (int r = 0; r < 3; ++r)
                                for (int c = 0; c < 3; ++c) nm[r][c] = -m[r][c];
                            spec.point_ops.push_back({nm, {-2, -2, -2}});
                        }
                    }
                }
            }
        } while (std::next_permutation(p.begin(), p.end()));
        return spec;
    }
    if (name == "Kagome2D") {
        spec.dim = 2;
        spec.basis = {{1, 0}, {0, 1}, {1, 1}};
        spec.nn_dist2 = 1;
        spec.bonds_per_site = 2;
        auto mul2 = [](const std::vector<std::vector<int64_t>>& a, const std::vector<std::vector<int64_t>>& b) {
            return std::vector<std::vector<int64_t>>{
                {a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]},
                {a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]}
            };
        };
        std::vector<std::vector<int64_t>> c6 = {{0, -1}, {1, 1}};
        std::vector<std::vector<int64_t>> refl = {{0, 1}, {1, 0}};
        std::vector<std::vector<int64_t>> cur = {{1, 0}, {0, 1}};
        for (int k = 0; k < 6; ++k) {
            spec.point_ops.push_back({cur, {0, 0}});
            spec.point_ops.push_back({mul2(refl, cur), {0, 0}});
            cur = mul2(c6, cur);
        }
        return spec;
    }
    throw std::runtime_error("unknown lattice: " + name);
}

std::vector<Perm> find_geo_automorphisms(const std::vector<Coord>& coords, const LatticeSpec& spec) {
    std::map<Coord, int> coord_to_idx;
    int n = static_cast<int>(coords.size());
    for (int i = 0; i < n; ++i) coord_to_idx[coords[i]] = i;
    std::set<Perm> perms;
    for (const auto& op : spec.point_ops) {
        std::vector<Coord> rot(n);
        for (int i = 0; i < n; ++i) rot[i] = apply_affine(op, coords[i]);
        for (int j = 0; j < n; ++j) {
            Coord sh(spec.dim);
            for (int k = 0; k < spec.dim; ++k) sh[k] = coords[j][k] - rot[0][k];
            if (spec.is_trans(sh)) {
                Perm pm(n);
                bool ok = true;
                for (int r = 0; r < n; ++r) {
                    Coord mapped(spec.dim);
                    for (int k = 0; k < spec.dim; ++k) mapped[k] = rot[r][k] + sh[k];
                    auto it = coord_to_idx.find(mapped);
                    if (it == coord_to_idx.end()) { ok = false; break; }
                    pm[r] = it->second;
                }
                if (ok) perms.insert(pm);
            }
        }
    }
    return std::vector<Perm>(perms.begin(), perms.end());
}

CoordPairingKey canonical_pairing_key(const std::vector<std::pair<Coord, Coord>>& pr, const LatticeSpec& spec) {
    int m = static_cast<int>(pr.size());
    std::vector<Coord> pts;
    pts.reserve(2 * m);
    for (const auto& ab : pr) { pts.push_back(ab.first); pts.push_back(ab.second); }
    bool has_best = false;
    CoordPairingKey best;
    for (const auto& op : spec.point_ops) {
        std::vector<Coord> img(2 * m);
        for (int i = 0; i < 2 * m; ++i) img[i] = apply_affine(op, pts[i]);
        for (int anc = 0; anc < 2 * m; ++anc) {
            bool found_sh = false;
            Coord sh(spec.dim, 0);
            for (const auto& b : spec.basis) {
                Coord diff(spec.dim);
                for (int k = 0; k < spec.dim; ++k) diff[k] = img[anc][k] - b[k];
                if (spec.is_trans(diff)) { sh = diff; found_sh = true; break; }
            }
            if (!found_sh) throw std::runtime_error("missing unit-cell shift");
            CoordPairingKey cand(m);
            for (int r = 0; r < m; ++r) {
                Coord u(spec.dim), v(spec.dim);
                for (int k = 0; k < spec.dim; ++k) {
                    u[k] = img[2 * r][k] - sh[k];
                    v[k] = img[2 * r + 1][k] - sh[k];
                }
                cand[r] = (u < v) ? std::make_pair(u, v) : std::make_pair(v, u);
            }
            std::sort(cand.begin(), cand.end());
            if (!has_best || cand < best) { best = std::move(cand); has_best = true; }
        }
    }
    return best;
}

// ============================================================================
// Exact Rational LDL^T & BigInt Cholesky-SDD Verifiers
// ============================================================================

bool exact_ldlt_psd_bigrat(const std::vector<std::vector<BigInt>>& mat) {
    size_t n = mat.size();
    std::vector<std::vector<BigRat>> a(n, std::vector<BigRat>(n));
    for (size_t i = 0; i < n; ++i) {
        if (mat[i].size() != n) return false;
        for (size_t j = 0; j < n; ++j) a[i][j] = BigRat(mat[i][j], BigInt(1));
    }
    for (size_t i = 0; i < n; ++i)
        for (size_t j = i + 1; j < n; ++j)
            if (a[i][j] != a[j][i]) return false;

    std::vector<bool> used(n, false);
    for (size_t step = 0; step < n; ++step) {
        int piv = -1;
        for (size_t i = 0; i < n; ++i) {
            if (!used[i]) {
                if (a[i][i].is_neg()) return false;
                if (a[i][i].is_pos() && piv == -1) piv = static_cast<int>(i);
            }
        }
        if (piv == -1) {
            for (size_t i = 0; i < n; ++i)
                if (!used[i])
                    for (size_t j = 0; j < n; ++j)
                        if (!used[j] && !a[i][j].is_zero()) return false;
            return true;
        }
        used[piv] = true;
        BigRat dp = a[piv][piv];
        for (size_t i = 0; i < n; ++i) {
            if (!used[i] && !a[i][piv].is_zero()) {
                BigRat fac = a[i][piv] / dp;
                for (size_t j = i; j < n; ++j) {
                    if (!used[j]) {
                        BigRat v = a[i][j] - fac * a[piv][j];
                        a[i][j] = v;
                        a[j][i] = v;
                    }
                }
            }
        }
    }
    return true;
}

std::pair<bool, bool> check_cholesky_sdd_bigint(
    const BigInt& q,
    const std::vector<std::vector<BigInt>>& mat,
    const std::vector<std::vector<BigInt>>& l0
) {
    if (!q.is_pos()) return {false, false};
    size_t d = mat.size();
    if (d == 0 || l0.size() != d) return {false, false};
    for (size_t i = 0; i < d; ++i) {
        if (mat[i].size() != d || l0[i].size() > 4 * d) return {false, false};
        for (size_t j = i + 1; j < d; ++j) {
            if (mat[i][j] != mat[j][i]) return {false, false};
        }
    }

    // Fast path using __int128 when all entries fit comfortably in int64:
    bool fits_fast = q.fits_u128() && (q.limbs.size() <= 2);
    std::vector<std::vector<int64_t>> l0_fast;
    std::vector<std::vector<int64_t>> m_fast;
    int64_t q_i64 = 0;
    if (fits_fast) {
        try {
            q_i64 = q.to_i64();
            l0_fast.resize(d);
            m_fast.resize(d);
            for (size_t i = 0; i < d; ++i) {
                l0_fast[i].resize(l0[i].size());
                for (size_t k = 0; k < l0[i].size(); ++k) {
                    int64_t v = l0[i][k].to_i64();
                    if (v > 1000000000LL || v < -1000000000LL) { fits_fast = false; break; }
                    l0_fast[i][k] = v;
                }
                if (!fits_fast) break;
                m_fast[i].resize(d);
                for (size_t j = 0; j < d; ++j) {
                    m_fast[i][j] = mat[i][j].to_i64();
                }
            }
        } catch (...) {
            fits_fast = false;
        }
    }

    std::vector<BigInt> off_abs(d, BigInt(0));
    std::vector<BigInt> diag_r(d, BigInt(0));

    if (fits_fast) {
        for (size_t i = 0; i < d; ++i) {
            const auto& ri = l0_fast[i];
            __int128 dot_ii = 0;
            for (int64_t v : ri) dot_ii += static_cast<__int128>(v) * v;
            __int128 dii = static_cast<__int128>(q_i64) * m_fast[i][i] - dot_ii;
            diag_r[i] = BigInt::from_i128(dii);
            for (size_t j = 0; j < i; ++j) {
                const auto& rj = l0_fast[j];
                size_t klen = std::min(ri.size(), rj.size());
                __int128 dot_ij = 0;
                for (size_t k = 0; k < klen; ++k) dot_ij += static_cast<__int128>(ri[k]) * rj[k];
                __int128 rij = static_cast<__int128>(q_i64) * m_fast[i][j] - dot_ij;
                if (rij < 0) rij = -rij;
                BigInt arij = BigInt::from_i128(rij);
                off_abs[i] += arij;
                off_abs[j] += arij;
            }
        }
    } else {
        for (size_t i = 0; i < d; ++i) {
            BigInt dot_ii(0);
            for (const auto& v : l0[i]) dot_ii += v * v;
            diag_r[i] = q * mat[i][i] - dot_ii;
            for (size_t j = 0; j < i; ++j) {
                size_t klen = std::min(l0[i].size(), l0[j].size());
                BigInt dot_ij(0);
                for (size_t k = 0; k < klen; ++k) dot_ij += l0[i][k] * l0[j][k];
                BigInt rij = (q * mat[i][j] - dot_ij).abs_val();
                off_abs[i] += rij;
                off_abs[j] += rij;
            }
        }
    }

    bool all_gt = true;
    for (size_t i = 0; i < d; ++i) {
        if (diag_r[i] < off_abs[i]) return {false, false};
        if (diag_r[i] == off_abs[i]) all_gt = false;
    }
    if (!all_gt) {
        bool tri_full = true;
        for (size_t i = 0; i < d; ++i) {
            if (l0[i].size() != i + 1 || l0[i][i].is_zero()) { tri_full = false; break; }
        }
        all_gt = tri_full;
    }
    return {true, all_gt};
}

// ============================================================================
// First-Principles Group Idempotents & Clebsch-Gordan Engine
// ============================================================================

struct IdempotentSpec {
    std::string name;
    int ir_dim = 1;
    int64_t denom = 1;
    std::map<Perm, int64_t> num_map;
};

Perm compose_perm(const Perm& p1, const Perm& p2) {
    Perm out(p1.size());
    for (size_t i = 0; i < p1.size(); ++i) out[i] = p1[p2[i]];
    return out;
}

Perm invert_perm(const Perm& p) {
    Perm inv(p.size());
    for (size_t i = 0; i < p.size(); ++i) inv[p[i]] = static_cast<int>(i);
    return inv;
}

std::map<Perm, BigRat> mul_group_alg(const std::map<Perm, BigRat>& d1, const std::map<Perm, BigRat>& d2) {
    std::map<Perm, BigRat> out;
    for (const auto& [p1, v1] : d1) {
        for (const auto& [p2, v2] : d2) {
            Perm p = compose_perm(p1, p2);
            auto it = out.find(p);
            BigRat nv = (it == out.end() ? BigRat(0) : it->second) + (v1 * v2);
            if (nv.is_zero()) {
                if (it != out.end()) out.erase(it);
            } else {
                out[p] = nv;
            }
        }
    }
    return out;
}

std::vector<IdempotentSpec> build_verified_idempotents(const std::vector<Perm>& perms, int n) {
    Perm id_p(n);
    for (int i = 0; i < n; ++i) id_p[i] = i;
    size_t g_sz = perms.size();

    std::vector<std::tuple<std::string, int, std::map<Perm, BigRat>>> raw;
    if (g_sz == 1) {
        raw.push_back({"A", 1, {{id_p, BigRat(1)}}});
    } else if (g_sz == 2) {
        Perm g1 = (perms[0] == id_p) ? perms[1] : perms[0];
        raw.push_back({"A+", 1, {{id_p, BigRat(1, 2)}, {g1, BigRat(1, 2)}}});
        raw.push_back({"A-", 1, {{id_p, BigRat(1, 2)}, {g1, BigRat(-1, 2)}}});
    } else if (g_sz == 3) {
        Perm c3 = (perms[0] == id_p) ? perms[1] : perms[0];
        Perm c3_2 = compose_perm(c3, c3);
        raw.push_back({"A", 1, {{id_p, BigRat(1, 3)}, {c3, BigRat(1, 3)}, {c3_2, BigRat(1, 3)}}});
        raw.push_back({"E2", 1, {{id_p, BigRat(2, 3)}, {c3, BigRat(-1, 3)}, {c3_2, BigRat(-1, 3)}}});
    } else if (g_sz == 4) {
        std::vector<Perm> oth;
        for (const auto& p : perms) if (p != id_p) oth.push_back(p);
        raw.push_back({"B0", 1, {{id_p, BigRat(1, 4)}, {oth[0], BigRat(1, 4)}, {oth[1], BigRat(1, 4)}, {oth[2], BigRat(1, 4)}}});
        raw.push_back({"B1", 1, {{id_p, BigRat(1, 4)}, {oth[0], BigRat(1, 4)}, {oth[1], BigRat(-1, 4)}, {oth[2], BigRat(-1, 4)}}});
        raw.push_back({"B2", 1, {{id_p, BigRat(1, 4)}, {oth[0], BigRat(-1, 4)}, {oth[1], BigRat(1, 4)}, {oth[2], BigRat(-1, 4)}}});
        raw.push_back({"B3", 1, {{id_p, BigRat(1, 4)}, {oth[0], BigRat(-1, 4)}, {oth[1], BigRat(-1, 4)}, {oth[2], BigRat(1, 4)}}});
    } else if (g_sz == 6) {
        Perm c3;
        for (const auto& p : perms) if (p != id_p && compose_perm(p, compose_perm(p, p)) == id_p) { c3 = p; break; }
        Perm c3_2 = compose_perm(c3, c3);
        std::vector<Perm> invols;
        for (const auto& p : perms) if (p != id_p && compose_perm(p, p) == id_p) invols.push_back(p);
        if (invols.size() == 3) {
            Perm sig = invols[0];
            std::map<Perm, BigRat> s3p = {{id_p, BigRat(1, 6)}, {c3, BigRat(1, 6)}, {c3_2, BigRat(1, 6)},
                                          {sig, BigRat(1, 6)}, {compose_perm(sig, c3), BigRat(1, 6)}, {compose_perm(sig, c3_2), BigRat(1, 6)}};
            std::map<Perm, BigRat> s3m = {{id_p, BigRat(1, 6)}, {c3, BigRat(1, 6)}, {c3_2, BigRat(1, 6)},
                                          {sig, BigRat(-1, 6)}, {compose_perm(sig, c3), BigRat(-1, 6)}, {compose_perm(sig, c3_2), BigRat(-1, 6)}};
            auto e_e1 = mul_group_alg({{id_p, BigRat(1, 2)}, {sig, BigRat(1, 2)}},
                                      {{id_p, BigRat(2, 3)}, {c3, BigRat(-1, 3)}, {c3_2, BigRat(-1, 3)}});
            raw.push_back({"A1", 1, s3p});
            raw.push_back({"A2", 1, s3m});
            raw.push_back({"E", 2, e_e1});
        } else {
            Perm z = invols[0];
            for (auto [sgn, lbl] : std::vector<std::pair<int, std::string>>{{1, "+"}, {-1, "-"}}) {
                std::map<Perm, BigRat> pz = {{id_p, BigRat(1, 2)}, {z, BigRat(sgn, 2)}};
                raw.push_back({"A" + lbl, 1, mul_group_alg(pz, {{id_p, BigRat(1, 3)}, {c3, BigRat(1, 3)}, {c3_2, BigRat(1, 3)}})});
                raw.push_back({"E2" + lbl, 1, mul_group_alg(pz, {{id_p, BigRat(2, 3)}, {c3, BigRat(-1, 3)}, {c3_2, BigRat(-1, 3)}})});
            }
        }
    } else if (g_sz == 12) {
        Perm z, c3, sig;
        for (const auto& p : perms) {
            if (p != id_p && compose_perm(p, p) == id_p) {
                bool central = true;
                for (const auto& g : perms) if (compose_perm(p, g) != compose_perm(g, p)) { central = false; break; }
                if (central) { z = p; break; }
            }
        }
        for (const auto& p : perms) if (p != id_p && compose_perm(p, compose_perm(p, p)) == id_p) { c3 = p; break; }
        Perm c3_2 = compose_perm(c3, c3);
        for (const auto& p : perms) {
            if (p != id_p && p != z && compose_perm(p, p) == id_p && compose_perm(p, compose_perm(c3, p)) == c3_2) {
                sig = p; break;
            }
        }
        std::map<Perm, BigRat> s3p = {{id_p, BigRat(1, 6)}, {c3, BigRat(1, 6)}, {c3_2, BigRat(1, 6)},
                                      {sig, BigRat(1, 6)}, {compose_perm(sig, c3), BigRat(1, 6)}, {compose_perm(sig, c3_2), BigRat(1, 6)}};
        std::map<Perm, BigRat> s3m = {{id_p, BigRat(1, 6)}, {c3, BigRat(1, 6)}, {c3_2, BigRat(1, 6)},
                                      {sig, BigRat(-1, 6)}, {compose_perm(sig, c3), BigRat(-1, 6)}, {compose_perm(sig, c3_2), BigRat(-1, 6)}};
        auto e_e1 = mul_group_alg({{id_p, BigRat(1, 2)}, {sig, BigRat(1, 2)}},
                                  {{id_p, BigRat(2, 3)}, {c3, BigRat(-1, 3)}, {c3_2, BigRat(-1, 3)}});
        for (auto [sgn, lbl] : std::vector<std::pair<int, std::string>>{{1, "g"}, {-1, "u"}}) {
            std::map<Perm, BigRat> pz = {{id_p, BigRat(1, 2)}, {z, BigRat(sgn, 2)}};
            raw.push_back({"A1" + lbl, 1, mul_group_alg(pz, s3p)});
            raw.push_back({"A2" + lbl, 1, mul_group_alg(pz, s3m)});
            raw.push_back({"E" + lbl, 2, mul_group_alg(pz, e_e1)});
        }
    } else if (g_sz == 24) {
        std::vector<Perm> invols;
        for (const auto& p : perms) if (p != id_p && compose_perm(p, p) == id_p) invols.push_back(p);
        std::vector<Perm> v4;
        for (const auto& p : invols) {
            std::set<Perm> cls;
            for (const auto& g : perms) cls.insert(compose_perm(g, compose_perm(p, invert_perm(g))));
            if (cls.size() == 3) v4.push_back(p);
        }
        if (v4.size() != 3) throw std::runtime_error("V4 subgroup check failed");
        Perm c3;
        for (const auto& p : perms) if (p != id_p && compose_perm(p, compose_perm(p, p)) == id_p) { c3 = p; break; }
        Perm c3_2 = compose_perm(c3, c3);
        Perm r1 = v4[0];
        Perm r2 = compose_perm(c3, compose_perm(r1, c3_2));
        Perm r3 = compose_perm(c3_2, compose_perm(r1, c3));
        Perm sig0;
        for (const auto& p : invols) {
            if (std::find(v4.begin(), v4.end(), p) == v4.end() &&
                compose_perm(p, r1) == compose_perm(r1, p) &&
                compose_perm(p, compose_perm(c3, p)) == c3_2) {
                sig0 = p; break;
            }
        }
        std::map<Perm, BigRat> pv_triv = {{id_p, BigRat(1, 4)}, {r1, BigRat(1, 4)}, {r2, BigRat(1, 4)}, {r3, BigRat(1, 4)}};
        std::map<Perm, BigRat> pv_x = {{id_p, BigRat(1, 4)}, {r1, BigRat(1, 4)}, {r2, BigRat(-1, 4)}, {r3, BigRat(-1, 4)}};
        std::map<Perm, BigRat> s3p = {{id_p, BigRat(1, 6)}, {c3, BigRat(1, 6)}, {c3_2, BigRat(1, 6)},
                                      {sig0, BigRat(1, 6)}, {compose_perm(sig0, c3), BigRat(1, 6)}, {compose_perm(sig0, c3_2), BigRat(1, 6)}};
        std::map<Perm, BigRat> s3m = {{id_p, BigRat(1, 6)}, {c3, BigRat(1, 6)}, {c3_2, BigRat(1, 6)},
                                      {sig0, BigRat(-1, 6)}, {compose_perm(sig0, c3), BigRat(-1, 6)}, {compose_perm(sig0, c3_2), BigRat(-1, 6)}};
        auto e_e1 = mul_group_alg({{id_p, BigRat(1, 2)}, {sig0, BigRat(1, 2)}},
                                  {{id_p, BigRat(2, 3)}, {c3, BigRat(-1, 3)}, {c3_2, BigRat(-1, 3)}});
        raw.push_back({"A1", 1, mul_group_alg(pv_triv, s3p)});
        raw.push_back({"A2", 1, mul_group_alg(pv_triv, s3m)});
        raw.push_back({"E", 2, mul_group_alg(pv_triv, e_e1)});
        raw.push_back({"T2", 3, mul_group_alg(pv_x, {{id_p, BigRat(1, 2)}, {sig0, BigRat(1, 2)}})});
        raw.push_back({"T1", 3, mul_group_alg(pv_x, {{id_p, BigRat(1, 2)}, {sig0, BigRat(-1, 2)}})});
    } else {
        throw std::runtime_error("unsupported group size");
    }

    std::vector<IdempotentSpec> out;
    for (const auto& [name, ir_dim, qdict] : raw) {
        if (mul_group_alg(qdict, qdict) != qdict) throw std::runtime_error("e^2 != e for " + name);
        for (const auto& [g, val] : qdict) {
            auto it = qdict.find(invert_perm(g));
            if (it == qdict.end() || it->second != val) throw std::runtime_error("e not symmetric for " + name);
        }
        BigInt ld(1);
        for (const auto& [_, val] : qdict) ld = BigInt::lcm(ld, val.den);
        IdempotentSpec sp;
        sp.name = name;
        sp.ir_dim = ir_dim;
        sp.denom = ld.to_i64();
        for (const auto& [g, val] : qdict) {
            BigInt num_i = val.num * BigInt::div_exact(ld, val.den);
            sp.num_map[g] = num_i.to_i64();
        }
        out.push_back(std::move(sp));
    }
    return out;
}

using StateVec = std::map<uint32_t, BigInt>;

std::vector<StateVec> s_minus_ladder(const StateVec& hw, const std::vector<int>& obj_types, int max_drop, int two_j) {
    std::vector<StateVec> lad = {hw};
    int lim = std::min(two_j, max_drop);
    for (int k = 1; k <= lim; ++k) {
        StateVec nxt;
        for (const auto& [st, val] : lad.back()) {
            for (size_t i = 0; i < obj_types.size(); ++i) {
                int ot = obj_types[i];
                if (ot == 0) continue;
                uint32_t sh = static_cast<uint32_t>(2 * i);
                uint32_t c = (st >> sh) & 3U;
                if (ot == 1 && c == 0U) {
                    nxt[st | (1U << sh)] += val;
                } else if (ot == 2) {
                    if (c == 0U) nxt[st | (1U << sh)] += val;
                    else if (c == 1U) nxt[(st ^ (1U << sh)) | (2U << sh)] += val * BigInt(2);
                }
            }
        }
        StateVec div_nxt;
        BigInt bk(k);
        for (const auto& [st, v] : nxt) {
            if (!v.is_zero()) div_nxt[st] = BigInt::div_exact(v, bk);
        }
        lad.push_back(std::move(div_nxt));
    }
    return lad;
}

bool verify_s_plus_zero(const StateVec& vec, const std::vector<int>& obj_types) {
    StateVec out;
    for (const auto& [st, val] : vec) {
        for (size_t i = 0; i < obj_types.size(); ++i) {
            int ot = obj_types[i];
            if (ot == 0) continue;
            uint32_t sh = static_cast<uint32_t>(2 * i);
            uint32_t c = (st >> sh) & 3U;
            if (ot == 1 && c == 1U) {
                out[st ^ (1U << sh)] += val;
            } else if (ot == 2) {
                if (c == 1U) out[st ^ (1U << sh)] += val * BigInt(2);
                else if (c == 2U) out[(st ^ (2U << sh)) | (1U << sh)] += val;
            }
        }
    }
    for (const auto& [_, v] : out) if (!v.is_zero()) return false;
    return true;
}

StateVec cg_couple_pair(
    const std::vector<StateVec>& lad1, int j1,
    const std::vector<StateVec>& lad2, int j2,
    int tj, uint32_t sh_bits
) {
    if ((j1 + j2 - tj) % 2 != 0 || tj < std::abs(j1 - j2) || tj > j1 + j2) {
        throw std::runtime_error("invalid CG spin coupling");
    }
    int p = (j1 + j2 - tj) / 2;
    std::vector<BigRat> cs = {BigRat(1)};
    for (int k = 0; k < p; ++k) {
        cs.push_back(cs.back() * BigRat(-(j2 - p + 1 + k), j1 - k));
    }
    BigInt ld(1);
    for (const auto& f : cs) ld = BigInt::lcm(ld, f.den);
    std::vector<BigInt> ic;
    BigInt g(0);
    for (const auto& f : cs) {
        BigInt v = f.num * BigInt::div_exact(ld, f.den);
        g = BigInt::gcd(g, v);
        ic.push_back(std::move(v));
    }
    for (auto& v : ic) v = BigInt::div_exact(v, g);

    StateVec hw;
    for (int k = 0; k <= p; ++k) {
        const BigInt& ck = ic[k];
        for (const auto& [s1, v1] : lad1[k]) {
            BigInt cv1 = ck * v1;
            for (const auto& [s2, v2] : lad2[p - k]) {
                uint32_t st = s1 | (s2 << sh_bits);
                hw[st] += cv1 * v2;
            }
        }
    }
    BigInt g2(0);
    for (auto it = hw.begin(); it != hw.end();) {
        if (it->second.is_zero()) it = hw.erase(it);
        else { g2 = BigInt::gcd(g2, it->second); ++it; }
    }
    if (g2 > BigInt(1)) {
        for (auto& [_, v] : hw) v = BigInt::div_exact(v, g2);
    }
    return hw;
}

std::vector<std::pair<int, std::vector<StateVec>>> build_cg_chain(const std::vector<int>& obj_types, int max_drop_final) {
    int ot0 = obj_types[0];
    StateVec init_hw = {{0U, BigInt(1)}};
    std::vector<std::pair<int, std::vector<StateVec>>> cur = {{ot0, s_minus_ladder(init_hw, {ot0}, ot0, ot0)}};
    std::vector<int> cur_ot = {ot0};
    int total_ot_sum = 0;
    for (int x : obj_types) total_ot_sum += x;

    for (size_t idx = 1; idx < obj_types.size(); ++idx) {
        int ot = obj_types[idx];
        auto add_lad = s_minus_ladder(init_hw, {ot}, ot, ot);
        uint32_t sh = static_cast<uint32_t>(2 * cur_ot.size());
        cur_ot.push_back(ot);
        int md = (idx + 1 == obj_types.size()) ? max_drop_final : total_ot_sum;
        std::vector<std::pair<int, std::vector<StateVec>>> nxt;
        for (const auto& [j1, l1] : cur) {
            for (int tj = std::abs(j1 - ot); tj <= j1 + ot; tj += 2) {
                StateVec hw = cg_couple_pair(l1, j1, add_lad, ot, tj, sh);
                nxt.push_back({tj, s_minus_ladder(hw, cur_ot, md, tj)});
            }
        }
        cur = std::move(nxt);
    }
    return cur;
}

void rec_enum_fused(
    size_t idx, uint32_t cur_st, int cur_2sz, int max_rem,
    int target_2sz, const std::vector<int>& obj_types, std::vector<uint32_t>& out
) {
    if (std::abs(target_2sz - cur_2sz) > max_rem) return;
    if (idx == obj_types.size()) {
        if (cur_2sz == target_2sz) out.push_back(cur_st);
        return;
    }
    int ot = obj_types[idx];
    int rem_next = max_rem - ot;
    uint32_t sh = static_cast<uint32_t>(2 * idx);
    if (ot == 0) {
        rec_enum_fused(idx + 1, cur_st, cur_2sz, rem_next, target_2sz, obj_types, out);
    } else if (ot == 1) {
        rec_enum_fused(idx + 1, cur_st, cur_2sz + 1, rem_next, target_2sz, obj_types, out);
        rec_enum_fused(idx + 1, cur_st | (1U << sh), cur_2sz - 1, rem_next, target_2sz, obj_types, out);
    } else {
        rec_enum_fused(idx + 1, cur_st, cur_2sz + 2, rem_next, target_2sz, obj_types, out);
        rec_enum_fused(idx + 1, cur_st | (1U << sh), cur_2sz, rem_next, target_2sz, obj_types, out);
        rec_enum_fused(idx + 1, cur_st | (2U << sh), cur_2sz - 2, rem_next, target_2sz, obj_types, out);
    }
}

std::vector<uint32_t> enumerate_fused_sz_states(const std::vector<int>& obj_types, int two_sz) {
    int max_rem = 0;
    for (int x : obj_types) max_rem += x;
    std::vector<uint32_t> states;
    rec_enum_fused(0, 0U, 0, max_rem, two_sz, obj_types, states);
    std::sort(states.begin(), states.end());
    return states;
}

int64_t fused_inner_weight(uint32_t st, const std::vector<int>& obj_types) {
    int64_t w = 1;
    for (size_t i = 0; i < obj_types.size(); ++i) {
        if (obj_types[i] == 2 && ((st >> (2 * i)) & 3U) == 1U) w <<= 1;
    }
    return w;
}

// ============================================================================
// Complete Certificate Verification (Pure BigInt / BigRat)
// ============================================================================

std::pair<bool, std::string> verify_single_certificate(const JsonVal& cert) {
    try {
        LatticeSpec spec = get_lattice_spec(cert.at("lattice").as_str());
        const auto& sites_arr = cert.at("sites").as_arr();
        int n = static_cast<int>(sites_arr.size());
        if (n <= 0 || n > 30) return {false, "invalid cluster size"};
        std::vector<Coord> coords(n);
        std::set<Coord> uniq_coords;
        for (int i = 0; i < n; ++i) {
            for (const auto& x : sites_arr[i].as_arr()) coords[i].push_back(x.as_i64());
            if (!spec.is_valid_site(coords[i])) return {false, "site not on lattice"};
            uniq_coords.insert(coords[i]);
        }
        if (static_cast<int>(uniq_coords.size()) != n) return {false, "duplicate sites"};

        std::vector<std::pair<int, int>> outer_pairs;
        std::set<int> paired_set;
        for (const auto& uv : cert.at("outer_pairs").as_arr()) {
            const auto& a = uv.as_arr();
            if (a.size() != 2) return {false, "bad outer_pair"};
            int u = static_cast<int>(a[0].as_i64());
            int v = static_cast<int>(a[1].as_i64());
            if (!(0 <= u && u < v && v < n)) return {false, "outer_pair out of range"};
            if (!paired_set.insert(u).second || !paired_set.insert(v).second) return {false, "overlapping outer_pairs"};
            outer_pairs.push_back({u, v});
        }

        int m_p = static_cast<int>(outer_pairs.size());
        std::vector<int> inner_sites;
        for (int i = 0; i < n; ++i) if (paired_set.find(i) == paired_set.end()) inner_sites.push_back(i);
        int m_in = static_cast<int>(inner_sites.size());
        int m_obj = m_p + m_in;

        std::vector<Perm> geo_perms = find_geo_automorphisms(coords, spec);
        std::map<std::pair<int, int>, int> pair_lookup;
        for (int r = 0; r < m_p; ++r) {
            pair_lookup[{outer_pairs[r].first, outer_pairs[r].second}] = r;
            pair_lookup[{outer_pairs[r].second, outer_pairs[r].first}] = r;
        }

        struct EpsRep {
            std::vector<int> eps;
            int64_t orb_sz = 1;
            std::vector<Perm> stab;
        };
        std::vector<EpsRep> eps_reps;
        std::vector<Perm> sym_perms;

        if (m_p == 0) {
            sym_perms = geo_perms;
            eps_reps.push_back({{}, 1, geo_perms});
        } else {
            std::vector<std::vector<int>> geo_on_pairs;
            for (const auto& p : geo_perms) {
                std::vector<int> mp(m_p);
                for (int r = 0; r < m_p; ++r) {
                    auto it = pair_lookup.find({p[outer_pairs[r].first], p[outer_pairs[r].second]});
                    if (it == pair_lookup.end()) return {false, "geo_perms does not normalize outer_pairs"};
                    mp[r] = it->second;
                }
                geo_on_pairs.push_back(std::move(mp));
            }
            std::set<std::vector<int>> seen_eps;
            for (int mask = 0; mask < (1 << m_p); ++mask) {
                std::vector<int> eps(m_p);
                for (int r = 0; r < m_p; ++r) eps[r] = (mask >> (m_p - 1 - r)) & 1;
                if (seen_eps.count(eps)) continue;
                std::set<std::vector<int>> orb;
                std::vector<Perm> stab;
                for (size_t gi = 0; gi < geo_perms.size(); ++gi) {
                    std::vector<int> img(m_p);
                    for (int r = 0; r < m_p; ++r) img[r] = eps[geo_on_pairs[gi][r]];
                    orb.insert(img);
                    if (img == eps) stab.push_back(geo_perms[gi]);
                }
                for (const auto& e : orb) seen_eps.insert(e);
                eps_reps.push_back({eps, static_cast<int64_t>(orb.size()), std::move(stab)});
            }
            std::set<Perm> all_sym;
            for (int mask = 0; mask < (1 << m_p); ++mask) {
                Perm bp(n);
                for (int i = 0; i < n; ++i) bp[i] = i;
                for (int r = 0; r < m_p; ++r) {
                    if ((mask >> r) & 1) std::swap(bp[outer_pairs[r].first], bp[outer_pairs[r].second]);
                }
                for (const auto& gp : geo_perms) {
                    Perm comp(n);
                    for (int i = 0; i < n; ++i) comp[i] = gp[bp[i]];
                    all_sym.insert(std::move(comp));
                }
            }
            sym_perms.assign(all_sym.begin(), all_sym.end());
        }

        if (static_cast<int64_t>(sym_perms.size()) != cert.at("expected_sym_order").as_i64()) {
            return {false, "sym_perms order mismatch"};
        }

        BigInt bound_num = cert.at("bound_num").as_bigint();
        BigInt bound_den = cert.at("bound_den").as_bigint();
        BigInt op_denom = cert.at("op_denom").as_bigint();
        BigInt bound_scaled = cert.at("bound_scaled").as_bigint();
        if (!bound_den.is_pos() || !op_denom.is_pos()) return {false, "non-positive denominator"};
        if (BigRat(bound_num, bound_den) * BigRat(op_denom, BigInt(1)) != BigRat(bound_scaled, BigInt(1))) {
            return {false, "bound_scaled mismatch"};
        }

        const auto& terms_arr = cert.at("terms").as_arr();
        if (terms_arr.empty()) return {false, "empty terms"};

        std::map<CoordPairingKey, BigInt> gk_totals;
        std::vector<std::pair<BigInt, std::vector<Pairing>>> term_orbits;

        for (const auto& tval : terms_arr) {
            BigInt coeff = tval.at("coeff").as_bigint();
            if (coeff.is_zero()) return {false, "zero term coeff"};
            Pairing rep_pr;
            std::set<int> used_s;
            for (const auto& ab_v : tval.at("rep_pairing").as_arr()) {
                const auto& ab = ab_v.as_arr();
                if (ab.size() != 2) return {false, "bad pair"};
                int a = static_cast<int>(ab[0].as_i64());
                int b = static_cast<int>(ab[1].as_i64());
                if (a < 0 || a >= n || b < 0 || b >= n || a == b) return {false, "bad pairing site"};
                if (!used_s.insert(a).second || !used_s.insert(b).second) return {false, "non-disjoint pairing"};
                rep_pr.push_back({std::min(a, b), std::max(a, b)});
            }
            std::sort(rep_pr.begin(), rep_pr.end());

            std::set<Pairing> orb_set;
            for (const auto& p : sym_perms) {
                Pairing img;
                img.reserve(rep_pr.size());
                for (const auto& [a, b] : rep_pr) {
                    img.push_back({std::min(p[a], p[b]), std::max(p[a], p[b])});
                }
                std::sort(img.begin(), img.end());
                orb_set.insert(std::move(img));
            }
            std::vector<Pairing> pr_orb(orb_set.begin(), orb_set.end());
            if (static_cast<int64_t>(pr_orb.size()) != tval.at("orb_size").as_i64()) {
                return {false, "orbit size mismatch"};
            }
            for (const auto& item : pr_orb) {
                std::vector<std::pair<Coord, Coord>> c_item;
                for (const auto& [a, b] : item) c_item.push_back({coords[a], coords[b]});
                CoordPairingKey gk = canonical_pairing_key(c_item, spec);
                gk_totals[gk] += coeff;
            }
            term_orbits.push_back({coeff, std::move(pr_orb)});
        }

        std::vector<CoordPairingKey> nn_keys;
        for (const auto& [gk, _] : gk_totals) {
            if (gk.size() == 1 && spec.dist2(gk[0].first, gk[0].second) == spec.nn_dist2) {
                nn_keys.push_back(gk);
            }
        }
        if (nn_keys.size() != 1) return {false, "missing unique NN global key"};
        CoordPairingKey nn_gk = nn_keys[0];
        if (BigInt(4) * gk_totals[nn_gk] != BigInt(spec.bonds_per_site) * op_denom) {
            return {false, "NN Hamiltonian normalization mismatch"};
        }
        for (const auto& [gk, tot] : gk_totals) {
            if (gk != nn_gk && !tot.is_zero()) return {false, "non-zero global space-group balance"};
        }

        // Cross-check orbit_contributions_4x:
        const auto& t_sums = cert.at("target_orbit_sums_4x").as_arr();
        const auto& o_contribs = cert.at("orbit_contributions_4x").as_arr();
        if (t_sums.size() != gk_totals.size() || o_contribs.size() != gk_totals.size()) {
            return {false, "orbit_contributions_4x size mismatch"};
        }
        if (t_sums[0].as_bigint() != BigInt(spec.bonds_per_site) * op_denom) return {false, "bad target_orbit_sums_4x[0]"};
        for (size_t i = 1; i < t_sums.size(); ++i) if (!t_sums[i].as_bigint().is_zero()) return {false, "bad target_orbit_sums_4x"};
        for (size_t i = 0; i < o_contribs.size(); ++i) {
            BigInt rs(0);
            for (const auto& v : o_contribs[i].as_arr()) rs += v.as_bigint();
            if (rs != t_sums[i].as_bigint()) return {false, "orbit_contributions_4x row sum mismatch"};
        }

        // Precompute combined local raw-bit matrices by touched objects:
        std::vector<std::pair<int, int>> site_to_obj(n);
        for (int r = 0; r < m_p; ++r) {
            site_to_obj[outer_pairs[r].first] = {r, 0};
            site_to_obj[outer_pairs[r].second] = {r, 1};
        }
        for (int idx_in = 0; idx_in < m_in; ++idx_in) {
            site_to_obj[inner_sites[idx_in]] = {m_p + idx_in, 0};
        }

        std::map<std::vector<int>, std::vector<std::pair<BigInt, Pairing>>> by_touched;
        for (const auto& [coeff, pr_orb] : term_orbits) {
            for (const auto& pr : pr_orb) {
                std::set<int> oset;
                for (const auto& [u, v] : pr) {
                    oset.insert(site_to_obj[u].first);
                    oset.insert(site_to_obj[v].first);
                }
                by_touched[std::vector<int>(oset.begin(), oset.end())].push_back({coeff, pr});
            }
        }

        struct LocalRawOp {
            std::vector<int> objs;
            std::vector<int> bit_offs;
            int tot_bits = 0;
            std::vector<std::vector<BigInt>> m_raw;
        };
        std::vector<LocalRawOp> combined_local_raw;
        for (const auto& [objs, w_prs] : by_touched) {
            LocalRawOp lro;
            lro.objs = objs;
            std::map<int, int> obj_to_loc;
            for (size_t i = 0; i < objs.size(); ++i) {
                obj_to_loc[objs[i]] = static_cast<int>(i);
                lro.bit_offs.push_back(lro.tot_bits);
                lro.tot_bits += (objs[i] < m_p) ? 2 : 1;
            }
            int dim_raw = 1 << lro.tot_bits;
            lro.m_raw.assign(dim_raw, std::vector<BigInt>(dim_raw, BigInt(0)));
            for (const auto& [coeff, pr] : w_prs) {
                std::vector<std::pair<int, int>> loc_pairs;
                for (const auto& [u, v] : pr) {
                    auto [ou, pu] = site_to_obj[u];
                    auto [ov, pv] = site_to_obj[v];
                    loc_pairs.push_back({lro.bit_offs[obj_to_loc[ou]] + pu, lro.bit_offs[obj_to_loc[ov]] + pv});
                }
                for (int col_m = 0; col_m < dim_raw; ++col_m) {
                    std::vector<std::pair<int, BigInt>> cur_l = {{col_m, coeff}};
                    for (const auto& [b1, b2] : loc_pairs) {
                        std::vector<std::pair<int, BigInt>> nxt_l;
                        int flp = (1 << b1) | (1 << b2);
                        for (const auto& [mv, cv] : cur_l) {
                            if (((mv >> b1) & 1) == ((mv >> b2) & 1)) {
                                nxt_l.push_back({mv, cv});
                            } else {
                                nxt_l.push_back({mv, -cv});
                                nxt_l.push_back({mv ^ flp, cv * BigInt(2)});
                            }
                        }
                        cur_l = std::move(nxt_l);
                    }
                    for (const auto& [rm, cv] : cur_l) lro.m_raw[rm][col_m] += cv;
                }
            }
            combined_local_raw.push_back(std::move(lro));
        }

        using BlockKey = std::tuple<std::vector<int>, int, std::string>;
        std::map<BlockKey, const JsonVal*> cert_blk_map;
        const auto& blks_arr = cert.at("blocks").as_arr();
        for (const auto& bval : blks_arr) {
            std::vector<int> beps;
            for (const auto& ev : bval.at("eps").as_arr()) beps.push_back(static_cast<int>(ev.as_i64()));
            BlockKey bk = {beps, static_cast<int>(bval.at("two_s").as_i64()), bval.at("irrep").as_str()};
            if (!cert_blk_map.emplace(bk, &bval).second) return {false, "duplicate block key"};
        }

        std::map<int, int> in_lookup;
        for (int idx = 0; idx < m_in; ++idx) in_lookup[inner_sites[idx]] = idx;

        uint64_t tot_hilbert_verified = 0;
        size_t blocks_seen = 0;

        for (const auto& erep : eps_reps) {
            std::vector<int> obj_types(m_obj);
            for (int r = 0; r < m_p; ++r) obj_types[r] = 2 * erep.eps[r];
            for (int i = 0; i < m_in; ++i) obj_types[m_p + i] = 1;
            int max_2s = 0;
            for (int x : obj_types) max_2s += x;

            auto idems = build_verified_idempotents(erep.stab, n);
            struct StabMap {
                Perm p;
                std::vector<int> obj_dest;
                int64_t sgn_sing = 1;
            };
            std::vector<StabMap> stab_maps;
            std::map<Perm, size_t> stab_idx_map;
            for (size_t gi = 0; gi < erep.stab.size(); ++gi) {
                const auto& p = erep.stab[gi];
                StabMap sm;
                sm.p = p;
                sm.obj_dest.resize(m_obj);
                for (int r = 0; r < m_p; ++r) {
                    auto [u, v] = outer_pairs[r];
                    int rp = pair_lookup[{p[u], p[v]}];
                    sm.obj_dest[r] = rp;
                    if (erep.eps[r] == 0 && std::make_pair(p[u], p[v]) != outer_pairs[rp]) {
                        sm.sgn_sing = -sm.sgn_sing;
                    }
                }
                for (int idx_in = 0; idx_in < m_in; ++idx_in) {
                    sm.obj_dest[m_p + idx_in] = m_p + in_lookup[p[inner_sites[idx_in]]];
                }
                stab_idx_map[p] = gi;
                stab_maps.push_back(std::move(sm));
            }

            std::vector<std::pair<int, std::vector<StateVec>>> left_cg, right_cg;
            bool single_obj = (m_obj == 1);
            int m_l = 1;
            if (single_obj) {
                left_cg = {{obj_types[0], s_minus_ladder({{0U, BigInt(1)}}, obj_types, 0, obj_types[0])}};
            } else {
                m_l = m_obj / 2;
                std::vector<int> ot_l(obj_types.begin(), obj_types.begin() + m_l);
                std::vector<int> ot_r(obj_types.begin() + m_l, obj_types.end());
                int max_r = 0;
                for (int x : ot_r) max_r += x;
                left_cg = build_cg_chain(ot_l, max_r);
                right_cg = build_cg_chain(ot_r, max_r);
            }

            // Local fused transition tables for this `eps`:
            struct LocTrans {
                uint32_t clear_mask = 0;
                std::map<uint32_t, std::vector<std::pair<uint32_t, BigInt>>> t_dict;
            };
            std::vector<LocTrans> loc_transitions;
            for (const auto& lro : combined_local_raw) {
                size_t ko = lro.objs.size();
                std::vector<std::vector<int>> f_codes = {{}};
                for (int oa : lro.objs) {
                    int lim_c = (obj_types[oa] == 0) ? 1 : (obj_types[oa] == 1 ? 2 : 3);
                    std::vector<std::vector<int>> nxt_fc;
                    for (const auto& pref : f_codes) {
                        for (int c = 0; c < lim_c; ++c) {
                            auto cp = pref;
                            cp.push_back(c);
                            nxt_fc.push_back(std::move(cp));
                        }
                    }
                    f_codes = std::move(nxt_fc);
                }

                std::vector<std::pair<std::map<int, int64_t>, int64_t>> f_vecs;
                for (const auto& fc : f_codes) {
                    std::map<int, int64_t> d_raw = {{0, 1}};
                    for (size_t io = 0; io < ko; ++io) {
                        int oa = lro.objs[io];
                        int ot = obj_types[oa];
                        int bo = lro.bit_offs[io];
                        int code = fc[io];
                        if (ot == 0) {
                            std::map<int, int64_t> nd;
                            for (const auto& [rm, cv] : d_raw) {
                                nd[rm | (1 << (bo + 1))] = cv;
                                nd[rm | (1 << bo)] = -cv;
                            }
                            d_raw = std::move(nd);
                        } else if (ot == 1 && code == 1) {
                            std::map<int, int64_t> nd;
                            for (const auto& [rm, cv] : d_raw) nd[rm | (1 << bo)] = cv;
                            d_raw = std::move(nd);
                        } else if (ot == 2) {
                            if (code == 1) {
                                std::map<int, int64_t> nd;
                                for (const auto& [rm, cv] : d_raw) {
                                    nd[rm | (1 << (bo + 1))] = cv;
                                    nd[rm | (1 << bo)] = cv;
                                }
                                d_raw = std::move(nd);
                            } else if (code == 2) {
                                std::map<int, int64_t> nd;
                                for (const auto& [rm, cv] : d_raw) nd[rm | (3 << bo)] = cv;
                                d_raw = std::move(nd);
                            }
                        }
                    }
                    int64_t nsq = 0;
                    for (const auto& [_, cv] : d_raw) nsq += cv * cv;
                    f_vecs.push_back({std::move(d_raw), nsq});
                }

                LocTrans lt;
                for (int oa : lro.objs) lt.clear_mask |= (3U << (2 * oa));
                int dim_raw = 1 << lro.tot_bits;

                for (size_t si = 0; si < f_codes.size(); ++si) {
                    uint32_t src_pat = 0;
                    for (size_t io = 0; io < ko; ++io) src_pat |= (static_cast<uint32_t>(f_codes[si][io]) << (2 * lro.objs[io]));
                    std::vector<BigInt> img_raw(dim_raw, BigInt(0));
                    for (const auto& [rm, cv] : f_vecs[si].first) {
                        BigInt bcv(cv);
                        for (int r_out = 0; r_out < dim_raw; ++r_out) {
                            if (!lro.m_raw[r_out][rm].is_zero()) {
                                img_raw[r_out] += lro.m_raw[r_out][rm] * bcv;
                            }
                        }
                    }
                    std::vector<std::pair<uint32_t, BigInt>> dst_list;
                    for (size_t di = 0; di < f_codes.size(); ++di) {
                        BigInt ip(0);
                        for (const auto& [rm, cv] : f_vecs[di].first) ip += img_raw[rm] * BigInt(cv);
                        BigInt bnsq(f_vecs[di].second);
                        auto [qv, rv] = BigInt::divmod_abs(ip, bnsq);
                        if (!rv.is_zero()) return {false, "non-integer fused transition"};
                        if (ip.is_neg()) qv = -qv;
                        if (!qv.is_zero()) {
                            uint32_t dst_pat = 0;
                            for (size_t io = 0; io < ko; ++io) dst_pat |= (static_cast<uint32_t>(f_codes[di][io]) << (2 * lro.objs[io]));
                            dst_list.push_back({dst_pat, std::move(qv)});
                        }
                    }
                    lt.t_dict[src_pat] = std::move(dst_list);
                }
                loc_transitions.push_back(std::move(lt));
            }

            std::vector<int> prev_orb_dims(idems.size(), 0);
            for (int two_s = max_2s; two_s >= 0; two_s -= 2) {
                auto st_list = enumerate_fused_sz_states(obj_types, two_s);
                int d_st = static_cast<int>(st_list.size());
                std::map<uint32_t, int> st_to_idx;
                std::vector<int64_t> w_st(d_st);
                for (int si = 0; si < d_st; ++si) {
                    st_to_idx[st_list[si]] = si;
                    w_st[si] = fused_inner_weight(st_list[si], obj_types);
                }

                size_t g_len = stab_maps.size();
                std::vector<std::vector<int>> dest_tbl(g_len, std::vector<int>(d_st));
                for (size_t gi = 0; gi < g_len; ++gi) {
                    for (int si = 0; si < d_st; ++si) {
                        uint32_t st = st_list[si];
                        uint32_t nst = 0;
                        for (int oi = 0; oi < m_obj; ++oi) {
                            uint32_t c = (st >> (2 * oi)) & 3U;
                            if (c) nst |= (c << (2 * stab_maps[gi].obj_dest[oi]));
                        }
                        dest_tbl[gi][si] = st_to_idx[nst];
                    }
                }

                std::vector<bool> visited(d_st, false);
                std::vector<std::vector<int>> orbits;
                for (int si = 0; si < d_st; ++si) {
                    if (!visited[si]) {
                        std::set<int> orb;
                        for (size_t gi = 0; gi < g_len; ++gi) orb.insert(dest_tbl[gi][si]);
                        for (int x : orb) visited[x] = true;
                        orbits.emplace_back(orb.begin(), orb.end());
                    }
                }

                // Sparse symmetric operator `g_adj` on `st_list`:
                std::vector<std::vector<std::pair<int, BigInt>>> g_adj(d_st);
                for (int si = 0; si < d_st; ++si) {
                    uint32_t st = st_list[si];
                    std::map<int, BigInt> acc;
                    acc[si] = -bound_scaled;
                    for (const auto& lt : loc_transitions) {
                        uint32_t sp_k = st & lt.clear_mask;
                        uint32_t base_st = st ^ sp_k;
                        auto it = lt.t_dict.find(sp_k);
                        if (it != lt.t_dict.end()) {
                            for (const auto& [dst_pat, tv] : it->second) {
                                auto sit = st_to_idx.find(base_st | dst_pat);
                                if (sit != st_to_idx.end()) acc[sit->second] += tv;
                            }
                        }
                    }
                    for (const auto& [dsi, tv] : acc) {
                        if (!tv.is_zero()) g_adj[si].push_back({dsi, tv * BigInt(w_st[dsi])});
                    }
                }

                std::vector<int> cur_orb_dims;
                for (size_t ir_i = 0; ir_i < idems.size(); ++ir_i) {
                    const auto& idem = idems[ir_i];
                    std::vector<int64_t> c_int(g_len, 0);
                    for (const auto& [p, num_v] : idem.num_map) {
                        size_t gi = stab_idx_map[p];
                        c_int[gi] = num_v * stab_maps[gi].sgn_sing;
                    }

                    std::vector<std::vector<std::pair<int, int64_t>>> orb_vecs;
                    std::vector<std::vector<std::pair<int, int64_t>>> st_to_orb_w(d_st);
                    std::vector<std::vector<std::pair<int, int64_t>>> st_to_orb_raw(d_st);

                    for (const auto& orb : orbits) {
                        int m_o = static_cast<int>(orb.size());
                        std::map<int, int> loc_pos;
                        for (int li = 0; li < m_o; ++li) loc_pos[orb[li]] = li;
                        std::vector<std::vector<int64_t>> m_o_mat(m_o, std::vector<int64_t>(m_o, 0));
                        for (int cj = 0; cj < m_o; ++cj) {
                            int st_j = orb[cj];
                            for (size_t gi = 0; gi < g_len; ++gi) {
                                if (c_int[gi] != 0) {
                                    m_o_mat[loc_pos[dest_tbl[gi][st_j]]][cj] += c_int[gi];
                                }
                            }
                        }
                        int64_t tr_sum = 0;
                        for (int k = 0; k < m_o; ++k) tr_sum += m_o_mat[k][k];
                        if (tr_sum % idem.denom != 0) return {false, "orbit trace not divisible"};
                        int rk = static_cast<int>(tr_sum / idem.denom);
                        if (rk == 0) continue;
                        if (rk == 1) {
                            int col_j = -1;
                            for (int k = 0; k < m_o; ++k) if (m_o_mat[k][k] != 0) { col_j = k; break; }
                            int64_t gv = 0;
                            for (int ri = 0; ri < m_o; ++ri) gv = std::gcd(gv, std::abs(m_o_mat[ri][col_j]));
                            int cidx = static_cast<int>(orb_vecs.size());
                            std::vector<std::pair<int, int64_t>> ov;
                            for (int ri = 0; ri < m_o; ++ri) {
                                int64_t val = m_o_mat[ri][col_j] / gv;
                                if (val != 0) {
                                    int si = orb[ri];
                                    ov.push_back({si, val});
                                    st_to_orb_w[si].push_back({cidx, val * w_st[si]});
                                    st_to_orb_raw[si].push_back({cidx, val});
                                }
                            }
                            orb_vecs.push_back(std::move(ov));
                        } else {
                            std::vector<std::vector<BigRat>> orth_cols;
                            for (int cj = 0; cj < m_o && static_cast<int>(orth_cols.size()) < rk; ++cj) {
                                if (m_o_mat[cj][cj] == 0) continue;
                                std::vector<BigRat> v_q(m_o);
                                for (int ri = 0; ri < m_o; ++ri) v_q[ri] = BigRat(m_o_mat[ri][cj]);
                                for (const auto& u_q : orth_cols) {
                                    BigRat uu(0), vu(0);
                                    for (int ri = 0; ri < m_o; ++ri) {
                                        uu = uu + u_q[ri] * u_q[ri];
                                        vu = vu + v_q[ri] * u_q[ri];
                                    }
                                    if (!vu.is_zero()) {
                                        BigRat fac = vu / uu;
                                        for (int ri = 0; ri < m_o; ++ri) v_q[ri] = v_q[ri] - fac * u_q[ri];
                                    }
                                }
                                bool nz = false;
                                for (const auto& x : v_q) if (!x.is_zero()) { nz = true; break; }
                                if (nz) {
                                    BigInt ld_v(1);
                                    for (const auto& x : v_q) ld_v = BigInt::lcm(ld_v, x.den);
                                    std::vector<int64_t> vi(m_o);
                                    int64_t gv = 0;
                                    for (int ri = 0; ri < m_o; ++ri) {
                                        vi[ri] = (v_q[ri].num * BigInt::div_exact(ld_v, v_q[ri].den)).to_i64();
                                        gv = std::gcd(gv, std::abs(vi[ri]));
                                    }
                                    int cidx = static_cast<int>(orb_vecs.size());
                                    std::vector<std::pair<int, int64_t>> ov;
                                    for (int ri = 0; ri < m_o; ++ri) {
                                        int64_t val = vi[ri] / gv;
                                        if (val != 0) {
                                            int si = orb[ri];
                                            ov.push_back({si, val});
                                            st_to_orb_w[si].push_back({cidx, val * w_st[si]});
                                            st_to_orb_raw[si].push_back({cidx, val});
                                        }
                                    }
                                    orb_vecs.push_back(std::move(ov));
                                    orth_cols.push_back(std::move(v_q));
                                }
                            }
                            if (static_cast<int>(orth_cols.size()) != rk) return {false, "orbit orthogonalization rank mismatch"};
                        }
                    }

                    int d_orb = static_cast<int>(orb_vecs.size());
                    cur_orb_dims.push_back(d_orb);
                    int d_b = d_orb - prev_orb_dims[ir_i];
                    if (d_b < 0) return {false, "negative SU(2) multiplicity"};
                    if (d_b == 0) continue;

                    BlockKey bk = {erep.eps, two_s, idem.name};
                    auto bit = cert_blk_map.find(bk);
                    if (bit == cert_blk_map.end()) return {false, "missing symmetry block"};
                    const JsonVal& b_cert = *(bit->second);
                    ++blocks_seen;

                    int64_t mult_w = erep.orb_sz * (two_s + 1) * idem.ir_dim;
                    const auto& piv_arr = b_cert.at("piv_cg_pairs").as_arr();
                    if (b_cert.at("d_b").as_i64() != d_b ||
                        b_cert.at("mult_weight").as_i64() != mult_w ||
                        static_cast<int>(piv_arr.size()) != d_b) {
                        return {false, "block metadata mismatch"};
                    }

                    std::vector<int64_t> orb_norm_sq(d_orb, 0);
                    for (int oc = 0; oc < d_orb; ++oc) {
                        for (const auto& [si, val] : orb_vecs[oc]) orb_norm_sq[oc] += w_st[si] * val * val;
                    }

                    std::vector<std::vector<BigInt>> k_cols(d_b, std::vector<BigInt>(d_orb, BigInt(0)));
                    for (int idx_p = 0; idx_p < d_b; ++idx_p) {
                        const auto& pr_lr = piv_arr[idx_p].as_arr();
                        int li = static_cast<int>(pr_lr[0].as_i64());
                        int ri = static_cast<int>(pr_lr[1].as_i64());
                        StateVec hw;
                        if (single_obj) {
                            if (ri != -1 || li < 0 || li >= static_cast<int>(left_cg.size()) || left_cg[li].first != two_s) {
                                return {false, "bad single-object CG pair"};
                            }
                            hw = left_cg[li].second[0];
                        } else {
                            if (li < 0 || li >= static_cast<int>(left_cg.size()) || ri < 0 || ri >= static_cast<int>(right_cg.size())) {
                                return {false, "CG pair out of range"};
                            }
                            hw = cg_couple_pair(left_cg[li].second, left_cg[li].first,
                                                right_cg[ri].second, right_cg[ri].first,
                                                two_s, static_cast<uint32_t>(2 * m_l));
                        }
                        if ((idx_p == 0 || d_st <= 512) && !verify_s_plus_zero(hw, obj_types)) {
                            return {false, "S^+ highest-weight check failed"};
                        }
                        std::vector<BigInt> dot_num(d_orb, BigInt(0));
                        for (const auto& [st_mask, coeff] : hw) {
                            int si = st_to_idx[st_mask];
                            for (const auto& [oc, wv] : st_to_orb_w[si]) {
                                dot_num[oc] += coeff * BigInt(wv);
                            }
                        }
                        bool any_nz = false;
                        std::vector<BigRat> q_coords(d_orb);
                        BigInt ld_k(1);
                        for (int c = 0; c < d_orb; ++c) {
                            if (!dot_num[c].is_zero()) {
                                any_nz = true;
                                q_coords[c] = BigRat(dot_num[c], BigInt(orb_norm_sq[c]));
                                ld_k = BigInt::lcm(ld_k, q_coords[c].den);
                            }
                        }
                        if (!any_nz) return {false, "zero projected CG vector"};
                        BigInt gk(0);
                        for (int c = 0; c < d_orb; ++c) {
                            if (!q_coords[c].is_zero()) {
                                k_cols[idx_p][c] = q_coords[c].num * BigInt::div_exact(ld_k, q_coords[c].den);
                                gk = BigInt::gcd(gk, k_cols[idx_p][c]);
                            }
                        }
                        for (int c = 0; c < d_orb; ++c) k_cols[idx_p][c] = BigInt::div_exact(k_cols[idx_p][c], gk);
                    }

                    // Build sparse `A_orb` (`d_orb x d_orb`):
                    std::vector<std::vector<std::pair<int, BigInt>>> a_orb_rows(d_orb);
                    for (int oc_src = 0; oc_src < d_orb; ++oc_src) {
                        std::map<int, BigInt> acc_row;
                        for (const auto& [si_src, val_src] : orb_vecs[oc_src]) {
                            BigInt bvs(val_src);
                            for (const auto& [si_dst, g_val] : g_adj[si_src]) {
                                BigInt prod_sg = bvs * g_val;
                                for (const auto& [oc_dst, val_dst] : st_to_orb_raw[si_dst]) {
                                    acc_row[oc_dst] += prod_sg * BigInt(val_dst);
                                }
                            }
                        }
                        for (const auto& [oc_c, v] : acc_row) {
                            if (!v.is_zero()) a_orb_rows[oc_src].push_back({oc_c, v});
                        }
                    }

                    std::vector<std::vector<BigInt>> m_blk(d_b, std::vector<BigInt>(d_b, BigInt(0)));
                    for (int p_col = 0; p_col < d_b; ++p_col) {
                        const auto& kp = k_cols[p_col];
                        std::vector<BigInt> w_vec(d_orb, BigInt(0));
                        for (int r = 0; r < d_orb; ++r) {
                            BigInt s(0);
                            for (const auto& [oc_c, v] : a_orb_rows[r]) s += v * kp[oc_c];
                            w_vec[r] = std::move(s);
                        }
                        for (int q_col = p_col; q_col < d_b; ++q_col) {
                            const auto& kq = k_cols[q_col];
                            BigInt val_pq(0);
                            for (int r = 0; r < d_orb; ++r) {
                                if (!kq[r].is_zero() && !w_vec[r].is_zero()) val_pq += kq[r] * w_vec[r];
                            }
                            m_blk[q_col][p_col] = val_pq;
                            if (q_col != p_col) m_blk[p_col][q_col] = val_pq;
                        }
                    }

                    const auto& l0_arr = b_cert.at("L0").as_arr();
                    std::vector<std::vector<BigInt>> l0_mat(l0_arr.size());
                    for (size_t i = 0; i < l0_arr.size(); ++i) {
                        for (const auto& x : l0_arr[i].as_arr()) l0_mat[i].push_back(x.as_bigint());
                    }

                    auto [is_psd, is_strict_pd] = check_cholesky_sdd_bigint(b_cert.at("q").as_bigint(), m_blk, l0_mat);
                    if (!is_psd) return {false, "Cholesky-SDD PSD check failed"};

                    if (!is_strict_pd) {
                        std::vector<std::vector<BigRat>> mat_k(d_orb, std::vector<BigRat>(d_b));
                        for (int r = 0; r < d_orb; ++r)
                            for (int c = 0; c < d_b; ++c) mat_k[r][c] = BigRat(k_cols[c][r], BigInt(1));
                        int rk_k = 0;
                        for (int c = 0; c < d_b; ++c) {
                            int piv_r = -1;
                            for (int r = rk_k; r < d_orb; ++r) if (!mat_k[r][c].is_zero()) { piv_r = r; break; }
                            if (piv_r == -1) return {false, "rank-deficient CG basis"};
                            std::swap(mat_k[rk_k], mat_k[piv_r]);
                            BigRat pv = mat_k[rk_k][c];
                            for (int r = rk_k + 1; r < d_orb; ++r) {
                                if (!mat_k[r][c].is_zero()) {
                                    BigRat fac = mat_k[r][c] / pv;
                                    for (int c2 = c; c2 < d_b; ++c2) mat_k[r][c2] = mat_k[r][c2] - fac * mat_k[rk_k][c2];
                                }
                            }
                            ++rk_k;
                        }
                    }

                    if (d_b <= 16 && !exact_ldlt_psd_bigrat(m_blk)) {
                        return {false, "exact BigRat LDL^T check failed"};
                    }

                    tot_hilbert_verified += static_cast<uint64_t>(mult_w) * static_cast<uint64_t>(d_b);
                }
                prev_orb_dims = std::move(cur_orb_dims);
            }
        }

        if (blocks_seen != blks_arr.size()) return {false, "unused extra blocks in certificate"};
        if (tot_hilbert_verified != (1ULL << n)) return {false, "Hilbert dimension exhaustion failed"};

        std::ostringstream msg;
        msg << "CERTIFIED e_0/J >= " << bound_num.to_string() << "/" << bound_den.to_string()
            << " (" << blocks_seen << " blocks, sum=" << tot_hilbert_verified << ")";
        return {true, msg.str()};
    } catch (const std::exception& ex) {
        return {false, std::string("exception: ") + ex.what()};
    }
}

bool run_tamper_suite(const JsonVal& root, std::vector<std::string>& logs) {
    std::map<std::string, JsonVal> by_id;
    for (const auto& c : root.at("certificates").as_arr()) {
        by_id[c.at("id").as_str()] = c;
    }

    // Tamper 1: Inflate Pyrochlore Crown18* 4-body bound upward (-1/2)
    {
        JsonVal t = by_id.at("pyro_crown18_star_4body");
        t.oval["bound_num"].ival = BigInt(-1);
        t.oval["bound_den"].ival = BigInt(2);
        t.oval["bound_scaled"].ival = -BigInt::div_exact(t.oval["op_denom"].ival, BigInt(2));
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 1 REJECTED] Inflated Pyrochlore bound -> " + msg);
    }
    // Tamper 2: Break Fd-3m zero-sum balance
    {
        JsonVal t = by_id.at("pyro_hourglass7");
        t.oval["terms"].aval[0].oval["coeff"].ival += BigInt(1);
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 2 REJECTED] Broken Fd-3m zero-sum balance -> " + msg);
    }
    // Tamper 3: Wrong NN normalization
    {
        JsonVal t = by_id.at("pyro_tet4");
        for (auto& tm : t.oval["terms"].aval) tm.oval["coeff"].ival = tm.oval["coeff"].ival * BigInt(2);
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 3 REJECTED] Wrong NN normalization -> " + msg);
    }
    // Tamper 4: Duplicate CG pivot pair (rank deficiency)
    {
        JsonVal t = by_id.at("kagome_david12_4body");
        for (auto& b : t.oval["blocks"].aval) {
            if (b.at("d_b").as_i64() >= 2) {
                b.oval["piv_cg_pairs"].aval[1] = b.oval["piv_cg_pairs"].aval[0];
                break;
            }
        }
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 4 REJECTED] Rank-deficient CG basis -> " + msg);
    }
    // Tamper 5: Drop one block (Hilbert dimension shortfall)
    {
        JsonVal t = by_id.at("kagome_david12_4body");
        t.oval["blocks"].aval.pop_back();
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 5 REJECTED] Missing symmetry block -> " + msg);
    }
    // Tamper 6: Corrupt L0 Cholesky entry
    {
        JsonVal t = by_id.at("kagome_david12_4body");
        size_t best_i = 0;
        for (size_t i = 1; i < t.oval["blocks"].aval.size(); ++i) {
            if (t.oval["blocks"].aval[i].at("d_b").as_i64() > t.oval["blocks"].aval[best_i].at("d_b").as_i64()) best_i = i;
        }
        t.oval["blocks"].aval[best_i].oval["L0"].aval[0].aval[0].ival += BigInt(10000000);
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 6 REJECTED] Corrupted L0 Cholesky factor -> " + msg);
    }
    // Tamper 7: Inflate Kagome David12 bound upward (-43/100)
    {
        JsonVal t = by_id.at("kagome_david12_4body");
        t.oval["bound_num"].ival = BigInt(-43);
        t.oval["bound_den"].ival = BigInt(100);
        t.oval["bound_scaled"].ival = BigInt::div_exact(t.oval["op_denom"].ival * BigInt(-43), BigInt(100));
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 7 REJECTED] Inflated Kagome David12 bound -> " + msg);
    }
    // Tamper 8: Zero op_denom
    {
        JsonVal t = by_id.at("kagome_tri3");
        t.oval["op_denom"].ival = BigInt(0);
        auto [ok, msg] = verify_single_certificate(t);
        if (ok) return false;
        logs.push_back("  [TAMPER 8 REJECTED] Zero denominator -> " + msg);
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string cert_path = "certs/x82_spin_bounds.json";
    bool run_tampers = true;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--with-tampers") run_tampers = true;
        else if (arg == "--no-tampers") run_tampers = false;
        else cert_path = arg;
    }

    std::cout << "=== X-82 Verifier V2 (Standalone C++20 BigInt/BigRat) ===\n";
    std::cout << "Certificate file: " << cert_path << "\n";

    JsonVal root;
    try {
        root = load_pure_integer_json_file(cert_path);
    } catch (const std::exception& ex) {
        std::cout << "[FAIL] Pure-integer JSON check failed: " << ex.what() << "\n";
        return 1;
    }

    if (root.oval.find("schema") == root.oval.end() ||
        root.at("schema").as_str() != "x82_frustrated_spin_rational_ldlt_v1") {
        std::cout << "[FAIL] Unexpected schema\n";
        return 1;
    }

    const auto& certs = root.at("certificates").as_arr();
    if (certs.empty()) {
        std::cout << "[FAIL] Empty certificates array\n";
        return 1;
    }

    std::map<std::string, BigRat> bounds_by_id;
    for (const auto& c : certs) {
        auto tc = std::chrono::steady_clock::now();
        auto [ok, msg] = verify_single_certificate(c);
        auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - tc).count();
        std::string cid = c.at("id").as_str();
        if (!ok) {
            std::cout << "  [FAIL] " << cid << ": " << msg << "\n";
            return 1;
        }
        std::cout << "  [PASS] " << cid << ": " << msg << " (" << ms << " ms)\n";
        bounds_by_id[cid] = BigRat(c.at("bound_num").as_bigint(), c.at("bound_den").as_bigint());
    }

    if (bounds_by_id.count("pyro_crown18_star_4body")) {
        BigRat kp_rec(-549832, 1000000);
        BigRat ours = bounds_by_id["pyro_crown18_star_4body"];
        if (!(ours > kp_rec)) {
            std::cout << "[FAIL] Pyrochlore bound does not beat Kranitz-Penc\n";
            return 1;
        }
        BigRat diff = ours - kp_rec;
        std::cout << "  [MILESTONE] Pyrochlore Crown18* 4-body (" << ours.num.to_string() << "/" << ours.den.to_string()
                  << ") > Kranitz-Penc (-549832/1000000) by +" << diff.num.to_string() << "/" << diff.den.to_string() << " J\n";
    }

    if (run_tampers && bounds_by_id.count("pyro_crown18_star_4body") && bounds_by_id.count("kagome_david12_4body")) {
        std::cout << "\n--- Running 8 Adversarial Tamper Checks ---\n";
        std::vector<std::string> tlogs;
        if (!run_tamper_suite(root, tlogs)) {
            std::cout << "[FAIL] Adversarial tamper suite failed!\n";
            return 1;
        }
        for (const auto& l : tlogs) std::cout << l << "\n";
    }

    auto tot_ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "\n=== ALL X-82 VERIFIER V2 CHECKS PASSED IN " << tot_ms << " ms (ZERO INEXACT ARITHMETIC) ===\n";
    return 0;
}
