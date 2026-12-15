// Clean-Room Verifier V2 (C++20 Arbitrary-Precision BigInt / BigRat — Zero Inexact Types)
// Campaign: F2 (Horodecki NPT Bound Entanglement, arXiv:2611.34921) & T-09 (OpenAI Sep 27, 2026)
// Compile: clang++ -std=c++20 -O2 -Wall -Wextra -Werror verifier_v2_cpp.cpp -o verifier_v2_cpp

#include <algorithm>
#include <array>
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

namespace {

constexpr uint32_t BASE = 1000000000U;

struct BigInt {
    bool neg = false;
    std::vector<uint32_t> limbs; // little-endian base 10^9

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

    // Requires |a| >= |b|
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

    bool operator==(const BigInt& o) const {
        return neg == o.neg && limbs == o.limbs;
    }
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

    bool fits_u128() const { return limbs.size() <= 4; } // 10^36 < 3.4e38

    unsigned __int128 to_u128_abs() const {
        unsigned __int128 v = 0;
        for (size_t i = limbs.size(); i > 0; --i) {
            v = v * BASE + limbs[i - 1];
        }
        return v;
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
        auto [q, r] = divmod_abs(a, b_pos);
        if (!r.is_zero()) throw std::runtime_error("inexact division in div_exact");
        q.neg = a.neg;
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
    bool operator<=(const BigRat& o) const { return (*this < o) || (*this == o); }
    bool operator>(const BigRat& o) const { return o < *this; }
    bool operator>=(const BigRat& o) const { return !(*this < o); }

    BigRat operator-() const {
        BigRat r = *this;
        r.num = -r.num;
        return r;
    }

    BigRat operator+(const BigRat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        if (den == o.den) return BigRat(num + o.num, den);
        BigInt g = BigInt::gcd(den, o.den);
        BigInt bd = BigInt::div_exact(den, g);
        BigInt od = BigInt::div_exact(o.den, g);
        return BigRat(num * od + o.num * bd, bd * o.den);
    }

    BigRat operator-(const BigRat& o) const { return *this + (-o); }

    BigRat operator*(const BigRat& o) const {
        if (is_zero() || o.is_zero()) return BigRat(0);
        BigInt g1 = BigInt::gcd(num, o.den);
        BigInt g2 = BigInt::gcd(o.num, den);
        BigInt n1 = (g1 == BigInt(1)) ? num : BigInt::div_exact(num, g1);
        BigInt d2 = (g1 == BigInt(1)) ? o.den : BigInt::div_exact(o.den, g1);
        BigInt n2 = (g2 == BigInt(1)) ? o.num : BigInt::div_exact(o.num, g2);
        BigInt d1 = (g2 == BigInt(1)) ? den : BigInt::div_exact(den, g2);
        BigRat res;
        res.num = n1 * n2;
        res.den = d1 * d2;
        return res;
    }

    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat div by zero");
        BigRat inv;
        inv.num = o.den;
        inv.den = o.num;
        if (inv.den.neg) {
            inv.den.neg = false;
            inv.num.neg = !inv.num.neg;
        }
        return (*this) * inv;
    }

    BigRat& operator+=(const BigRat& o) {
        *this = *this + o;
        return *this;
    }
    BigRat& operator-=(const BigRat& o) {
        *this = *this - o;
        return *this;
    }
};

// Minimal exact JSON parser (supports integers via BigInt, strings, arrays, objects — zero inexact types)
struct JsonVal {
    enum Kind { J_INT, J_STR, J_ARR, J_OBJ } kind = J_INT;
    BigInt int_v{};
    std::string str_v{};
    std::vector<JsonVal> arr_v{};
    std::map<std::string, JsonVal> obj_v{};

    const JsonVal& at(const std::string& k) const {
        auto it = obj_v.find(k);
        if (it == obj_v.end()) throw std::runtime_error("missing JSON key: " + k);
        return it->second;
    }
    int to_i32() const {
        if (kind != J_INT) throw std::runtime_error("expected int JSON");
        int64_t v = 0;
        for (size_t i = int_v.limbs.size(); i > 0; --i) {
            v = v * static_cast<int64_t>(BASE) + static_cast<int64_t>(int_v.limbs[i - 1]);
        }
        return static_cast<int>(int_v.neg ? -v : v);
    }
    BigRat to_rat_pair() const {
        if (kind != J_ARR || arr_v.size() != 2) throw std::runtime_error("expected [num, den]");
        return BigRat(arr_v[0].int_v, arr_v[1].int_v);
    }
};

class JsonParser {
    const std::string& src_;
    size_t pos_ = 0;

    void skip_ws() {
        while (pos_ < src_.size() && std::isspace(static_cast<unsigned char>(src_[pos_]))) ++pos_;
    }

    std::string parse_str() {
        if (src_[pos_] != '"') throw std::runtime_error("expected quote");
        ++pos_;
        std::string out;
        while (pos_ < src_.size() && src_[pos_] != '"') {
            if (src_[pos_] == '\\') {
                ++pos_;
                if (pos_ >= src_.size()) throw std::runtime_error("bad escape");
            }
            out.push_back(src_[pos_++]);
        }
        if (pos_ >= src_.size()) throw std::runtime_error("unterminated string");
        ++pos_;
        return out;
    }

public:
    explicit JsonParser(const std::string& s) : src_(s) {}

    JsonVal parse_val() {
        skip_ws();
        if (pos_ >= src_.size()) throw std::runtime_error("unexpected EOF in JSON");
        char c = src_[pos_];
        if (c == '"') {
            JsonVal v;
            v.kind = JsonVal::J_STR;
            v.str_v = parse_str();
            return v;
        }
        if (c == '[') {
            ++pos_;
            JsonVal v;
            v.kind = JsonVal::J_ARR;
            skip_ws();
            if (pos_ < src_.size() && src_[pos_] == ']') {
                ++pos_;
                return v;
            }
            while (true) {
                v.arr_v.push_back(parse_val());
                skip_ws();
                if (pos_ < src_.size() && src_[pos_] == ',') {
                    ++pos_;
                } else if (pos_ < src_.size() && src_[pos_] == ']') {
                    ++pos_;
                    break;
                } else {
                    throw std::runtime_error("expected , or ]");
                }
            }
            return v;
        }
        if (c == '{') {
            ++pos_;
            JsonVal v;
            v.kind = JsonVal::J_OBJ;
            skip_ws();
            if (pos_ < src_.size() && src_[pos_] == '}') {
                ++pos_;
                return v;
            }
            while (true) {
                skip_ws();
                std::string key = parse_str();
                skip_ws();
                if (pos_ >= src_.size() || src_[pos_] != ':') throw std::runtime_error("expected :");
                ++pos_;
                v.obj_v[key] = parse_val();
                skip_ws();
                if (pos_ < src_.size() && src_[pos_] == ',') {
                    ++pos_;
                } else if (pos_ < src_.size() && src_[pos_] == '}') {
                    ++pos_;
                    break;
                } else {
                    throw std::runtime_error("expected , or }");
                }
            }
            return v;
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            size_t start = pos_;
            if (src_[pos_] == '-') ++pos_;
            while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
            if (pos_ < src_.size() && (src_[pos_] == '.' || src_[pos_] == 'e' || src_[pos_] == 'E')) {
                throw std::runtime_error("inexact literal forbidden in certificate JSON");
            }
            JsonVal v;
            v.kind = JsonVal::J_INT;
            v.int_v = BigInt::from_string(src_.substr(start, pos_ - start));
            return v;
        }
        throw std::runtime_error(std::string("unexpected char in JSON: ") + c);
    }
};

using tup4 = std::array<int, 4>;
using RatMat = std::vector<std::vector<BigRat>>;
using IntMat = std::vector<std::vector<int64_t>>;

std::vector<tup4> build_perms_s4() {
    std::vector<tup4> out;
    tup4 p = {0, 1, 2, 3};
    do {
        out.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    return out;
}

std::pair<bool, int> exact_ldlt_psd(const RatMat& mat, bool require_strict_pd = false) {
    size_t n = mat.size();
    RatMat a = mat;
    for (size_t i = 0; i < n; ++i) {
        if (a[i].size() != n) return {false, -1};
        for (size_t j = i + 1; j < n; ++j) {
            if (a[i][j] != a[j][i]) return {false, -1};
        }
    }
    std::vector<bool> used(n, false);
    int rank = 0;
    for (size_t step = 0; step < n; ++step) {
        int piv = -1;
        for (size_t i = 0; i < n; ++i) {
            if (!used[i]) {
                if (a[i][i].is_neg()) return {false, rank};
                if (a[i][i].is_pos() && piv == -1) piv = static_cast<int>(i);
            }
        }
        if (piv == -1) {
            if (require_strict_pd) return {false, rank};
            for (size_t i = 0; i < n; ++i) {
                if (!used[i]) {
                    for (size_t j = 0; j < n; ++j) {
                        if (!used[j] && !a[i][j].is_zero()) return {false, rank};
                    }
                }
            }
            return {true, rank};
        }
        size_t upiv = static_cast<size_t>(piv);
        used[upiv] = true;
        ++rank;
        BigRat d_piv = a[upiv][upiv];
        for (size_t i = 0; i < n; ++i) {
            if (!used[i] && !a[i][upiv].is_zero()) {
                BigRat fac = a[i][upiv] / d_piv;
                for (size_t j = i; j < n; ++j) {
                    if (!used[j]) {
                        BigRat val = a[i][j] - fac * a[upiv][j];
                        a[i][j] = val;
                        a[j][i] = val;
                    }
                }
            }
        }
    }
    bool ok = !require_strict_pd || (rank == static_cast<int>(n));
    return {ok, rank};
}

bool verify_d8_s4_certificate(
    int64_t a1, int64_t c1, int64_t a2, int64_t b2, int64_t denom,
    const std::vector<int64_t>& m_int, const std::vector<tup4>& perms
) {
    if (m_int.size() != 24 || denom <= 0) return false;
    if (a1 - c1 < 0 || a1 + c1 < 0) return false;
    if (a2 < 0 || a2 + 8 * b2 < 0) return false;
    int64_t ci = 8 * a1 * a2 + a1 * b2 + c1 * a2;
    int64_t cf = c1 * b2;
    if (ci + 8 * cf >= 0) return false;

    std::map<tup4, size_t> perm_idx;
    for (size_t i = 0; i < 24; ++i) perm_idx[perms[i]] = i;
    for (size_t i = 0; i < 24; ++i) {
        tup4 inv{};
        for (int s = 0; s < 4; ++s) {
            for (int k = 0; k < 4; ++k) {
                if (perms[i][static_cast<size_t>(k)] == s) inv[static_cast<size_t>(s)] = k;
            }
        }
        if (m_int[i] != m_int[perm_idx[inv]]) return false;
    }

    std::map<std::array<int, 8>, std::vector<tup4>> blocks_j, blocks_q;
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            for (int k = 0; k < 8; ++k) {
                for (int l = 0; l < 8; ++l) {
                    tup4 r = {i, j, k, l};
                    std::array<int, 8> wj = {0,0,0,0,0,0,0,0};
                    wj[static_cast<size_t>(j)] += 1;
                    wj[static_cast<size_t>(i)] -= 1;
                    wj[static_cast<size_t>(k)] -= 1;
                    wj[static_cast<size_t>(l)] -= 1;
                    blocks_j[wj].push_back(r);

                    std::array<int, 8> wq = {0,0,0,0,0,0,0,0};
                    wq[static_cast<size_t>(i)] += 1;
                    wq[static_cast<size_t>(j)] -= 1;
                    wq[static_cast<size_t>(k)] -= 1;
                    wq[static_cast<size_t>(l)] -= 1;
                    blocks_q[wq].push_back(r);
                }
            }
        }
    }

    std::map<size_t, int> counts_j;
    std::map<size_t, std::vector<tup4>> rep_j, rep_q;
    for (const auto& kv : blocks_j) {
        size_t sz = kv.second.size();
        counts_j[sz] += 1;
        if (rep_j.find(sz) == rep_j.end()) rep_j[sz] = kv.second;
    }
    if (counts_j[1] != 56 || counts_j[3] != 336 || counts_j[6] != 280 || counts_j[22] != 8 || counts_j[42] != 28) {
        return false;
    }
    for (const auto& kv : blocks_q) {
        size_t sz = kv.second.size();
        if (rep_q.find(sz) == rep_q.end()) rep_q[sz] = kv.second;
    }

    auto j_entry = [&](const tup4& r, const tup4& c) -> int64_t {
        int64_t jl = ((r[0] == c[0] && r[2] == c[2]) ? a1 : 0) + ((r[0] == c[2] && r[2] == c[0]) ? c1 : 0);
        if (jl == 0) return 0;
        int64_t jm = ((r[1] == c[1] && r[3] == c[3]) ? a2 : 0) + ((r[1] == r[3] && c[1] == c[3]) ? b2 : 0);
        return jl * jm;
    };

    auto q_num_entry = [&](const tup4& r, const tup4& c, bool gin) -> int64_t {
        tup4 rp = gin ? tup4{c[0], r[1], r[2], r[3]} : tup4{r[0], c[1], r[2], r[3]};
        tup4 cp = gin ? tup4{r[0], c[1], c[2], c[3]} : tup4{c[0], r[1], c[2], c[3]};
        int64_t tot = 0;
        for (size_t p = 0; p < 24; ++p) {
            const auto& pi = perms[p];
            if (rp[0] == cp[static_cast<size_t>(pi[0])] && rp[1] == cp[static_cast<size_t>(pi[1])] &&
                rp[2] == cp[static_cast<size_t>(pi[2])] && rp[3] == cp[static_cast<size_t>(pi[3])]) {
                tot += m_int[p];
            }
        }
        return tot;
    };

    for (size_t sz : {size_t(1), size_t(3), size_t(6), size_t(22), size_t(42)}) {
        const auto& bas = rep_j[sz];
        RatMat mp(sz, std::vector<BigRat>(sz)), mm(sz, std::vector<BigRat>(sz));
        for (size_t i = 0; i < sz; ++i) {
            for (size_t j = 0; j < sz; ++j) {
                int64_t jv = denom * j_entry(bas[i], bas[j]);
                int64_t qv = q_num_entry(bas[i], bas[j], false);
                mp[i][j] = BigRat(jv + qv);
                mm[i][j] = BigRat(jv - qv);
            }
        }
        if (!exact_ldlt_psd(mp).first || !exact_ldlt_psd(mm).first) return false;

        const auto& bas_q = rep_q[sz];
        RatMat mq(sz, std::vector<BigRat>(sz));
        for (size_t i = 0; i < sz; ++i) {
            for (size_t j = 0; j < sz; ++j) {
                mq[i][j] = BigRat(q_num_entry(bas_q[i], bas_q[j], true));
            }
        }
        if (!exact_ldlt_psd(mq).first) return false;
    }

    // All 4096 * 64 = 262,144 entries of (J - Q)(|u> x I) == 0
    for (int r0 = 0; r0 < 8; ++r0) {
        for (int r1 = 0; r1 < 8; ++r1) {
            for (int r2 = 0; r2 < 8; ++r2) {
                for (int r3 = 0; r3 < 8; ++r3) {
                    for (int k2 = 0; k2 < 8; ++k2) {
                        for (int l2 = 0; l2 < 8; ++l2) {
                            int64_t j_sum = 0;
                            if (r2 == k2) {
                                int t = r0;
                                int64_t jm = ((r1 == t && r3 == l2) ? a2 : 0) + ((r1 == r3 && t == l2) ? b2 : 0);
                                j_sum += a1 * jm;
                            }
                            if (r0 == k2) {
                                int t = r2;
                                int64_t jm = ((r1 == t && r3 == l2) ? a2 : 0) + ((r1 == r3 && t == l2) ? b2 : 0);
                                j_sum += c1 * jm;
                            }
                            int64_t q_sum = 0;
                            for (size_t p = 0; p < 24; ++p) {
                                int64_t mv = m_int[p];
                                if (mv == 0) continue;
                                const auto& pi = perms[p];
                                for (int t = 0; t < 8; ++t) {
                                    tup4 rp = {r0, t, r2, r3};
                                    tup4 cp = {t, r1, k2, l2};
                                    if (rp[0] == cp[static_cast<size_t>(pi[0])] && rp[1] == cp[static_cast<size_t>(pi[1])] &&
                                        rp[2] == cp[static_cast<size_t>(pi[2])] && rp[3] == cp[static_cast<size_t>(pi[3])]) {
                                        q_sum += mv;
                                    }
                                }
                            }
                            if (denom * j_sum != q_sum) return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

struct IrrepBlk {
    std::string name;
    std::string kind; // "", "dist_triv", "dist_std", "eq_triv", "eq_std"
    std::vector<tup4> bas_main;
    std::vector<tup4> bas_pats;
    int m_mult = 0;
    std::vector<IntMat> bmats; // 24 matrices
};

std::pair<std::vector<IrrepBlk>, std::vector<IrrepBlk>> build_pure_int_irrep_blocks_v2(
    int D, const std::vector<tup4>& perms
) {
    auto build_mode = [&](bool is_j) -> std::vector<IrrepBlk> {
        auto elem_b = [&](const tup4& pi, const tup4& r, const tup4& c) -> int64_t {
            tup4 rp = is_j ? tup4{r[0], c[1], r[2], r[3]} : tup4{c[0], r[1], r[2], r[3]};
            tup4 cp = is_j ? tup4{c[0], r[1], c[2], c[3]} : tup4{r[0], c[1], c[2], c[3]};
            return (rp[0] == cp[static_cast<size_t>(pi[0])] && rp[1] == cp[static_cast<size_t>(pi[1])] &&
                    rp[2] == cp[static_cast<size_t>(pi[2])] && rp[3] == cp[static_cast<size_t>(pi[3])]) ? 1 : 0;
        };

        std::vector<IrrepBlk> out;
        auto add_fixed = [&](const std::string& nm, const std::vector<tup4>& bas) {
            IrrepBlk blk;
            blk.name = nm;
            blk.bas_main = bas;
            size_t sz = bas.size();
            for (const auto& pi : perms) {
                IntMat m(sz, std::vector<int64_t>(sz, 0));
                for (size_t i = 0; i < sz; ++i)
                    for (size_t j = 0; j < sz; ++j)
                        m[i][j] = elem_b(pi, bas[i], bas[j]);
                blk.bmats.push_back(std::move(m));
            }
            out.push_back(std::move(blk));
        };

        if (D >= 4) {
            std::vector<tup4> bas6;
            for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b)
                    for (int c = 0; c < 4; ++c)
                        for (int d = 0; d < 4; ++d) {
                            tup4 r = {a, b, c, d};
                            int pos = is_j ? r[1] : r[0];
                            std::array<int, 3> oth = {is_j ? r[0] : r[1], r[2], r[3]};
                            std::sort(oth.begin(), oth.end());
                            if (pos == 1 && oth == std::array<int, 3>{0, 2, 3}) bas6.push_back(r);
                        }
            add_fixed("fix6", bas6);
        }
        if (D >= 3) {
            std::vector<tup4> bas3;
            for (int a = 0; a < 3; ++a)
                for (int b = 0; b < 3; ++b)
                    for (int c = 0; c < 3; ++c)
                        for (int d = 0; d < 3; ++d) {
                            tup4 r = {a, b, c, d};
                            int pos = is_j ? r[1] : r[0];
                            std::array<int, 3> oth = {is_j ? r[0] : r[1], r[2], r[3]};
                            std::sort(oth.begin(), oth.end());
                            if (pos == 1 && oth == std::array<int, 3>{0, 0, 2}) bas3.push_back(r);
                        }
            add_fixed("fix3", bas3);
        }
        add_fixed("fix1", {is_j ? tup4{0, 1, 0, 0} : tup4{1, 0, 0, 0}});

        if (D >= 2) {
            std::vector<tup4> fixed_st, t2_pats;
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b)
                    for (int c = 0; c < 2; ++c)
                        for (int d = 0; d < 2; ++d) {
                            tup4 r = {a, b, c, d};
                            std::array<int, 3> negs = {is_j ? r[0] : r[1], r[2], r[3]};
                            int pos = is_j ? r[1] : r[0];
                            int c0 = (negs[0] == 0) + (negs[1] == 0) + (negs[2] == 0) - (pos == 0 ? 1 : 0);
                            int c1 = (negs[0] == 1) + (negs[1] == 1) + (negs[2] == 1) - (pos == 1 ? 1 : 0);
                            if (c0 == 1 && c1 == 1) fixed_st.push_back(r);
                        }
            for (int a = 0; a < 3; ++a)
                for (int b = 0; b < 3; ++b)
                    for (int c = 0; c < 3; ++c)
                        for (int d = 0; d < 3; ++d) {
                            tup4 r = {a, b, c, d};
                            int pos = is_j ? r[1] : r[0];
                            std::array<int, 3> oth = {is_j ? r[0] : r[1], r[2], r[3]};
                            std::sort(oth.begin(), oth.end());
                            if (pos == 2 && oth == std::array<int, 3>{0, 1, 2}) t2_pats.push_back(r);
                        }
            size_t nf = fixed_st.size();
            size_t nt = (D >= 3) ? t2_pats.size() : 0;
            size_t sz_triv = nf + nt;
            int m_other = D - 2;
            IrrepBlk blk_t;
            blk_t.name = "J2_dist_triv";
            blk_t.kind = "dist_triv";
            blk_t.bas_main = fixed_st;
            blk_t.bas_pats = t2_pats;
            blk_t.m_mult = m_other;
            for (const auto& pi : perms) {
                IntMat m(sz_triv, std::vector<int64_t>(sz_triv, 0));
                for (size_t i = 0; i < nf; ++i)
                    for (size_t j = 0; j < nf; ++j)
                        m[i][j] = elem_b(pi, fixed_st[i], fixed_st[j]);
                if (m_other >= 1) {
                    for (size_t i = 0; i < nf; ++i)
                        for (size_t j = 0; j < nt; ++j) {
                            m[i][nf + j] = m_other * elem_b(pi, fixed_st[i], t2_pats[j]);
                            m[nf + j][i] = m_other * elem_b(pi, t2_pats[j], fixed_st[i]);
                        }
                    for (size_t i = 0; i < nt; ++i)
                        for (size_t j = 0; j < nt; ++j) {
                            tup4 c3 = t2_pats[j];
                            for (int& x : c3) if (x == 2) x = 3;
                            m[nf + i][nf + j] = m_other * (elem_b(pi, t2_pats[i], t2_pats[j]) +
                                                           (m_other - 1) * elem_b(pi, t2_pats[i], c3));
                        }
                }
                blk_t.bmats.push_back(std::move(m));
            }
            out.push_back(std::move(blk_t));

            if (m_other >= 2) {
                IrrepBlk blk_s;
                blk_s.name = "J2_dist_std";
                blk_s.kind = "dist_std";
                blk_s.bas_pats = t2_pats;
                size_t sz_s = t2_pats.size();
                for (const auto& pi : perms) {
                    IntMat m(sz_s, std::vector<int64_t>(sz_s, 0));
                    for (size_t i = 0; i < sz_s; ++i)
                        for (size_t j = 0; j < sz_s; ++j) {
                            tup4 c3 = t2_pats[j];
                            for (int& x : c3) if (x == 2) x = 3;
                            m[i][j] = elem_b(pi, t2_pats[i], t2_pats[j]) - elem_b(pi, t2_pats[i], c3);
                        }
                    blk_s.bmats.push_back(std::move(m));
                }
                out.push_back(std::move(blk_s));
            }
        }

        std::vector<tup4> t1_pats;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                for (int c = 0; c < 2; ++c)
                    for (int d = 0; d < 2; ++d) {
                        tup4 r = {a, b, c, d};
                        int pos = is_j ? r[1] : r[0];
                        std::array<int, 3> oth = {is_j ? r[0] : r[1], r[2], r[3]};
                        std::sort(oth.begin(), oth.end());
                        if (pos == 1 && oth == std::array<int, 3>{0, 0, 1}) t1_pats.push_back(r);
                    }
        int m_eq = D - 1;
        size_t nt1 = t1_pats.size();
        IrrepBlk blk_et;
        blk_et.name = "J2_eq_triv";
        blk_et.kind = "eq_triv";
        blk_et.bas_main = {tup4{0, 0, 0, 0}};
        blk_et.bas_pats = t1_pats;
        blk_et.m_mult = m_eq;
        for (const auto& pi : perms) {
            IntMat m(1 + nt1, std::vector<int64_t>(1 + nt1, 0));
            m[0][0] = elem_b(pi, {0, 0, 0, 0}, {0, 0, 0, 0});
            for (size_t j = 0; j < nt1; ++j) {
                m[0][1 + j] = m_eq * elem_b(pi, {0, 0, 0, 0}, t1_pats[j]);
                m[1 + j][0] = m_eq * elem_b(pi, t1_pats[j], {0, 0, 0, 0});
            }
            for (size_t i = 0; i < nt1; ++i)
                for (size_t j = 0; j < nt1; ++j) {
                    tup4 c2 = t1_pats[j];
                    for (int& x : c2) if (x == 1) x = 2;
                    m[1 + i][1 + j] = m_eq * (elem_b(pi, t1_pats[i], t1_pats[j]) +
                                              (m_eq - 1) * elem_b(pi, t1_pats[i], c2));
                }
            blk_et.bmats.push_back(std::move(m));
        }
        out.push_back(std::move(blk_et));

        if (m_eq >= 2) {
            IrrepBlk blk_es;
            blk_es.name = "J2_eq_std";
            blk_es.kind = "eq_std";
            blk_es.bas_pats = t1_pats;
            for (const auto& pi : perms) {
                IntMat m(nt1, std::vector<int64_t>(nt1, 0));
                for (size_t i = 0; i < nt1; ++i)
                    for (size_t j = 0; j < nt1; ++j) {
                        tup4 c2 = t1_pats[j];
                        for (int& x : c2) if (x == 1) x = 2;
                        m[i][j] = elem_b(pi, t1_pats[i], t1_pats[j]) - elem_b(pi, t1_pats[i], c2);
                    }
                blk_es.bmats.push_back(std::move(m));
            }
            out.push_back(std::move(blk_es));
        }
        return out;
    };
    return {build_mode(true), build_mode(false)};
}

std::vector<IntMat> build_pure_int_j_mats_v2(
    const std::vector<IrrepBlk>& j_blks, int64_t a1, int64_t c1, int64_t a2, int64_t b2
) {
    auto je = [&](const tup4& r, const tup4& c) -> int64_t {
        int64_t jl = ((r[0] == c[0] && r[2] == c[2]) ? a1 : 0) + ((r[0] == c[2] && r[2] == c[0]) ? c1 : 0);
        if (jl == 0) return 0;
        int64_t jm = ((r[1] == c[1] && r[3] == c[3]) ? a2 : 0) + ((r[1] == r[3] && c[1] == c[3]) ? b2 : 0);
        return jl * jm;
    };
    std::vector<IntMat> out;
    for (const auto& blk : j_blks) {
        size_t sz = blk.bmats[0].size();
        IntMat m(sz, std::vector<int64_t>(sz, 0));
        if (blk.kind.empty()) {
            for (size_t i = 0; i < sz; ++i)
                for (size_t j = 0; j < sz; ++j)
                    m[i][j] = je(blk.bas_main[i], blk.bas_main[j]);
        } else if (blk.kind == "dist_triv") {
            size_t nf = blk.bas_main.size();
            size_t nt = (blk.m_mult >= 1) ? blk.bas_pats.size() : 0;
            for (size_t i = 0; i < nf; ++i)
                for (size_t j = 0; j < nf; ++j)
                    m[i][j] = je(blk.bas_main[i], blk.bas_main[j]);
            if (blk.m_mult >= 1) {
                for (size_t i = 0; i < nf; ++i)
                    for (size_t j = 0; j < nt; ++j) {
                        m[i][nf + j] = blk.m_mult * je(blk.bas_main[i], blk.bas_pats[j]);
                        m[nf + j][i] = blk.m_mult * je(blk.bas_pats[j], blk.bas_main[i]);
                    }
                for (size_t i = 0; i < nt; ++i)
                    for (size_t j = 0; j < nt; ++j) {
                        tup4 c3 = blk.bas_pats[j];
                        for (int& x : c3) if (x == 2) x = 3;
                        m[nf + i][nf + j] = blk.m_mult * (je(blk.bas_pats[i], blk.bas_pats[j]) +
                                                          (blk.m_mult - 1) * je(blk.bas_pats[i], c3));
                    }
            }
        } else if (blk.kind == "dist_std") {
            for (size_t i = 0; i < sz; ++i)
                for (size_t j = 0; j < sz; ++j) {
                    tup4 c3 = blk.bas_pats[j];
                    for (int& x : c3) if (x == 2) x = 3;
                    m[i][j] = je(blk.bas_pats[i], blk.bas_pats[j]) - je(blk.bas_pats[i], c3);
                }
        } else if (blk.kind == "eq_triv") {
            size_t nt1 = blk.bas_pats.size();
            m[0][0] = je({0, 0, 0, 0}, {0, 0, 0, 0});
            for (size_t j = 0; j < nt1; ++j) {
                m[0][1 + j] = blk.m_mult * je({0, 0, 0, 0}, blk.bas_pats[j]);
                m[1 + j][0] = blk.m_mult * je(blk.bas_pats[j], {0, 0, 0, 0});
            }
            for (size_t i = 0; i < nt1; ++i)
                for (size_t j = 0; j < nt1; ++j) {
                    tup4 c2 = blk.bas_pats[j];
                    for (int& x : c2) if (x == 1) x = 2;
                    m[1 + i][1 + j] = blk.m_mult * (je(blk.bas_pats[i], blk.bas_pats[j]) +
                                                    (blk.m_mult - 1) * je(blk.bas_pats[i], c2));
                }
        } else if (blk.kind == "eq_std") {
            for (size_t i = 0; i < sz; ++i)
                for (size_t j = 0; j < sz; ++j) {
                    tup4 c2 = blk.bas_pats[j];
                    for (int& x : c2) if (x == 1) x = 2;
                    m[i][j] = je(blk.bas_pats[i], blk.bas_pats[j]) - je(blk.bas_pats[i], c2);
                }
        }
        out.push_back(std::move(m));
    }
    return out;
}

std::pair<bool, BigRat> verify_single_farkas_interval(
    const JsonVal& cert, const std::vector<tup4>& perms, int tamper_mode = 0
) {
    int D = cert.at("D").to_i32();
    BigRat a_lo = cert.at("a_lo").to_rat_pair();
    BigRat a_hi = cert.at("a_hi").to_rat_pair();
    if (!(BigRat(1) <= a_lo && a_lo < a_hi && a_hi <= BigRat(D))) return {false, BigRat(0)};

    BigRat b_hi = (BigRat(D) - a_lo) / (BigRat(D) * a_lo - BigRat(1));
    auto [j_int, q_int] = build_pure_int_irrep_blocks_v2(D, perms);
    auto j_const = build_pure_int_j_mats_v2(j_int, 0, -1, 0, 1);
    auto j_a1 = build_pure_int_j_mats_v2(j_int, 1, 0, 0, 1);
    auto j_a2 = build_pure_int_j_mats_v2(j_int, 0, -1, 1, 0);
    auto j_p = build_pure_int_j_mats_v2(j_int, 1, 0, 1, 0);

    int cap = std::min(D, 4);
    std::vector<tup4> test_r;
    for (int a = 0; a < cap; ++a)
        for (int b = 0; b < cap; ++b)
            for (int c = 0; c < cap; ++c)
                for (int d = 0; d < cap; ++d)
                    test_r.push_back({a, b, c, d});

    auto rhs_3d_int = [&](int64_t a1v, int64_t c1v, int64_t a2v, int64_t b2v) {
        auto je = [&](const tup4& r, const tup4& c) -> int64_t {
            int64_t jl = ((r[0] == c[0] && r[2] == c[2]) ? a1v : 0) + ((r[0] == c[2] && r[2] == c[0]) ? c1v : 0);
            int64_t jm = ((r[1] == c[1] && r[3] == c[3]) ? a2v : 0) + ((r[1] == r[3] && c[1] == c[3]) ? b2v : 0);
            return jl * jm;
        };
        std::vector<int64_t> out;
        for (const auto& r : test_r) {
            for (int k2 = 0; k2 < cap; ++k2) {
                for (int l2 = 0; l2 < cap; ++l2) {
                    int64_t v = 0;
                    for (int t = 0; t < cap; ++t) v += je(r, {t, t, k2, l2});
                    if (D > cap) v += static_cast<int64_t>(D - cap) * je(r, {cap, cap, k2, l2});
                    out.push_back(v);
                }
            }
        }
        return out;
    };

    auto r_const = rhs_3d_int(0, -1, 0, 1);
    auto r_a1 = rhs_3d_int(1, 0, 0, 1);
    auto r_a2 = rhs_3d_int(0, -1, 1, 0);
    auto r_p = rhs_3d_int(1, 0, 1, 0);

    std::vector<std::vector<BigRat>> aug;
    std::map<tup4, size_t> perm_idx;
    for (size_t i = 0; i < 24; ++i) perm_idx[perms[i]] = i;
    for (size_t i = 0; i < 24; ++i) {
        tup4 inv{};
        for (int s = 0; s < 4; ++s)
            for (int k = 0; k < 4; ++k)
                if (perms[i][static_cast<size_t>(k)] == s) inv[static_cast<size_t>(s)] = k;
        size_t inv_idx = perm_idx[inv];
        if (i < inv_idx) {
            std::vector<BigRat> row(28, BigRat(0));
            row[3 + i] = BigRat(1);
            row[3 + inv_idx] = BigRat(-1);
            aug.push_back(std::move(row));
        }
    }

    size_t eq_i = 0;
    for (const auto& r : test_r) {
        for (int k2 = 0; k2 < cap; ++k2) {
            for (int l2 = 0; l2 < cap; ++l2) {
                std::vector<BigRat> row(28, BigRat(0));
                row[0] = BigRat(-r_a1[eq_i]);
                row[1] = BigRat(-r_a2[eq_i]);
                row[2] = BigRat(-r_p[eq_i]);
                for (size_t p = 0; p < 24; ++p) {
                    const auto& pi = perms[p];
                    int64_t cnt = 0;
                    for (int t = 0; t < cap; ++t) {
                        tup4 rp = {r[0], t, r[2], r[3]};
                        tup4 cp = {t, r[1], k2, l2};
                        if (rp[0] == cp[static_cast<size_t>(pi[0])] && rp[1] == cp[static_cast<size_t>(pi[1])] &&
                            rp[2] == cp[static_cast<size_t>(pi[2])] && rp[3] == cp[static_cast<size_t>(pi[3])]) {
                            ++cnt;
                        }
                    }
                    if (D > cap) {
                        tup4 rp = {r[0], cap, r[2], r[3]};
                        tup4 cp = {cap, r[1], k2, l2};
                        if (rp[0] == cp[static_cast<size_t>(pi[0])] && rp[1] == cp[static_cast<size_t>(pi[1])] &&
                            rp[2] == cp[static_cast<size_t>(pi[2])] && rp[3] == cp[static_cast<size_t>(pi[3])]) {
                            cnt += (D - cap);
                        }
                    }
                    row[3 + p] = BigRat(cnt);
                }
                row[27] = BigRat(r_const[eq_i]);
                aug.push_back(std::move(row));
                ++eq_i;
            }
        }
    }

    std::vector<size_t> piv_cols;
    size_t cur_r = 0;
    for (size_t col = 0; col < 27; ++col) {
        size_t piv = aug.size();
        for (size_t r = cur_r; r < aug.size(); ++r) {
            if (!aug[r][col].is_zero()) {
                piv = r;
                break;
            }
        }
        if (piv == aug.size()) continue;
        if (piv != cur_r) std::swap(aug[cur_r], aug[piv]);
        BigRat pv = aug[cur_r][col];
        for (size_t c = col; c < 28; ++c) aug[cur_r][c] = aug[cur_r][c] / pv;
        for (size_t r = 0; r < aug.size(); ++r) {
            if (r != cur_r && !aug[r][col].is_zero()) {
                BigRat f = aug[r][col];
                for (size_t c = col; c < 28; ++c) {
                    if (!aug[cur_r][c].is_zero()) aug[r][c] -= f * aug[cur_r][c];
                }
            }
        }
        piv_cols.push_back(col);
        ++cur_r;
    }

    std::set<size_t> piv_set(piv_cols.begin(), piv_cols.end());
    std::vector<size_t> free_cols;
    for (size_t c = 0; c < 27; ++c) {
        if (piv_set.find(c) == piv_set.end()) free_cols.push_back(c);
    }
    size_t d_free = free_cols.size();

    std::vector<BigRat> x0_rat(27, BigRat(0));
    for (size_t ri = 0; ri < piv_cols.size(); ++ri) x0_rat[piv_cols[ri]] = aug[ri][27];
    std::vector<std::vector<BigRat>> n_rat(d_free, std::vector<BigRat>(27, BigRat(0)));
    for (size_t u = 0; u < d_free; ++u) {
        size_t fc = free_cols[u];
        n_rat[u][fc] = BigRat(1);
        for (size_t ri = 0; ri < piv_cols.size(); ++ri) {
            n_rat[u][piv_cols[ri]] = -aug[ri][fc];
        }
    }

    std::array<BigRat, 8> g_const = {
        -a_lo, a_hi, BigRat(0), BigRat(D), BigRat(0), BigRat(0), a_hi * b_hi, -(a_lo * b_hi)
    };
    std::array<std::array<BigRat, 27>, 8> g_mat{};
    g_mat[0][0] = BigRat(1);
    g_mat[1][0] = BigRat(-1);
    g_mat[2][1] = BigRat(1);
    g_mat[3][0] = BigRat(-1); g_mat[3][1] = BigRat(1); g_mat[3][2] = BigRat(-D);
    g_mat[4][1] = -a_lo; g_mat[4][2] = BigRat(1);
    g_mat[5][1] = a_hi; g_mat[5][2] = BigRat(-1);
    g_mat[6][0] = -b_hi; g_mat[6][1] = -a_hi; g_mat[6][2] = BigRat(1);
    g_mat[7][0] = b_hi; g_mat[7][1] = a_lo; g_mat[7][2] = BigRat(-1);

    struct AffBlk {
        std::string name;
        RatMat cr;
        std::vector<RatMat> bs;
    };
    std::vector<AffBlk> rat_blocks;
    for (size_t ri = 0; ri < 8; ++ri) {
        BigRat c0 = g_const[ri];
        for (size_t j = 0; j < 27; ++j) {
            if (!g_mat[ri][j].is_zero() && !x0_rat[j].is_zero()) c0 += g_mat[ri][j] * x0_rat[j];
        }
        std::vector<RatMat> bs(d_free, RatMat(1, std::vector<BigRat>(1, BigRat(0))));
        for (size_t u = 0; u < d_free; ++u) {
            BigRat s(0);
            for (size_t j = 0; j < 27; ++j) {
                if (!g_mat[ri][j].is_zero() && !n_rat[u][j].is_zero()) s += g_mat[ri][j] * n_rat[u][j];
            }
            bs[u][0][0] = s;
        }
        rat_blocks.push_back({"g" + std::to_string(ri), RatMat{{c0}}, std::move(bs)});
    }

    for (size_t bi = 0; bi < j_int.size(); ++bi) {
        size_t sz = j_int[bi].bmats[0].size();
        auto eval_jq = [&](const std::vector<BigRat>& xv, bool is_x0, int sign_q) {
            RatMat m(sz, std::vector<BigRat>(sz, BigRat(0)));
            for (size_t i = 0; i < sz; ++i) {
                for (size_t j = 0; j < sz; ++j) {
                    BigRat v = is_x0 ? BigRat(j_const[bi][i][j]) : BigRat(0);
                    if (j_a1[bi][i][j] != 0) v += xv[0] * BigRat(j_a1[bi][i][j]);
                    if (j_a2[bi][i][j] != 0) v += xv[1] * BigRat(j_a2[bi][i][j]);
                    if (j_p[bi][i][j] != 0) v += xv[2] * BigRat(j_p[bi][i][j]);
                    BigRat qs(0);
                    for (size_t p = 0; p < 24; ++p) {
                        int64_t bv = j_int[bi].bmats[p][i][j];
                        if (bv != 0 && !xv[3 + p].is_zero()) qs += xv[3 + p] * BigRat(bv);
                    }
                    m[i][j] = (sign_q > 0) ? (v + qs) : (v - qs);
                }
            }
            return m;
        };
        std::vector<RatMat> bp(d_free), bm(d_free);
        for (size_t u = 0; u < d_free; ++u) {
            bp[u] = eval_jq(n_rat[u], false, +1);
            bm[u] = eval_jq(n_rat[u], false, -1);
        }
        rat_blocks.push_back({"JpQ_" + j_int[bi].name, eval_jq(x0_rat, true, +1), std::move(bp)});
        rat_blocks.push_back({"JmQ_" + j_int[bi].name, eval_jq(x0_rat, true, -1), std::move(bm)});
    }

    for (size_t qi = 0; qi < q_int.size(); ++qi) {
        size_t sz = q_int[qi].bmats[0].size();
        auto eval_q = [&](const std::vector<BigRat>& xv) {
            RatMat m(sz, std::vector<BigRat>(sz, BigRat(0)));
            for (size_t i = 0; i < sz; ++i) {
                for (size_t j = 0; j < sz; ++j) {
                    BigRat qs(0);
                    for (size_t p = 0; p < 24; ++p) {
                        int64_t bv = q_int[qi].bmats[p][i][j];
                        if (bv != 0 && !xv[3 + p].is_zero()) qs += xv[3 + p] * BigRat(bv);
                    }
                    m[i][j] = qs;
                }
            }
            return m;
        };
        std::vector<RatMat> bq(d_free);
        for (size_t u = 0; u < d_free; ++u) bq[u] = eval_q(n_rat[u]);
        rat_blocks.push_back({"QG_" + q_int[qi].name, eval_q(x0_rat), std::move(bq)});
    }

    const auto& ys_arr = cert.at("Ys").arr_v;
    if (ys_arr.size() != rat_blocks.size()) return {false, BigRat(0)};

    BigRat c_tot(0);
    std::vector<BigRat> grad_z(d_free, BigRat(0));
    for (size_t k = 0; k < rat_blocks.size(); ++k) {
        const auto& pair_v = ys_arr[k].arr_v;
        if (pair_v[0].str_v != rat_blocks[k].name) return {false, BigRat(0)};
        size_t sz = rat_blocks[k].cr.size();
        const auto& rows_v = pair_v[1].arr_v;
        if (rows_v.size() != sz) return {false, BigRat(0)};
        RatMat ymat(sz, std::vector<BigRat>(sz));
        for (size_t i = 0; i < sz; ++i) {
            for (size_t j = 0; j < sz; ++j) {
                ymat[i][j] = rows_v[i].arr_v[j].to_rat_pair();
            }
        }
        if (k == 0 && tamper_mode == 1) ymat[0][0] = BigRat(-1);
        if (k == 0 && tamper_mode == 2) ymat[0][0] += BigRat(1);

        if (!exact_ldlt_psd(ymat, true).first) return {false, BigRat(0)};
        for (size_t i = 0; i < sz; ++i) {
            for (size_t j = 0; j < sz; ++j) {
                const BigRat& yij = ymat[i][j];
                if (yij.is_zero()) continue;
                if (!rat_blocks[k].cr[i][j].is_zero()) c_tot += yij * rat_blocks[k].cr[i][j];
                for (size_t u = 0; u < d_free; ++u) {
                    if (!rat_blocks[k].bs[u][i][j].is_zero()) {
                        grad_z[u] += yij * rat_blocks[k].bs[u][i][j];
                    }
                }
            }
        }
    }

    for (size_t u = 0; u < d_free; ++u) {
        if (!grad_z[u].is_zero()) return {false, c_tot};
    }
    if (!c_tot.is_neg()) return {false, c_tot};
    return {true, c_tot};
}

int64_t mod_pos(int64_t x, int64_t p) {
    int64_t r = x % p;
    return (r < 0) ? (r + p) : r;
}

int64_t mod_pow(int64_t base, int64_t exp, int64_t p) {
    int64_t res = 1;
    base = mod_pos(base, p);
    while (exp > 0) {
        if (exp & 1) res = (res * base) % p;
        base = (base * base) % p;
        exp >>= 1;
    }
    return res;
}

bool verify_t09_d17_channel_and_s20(
    const std::array<std::array<std::array<int64_t, 4>, 6>, 4>& pm,
    const BigRat& f1_tamper = BigRat(0),
    int64_t a2_tamper = 0
) {
    // 1. Check symmetry M_i^T M_j == M_j^T M_i and M_0^T M_0 == 36 I_4
    for (size_t i = 0; i < 4; ++i) {
        for (size_t j = i + 1; j < 4; ++j) {
            for (size_t a = 0; a < 4; ++a) {
                for (size_t b = 0; b < 4; ++b) {
                    int64_t lhs = 0, rhs = 0;
                    for (size_t r = 0; r < 6; ++r) {
                        lhs += pm[i][r][a] * pm[j][r][b];
                        rhs += pm[j][r][a] * pm[i][r][b];
                    }
                    if (lhs != rhs) return false;
                }
            }
        }
    }
    for (size_t a = 0; a < 4; ++a) {
        for (size_t b = 0; b < 4; ++b) {
            int64_t v0 = 0;
            for (size_t r = 0; r < 6; ++r) v0 += pm[0][r][a] * pm[0][r][b];
            if (v0 != ((a == b) ? 36 : 0)) return false;
        }
    }

    // 2. 3-prime modular Galois S_20 certificate (p = 41, 131, 139)
    using tup3 = std::array<int, 3>;
    std::vector<tup3> mons;
    std::map<tup3, size_t> mon_idx;
    for (int d = 0; d <= 4; ++d) {
        for (int a = 0; a <= d; ++a) {
            for (int b = 0; b <= d - a; ++b) {
                tup3 u = {a, b, d - a - b};
                mon_idx[u] = mons.size();
                mons.push_back(u);
            }
        }
    }
    const std::array<tup3, 4> eps = {tup3{0,0,0}, tup3{1,0,0}, tup3{0,1,0}, tup3{0,0,1}};

    std::vector<std::array<int64_t, 35>> r_minors;
    std::array<int, 6> sel = {0, 0, 1, 1, 1, 1};
    // Iterate over all 15 4-row combinations in lexicographic order:
    for (int r0 = 0; r0 < 6; ++r0) {
        for (int r1 = r0 + 1; r1 < 6; ++r1) {
            for (int r2 = r1 + 1; r2 < 6; ++r2) {
                for (int r3 = r2 + 1; r3 < 6; ++r3) {
                    std::array<int, 4> rows = {r0, r1, r2, r3};
                    std::array<int64_t, 35> coeff{};
                    coeff.fill(0);
                    std::array<int, 4> perm = {0, 1, 2, 3};
                    do {
                        int inv = 0;
                        for (size_t u = 0; u < 4; ++u)
                            for (size_t v = u + 1; v < 4; ++v)
                                if (perm[u] > perm[v]) ++inv;
                        int64_t sg = (inv % 2 == 1) ? -1 : 1;
                        std::map<tup3, int64_t> poly_d;
                        poly_d[{0, 0, 0}] = sg;
                        for (size_t step = 0; step < 4; ++step) {
                            std::map<tup3, int64_t> nxt;
                            size_t rr = static_cast<size_t>(rows[step]);
                            size_t cc = static_cast<size_t>(perm[step]);
                            for (size_t k = 0; k < 4; ++k) {
                                int64_t mv = pm[k][rr][cc];
                                if (mv != 0) {
                                    for (const auto& kv : poly_d) {
                                        tup3 tu = {kv.first[0] + eps[k][0], kv.first[1] + eps[k][1], kv.first[2] + eps[k][2]};
                                        nxt[tu] += kv.second * mv;
                                    }
                                }
                            }
                            poly_d = std::move(nxt);
                        }
                        for (const auto& kv : poly_d) coeff[mon_idx[kv.first]] += kv.second;
                    } while (std::next_permutation(perm.begin(), perm.end()));
                    r_minors.push_back(coeff);
                }
            }
        }
    }
    (void)sel;

    auto poly_trim = [](std::vector<int64_t>& f) {
        while (!f.empty() && f.back() == 0) f.pop_back();
    };
    auto poly_sub = [&](const std::vector<int64_t>& f, const std::vector<int64_t>& g, int64_t p) {
        std::vector<int64_t> h(std::max(f.size(), g.size()), 0);
        for (size_t i = 0; i < f.size(); ++i) h[i] = f[i];
        for (size_t i = 0; i < g.size(); ++i) h[i] = mod_pos(h[i] - g[i], p);
        poly_trim(h);
        return h;
    };
    auto poly_mul = [&](const std::vector<int64_t>& f, const std::vector<int64_t>& g, int64_t p) {
        if (f.empty() || g.empty()) return std::vector<int64_t>{};
        std::vector<int64_t> h(f.size() + g.size() - 1, 0);
        for (size_t i = 0; i < f.size(); ++i)
            for (size_t j = 0; j < g.size(); ++j)
                h[i + j] = (h[i + j] + f[i] * g[j]) % p;
        poly_trim(h);
        return h;
    };
    auto poly_rem = [&](std::vector<int64_t> h, const std::vector<int64_t>& g, int64_t p) {
        int64_t inv_lc = mod_pow(g.back(), p - 2, p);
        while (h.size() >= g.size()) {
            size_t sh = h.size() - g.size();
            int64_t lead = (h.back() * inv_lc) % p;
            for (size_t j = 0; j < g.size(); ++j) {
                h[sh + j] = mod_pos(h[sh + j] - lead * g[j], p);
            }
            poly_trim(h);
        }
        return h;
    };
    auto poly_gcd = [&](std::vector<int64_t> f, std::vector<int64_t> g, int64_t p) {
        while (!g.empty()) {
            auto r = poly_rem(f, g, p);
            f = std::move(g);
            g = std::move(r);
        }
        return f;
    };
    auto poly_pth = [&](const std::vector<int64_t>& u, const std::vector<int64_t>& f, int64_t p) {
        int64_t n = p;
        std::vector<int64_t> a = u, b = {1};
        while (n > 0) {
            if (n & 1) b = poly_rem(poly_mul(b, a, p), f, p);
            a = poly_rem(poly_mul(a, a, p), f, p);
            n >>= 1;
        }
        return b;
    };

    struct PrimeSpec { int64_t p; int64_t det; std::array<int, 20> degs; };
    const std::array<PrimeSpec, 3> specs = {{
        {41, 40, {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20}},
        {131, 23, {1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,18,3,1,3}},
        {139, 9, {1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,20,1}},
    }};

    for (const auto& sp : specs) {
        int64_t p = sp.p;
        std::array<std::array<int64_t, 35>, 15> bm{};
        for (size_t i = 0; i < 15; ++i)
            for (size_t j = 0; j < 35; ++j)
                bm[i][j] = mod_pos(r_minors[i][j], p);
        int64_t det_h = 1;
        for (size_t i = 0; i < 15; ++i) {
            size_t piv = 15;
            for (size_t j = i; j < 15; ++j) {
                if (bm[j][20 + i] != 0) { piv = j; break; }
            }
            if (piv == 15) return false;
            if (piv != i) {
                std::swap(bm[i], bm[piv]);
                det_h = mod_pos(-det_h, p);
            }
            int64_t cv = bm[i][20 + i];
            det_h = (det_h * cv) % p;
            int64_t inv_c = mod_pow(cv, p - 2, p);
            for (size_t c = 0; c < 35; ++c) bm[i][c] = (bm[i][c] * inv_c) % p;
            for (size_t j = 0; j < 15; ++j) {
                if (j != i && bm[j][20 + i] != 0) {
                    int64_t cj = bm[j][20 + i];
                    for (size_t c = 0; c < 35; ++c) bm[j][c] = mod_pos(bm[j][c] - cj * bm[i][c], p);
                }
            }
        }
        if (det_h != sp.det) return false;

        std::array<std::array<int64_t, 20>, 20> t_mult{};
        for (auto& row : t_mult) row.fill(0);
        for (size_t j = 0; j < 20; ++j) {
            tup3 u_next = {mons[j][0] + 1, mons[j][1], mons[j][2]};
            size_t k_idx = mon_idx[u_next];
            if (k_idx < 20) {
                t_mult[k_idx][j] = 1;
            } else {
                for (size_t i = 0; i < 20; ++i) t_mult[i][j] = mod_pos(-bm[k_idx - 20][i], p);
            }
        }

        std::array<std::array<int64_t, 20>, 20> power{};
        for (size_t i = 0; i < 20; ++i) {
            power[i].fill(0);
            power[i][i] = 1;
        }
        std::vector<int64_t> c_char = {1}, tr_list = {0};
        for (int k_step = 1; k_step <= 20; ++k_step) {
            std::array<std::array<int64_t, 20>, 20> nxt{};
            for (size_t i = 0; i < 20; ++i) {
                nxt[i].fill(0);
                for (size_t j = 0; j < 20; ++j) {
                    int64_t s = 0;
                    for (size_t l = 0; l < 20; ++l) s = (s + power[i][l] * t_mult[l][j]) % p;
                    nxt[i][j] = s;
                }
            }
            power = nxt;
            int64_t tr_v = 0;
            for (size_t i = 0; i < 20; ++i) tr_v = (tr_v + power[i][i]) % p;
            tr_list.push_back(tr_v);
            int64_t sum_c = 0;
            for (int i = 0; i < k_step; ++i) {
                sum_c = (sum_c + c_char[static_cast<size_t>(i)] * tr_list[static_cast<size_t>(k_step - i)]) % p;
            }
            c_char.push_back(mod_pos(-mod_pow(k_step, p - 2, p) * sum_c, p));
        }

        std::vector<int64_t> f_low(c_char.rbegin(), c_char.rend());
        std::vector<int64_t> z_pol = {0, 1}, u_pol = {0, 1};
        for (size_t k = 0; k < 20; ++k) {
            u_pol = poly_pth(u_pol, f_low, p);
            auto g = poly_gcd(f_low, poly_sub(u_pol, z_pol, p), p);
            int deg = static_cast<int>(g.size()) - 1;
            if (deg != sp.degs[k]) return false;
        }
    }

    // 3. Build Psi_1, Psi_2, Z_tilde, and Theta_17 on M_17
    std::array<std::pair<size_t, size_t>, 10> sym_p{};
    size_t sp_i = 0;
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = i; j < 4; ++j)
            sym_p[sp_i++] = {i, j};

    std::array<std::pair<size_t, size_t>, 6> asym_p{};
    size_t ap_i = 0;
    for (size_t i = 0; i < 4; ++i)
        for (size_t j = i + 1; j < 4; ++j)
            asym_p[ap_i++] = {i, j};

    std::array<std::array<int64_t, 6>, 6> k_mat{};
    for (auto& r : k_mat) r.fill(0);
    for (size_t p_idx = 0; p_idx < 6; ++p_idx) {
        auto [i, j] = asym_p[p_idx];
        std::vector<size_t> comp;
        for (size_t x = 0; x < 4; ++x) if (x != i && x != j) comp.push_back(x);
        std::array<size_t, 4> perm4 = {i, j, comp[0], comp[1]};
        int inv = 0;
        for (size_t u = 0; u < 4; ++u)
            for (size_t v = u + 1; v < 4; ++v)
                if (perm4[u] > perm4[v]) ++inv;
        for (size_t q_idx = 0; q_idx < 6; ++q_idx) {
            if (asym_p[q_idx] == std::make_pair(comp[0], comp[1])) {
                k_mat[q_idx][p_idx] = (inv % 2 == 1) ? -1 : 1;
            }
        }
    }

    std::vector<std::array<std::array<int64_t, 10>, 6>> s_kraus;
    for (size_t r = 0; r < 6; ++r) {
        for (size_t s = 0; s < 6; ++s) {
            std::array<std::array<int64_t, 10>, 16> qu{};
            for (size_t a = 0; a < 4; ++a) {
                for (size_t b = 0; b < 4; ++b) {
                    size_t row16 = a * 4 + b;
                    for (size_t col10 = 0; col10 < 10; ++col10) {
                        auto [i, j] = sym_p[col10];
                        if (i == j) {
                            qu[row16][col10] = pm[i][r][a] * pm[i][s][b];
                        } else {
                            qu[row16][col10] = pm[i][r][a] * pm[j][s][b] + pm[j][r][a] * pm[i][s][b];
                        }
                    }
                }
            }
            std::array<std::array<int64_t, 10>, 6> srs{};
            for (size_t p6 = 0; p6 < 6; ++p6) {
                auto [kc, lc] = asym_p[p6];
                for (size_t col10 = 0; col10 < 10; ++col10) {
                    srs[p6][col10] = qu[kc * 4 + lc][col10] - qu[lc * 4 + kc][col10];
                }
            }
            s_kraus.push_back(srs);
        }
    }

    IntMat j_s(60, std::vector<int64_t>(60, 0));
    for (const auto& srs : s_kraus) {
        std::array<int64_t, 60> v{};
        for (size_t i = 0; i < 10; ++i)
            for (size_t k = 0; k < 6; ++k)
                v[i * 6 + k] = srs[k][i];
        for (size_t u1 = 0; u1 < 60; ++u1) {
            if (v[u1] != 0) {
                for (size_t u2 = 0; u2 < 60; ++u2) j_s[u1][u2] += v[u1] * v[u2];
            }
        }
    }

    IntMat j_psi1(60, std::vector<int64_t>(60, 0));
    for (size_t i = 0; i < 10; ++i)
        for (size_t k = 0; k < 6; ++k)
            for (size_t j = 0; j < 10; ++j)
                for (size_t l = 0; l < 6; ++l)
                    j_psi1[i * 6 + k][j * 6 + l] = j_s[j * 6 + k][i * 6 + l];

    IntMat j_psi2(60, std::vector<int64_t>(60, 0));
    for (size_t k = 0; k < 6; ++k) {
        for (size_t l = 0; l < 6; ++l) {
            for (size_t a = 0; a < 6; ++a) {
                if (k_mat[l][a] == 0) continue;
                for (size_t b = 0; b < 6; ++b) {
                    if (k_mat[k][b] == 0) continue;
                    int64_t sgn = k_mat[l][a] * k_mat[k][b];
                    for (const auto& srs : s_kraus) {
                        for (size_t p = 0; p < 10; ++p) {
                            if (srs[a][p] == 0) continue;
                            int64_t sp = sgn * srs[a][p];
                            for (size_t q = 0; q < 10; ++q) {
                                j_psi2[k * 10 + p][l * 10 + q] += sp * srs[b][q];
                            }
                        }
                    }
                }
            }
        }
    }

    IntMat z_tilde(100, std::vector<int64_t>(100, 0));
    for (size_t i = 0; i < 10; ++i) {
        for (size_t j = 0; j < 10; ++j) {
            for (size_t k = 0; k < 6; ++k) {
                for (size_t l = 0; l < 6; ++l) {
                    int64_t v1 = j_psi1[i * 6 + k][j * 6 + l];
                    if (v1 == 0) continue;
                    for (size_t p = 0; p < 10; ++p) {
                        for (size_t q = 0; q < 10; ++q) {
                            z_tilde[i * 10 + p][j * 10 + q] += v1 * j_psi2[k * 10 + p][l * 10 + q];
                        }
                    }
                }
            }
        }
    }
    int64_t tr_z = 0;
    for (size_t u = 0; u < 100; ++u) tr_z += z_tilde[u][u];
    if (z_tilde[0][0] != 40310784LL || tr_z != 1381419987480LL) return false;

    IntMat a1_mat(10, std::vector<int64_t>(10, 0));
    for (size_t i = 0; i < 10; ++i)
        for (size_t j = 0; j < 10; ++j)
            for (size_t k = 0; k < 6; ++k)
                a1_mat[i][j] += j_psi1[i * 6 + k][j * 6 + k];

    IntMat a2_mat(6, std::vector<int64_t>(6, 0));
    for (size_t k = 0; k < 6; ++k)
        for (size_t l = 0; l < 6; ++l)
            for (size_t p = 0; p < 10; ++p)
                a2_mat[k][l] += j_psi2[k * 10 + p][l * 10 + p];
    if (a2_tamper != 0) a2_mat[0][0] += a2_tamper;

    RatMat a2_rat(6, std::vector<BigRat>(6));
    for (size_t k = 0; k < 6; ++k)
        for (size_t l = 0; l < 6; ++l)
            a2_rat[k][l] = BigRat(a2_mat[k][l]);
    auto [ok_a2, rk_a2] = exact_ldlt_psd(a2_rat, true);
    if (!ok_a2 || rk_a2 != 6) return false;

    RatMat a1_tilde_rat(10, std::vector<BigRat>(10, BigRat(0)));
    for (size_t i = 0; i < 10; ++i) {
        for (size_t j = 0; j < 10; ++j) {
            BigInt acc(0);
            for (size_t k = 0; k < 6; ++k) {
                for (size_t l = 0; l < 6; ++l) {
                    if (a2_mat[l][k] != 0 && j_psi1[i * 6 + k][j * 6 + l] != 0) {
                        acc = acc + BigInt(a2_mat[l][k]) * BigInt(j_psi1[i * 6 + k][j * 6 + l]);
                    }
                }
            }
            a1_tilde_rat[i][j] = BigRat(acc, BigInt(1));
        }
    }
    auto [ok_a1t, rk_a1t] = exact_ldlt_psd(a1_tilde_rat, true);
    if (!ok_a1t || rk_a1t != 10) return false;

    int64_t tr_a1 = 0, tr_a2 = 0;
    for (size_t i = 0; i < 10; ++i) tr_a1 += a1_mat[i][i];
    for (size_t k = 0; k < 6; ++k) tr_a2 += a2_mat[k][k];

    BigRat c1_ch(1, 1 + tr_a1), c2_ch(1, 1 + tr_a2);
    RatMat f1_mat(10, std::vector<BigRat>(10, BigRat(0)));
    for (size_t i = 0; i < 10; ++i)
        for (size_t j = 0; j < 10; ++j)
            f1_mat[i][j] = ((i == j) ? BigRat(1) : BigRat(0)) - c1_ch * BigRat(a1_mat[i][j]);
    f1_mat[0][0] += f1_tamper;

    RatMat f2_mat(6, std::vector<BigRat>(6, BigRat(0)));
    for (size_t k = 0; k < 6; ++k)
        for (size_t l = 0; l < 6; ++l)
            f2_mat[k][l] = ((k == l) ? BigRat(1) : BigRat(0)) - c2_ch * BigRat(a2_mat[k][l]);

    RatMat j_theta(289, std::vector<BigRat>(289, BigRat(0)));
    for (size_t i = 0; i < 10; ++i)
        for (size_t j = 0; j < 10; ++j)
            for (size_t k = 0; k < 6; ++k)
                for (size_t l = 0; l < 6; ++l)
                    if (j_psi1[i * 6 + k][j * 6 + l] != 0)
                        j_theta[i * 17 + (10 + k)][j * 17 + (10 + l)] += c1_ch * BigRat(j_psi1[i * 6 + k][j * 6 + l]);

    for (size_t k = 0; k < 6; ++k)
        for (size_t l = 0; l < 6; ++l)
            for (size_t p = 0; p < 10; ++p)
                for (size_t q = 0; q < 10; ++q)
                    if (j_psi2[k * 10 + p][l * 10 + q] != 0)
                        j_theta[(10 + k) * 17 + p][(10 + l) * 17 + q] += c2_ch * BigRat(j_psi2[k * 10 + p][l * 10 + q]);

    for (size_t i = 0; i < 10; ++i)
        for (size_t j = 0; j < 10; ++j)
            j_theta[i * 17 + 16][j * 17 + 16] += f1_mat[j][i];
    for (size_t k = 0; k < 6; ++k)
        for (size_t l = 0; l < 6; ++l)
            j_theta[(10 + k) * 17 + 16][(10 + l) * 17 + 16] += f2_mat[l][k];
    j_theta[16 * 17 + 16][16 * 17 + 16] += BigRat(1);

    // Exact trace preservation Tr_B J(Theta_17) == I_17
    for (size_t alpha = 0; alpha < 17; ++alpha) {
        for (size_t beta = 0; beta < 17; ++beta) {
            BigRat tr_b(0);
            for (size_t out = 0; out < 17; ++out) tr_b += j_theta[alpha * 17 + out][beta * 17 + out];
            if (tr_b != ((alpha == beta) ? BigRat(1) : BigRat(0))) return false;
        }
    }

    RatMat j_theta_pt(289, std::vector<BigRat>(289, BigRat(0)));
    for (size_t a_in = 0; a_in < 17; ++a_in)
        for (size_t b_in = 0; b_in < 17; ++b_in)
            for (size_t a_out = 0; a_out < 17; ++a_out)
                for (size_t b_out = 0; b_out < 17; ++b_out)
                    j_theta_pt[a_in * 17 + a_out][b_in * 17 + b_out] = j_theta[a_in * 17 + b_out][b_in * 17 + a_out];

    std::vector<std::vector<size_t>> all_blks(5);
    for (size_t i = 0; i < 10; ++i)
        for (size_t k = 0; k < 6; ++k)
            all_blks[0].push_back(i * 17 + (10 + k));
    for (size_t k = 0; k < 6; ++k)
        for (size_t p = 0; p < 10; ++p)
            all_blks[1].push_back((10 + k) * 17 + p);
    for (size_t i = 0; i < 10; ++i) all_blks[2].push_back(i * 17 + 16);
    for (size_t k = 0; k < 6; ++k) all_blks[3].push_back((10 + k) * 17 + 16);
    all_blks[4].push_back(16 * 17 + 16);

    std::vector<std::vector<bool>> in_same_blk(289, std::vector<bool>(289, false));
    for (const auto& blk : all_blks)
        for (size_t u : blk)
            for (size_t v : blk)
                in_same_blk[u][v] = true;

    for (const RatMat* ptr : {&j_theta, &j_theta_pt}) {
        const RatMat& bm = *ptr;
        for (size_t u = 0; u < 289; ++u)
            for (size_t v = 0; v < 289; ++v)
                if (!in_same_blk[u][v] && !bm[u][v].is_zero()) return false;
        for (const auto& blk : all_blks) {
            size_t sz = blk.size();
            RatMat sub(sz, std::vector<BigRat>(sz));
            for (size_t i = 0; i < sz; ++i)
                for (size_t j = 0; j < sz; ++j)
                    sub[i][j] = bm[blk[i]][blk[j]];
            if (!exact_ldlt_psd(sub).first) return false;
        }
    }

    // Direct 10,000-entry composition check on (W_0^* x W_0^*) J(Theta_17 o Theta_17) (W_0 x W_0)
    BigRat scale_c = c1_ch * c2_ch;
    for (size_t i = 0; i < 10; ++i) {
        for (size_t j = 0; j < 10; ++j) {
            for (size_t p = 0; p < 10; ++p) {
                for (size_t q = 0; q < 10; ++q) {
                    BigRat val_sq(0);
                    for (size_t gam = 0; gam < 17; ++gam) {
                        for (size_t delt = 0; delt < 17; ++delt) {
                            const BigRat& v1 = j_theta[i * 17 + gam][j * 17 + delt];
                            if (!v1.is_zero() && !j_theta[gam * 17 + p][delt * 17 + q].is_zero()) {
                                val_sq += v1 * j_theta[gam * 17 + p][delt * 17 + q];
                            }
                        }
                    }
                    if (val_sq != scale_c * BigRat(z_tilde[i * 10 + p][j * 10 + q])) return false;
                }
            }
        }
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string cert_path = "exact_certificates_f2.json";
    if (argc >= 2) {
        cert_path = argv[1];
    } else {
        std::string prog(argv[0]);
        auto slash = prog.find_last_of('/');
        if (slash != std::string::npos) {
            cert_path = prog.substr(0, slash + 1) + "exact_certificates_f2.json";
        }
    }

    std::ifstream ifs(cert_path);
    if (!ifs) {
        std::cerr << "ERROR: cannot open " << cert_path << "\n";
        return 1;
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    JsonVal bundle = JsonParser(oss.str()).parse_val();

    std::cout << "==========================================================================\n";
    std::cout << "VERIFIER V2 (C++20 Pure BigInt/BigRat — Zero Inexact Types)\n";
    std::cout << "==========================================================================\n";

    auto perms = build_perms_s4();
    const std::vector<int64_t> faisal_m = {
        88, 77, 16, 24, 24, 16, 380, 40,
        -288, 128, -525, 760, -288, -525,
        884, -876, 612, -756, 128, 760,
        -876, 2060, -756, -172
    };

    // Suite 1: F2 Gate-0
    if (!verify_d8_s4_certificate(5, -3, 18, 37, 40, faisal_m, perms)) {
        std::cerr << "Suite 1 FAILED\n";
        return 1;
    }
    std::cout << "[PASS] Suite 1 (F2 Gate-0): Faisal d=8 Werner alpha=-3/23 certified (5 full U(8) blocks + 262,144 (3d) entries).\n";

    // Suite 2: F2 Sharp d=8 Witness
    const auto& sw = bundle.at("d8_sharp_witness");
    if (!(BigRat(-20, 151) < BigRat(-3, 23))) return 1;
    std::vector<int64_t> sw_m;
    for (const auto& x : sw.at("m_int").arr_v) sw_m.push_back(x.to_i32());
    if (!verify_d8_s4_certificate(
            sw.at("a1").to_i32(), sw.at("c1").to_i32(), sw.at("a2").to_i32(),
            sw.at("b2").to_i32(), sw.at("denom").to_i32(), sw_m, perms)) {
        std::cerr << "Suite 2 FAILED\n";
        return 1;
    }
    std::cout << "[PASS] Suite 2 (F2 Sharp d=8): rho_{20/151} (alpha=-20/151 < -3/23) certified across all 5 full U(8) blocks + 262,144 (3d) entries.\n";

    // Suite 3: F2 Continuous Rational SDP Dual Farkas Impossibility for D in {3,4,5,6,7}
    std::map<int, std::vector<const JsonVal*>> certs_by_d;
    for (const auto& item : bundle.at("farkas_d3_to_d7").arr_v) {
        certs_by_d[item.at("D").to_i32()].push_back(&item);
    }
    size_t total_ivs = 0;
    for (int d_val : {3, 4, 5, 6, 7}) {
        auto it = certs_by_d.find(d_val);
        if (it == certs_by_d.end() || it->second.empty()) return 1;
        auto& ivs = it->second;
        std::sort(ivs.begin(), ivs.end(), [](const JsonVal* a, const JsonVal* b) {
            return a->at("a_lo").to_rat_pair() < b->at("a_lo").to_rat_pair();
        });
        if (ivs.front()->at("a_lo").to_rat_pair() != BigRat(1)) return 1;
        if (ivs.back()->at("a_hi").to_rat_pair() != BigRat(d_val)) return 1;
        for (size_t i = 0; i + 1 < ivs.size(); ++i) {
            if (ivs[i]->at("a_hi").to_rat_pair() != ivs[i + 1]->at("a_lo").to_rat_pair()) return 1;
        }
        for (const JsonVal* cptr : ivs) {
            auto [ok_f, c_tot] = verify_single_farkas_interval(*cptr, perms);
            if (!ok_f || c_tot != cptr->at("c_exact").to_rat_pair()) {
                std::cerr << "Suite 3 FAILED at D=" << d_val << "\n";
                return 1;
            }
            ++total_ivs;
        }
    }
    std::cout << "[PASS] Suite 3 (F2 d<=7 Impossibility): All " << total_ivs
              << " continuous McCormick-SDP Farkas duals for D=3..7 certified (exact grad=0, c<0).\n";

    // Suite 4: T-09 d=17 Trace-Preserving PPT^2 Channel Theta_17
    const std::array<std::array<std::array<int64_t, 4>, 6>, 4> openai_m = {{
        {{{6,0,0,0}, {0,6,0,0}, {0,0,6,0}, {0,0,0,6}, {0,0,0,0}, {0,0,0,0}}},
        {{{-12,0,0,0}, {0,-6,0,0}, {0,0,6,0}, {0,0,0,12}, {-6,0,6,6}, {-6,-6,6,0}}},
        {{{0,6,-2,0}, {6,6,0,2}, {-2,0,10,0}, {0,2,0,24}, {0,0,0,6}, {0,-6,6,-6}}},
        {{{0,0,-4,-3}, {0,-2,-3,-4}, {-4,-3,11,6}, {-3,-4,6,25}, {6,6,0,0}, {0,-6,6,6}}},
    }};
    if (!verify_t09_d17_channel_and_s20(openai_m)) {
        std::cerr << "Suite 4 FAILED\n";
        return 1;
    }
    std::cout << "[PASS] Suite 4 (T-09 d=17 & d=16 Channels): Theta_17 CP/PPT/TP/corner, Theta_16 strict-PD gauge filters, & 3-prime S_20 Galois certified.\n";

    // Suite 5: Adversarial Tamper Suite
    auto bad_m1 = faisal_m;
    bad_m1[0] = 40;
    if (verify_d8_s4_certificate(5, -3, 18, 37, 40, bad_m1, perms)) return 1;

    auto bad_m2 = faisal_m;
    bad_m2[6] += 1;
    if (verify_d8_s4_certificate(5, -3, 18, 37, 40, bad_m2, perms)) return 1;

    auto bad_sw = sw_m;
    bad_sw[21] += 800;
    if (verify_d8_s4_certificate(
            sw.at("a1").to_i32(), sw.at("c1").to_i32(), sw.at("a2").to_i32(),
            sw.at("b2").to_i32(), sw.at("denom").to_i32(), bad_sw, perms)) return 1;

    if (verify_single_farkas_interval(*certs_by_d[7][0], perms, 1).first) return 1;
    if (verify_single_farkas_interval(*certs_by_d[7][0], perms, 2).first) return 1;

    if (verify_t09_d17_channel_and_s20(openai_m, BigRat(1, 4923191))) return 1;
    auto bad_pencil = openai_m;
    bad_pencil[1][0][0] += 1;
    if (verify_t09_d17_channel_and_s20(bad_pencil)) return 1;
    if (verify_t09_d17_channel_and_s20(openai_m, BigRat(0), -3000000LL)) return 1;

    std::cout << "[PASS] Suite 5 (Adversarial Tamper Checks): All 8 corrupted certificates strictly rejected.\n";
    auto t1 = std::chrono::steady_clock::now();
    auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    std::cout << "ALL SUITES PASSED IN " << ms << " ms (0 inexact operations).\n";
    return 0;
}
