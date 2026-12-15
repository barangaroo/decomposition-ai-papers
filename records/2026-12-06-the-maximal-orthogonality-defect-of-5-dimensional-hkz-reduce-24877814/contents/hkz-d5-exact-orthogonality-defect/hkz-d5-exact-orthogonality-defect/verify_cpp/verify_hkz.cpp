// Clean-Room Exact HKZ Orthogonality Defect Verifier (C++20, Zero Floats, Zero External Libraries)
//
// Mathematical basis (squared orthogonality defect convention):
//   Given Gram-Schmidt parameters r_m = ||b_m^*||^2 > 0 (0 <= m < n) and
//   mu_{i,m} (0 <= m < i < n, with mu_{i,i} = 1, mu_{i,m} = 0 for m > i):
//
//   1. Clear denominators: r_m = R_m / D_r, mu_{i,m} = U_{i,m} / D_mu (D_r, D_mu > 0, R_m > 0).
//   2. Size reduction: |2 * U_{i,m}| <= D_mu for all 0 <= m < i < n.
//   3. Projected SVP for each k = 0 .. n-2 (and trivially k = n-1):
//        Q_k(x) = sum_{m=k}^{n-1} r_m * (x_m + sum_{i=m+1}^{n-1} mu_{i,m} * x_i)^2 >= r_k
//      for all nonzero integer tuples x = (x_k, ..., x_{n-1}).
//      In exact cleared-denominator integers:
//        I_k(x) = sum_{m=k}^{n-1} R_m * (D_mu * x_m + sum_{i=m+1}^{n-1} U_{i,m} * x_i)^2 >= R_k * D_mu^2 = T_k.
//      Exhaustive exact branch-and-prune over I_k(x) <= T_k with BigInt::isqrt bounds
//      conservatively padded by +/-1 and independently certified at every node by convexity assertions.
//   4. Squared orthogonality defect cross-checked three ways:
//        (a) Cleared-denominator integer Gram matrix G_int[a][b] = sum_{m=0}^{min(a,b)} R_m U_{a,m} U_{b,m}
//            with exact fraction-free Bareiss integer determinant (plus Sylvester positivity check);
//        (b) Cleared-denominator triangular product prod_i N_i / (D_mu^(2n) * prod_i R_i);
//        (c) Direct BigRat triangular formula prod_{i=1}^{n-1} (1 + (1/r_i) sum_{j=0}^{i-1} mu_{i,j}^2 r_j).
//
// Compile:
//   clang++ -std=c++20 -O3 -Wall -Wextra -Werror verify_hkz.cpp -o verify_hkz

#include <algorithm>
#include <bit>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace hkz_exact {

[[noreturn]] void fatal_invariant(const std::string& msg) {
    std::cerr << "[FATAL INTERNAL INVARIANT FAILURE] " << msg << "\n";
    std::exit(2);
}

// ============================================================================
// Arbitrary-Precision Exact Signed Integer (Base 2^32, Zero Floats)
// ============================================================================
class BigInt {
public:
    static constexpr uint64_t BASE = 1ULL << 32;
    static constexpr uint32_t MASK = 0xFFFFFFFFU;

private:
    bool neg_ = false;
    std::vector<uint32_t> limbs_; // little-endian base 2^32; 0 has empty limbs_ and neg_ = false

    void trim() {
        while (!limbs_.empty() && limbs_.back() == 0) {
            limbs_.pop_back();
        }
        if (limbs_.empty()) {
            neg_ = false;
        }
    }

    static int cmp_abs_vecs(const std::vector<uint32_t>& a, const std::vector<uint32_t>& b) {
        if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
        for (size_t i = a.size(); i-- > 0;) {
            if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
        }
        return 0;
    }

    static std::vector<uint32_t> add_abs_vecs(const std::vector<uint32_t>& a,
                                              const std::vector<uint32_t>& b) {
        const size_t n = std::max(a.size(), b.size());
        std::vector<uint32_t> res;
        res.reserve(n + 1);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry;
            if (i < a.size()) sum += a[i];
            if (i < b.size()) sum += b[i];
            res.push_back(static_cast<uint32_t>(sum & MASK));
            carry = sum >> 32;
        }
        if (carry != 0) res.push_back(static_cast<uint32_t>(carry));
        return res;
    }

    // Requires a >= b
    static std::vector<uint32_t> sub_abs_vecs(const std::vector<uint32_t>& a,
                                              const std::vector<uint32_t>& b) {
        std::vector<uint32_t> res(a.size(), 0);
        uint64_t borrow = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            uint64_t av = a[i];
            uint64_t bv = (i < b.size() ? static_cast<uint64_t>(b[i]) : 0ULL) + borrow;
            if (av >= bv) {
                res[i] = static_cast<uint32_t>(av - bv);
                borrow = 0;
            } else {
                res[i] = static_cast<uint32_t>((av + BASE) - bv);
                borrow = 1;
            }
        }
        if (borrow != 0) fatal_invariant("sub_abs_vecs underflow");
        while (!res.empty() && res.back() == 0) res.pop_back();
        return res;
    }

    static std::vector<uint32_t> mul_abs_vecs(const std::vector<uint32_t>& a,
                                              const std::vector<uint32_t>& b) {
        if (a.empty() || b.empty()) return {};
        std::vector<uint32_t> res(a.size() + b.size(), 0);
        for (size_t i = 0; i < a.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = a[i];
            for (size_t j = 0; j < b.size(); ++j) {
                uint64_t cur = ai * b[j] + res[i + j] + carry;
                res[i + j] = static_cast<uint32_t>(cur & MASK);
                carry = cur >> 32;
            }
            size_t k = i + b.size();
            while (carry != 0) {
                uint64_t cur = static_cast<uint64_t>(res[k]) + carry;
                res[k] = static_cast<uint32_t>(cur & MASK);
                carry = cur >> 32;
                ++k;
            }
        }
        while (!res.empty() && res.back() == 0) res.pop_back();
        return res;
    }

    static std::pair<std::vector<uint32_t>, uint32_t> divmod_abs_u32(
        const std::vector<uint32_t>& u, uint32_t d) {
        if (d == 0) fatal_invariant("divmod_abs_u32 division by zero");
        std::vector<uint32_t> q(u.size(), 0);
        uint64_t rem = 0;
        for (size_t i = u.size(); i-- > 0;) {
            uint64_t cur = (rem << 32) | u[i];
            q[i] = static_cast<uint32_t>(cur / d);
            rem = cur % d;
        }
        while (!q.empty() && q.back() == 0) q.pop_back();
        return {std::move(q), static_cast<uint32_t>(rem)};
    }

    // Knuth Algorithm D (TAOCP Vol. 2, 4.3.1) in base 2^32 with exact post-condition verification.
    static std::pair<std::vector<uint32_t>, std::vector<uint32_t>> divmod_abs_vecs(
        const std::vector<uint32_t>& u, const std::vector<uint32_t>& v) {
        if (v.empty()) fatal_invariant("BigInt division by zero");
        int cmp = cmp_abs_vecs(u, v);
        if (cmp < 0) return {{}, u};
        if (cmp == 0) return {{1U}, {}};
        if (v.size() == 1) {
            auto [q, r32] = divmod_abs_u32(u, v[0]);
            std::vector<uint32_t> r;
            if (r32 != 0) r.push_back(r32);
            return {std::move(q), std::move(r)};
        }

        const size_t n = v.size();
        const size_t m = u.size() - n;
        const unsigned int s = static_cast<unsigned int>(std::countl_zero(v[n - 1]));

        std::vector<uint32_t> vn(n, 0);
        std::vector<uint32_t> un(m + n + 1, 0);

        if (s == 0) {
            vn = v;
            for (size_t i = 0; i < u.size(); ++i) un[i] = u[i];
            un[m + n] = 0;
        } else {
            const unsigned int rs = 32U - s;
            for (size_t i = n; i-- > 1;) {
                vn[i] = (v[i] << s) | (v[i - 1] >> rs);
            }
            vn[0] = v[0] << s;

            un[m + n] = u[m + n - 1] >> rs;
            for (size_t i = m + n - 1; i > 0; --i) {
                un[i] = (u[i] << s) | (u[i - 1] >> rs);
            }
            un[0] = u[0] << s;
        }

        std::vector<uint32_t> q(m + 1, 0);

        for (size_t j = m + 1; j-- > 0;) {
            uint64_t num = (static_cast<uint64_t>(un[j + n]) << 32) | un[j + n - 1];
            uint64_t qhat = num / vn[n - 1];
            uint64_t rhat = num % vn[n - 1];

            while (qhat >= BASE ||
                   (qhat * vn[n - 2] > (rhat << 32) + static_cast<uint64_t>(un[j + n - 2]))) {
                --qhat;
                rhat += vn[n - 1];
                if (rhat >= BASE) break;
            }

            // Multiply and subtract qhat * vn from un[j .. j + n]
            uint64_t mul_carry = 0;
            uint64_t sub_borrow = 0;
            for (size_t i = 0; i < n; ++i) {
                uint64_t p = qhat * vn[i] + mul_carry;
                mul_carry = p >> 32;
                uint64_t prod_lo = p & MASK;
                uint64_t cur = un[j + i];
                uint64_t sub = prod_lo + sub_borrow;
                if (cur >= sub) {
                    un[j + i] = static_cast<uint32_t>(cur - sub);
                    sub_borrow = 0;
                } else {
                    un[j + i] = static_cast<uint32_t>((cur + BASE) - sub);
                    sub_borrow = 1;
                }
            }
            uint64_t top_sub = mul_carry + sub_borrow;
            bool underflow = static_cast<uint64_t>(un[j + n]) < top_sub;
            un[j + n] = static_cast<uint32_t>(static_cast<uint64_t>(un[j + n]) - top_sub);

            if (underflow) {
                --qhat;
                uint64_t c = 0;
                for (size_t i = 0; i < n; ++i) {
                    uint64_t sum = static_cast<uint64_t>(un[j + i]) + vn[i] + c;
                    un[j + i] = static_cast<uint32_t>(sum & MASK);
                    c = sum >> 32;
                }
                un[j + n] = static_cast<uint32_t>(static_cast<uint64_t>(un[j + n]) + c);
            }

            if (un[j + n] != 0) fatal_invariant("Knuth D residual top limb nonzero");
            q[j] = static_cast<uint32_t>(qhat);
        }

        // Unnormalize remainder
        std::vector<uint32_t> r(n, 0);
        if (s == 0) {
            for (size_t i = 0; i < n; ++i) r[i] = un[i];
        } else {
            const unsigned int ls = 32U - s;
            for (size_t i = 0; i + 1 < n; ++i) {
                r[i] = (un[i] >> s) | (un[i + 1] << ls);
            }
            r[n - 1] = un[n - 1] >> s;
        }

        while (!q.empty() && q.back() == 0) q.pop_back();
        while (!r.empty() && r.back() == 0) r.pop_back();

        // Exact algebraic post-condition check: r < v and q * v + r == u
        if (cmp_abs_vecs(r, v) >= 0) {
            fatal_invariant("Knuth D post-condition failed: r >= v");
        }
        std::vector<uint32_t> recon = add_abs_vecs(mul_abs_vecs(q, v), r);
        if (cmp_abs_vecs(recon, u) != 0) {
            fatal_invariant("Knuth D post-condition failed: q * v + r != u");
        }

        return {std::move(q), std::move(r)};
    }

public:
    BigInt() = default;

    BigInt(int64_t val) {
        if (val == 0) return;
        uint64_t mag = 0;
        if (val < 0) {
            neg_ = true;
            // Safe conversion even for INT64_MIN
            mag = static_cast<uint64_t>(-(val + 1)) + 1ULL;
        } else {
            mag = static_cast<uint64_t>(val);
        }
        while (mag > 0) {
            limbs_.push_back(static_cast<uint32_t>(mag & MASK));
            mag >>= 32;
        }
    }

    static BigInt from_u64(uint64_t mag) {
        BigInt x;
        while (mag > 0) {
            x.limbs_.push_back(static_cast<uint32_t>(mag & MASK));
            mag >>= 32;
        }
        return x;
    }

    static BigInt from_string(const std::string& s) {
        size_t pos = 0;
        while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
        size_t end = s.size();
        while (end > pos && std::isspace(static_cast<unsigned char>(s[end - 1]))) --end;
        if (pos >= end) throw std::runtime_error("BigInt::from_string: empty string");

        bool is_neg = false;
        if (s[pos] == '-') {
            is_neg = true;
            ++pos;
        } else if (s[pos] == '+') {
            ++pos;
        }
        if (pos >= end) throw std::runtime_error("BigInt::from_string: missing digits in '" + s + "'");

        BigInt res(0);
        constexpr uint32_t CHUNK_BASE = 1000000000U; // 10^9
        while (pos < end) {
            size_t chunk_len = std::min<size_t>(9, end - pos);
            uint32_t chunk_val = 0;
            uint32_t mult = 1;
            for (size_t k = 0; k < chunk_len; ++k) {
                char c = s[pos + k];
                if (c < '0' || c > '9') {
                    throw std::runtime_error("BigInt::from_string: invalid char in '" + s + "'");
                }
                chunk_val = chunk_val * 10U + static_cast<uint32_t>(c - '0');
                mult *= 10U;
            }
            uint32_t m = (chunk_len == 9) ? CHUNK_BASE : mult;
            res.mul_u32_inplace(m);
            res.add_u32_inplace(chunk_val);
            pos += chunk_len;
        }
        if (!res.is_zero()) res.neg_ = is_neg;
        return res;
    }

    void mul_u32_inplace(uint32_t m) {
        if (limbs_.empty() || m == 1) return;
        if (m == 0) {
            limbs_.clear();
            neg_ = false;
            return;
        }
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs_.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs_[i]) * m + carry;
            limbs_[i] = static_cast<uint32_t>(cur & MASK);
            carry = cur >> 32;
        }
        if (carry != 0) limbs_.push_back(static_cast<uint32_t>(carry));
    }

    void add_u32_inplace(uint32_t a) {
        if (a == 0) return;
        if (neg_) fatal_invariant("add_u32_inplace called on negative BigInt");
        uint64_t carry = a;
        for (size_t i = 0; i < limbs_.size() && carry != 0; ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs_[i]) + carry;
            limbs_[i] = static_cast<uint32_t>(cur & MASK);
            carry = cur >> 32;
        }
        if (carry != 0) limbs_.push_back(static_cast<uint32_t>(carry));
    }

    bool is_zero() const { return limbs_.empty(); }
    bool is_neg() const { return neg_; }
    bool is_pos() const { return !limbs_.empty() && !neg_; }

    size_t bit_length() const {
        if (limbs_.empty()) return 0;
        return (limbs_.size() - 1) * 32 + (32 - static_cast<size_t>(std::countl_zero(limbs_.back())));
    }

    BigInt abs() const {
        BigInt r = *this;
        r.neg_ = false;
        return r;
    }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.limbs_.empty()) r.neg_ = !r.neg_;
        return r;
    }

    static BigInt pow2(size_t bits) {
        BigInt r;
        size_t word = bits / 32;
        unsigned int bit = static_cast<unsigned int>(bits % 32);
        r.limbs_.assign(word + 1, 0);
        r.limbs_[word] = (1U << bit);
        return r;
    }

    void shr1_inplace() {
        if (limbs_.empty()) return;
        for (size_t i = 0; i + 1 < limbs_.size(); ++i) {
            limbs_[i] = (limbs_[i] >> 1) | (limbs_[i + 1] << 31);
        }
        limbs_.back() >>= 1;
        trim();
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.neg_ != b.neg_) return a.neg_ ? -1 : 1;
        int c = cmp_abs_vecs(a.limbs_, b.limbs_);
        return a.neg_ ? -c : c;
    }

    bool operator==(const BigInt& o) const { return neg_ == o.neg_ && limbs_ == o.limbs_; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    BigInt operator+(const BigInt& o) const {
        BigInt r;
        if (neg_ == o.neg_) {
            r.limbs_ = add_abs_vecs(limbs_, o.limbs_);
            r.neg_ = neg_;
        } else {
            int c = cmp_abs_vecs(limbs_, o.limbs_);
            if (c == 0) return BigInt(0);
            if (c > 0) {
                r.limbs_ = sub_abs_vecs(limbs_, o.limbs_);
                r.neg_ = neg_;
            } else {
                r.limbs_ = sub_abs_vecs(o.limbs_, limbs_);
                r.neg_ = o.neg_;
            }
        }
        r.trim();
        return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.limbs_ = mul_abs_vecs(limbs_, o.limbs_);
        r.neg_ = (neg_ != o.neg_);
        r.trim();
        return r;
    }

    BigInt& operator+=(const BigInt& o) {
        *this = *this + o;
        return *this;
    }
    BigInt& operator-=(const BigInt& o) {
        *this = *this - o;
        return *this;
    }
    BigInt& operator*=(const BigInt& o) {
        *this = *this * o;
        return *this;
    }

    static std::pair<BigInt, BigInt> divmod_trunc(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) fatal_invariant("BigInt::divmod_trunc division by zero");
        auto [qv, rv] = divmod_abs_vecs(a.limbs_, b.limbs_);
        BigInt q, r;
        q.limbs_ = std::move(qv);
        q.neg_ = (a.neg_ != b.neg_) && !q.limbs_.empty();
        r.limbs_ = std::move(rv);
        r.neg_ = a.neg_ && !r.limbs_.empty();
        q.trim();
        r.trim();
        return {std::move(q), std::move(r)};
    }

    BigInt operator/(const BigInt& o) const { return divmod_trunc(*this, o).first; }
    BigInt operator%(const BigInt& o) const { return divmod_trunc(*this, o).second; }

    // Exact floor division for b > 0: q * b <= a < (q + 1) * b
    static BigInt floor_div(const BigInt& a, const BigInt& b) {
        if (!b.is_pos()) fatal_invariant("floor_div requires positive divisor");
        auto [q, r] = divmod_trunc(a, b);
        if (r.is_neg()) {
            q -= BigInt(1);
        }
        if (!(q * b <= a && a < (q + BigInt(1)) * b)) {
            fatal_invariant("floor_div post-condition violated");
        }
        return q;
    }

    // Exact ceil division for b > 0: (q - 1) * b < a <= q * b
    static BigInt ceil_div(const BigInt& a, const BigInt& b) {
        if (!b.is_pos()) fatal_invariant("ceil_div requires positive divisor");
        auto [q, r] = divmod_trunc(a, b);
        if (r.is_pos()) {
            q += BigInt(1);
        }
        if (!((q - BigInt(1)) * b < a && a <= q * b)) {
            fatal_invariant("ceil_div post-condition violated");
        }
        return q;
    }

    // Exact integer square root for n >= 0: s^2 <= n < (s+1)^2
    static BigInt isqrt(const BigInt& n) {
        if (n.is_neg()) fatal_invariant("isqrt of negative BigInt");
        if (n.is_zero()) return BigInt(0);
        size_t bits = n.bit_length();
        BigInt x = pow2((bits + 1) / 2); // strictly > sqrt(n)
        while (true) {
            BigInt y = x + (n / x);
            y.shr1_inplace();
            if (y >= x) break;
            x = std::move(y);
        }
        BigInt x2 = x * x;
        BigInt xp1 = x + BigInt(1);
        if (!(x2 <= n && xp1 * xp1 > n)) {
            fatal_invariant("isqrt post-condition violated");
        }
        return x;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs();
        b = b.abs();
        while (!b.is_zero()) {
            BigInt r = a % b;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    static BigInt lcm(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return BigInt(0);
        BigInt g = gcd(a, b);
        return (a.abs() / g) * b.abs();
    }

    static BigInt pow_u32(BigInt base, uint32_t exp) {
        BigInt res(1);
        while (exp > 0) {
            if (exp & 1U) res *= base;
            exp >>= 1;
            if (exp > 0) base *= base;
        }
        return res;
    }

    std::string to_string() const {
        if (limbs_.empty()) return "0";
        std::vector<uint32_t> tmp = limbs_;
        std::vector<uint32_t> chunks;
        constexpr uint32_t CHUNK_BASE = 1000000000U;
        while (!tmp.empty()) {
            auto [q, rem] = divmod_abs_u32(tmp, CHUNK_BASE);
            chunks.push_back(rem);
            tmp = std::move(q);
        }
        std::ostringstream oss;
        if (neg_) oss << '-';
        oss << chunks.back();
        for (size_t i = chunks.size() - 1; i-- > 0;) {
            std::string part = std::to_string(chunks[i]);
            if (part.size() < 9) oss << std::string(9 - part.size(), '0');
            oss << part;
        }
        return oss.str();
    }
};

// ============================================================================
// Exact Reduced Rational Number (Zero Floats)
// ============================================================================
class BigRat {
    BigInt num_;
    BigInt den_;

    void normalize() {
        if (den_.is_zero()) fatal_invariant("BigRat zero denominator");
        if (den_.is_neg()) {
            num_ = -num_;
            den_ = -den_;
        }
        if (num_.is_zero()) {
            den_ = BigInt(1);
            return;
        }
        BigInt g = BigInt::gcd(num_, den_);
        if (g > BigInt(1)) {
            auto [nq, nr] = BigInt::divmod_trunc(num_, g);
            auto [dq, dr] = BigInt::divmod_trunc(den_, g);
            if (!nr.is_zero() || !dr.is_zero()) fatal_invariant("BigRat gcd reduction inexact");
            num_ = std::move(nq);
            den_ = std::move(dq);
        }
    }

public:
    BigRat() : num_(0), den_(1) {}
    BigRat(const BigInt& n) : num_(n), den_(1) {}
    BigRat(const BigInt& n, const BigInt& d) : num_(n), den_(d) { normalize(); }
    BigRat(int64_t n, int64_t d) : num_(n), den_(d) { normalize(); }

    const BigInt& num() const { return num_; }
    const BigInt& den() const { return den_; }

    bool is_zero() const { return num_.is_zero(); }
    bool is_pos() const { return num_.is_pos(); }
    bool is_neg() const { return num_.is_neg(); }

    bool operator==(const BigRat& o) const { return num_ == o.num_ && den_ == o.den_; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return num_ * o.den_ < o.num_ * den_; }
    bool operator<=(const BigRat& o) const { return num_ * o.den_ <= o.num_ * den_; }
    bool operator>(const BigRat& o) const { return o < *this; }
    bool operator>=(const BigRat& o) const { return o <= *this; }

    BigRat operator+(const BigRat& o) const {
        return BigRat(num_ * o.den_ + o.num_ * den_, den_ * o.den_);
    }
    BigRat operator-(const BigRat& o) const {
        return BigRat(num_ * o.den_ - o.num_ * den_, den_ * o.den_);
    }
    BigRat operator*(const BigRat& o) const {
        return BigRat(num_ * o.num_, den_ * o.den_);
    }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) fatal_invariant("BigRat division by zero");
        return BigRat(num_ * o.den_, den_ * o.num_);
    }

    std::string to_string() const { return num_.to_string() + "/" + den_.to_string(); }

    // Pure BigInt rounded decimal representation (zero floating-point operations!)
    std::string to_decimal(uint32_t digits = 18) const {
        BigInt scale = BigInt::pow_u32(BigInt(10), digits);
        BigInt scaled_num = num_.abs() * scale;
        auto [q, rem] = BigInt::divmod_trunc(scaled_num, den_);
        if (rem * BigInt(2) >= den_) {
            q += BigInt(1);
        }
        std::string s = q.to_string();
        if (digits == 0) {
            return (num_.is_neg() && !q.is_zero() ? "-" : "") + s;
        }
        if (s.size() <= digits) {
            s = std::string(digits + 1 - s.size(), '0') + s;
        }
        std::string out;
        if (num_.is_neg() && !q.is_zero()) out.push_back('-');
        out += s.substr(0, s.size() - digits);
        out.push_back('.');
        out += s.substr(s.size() - digits);
        return out;
    }
};

// ============================================================================
// Standalone Zero-Float JSON Parser (Numbers stored verbatim as strings)
// ============================================================================
struct JsonValue {
    enum class Type { Null, Bool, Number, String, Array, Object };
    Type type = Type::Null;
    bool bool_val = false;
    std::string str_val; // holds String or raw Number text
    std::vector<JsonValue> arr_val;
    std::map<std::string, JsonValue> obj_val;

    bool has_key(const std::string& k) const {
        return type == Type::Object && obj_val.find(k) != obj_val.end();
    }
    const JsonValue& at(const std::string& k) const {
        auto it = obj_val.find(k);
        if (type != Type::Object || it == obj_val.end()) {
            throw std::runtime_error("JSON missing key: " + k);
        }
        return it->second;
    }
};

class JsonParser {
    std::string src_;
    size_t pos_ = 0;

    void skip_ws() {
        while (pos_ < src_.size()) {
            char c = src_[pos_];
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                ++pos_;
            } else {
                break;
            }
        }
    }

    char peek() const {
        if (pos_ >= src_.size()) throw std::runtime_error("JSON unexpected EOF");
        return src_[pos_];
    }

    char get() {
        char c = peek();
        ++pos_;
        return c;
    }

    std::string parse_string_raw() {
        if (get() != '"') throw std::runtime_error("JSON expected '\"'");
        std::string out;
        while (true) {
            char c = get();
            if (c == '"') break;
            if (c == '\\') {
                char e = get();
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        // Consume 4 hex digits; preserve ASCII or placeholder for metadata strings
                        uint32_t cp = 0;
                        for (int k = 0; k < 4; ++k) {
                            char h = get();
                            cp <<= 4;
                            if (h >= '0' && h <= '9') cp |= static_cast<uint32_t>(h - '0');
                            else if (h >= 'a' && h <= 'f') cp |= static_cast<uint32_t>(h - 'a' + 10);
                            else if (h >= 'A' && h <= 'F') cp |= static_cast<uint32_t>(h - 'A' + 10);
                            else throw std::runtime_error("JSON invalid \\u escape");
                        }
                        if (cp < 0x80) {
                            out.push_back(static_cast<char>(cp));
                        } else if (cp < 0x800) {
                            out.push_back(static_cast<char>(0xC0 | (cp >> 6)));
                            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                        } else {
                            out.push_back(static_cast<char>(0xE0 | (cp >> 12)));
                            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
                            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                        }
                        break;
                    }
                    default:
                        throw std::runtime_error("JSON invalid escape sequence");
                }
            } else {
                out.push_back(c);
            }
        }
        return out;
    }

    JsonValue parse_number() {
        size_t start = pos_;
        if (pos_ < src_.size() && src_[pos_] == '-') ++pos_;
        if (pos_ >= src_.size() || !std::isdigit(static_cast<unsigned char>(src_[pos_]))) {
            throw std::runtime_error("JSON invalid number");
        }
        while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
        if (pos_ < src_.size() && src_[pos_] == '.') {
            ++pos_;
            if (pos_ >= src_.size() || !std::isdigit(static_cast<unsigned char>(src_[pos_]))) {
                throw std::runtime_error("JSON invalid fraction in number");
            }
            while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
        }
        if (pos_ < src_.size() && (src_[pos_] == 'e' || src_[pos_] == 'E')) {
            ++pos_;
            if (pos_ < src_.size() && (src_[pos_] == '+' || src_[pos_] == '-')) ++pos_;
            if (pos_ >= src_.size() || !std::isdigit(static_cast<unsigned char>(src_[pos_]))) {
                throw std::runtime_error("JSON invalid exponent in number");
            }
            while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
        }
        JsonValue v;
        v.type = JsonValue::Type::Number;
        v.str_val = src_.substr(start, pos_ - start);
        return v;
    }

    JsonValue parse_array() {
        if (get() != '[') throw std::runtime_error("JSON expected '['");
        JsonValue v;
        v.type = JsonValue::Type::Array;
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
            if (c != ',') throw std::runtime_error("JSON expected ',' or ']'");
        }
        return v;
    }

    JsonValue parse_object() {
        if (get() != '{') throw std::runtime_error("JSON expected '{'");
        JsonValue v;
        v.type = JsonValue::Type::Object;
        skip_ws();
        if (peek() == '}') {
            ++pos_;
            return v;
        }
        while (true) {
            skip_ws();
            std::string key = parse_string_raw();
            skip_ws();
            if (get() != ':') throw std::runtime_error("JSON expected ':'");
            skip_ws();
            v.obj_val.emplace(std::move(key), parse_value());
            skip_ws();
            char c = get();
            if (c == '}') break;
            if (c != ',') throw std::runtime_error("JSON expected ',' or '}'");
        }
        return v;
    }

    void expect_literal(const char* lit) {
        for (size_t i = 0; lit[i] != '\0'; ++i) {
            if (get() != lit[i]) throw std::runtime_error(std::string("JSON expected ") + lit);
        }
    }

public:
    explicit JsonParser(std::string src) : src_(std::move(src)) {}

    JsonValue parse_value() {
        skip_ws();
        char c = peek();
        if (c == '{') return parse_object();
        if (c == '[') return parse_array();
        if (c == '"') {
            JsonValue v;
            v.type = JsonValue::Type::String;
            v.str_val = parse_string_raw();
            return v;
        }
        if (c == 't') {
            expect_literal("true");
            JsonValue v;
            v.type = JsonValue::Type::Bool;
            v.bool_val = true;
            return v;
        }
        if (c == 'f') {
            expect_literal("false");
            JsonValue v;
            v.type = JsonValue::Type::Bool;
            v.bool_val = false;
            return v;
        }
        if (c == 'n') {
            expect_literal("null");
            return JsonValue{};
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            return parse_number();
        }
        throw std::runtime_error(std::string("JSON unexpected character: ") + c);
    }

    JsonValue parse_root() {
        JsonValue v = parse_value();
        skip_ws();
        if (pos_ != src_.size()) {
            throw std::runtime_error("JSON trailing characters after root value");
        }
        return v;
    }
};

// ============================================================================
// Witness Data Structures & Exact Verification Engine
// ============================================================================
struct Witness {
    std::string name;
    size_t dim = 0;
    std::optional<bool> expected_hkz;
    std::vector<BigRat> r;
    std::vector<std::vector<BigRat>> mu;
    std::optional<BigRat> claimed_delta;
};

struct LevelReport {
    size_t k = 0; // 0-indexed projection level (pi_{k+1} in 1-based math)
    uint64_t nodes_visited = 0;
    uint64_t leaves_checked = 0;
    uint64_t violations_count = 0;
    uint64_t tight_total = 0;
    uint64_t tight_nontrivial = 0;
    BigRat min_nonzero_ratio;
    std::vector<BigInt> worst_violation_vec;
    std::vector<std::vector<BigInt>> sample_nontrivial_tight; // canonical positive-lead representatives
};

struct VerificationReport {
    std::string name;
    size_t dim = 0;
    bool passed = false;
    std::vector<std::string> errors;

    BigInt D_r;
    BigInt D_mu;
    size_t active_mu_faces = 0;
    size_t total_mu_entries = 0;

    BigInt det_gram_bareiss;
    BigInt det_triangular;
    BigRat delta_gram;
    BigRat delta_tri;
    BigRat delta_direct;
    std::optional<BigRat> claimed_delta;

    std::vector<LevelReport> levels;
    uint64_t total_nodes = 0;
    uint64_t total_leaves = 0;
    uint64_t total_violations = 0;
    uint64_t total_tight_vectors = 0;
    uint64_t total_nontrivial_tight_pairs = 0;
    BigRat global_min_nonzero_ratio;
};

// Exact fraction-free Bareiss integer determinant for a symmetric positive-definite integer matrix.
// Also verifies Sylvester's criterion (every leading principal minor strictly positive) and
// asserts exact divisibility at every step.
BigInt bareiss_spd_determinant(std::vector<std::vector<BigInt>> A) {
    const size_t n = A.size();
    if (n == 0) return BigInt(1);

    BigInt prev_pivot(1);
    for (size_t k = 0; k < n; ++k) {
        if (!A[k][k].is_pos()) {
            throw std::runtime_error("Bareiss Sylvester check failed: leading principal minor #" +
                                     std::to_string(k + 1) + " is non-positive (" +
                                     A[k][k].to_string() + ")");
        }
        for (size_t i = k + 1; i < n; ++i) {
            for (size_t j = k + 1; j < n; ++j) {
                BigInt num = A[k][k] * A[i][j] - A[i][k] * A[k][j];
                auto [q, rem] = BigInt::divmod_trunc(num, prev_pivot);
                if (!rem.is_zero()) {
                    fatal_invariant("Bareiss exact divisibility violated at (k,i,j)");
                }
                A[i][j] = std::move(q);
            }
        }
        prev_pivot = A[k][k];
    }
    return A[n - 1][n - 1];
}

std::string format_vec(const std::vector<BigInt>& v) {
    std::ostringstream oss;
    oss << "(";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i > 0) oss << ", ";
        oss << v[i].to_string();
    }
    oss << ")";
    return oss.str();
}

bool is_canonical_positive_lead(const std::vector<BigInt>& v) {
    for (const auto& x : v) {
        if (!x.is_zero()) return x.is_pos();
    }
    return false;
}

VerificationReport verify_witness(const Witness& w) {
    VerificationReport rep;
    rep.name = w.name;
    rep.dim = w.dim;
    rep.claimed_delta = w.claimed_delta;
    rep.global_min_nonzero_ratio = BigRat(1, 1);

    const size_t n = w.dim;
    if (n == 0) {
        rep.errors.push_back("Dimension must be >= 1");
        return rep;
    }
    if (w.r.size() != n) {
        rep.errors.push_back("r length mismatch: expected " + std::to_string(n) + ", got " +
                             std::to_string(w.r.size()));
        return rep;
    }
    if (w.mu.size() != n) {
        rep.errors.push_back("mu row count mismatch");
        return rep;
    }
    for (size_t i = 0; i < n; ++i) {
        if (w.mu[i].size() != n) {
            rep.errors.push_back("mu column count mismatch at row " + std::to_string(i));
            return rep;
        }
    }

    // 1. Structural checks: r_m > 0, unit lower-triangular mu
    for (size_t m = 0; m < n; ++m) {
        if (!w.r[m].is_pos()) {
            rep.errors.push_back("Non-positive r[" + std::to_string(m) + "] = " + w.r[m].to_string());
        }
    }
    for (size_t i = 0; i < n; ++i) {
        if (w.mu[i][i] != BigRat(1, 1)) {
            rep.errors.push_back("Non-unit diagonal mu[" + std::to_string(i) + "][" +
                                 std::to_string(i) + "] = " + w.mu[i][i].to_string());
        }
        for (size_t j = i + 1; j < n; ++j) {
            if (!w.mu[i][j].is_zero()) {
                rep.errors.push_back("Non-zero upper-triangular mu[" + std::to_string(i) + "][" +
                                     std::to_string(j) + "] = " + w.mu[i][j].to_string());
            }
        }
    }
    if (!rep.errors.empty()) return rep;

    // 2. Clear denominators exactly: r_m = R_m / D_r, mu_{i,m} = U_{i,m} / D_mu
    BigInt D_r(1);
    for (size_t m = 0; m < n; ++m) {
        D_r = BigInt::lcm(D_r, w.r[m].den());
    }
    std::vector<BigInt> R(n);
    for (size_t m = 0; m < n; ++m) {
        auto [mult, rem] = BigInt::divmod_trunc(D_r, w.r[m].den());
        if (!rem.is_zero()) fatal_invariant("D_r not divisible by r[m].den");
        R[m] = w.r[m].num() * mult;
        if (!R[m].is_pos()) fatal_invariant("Cleared R[m] not strictly positive");
    }

    BigInt D_mu(1);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < i; ++j) {
            D_mu = BigInt::lcm(D_mu, w.mu[i][j].den());
        }
    }
    std::vector<std::vector<BigInt>> U(n, std::vector<BigInt>(n, BigInt(0)));
    for (size_t i = 0; i < n; ++i) {
        U[i][i] = D_mu;
        for (size_t j = 0; j < i; ++j) {
            auto [mult, rem] = BigInt::divmod_trunc(D_mu, w.mu[i][j].den());
            if (!rem.is_zero()) fatal_invariant("D_mu not divisible by mu[i][j].den");
            U[i][j] = w.mu[i][j].num() * mult;
        }
    }
    rep.D_r = D_r;
    rep.D_mu = D_mu;

    // 3. Exact size-reduction check: |2 * U_{i,j}| <= D_mu
    rep.total_mu_entries = (n * (n - 1)) / 2;
    rep.active_mu_faces = 0;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < i; ++j) {
            BigInt two_abs_U = U[i][j].abs() * BigInt(2);
            if (two_abs_U > D_mu) {
                rep.errors.push_back("Size-reduction violation at mu[" + std::to_string(i) + "][" +
                                     std::to_string(j) + "] = " + w.mu[i][j].to_string() +
                                     " (|2*U|=" + two_abs_U.to_string() + " > D_mu=" +
                                     D_mu.to_string() + ")");
            } else if (two_abs_U == D_mu) {
                ++rep.active_mu_faces;
            }
        }
    }

    // 4. Exact cleared-denominator integer Gram matrix & Bareiss determinant cross-check
    //    G_int[a][b] = D_r * D_mu^2 * <b_a, b_b> = sum_{m=0}^{min(a,b)} R_m * U_{a,m} * U_{b,m}
    std::vector<std::vector<BigInt>> G_int(n, std::vector<BigInt>(n, BigInt(0)));
    for (size_t a = 0; a < n; ++a) {
        for (size_t b = 0; b <= a; ++b) {
            BigInt acc(0);
            for (size_t m = 0; m <= b; ++m) {
                acc += R[m] * U[a][m] * U[b][m];
            }
            G_int[a][b] = acc;
            G_int[b][a] = acc;
        }
    }

    BigInt diag_prod(1);
    BigInt R_prod(1);
    for (size_t i = 0; i < n; ++i) {
        if (!G_int[i][i].is_pos()) {
            rep.errors.push_back("Non-positive Gram diagonal at index " + std::to_string(i));
            return rep;
        }
        diag_prod *= G_int[i][i];
        R_prod *= R[i];
    }

    BigInt D_mu_sq = D_mu * D_mu;
    BigInt D_mu_2n = BigInt::pow_u32(D_mu_sq, static_cast<uint32_t>(n));
    rep.det_triangular = D_mu_2n * R_prod;

    try {
        rep.det_gram_bareiss = bareiss_spd_determinant(G_int);
    } catch (const std::exception& ex) {
        rep.errors.push_back(std::string("Gram Bareiss determinant failed: ") + ex.what());
        return rep;
    }

    if (rep.det_gram_bareiss != rep.det_triangular) {
        fatal_invariant("Bareiss determinant mismatch vs D_mu^(2n) * prod(R_i)");
    }

    rep.delta_gram = BigRat(diag_prod, rep.det_gram_bareiss);
    rep.delta_tri = BigRat(diag_prod, rep.det_triangular);

    // Independent BigRat direct triangular formula:
    //   Delta = prod_{i=1}^{n-1} (1 + (1/r_i) * sum_{j=0}^{i-1} mu_{i,j}^2 * r_j)
    BigRat delta_dir(1, 1);
    for (size_t i = 1; i < n; ++i) {
        BigRat inner(0, 1);
        for (size_t j = 0; j < i; ++j) {
            inner = inner + (w.mu[i][j] * w.mu[i][j] * w.r[j]);
        }
        delta_dir = delta_dir * (BigRat(1, 1) + (inner / w.r[i]));
    }
    rep.delta_direct = delta_dir;

    if (rep.delta_gram != rep.delta_tri || rep.delta_gram != rep.delta_direct) {
        fatal_invariant("Three-way Delta cross-check mismatch!");
    }

    if (w.claimed_delta.has_value() && rep.delta_gram != *w.claimed_delta) {
        rep.errors.push_back("claimed_delta mismatch: computed " + rep.delta_gram.to_string() +
                             ", claimed " + w.claimed_delta->to_string());
    }

    // 5. Exhaustive exact cleared-denominator projected-SVP enumeration for pi_1 .. pi_{n-1}
    //    For each k = 0 .. n-2:
    //      I_k(x) = sum_{m=k}^{n-1} R_m * (D_mu * x_m + sum_{i=m+1}^{n-1} U_{i,m} * x_i)^2
    //      T_k    = R_k * D_mu^2
    //    Enumerate EVERY integer tuple x = (x_k, ..., x_{n-1}) with I_k(x) <= T_k.
    for (size_t k = 0; k + 1 < n; ++k) {
        LevelReport lr;
        lr.k = k;
        lr.min_nonzero_ratio = BigRat(1, 1);

        const BigInt T_k = R[k] * D_mu_sq;
        const size_t subdim = n - k;
        std::vector<BigInt> x(subdim, BigInt(0)); // x[idx] corresponds to coordinate (k + idx)
        std::vector<std::vector<BigInt>> all_tight_vecs;
        bool has_violation = false;
        BigInt min_violation_I = T_k;

        auto dfs = [&](auto&& self, size_t m, const BigInt& S_partial) -> void {
            ++lr.nodes_visited;
            const BigInt B_rem = T_k - S_partial;
            if (B_rem.is_neg()) fatal_invariant("DFS reached negative remaining budget");

            // Offset C_m = sum_{i=m+1}^{n-1} U_{i,m} * x_i
            BigInt C_m(0);
            for (size_t i = m + 1; i < n; ++i) {
                C_m += U[i][m] * x[i - k];
            }

            // Exact integer bound: R_m * (D_mu * x_m + C_m)^2 <= B_rem
            //   <=> |D_mu * x_m + C_m| <= isqrt(floor(B_rem / R_m)) = W
            BigInt Q_rem = B_rem / R[m];
            BigInt W = BigInt::isqrt(Q_rem);

            BigInt L_exact = BigInt::ceil_div(-W - C_m, D_mu);
            BigInt U_exact = BigInt::floor_div(W - C_m, D_mu);

            // Conservatively pad interval by +/- 1
            BigInt L = L_exact - BigInt(1);
            BigInt U_bound = U_exact + BigInt(1);

            // Independent exact convexity soundness assertions outside [L, U_bound]:
            // Because f(t) = R_m * (D_mu * t + C_m)^2 is convex and symmetric around -C_m / D_mu:
            //   - Z_lo = D_mu*(L-1) + C_m < 0 AND R_m * Z_lo^2 > B_rem proves all t <= L-1 exceed B_rem
            //   - Z_hi = D_mu*(U+1) + C_m > 0 AND R_m * Z_hi^2 > B_rem proves all t >= U+1 exceed B_rem
            BigInt Z_lo = D_mu * (L - BigInt(1)) + C_m;
            BigInt Z_hi = D_mu * (U_bound + BigInt(1)) + C_m;
            if (!(Z_lo.is_neg() && R[m] * Z_lo * Z_lo > B_rem)) {
                fatal_invariant("Lower interval soundness assertion failed at k=" +
                                std::to_string(k) + ", m=" + std::to_string(m));
            }
            if (!(Z_hi.is_pos() && R[m] * Z_hi * Z_hi > B_rem)) {
                fatal_invariant("Upper interval soundness assertion failed at k=" +
                                std::to_string(k) + ", m=" + std::to_string(m));
            }

            for (BigInt xm = L; xm <= U_bound; xm += BigInt(1)) {
                BigInt Z = D_mu * xm + C_m;
                BigInt term = R[m] * Z * Z;
                BigInt S_next = S_partial + term;
                if (S_next > T_k) continue; // exact integer prune

                x[m - k] = xm;
                if (m == k) {
                    ++lr.leaves_checked;
                    bool all_zero = true;
                    bool tail_zero = true;
                    for (size_t idx = 0; idx < subdim; ++idx) {
                        if (!x[idx].is_zero()) {
                            all_zero = false;
                            if (idx > 0) tail_zero = false;
                        }
                    }
                    if (all_zero) continue;

                    if (S_next < T_k) {
                        ++lr.violations_count;
                        if (!has_violation || S_next < min_violation_I) {
                            has_violation = true;
                            min_violation_I = S_next;
                            lr.worst_violation_vec = x;
                            lr.min_nonzero_ratio = BigRat(S_next, T_k);
                        }
                    } else {
                        // S_next == T_k: exact tight vector
                        ++lr.tight_total;
                        all_tight_vecs.push_back(x);
                        if (!tail_zero) {
                            ++lr.tight_nontrivial;
                            if (is_canonical_positive_lead(x) &&
                                lr.sample_nontrivial_tight.size() < 32) {
                                lr.sample_nontrivial_tight.push_back(x);
                            }
                        }
                    }
                } else {
                    self(self, m - 1, S_next);
                }
            }
            x[m - k] = BigInt(0);
        };

        dfs(dfs, n - 1, BigInt(0));

        // Sanity checks on enumeration completeness:
        // Trivial basis vectors +e_k and -e_k MUST have been found with S_next == T_k!
        if (lr.tight_total < 2 || (lr.tight_total % 2) != 0 || (lr.tight_nontrivial % 2) != 0) {
            fatal_invariant("Tight vector count failed trivial/antipodal parity check at k=" +
                            std::to_string(k));
        }
        // Verify antipodal closure of all tight vectors explicitly
        std::vector<BigInt> e0(subdim, BigInt(0));
        e0[0] = BigInt(1);
        bool saw_pos_e0 = false;
        bool saw_neg_e0 = false;
        for (const auto& tv : all_tight_vecs) {
            if (tv == e0) saw_pos_e0 = true;
            std::vector<BigInt> neg_tv(subdim);
            for (size_t idx = 0; idx < subdim; ++idx) neg_tv[idx] = -tv[idx];
            if (neg_tv == e0) saw_neg_e0 = true;
            if (std::find(all_tight_vecs.begin(), all_tight_vecs.end(), neg_tv) ==
                all_tight_vecs.end()) {
                fatal_invariant("Tight vector set not antipodally symmetric at k=" +
                                std::to_string(k));
            }
        }
        if (!saw_pos_e0 || !saw_neg_e0) {
            fatal_invariant("Trivial basis vectors +/-e_k missing from tight set at k=" +
                            std::to_string(k));
        }

        if (lr.violations_count > 0) {
            BigRat deficit = BigRat(1, 1) - lr.min_nonzero_ratio;
            rep.errors.push_back(
                "Projected-SVP violation at pi_" + std::to_string(k + 1) +
                ": count=" + std::to_string(lr.violations_count) +
                ", worst x=" + format_vec(lr.worst_violation_vec) +
                ", Q_k(x)/r_k=" + lr.min_nonzero_ratio.to_string() +
                " (approx " + lr.min_nonzero_ratio.to_decimal(15) +
                ", deficit=" + deficit.to_string() + ")");
            if (lr.min_nonzero_ratio < rep.global_min_nonzero_ratio) {
                rep.global_min_nonzero_ratio = lr.min_nonzero_ratio;
            }
        }

        rep.total_nodes += lr.nodes_visited;
        rep.total_leaves += lr.leaves_checked;
        rep.total_violations += lr.violations_count;
        rep.total_tight_vectors += lr.tight_total;
        rep.total_nontrivial_tight_pairs += lr.tight_nontrivial / 2;
        rep.levels.push_back(std::move(lr));
    }

    rep.passed = rep.errors.empty();
    return rep;
}

// ============================================================================
// JSON -> Witness Decoding
// ============================================================================
BigInt parse_json_bigint(const JsonValue& v, const std::string& ctx) {
    if (v.type == JsonValue::Type::Number || v.type == JsonValue::Type::String) {
        // Must be pure integer (no '.' or 'e'/'E')
        for (char c : v.str_val) {
            if (c == '.' || c == 'e' || c == 'E') {
                throw std::runtime_error("Non-integer rational component in " + ctx + ": " + v.str_val);
            }
        }
        return BigInt::from_string(v.str_val);
    }
    throw std::runtime_error("Expected JSON integer in " + ctx);
}

BigRat parse_json_rat(const JsonValue& v, const std::string& ctx) {
    if (v.type != JsonValue::Type::Array || v.arr_val.size() != 2) {
        throw std::runtime_error("Expected [num, den] pair in " + ctx);
    }
    BigInt num = parse_json_bigint(v.arr_val[0], ctx + "[0]");
    BigInt den = parse_json_bigint(v.arr_val[1], ctx + "[1]");
    if (!den.is_pos()) {
        throw std::runtime_error("Non-positive denominator in " + ctx + ": " + den.to_string());
    }
    return BigRat(num, den);
}

Witness parse_witness_object(const JsonValue& obj) {
    if (obj.type != JsonValue::Type::Object) {
        throw std::runtime_error("Witness entry must be a JSON object");
    }
    Witness w;
    if (obj.has_key("name") && obj.at("name").type == JsonValue::Type::String) {
        w.name = obj.at("name").str_val;
    } else {
        w.name = "unnamed";
    }

    const JsonValue& dim_v = obj.at("dim");
    BigInt dim_bi = parse_json_bigint(dim_v, w.name + ".dim");
    if (!dim_bi.is_pos() || dim_bi > BigInt(1000)) {
        throw std::runtime_error("Invalid dim in " + w.name + ": " + dim_bi.to_string());
    }
    w.dim = static_cast<size_t>(std::stoull(dim_bi.to_string()));

    if (obj.has_key("expected_hkz")) {
        const JsonValue& eh = obj.at("expected_hkz");
        if (eh.type != JsonValue::Type::Bool) {
            throw std::runtime_error("expected_hkz must be boolean in " + w.name);
        }
        w.expected_hkz = eh.bool_val;
    }

    const JsonValue& r_arr = obj.at("r");
    if (r_arr.type != JsonValue::Type::Array) {
        throw std::runtime_error("r must be an array in " + w.name);
    }
    w.r.reserve(r_arr.arr_val.size());
    for (size_t i = 0; i < r_arr.arr_val.size(); ++i) {
        w.r.push_back(parse_json_rat(r_arr.arr_val[i], w.name + ".r[" + std::to_string(i) + "]"));
    }

    const JsonValue& mu_arr = obj.at("mu");
    if (mu_arr.type != JsonValue::Type::Array) {
        throw std::runtime_error("mu must be a 2D array in " + w.name);
    }
    w.mu.resize(mu_arr.arr_val.size());
    for (size_t i = 0; i < mu_arr.arr_val.size(); ++i) {
        const JsonValue& row = mu_arr.arr_val[i];
        if (row.type != JsonValue::Type::Array) {
            throw std::runtime_error("mu[" + std::to_string(i) + "] must be an array in " + w.name);
        }
        w.mu[i].reserve(row.arr_val.size());
        for (size_t j = 0; j < row.arr_val.size(); ++j) {
            w.mu[i].push_back(parse_json_rat(
                row.arr_val[j], w.name + ".mu[" + std::to_string(i) + "][" + std::to_string(j) + "]"));
        }
    }

    if (obj.has_key("claimed_delta") && obj.at("claimed_delta").type != JsonValue::Type::Null) {
        w.claimed_delta = parse_json_rat(obj.at("claimed_delta"), w.name + ".claimed_delta");
    }

    return w;
}

std::vector<Witness> load_witnesses_from_file(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) {
        throw std::runtime_error("Failed to open JSON file: " + path);
    }
    std::ostringstream buffer;
    buffer << ifs.rdbuf();
    JsonParser parser(buffer.str());
    JsonValue root = parser.parse_root();

    std::vector<Witness> out;
    if (root.type == JsonValue::Type::Array) {
        for (const auto& item : root.arr_val) {
            out.push_back(parse_witness_object(item));
        }
    } else if (root.type == JsonValue::Type::Object) {
        if (root.has_key("witnesses")) {
            const JsonValue& arr = root.at("witnesses");
            if (arr.type != JsonValue::Type::Array) {
                throw std::runtime_error("Top-level 'witnesses' must be an array");
            }
            for (const auto& item : arr.arr_val) {
                out.push_back(parse_witness_object(item));
            }
        } else {
            out.push_back(parse_witness_object(root));
        }
    } else {
        throw std::runtime_error("Unsupported top-level JSON type");
    }
    return out;
}

// ============================================================================
// Built-in Clean-Room Positive & Tamper Controls
// ============================================================================
Witness make_identity_mu_witness(const std::string& name,
                                 const std::vector<BigRat>& r_vec,
                                 const std::vector<std::tuple<size_t, size_t, BigRat>>& lower_mu,
                                 std::optional<BigRat> claimed = std::nullopt,
                                 std::optional<bool> expected = std::nullopt) {
    Witness w;
    w.name = name;
    w.dim = r_vec.size();
    w.r = r_vec;
    w.mu.assign(w.dim, std::vector<BigRat>(w.dim, BigRat(0, 1)));
    for (size_t i = 0; i < w.dim; ++i) w.mu[i][i] = BigRat(1, 1);
    for (const auto& [i, j, val] : lower_mu) w.mu[i][j] = val;
    w.claimed_delta = claimed;
    w.expected_hkz = expected;
    return w;
}

std::vector<Witness> builtin_positive_controls() {
    std::vector<Witness> out;
    // D2 = 4/3 (A2)
    out.push_back(make_identity_mu_witness(
        "builtin_D2",
        {BigRat(1, 1), BigRat(3, 4)},
        {{1, 0, BigRat(-1, 2)}},
        BigRat(4, 3), true));

    // D3 = 25/12
    out.push_back(make_identity_mu_witness(
        "builtin_D3",
        {BigRat(1, 1), BigRat(1, 1), BigRat(3, 4)},
        {{1, 0, BigRat(-1, 2)}, {2, 0, BigRat(1, 2)}, {2, 1, BigRat(-1, 2)}},
        BigRat(25, 12), true));

    // Li's D4 = 4375/1024 (arXiv:2608.22943v2, Lemma 4.1)
    out.push_back(make_identity_mu_witness(
        "builtin_D4_li",
        {BigRat(20, 1), BigRat(16, 1), BigRat(16, 1), BigRat(12, 1)},
        {
            {1, 0, BigRat(-1, 2)},
            {2, 0, BigRat(1, 2)}, {2, 1, BigRat(-1, 2)},
            {3, 0, BigRat(-1, 2)}, {3, 1, BigRat(1, 2)}, {3, 2, BigRat(1, 2)}
        },
        BigRat(4375, 1024), true));

    // Classical D5* = 625/64 (b1=e1, b2=(1/2,...,1/2), b_{3,4,5}=b2-e_{2,3,4})
    out.push_back(make_identity_mu_witness(
        "builtin_D5_star",
        {BigRat(1, 1), BigRat(1, 1), BigRat(3, 4), BigRat(2, 3), BigRat(1, 2)},
        {
            {1, 0, BigRat(1, 2)},
            {2, 0, BigRat(1, 2)}, {2, 1, BigRat(1, 2)},
            {3, 0, BigRat(1, 2)}, {3, 1, BigRat(1, 2)}, {3, 2, BigRat(-1, 3)},
            {4, 0, BigRat(1, 2)}, {4, 1, BigRat(1, 2)}, {4, 2, BigRat(-1, 3)}, {4, 3, BigRat(-1, 2)}
        },
        BigRat(625, 64), true));

    return out;
}

std::vector<Witness> builtin_tamper_controls() {
    const BigRat eps(BigInt(1), BigInt::pow_u32(BigInt(10), 12)); // exact 10^-12
    std::vector<Witness> out;

    // Tamper 1: Li's D4 with r_4 decreased by 10^-12 (violates pi_3 SVP!)
    {
        auto w = builtin_positive_controls()[2];
        w.name = "builtin_tamper_D4_r4_minus_1e12";
        w.r[3] = w.r[3] - eps;
        w.claimed_delta = std::nullopt;
        w.expected_hkz = false;
        out.push_back(std::move(w));
    }

    // Tamper 2: D5* with r_3 decreased by 10^-12 (violates pi_2 SVP!)
    {
        auto w = builtin_positive_controls()[3];
        w.name = "builtin_tamper_D5star_r3_minus_1e12";
        w.r[2] = w.r[2] - eps;
        w.claimed_delta = std::nullopt;
        w.expected_hkz = false;
        out.push_back(std::move(w));
    }

    // Tamper 3: D5* with mu_{2,1} increased by 10^-12 (violates |mu| <= 1/2!)
    {
        auto w = builtin_positive_controls()[3];
        w.name = "builtin_tamper_D5star_mu21_plus_1e12";
        w.mu[1][0] = w.mu[1][0] + eps;
        w.claimed_delta = std::nullopt;
        w.expected_hkz = false;
        out.push_back(std::move(w));
    }

    return out;
}

// ============================================================================
// Self-Test for BigInt, BigRat, and Bareiss Determinant
// ============================================================================
void run_arithmetic_self_tests() {
    // Multi-limb multiplication, division, isqrt, gcd, lcm
    BigInt a = BigInt::from_string("1234567890123456789012345678901234567890123456789");
    BigInt b = BigInt::from_string("98765432109876543210987654321");
    auto [q, r] = BigInt::divmod_trunc(a, b);
    if (q * b + r != a || r.is_neg() || r >= b) fatal_invariant("self-test divmod failed");

    // Knuth D add-back edge-case stress (known high-borrow limb patterns)
    BigInt u_edge = BigInt::pow2(96) - BigInt(1);
    BigInt v_edge = BigInt::pow2(64) - BigInt(1);
    auto [qe, re] = BigInt::divmod_trunc(u_edge, v_edge);
    if (qe * v_edge + re != u_edge || re >= v_edge) fatal_invariant("self-test edge divmod failed");

    // Knuth D classic D6 trigger: u = (2^32 - 1)*2^64 + ..., v = 2^63 + 2^32 - 1
    BigInt u_d6 = (BigInt::from_u64(0x80000000ULL) * BigInt::pow2(64)) - BigInt(1);
    BigInt v_d6 = BigInt::pow2(63) + BigInt::pow2(32) - BigInt(1);
    auto [qd6, rd6] = BigInt::divmod_trunc(u_d6, v_d6);
    if (qd6 * v_d6 + rd6 != u_d6 || rd6 >= v_d6) fatal_invariant("self-test D6 divmod failed");

    // isqrt on perfect squares and neighbors
    for (int64_t t : {0LL, 1LL, 2LL, 3LL, 4LL, 15LL, 16LL, 17LL, 999999999LL}) {
        BigInt n(t);
        BigInt s = BigInt::isqrt(n);
        if (s * s > n || (s + BigInt(1)) * (s + BigInt(1)) <= n) {
            fatal_invariant("self-test small isqrt failed");
        }
    }
    BigInt big_s = BigInt::isqrt(a * a - BigInt(1));
    if (big_s != a - BigInt(1)) fatal_invariant("self-test big isqrt(-1) failed");
    if (BigInt::isqrt(a * a) != a) fatal_invariant("self-test big isqrt(0) failed");
    if (BigInt::isqrt(a * a + BigInt(1)) != a) fatal_invariant("self-test big isqrt(+1) failed");

    // Floor / ceil div with negative numerators
    for (int64_t num = -15; num <= 15; ++num) {
        for (int64_t den = 1; den <= 7; ++den) {
            BigInt fl = BigInt::floor_div(BigInt(num), BigInt(den));
            BigInt cl = BigInt::ceil_div(BigInt(num), BigInt(den));
            if (fl * BigInt(den) > BigInt(num) || (fl + BigInt(1)) * BigInt(den) <= BigInt(num)) {
                fatal_invariant("self-test floor_div failed");
            }
            if ((cl - BigInt(1)) * BigInt(den) >= BigInt(num) || cl * BigInt(den) < BigInt(num)) {
                fatal_invariant("self-test ceil_div failed");
            }
        }
    }

    // Bareiss determinant on Li's exact integer Gram matrix G_raw (arXiv:2608.22943v2 Lemma 4.1, det = 61440)
    std::vector<std::vector<BigInt>> G_li = {
        {20, -10, 10, -10},
        {-10, 21, -13, 13},
        {10, -13, 25, -1},
        {-10, 13, -1, 25}
    };
    if (bareiss_spd_determinant(G_li) != BigInt(61440)) {
        fatal_invariant("self-test Bareiss on Li D4 G_raw failed");
    }
}

// ============================================================================
// Reporting
// ============================================================================
void print_report(const VerificationReport& rep, std::ostream& os) {
    os << "========================================================================\n";
    os << "WITNESS: " << rep.name << " (dim=" << rep.dim << ")\n";
    os << "VERDICT: " << (rep.passed ? "PASS (EXACT HKZ VERIFIED)" : "FAIL (NOT HKZ / ASSERTION FAILED)") << "\n";
    os << "------------------------------------------------------------------------\n";
    if (!rep.D_r.is_zero()) {
        os << "Cleared denominators:\n";
        os << "  D_r  (" << rep.D_r.bit_length() << " bits) = " << rep.D_r.to_string() << "\n";
        os << "  D_mu (" << rep.D_mu.bit_length() << " bits) = " << rep.D_mu.to_string() << "\n";
        os << "Size-reduction boundary faces (|mu| == 1/2): "
           << rep.active_mu_faces << " / " << rep.total_mu_entries << "\n";
    }
    if (!rep.det_gram_bareiss.is_zero()) {
        os << "Orthogonality defect Delta(B) [squared convention]:\n";
        os << "  Exact reduced rational : " << rep.delta_gram.to_string() << "\n";
        os << "  Exact 18-digit decimal : " << rep.delta_gram.to_decimal(18) << "\n";
        os << "  Gram Bareiss det check : MATCH (" << rep.det_gram_bareiss.bit_length()
           << "-bit det_gram == det_tri)\n";
        os << "  3-way Delta cross-check: MATCH (delta_gram == delta_tri == delta_direct)\n";
        if (rep.claimed_delta.has_value()) {
            os << "  claimed_delta match    : "
               << (rep.delta_gram == *rep.claimed_delta ? "MATCH" : "MISMATCH") << "\n";
        }
        if (rep.dim == 5) {
            const BigRat d5_star(625, 64);
            const BigRat gamma5_5(8, 1);
            const BigRat li_prop34(105, 16);
            const BigRat porter_ub(78175, 5184);
            os << "  5D exact baseline checks:\n";
            os << "    vs Li Prop 3.4 (105/16 = 6.5625)   : "
               << (rep.delta_gram > li_prop34 ? "STRICTLY GREATER" : (rep.delta_gram == li_prop34 ? "EQUAL" : "LESS"))
               << " (diff = " << (rep.delta_gram - li_prop34).to_decimal(12) << ")\n";
            os << "    vs gamma_5^5 (8)                   : "
               << (rep.delta_gram > gamma5_5 ? "STRICTLY GREATER" : (rep.delta_gram == gamma5_5 ? "EQUAL" : "LESS"))
               << " (diff = " << (rep.delta_gram - gamma5_5).to_decimal(12) << ")\n";
            os << "    vs D_5^* (625/64 = 9.765625)       : "
               << (rep.delta_gram > d5_star ? "STRICTLY GREATER" : (rep.delta_gram == d5_star ? "EQUAL" : "LESS"))
               << " (diff = " << (rep.delta_gram - d5_star).to_decimal(12) << ")\n";
            os << "    vs Porter UB (78175/5184 ~ 15.080) : "
               << (rep.delta_gram < porter_ub ? "STRICTLY BELOW UB" : "ABOVE/EQUAL UB") << "\n";
        }
    }

    if (!rep.levels.empty()) {
        os << "Projected-SVP exhaustive integer enumeration (pi_1 .. pi_" << (rep.dim - 1) << "):\n";
        for (const auto& lr : rep.levels) {
            os << "  pi_" << (lr.k + 1)
               << ": nodes=" << lr.nodes_visited
               << ", leaves=" << lr.leaves_checked
               << ", violations=" << lr.violations_count
               << ", tight_nonzero=" << lr.tight_total
               << " (nontrivial_pairs=" << (lr.tight_nontrivial / 2) << ")"
               << ", min_ratio=" << lr.min_nonzero_ratio.to_string() << "\n";
            if (!lr.sample_nontrivial_tight.empty()) {
                os << "       nontrivial tight pairs (+/-): ";
                for (size_t i = 0; i < lr.sample_nontrivial_tight.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << format_vec(lr.sample_nontrivial_tight[i]);
                }
                if (lr.tight_nontrivial / 2 > lr.sample_nontrivial_tight.size()) {
                    os << ", ...";
                }
                os << "\n";
            }
            if (lr.violations_count > 0) {
                os << "       WORST VIOLATION x = " << format_vec(lr.worst_violation_vec)
                   << " (ratio " << lr.min_nonzero_ratio.to_decimal(15) << " < 1)\n";
            }
        }
        os << "  TOTAL: nodes=" << rep.total_nodes
           << ", leaves=" << rep.total_leaves
           << ", violations=" << rep.total_violations
           << ", tight_nonzero=" << rep.total_tight_vectors
           << ", nontrivial_tight_pairs=" << rep.total_nontrivial_tight_pairs
           << ", global_min_nonzero_ratio=" << rep.global_min_nonzero_ratio.to_string() << "\n";
    }

    if (!rep.errors.empty()) {
        os << "FAILURE REASONS (" << rep.errors.size() << "):\n";
        for (const auto& e : rep.errors) {
            os << "  - " << e << "\n";
        }
    }
    os << "========================================================================\n";
}

void print_usage(const char* prog) {
    std::cerr << "Usage:\n"
              << "  " << prog << " <witness.json> [--only <name>] [--check-expected]\n"
              << "  " << prog << " --builtin-positive [--only <name>]\n"
              << "  " << prog << " --builtin-tamper [--only <name>]\n"
              << "  " << prog << " --list <witness.json>\n"
              << "  " << prog << " --self-test\n"
              << "\n"
              << "Exit codes:\n"
              << "  Default strict mode: 0 iff ALL selected witnesses are valid HKZ bases; 1 otherwise.\n"
              << "  --check-expected:    0 iff every witness's HKZ validity matches expected_hkz; 1 otherwise.\n";
}

} // namespace hkz_exact

int main(int argc, char** argv) {
    using namespace hkz_exact;
    try {
        run_arithmetic_self_tests();

        if (argc < 2) {
            print_usage(argv[0]);
            return 2;
        }

        std::string mode_or_file = argv[1];
        std::optional<std::string> only_name;
        bool check_expected = false;

        if (mode_or_file == "--self-test") {
            std::cout << "BigInt / BigRat / Bareiss arithmetic self-tests: PASS\n";
            return 0;
        }

        if (mode_or_file == "--list") {
            if (argc < 3) {
                print_usage(argv[0]);
                return 2;
            }
            auto ws = load_witnesses_from_file(argv[2]);
            for (const auto& w : ws) {
                std::cout << w.name << "\tdim=" << w.dim;
                if (w.expected_hkz.has_value()) {
                    std::cout << "\texpected_hkz=" << (*w.expected_hkz ? "true" : "false");
                }
                std::cout << "\n";
            }
            return 0;
        }

        for (int i = 2; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--only" && i + 1 < argc) {
                only_name = argv[++i];
            } else if (arg == "--check-expected") {
                check_expected = true;
            } else {
                std::cerr << "Unknown argument: " << arg << "\n";
                print_usage(argv[0]);
                return 2;
            }
        }

        std::vector<Witness> witnesses;
        if (mode_or_file == "--builtin-positive") {
            witnesses = builtin_positive_controls();
        } else if (mode_or_file == "--builtin-tamper") {
            witnesses = builtin_tamper_controls();
        } else {
            witnesses = load_witnesses_from_file(mode_or_file);
        }

        if (only_name.has_value()) {
            std::vector<Witness> filtered;
            for (auto& w : witnesses) {
                if (w.name == *only_name) filtered.push_back(std::move(w));
            }
            if (filtered.empty()) {
                std::cerr << "No witness found with name '" << *only_name << "'\n";
                return 2;
            }
            witnesses = std::move(filtered);
        }

        if (witnesses.empty()) {
            std::cerr << "No witnesses loaded.\n";
            return 2;
        }

        bool all_ok = true;
        for (const auto& w : witnesses) {
            VerificationReport rep = verify_witness(w);
            print_report(rep, std::cout);

            if (check_expected) {
                if (!w.expected_hkz.has_value()) {
                    std::cerr << "[ERROR] --check-expected requires 'expected_hkz' on " << w.name << "\n";
                    all_ok = false;
                } else if (rep.passed != *w.expected_hkz) {
                    std::cerr << "[MISMATCH] " << w.name << ": expected_hkz="
                              << (*w.expected_hkz ? "true" : "false")
                              << " but verifier returned " << (rep.passed ? "PASS" : "FAIL") << "\n";
                    all_ok = false;
                }
            } else {
                if (!rep.passed) all_ok = false;
            }
        }

        return all_ok ? 0 : 1;
    } catch (const std::exception& ex) {
        std::cerr << "[ERROR] " << ex.what() << "\n";
        return 2;
    }
}
