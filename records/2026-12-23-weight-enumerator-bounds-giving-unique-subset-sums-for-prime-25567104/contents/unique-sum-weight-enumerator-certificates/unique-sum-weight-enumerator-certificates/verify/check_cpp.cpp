// Second, independently written exact verifier (C++17) for the four certificate files in ../certs.
// Build and run from verify/:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror check_cpp.cpp -o check_cpp && ./check_cpp ../certs
// No floating-point types are used: arbitrary-precision BigInt/BigRat and a strict JSON parser that
// rejects floating-point literals, duplicate keys and booleans in integer fields.
// It does not check the proofs on paper, the completeness of the cited [12,6,6]_5 classification,
// or the pairwise inequivalence of the stored codes.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

// ==================== Arbitrary-Precision Signed Integer ====================

struct BigInt {
    static constexpr uint32_t BASE = 1000000000U; // 10^9
    bool neg = false;
    std::vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t u = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            while (u > 0) {
                d.push_back(static_cast<uint32_t>(u % BASE));
                u /= BASE;
            }
        } else {
            uint64_t u = static_cast<uint64_t>(v);
            while (u > 0) {
                d.push_back(static_cast<uint32_t>(u % BASE));
                u /= BASE;
            }
        }
    }

    static BigInt from_string(const std::string& s) {
        if (s.empty()) throw std::runtime_error("Empty BigInt string");
        size_t pos = 0;
        bool is_neg = false;
        if (s[0] == '-') {
            is_neg = true;
            pos = 1;
            if (pos == s.size()) throw std::runtime_error("Bare '-' in BigInt");
        }
        for (size_t i = pos; i < s.size(); ++i) {
            if (s[i] < '0' || s[i] > '9') {
                throw std::runtime_error("Invalid char in BigInt string: " + s);
            }
        }
        BigInt r;
        r.neg = is_neg;
        for (size_t end = s.size(); end > pos;) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t chunk = 0;
            for (size_t i = start; i < end; ++i) {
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
        if (d.empty()) neg = false;
    }

    bool is_zero() const { return d.empty(); }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.neg != b.neg) return a.neg ? -1 : 1;
        int c = cmp_abs(a, b);
        return a.neg ? -c : c;
    }

    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(*this, o) != 0; }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg = !r.neg;
        return r;
    }

    BigInt abs() const {
        BigInt r = *this;
        r.neg = false;
        return r;
    }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry;
            if (i < a.d.size()) sum += a.d[i];
            if (i < b.d.size()) sum += b.d[i];
            r.d[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t cur = static_cast<int64_t>(a.d[i]) - borrow -
                          (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0);
            if (cur < 0) {
                cur += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.d[i] = static_cast<uint32_t>(cur);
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
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        } else {
            BigInt r = sub_abs(o, *this);
            r.neg = o.neg;
            r.trim();
            return r;
        }
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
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
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("Division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a.abs()};
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint64_t bv = b.d[0];
            BigInt q;
            q.d.resize(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0;) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / bv);
                rem = cur % bv;
            }
            q.trim();
            return {q, BigInt(static_cast<int64_t>(rem))};
        }
        // Knuth-style long division with binary search per base-10^9 digit
        BigInt q, cur;
        q.d.assign(a.d.size(), 0);
        BigInt b_abs = b.abs();
        for (size_t i = a.d.size(); i-- > 0;) {
            if (!cur.is_zero()) {
                cur.d.insert(cur.d.begin(), a.d[i]);
            } else if (a.d[i] != 0) {
                cur.d.push_back(a.d[i]);
            }
            if (cmp_abs(cur, b_abs) < 0) {
                q.d[i] = 0;
                continue;
            }
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = b_abs * BigInt(static_cast<int64_t>(mid));
                int cmp_p = cmp_abs(prod, cur);
                if (cmp_p <= 0) {
                    best = mid;
                    lo = mid + 1;
                } else {
                    hi = mid - 1;
                }
            }
            q.d[i] = best;
            cur = sub_abs(cur, b_abs * BigInt(static_cast<int64_t>(best)));
        }
        q.trim();
        cur.trim();
        return {q, cur};
    }

    BigInt operator/(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        q.neg = (neg != o.neg);
        q.trim();
        return q;
    }

    BigInt operator%(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        r.neg = neg;
        r.trim();
        return r;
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

    static BigInt pow_u(BigInt base, int exp) {
        if (exp < 0) throw std::runtime_error("Negative BigInt exponent");
        BigInt res(1);
        while (exp > 0) {
            if (exp & 1) res = res * base;
            base = base * base;
            exp >>= 1;
        }
        return res;
    }
};

struct BigRat {
    BigInt num;
    BigInt den; // always > 0, gcd(|num|, den) == 1

    BigRat() : num(0), den(1) {}
    BigRat(const BigInt& n) : num(n), den(1) {}
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) {
        if (den.is_zero()) throw std::runtime_error("Zero denominator in BigRat");
        if (den.neg) {
            num = -num;
            den = -den;
        }
        if (num.is_zero()) {
            den = BigInt(1);
        } else {
            BigInt g = BigInt::gcd(num, den);
            if (g != BigInt(1)) {
                num = num / g;
                den = den / g;
            }
        }
    }

    BigRat operator+(const BigRat& o) const {
        return BigRat(num * o.den + o.num * den, den * o.den);
    }
    BigRat operator-(const BigRat& o) const {
        return BigRat(num * o.den - o.num * den, den * o.den);
    }
    BigRat operator*(const BigRat& o) const {
        return BigRat(num * o.num, den * o.den);
    }
    BigRat operator/(const BigRat& o) const {
        if (o.num.is_zero()) throw std::runtime_error("BigRat divide by zero");
        return BigRat(num * o.den, den * o.num);
    }
    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return num * o.den < o.num * den; }
    bool operator<=(const BigRat& o) const { return num * o.den <= o.num * den; }
    bool operator>(const BigRat& o) const { return num * o.den > o.num * den; }
    bool operator>=(const BigRat& o) const { return num * o.den >= o.num * den; }
};

// ==================== Strict Integer-Only JSON Parser ====================

struct JVal {
    enum Type { JNULL, JBOOL, JINT, JSTR, JARR, JOBJ } type = JNULL;
    bool bval = false;
    int64_t ival = 0;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        if (type != JOBJ) throw std::runtime_error("Expected JSON object");
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing key: " + k);
        return it->second;
    }
    int64_t as_int() const {
        if (type != JINT) throw std::runtime_error("Expected JSON int");
        return ival;
    }
    bool as_bool() const {
        if (type != JBOOL) throw std::runtime_error("Expected JSON bool");
        return bval;
    }
    const std::string& as_str() const {
        if (type != JSTR) throw std::runtime_error("Expected JSON string");
        return sval;
    }
    const std::vector<JVal>& as_arr() const {
        if (type != JARR) throw std::runtime_error("Expected JSON array");
        return arr;
    }
    void assert_keys(const std::set<std::string>& expected) const {
        if (type != JOBJ) throw std::runtime_error("Expected JSON object");
        if (obj.size() != expected.size()) {
            throw std::runtime_error("JSON object key count mismatch");
        }
        for (const auto& k : expected) {
            if (obj.find(k) == obj.end()) {
                throw std::runtime_error("Missing expected JSON key: " + k);
            }
        }
    }
};

class JsonParser {
    const std::string& s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\n' || s[pos] == '\r' || s[pos] == '\t')) {
            ++pos;
        }
    }

    char peek() {
        skip_ws();
        if (pos >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        return s[pos];
    }

    std::string parse_string() {
        if (peek() != '"') throw std::runtime_error("Expected '\"'");
        ++pos;
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') {
                ++pos;
                if (pos >= s.size()) throw std::runtime_error("Bad escape");
                char c = s[pos++];
                if (c == '"' || c == '\\' || c == '/') out.push_back(c);
                else if (c == 'n') out.push_back('\n');
                else if (c == 't') out.push_back('\t');
                else if (c == 'r') out.push_back('\r');
                else throw std::runtime_error("Unsupported escape in JSON");
            } else {
                out.push_back(s[pos++]);
            }
        }
        if (pos >= s.size() || s[pos] != '"') throw std::runtime_error("Unterminated string");
        ++pos;
        return out;
    }

    JVal parse_number() {
        skip_ws();
        size_t start = pos;
        if (pos < s.size() && s[pos] == '-') ++pos;
        if (pos >= s.size() || s[pos] < '0' || s[pos] > '9') {
            throw std::runtime_error("Invalid number in JSON");
        }
        if (s[pos] == '0' && pos + 1 < s.size() && s[pos + 1] >= '0' && s[pos + 1] <= '9') {
            throw std::runtime_error("Leading zero in JSON number");
        }
        while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') ++pos;
        if (pos < s.size() && (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E')) {
            throw std::runtime_error("Floating-point literal rejected in JSON");
        }
        std::string tok = s.substr(start, pos - start);
        JVal v;
        v.type = JVal::JINT;
        // Strict overflow-checked int64 parse
        try {
            size_t idx = 0;
            long long parsed = std::stoll(tok, &idx, 10);
            if (idx != tok.size()) throw std::runtime_error("Trailing chars in int");
            v.ival = static_cast<int64_t>(parsed);
        } catch (...) {
            throw std::runtime_error("JSON integer overflow: " + tok);
        }
        return v;
    }

    JVal parse_value() {
        char c = peek();
        if (c == '"') {
            JVal v;
            v.type = JVal::JSTR;
            v.sval = parse_string();
            return v;
        }
        if (c == '[') {
            ++pos;
            JVal v;
            v.type = JVal::JARR;
            if (peek() == ']') {
                ++pos;
                return v;
            }
            while (true) {
                v.arr.push_back(parse_value());
                char nxt = peek();
                if (nxt == ',') {
                    ++pos;
                } else if (nxt == ']') {
                    ++pos;
                    break;
                } else {
                    throw std::runtime_error("Expected ',' or ']' in JSON array");
                }
            }
            return v;
        }
        if (c == '{') {
            ++pos;
            JVal v;
            v.type = JVal::JOBJ;
            if (peek() == '}') {
                ++pos;
                return v;
            }
            while (true) {
                std::string key = parse_string();
                if (peek() != ':') throw std::runtime_error("Expected ':' in JSON object");
                ++pos;
                if (v.obj.find(key) != v.obj.end()) {
                    throw std::runtime_error("Duplicate JSON key: " + key);
                }
                v.obj.emplace(std::move(key), parse_value());
                char nxt = peek();
                if (nxt == ',') {
                    ++pos;
                } else if (nxt == '}') {
                    ++pos;
                    break;
                } else {
                    throw std::runtime_error("Expected ',' or '}' in JSON object");
                }
            }
            return v;
        }
        if (c == 't' && s.compare(pos, 4, "true") == 0) {
            pos += 4;
            JVal v;
            v.type = JVal::JBOOL;
            v.bval = true;
            return v;
        }
        if (c == 'f' && s.compare(pos, 5, "false") == 0) {
            pos += 5;
            JVal v;
            v.type = JVal::JBOOL;
            v.bval = false;
            return v;
        }
        if (c == 'n' && s.compare(pos, 4, "null") == 0) {
            pos += 4;
            return JVal{};
        }
        return parse_number();
    }

public:
    explicit JsonParser(const std::string& str) : s(str) {}
    JVal parse_root() {
        JVal v = parse_value();
        skip_ws();
        if (pos != s.size()) {
            throw std::runtime_error("Trailing non-whitespace tokens in JSON");
        }
        return v;
    }
};

JVal load_json(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) throw std::runtime_error("Cannot open file: " + path);
    std::ostringstream oss;
    oss << ifs.rdbuf();
    std::string content = oss.str();
    JsonParser parser(content);
    return parser.parse_root();
}

void require(bool cond, const std::string& msg) {
    if (!cond) throw std::runtime_error("VERIFICATION FAILED: " + msg);
}

bool is_prime(int64_t n) {
    if (n < 2) return false;
    if (n == 2) return true;
    if (n % 2 == 0) return false;
    for (int64_t d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

BigRat parse_reduced_frac(const JVal& v) {
    const auto& arr = v.as_arr();
    require(arr.size() == 2, "Fraction must have 2 elements");
    BigInt num = BigInt::from_string(arr[0].as_str());
    BigInt den = BigInt::from_string(arr[1].as_str());
    require(den > BigInt(0), "Fraction denominator must be > 0");
    require(BigInt::gcd(num, den) == BigInt(1), "Fraction not in lowest terms");
    return BigRat(num, den);
}

// Precompute Pascal triangle up to maxN
struct BinomTable {
    std::vector<std::vector<BigInt>> C;
    explicit BinomTable(int maxN) : C(maxN + 1) {
        for (int n = 0; n <= maxN; ++n) {
            C[n].assign(n + 1, BigInt(1));
            for (int k = 1; k < n; ++k) {
                C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
            }
        }
    }
    BigInt get(int n, int k) const {
        if (k < 0 || k > n) return BigInt(0);
        return C[n][k];
    }
};

BigInt krawtchouk(int k, int x, int N, int q, const BinomTable& bt) {
    BigInt s(0);
    BigInt qm1(q - 1);
    for (int j = 0; j <= k; ++j) {
        if (j <= x && k - j <= N - x) {
            BigInt term = bt.get(x, j) * bt.get(N - x, k - j) * BigInt::pow_u(qm1, k - j);
            if (j & 1) s = s - term;
            else s = s + term;
        }
    }
    return s;
}

int mod_pow(int a, int e, int p) {
    int res = 1 % p;
    a = ((a % p) + p) % p;
    while (e > 0) {
        if (e & 1) res = (res * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return res;
}

int matrix_rank_mod_p(const std::vector<std::vector<int>>& mat, int p) {
    int rows = static_cast<int>(mat.size());
    int cols = static_cast<int>(mat[0].size());
    auto A = mat;
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (A[i][c] % p != 0) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        std::swap(A[r], A[piv]);
        int inv = mod_pow(A[r][c], p - 2, p);
        for (int j = 0; j < cols; ++j) A[r][j] = (A[r][j] * inv) % p;
        for (int i = 0; i < rows; ++i) {
            if (i != r && A[i][c] != 0) {
                int fac = A[i][c];
                for (int j = 0; j < cols; ++j) {
                    A[i][j] = (A[i][j] - fac * A[r][j]) % p;
                    if (A[i][j] < 0) A[i][j] += p;
                }
            }
        }
        ++r;
    }
    return r;
}

// ==================== Certificate 1: Delsarte Unique-Sum ====================

// True iff F*_{p,n,d} majorises (p-1)^{-w} on {d..2n} and U(p,n,d) < 2.
bool binomial_majorant_certifies(int p, int n, int d, const BinomTable& bt) {
    int N = 2 * n;
    if (!(N - p + 2 > d)) return false;
    BigInt denom = bt.get(N - d, p - 1);
    BigInt pm1(p - 1);
    BigInt lhs_const = denom * BigInt::pow_u(pm1, p - 2);
    BigInt pm1_Nmd = BigInt::pow_u(pm1, N - d);
    for (int w = d; w <= N; ++w) {
        if (bt.get(N - w, p - 1) * pm1_Nmd + lhs_const < denom * BigInt::pow_u(pm1, N - w)) return false;
    }
    BigInt p_bi(p);
    BigRat T1((BigInt::pow_u(p_bi, n - p + 1) - BigInt(1)) * bt.get(N, p - 1), denom * BigInt::pow_u(pm1, d));
    BigRat T2(BigInt::pow_u(p_bi, n) - BigInt(1), BigInt::pow_u(pm1, N - p + 2));
    return (BigRat(1) + T1 + T2) < BigRat(2);
}

void verify_delsarte_unique_sum(const std::string& cert_dir, const BinomTable& bt) {
    JVal data = load_json(cert_dir + "/delsarte_unique_sum_certs.json");
    data.assert_keys({
        "primes_covered",
        "binomial_lagrange_certs",
        "newton_degree_p_minus_1_certs",
        "full_delsarte_dual_certs",
    });

    const std::vector<int> expected_primes = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 79};
    const auto& p_arr = data.at("primes_covered").as_arr();
    require(p_arr.size() == expected_primes.size(), "primes_covered size mismatch");
    std::set<int> prime_set;
    for (size_t i = 0; i < expected_primes.size(); ++i) {
        int p = static_cast<int>(p_arr[i].as_int());
        require(p == expected_primes[i] && is_prime(p) && p >= 5, "primes_covered mismatch");
        require(2 * (p - 1) > p + 1, "Ball MDS obstruction arithmetic failed");
        prime_set.insert(p);
    }

    // 1. Binomial-Lagrange F* certs
    const auto& bl_arr = data.at("binomial_lagrange_certs").as_arr();
    require(bl_arr.size() == 89, "Expected 89 binomial_lagrange_certs");
    std::set<int> seen_p, seen_p1, seen_3half;
    std::set<std::pair<int, int>> seen_finite_base;
    std::set<std::tuple<std::string, int, int, int>> seen_bl;
    std::map<int, int> seen_max;
    for (const auto& rec : bl_arr) {
        rec.assert_keys({"tag", "p", "n", "d_perp", "d_primal", "upper_bound"});
        std::string tag = rec.at("tag").as_str();
        int p = static_cast<int>(rec.at("p").as_int());
        int n = static_cast<int>(rec.at("n").as_int());
        int dp = static_cast<int>(rec.at("d_perp").as_int());
        int d = static_cast<int>(rec.at("d_primal").as_int());
        require(seen_bl.insert({tag, p, n, d}).second, "Duplicate F* record");
        BigRat ub_claimed = parse_reduced_frac(rec.at("upper_bound"));

        require(prime_set.count(p) == 1 && dp == p && d >= 3 && d <= p && n >= p, "Invalid F* params");
        int N = 2 * n;
        require(N - p + 2 > d && N <= 320, "Invalid F* range");
        if (tag == "n_eq_p_d3") {
            require(n == p && d == 3, "Bad n_eq_p_d3 tag");
            seen_p.insert(p);
        } else if (tag == "n_eq_p_plus_1_d3") {
            require(n == p + 1 && d == 3 && p >= 11, "Bad n_eq_p_plus_1_d3 tag");
            seen_p1.insert(p);
        } else if (tag == "n_eq_floor_3p_div_2_dp") {
            require(n == (3 * p) / 2 && d == p, "Bad n_eq_floor_3p_div_2_dp tag");
            seen_3half.insert(p);
        } else if (tag == "finite_base_dp") {
            require((p == 5 || p == 7 || p == 11 || p == 13 || p == 17) && d == p && n >= p && n < (3 * p) / 2,
                    "Bad finite_base_dp tag");
            seen_finite_base.insert({p, n});
        } else if (tag == "max_n_closed_form_dp") {
            require(d == p && n > (3 * p) / 2, "Bad max_n_closed_form_dp tag");
            require(seen_max.emplace(p, n).second, "Two max_n records for one prime");
        } else {
            require(false, "Unknown F* tag: " + tag);
        }

        // Pointwise verification F*(w) >= (p-1)^{-w} for ALL w in [d, N]
        BigInt denom = bt.get(N - d, p - 1);
        BigInt pm1(p - 1);
        BigInt pm1_d = BigInt::pow_u(pm1, d);
        BigInt pm1_tail = BigInt::pow_u(pm1, N - p + 2);
        // Check: C(N-w, p-1) / (denom * (p-1)^d) + 1 / (p-1)^{N-p+2} >= 1 / (p-1)^w
        // Multiply through by denom * (p-1)^N (always positive!):
        //   C(N-w, p-1) * (p-1)^{N-d} + denom * (p-1)^{p-2} >= denom * (p-1)^{N-w}
        BigInt lhs_const = denom * BigInt::pow_u(pm1, p - 2);
        BigInt pm1_Nmd = BigInt::pow_u(pm1, N - d);
        for (int w = d; w <= N; ++w) {
            BigInt lhs = bt.get(N - w, p - 1) * pm1_Nmd + lhs_const;
            BigInt rhs = denom * BigInt::pow_u(pm1, N - w);
            require(lhs >= rhs, "F* pointwise majorization failed");
        }

        BigInt p_bi(p);
        BigRat T1((BigInt::pow_u(p_bi, n - p + 1) - BigInt(1)) * bt.get(N, p - 1), denom * pm1_d);
        BigRat T2(BigInt::pow_u(p_bi, n) - BigInt(1), pm1_tail);
        BigRat U = BigRat(1) + T1 + T2;
        require(U == ub_claimed, "F* upper_bound mismatch");
        require(U < BigRat(2), "F* upper_bound >= 2");
    }
    require(seen_p == prime_set, "Missing n=p d=3 prime");
    require(seen_3half == prime_set, "Missing floor(3p/2) d=p prime");
    for (int p : prime_set) {
        if (p >= 11) require(seen_p1.count(p) == 1, "Missing n=p+1 d=3 prime");
    }
    std::set<std::pair<int, int>> expected_fb;
    for (int p : {5, 7, 11, 13, 17}) {
        for (int n = p; n < (3 * p) / 2; ++n) expected_fb.insert({p, n});
    }
    require(seen_finite_base == expected_fb, "Missing finite_base_dp pair");

    // n_max(p): largest n with every n' in [p, n] certified at d = p; n_max(p)+1 is not certified.
    for (int p : prime_set) {
        int n = p;
        while (binomial_majorant_certifies(p, n, p, bt)) ++n;
        int nmax = n - 1;
        require(nmax >= (3 * p) / 2, "Regime (c) range fails");
        if (nmax > (3 * p) / 2) {
            require(seen_max.count(p) == 1 && seen_max.at(p) == nmax, "max_n record is not maximal");
        } else {
            require(seen_max.count(p) == 0, "Unexpected max_n record");
        }
        std::cout << "n_max(" << p << ") = " << nmax << "\n";
    }

    // 2. Newton degree-(p-1) certs
    const auto& newt_arr = data.at("newton_degree_p_minus_1_certs").as_arr();
    require(newt_arr.size() == 2, "Expected 2 Newton certs");
    std::set<std::tuple<int, int, int, int>> seen_newton;
    for (const auto& rec : newt_arr) {
        rec.assert_keys({"p", "n", "d_perp", "d_primal", "nodes", "newton_coeffs", "upper_bound"});
        int p = static_cast<int>(rec.at("p").as_int());
        int n = static_cast<int>(rec.at("n").as_int());
        int dp = static_cast<int>(rec.at("d_perp").as_int());
        int d = static_cast<int>(rec.at("d_primal").as_int());
        seen_newton.insert({p, n, dp, d});
        int N = 2 * n;
        require(is_prime(p) && dp == p && d >= 3, "Invalid Newton params");
        const auto& n_arr = rec.at("nodes").as_arr();
        require(static_cast<int>(n_arr.size()) == p, "Newton nodes count != p");
        std::vector<int> nodes(p);
        for (int i = 0; i < p; ++i) nodes[i] = static_cast<int>(n_arr[i].as_int());
        require(nodes[0] == d && nodes.back() <= N, "Newton nodes range invalid");
        for (int i = 0; i + 1 < p; ++i) require(nodes[i] < nodes[i + 1], "Newton nodes not strictly increasing");

        std::vector<BigRat> dd(p);
        BigInt pm1(p - 1);
        for (int i = 0; i < p; ++i) dd[i] = BigRat(BigInt(1), BigInt::pow_u(pm1, nodes[i]));
        std::vector<BigRat> coeffs;
        coeffs.push_back(dd[0]);
        for (int k = 1; k < p; ++k) {
            for (int i = p - 1; i >= k; --i) {
                dd[i] = (dd[i] - dd[i - 1]) / BigRat(nodes[i] - nodes[i - k]);
            }
            coeffs.push_back(dd[k]);
        }
        const auto& c_arr = rec.at("newton_coeffs").as_arr();
        require(static_cast<int>(c_arr.size()) == p, "Newton coeffs size mismatch");
        for (int i = 0; i < p; ++i) {
            require(coeffs[i] == parse_reduced_frac(c_arr[i]), "Newton coeff mismatch");
        }
        auto eval_F = [&](int x) -> BigRat {
            BigRat val = coeffs.back();
            for (int k = p - 2; k >= 0; --k) {
                val = val * BigRat(x - nodes[k]) + coeffs[k];
            }
            return val;
        };
        for (int w = d; w <= N; ++w) {
            require(eval_F(w) >= BigRat(BigInt(1), BigInt::pow_u(pm1, w)), "Newton pointwise failed");
        }
        BigRat sum_exp(0);
        for (int x = 0; x <= N; ++x) {
            BigRat wt(bt.get(N, x) * BigInt::pow_u(pm1, x));
            sum_exp = sum_exp + wt * eval_F(x);
        }
        BigRat U = BigRat(1) + sum_exp / BigRat(BigInt::pow_u(BigInt(p), n)) - eval_F(0);
        require(U == parse_reduced_frac(rec.at("upper_bound")), "Newton upper_bound mismatch");
        require(U < BigRat(2), "Newton upper_bound >= 2");
    }
    require(seen_newton == std::set<std::tuple<int, int, int, int>>({{5, 6, 5, 3}, {7, 8, 7, 3}}),
            "Newton cert set mismatch");

    // 3. Full Delsarte-Krawtchouk dual certs
    const auto& dual_arr = data.at("full_delsarte_dual_certs").as_arr();
    require(dual_arr.size() == 7, "Expected 7 full Delsarte dual certs");
    std::set<std::tuple<int, int, int, int>> seen_dual;
    for (const auto& rec : dual_arr) {
        rec.assert_keys({
            "p", "n", "d_perp", "d_primal", "active_w", "active_k",
            "common_denominator", "lambda_numerators", "upper_bound",
        });
        int p = static_cast<int>(rec.at("p").as_int());
        int n = static_cast<int>(rec.at("n").as_int());
        int dp = static_cast<int>(rec.at("d_perp").as_int());
        int d = static_cast<int>(rec.at("d_primal").as_int());
        seen_dual.insert({p, n, dp, d});
        int N = 2 * n;
        require(is_prime(p) && dp == p && d >= 3 && d <= p && n >= p, "Invalid dual params");
        BigInt D = BigInt::from_string(rec.at("common_denominator").as_str());
        require(D > BigInt(0), "Non-positive dual common_denominator");
        const auto& u_arr = rec.at("lambda_numerators").as_arr();
        require(static_cast<int>(u_arr.size()) == N + 1, "lambda_numerators size mismatch");
        std::vector<BigInt> u_nums(N + 1);
        for (int w = 0; w <= N; ++w) u_nums[w] = BigInt::from_string(u_arr[w].as_str());

        std::set<int> act_w, act_k;
        const auto& aw_arr = rec.at("active_w").as_arr();
        const auto& ak_arr = rec.at("active_k").as_arr();
        require(aw_arr.size() == ak_arr.size(), "active_w/active_k size mismatch");
        int prev_w = -1, prev_k = -1;
        for (const auto& x : aw_arr) {
            int w = static_cast<int>(x.as_int());
            require(w > prev_w && w <= N, "active_w not strictly increasing");
            prev_w = w;
            act_w.insert(w);
        }
        require(act_w.count(0) == 1, "active_w must include 0");
        for (const auto& x : ak_arr) {
            int k = static_cast<int>(x.as_int());
            require(k > prev_k && k >= dp && k <= N, "active_k invalid");
            prev_k = k;
            act_k.insert(k);
        }
        for (int w = 0; w <= N; ++w) {
            if (!act_w.count(w)) require(u_nums[w].is_zero(), "Nonzero lambda outside active_w");
        }
        for (int w = d; w <= N; ++w) {
            require(u_nums[w] <= BigInt(0), "Dual sign violation lam[w] > 0");
        }

        // Dual feasibility: sum_w (u_w / D) K_w(k) >= (4/p)^n * ((p-2)/(2(p-1)))^k
        // Cross-multiply by D * p^n * (2*(p-1))^k (all positive!)
        BigInt pn = BigInt::pow_u(BigInt(p), n);
        BigInt four_n = BigInt::pow_u(BigInt(4), n);
        BigInt pm2(p - 2);
        BigInt two_pm1(2 * (p - 1));
        for (int k = dp; k <= N; ++k) {
            BigInt sum_num(0);
            for (int w : act_w) {
                sum_num = sum_num + u_nums[w] * krawtchouk(w, k, N, p, bt);
            }
            BigInt lhs = sum_num * pn * BigInt::pow_u(two_pm1, k);
            BigInt rhs = D * four_n * BigInt::pow_u(pm2, k);
            require(lhs >= rhs, "Dual Krawtchouk inequality violated");
            if (act_k.count(k)) require(lhs == rhs, "Active Krawtchouk equality violated");
        }

        BigInt G0_num(0);
        BigInt pm1(p - 1);
        for (int w : act_w) {
            G0_num = G0_num + u_nums[w] * bt.get(N, w) * BigInt::pow_u(pm1, w);
        }
        BigRat ub = BigRat(four_n, pn) + BigRat(pn * u_nums[0] - G0_num, D);
        require(ub == parse_reduced_frac(rec.at("upper_bound")), "Dual upper_bound mismatch");
        require(ub < BigRat(2), "Dual upper_bound >= 2");
    }
    require(seen_dual == std::set<std::tuple<int, int, int, int>>({
        {5, 5, 5, 3}, {5, 6, 5, 3}, {5, 7, 5, 4}, {5, 8, 5, 5},
        {7, 7, 7, 3}, {7, 8, 7, 3}, {7, 12, 7, 7},
    }), "Full Delsarte dual set mismatch");

    std::cout << "delsarte_unique_sum_certs.json: 89 binomial-majorant bounds, 2 Newton majorants and 7 dual certificates checked.\n";
}

// ==================== Certificate 2: [12, 6, 6]_5 Census ====================

void verify_f5_12_6_6_census(const std::string& cert_dir, const BinomTable& bt) {
    JVal data = load_json(cert_dir + "/f5_12_6_6_unique_sum_census.json");
    data.assert_keys({"q", "n", "k", "d_target", "num_classes", "min_W_C_perp", "max_W_C_perp", "classes"});
    require(data.at("q").as_int() == 5 && data.at("n").as_int() == 12 &&
            data.at("k").as_int() == 6 && data.at("d_target").as_int() == 6,
            "Bad [12,6,6]_5 header");
    const auto& classes = data.at("classes").as_arr();
    require(data.at("num_classes").as_int() == 31 && classes.size() == 31, "Expected 31 classes");

    const int p = 5, n_len = 12, k_dim = 6;
    const int total_cw = 15625; // 5^6
    bool have_mm = false;
    BigRat min_W, max_W;
    std::set<std::vector<std::vector<int>>> seen_G;

    for (size_t idx = 0; idx < classes.size(); ++idx) {
        const auto& rec = classes[idx];
        rec.assert_keys({"class_index", "G", "d_min_C", "d_min_C_perp", "A", "B", "W_C_at_1_4", "W_C_perp_at_1_4"});
        require(rec.at("class_index").as_int() == static_cast<int64_t>(idx + 1), "Bad class_index");
        const auto& G_arr = rec.at("G").as_arr();
        require(static_cast<int>(G_arr.size()) == k_dim, "Bad G row count");
        std::vector<std::vector<int>> G(k_dim, std::vector<int>(n_len));
        for (int r = 0; r < k_dim; ++r) {
            const auto& row = G_arr[r].as_arr();
            require(static_cast<int>(row.size()) == n_len, "Bad G col count");
            for (int c = 0; c < n_len; ++c) {
                int64_t val = row[c].as_int();
                require(val >= 0 && val < p, "G entry out of range");
                G[r][c] = static_cast<int>(val);
            }
        }
        require(seen_G.insert(G).second, "Duplicate G matrix in census");
        require(matrix_rank_mod_p(G, p) == k_dim, "G not full rank 6");

        // Enumerate all 15625 codewords
        std::vector<int> A(n_len + 1, 0);
        std::vector<int> cur(n_len, 0);
        for (int code = 0; code < total_cw; ++code) {
            int tmp = code;
            std::fill(cur.begin(), cur.end(), 0);
            for (int r = 0; r < k_dim; ++r) {
                int coeff = tmp % p;
                tmp /= p;
                if (coeff != 0) {
                    for (int c = 0; c < n_len; ++c) {
                        cur[c] = (cur[c] + coeff * G[r][c]) % p;
                    }
                }
            }
            int wt = 0;
            for (int c = 0; c < n_len; ++c) if (cur[c] != 0) ++wt;
            ++A[wt];
        }
        const auto& A_arr = rec.at("A").as_arr();
        require(static_cast<int>(A_arr.size()) == n_len + 1, "Bad A size");
        for (int w = 0; w <= n_len; ++w) require(A[w] == A_arr[w].as_int(), "A mismatch");

        // Krawtchouk dual weight enumerator B
        std::vector<int64_t> B(n_len + 1, 0);
        const auto& B_arr = rec.at("B").as_arr();
        require(static_cast<int>(B_arr.size()) == n_len + 1, "Bad B size");
        for (int r = 0; r <= n_len; ++r) {
            BigInt s(0);
            for (int w = 0; w <= n_len; ++w) {
                s = s + BigInt(A[w]) * krawtchouk(r, w, n_len, p, bt);
            }
            BigInt pk(total_cw);
            require((s % pk).is_zero(), "Non-integer dual weight");
            BigInt qv = s / pk;
            require(qv == BigInt(B_arr[r].as_int()), "B mismatch");
            B[r] = B_arr[r].as_int();
        }
        int d_primal = 0, d_dual = 0;
        for (int w = 1; w <= n_len; ++w) if (A[w] > 0) { d_primal = w; break; }
        for (int w = 1; w <= n_len; ++w) if (B[w] > 0) { d_dual = w; break; }
        require(d_primal == 6 && rec.at("d_min_C").as_int() == 6, "d_min_C != 6");
        require(d_dual == 6 && rec.at("d_min_C_perp").as_int() == 6, "d_min_C_perp != 6");

        BigRat W_C(0), W_dual(0), W_mw(0);
        for (int w = 0; w <= n_len; ++w) {
            BigInt four_w = BigInt::pow_u(BigInt(4), w);
            W_C = W_C + BigRat(BigInt(A[w]), four_w);
            W_dual = W_dual + BigRat(BigInt(B[w]), four_w);
            W_mw = W_mw + BigRat(BigInt(A[w]) * BigInt::pow_u(BigInt(3), w), BigInt::pow_u(BigInt(8), w));
        }
        W_mw = W_mw * BigRat(BigInt::pow_u(BigInt(4), 6), BigInt::pow_u(BigInt(5), 6));
        require(W_dual == W_mw, "MacWilliams identity failed on [12,6,6]_5");
        require(W_C == parse_reduced_frac(rec.at("W_C_at_1_4")) && W_C < BigRat(2), "W_C failed");
        require(W_dual == parse_reduced_frac(rec.at("W_C_perp_at_1_4")) && W_dual < BigRat(2), "W_dual failed");
        if (!have_mm) {
            min_W = max_W = W_dual;
            have_mm = true;
        } else {
            if (W_dual < min_W) min_W = W_dual;
            if (W_dual > max_W) max_W = W_dual;
        }
    }
    require(min_W == parse_reduced_frac(data.at("min_W_C_perp")), "min_W_C_perp mismatch");
    require(max_W == parse_reduced_frac(data.at("max_W_C_perp")), "max_W_C_perp mismatch");
    std::cout << "f5_12_6_6_unique_sum_census.json: 31 stored [12,6,6]_5 codes checked.\n";
}

// ==================== Certificate 3: Zonotope & MacWilliams ====================

std::vector<BigInt> mds_weight_dist_exact(int d, int m, int p, const BinomTable& bt) {
    int dmin = d - m + 1;
    std::vector<BigInt> B(d + 1, BigInt(0));
    B[0] = BigInt(1);
    BigInt p_bi(p);
    for (int w = dmin; w <= d; ++w) {
        BigInt s(0);
        for (int j = 0; j <= w - dmin; ++j) {
            BigInt term = bt.get(w, j) * (BigInt::pow_u(p_bi, w - dmin + 1 - j) - BigInt(1));
            if (j & 1) s = s - term;
            else s = s + term;
        }
        B[w] = bt.get(d, w) * s;
    }
    return B;
}

void verify_zonotope_macwilliams(const std::string& cert_dir, const BinomTable& bt) {
    JVal data = load_json(cert_dir + "/zonotope_macwilliams_certs.json");
    data.assert_keys({"packings", "first_moment_separation_C7_d5", "markov_sharpness_census_5_2_7"});

    const auto& packings = data.at("packings").as_arr();
    require(packings.size() == 11, "Expected 11 packings");
    std::map<std::string, std::pair<BigRat, int64_t>> packing_summary;

    for (const auto& rec : packings) {
        rec.assert_keys({
            "label", "p", "d", "m", "k_code", "t", "eval_points", "lambda", "P_lambda",
            "dual_weight_dist_B", "macwilliams_energy", "zonotope_size",
            "K_translates", "translates", "certified_alpha",
        });
        std::string label = rec.at("label").as_str();
        int p = static_cast<int>(rec.at("p").as_int());
        int d = static_cast<int>(rec.at("d").as_int());
        int m = static_cast<int>(rec.at("m").as_int());
        int k_code = static_cast<int>(rec.at("k_code").as_int());
        int t = static_cast<int>(rec.at("t").as_int());
        {
            // label -> (p, d, m, t, K) as in Table 4 of the paper
            static const std::map<std::string, std::vector<int>> expected = {
                {"C5_d3_t1", {5, 3, 2, 1, 2}}, {"C5_d4_t1", {5, 4, 3, 1, 5}}, {"C7_d4_t1", {7, 4, 2, 1, 2}},
                {"C7_d5_t1", {7, 5, 3, 1, 7}}, {"C7_d6_t1", {7, 6, 3, 1, 3}}, {"C11_d4_t1", {11, 4, 2, 1, 6}},
                {"C13_d4_t1", {13, 4, 2, 1, 8}}, {"C7sq_d3_t2", {7, 3, 2, 2, 1}}, {"C11sq_d3_t2", {11, 3, 2, 2, 3}},
                {"C13sq_d3_t2", {13, 3, 2, 2, 4}}, {"C13sq_d5_t2", {13, 5, 3, 2, 4}},
            };
            auto it = expected.find(label);
            require(it != expected.end(), "Unknown packing label " + label);
            int K0 = static_cast<int>(rec.at("K_translates").as_int());
            require(it->second == std::vector<int>({p, d, m, t, K0}), "Packing parameters differ from table: " + label);
        }
        require(is_prime(p) && p >= 5 && 1 <= m && m < d && d <= p && k_code == d - m, "Bad packing params");
        require(1 <= t && t <= (p - 1) / 2, "Bad t");

        const auto& ev_arr = rec.at("eval_points").as_arr();
        const auto& lam_arr = rec.at("lambda").as_arr();
        require(static_cast<int>(ev_arr.size()) == d && static_cast<int>(lam_arr.size()) == d, "Bad eval/lambda len");
        std::vector<int> ev(d), lam(d);
        std::set<int> ev_set;
        for (int c = 0; c < d; ++c) {
            int a = static_cast<int>(ev_arr[c].as_int());
            int l = static_cast<int>(lam_arr[c].as_int());
            require(a >= 0 && a < p && ev_set.insert(a).second, "Invalid/duplicate eval point");
            require(l >= 1 && l < p, "Invalid lambda entry");
            ev[c] = a;
            lam[c] = l;
        }

        std::vector<std::vector<int>> P(m, std::vector<int>(d));
        const auto& P_arr = rec.at("P_lambda").as_arr();
        require(static_cast<int>(P_arr.size()) == m, "Bad P_lambda rows");
        for (int r = 0; r < m; ++r) {
            const auto& row = P_arr[r].as_arr();
            require(static_cast<int>(row.size()) == d, "Bad P_lambda cols");
            for (int c = 0; c < d; ++c) {
                int expected = (mod_pow(ev[c], r, p) * lam[c]) % p;
                require(row[c].as_int() == expected, "P_lambda mismatch in " + label);
                P[r][c] = expected;
            }
        }
        require(matrix_rank_mod_p(P, p) == m, "P_lambda not full rank");

        // Enumerate all p^m codewords of C^perp = rowspan(P)
        int pm_int = 1;
        for (int i = 0; i < m; ++i) pm_int *= p;
        std::vector<int> B_enum(d + 1, 0);
        std::vector<int> cw(d, 0);
        for (int code = 0; code < pm_int; ++code) {
            int tmp = code;
            std::fill(cw.begin(), cw.end(), 0);
            for (int r = 0; r < m; ++r) {
                int coeff = tmp % p;
                tmp /= p;
                if (coeff != 0) {
                    for (int c = 0; c < d; ++c) cw[c] = (cw[c] + coeff * P[r][c]) % p;
                }
            }
            int wt = 0;
            for (int c = 0; c < d; ++c) if (cw[c] != 0) ++wt;
            ++B_enum[wt];
        }
        auto B_mds = mds_weight_dist_exact(d, m, p, bt);
        const auto& B_arr = rec.at("dual_weight_dist_B").as_arr();
        require(static_cast<int>(B_arr.size()) == d + 1, "Bad dual_weight_dist_B size");
        for (int w = 0; w <= d; ++w) {
            require(BigInt(B_enum[w]) == B_mds[w] && BigInt(B_arr[w].as_int()) == B_mds[w],
                    "MDS B mismatch in " + label);
        }

        // Verify MacWilliams energy both ways
        BigRat u(BigInt(p - 1 - 2 * t), BigInt((2 * t + 1) * (p - 1)));
        BigRat W_dual(0);
        BigRat u_pow(1);
        for (int w = 0; w <= d; ++w) {
            W_dual = W_dual + BigRat(B_mds[w]) * u_pow;
            u_pow = u_pow * u;
        }
        BigRat W_mw = BigRat(BigInt::pow_u(BigInt(2 * t + 1), d), BigInt::pow_u(BigInt(p), m)) * W_dual;
        BigRat x(BigInt(2 * t), BigInt(p - 1));
        BigRat omx = BigRat(1) - x;
        BigRat W_closed(1);
        for (int r = 0; r <= d - m; ++r) {
            BigRat term(bt.get(d, r) * (BigInt::pow_u(BigInt(p), d - m - r) - BigInt(1)));
            for (int i = 0; i < r; ++i) term = term * omx;
            for (int i = 0; i < d - r; ++i) term = term * x;
            W_closed = W_closed + term;
        }
        BigRat W_claimed = parse_reduced_frac(rec.at("macwilliams_energy"));
        require(W_mw == W_closed && W_mw == W_claimed && W_mw < BigRat(3), "Energy failed in " + label);

        // Enumerate Sigma_t(P) = P({0..t}^d)
        int base = t + 1;
        int zsize = 1;
        for (int i = 0; i < d; ++i) zsize *= base;
        require(zsize == rec.at("zonotope_size").as_int(), "zonotope_size mismatch");

        std::vector<int> sig_ids;
        sig_ids.reserve(zsize);
        std::vector<uint8_t> seen(pm_int, 0);
        std::vector<int> v(m, 0);
        for (int idx = 0; idx < zsize; ++idx) {
            std::fill(v.begin(), v.end(), 0);
            int tmp = idx;
            for (int c = 0; c < d; ++c) {
                int dig = tmp % base;
                tmp /= base;
                if (dig != 0) {
                    for (int r = 0; r < m; ++r) v[r] = (v[r] + dig * P[r][c]) % p;
                }
            }
            int id = 0;
            for (int r = 0; r < m; ++r) id = id * p + v[r];
            require(seen[id] == 0, "Zonotope collision in " + label);
            seen[id] = 1;
            sig_ids.push_back(id);
        }

        // Verify pairwise disjoint translates t_i + Sigma_t(P)
        const auto& tr_arr = rec.at("translates").as_arr();
        int K = static_cast<int>(rec.at("K_translates").as_int());
        require(static_cast<int>(tr_arr.size()) == K && K >= 1, "Bad K_translates");
        std::vector<uint8_t> used(pm_int, 0);
        for (int ti = 0; ti < K; ++ti) {
            const auto& tv = tr_arr[ti].as_arr();
            require(static_cast<int>(tv.size()) == m, "Bad translate dim");
            std::vector<int> tr(m);
            for (int r = 0; r < m; ++r) {
                int64_t val = tv[r].as_int();
                require(val >= 0 && val < p, "Translate coord out of range");
                tr[r] = static_cast<int>(val);
            }
            for (int sid : sig_ids) {
                int tmp = sid;
                std::vector<int> sv(m);
                for (int r = m - 1; r >= 0; --r) {
                    sv[r] = tmp % p;
                    tmp /= p;
                }
                int pid = 0;
                for (int r = 0; r < m; ++r) pid = pid * p + ((tr[r] + sv[r]) % p);
                require(used[pid] == 0, "Overlapping translate in " + label);
                used[pid] = 1;
            }
        }
        int64_t pk = 1;
        for (int i = 0; i < d - m; ++i) pk *= p;
        int64_t expected_alpha = static_cast<int64_t>(K) * pk;
        require(rec.at("certified_alpha").as_int() == expected_alpha, "certified_alpha mismatch");
        require(packing_summary.emplace(label, std::make_pair(W_mw, expected_alpha)).second, "Duplicate packing label");
    }
    std::set<std::string> expected_labels = {
        "C5_d3_t1", "C5_d4_t1", "C7_d4_t1", "C7_d5_t1", "C7_d6_t1",
        "C11_d4_t1", "C13_d4_t1", "C7sq_d3_t2", "C11sq_d3_t2", "C13sq_d3_t2", "C13sq_d5_t2",
    };
    require(packing_summary.size() == expected_labels.size(), "Packing label count mismatch");
    for (const auto& lb : expected_labels) require(packing_summary.count(lb) == 1, "Missing packing label: " + lb);

    // First-moment separation record
    const auto& sep = data.at("first_moment_separation_C7_d5");
    sep.assert_keys({
        "p", "d", "m_direct", "k_direct", "t", "dual_weight_dist_B",
        "W_MDS_direct", "coset_seed_label", "coset_seed_alpha",
    });
    require(sep.at("p").as_int() == 7 && sep.at("d").as_int() == 5 &&
            sep.at("m_direct").as_int() == 2 && sep.at("k_direct").as_int() == 3 &&
            sep.at("t").as_int() == 1, "Bad separation params");
    auto B_sep = mds_weight_dist_exact(5, 2, 7, bt);
    const auto& Bs_arr = sep.at("dual_weight_dist_B").as_arr();
    require(Bs_arr.size() == 6, "Bad separation B size");
    for (int w = 0; w <= 5; ++w) require(BigInt(Bs_arr[w].as_int()) == B_sep[w], "Separation B mismatch");
    BigRat x_sep(1, 3), omx_sep(2, 3), W_sep(1);
    for (int r = 0; r <= 3; ++r) {
        BigRat term(bt.get(5, r) * (BigInt::pow_u(BigInt(7), 3 - r) - BigInt(1)));
        for (int i = 0; i < r; ++i) term = term * omx_sep;
        for (int i = 0; i < 5 - r; ++i) term = term * x_sep;
        W_sep = W_sep + term;
    }
    require(W_sep == parse_reduced_frac(sep.at("W_MDS_direct")) && W_sep == BigRat(145, 27) && W_sep >= BigRat(3),
            "Separation W_MDS mismatch");
    auto it_seed = packing_summary.find(sep.at("coset_seed_label").as_str());
    require(it_seed != packing_summary.end() && it_seed->second.second == sep.at("coset_seed_alpha").as_int() &&
            it_seed->second.second == 343, "Separation seed mismatch");

    // Exhaustive 1296-scaling Markov sharpness census on [5, 2, 4]_7
    const auto& ms = data.at("markov_sharpness_census_5_2_7");
    ms.assert_keys({
        "p", "d", "m", "t", "eval_points", "total_projective_scalings",
        "collision_free_count", "collision_free_fraction", "markov_lower_bound",
    });
    require(ms.at("p").as_int() == 7 && ms.at("d").as_int() == 5 &&
            ms.at("m").as_int() == 3 && ms.at("t").as_int() == 1, "Bad Markov sharpness params");
    const auto& ev_ms = ms.at("eval_points").as_arr();
    require(ev_ms.size() == 5, "Bad eval_points size");
    int P0[3][5];
    for (int c = 0; c < 5; ++c) {
        require(ev_ms[c].as_int() == c, "Bad eval_points value");
        for (int r = 0; r < 3; ++r) P0[r][c] = mod_pow(c, r, 7);
    }
    int total = 0, cf = 0;
    for (int l1 = 1; l1 < 7; ++l1)
    for (int l2 = 1; l2 < 7; ++l2)
    for (int l3 = 1; l3 < 7; ++l3)
    for (int l4 = 1; l4 < 7; ++l4) {
        ++total;
        int lam[5] = {1, l1, l2, l3, l4};
        int P[3][5];
        for (int r = 0; r < 3; ++r)
            for (int c = 0; c < 5; ++c)
                P[r][c] = (P0[r][c] * lam[c]) % 7;
        uint8_t seen[343] = {};
        bool ok = true;
        for (int mask = 0; mask < 32; ++mask) {
            int v0 = 0, v1 = 0, v2 = 0;
            for (int c = 0; c < 5; ++c) {
                if ((mask >> c) & 1) {
                    v0 += P[0][c];
                    v1 += P[1][c];
                    v2 += P[2][c];
                }
            }
            int key = (v0 % 7) * 49 + (v1 % 7) * 7 + (v2 % 7);
            if (seen[key]) {
                ok = false;
                break;
            }
            seen[key] = 1;
        }
        if (ok) ++cf;
    }
    require(total == 1296 && total == ms.at("total_projective_scalings").as_int(), "Markov total mismatch");
    require(cf == 1008 && cf == ms.at("collision_free_count").as_int(), "Markov collision_free mismatch");
    BigRat cf_frac(cf, total);
    BigRat W_52 = packing_summary.at("C7_d5_t1").first;
    BigRat markov_lb = BigRat(1) - (W_52 - BigRat(1)) / BigRat(2);
    require(cf_frac == parse_reduced_frac(ms.at("collision_free_fraction")) &&
            cf_frac == markov_lb && markov_lb == parse_reduced_frac(ms.at("markov_lower_bound")),
            "Markov sharpness fraction mismatch");

    std::cout << "zonotope_macwilliams_certs.json: 11 packings, the value 145/27 and the count 1008 of 1296 checked.\n";
}

// ==================== Certificate 4: Transpose Asymmetry ====================

std::vector<int> group_ring_product(const std::vector<std::vector<int>>& M, int p, int k1, int k2) {
    int n = static_cast<int>(M.size());
    int N = 1;
    for (int i = 0; i < n; ++i) N *= p;
    std::vector<int> poly(N, 0);
    poly[0] = 1;
    std::vector<std::vector<int>> factors;
    for (int i = 0; i < n; ++i) {
        std::vector<int> e(n, 0);
        e[i] = 1;
        for (int t = 0; t < k1; ++t) factors.push_back(e);
    }
    for (int i = 0; i < n; ++i) {
        for (int t = 0; t < k2; ++t) factors.push_back(M[i]);
    }
    std::vector<int> v(n);
    for (const auto& vec : factors) {
        std::vector<int> nxt(N, 0);
        for (int idx = 0; idx < N; ++idx) {
            int val = poly[idx];
            if (val == 0) continue;
            nxt[idx] = (nxt[idx] + val) % p;
            int tmp = idx;
            for (int i = n - 1; i >= 0; --i) {
                v[i] = tmp % p;
                tmp /= p;
            }
            int j = 0;
            for (int i = 0; i < n; ++i) j = j * p + ((v[i] + vec[i]) % p);
            nxt[j] = (nxt[j] - val) % p;
            if (nxt[j] < 0) nxt[j] += p;
        }
        poly = std::move(nxt);
    }
    return poly;
}

void verify_transpose_asymmetry(const std::string& cert_dir) {
    JVal data = load_json(cert_dir + "/transpose_asymmetry_certs.json");
    data.assert_keys({"f3_ajt_asymmetry", "f5_group_ring_asymmetry"});

    // F_3 AJT asymmetry
    const auto& f3 = data.at("f3_ajt_asymmetry");
    f3.assert_keys({
        "p", "n", "M", "det_M_mod_p", "ajt_holds_M", "ajt_holds_MT",
        "MT_ajt_witness_x", "MT_ajt_witness_y", "P_1_1_M_zero", "P_1_1_MT_zero",
    });
    require(f3.at("p").as_int() == 3 && f3.at("n").as_int() == 3, "Bad F_3 params");
    std::vector<std::vector<int>> M3(3, std::vector<int>(3)), M3T(3, std::vector<int>(3));
    const auto& M3_arr = f3.at("M").as_arr();
    require(M3_arr.size() == 3, "Bad M3 rows");
    for (int i = 0; i < 3; ++i) {
        const auto& row = M3_arr[i].as_arr();
        require(row.size() == 3, "Bad M3 cols");
        for (int j = 0; j < 3; ++j) {
            int64_t val = row[j].as_int();
            require(val >= 0 && val < 3, "M3 entry out of range");
            M3[i][j] = static_cast<int>(val);
            M3T[j][i] = static_cast<int>(val);
        }
    }
    int det3 = (
        M3[0][0] * (M3[1][1] * M3[2][2] - M3[1][2] * M3[2][1])
        - M3[0][1] * (M3[1][0] * M3[2][2] - M3[1][2] * M3[2][0])
        + M3[0][2] * (M3[1][0] * M3[2][1] - M3[1][1] * M3[2][0])
    ) % 3;
    if (det3 < 0) det3 += 3;
    require(det3 == f3.at("det_M_mod_p").as_int() && det3 != 0, "det3 mismatch");

    bool has_M = false;
    for (int mask = 0; mask < 8; ++mask) {
        int x[3] = {(mask & 1) ? 2 : 1, (mask & 2) ? 2 : 1, (mask & 4) ? 2 : 1};
        bool ok = true;
        for (int i = 0; i < 3; ++i) {
            int y = (M3[i][0] * x[0] + M3[i][1] * x[1] + M3[i][2] * x[2]) % 3;
            if (y == 0) { ok = false; break; }
        }
        if (ok) has_M = true;
    }
    require(!has_M && !f3.at("ajt_holds_M").as_bool(), "M3 AJT should fail");
    const auto& xw = f3.at("MT_ajt_witness_x").as_arr();
    const auto& yw = f3.at("MT_ajt_witness_y").as_arr();
    require(xw.size() == 3 && yw.size() == 3, "Bad F_3 witness dims");
    int xwv[3];
    for (int i = 0; i < 3; ++i) {
        int64_t val = xw[i].as_int();
        require(val == 1 || val == 2, "Witness x not in F_3^*");
        xwv[i] = static_cast<int>(val);
    }
    for (int i = 0; i < 3; ++i) {
        int y = (M3T[i][0] * xwv[0] + M3T[i][1] * xwv[1] + M3T[i][2] * xwv[2]) % 3;
        require(y == yw[i].as_int() && (y == 1 || y == 2), "Witness y mismatch");
    }
    require(f3.at("ajt_holds_MT").as_bool(), "ajt_holds_MT must be true");
    auto pm3 = group_ring_product(M3, 3, 1, 1);
    auto pm3t = group_ring_product(M3T, 3, 1, 1);
    bool z1 = std::all_of(pm3.begin(), pm3.end(), [](int x) { return x == 0; });
    bool z2 = std::all_of(pm3t.begin(), pm3t.end(), [](int x) { return x == 0; });
    require(z1 && z2 && f3.at("P_1_1_M_zero").as_bool() && f3.at("P_1_1_MT_zero").as_bool(),
            "F_3 group-ring zero check failed");

    // F_5 group-ring asymmetry
    const auto& f5 = data.at("f5_group_ring_asymmetry");
    f5.assert_keys({"p", "n", "M", "det_M_mod_p", "cases"});
    require(f5.at("p").as_int() == 5 && f5.at("n").as_int() == 2, "Bad F_5 params");
    std::vector<std::vector<int>> M5(2, std::vector<int>(2)), M5T(2, std::vector<int>(2));
    const auto& M5_arr = f5.at("M").as_arr();
    require(M5_arr.size() == 2, "Bad M5 rows");
    for (int i = 0; i < 2; ++i) {
        const auto& row = M5_arr[i].as_arr();
        require(row.size() == 2, "Bad M5 cols");
        for (int j = 0; j < 2; ++j) {
            int64_t val = row[j].as_int();
            require(val >= 0 && val < 5, "M5 entry out of range");
            M5[i][j] = static_cast<int>(val);
            M5T[j][i] = static_cast<int>(val);
        }
    }
    int det5 = (M5[0][0] * M5[1][1] - M5[0][1] * M5[1][0]) % 5;
    if (det5 < 0) det5 += 5;
    require(det5 == f5.at("det_M_mod_p").as_int() && det5 != 0, "det5 mismatch");
    const auto& cases = f5.at("cases").as_arr();
    require(cases.size() == 3, "Expected 3 F_5 cases");
    std::set<std::pair<int, int>> seen_f5;
    for (const auto& rec : cases) {
        rec.assert_keys({"k1", "k2", "support_size_M", "support_size_MT", "identical_poly"});
        int k1 = static_cast<int>(rec.at("k1").as_int());
        int k2 = static_cast<int>(rec.at("k2").as_int());
        seen_f5.insert({k1, k2});
        require(k1 >= 1 && k2 >= 1 && k1 + k2 <= 4, "Bad (k1,k2)");
        auto pm = group_ring_product(M5, 5, k1, k2);
        auto pmt = group_ring_product(M5T, 5, k1, k2);
        int s1 = static_cast<int>(std::count_if(pm.begin(), pm.end(), [](int x) { return x != 0; }));
        int s2 = static_cast<int>(std::count_if(pmt.begin(), pmt.end(), [](int x) { return x != 0; }));
        bool eq = (pm == pmt);
        require(s1 == rec.at("support_size_M").as_int(), "support_size_M mismatch");
        require(s2 == rec.at("support_size_MT").as_int(), "support_size_MT mismatch");
        require(eq == rec.at("identical_poly").as_bool(), "identical_poly mismatch");
        if (k1 + k2 == 4) require(eq, "Top-socle should be identical");
        else require(s1 != s2, "Sub-socle support sizes should differ");
    }
    require(seen_f5 == std::set<std::pair<int, int>>({{1, 1}, {1, 2}, {2, 2}}), "F_5 (k1,k2) set mismatch");

    std::cout << "transpose_asymmetry_certs.json: the F_3 and F_5 examples checked.\n";
}

} // namespace

int main(int argc, char** argv) {
    try {
        std::string cert_dir = (argc > 1) ? argv[1] : "../certs";
        BinomTable bt(320);
        verify_delsarte_unique_sum(cert_dir, bt);
        verify_f5_12_6_6_census(cert_dir, bt);
        verify_zonotope_macwilliams(cert_dir, bt);
        verify_transpose_asymmetry(cert_dir);
        std::cout << "All checks of check_cpp hold.\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
