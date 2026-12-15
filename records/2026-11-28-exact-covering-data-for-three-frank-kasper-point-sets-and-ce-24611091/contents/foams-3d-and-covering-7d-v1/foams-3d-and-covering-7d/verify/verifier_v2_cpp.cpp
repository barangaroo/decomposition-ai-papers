// verifier_v2_cpp.cpp — Independent Clean-Room C++20 Arbitrary-Precision (BigInt / BigRat)
// Verifier V2 for Track A: X-25 (3D-6D Periodic Non-Lattice Foams vs Optimal Lattices)
// and F4 (Garber arXiv:2611.28562 §9 7D Covering Screen & Exact L_7^c Certification).
//
// Compile: clang++ -std=c++20 -O2 -Wall -Wextra -Werror verifier_v2_cpp.cpp -o verifier_v2_cpp
// Zero non-exact numeric types anywhere in this translation unit; zero shared code with V1.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

// ============================================================================
// 1. Arbitrary-Precision Signed Integer (BigInt) & Exact Rational (BigRat)
// ============================================================================

struct BigInt {
  static constexpr uint32_t kBits = 30;
  static constexpr uint64_t kBase = uint64_t{1} << kBits;
  static constexpr uint32_t kMask = static_cast<uint32_t>(kBase - 1);

  int sign = 0;  // -1, 0, +1
  std::vector<uint32_t> limbs;

  BigInt() = default;
  BigInt(int64_t v) {
    if (v == 0) {
      sign = 0;
      return;
    }
    uint64_t mag = 0;
    if (v < 0) {
      sign = -1;
      mag = static_cast<uint64_t>(-(v + 1)) + 1ULL;
    } else {
      sign = 1;
      mag = static_cast<uint64_t>(v);
    }
    while (mag > 0) {
      limbs.push_back(static_cast<uint32_t>(mag & kMask));
      mag >>= kBits;
    }
  }

  static BigInt from_dec_str(const std::string& s) {
    if (s.empty()) throw std::runtime_error("Empty integer string");
    size_t idx = 0;
    int sgn = 1;
    if (s[idx] == '-') {
      sgn = -1;
      ++idx;
    } else if (s[idx] == '+') {
      ++idx;
    }
    if (idx >= s.size()) throw std::runtime_error("Invalid integer string: " + s);
    BigInt acc(0);
    BigInt ten(10);
    for (; idx < s.size(); ++idx) {
      if (!std::isdigit(static_cast<unsigned char>(s[idx]))) {
        throw std::runtime_error("Non-digit in integer string: " + s);
      }
      acc = acc * ten + BigInt(s[idx] - '0');
    }
    if (!acc.is_zero()) acc.sign = sgn;
    return acc;
  }

  void normalize() {
    while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    if (limbs.empty()) sign = 0;
  }

  bool is_zero() const { return sign == 0; }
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

  static int cmp_mag(const std::vector<uint32_t>& a, const std::vector<uint32_t>& b) {
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    for (size_t i = a.size(); i-- > 0;) {
      if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    }
    return 0;
  }

  static std::vector<uint32_t> add_mag(const std::vector<uint32_t>& a,
                                       const std::vector<uint32_t>& b) {
    size_t n = std::max(a.size(), b.size());
    std::vector<uint32_t> r(n, 0);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; ++i) {
      uint64_t cur = carry + (i < a.size() ? a[i] : 0) + (i < b.size() ? b[i] : 0);
      r[i] = static_cast<uint32_t>(cur & kMask);
      carry = cur >> kBits;
    }
    if (carry) r.push_back(static_cast<uint32_t>(carry));
    return r;
  }

  static std::vector<uint32_t> sub_mag(const std::vector<uint32_t>& a,
                                       const std::vector<uint32_t>& b) {
    // Requires a >= b
    std::vector<uint32_t> r(a.size(), 0);
    int64_t borrow = 0;
    for (size_t i = 0; i < a.size(); ++i) {
      int64_t diff = static_cast<int64_t>(a[i]) - (i < b.size() ? b[i] : 0) - borrow;
      if (diff < 0) {
        diff += static_cast<int64_t>(kBase);
        borrow = 1;
      } else {
        borrow = 0;
      }
      r[i] = static_cast<uint32_t>(diff);
    }
    while (!r.empty() && r.back() == 0) r.pop_back();
    return r;
  }

  int cmp(const BigInt& o) const {
    if (sign != o.sign) return sign < o.sign ? -1 : 1;
    if (sign == 0) return 0;
    int cm = cmp_mag(limbs, o.limbs);
    return sign > 0 ? cm : -cm;
  }

  bool operator==(const BigInt& o) const { return cmp(o) == 0; }
  bool operator!=(const BigInt& o) const { return cmp(o) != 0; }
  bool operator<(const BigInt& o) const { return cmp(o) < 0; }
  bool operator<=(const BigInt& o) const { return cmp(o) <= 0; }
  bool operator>(const BigInt& o) const { return cmp(o) > 0; }
  bool operator>=(const BigInt& o) const { return cmp(o) >= 0; }

  BigInt operator+(const BigInt& o) const {
    if (is_zero()) return o;
    if (o.is_zero()) return *this;
    BigInt r;
    if (sign == o.sign) {
      r.sign = sign;
      r.limbs = add_mag(limbs, o.limbs);
      r.normalize();
      return r;
    }
    int cm = cmp_mag(limbs, o.limbs);
    if (cm == 0) return BigInt(0);
    if (cm > 0) {
      r.sign = sign;
      r.limbs = sub_mag(limbs, o.limbs);
    } else {
      r.sign = o.sign;
      r.limbs = sub_mag(o.limbs, limbs);
    }
    r.normalize();
    return r;
  }

  BigInt operator-(const BigInt& o) const { return *this + (-o); }

  BigInt operator*(const BigInt& o) const {
    if (is_zero() || o.is_zero()) return BigInt(0);
    BigInt r;
    r.sign = sign * o.sign;
    r.limbs.assign(limbs.size() + o.limbs.size(), 0);
    for (size_t i = 0; i < limbs.size(); ++i) {
      uint64_t carry = 0;
      for (size_t j = 0; j < o.limbs.size(); ++j) {
        uint64_t cur = r.limbs[i + j] + uint64_t{limbs[i]} * o.limbs[j] + carry;
        r.limbs[i + j] = static_cast<uint32_t>(cur & kMask);
        carry = cur >> kBits;
      }
      if (carry) r.limbs[i + o.limbs.size()] += static_cast<uint32_t>(carry);
    }
    r.normalize();
    return r;
  }

  size_t bit_length() const {
    if (is_zero()) return 0;
    size_t top = limbs.back();
    size_t b = 0;
    while (top > 0) {
      ++b;
      top >>= 1;
    }
    return (limbs.size() - 1) * kBits + b;
  }

  bool get_bit(size_t pos) const {
    size_t w = pos / kBits;
    if (w >= limbs.size()) return false;
    return ((limbs[w] >> (pos % kBits)) & 1U) != 0;
  }

  void set_bit(size_t pos) {
    size_t w = pos / kBits;
    if (w >= limbs.size()) limbs.resize(w + 1, 0);
    limbs[w] |= (uint32_t{1} << (pos % kBits));
    if (sign == 0) sign = 1;
  }

  void shl1_inplace() {
    if (is_zero()) return;
    uint32_t carry = 0;
    for (size_t i = 0; i < limbs.size(); ++i) {
      uint64_t cur = (uint64_t{limbs[i]} << 1) | carry;
      limbs[i] = static_cast<uint32_t>(cur & kMask);
      carry = static_cast<uint32_t>(cur >> kBits);
    }
    if (carry) limbs.push_back(carry);
  }

  static std::pair<BigInt, BigInt> divmod_trunc(const BigInt& a, const BigInt& b) {
    if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
    if (a.is_zero()) return {BigInt(0), BigInt(0)};
    BigInt ua = a.abs_val();
    BigInt ub = b.abs_val();
    if (ua < ub) return {BigInt(0), a};
    BigInt q(0), rem(0);
    size_t nb = ua.bit_length();
    for (size_t i = nb; i-- > 0;) {
      rem.shl1_inplace();
      if (ua.get_bit(i)) {
        if (rem.is_zero()) {
          rem = BigInt(1);
        } else {
          rem.limbs[0] |= 1U;
        }
      }
      if (rem >= ub) {
        rem = rem - ub;
        q.set_bit(i);
      }
    }
    q.normalize();
    rem.normalize();
    if (!q.is_zero()) q.sign = a.sign * b.sign;
    if (!rem.is_zero()) rem.sign = a.sign;
    return {q, rem};
  }

  BigInt operator/(const BigInt& o) const { return divmod_trunc(*this, o).first; }
  BigInt operator%(const BigInt& o) const { return divmod_trunc(*this, o).second; }

  static BigInt floor_div(const BigInt& a, const BigInt& b) {
    // Requires b > 0
    auto [q, r] = divmod_trunc(a, b);
    if (r.sign < 0) q = q - BigInt(1);
    return q;
  }

  static BigInt ceil_div(const BigInt& a, const BigInt& b) {
    // Requires b > 0
    auto [q, r] = divmod_trunc(a, b);
    if (r.sign > 0) q = q + BigInt(1);
    return q;
  }

  static BigInt mod_pos(const BigInt& a, const BigInt& m) {
    auto [_, r] = divmod_trunc(a, m);
    if (r.sign < 0) r = r + m;
    return r;
  }

  static BigInt gcd(BigInt a, BigInt b) {
    a = a.abs_val();
    b = b.abs_val();
    while (!b.is_zero()) {
      BigInt r = divmod_trunc(a, b).second;
      a = std::move(b);
      b = std::move(r);
    }
    return a;
  }

  static BigInt lcm(const BigInt& a, const BigInt& b) {
    if (a.is_zero() || b.is_zero()) return BigInt(0);
    return (a.abs_val() / gcd(a, b)) * b.abs_val();
  }

  static BigInt isqrt(const BigInt& n) {
    if (n.sign < 0) throw std::runtime_error("Negative argument to BigInt::isqrt");
    if (n.is_zero()) return BigInt(0);
    size_t half_bits = (n.bit_length() + 1) / 2;
    BigInt res(0);
    for (size_t b = half_bits; b-- > 0;) {
      BigInt cand = res;
      cand.set_bit(b);
      if (cand * cand <= n) res = std::move(cand);
    }
    return res;
  }

  int64_t to_i64() const {
    if (is_zero()) return 0;
    if (bit_length() > 62) throw std::runtime_error("BigInt overflow in to_i64");
    uint64_t v = 0;
    for (size_t i = limbs.size(); i-- > 0;) {
      v = (v << kBits) | limbs[i];
    }
    return sign > 0 ? static_cast<int64_t>(v) : -static_cast<int64_t>(v);
  }

  std::string to_dec_str() const {
    if (is_zero()) return "0";
    BigInt cur = abs_val();
    BigInt base10(1000000000LL);
    std::vector<uint32_t> chunks;
    while (!cur.is_zero()) {
      auto [q, r] = divmod_trunc(cur, base10);
      chunks.push_back(static_cast<uint32_t>(r.to_i64()));
      cur = std::move(q);
    }
    std::ostringstream oss;
    if (sign < 0) oss << '-';
    oss << chunks.back();
    for (size_t i = chunks.size() - 1; i-- > 0;) {
      std::string part = std::to_string(chunks[i]);
      oss << std::string(9 - part.size(), '0') << part;
    }
    return oss.str();
  }
};

struct BigRat {
  BigInt num{0};
  BigInt den{1};

  BigRat() = default;
  BigRat(int64_t n) : num(n), den(1) {}
  BigRat(const BigInt& n) : num(n), den(1) {}
  BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { reduce(); }

  static BigRat from_str(const std::string& s) {
    auto slash = s.find('/');
    if (slash == std::string::npos) {
      return BigRat(BigInt::from_dec_str(s), BigInt(1));
    }
    return BigRat(BigInt::from_dec_str(s.substr(0, slash)),
                  BigInt::from_dec_str(s.substr(slash + 1)));
  }

  void reduce() {
    if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
    if (den.sign < 0) {
      num = -num;
      den = -den;
    }
    if (num.is_zero()) {
      den = BigInt(1);
      return;
    }
    BigInt g = BigInt::gcd(num, den);
    if (g > BigInt(1)) {
      num = num / g;
      den = den / g;
    }
  }

  bool is_zero() const { return num.is_zero(); }
  BigRat operator-() const {
    BigRat r = *this;
    r.num = -r.num;
    return r;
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
    if (o.is_zero()) throw std::runtime_error("BigRat division by zero");
    return BigRat(num * o.den, den * o.num);
  }
  BigRat& operator+=(const BigRat& o) {
    *this = *this + o;
    return *this;
  }
  BigRat& operator-=(const BigRat& o) {
    *this = *this - o;
    return *this;
  }
  BigRat& operator*=(const BigRat& o) {
    *this = *this * o;
    return *this;
  }

  bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
  bool operator!=(const BigRat& o) const { return !(*this == o); }
  bool operator<(const BigRat& o) const { return (num * o.den) < (o.num * den); }
  bool operator<=(const BigRat& o) const { return (num * o.den) <= (o.num * den); }
  bool operator>(const BigRat& o) const { return (num * o.den) > (o.num * den); }
  bool operator>=(const BigRat& o) const { return (num * o.den) >= (o.num * den); }

  BigRat pow_u(size_t e) const {
    BigRat r(1);
    BigRat base = *this;
    while (e > 0) {
      if (e & 1) r = r * base;
      base = base * base;
      e >>= 1;
    }
    return r;
  }

  BigInt round_nearest() const {
    return BigInt::floor_div(BigInt(2) * num + den, BigInt(2) * den);
  }

  std::string str() const {
    if (den == BigInt(1)) return num.to_dec_str();
    return num.to_dec_str() + "/" + den.to_dec_str();
  }
};

// ============================================================================
// 2. Minimal Zero-Inexact-Type JSON Parser
// ============================================================================

struct Json {
  enum Kind { kNull, kBool, kInt, kRawDec, kStr, kArr, kObj };
  Kind kind = kNull;
  bool bval = false;
  BigInt ival{0};
  std::string sval;
  std::vector<Json> arr;
  std::map<std::string, Json> obj;

  const Json& at(const std::string& k) const {
    auto it = obj.find(k);
    if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
    return it->second;
  }
  bool has(const std::string& k) const { return obj.find(k) != obj.end(); }
  int64_t as_i64() const {
    if (kind != kInt) throw std::runtime_error("Expected exact integer JSON token");
    return ival.to_i64();
  }
  const BigInt& as_bigint() const {
    if (kind != kInt) throw std::runtime_error("Expected exact integer JSON token");
    return ival;
  }
};

class JsonParser {
  const std::string& src_;
  size_t pos_ = 0;

  void skip_ws() {
    while (pos_ < src_.size() && std::isspace(static_cast<unsigned char>(src_[pos_]))) ++pos_;
  }
  char peek() {
    skip_ws();
    if (pos_ >= src_.size()) throw std::runtime_error("Unexpected EOF in JSON");
    return src_[pos_];
  }
  char get() {
    char c = peek();
    ++pos_;
    return c;
  }

 public:
  explicit JsonParser(const std::string& s) : src_(s) {}

  Json parse_val() {
    char c = peek();
    if (c == '{') return parse_obj();
    if (c == '[') return parse_arr();
    if (c == '"') return parse_str_val();
    if (c == 't' || c == 'f') return parse_bool();
    if (c == 'n') return parse_null();
    if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) return parse_num();
    throw std::runtime_error(std::string("Unexpected JSON char: ") + c);
  }

 private:
  Json parse_null() {
    if (src_.compare(pos_, 4, "null") != 0) throw std::runtime_error("Bad null");
    pos_ += 4;
    return Json{};
  }
  Json parse_bool() {
    Json j;
    j.kind = Json::kBool;
    if (src_.compare(pos_, 4, "true") == 0) {
      pos_ += 4;
      j.bval = true;
    } else if (src_.compare(pos_, 5, "false") == 0) {
      pos_ += 5;
      j.bval = false;
    } else {
      throw std::runtime_error("Bad bool");
    }
    return j;
  }
  std::string parse_raw_string() {
    if (get() != '"') throw std::runtime_error("Expected quote");
    std::string out;
    while (pos_ < src_.size()) {
      char c = src_[pos_++];
      if (c == '"') return out;
      if (c == '\\') {
        if (pos_ >= src_.size()) throw std::runtime_error("EOF in string escape");
        char esc = src_[pos_++];
        if (esc == '"' || esc == '\\' || esc == '/') out.push_back(esc);
        else if (esc == 'n') out.push_back('\n');
        else if (esc == 't') out.push_back('\t');
        else if (esc == 'r') out.push_back('\r');
        else if (esc == 'u') {
          pos_ += 4;
          out.push_back('?');
        } else out.push_back(esc);
      } else {
        out.push_back(c);
      }
    }
    throw std::runtime_error("Unterminated JSON string");
  }
  Json parse_str_val() {
    Json j;
    j.kind = Json::kStr;
    j.sval = parse_raw_string();
    return j;
  }
  Json parse_num() {
    skip_ws();
    size_t start = pos_;
    bool is_dec = false;
    if (src_[pos_] == '-') ++pos_;
    while (pos_ < src_.size()) {
      char c = src_[pos_];
      if (std::isdigit(static_cast<unsigned char>(c))) {
        ++pos_;
      } else if (c == '.' || c == 'e' || c == 'E' || c == '+') {
        is_dec = true;
        ++pos_;
      } else if (c == '-' && pos_ > start && (src_[pos_ - 1] == 'e' || src_[pos_ - 1] == 'E')) {
        is_dec = true;
        ++pos_;
      } else {
        break;
      }
    }
    std::string tok = src_.substr(start, pos_ - start);
    if (is_dec) {
      throw std::runtime_error("Inexact decimal token forbidden in certificate JSON: " + tok);
    }
    Json j;
    j.kind = Json::kInt;
    j.ival = BigInt::from_dec_str(tok);
    return j;
  }
  Json parse_arr() {
    get();  // '['
    Json j;
    j.kind = Json::kArr;
    if (peek() == ']') {
      get();
      return j;
    }
    while (true) {
      j.arr.push_back(parse_val());
      char sep = get();
      if (sep == ']') break;
      if (sep != ',') throw std::runtime_error("Expected ',' or ']' in array");
    }
    return j;
  }
  Json parse_obj() {
    get();  // '{'
    Json j;
    j.kind = Json::kObj;
    if (peek() == '}') {
      get();
      return j;
    }
    while (true) {
      if (peek() != '"') throw std::runtime_error("Expected string key in object");
      std::string k = parse_raw_string();
      if (get() != ':') throw std::runtime_error("Expected ':' after key");
      j.obj[std::move(k)] = parse_val();
      char sep = get();
      if (sep == '}') break;
      if (sep != ',') throw std::runtime_error("Expected ',' or '}' in object");
    }
    return j;
  }
};

Json load_json_file(const std::string& path) {
  std::ifstream ifs(path);
  if (!ifs) throw std::runtime_error("Cannot open file: " + path);
  std::ostringstream ss;
  ss << ifs.rdbuf();
  std::string content = ss.str();
  JsonParser parser(content);
  return parser.parse_val();
}

// ============================================================================
// 3. Exact Rational & Integer Linear Algebra + Fincke-Pohst
// ============================================================================

using IntVec = std::vector<int64_t>;
using IntMat = std::vector<IntVec>;
using RatVec = std::vector<BigRat>;
using RatMat = std::vector<RatVec>;

BigInt det_bareiss_bigint(const std::vector<std::vector<BigInt>>& M) {
  size_t n = M.size();
  if (n == 0) return BigInt(1);
  auto A = M;
  int sign = 1;
  BigInt prev(1);
  for (size_t k = 0; k < n; ++k) {
    size_t piv = n;
    for (size_t i = k; i < n; ++i) {
      if (!A[i][k].is_zero()) {
        piv = i;
        break;
      }
    }
    if (piv == n) return BigInt(0);
    if (piv != k) {
      std::swap(A[k], A[piv]);
      sign = -sign;
    }
    BigInt pk = A[k][k];
    for (size_t i = k + 1; i < n; ++i) {
      BigInt aik = A[i][k];
      for (size_t j = k + 1; j < n; ++j) {
        A[i][j] = (A[i][j] * pk - aik * A[k][j]) / prev;
      }
      A[i][k] = BigInt(0);
    }
    prev = pk;
  }
  return sign > 0 ? A[n - 1][n - 1] : -A[n - 1][n - 1];
}

BigInt det_bareiss_i64(const IntMat& M) {
  size_t n = M.size();
  std::vector<std::vector<BigInt>> B(n, std::vector<BigInt>(n));
  for (size_t i = 0; i < n; ++i)
    for (size_t j = 0; j < n; ++j) B[i][j] = BigInt(M[i][j]);
  return det_bareiss_bigint(B);
}

RatVec solve_gauss_rat(const RatMat& A, const RatVec& b) {
  size_t n = A.size();
  RatMat M(n, RatVec(n + 1));
  for (size_t i = 0; i < n; ++i) {
    for (size_t j = 0; j < n; ++j) M[i][j] = A[i][j];
    M[i][n] = b[i];
  }
  for (size_t col = 0; col < n; ++col) {
    size_t piv = n;
    for (size_t r = col; r < n; ++r) {
      if (!M[r][col].is_zero()) {
        piv = r;
        break;
      }
    }
    if (piv == n) throw std::runtime_error("Singular matrix in solve_gauss_rat");
    if (piv != col) std::swap(M[col], M[piv]);
    BigRat pv = M[col][col];
    for (size_t j = col; j <= n; ++j) M[col][j] = M[col][j] / pv;
    for (size_t r = 0; r < n; ++r) {
      if (r != col && !M[r][col].is_zero()) {
        BigRat fac = M[r][col];
        for (size_t j = col; j <= n; ++j) M[r][j] -= fac * M[col][j];
      }
    }
  }
  RatVec x(n);
  for (size_t i = 0; i < n; ++i) x[i] = M[i][n];
  return x;
}

struct UtduResult {
  RatMat U;
  RatVec D;
  BigRat det;
};

UtduResult utdu_pd(const RatMat& G) {
  size_t n = G.size();
  for (size_t i = 0; i < n; ++i) {
    for (size_t j = 0; j < n; ++j) {
      if (G[i][j] != G[j][i]) throw std::runtime_error("Asymmetric matrix in utdu_pd");
    }
  }
  RatMat A = G;
  RatMat U(n, RatVec(n, BigRat(0)));
  for (size_t i = 0; i < n; ++i) U[i][i] = BigRat(1);
  RatVec D(n, BigRat(0));
  BigRat det(1);
  for (size_t i = 0; i < n; ++i) {
    BigRat di = A[i][i];
    if (di <= BigRat(0)) throw std::runtime_error("Matrix not positive definite in utdu_pd");
    D[i] = di;
    det *= di;
    for (size_t j = i + 1; j < n; ++j) U[i][j] = A[i][j] / di;
    for (size_t r = i + 1; r < n; ++r) {
      BigRat uir = U[i][r];
      if (uir.is_zero()) continue;
      BigRat duir = di * uir;
      for (size_t c = r; c < n; ++c) {
        if (!U[i][c].is_zero()) {
          BigRat val = A[r][c] - duir * U[i][c];
          A[r][c] = val;
          A[c][r] = val;
        }
      }
    }
  }
  return {std::move(U), std::move(D), std::move(det)};
}

IntMat invert_unimodular(const IntMat& T) {
  size_t n = T.size();
  if (det_bareiss_i64(T).abs_val() != BigInt(1)) {
    throw std::runtime_error("Non-unimodular matrix in invert_unimodular");
  }
  RatMat M(n, RatVec(2 * n, BigRat(0)));
  for (size_t i = 0; i < n; ++i) {
    for (size_t j = 0; j < n; ++j) M[i][j] = BigRat(T[i][j]);
    M[i][n + i] = BigRat(1);
  }
  for (size_t col = 0; col < n; ++col) {
    size_t piv = col;
    while (piv < n && M[piv][col].is_zero()) ++piv;
    if (piv != col) std::swap(M[col], M[piv]);
    BigRat pv = M[col][col];
    for (size_t j = col; j < 2 * n; ++j) M[col][j] = M[col][j] / pv;
    for (size_t r = 0; r < n; ++r) {
      if (r != col && !M[r][col].is_zero()) {
        BigRat fac = M[r][col];
        for (size_t j = col; j < 2 * n; ++j) M[r][j] -= fac * M[col][j];
      }
    }
  }
  IntMat inv(n, IntVec(n, 0));
  for (size_t i = 0; i < n; ++i) {
    for (size_t j = 0; j < n; ++j) {
      if (M[i][n + j].den != BigInt(1)) throw std::runtime_error("Inverse not integral");
      inv[i][j] = M[i][n + j].num.to_i64();
    }
  }
  return inv;
}

class ExactFP {
  size_t n_;
  RatMat G_;
  IntMat T_, T_inv_;
  RatMat G_red_;
  UtduResult utdu_;

  static RatMat cong_transform(const RatMat& G, const IntMat& T) {
    size_t n = G.size();
    RatMat GT(n, RatVec(n, BigRat(0)));
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j)
        for (size_t m = 0; m < n; ++m) GT[i][j] += G[i][m] * BigRat(T[m][j]);
    RatMat R(n, RatVec(n, BigRat(0)));
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j)
        for (size_t m = 0; m < n; ++m) R[i][j] += BigRat(T[m][i]) * GT[m][j];
    return R;
  }

  void run_exact_lll() {
    T_.assign(n_, IntVec(n_, 0));
    for (size_t i = 0; i < n_; ++i) T_[i][i] = 1;
    G_red_ = G_;

    auto gso = [&](const RatMat& Gc, RatMat& mu, RatVec& B) {
      mu.assign(n_, RatVec(n_, BigRat(0)));
      B.assign(n_, BigRat(0));
      for (size_t i = 0; i < n_; ++i) {
        for (size_t j = 0; j < i; ++j) {
          BigRat s = Gc[i][j];
          for (size_t m = 0; m < j; ++m) s -= mu[i][m] * mu[j][m] * B[m];
          mu[i][j] = s / B[j];
        }
        BigRat bn = Gc[i][i];
        for (size_t m = 0; m < i; ++m) bn -= mu[i][m] * mu[i][m] * B[m];
        B[i] = bn;
      }
    };

    RatMat mu;
    RatVec B;
    gso(G_red_, mu, B);
    size_t k = 1;
    BigRat lovasz(BigInt(3), BigInt(4));
    for (int iter = 0; k < n_ && iter < 400; ++iter) {
      for (size_t jj = k; jj-- > 0;) {
        int64_t q = mu[k][jj].round_nearest().to_i64();
        if (q != 0) {
          for (size_t r = 0; r < n_; ++r) T_[r][k] -= q * T_[r][jj];
          G_red_ = cong_transform(G_, T_);
          gso(G_red_, mu, B);
        }
      }
      if (B[k] >= (lovasz - mu[k][k - 1] * mu[k][k - 1]) * B[k - 1]) {
        ++k;
      } else {
        for (size_t r = 0; r < n_; ++r) std::swap(T_[r][k], T_[r][k - 1]);
        G_red_ = cong_transform(G_, T_);
        gso(G_red_, mu, B);
        k = (k > 1) ? (k - 1) : 1;
      }
    }
    T_inv_ = invert_unimodular(T_);
  }

  static std::pair<int64_t, int64_t> interval_bounds(const BigRat& shift,
                                                     const BigRat& r_over_d,
                                                     bool strict) {
    if (r_over_d < BigRat(0)) return {1, 0};
    BigInt D = shift.den * r_over_d.den;
    BigInt S = shift.num * r_over_d.den;
    BigInt K = r_over_d.num * r_over_d.den * shift.den * shift.den;
    BigInt m(0);
    if (strict) {
      if (K <= BigInt(0)) return {1, 0};
      m = BigInt::isqrt(K - BigInt(1));
    } else {
      m = BigInt::isqrt(K);
    }
    int64_t lo = BigInt::ceil_div(-m - S, D).to_i64();
    int64_t hi = BigInt::floor_div(m - S, D).to_i64();
    return {lo, hi};
  }

 public:
  explicit ExactFP(const RatMat& G) : n_(G.size()), G_(G) {
    UtduResult base_u = utdu_pd(G_);
    run_exact_lll();
    utdu_ = utdu_pd(G_red_);
    if (utdu_.det != base_u.det) throw std::runtime_error("Det changed under LLL");
  }

  const BigRat& det_G() const { return utdu_.det; }

  std::vector<std::pair<IntVec, BigRat>> enumerate_shifted(const RatVec& target_orig,
                                                           const BigRat& bound_sq,
                                                           bool strict) const {
    RatVec t_red(n_, BigRat(0));
    for (size_t i = 0; i < n_; ++i)
      for (size_t j = 0; j < n_; ++j) t_red[i] += BigRat(T_inv_[i][j]) * target_orig[j];

    std::vector<std::pair<IntVec, BigRat>> out;
    IntVec y(n_, 0);

    std::function<void(size_t, const BigRat&)> dfs = [&](size_t k, const BigRat& rem) {
      BigRat shift = -t_red[k];
      for (size_t j = k + 1; j < n_; ++j) {
        if (!utdu_.U[k][j].is_zero()) shift += utdu_.U[k][j] * (BigRat(y[j]) - t_red[j]);
      }
      auto [lo, hi] = interval_bounds(shift, rem / utdu_.D[k], strict);
      const BigRat& dk = utdu_.D[k];
      if (k == 0) {
        for (int64_t zk = lo; zk <= hi; ++zk) {
          BigRat val = BigRat(zk) + shift;
          BigRat d2 = bound_sq - rem + dk * val * val;
          if (strict ? (d2 < bound_sq) : (d2 <= bound_sq)) {
            y[0] = zk;
            IntVec z_orig(n_, 0);
            for (size_t r = 0; r < n_; ++r)
              for (size_t c = 0; c < n_; ++c) z_orig[r] += T_[r][c] * y[c];
            out.emplace_back(std::move(z_orig), d2);
          }
        }
        return;
      }
      for (int64_t zk = lo; zk <= hi; ++zk) {
        BigRat val = BigRat(zk) + shift;
        BigRat nrem = rem - dk * val * val;
        if (strict ? (nrem > BigRat(0)) : (nrem >= BigRat(0))) {
          y[k] = zk;
          dfs(k - 1, nrem);
        }
      }
    };

    dfs(n_ - 1, bound_sq);
    return out;
  }

  std::pair<BigRat, size_t> shortest_vectors() const {
    BigRat bound = G_red_[0][0];
    for (size_t i = 1; i < n_; ++i)
      if (G_red_[i][i] < bound) bound = G_red_[i][i];
    auto pts = enumerate_shifted(RatVec(n_, BigRat(0)), bound, false);
    bool has = false;
    BigRat best(0);
    size_t count = 0;
    for (const auto& [_, d2] : pts) {
      if (d2 <= BigRat(0)) continue;
      if (!has || d2 < best) {
        best = d2;
        count = 1;
        has = true;
      } else if (d2 == best) {
        ++count;
      }
    }
    if (!has) throw std::runtime_error("No shortest vector found");
    return {best, count};
  }

  BigRat closest_vector_dist_sq(const RatVec& target_orig) const {
    RatVec t_red(n_, BigRat(0));
    for (size_t i = 0; i < n_; ++i)
      for (size_t j = 0; j < n_; ++j) t_red[i] += BigRat(T_inv_[i][j]) * target_orig[j];
    IntVec yb(n_, 0);
    for (size_t k = n_; k-- > 0;) {
      BigRat s = t_red[k];
      for (size_t j = k + 1; j < n_; ++j) s -= utdu_.U[k][j] * (BigRat(yb[j]) - t_red[j]);
      yb[k] = s.round_nearest().to_i64();
    }
    RatVec diff(n_);
    for (size_t k = 0; k < n_; ++k) diff[k] = BigRat(yb[k]) - t_red[k];
    BigRat bound(0);
    for (size_t k = 0; k < n_; ++k) {
      BigRat v = diff[k];
      for (size_t j = k + 1; j < n_; ++j) v += utdu_.U[k][j] * diff[j];
      bound += utdu_.D[k] * v * v;
    }
    auto pts = enumerate_shifted(target_orig, bound, false);
    BigRat best = pts.front().second;
    for (const auto& [_, d2] : pts)
      if (d2 < best) best = d2;
    return best;
  }
};

// ============================================================================
// 4. Exact Orbit Certificate & Garber 7D Certifiers
// ============================================================================

std::pair<RatVec, BigRat> circumcenter_y_exact(const IntMat& G_int,
                                               int64_t G_den,
                                               int64_t M_s,
                                               const IntMat& simp_y) {
  size_t n = G_int.size();
  const IntVec& y0 = simp_y[0];
  RatMat A(n, RatVec(n));
  RatVec b(n);
  for (size_t k = 1; k <= n; ++k) {
    IntVec uk(n);
    for (size_t i = 0; i < n; ++i) uk[i] = simp_y[k][i] - y0[i];
    std::vector<BigInt> Guk(n, BigInt(0));
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j) Guk[i] = Guk[i] + BigInt(G_int[i][j]) * BigInt(uk[j]);
    BigInt rhs_k(0);
    for (size_t i = 0; i < n; ++i) {
      A[k - 1][i] = BigRat(BigInt(2) * Guk[i]);
      rhs_k = rhs_k + BigInt(uk[i]) * Guk[i];
    }
    b[k - 1] = BigRat(rhs_k);
  }
  RatVec c_u = solve_gauss_rat(A, b);
  RatVec c_x(n);
  for (size_t i = 0; i < n; ++i) c_x[i] = (BigRat(y0[i]) + c_u[i]) / BigRat(M_s);

  BigRat quad(0);
  for (size_t i = 0; i < n; ++i) {
    if (c_u[i].is_zero()) continue;
    quad += c_u[i] * c_u[i] * BigRat(G_int[i][i]);
    for (size_t j = i + 1; j < n; ++j) {
      if (!c_u[j].is_zero()) quad += BigRat(2) * c_u[i] * c_u[j] * BigRat(G_int[i][j]);
    }
  }
  BigRat R2 = quad / BigRat(BigInt(G_den) * BigInt(M_s) * BigInt(M_s));
  return {c_x, R2};
}

std::pair<std::vector<BigInt>, BigInt> facet_hyperplane_exact(const IntMat& fverts,
                                                              const IntVec& opp) {
  size_t n = opp.size();
  const IntVec& u0 = fverts[0];
  RatMat M(n - 1, RatVec(n));
  for (size_t j = 1; j < n; ++j)
    for (size_t c = 0; c < n; ++c) M[j - 1][c] = BigRat(fverts[j][c] - u0[c]);

  std::vector<size_t> piv_cols;
  size_t r = 0;
  for (size_t col = 0; col < n && r < n - 1; ++col) {
    size_t piv = n - 1;
    for (size_t rr = r; rr < n - 1; ++rr) {
      if (!M[rr][col].is_zero()) {
        piv = rr;
        break;
      }
    }
    if (piv == n - 1) continue;
    if (piv != r) std::swap(M[r], M[piv]);
    BigRat pv = M[r][col];
    for (size_t j = col; j < n; ++j) M[r][j] = M[r][j] / pv;
    for (size_t rr = 0; rr < n - 1; ++rr) {
      if (rr != r && !M[rr][col].is_zero()) {
        BigRat fac = M[rr][col];
        for (size_t j = col; j < n; ++j) M[rr][j] -= fac * M[r][j];
      }
    }
    piv_cols.push_back(col);
    ++r;
  }
  if (piv_cols.size() != n - 1) throw std::runtime_error("Degenerate facet rank < n-1");

  std::set<size_t> pset(piv_cols.begin(), piv_cols.end());
  size_t free_col = 0;
  while (pset.count(free_col)) ++free_col;

  RatVec vq(n, BigRat(0));
  vq[free_col] = BigRat(1);
  for (size_t i = 0; i < n - 1; ++i) vq[piv_cols[i]] = -M[i][free_col];

  BigInt cd(1);
  for (const auto& x : vq) cd = BigInt::lcm(cd, x.den);
  std::vector<BigInt> a(n);
  BigInt g(0);
  for (size_t c = 0; c < n; ++c) {
    a[c] = (vq[c] * BigRat(cd)).num;
    g = BigInt::gcd(g, a[c]);
  }
  if (g > BigInt(1)) {
    for (size_t c = 0; c < n; ++c) a[c] = a[c] / g;
  }

  auto dot_a = [&](const IntVec& v) {
    BigInt s(0);
    for (size_t c = 0; c < n; ++c) s = s + a[c] * BigInt(v[c]);
    return s;
  };
  BigInt b = dot_a(u0);
  for (size_t j = 1; j < n; ++j) {
    if (dot_a(fverts[j]) != b) throw std::runtime_error("Facet normal non-orthogonal");
  }
  BigInt opp_val = dot_a(opp);
  if (opp_val == b) throw std::runtime_error("Opposite vertex on facet hyperplane");
  if (opp_val > b) {
    for (auto& v : a) v = -v;
    b = -b;
  }
  return {a, b};
}

BigRat theta_sq_over_pi_pow_exact(size_t n, size_t N, const BigRat& R2, const BigRat& det_G) {
  BigRat vn_sq_rat;
  if (n % 2 == 0) {
    size_t k = n / 2;
    BigInt fk(1);
    for (size_t i = 2; i <= k; ++i) fk = fk * BigInt(static_cast<int64_t>(i));
    vn_sq_rat = BigRat(BigInt(1), fk * fk);
  } else {
    size_t k = (n - 1) / 2;
    BigInt df(1);
    for (size_t m = 1; m <= n; m += 2) df = df * BigInt(static_cast<int64_t>(m));
    BigInt num = BigInt(4);
    for (size_t i = 0; i < k; ++i) num = num * BigInt(4);
    vn_sq_rat = BigRat(num, df * df);
  }
  BigInt N_bi(static_cast<int64_t>(N));
  return BigRat(N_bi * N_bi) * vn_sq_rat * R2.pow_u(n) / det_G;
}

struct OrbitCertMetrics {
  size_t dim = 0;
  size_t num_sites = 0;
  bool strictly_nonlattice = false;
  BigRat det_G;
  BigRat R_cov2;
  BigRat lambda1_2;
  BigRat gamma2;
  BigRat theta_sq_pi;
  size_t kissing_lat = 0;
};

int64_t mod_pos_i64(int64_t a, int64_t m) {
  int64_t r = a % m;
  return r < 0 ? r + m : r;
}

OrbitCertMetrics verify_orbit_cert(const Json& data) {
  std::string ctype = data.at("certificate_type").sval;
  bool is_per = (ctype == "periodic_symmetry_orbit_facet_closed");
  if (!is_per && ctype != "symmetry_orbit_facet_closed") {
    throw std::runtime_error("Unsupported certificate_type: " + ctype);
  }

  int64_t G_den = data.at("G_den").as_i64();
  if (G_den <= 0) throw std::runtime_error("G_den <= 0");
  const auto& G_arr = data.at("G_num").arr;
  size_t n = G_arr.size();
  IntMat G_int(n, IntVec(n, 0));
  RatMat G(n, RatVec(n));
  for (size_t i = 0; i < n; ++i) {
    for (size_t j = 0; j < n; ++j) {
      G_int[i][j] = G_arr[i].arr[j].as_i64();
      G[i][j] = BigRat(BigInt(G_int[i][j]), BigInt(G_den));
    }
  }

  ExactFP fp(G);
  BigRat det_G = fp.det_G();

  int64_t M_s = 1;
  size_t N = 1;
  IntMat shifts_y(1, IntVec(n, 0));
  std::set<IntVec> shift_residues;
  RatMat shifts_q;
  bool nonlat = false;

  if (is_per) {
    M_s = data.at("shifts_den").as_i64();
    if (M_s <= 0) throw std::runtime_error("shifts_den <= 0");
    const auto& s_arr = data.at("shifts_num").arr;
    N = s_arr.size();
    if (N < 2) throw std::runtime_error("Periodic cert requires N >= 2");
    shifts_y.assign(N, IntVec(n, 0));
    shifts_q.assign(N, RatVec(n));
    for (size_t j = 0; j < N; ++j) {
      IntVec res(n);
      for (size_t c = 0; c < n; ++c) {
        shifts_y[j][c] = s_arr[j].arr[c].as_i64();
        res[c] = mod_pos_i64(shifts_y[j][c], M_s);
        shifts_q[j][c] = BigRat(BigInt(shifts_y[j][c]), BigInt(M_s));
      }
      if (!shift_residues.insert(res).second) throw std::runtime_error("Duplicate shift mod Z^n");
    }
    for (const auto& r1 : shift_residues) {
      for (const auto& r2 : shift_residues) {
        IntVec diff(n);
        for (size_t c = 0; c < n; ++c) diff[c] = mod_pos_i64(r1[c] - r2[c], M_s);
        if (!shift_residues.count(diff)) {
          nonlat = true;
          break;
        }
      }
      if (nonlat) break;
    }
    if (!nonlat) throw std::runtime_error("Point set is a LATTICE (closed under subtraction)");
  } else {
    shift_residues.insert(IntVec(n, 0));
    shifts_q.assign(1, RatVec(n, BigRat(0)));
  }

  auto [lam_lat_2, kiss_lat] = fp.shortest_vectors();
  BigRat lam1_2 = lam_lat_2;
  for (size_t j = 0; j < N; ++j) {
    for (size_t k = j + 1; k < N; ++k) {
      RatVec dq(n);
      for (size_t c = 0; c < n; ++c) dq[c] = shifts_q[k][c] - shifts_q[j][c];
      BigRat d2 = fp.closest_vector_dist_sq(dq);
      if (d2 <= BigRat(0)) throw std::runtime_error("Zero coset separation");
      if (d2 < lam1_2) lam1_2 = d2;
    }
  }

  const auto& orbs = data.at("polytope_orbits").arr;
  if (orbs.empty()) throw std::runtime_error("Empty polytope_orbits");
  size_t num_orbits = orbs.size();

  std::string v_field = is_per ? "vertices_y" : "vertices_z";
  std::string t_field = is_per ? "triangulation_y" : "triangulation_z";
  std::string w_field = is_per ? "witness_w_y" : "witness_t";

  std::vector<IntMat> orbit_verts(num_orbits);
  RatVec orbit_R2s(num_orbits);
  using FacetHyp = std::pair<std::vector<BigInt>, BigInt>;
  std::vector<std::map<std::set<IntVec>, FacetHyp>> orbit_facets(num_orbits);

  for (size_t oi = 0; oi < num_orbits; ++oi) {
    const Json& orb = orbs[oi];
    const auto& raw_v = orb.at(v_field).arr;
    if (raw_v.size() < n + 1) throw std::runtime_error("Orbit has < n+1 vertices");
    IntMat verts(raw_v.size(), IntVec(n));
    std::set<IntVec> vset;
    for (size_t vi = 0; vi < raw_v.size(); ++vi) {
      IntVec res(n);
      for (size_t c = 0; c < n; ++c) {
        verts[vi][c] = raw_v[vi].arr[c].as_i64();
        res[c] = mod_pos_i64(verts[vi][c], M_s);
      }
      if (!shift_residues.count(res)) throw std::runtime_error("Vertex not in periodic set P");
      if (!vset.insert(verts[vi]).second) throw std::runtime_error("Duplicate vertex in orbit");
    }

    const auto& triang = orb.at(t_field).arr;
    if (triang.empty()) throw std::runtime_error("Empty triangulation");
    IntMat first_s(n + 1, IntVec(n));
    for (size_t k = 0; k <= n; ++k)
      for (size_t c = 0; c < n; ++c) first_s[k][c] = triang[0].arr[k].arr[c].as_i64();

    auto [c_i, R2_i] = circumcenter_y_exact(G_int, G_den, M_s, first_s);

    // Maximal empty-sphere check across ALL N sites
    std::set<IntVec> on_sphere;
    for (size_t j = 0; j < N; ++j) {
      RatVec tj(n);
      for (size_t c = 0; c < n; ++c) tj[c] = c_i[c] - shifts_q[j][c];
      auto pts = fp.enumerate_shifted(tj, R2_i, false);
      for (const auto& [zt, d2] : pts) {
        if (d2 < R2_i) throw std::runtime_error("Empty-sphere violation detected");
        IntVec ypt(n);
        for (size_t c = 0; c < n; ++c) ypt[c] = M_s * zt[c] + shifts_y[j][c];
        on_sphere.insert(std::move(ypt));
      }
    }
    if (on_sphere != vset) throw std::runtime_error("Circumsphere vertex-set mismatch");

    // Oriented (n-1)-simplex boundary cancellation
    std::set<IntMat> seen_tri;
    std::map<IntMat, std::vector<std::pair<int, IntVec>>> facet_inc;
    std::set<IntVec> used_verts;

    for (const auto& rs : triang) {
      if (rs.arr.size() != n + 1) throw std::runtime_error("Bad simplex length");
      IntMat sv(n + 1, IntVec(n));
      for (size_t k = 0; k <= n; ++k) {
        for (size_t c = 0; c < n; ++c) sv[k][c] = rs.arr[k].arr[c].as_i64();
        if (!vset.count(sv[k])) throw std::runtime_error("Simplex vertex not in orbit");
        used_verts.insert(sv[k]);
      }
      IntMat edges(n, IntVec(n));
      for (size_t r = 0; r < n; ++r)
        for (size_t j = 1; j <= n; ++j) edges[r][j - 1] = sv[j][r] - sv[0][r];
      BigInt d = det_bareiss_i64(edges);
      if (d.is_zero()) throw std::runtime_error("Degenerate simplex");
      if (d.sign < 0) std::swap(sv[0], sv[1]);

      IntMat sk = sv;
      std::sort(sk.begin(), sk.end());
      if (!seen_tri.insert(sk).second) throw std::runtime_error("Duplicate simplex");

      for (size_t j = 0; j <= n; ++j) {
        IntMat fv;
        fv.reserve(n);
        for (size_t m = 0; m <= n; ++m)
          if (m != j) fv.push_back(sv[m]);
        int psign = 1;
        for (size_t a = 0; a < n; ++a) {
          for (size_t b = a + 1; b < n; ++b) {
            if (fv[b] < fv[a]) {
              std::swap(fv[a], fv[b]);
              psign = -psign;
            }
          }
        }
        int orient = ((j & 1) ? -1 : 1) * psign;
        facet_inc[fv].emplace_back(orient, sv[j]);
      }
    }
    if (used_verts != vset) throw std::runtime_error("Triangulation omits vertices");

    for (const auto& [fkey, inc] : facet_inc) {
      if (inc.size() == 2) {
        if (inc[0].first + inc[1].first != 0) throw std::runtime_error("Internal facet sign mismatch");
        continue;
      }
      if (inc.size() != 1) throw std::runtime_error("Non-manifold facet incidence");
      auto [a, b] = facet_hyperplane_exact(fkey, inc[0].second);
      std::set<IntVec> F_set;
      for (const auto& v : verts) {
        BigInt val(0);
        for (size_t c = 0; c < n; ++c) val = val + a[c] * BigInt(v[c]);
        if (val > b) throw std::runtime_error("Boundary simplex violates supporting hyperplane");
        if (val == b) F_set.insert(v);
      }
      auto it = orbit_facets[oi].find(F_set);
      if (it != orbit_facets[oi].end() && it->second != FacetHyp{a, b}) {
        throw std::runtime_error("Inconsistent facet hyperplane");
      }
      orbit_facets[oi][F_set] = {a, b};
    }
    if (orbit_facets[oi].empty()) throw std::runtime_error("Empty boundary");

    orbit_verts[oi] = std::move(verts);
    orbit_R2s[oi] = R2_i;
  }

  // Facet-flip closure
  for (size_t oi = 0; oi < num_orbits; ++oi) {
    const auto& verts = orbit_verts[oi];
    const auto& disc = orbit_facets[oi];
    const auto& raw_f = orbs[oi].at("facets").arr;
    std::map<std::set<IntVec>, const Json*> sub_map;
    for (const auto& fo : raw_f) {
      std::set<IntVec> fs;
      for (const auto& idx_j : fo.at("facet_vertex_indices").arr) {
        fs.insert(verts[static_cast<size_t>(idx_j.as_i64())]);
      }
      sub_map[fs] = &fo;
    }
    for (const auto& [F_set, hyp] : disc) {
      auto it = sub_map.find(F_set);
      if (it == sub_map.end()) throw std::runtime_error("Missing facet witness");
      const Json& fo = *(it->second);
      size_t nbr = static_cast<size_t>(fo.at("neighbor_orbit").as_i64());
      if (nbr >= num_orbits) throw std::runtime_error("Invalid neighbor_orbit");

      IntMat U(n, IntVec(n));
      for (size_t r = 0; r < n; ++r)
        for (size_t c = 0; c < n; ++c) U[r][c] = fo.at("witness_U").arr[r].arr[c].as_i64();
      IntVec w(n);
      for (size_t r = 0; r < n; ++r) w[r] = fo.at(w_field).arr[r].as_i64();

      if (det_bareiss_i64(U).abs_val() != BigInt(1)) throw std::runtime_error("witness_U not unimodular");
      for (size_t i = 0; i < n; ++i) {
        for (size_t j = i; j < n; ++j) {
          BigInt s(0);
          for (size_t r = 0; r < n; ++r)
            for (size_t m = 0; m < n; ++m)
              s = s + BigInt(U[r][i]) * BigInt(G_int[r][m]) * BigInt(U[m][j]);
          if (s != BigInt(G_int[i][j])) throw std::runtime_error("witness_U not G-isometry");
        }
      }
      std::set<IntVec> mapped;
      for (const auto& res : shift_residues) {
        IntVec img(n);
        for (size_t i = 0; i < n; ++i) {
          int64_t s = w[i];
          for (size_t c = 0; c < n; ++c) s += U[i][c] * res[c];
          img[i] = mod_pos_i64(s, M_s);
        }
        mapped.insert(std::move(img));
      }
      if (mapped != shift_residues) throw std::runtime_error("Witness does not preserve P");

      const auto& [a, b] = hyp;
      std::set<IntVec> on_hp;
      size_t n_opp = 0;
      for (const auto& y : orbit_verts[nbr]) {
        IntVec yp(n);
        BigInt val(0);
        for (size_t r = 0; r < n; ++r) {
          int64_t s = w[r];
          for (size_t c = 0; c < n; ++c) s += U[r][c] * y[c];
          yp[r] = s;
          val = val + a[r] * BigInt(s);
        }
        if (val < b) throw std::runtime_error("Neighbor not on opposite side");
        if (val == b) on_hp.insert(std::move(yp));
        else ++n_opp;
      }
      if (on_hp != F_set || n_opp == 0) throw std::runtime_error("Witness facet vertex mismatch");
    }
  }

  BigRat R_cov2 = orbit_R2s[0];
  for (const auto& r2 : orbit_R2s)
    if (r2 > R_cov2) R_cov2 = r2;
  BigRat gamma2 = BigRat(4) * R_cov2 / lam1_2;
  BigRat theta_sq_pi = theta_sq_over_pi_pow_exact(n, N, R_cov2, det_G);
  return {n, N, nonlat, det_G, R_cov2, lam1_2, gamma2, theta_sq_pi, kiss_lat};
}

void verify_Q7c_secondary_cone_cpp(const Json& q7c_data) {
  IntMat Q7c(7, IntVec(7));
  for (size_t i = 0; i < 7; ++i)
    for (size_t j = 0; j < 7; ++j) Q7c[i][j] = q7c_data.at("G_num").arr[i].arr[j].as_i64();

  const Json& dual = q7c_data.at("secondary_cone_exact_dual");
  const auto& d_orbs = dual.at("deep_orbits").arr;
  RatVec weights(d_orbs.size());
  for (size_t k = 0; k < d_orbs.size(); ++k) {
    weights[k] = BigRat::from_str(d_orbs[k].at("weight_exact").sval);
    if (weights[k] <= BigRat(0)) throw std::runtime_error("Non-positive dual weight");
  }

  const auto& simps = dual.at("deep_simplices_all").arr;
  const auto& oidxs = dual.at("deep_simplex_orbit_idx").arr;
  if (simps.size() != 2520 || oidxs.size() != 2520) {
    throw std::runtime_error("Expected 2520 deep simplices in Q_7^c");
  }

  std::set<IntMat> seen;
  RatMat P_L(7, RatVec(7, BigRat(0)));
  BigRat C_L(0);

  for (size_t idx = 0; idx < 2520; ++idx) {
    IntMat verts(8, IntVec(7));
    for (size_t v = 0; v < 8; ++v)
      for (size_t c = 0; c < 7; ++c) verts[v][c] = simps[idx].arr[v].arr[c].as_i64();
    std::sort(verts.begin(), verts.end());
    IntMat tkey(8, IntVec(7));
    for (size_t v = 0; v < 8; ++v)
      for (size_t c = 0; c < 7; ++c) tkey[v][c] = verts[v][c] - verts[0][c];
    if (!seen.insert(tkey).second) throw std::runtime_error("Duplicate deep simplex");

    IntMat V(7, IntVec(7));
    for (size_t r = 0; r < 7; ++r)
      for (size_t k = 0; k < 7; ++k) V[r][k] = tkey[k + 1][r];
    if (det_bareiss_i64(V).abs_val() != BigInt(1)) throw std::runtime_error("Non-unimodular deep simplex");

    RatMat VQV(7, RatVec(7, BigRat(0)));
    for (size_t i = 0; i < 7; ++i) {
      for (size_t j = 0; j < 7; ++j) {
        int64_t s = 0;
        for (size_t r = 0; r < 7; ++r)
          for (size_t m = 0; m < 7; ++m) s += V[r][i] * Q7c[r][m] * V[m][j];
        VQV[i][j] = BigRat(s);
      }
    }
    RatMat A2(7, RatVec(7));
    RatVec rhs(7);
    for (size_t i = 0; i < 7; ++i) {
      rhs[i] = VQV[i][i];
      for (size_t j = 0; j < 7; ++j) A2[i][j] = BigRat(2) * VQV[i][j];
    }
    RatVec alpha = solve_gauss_rat(A2, rhs);
    BigRat r2(0);
    for (size_t i = 0; i < 7; ++i)
      for (size_t j = 0; j < 7; ++j) r2 += alpha[i] * VQV[i][j] * alpha[j];
    if (r2 != BigRat(BigInt(15), BigInt(2))) throw std::runtime_error("Deep simplex R^2 != 15/2");

    const BigRat& w = weights[static_cast<size_t>(oidxs[idx].as_i64())];
    C_L += BigRat(4) * w;

    RatMat M_neg(7, RatVec(7));
    for (size_t i = 0; i < 7; ++i)
      for (size_t j = 0; j < 7; ++j)
        M_neg[i][j] = BigRat(4) * w * ((i == j ? alpha[i] : BigRat(0)) - alpha[i] * alpha[j]);

    RatMat VM(7, RatVec(7, BigRat(0)));
    for (size_t r = 0; r < 7; ++r)
      for (size_t j = 0; j < 7; ++j)
        for (size_t k = 0; k < 7; ++k) VM[r][j] += BigRat(V[r][k]) * M_neg[k][j];

    for (size_t r = 0; r < 7; ++r)
      for (size_t c = 0; c < 7; ++c)
        for (size_t k = 0; k < 7; ++k) P_L[r][c] += VM[r][k] * BigRat(V[c][k]);
  }

  if (C_L != BigRat(7)) throw std::runtime_error("C_L != 7");
  UtduResult u_p = utdu_pd(P_L);
  BigRat bound = (C_L / BigRat(7)).pow_u(7) / u_p.det;
  BigRat expected(BigInt(453519616LL), BigInt(170859375LL));
  if (bound != expected) throw std::runtime_error("Secondary-cone bound != 453519616/170859375");
}

BigRat verify_sos_rejection_entry_cpp(const Json& entry, const BigRat& thresh) {
  const auto& ft = entry.at("facet_type").arr;
  if (ft.size() != 7) throw std::runtime_error("Bad facet_type len");
  int64_t sum_x = 0;
  IntVec x_type(7);
  for (size_t i = 0; i < 7; ++i) {
    x_type[i] = ft[i].as_i64();
    sum_x += x_type[i];
  }
  if (sum_x != 2) throw std::runtime_error("Facet type sum != 2");

  IntMat V0(7, IntVec(7, 0));
  for (size_t i = 0; i < 7; ++i) V0[i][i] = 1;
  IntMat Vx(7, IntVec(7, 0));
  for (size_t j = 1; j < 7; ++j) {
    Vx[0][j - 1] = -1;
    Vx[j][j - 1] = 1;
  }
  for (size_t r = 0; r < 7; ++r) Vx[r][6] = x_type[r] - (r == 0 ? 1 : 0);
  std::vector<IntMat> V_pair = {V0, Vx};

  const auto& sos_list = entry.at("sos_N_list").arr;
  if (sos_list.size() != 2) throw std::runtime_error("Expected 2 SOS matrices");

  RatMat P_q(7, RatVec(7, BigRat(0)));
  BigRat C_q(0);

  for (size_t sidx = 0; sidx < 2; ++sidx) {
    const Json& sos = sos_list[sidx];
    BigInt den3 = sos.at("denom_cubed").as_bigint();
    if (den3 <= BigInt(0)) throw std::runtime_error("denom_cubed <= 0");
    const auto& ws = sos.at("weights").arr;
    const auto& us = sos.at("vectors").arr;
    if (ws.empty() || ws.size() != us.size()) throw std::runtime_error("Bad SOS arrays");

    std::vector<std::vector<BigInt>> N_int(8, std::vector<BigInt>(8, BigInt(0)));
    for (size_t k = 0; k < ws.size(); ++k) {
      BigInt w = ws[k].as_bigint();
      if (w <= BigInt(0)) throw std::runtime_error("Non-positive SOS weight");
      if (us[k].arr.size() != 8) throw std::runtime_error("Bad SOS vector len");
      std::vector<BigInt> u(8);
      for (size_t r = 0; r < 8; ++r) u[r] = us[k].arr[r].as_bigint();
      for (size_t r = 0; r < 8; ++r) {
        BigInt wu = w * u[r];
        for (size_t c = 0; c < 8; ++c) N_int[r][c] = N_int[r][c] + wu * u[c];
      }
    }

    C_q += BigRat(BigInt(4) * N_int[0][0], den3);
    std::vector<std::vector<BigInt>> M_in(7, std::vector<BigInt>(7, BigInt(0)));
    for (size_t i = 0; i < 7; ++i)
      for (size_t j = 0; j < 7; ++j)
        M_in[i][j] = N_int[i + 1][j + 1] + (i == j ? BigInt(2) * N_int[0][i + 1] : BigInt(0));

    const IntMat& V = V_pair[sidx];
    std::vector<std::vector<BigInt>> VM(7, std::vector<BigInt>(7, BigInt(0)));
    for (size_t r = 0; r < 7; ++r)
      for (size_t j = 0; j < 7; ++j)
        for (size_t k = 0; k < 7; ++k) VM[r][j] = VM[r][j] + BigInt(V[r][k]) * M_in[k][j];

    for (size_t r = 0; r < 7; ++r) {
      for (size_t c = 0; c < 7; ++c) {
        BigInt val(0);
        for (size_t k = 0; k < 7; ++k) val = val + VM[r][k] * BigInt(V[c][k]);
        P_q[r][c] -= BigRat(val, den3);
      }
    }
  }

  if (C_q <= BigRat(0)) throw std::runtime_error("C_q <= 0");
  UtduResult up = utdu_pd(P_q);
  BigRat ub = (C_q / BigRat(7)).pow_u(7) / up.det;
  if (ub >= thresh) throw std::runtime_error("SOS upper bound does not refute threshold");
  return ub;
}

void expect_fail_cpp(const std::string& label, const std::function<void()>& fn) {
  bool failed = false;
  try {
    fn();
  } catch (const std::exception& e) {
    failed = true;
    std::cout << "  [TAMPER REJECTED OK] " << label << ": " << e.what() << "\n";
  }
  if (!failed) {
    throw std::runtime_error("ADVERSARIAL TAMPER NOT DETECTED: " + label);
  }
}

struct Witness650Result {
  size_t num_simplices = 0;
  size_t num_shared_facets = 0;
  size_t num_facet_types = 0;
  BigRat det_Q{0};
};

Witness650Result verify_650simplex_witness_cpp(const Json& wj, const BigRat& thresh7) {
  BigInt Qd = wj.at("Q_witness_den").as_bigint();
  if (Qd <= BigInt(0)) throw std::runtime_error("Witness Q_witness_den <= 0");
  RatMat Qw(7, RatVec(7));
  for (size_t i = 0; i < 7; ++i) {
    for (size_t j = 0; j < 7; ++j) {
      Qw[i][j] = BigRat(wj.at("Q_witness_num").arr[i].arr[j].as_bigint(), Qd);
    }
  }
  UtduResult uw = utdu_pd(Qw);
  if (uw.det <= thresh7) throw std::runtime_error("Witness det(Q_witness) <= threshold");

  const auto& sw = wj.at("simplices_z").arr;
  if (sw.size() != 650) throw std::runtime_error("Expected exactly 650 simplices in witness");

  std::set<std::vector<IntVec>> seen_inv_classes;
  std::set<IntVec> canon_edges;
  std::vector<IntMat> frame_invs;
  frame_invs.reserve(sw.size());
  std::map<std::vector<IntVec>, std::vector<IntVec>> facet_inc;

  for (const auto& sj : sw) {
    if (sj.arr.size() != 8) throw std::runtime_error("Witness simplex must have 8 vertices");
    IntMat st(8, IntVec(7));
    std::set<IntVec> mod2_residues;
    for (size_t k = 0; k < 8; ++k) {
      if (sj.arr[k].arr.size() != 7) throw std::runtime_error("Witness vertex dim != 7");
      IntVec res2(7);
      for (size_t c = 0; c < 7; ++c) {
        int64_t val = sj.arr[k].arr[c].as_i64();
        st[k][c] = val;
        res2[c] = ((val % 2) + 2) % 2;
      }
      mod2_residues.insert(std::move(res2));
    }
    // (ii) Garber Def. 5.3 parity axiom: 8 distinct mod-2 residues
    if (mod2_residues.size() != 8) {
      throw std::runtime_error("Witness simplex violates parity axiom (< 8 mod-2 residues)");
    }

    // (i) Distinctness modulo Z^7 translations + central inversion
    IntMat sp = st, sn(8, IntVec(7));
    for (size_t k = 0; k < 8; ++k)
      for (size_t c = 0; c < 7; ++c) sn[k][c] = -st[k][c];
    std::sort(sp.begin(), sp.end());
    std::sort(sn.begin(), sn.end());
    IntVec p0 = sp[0], n0 = sn[0];
    for (size_t k = 0; k < 8; ++k) {
      for (size_t c = 0; c < 7; ++c) {
        sp[k][c] -= p0[c];
        sn[k][c] -= n0[c];
      }
    }
    const IntMat& inv_key = (sp < sn) ? sp : sn;
    if (!seen_inv_classes.insert(inv_key).second) {
      throw std::runtime_error("Duplicate Z^7/inversion-equivalent simplex in witness");
    }

    // Collect canonical +-edges
    for (size_t a = 0; a < 8; ++a) {
      for (size_t b = a + 1; b < 8; ++b) {
        IntVec ep(7), en(7);
        for (size_t c = 0; c < 7; ++c) {
          ep[c] = st[b][c] - st[a][c];
          en[c] = -ep[c];
        }
        canon_edges.insert(ep < en ? ep : en);
      }
    }

    // Unimodularity + exact integer frame inverse
    IntMat edges(7, IntVec(7));
    for (size_t r = 0; r < 7; ++r)
      for (size_t k = 1; k <= 7; ++k) edges[r][k - 1] = st[k][r] - st[0][r];
    frame_invs.push_back(invert_unimodular(edges));

    // Record 7-vertex facets for manifold & facet-type check
    for (size_t drop = 0; drop < 8; ++drop) {
      std::vector<IntVec> fverts;
      fverts.reserve(7);
      for (size_t k = 0; k < 8; ++k)
        if (k != drop) fverts.push_back(st[k]);
      std::sort(fverts.begin(), fverts.end());
      facet_inc[std::move(fverts)].push_back(st[drop]);
    }

    // Exact rational circumradius check R^2(S) <= 1
    RatMat VQV(7, RatVec(7, BigRat(0)));
    for (size_t a = 0; a < 7; ++a) {
      for (size_t b = 0; b < 7; ++b) {
        BigRat s(0);
        for (size_t r = 0; r < 7; ++r)
          for (size_t c = 0; c < 7; ++c)
            s += BigRat(edges[r][a]) * Qw[r][c] * BigRat(edges[c][b]);
        VQV[a][b] = s;
      }
    }
    RatMat A2(7, RatVec(7));
    RatVec rhs(7);
    for (size_t a = 0; a < 7; ++a) {
      rhs[a] = VQV[a][a];
      for (size_t b = 0; b < 7; ++b) A2[a][b] = BigRat(2) * VQV[a][b];
    }
    RatVec al = solve_gauss_rat(A2, rhs);
    BigRat r2s(0);
    for (size_t a = 0; a < 7; ++a)
      for (size_t b = 0; b < 7; ++b) r2s += al[a] * VQV[a][b] * al[b];
    if (r2s > BigRat(1)) throw std::runtime_error("Witness simplex exceeds R^2 <= 1");
  }

  // (iv) Garber Def. 5.3 / Lem. 5.1 inertia-frame norm <= 64 across all frames & edges
  for (const auto& Vinv : frame_invs) {
    for (const auto& e : canon_edges) {
      int64_t sum_u = 0, sum_u2 = 0;
      for (size_t r = 0; r < 7; ++r) {
        int64_t ur = 0;
        for (size_t c = 0; c < 7; ++c) ur += Vinv[r][c] * e[c];
        sum_u += ur;
        sum_u2 += ur * ur;
      }
      if (sum_u * sum_u + sum_u2 > 64) {
        throw std::runtime_error("Witness violates inertia-frame norm <= 64");
      }
    }
  }

  // (iii) Manifoldness (<= 2 simplices per facet) & (v) >= 6 canonical internal facet types
  std::set<IntVec> shared_ftypes;
  size_t n_shared = 0;
  for (const auto& [fverts, opps] : facet_inc) {
    if (opps.size() > 2) {
      throw std::runtime_error("Non-manifold facet (> 2 incident simplices) in witness");
    }
    if (opps.size() == 2) {
      ++n_shared;
      const IntVec& p1 = opps[0];
      const IntVec& p2 = opps[1];
      IntMat Emat(7, IntVec(7));
      for (size_t r = 0; r < 7; ++r)
        for (size_t k = 0; k < 7; ++k) Emat[r][k] = fverts[k][r] - p1[r];
      IntMat Einv = invert_unimodular(Emat);
      IntVec x(7, 0);
      int64_t sx = 0;
      for (size_t r = 0; r < 7; ++r) {
        int64_t val = 0;
        for (size_t c = 0; c < 7; ++c) val += Einv[r][c] * (p2[c] - p1[c]);
        x[r] = val;
        sx += val;
      }
      if (sx != 2) throw std::runtime_error("Shared facet sum(x) != 2");
      std::sort(x.begin(), x.end(), std::greater<int64_t>());
      shared_ftypes.insert(std::move(x));
    }
  }
  if (shared_ftypes.size() < 6) {
    throw std::runtime_error("Witness has < 6 distinct internal shared facet types");
  }
  return {sw.size(), n_shared, shared_ftypes.size(), uw.det};
}

void assert_true(bool cond, const std::string& msg) {
  if (!cond) throw std::runtime_error("Assertion failed: " + msg);
}

}  // namespace

int main(int argc, char** argv) {
  try {
    std::string base_dir = ".";
    if (argc >= 2) base_dir = argv[1];
    std::string certs_dir = base_dir + "/data";

    std::cout << "======================================================================\n";
    std::cout << "VERIFIER V2 (Clean-Room C++20 BigInt/BigRat, Zero Non-Exact Types)\n";
    std::cout << "======================================================================\n";

    // 1. BCC (A_3^*)
    Json bcc_j = load_json_file(certs_dir + "/x25_d3_BCC_A3star_orbit_cert.json");
    OrbitCertMetrics r_bcc = verify_orbit_cert(bcc_j);
    assert_true(r_bcc.det_G == BigRat(BigInt(1), BigInt(4)), "BCC det_G");
    assert_true(r_bcc.R_cov2 == BigRat(BigInt(5), BigInt(16)), "BCC R_cov2");
    assert_true(r_bcc.lambda1_2 == BigRat(BigInt(3), BigInt(4)), "BCC lambda1_2");
    assert_true(r_bcc.gamma2 == BigRat(BigInt(5), BigInt(3)), "BCC gamma2");
    assert_true(r_bcc.theta_sq_pi == BigRat(BigInt(125), BigInt(576)), "BCC theta_sq_pi");
    std::cout << "[PASS] 3D BCC (A_3^*): R^2=" << r_bcc.R_cov2.str()
              << ", l1^2=" << r_bcc.lambda1_2.str()
              << ", gamma^2=" << r_bcc.gamma2.str()
              << ", Theta^2/pi^2=" << r_bcc.theta_sq_pi.str() << "\n";

    // 2. A15 (Pm-3n, 8 sites, x = 1/4)
    Json a15_j = load_json_file(certs_dir + "/x25_d3_A15_orbit_cert.json");
    OrbitCertMetrics r_a15 = verify_orbit_cert(a15_j);
    assert_true(r_a15.strictly_nonlattice, "A15 nonlattice");
    assert_true(r_a15.R_cov2 == BigRat(BigInt(25), BigInt(192)), "A15 R_cov2");
    assert_true(r_a15.lambda1_2 == BigRat(BigInt(1), BigInt(4)), "A15 lambda1_2");
    assert_true(r_a15.gamma2 == BigRat(BigInt(25), BigInt(12)), "A15 gamma2");
    assert_true(r_a15.theta_sq_pi == BigRat(BigInt(15625), BigInt(62208)), "A15 theta_sq_pi");
    assert_true(r_a15.gamma2 > r_bcc.gamma2 && r_a15.theta_sq_pi > r_bcc.theta_sq_pi, "A15 > BCC");
    std::cout << "[PASS] 3D A15 (Pm-3n, x=1/4): R^2=" << r_a15.R_cov2.str()
              << ", l1^2=" << r_a15.lambda1_2.str()
              << ", gamma^2=" << r_a15.gamma2.str()
              << " > 5/3, Theta^2/pi^2=" << r_a15.theta_sq_pi.str() << " > 125/576\n";

    // 3. Weaire-Phelan deformed Pm-3n (x = 6/25 != 1/4)
    Json wp_j = load_json_file(certs_dir + "/x25_d3_WeairePhelan_x6_25_orbit_cert.json");
    OrbitCertMetrics r_wp = verify_orbit_cert(wp_j);
    assert_true(r_wp.strictly_nonlattice, "WP nonlattice");
    assert_true(r_wp.gamma2 > r_a15.gamma2 && r_wp.theta_sq_pi > r_a15.theta_sq_pi, "WP > A15 > BCC");
    std::cout << "[PASS] 3D Weaire-Phelan (Pm-3n, x=6/25): R^2=" << r_wp.R_cov2.str()
              << ", l1^2=" << r_wp.lambda1_2.str()
              << ", gamma^2=" << r_wp.gamma2.str()
              << ", Theta^2/pi^2=" << r_wp.theta_sq_pi.str() << "\n";

    // 4. C15 Laves phase (Fd-3m, 6 sites in primitive FCC cell)
    Json c15_j = load_json_file(certs_dir + "/x25_d3_C15_orbit_cert.json");
    OrbitCertMetrics r_c15 = verify_orbit_cert(c15_j);
    assert_true(r_c15.strictly_nonlattice, "C15 nonlattice");
    assert_true(r_c15.det_G == BigRat(BigInt(1), BigInt(16)), "C15 det_G");
    assert_true(r_c15.R_cov2 == BigRat(BigInt(97), BigInt(1536)), "C15 R_cov2");
    assert_true(r_c15.lambda1_2 == BigRat(BigInt(1), BigInt(8)), "C15 lambda1_2");
    assert_true(r_c15.gamma2 == BigRat(BigInt(97), BigInt(48)), "C15 gamma2");
    assert_true(r_c15.theta_sq_pi == BigRat(BigInt(912673), BigInt(3538944)), "C15 theta_sq_pi");
    assert_true(r_c15.gamma2 > r_bcc.gamma2 && r_c15.theta_sq_pi > r_bcc.theta_sq_pi, "C15 > BCC");
    std::cout << "[PASS] 3D C15 (Fd-3m, 6/24 sites): R^2=" << r_c15.R_cov2.str()
              << ", l1^2=" << r_c15.lambda1_2.str()
              << ", gamma^2=" << r_c15.gamma2.str()
              << " > 5/3, Theta^2/pi^2=" << r_c15.theta_sq_pi.str() << " > 125/576\n";

    // 5. 5D ADS T1 Calibration
    Json ads5_j = load_json_file(certs_dir + "/x25_d5_ADS_T1_gamma_orbit_cert.json");
    OrbitCertMetrics r_ads5 = verify_orbit_cert(ads5_j);
    assert_true(r_ads5.strictly_nonlattice && r_ads5.gamma2 == BigRat(BigInt(81), BigInt(40)), "ADS 5D gamma2");
    BigRat diff_ho5 = r_ads5.gamma2 - BigRat(BigInt(3), BigInt(2));
    assert_true(diff_ho5 > BigRat(0) && (diff_ho5 * diff_ho5) < BigRat(BigInt(13), BigInt(36)), "ADS 5D < Ho5");
    std::cout << "[PASS] 5D ADS T1 Calibration: R^2=" << r_ads5.R_cov2.str()
              << ", l1^2=" << r_ads5.lambda1_2.str()
              << ", gamma^2=" << r_ads5.gamma2.str() << " < gamma_5(Ho_5)^2\n";

    // 5b. 6D ADS T1 Calibrations (arXiv:2609.30513v2)
    Json ads6_th_j = load_json_file(certs_dir + "/x25_d6_ADS_T1_theta_orbit_cert.json");
    OrbitCertMetrics r_ads6_th = verify_orbit_cert(ads6_th_j);
    assert_true(r_ads6_th.strictly_nonlattice, "ADS 6D theta nonlattice");
    assert_true(r_ads6_th.theta_sq_pi < BigRat(BigInt(57), BigInt(10000)), "ADS 6D theta < L6c");
    std::cout << "[PASS] 6D ADS T1 Theta Calibration: R^2=" << r_ads6_th.R_cov2.str()
              << ", Theta^2/pi^6=" << r_ads6_th.theta_sq_pi.str() << " < Theta_6(L_6^c)^2/pi^6\n";

    Json ads6_ga_j = load_json_file(certs_dir + "/x25_d6_ADS_T1_gamma_orbit_cert.json");
    OrbitCertMetrics r_ads6_ga = verify_orbit_cert(ads6_ga_j);
    assert_true(r_ads6_ga.strictly_nonlattice, "ADS 6D gamma nonlattice");
    BigRat lhs_l6pc = r_ads6_ga.gamma2 + BigRat(BigInt(224));
    assert_true((lhs_l6pc * lhs_l6pc) < BigRat(BigInt(51072)), "ADS 6D gamma < L6pc");
    std::cout << "[PASS] 6D ADS T1 Gamma Calibration: R^2=" << r_ads6_ga.R_cov2.str()
              << ", l1^2=" << r_ads6_ga.lambda1_2.str()
              << ", gamma^2=" << r_ads6_ga.gamma2.str() << " < gamma_6(L_6^pc)^2\n";

    // 6. 7D L_7^c (Garber Q_7^c, eq. 1491) + Exact 2,520-Simplex Secondary-Cone Optimality
    Json q7c_j = load_json_file(certs_dir + "/f4_L7c_Q7c_orbit_cert.json");
    OrbitCertMetrics r_q7c = verify_orbit_cert(q7c_j);
    assert_true(r_q7c.det_G == BigRat(BigInt(3543122LL)), "Q7c det");
    assert_true(r_q7c.R_cov2 == BigRat(BigInt(15), BigInt(2)), "Q7c R_cov2");
    assert_true(r_q7c.lambda1_2 == BigRat(BigInt(12)), "Q7c lambda1_2");
    assert_true(r_q7c.kissing_lat == 14, "Q7c kissing");
    assert_true(r_q7c.gamma2 == BigRat(BigInt(5), BigInt(2)), "Q7c gamma2");
    assert_true(r_q7c.theta_sq_pi == BigRat(BigInt(759375LL), BigInt(86806489LL)), "Q7c theta_sq_pi");
    verify_Q7c_secondary_cone_cpp(q7c_j);
    std::cout << "[PASS] 7D L_7^c (Q_7^c): det=" << r_q7c.det_G.str()
              << ", R^2=" << r_q7c.R_cov2.str()
              << ", l1^2=" << r_q7c.lambda1_2.str()
              << ", gamma^2=" << r_q7c.gamma2.str()
              << ", 2520-simplex SC optimality CERTIFIED\n";

    // 7. 7D Garber Step-2 Screen (191 SOS-rejected types out of 214)
    Json step2_j = load_json_file(certs_dir + "/f4_7d_step2_facet_screen_certs.json");
    BigRat thresh7(BigInt(453519616LL), BigInt(170859375LL));
    const auto& rej_arr = step2_j.at("rejected_certificates_7d").arr;
    const auto& acc_arr = step2_j.at("accepted_types_7d").arr;
    assert_true(rej_arr.size() == 191 && acc_arr.size() == 23, "7D Step-2 counts 191 + 23 = 214");
    for (const auto& entry : rej_arr) {
      BigRat ub = verify_sos_rejection_entry_cpp(entry, thresh7);
      assert_true(ub == BigRat::from_str(entry.at("certified_upper_bound_exact").sval), "SOS exact bound match");
    }
    std::cout << "[PASS] 7D Garber Step-2 Screen: 191/214 unimodular facet types exact-SOS rejected (< 453519616/170859375)\n";

    // 8. Required 650-simplex >=6-facet-type 7D witness verification
    Json wj = load_json_file(certs_dir + "/f4_7d_650simplex_6type_witness.json");
    Witness650Result wr = verify_650simplex_witness_cpp(wj, thresh7);
    std::cout << "[PASS] 7D 650-Simplex Witness (" << wr.num_simplices << " distinct classes, "
              << wr.num_shared_facets << " shared facets, " << wr.num_facet_types
              << " facet types, parity/manifold/frame<=64 OK): det(Q_witness) = "
              << wr.det_Q.str() << " > " << thresh7.str() << "\n";

    // 9. Seven Adversarial Tamper Checks
    std::cout << "\n--- Running 7 Adversarial Tamper Checks (V2 C++20) ---\n";
    expect_fail_cpp("Tamper 1a (Non-empty circumsphere: interior point d2 < R2_i)", [&]() {
      Json t = a15_j;
      Json p4;
      p4.kind = Json::kArr;
      for (int c = 0; c < 3; ++c) {
        Json x;
        x.kind = Json::kInt;
        x.ival = BigInt(4);
        p4.arr.push_back(x);
      }
      t.obj["polytope_orbits"].arr[0].obj["vertices_y"].arr[0] = p4;
      t.obj["polytope_orbits"].arr[0].obj["triangulation_y"].arr[0].arr[0] = p4;
      verify_orbit_cert(t);
    });
    expect_fail_cpp("Tamper 1b (Omitted on-sphere vertex)", [&]() {
      Json t = a15_j;
      t.obj["polytope_orbits"].arr[0].obj["vertices_y"].arr.pop_back();
      verify_orbit_cert(t);
    });
    expect_fail_cpp("Tamper 2 (Incomplete triangulation / missing facet)", [&]() {
      Json t = a15_j;
      bool popped = false;
      for (auto& o : t.obj["polytope_orbits"].arr) {
        if (o.obj["triangulation_y"].arr.size() >= 2) {
          o.obj["triangulation_y"].arr.pop_back();
          popped = true;
          break;
        }
      }
      if (!popped) t.obj["polytope_orbits"].arr[0].obj["facets"].arr.pop_back();
      verify_orbit_cert(t);
    });
    expect_fail_cpp("Tamper 3 (Corrupted periodic isometry shift)", [&]() {
      Json t = a15_j;
      auto& w0 = t.obj["polytope_orbits"].arr[0].obj["facets"].arr[0].obj["witness_w_y"].arr[0];
      w0.ival = w0.ival + BigInt(1);
      verify_orbit_cert(t);
    });
    expect_fail_cpp("Tamper 4 (BCC lattice subgroup disguised as non-lattice)", [&]() {
      Json t = a15_j;
      t.obj["shifts_den"].ival = BigInt(2);
      Json z0, z1;
      z0.kind = Json::kArr;
      z1.kind = Json::kArr;
      for (int c = 0; c < 3; ++c) {
        Json a, b;
        a.kind = Json::kInt;
        a.ival = BigInt(0);
        b.kind = Json::kInt;
        b.ival = BigInt(1);
        z0.arr.push_back(a);
        z1.arr.push_back(b);
      }
      t.obj["shifts_num"].arr = {z0, z1};
      verify_orbit_cert(t);
    });
    expect_fail_cpp("Tamper 5 (Negative weight in Garber DDRS SOS matrix)", [&]() {
      Json t = rej_arr[0];
      auto& w0 = t.obj["sos_N_list"].arr[0].obj["weights"].arr[0];
      w0.ival = -w0.ival;
      verify_sos_rejection_entry_cpp(t, thresh7);
    });
    expect_fail_cpp("Tamper 6 (Central-inversion duplicate simplex in 650-simplex witness)", [&]() {
      Json t = wj;
      Json neg_s0 = t.obj["simplices_z"].arr[0];
      for (auto& v : neg_s0.arr)
        for (auto& c : v.arr) c.ival = -c.ival;
      t.obj["simplices_z"].arr[1] = neg_s0;
      verify_650simplex_witness_cpp(t, thresh7);
    });

    std::cout << "\n[V2 PASS] ALL TRACK A (X-25 & F4) CERTIFICATES + 7 ADVERSARIAL TAMPERS VERIFIED IN C++20!\n";
    return 0;
  } catch (const std::exception& e) {
    std::cerr << "[V2 FAIL] " << e.what() << "\n";
    return 1;
  }
}
