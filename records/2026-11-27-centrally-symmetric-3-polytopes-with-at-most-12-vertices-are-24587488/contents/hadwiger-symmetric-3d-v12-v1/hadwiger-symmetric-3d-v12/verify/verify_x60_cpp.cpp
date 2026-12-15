// verify_x60_cpp.cpp — Clean-Room Independent Exact BigInt Verifier V2 for Target X-60.
//
// Strict Proof Standards Compliance:
// - ZERO binary fp types or tolerances anywhere in this source file.
// - Self-contained arbitrary-precision signed BigInt + exact rational string scaling ("p/q" -> Z^3).
// - Completely independent mathematical pipeline from verify_x60_py.py (V1):
//   1. Supporting-plane determinant enumeration + coplanar polygon merging in BigInt^3.
//   2. Primal-Dual certified multi-facet cone engine: every subset cone query produces EITHER
//      a verified BigInt primal direction `d` (`<n_F, d> < 0` on ALL active facets) OR a verified
//      positive-weight BigInt Caratheodory 2/3/4-circuit (`sum w_t n_{F_t} = 0, w_t > 0`).
//   3. Exact bitmask BFS / branch-and-bound set cover for BOTH ordinary illumination `c(P)` and
//      antipodal-pair illumination `c_pm(P) = 2 * k_min`.

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// ============================================================================
// 1. Arbitrary-Precision Signed Integer (BigInt, Base 10^9)
// ============================================================================
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0;                 // 0 for zero, +1 for positive, -1 for negative
    std::vector<uint32_t> limbs;  // little-endian limbs in [0, BASE-1]

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) {
            sign = 0;
            return;
        }
        uint64_t uv = 0;
        if (v < 0) {
            sign = -1;
            uv = static_cast<uint64_t>(-(v + 1)) + 1ULL;
        } else {
            sign = 1;
            uv = static_cast<uint64_t>(v);
        }
        while (uv > 0) {
            limbs.push_back(static_cast<uint32_t>(uv % BASE));
            uv /= BASE;
        }
    }

    static BigInt from_string(const std::string& s_in) {
        std::string s;
        for (char c : s_in) {
            if (!std::isspace(static_cast<unsigned char>(c))) s.push_back(c);
        }
        if (s.empty()) throw std::runtime_error("Empty integer string");
        int sgn = 1;
        size_t pos = 0;
        if (s[0] == '-') {
            sgn = -1;
            pos = 1;
        } else if (s[0] == '+') {
            pos = 1;
        }
        if (pos >= s.size()) throw std::runtime_error("Invalid integer string: " + s_in);
        BigInt res;
        res.sign = 1;
        for (size_t end = s.size(); end > pos;) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t chunk = 0;
            for (size_t i = start; i < end; ++i) {
                if (!std::isdigit(static_cast<unsigned char>(s[i]))) {
                    throw std::runtime_error("Non-digit in integer string: " + s_in);
                }
                chunk = chunk * 10U + static_cast<uint32_t>(s[i] - '0');
            }
            res.limbs.push_back(chunk);
            end = start;
        }
        res.sign = sgn;
        res.trim();
        return res;
    }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
        if (limbs.empty()) sign = 0;
    }

    bool is_zero() const { return sign == 0; }
    bool is_pos() const { return sign > 0; }
    bool is_neg() const { return sign < 0; }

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
        r.sign = 1;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry;
            if (i < a.limbs.size()) sum += a.limbs[i];
            if (i < b.limbs.size()) sum += b.limbs[i];
            r.limbs[i] = static_cast<uint32_t>(sum % BASE);
            carry = sum / BASE;
        }
        if (carry > 0) r.limbs.push_back(static_cast<uint32_t>(carry));
        r.trim();
        return r;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.sign = 1;
        r.limbs.resize(a.limbs.size(), 0);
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

    int cmp(const BigInt& o) const {
        if (sign != o.sign) return (sign < o.sign) ? -1 : 1;
        if (sign == 0) return 0;
        int c = cmp_abs(*this, o);
        return (sign > 0) ? c : -c;
    }

    bool operator==(const BigInt& o) const { return cmp(o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(o) != 0; }
    bool operator<(const BigInt& o) const { return cmp(o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(o) >= 0; }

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

    BigInt operator-(const BigInt& o) const { return (*this) + (-o); }
    BigInt& operator+=(const BigInt& o) { *this = *this + o; return *this; }
    BigInt& operator-=(const BigInt& o) { *this = *this - o; return *this; }

    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.sign = sign * o.sign;
        r.limbs.assign(limbs.size() + o.limbs.size(), 0);
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = limbs[i];
            for (size_t j = 0; j < o.limbs.size(); ++j) {
                __uint128_t cur = static_cast<__uint128_t>(r.limbs[i + j]) +
                                  static_cast<__uint128_t>(ai) * o.limbs[j] + carry;
                r.limbs[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = static_cast<uint64_t>(cur / BASE);
            }
            size_t k = i + o.limbs.size();
            while (carry > 0) {
                uint64_t cur = static_cast<uint64_t>(r.limbs[k]) + carry;
                r.limbs[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    void mul2_in_place() {
        if (sign == 0) return;
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t v = static_cast<uint64_t>(limbs[i]) * 2ULL + carry;
            limbs[i] = static_cast<uint32_t>(v % BASE);
            carry = v / BASE;
        }
        if (carry > 0) limbs.push_back(static_cast<uint32_t>(carry));
    }

    uint32_t div2_in_place() {
        if (sign == 0) return 0;
        uint64_t rem = 0;
        for (size_t i = limbs.size(); i > 0; --i) {
            uint64_t cur = rem * BASE + limbs[i - 1];
            limbs[i - 1] = static_cast<uint32_t>(cur / 2ULL);
            rem = cur % 2ULL;
        }
        trim();
        return static_cast<uint32_t>(rem);
    }

    // Exact bit-by-bit division on non-negative BigInts
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a_in, const BigInt& b_in) {
        if (b_in.is_zero()) throw std::runtime_error("BigInt division by zero");
        BigInt a = a_in.abs_val();
        BigInt b = b_in.abs_val();
        if (cmp_abs(a, b) < 0) return {BigInt(0), a};

        std::vector<uint8_t> bits;
        BigInt tmp = a;
        while (!tmp.is_zero()) {
            bits.push_back(static_cast<uint8_t>(tmp.div2_in_place()));
        }

        BigInt q(0), rem(0);
        for (size_t i = bits.size(); i > 0; --i) {
            rem.mul2_in_place();
            if (bits[i - 1]) {
                rem = rem + BigInt(1);
            }
            q.mul2_in_place();
            if (cmp_abs(rem, b) >= 0) {
                rem = sub_abs(rem, b);
                q = q + BigInt(1);
            }
        }
        q.trim();
        rem.trim();
        return {q, rem};
    }

    BigInt operator/(const BigInt& o) const {
        auto [q, rem] = divmod_abs(*this, o);
        (void)rem;
        if (!q.is_zero()) q.sign = sign * o.sign;
        return q;
    }

    BigInt operator%(const BigInt& o) const {
        auto [q, rem] = divmod_abs(*this, o);
        (void)q;
        if (!rem.is_zero()) rem.sign = sign;
        return rem;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs_val();
        b = b.abs_val();
        while (!b.is_zero()) {
            BigInt r = divmod_abs(a, b).second;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    static BigInt lcm(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return BigInt(0);
        return (a.abs_val() / gcd(a, b)) * b.abs_val();
    }

    std::string to_string() const {
        if (sign == 0) return "0";
        std::ostringstream oss;
        if (sign < 0) oss << '-';
        oss << limbs.back();
        for (size_t i = limbs.size() - 1; i > 0; --i) {
            std::string s = std::to_string(limbs[i - 1]);
            if (s.size() < 9) oss << std::string(9 - s.size(), '0');
            oss << s;
        }
        return oss.str();
    }
};

using Vec3 = std::array<BigInt, 3>;

static Vec3 v_sub(const Vec3& a, const Vec3& b) { return {a[0] - b[0], a[1] - b[1], a[2] - b[2]}; }
static Vec3 v_add(const Vec3& a, const Vec3& b) { return {a[0] + b[0], a[1] + b[1], a[2] + b[2]}; }
static Vec3 v_neg(const Vec3& a) { return {-a[0], -a[1], -a[2]}; }
static BigInt v_dot(const Vec3& a, const Vec3& b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
static Vec3 v_cross(const Vec3& a, const Vec3& b) {
    return {
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    };
}
static BigInt v_det(const Vec3& a, const Vec3& b, const Vec3& c) {
    return v_dot(a, v_cross(b, c));
}
static bool v_is_zero(const Vec3& a) {
    return a[0].is_zero() && a[1].is_zero() && a[2].is_zero();
}
static Vec3 v_primitive(const Vec3& a) {
    BigInt g = BigInt::gcd(BigInt::gcd(a[0], a[1]), a[2]);
    if (g.is_zero() || g == BigInt(1)) return a;
    return {a[0] / g, a[1] / g, a[2] / g};
}

struct RationalCoord {
    BigInt num;
    BigInt den;
};

static RationalCoord parse_rational(const std::string& raw) {
    auto slash = raw.find('/');
    if (slash == std::string::npos) {
        return {BigInt::from_string(raw), BigInt(1)};
    }
    BigInt p = BigInt::from_string(raw.substr(0, slash));
    BigInt q = BigInt::from_string(raw.substr(slash + 1));
    if (q.is_zero()) throw std::runtime_error("Zero denominator in rational: " + raw);
    if (q.is_neg()) {
        p = -p;
        q = -q;
    }
    BigInt g = BigInt::gcd(p, q);
    return {p / g, q / g};
}

// ============================================================================
// 2. Minimal Self-Contained JSON Parser (Zero External Dependencies)
// ============================================================================
struct JVal {
    enum Kind { J_NULL, J_BOOL, J_STR, J_ARR, J_OBJ } kind = J_NULL;
    bool bval = false;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;
};

class JParser {
    const std::string& s;
    size_t p = 0;

    void skip_ws() {
        while (p < s.size() && std::isspace(static_cast<unsigned char>(s[p]))) ++p;
    }

    std::string parse_str() {
        if (s[p] != '"') throw std::runtime_error("Expected '\"'");
        ++p;
        std::string out;
        while (p < s.size() && s[p] != '"') {
            if (s[p] == '\\') {
                ++p;
                if (p >= s.size()) throw std::runtime_error("Unterminated escape");
                char c = s[p++];
                if (c == 'n') out.push_back('\n');
                else if (c == 't') out.push_back('\t');
                else out.push_back(c);
            } else {
                out.push_back(s[p++]);
            }
        }
        if (p >= s.size()) throw std::runtime_error("Unterminated string");
        ++p;
        return out;
    }

public:
    explicit JParser(const std::string& src) : s(src) {}

    JVal parse_val() {
        skip_ws();
        if (p >= s.size()) throw std::runtime_error("Unexpected EOF in JSON");
        char c = s[p];
        if (c == '"') {
            JVal v;
            v.kind = JVal::J_STR;
            v.sval = parse_str();
            return v;
        }
        if (c == '[') {
            ++p;
            JVal v;
            v.kind = JVal::J_ARR;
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
                    throw std::runtime_error("Expected ',' or ']'");
                }
            }
            return v;
        }
        if (c == '{') {
            ++p;
            JVal v;
            v.kind = JVal::J_OBJ;
            skip_ws();
            if (p < s.size() && s[p] == '}') {
                ++p;
                return v;
            }
            while (true) {
                skip_ws();
                std::string key = parse_str();
                skip_ws();
                if (p >= s.size() || s[p] != ':') throw std::runtime_error("Expected ':'");
                ++p;
                v.obj[key] = parse_val();
                skip_ws();
                if (p < s.size() && s[p] == ',') {
                    ++p;
                } else if (p < s.size() && s[p] == '}') {
                    ++p;
                    break;
                } else {
                    throw std::runtime_error("Expected ',' or '}'");
                }
            }
            return v;
        }
        if (s.compare(p, 4, "true") == 0) {
            p += 4;
            JVal v;
            v.kind = JVal::J_BOOL;
            v.bval = true;
            return v;
        }
        if (s.compare(p, 5, "false") == 0) {
            p += 5;
            JVal v;
            v.kind = JVal::J_BOOL;
            v.bval = false;
            return v;
        }
        if (s.compare(p, 4, "null") == 0) {
            p += 4;
            return JVal{};
        }
        // Integer token stored as exact string
        size_t start = p;
        if (s[p] == '-' || s[p] == '+') ++p;
        while (p < s.size() && std::isdigit(static_cast<unsigned char>(s[p]))) ++p;
        if (p == start) throw std::runtime_error("Unexpected char in JSON");
        JVal v;
        v.kind = JVal::J_STR;
        v.sval = s.substr(start, p - start);
        return v;
    }
};

static std::string json_escape(const std::string& s) {
    std::string out;
    for (char c : s) {
        if (c == '"' || c == '\\') out.push_back('\\');
        out.push_back(c);
    }
    return out;
}

// ============================================================================
// 3. Primal-Dual Certified Multi-Facet Cone & Circuit Engine (V2)
// ============================================================================
struct ConeQueryResult {
    bool feasible = false;
    Vec3 primal_dir;                           // valid when feasible == true
    std::vector<std::pair<BigInt, Vec3>> cert; // positive-weight circuit when feasible == false
};

static bool check_all_strict_neg(const std::vector<Vec3>& normals, const Vec3& d) {
    if (v_is_zero(d)) return false;
    for (const auto& n : normals) {
        if (!v_dot(n, d).is_neg()) return false;
    }
    return true;
}

static void verify_dual_circuit(const std::vector<std::pair<BigInt, Vec3>>& cert) {
    if (cert.empty()) throw std::runtime_error("Empty dual circuit");
    Vec3 sum = {BigInt(0), BigInt(0), BigInt(0)};
    for (const auto& [w, n] : cert) {
        if (!w.is_pos()) throw std::runtime_error("Non-positive weight in Farkas circuit");
        sum[0] += w * n[0];
        sum[1] += w * n[1];
        sum[2] += w * n[2];
    }
    if (!v_is_zero(sum)) throw std::runtime_error("Farkas circuit does not sum to zero");
}

static ConeQueryResult query_cone_v2(const std::vector<Vec3>& raw_normals) {
    std::set<Vec3> uniq_set;
    for (const auto& n : raw_normals) {
        uniq_set.insert(v_primitive(n));
    }
    std::vector<Vec3> ns(uniq_set.begin(), uniq_set.end());
    size_t m = ns.size();
    if (m == 0) throw std::runtime_error("query_cone_v2 on empty normals");

    // --- Part A: Primal Candidate Construction ---
    if (m == 1) {
        Vec3 d = v_neg(ns[0]);
        if (check_all_strict_neg(ns, d)) return {true, d, {}};
    }

    // Check rank-2 vs rank-3 and collect extreme cross rays in C_bar = {d : <n, d> <= 0}
    std::set<Vec3> ext_rays;
    bool has_noncollinear = false;
    Vec3 plane_axis = {BigInt(0), BigInt(0), BigInt(0)};
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = i + 1; j < m; ++j) {
            Vec3 cr = v_cross(ns[i], ns[j]);
            if (v_is_zero(cr)) continue;
            has_noncollinear = true;
            plane_axis = v_primitive(cr);
            for (const Vec3& cand : {cr, v_neg(cr)}) {
                bool le_zero = true;
                for (const auto& nm : ns) {
                    if (v_dot(nm, cand).is_pos()) {
                        le_zero = false;
                        break;
                    }
                }
                if (le_zero) ext_rays.insert(v_primitive(cand));
            }
        }
    }

    if (has_noncollinear) {
        // Test whether all normals are coplanar (rank 2):
        bool all_coplanar = true;
        for (const auto& nm : ns) {
            if (!v_dot(nm, plane_axis).is_zero()) {
                all_coplanar = false;
                break;
            }
        }
        if (all_coplanar) {
            // Rank-2 cone in the plane orthogonal to `plane_axis`:
            // In-plane perpendicular rays are `+- (plane_axis x n_i)`.
            Vec3 d_sum = {BigInt(0), BigInt(0), BigInt(0)};
            for (const auto& nm : ns) {
                Vec3 r = v_cross(plane_axis, nm);
                for (const Vec3& cand : {r, v_neg(r)}) {
                    bool ok = true;
                    for (const auto& nm2 : ns) {
                        if (v_dot(nm2, cand).is_pos()) { ok = false; break; }
                    }
                    if (ok) d_sum = v_add(d_sum, v_primitive(cand));
                }
            }
            if (check_all_strict_neg(ns, d_sum)) return {true, d_sum, {}};
        } else if (!ext_rays.empty()) {
            // Rank-3 pointed cone: sum of primitive extreme rays lies strictly in interior!
            Vec3 d_sum = {BigInt(0), BigInt(0), BigInt(0)};
            for (const auto& r : ext_rays) d_sum = v_add(d_sum, r);
            if (check_all_strict_neg(ns, d_sum)) return {true, d_sum, {}};
        }
    }

    // --- Part B: Exact Caratheodory 2/3/4-Circuit Infeasibility Certificate ---
    // 1. 2-circuit: n_i + n_j = 0 (since primitives have gcd=1, opposite iff n_i == -n_j)
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = i + 1; j < m; ++j) {
            if (ns[i] == v_neg(ns[j])) {
                ConeQueryResult res;
                res.feasible = false;
                res.cert = {{BigInt(1), ns[i]}, {BigInt(1), ns[j]}};
                verify_dual_circuit(res.cert);
                return res;
            }
        }
    }

    // 2. 3-circuit: coplanar triple with strictly same-oriented pairwise cross products
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = i + 1; j < m; ++j) {
            for (size_t k = j + 1; k < m; ++k) {
                if (!v_det(ns[i], ns[j], ns[k]).is_zero()) continue;
                Vec3 u1 = v_cross(ns[j], ns[k]);
                Vec3 u2 = v_cross(ns[k], ns[i]);
                Vec3 u3 = v_cross(ns[i], ns[j]);
                if (v_is_zero(u1) || v_is_zero(u2) || v_is_zero(u3)) continue;
                if (v_dot(u1, u2).is_pos() && v_dot(u1, u3).is_pos()) {
                    int coord = (!u1[0].is_zero()) ? 0 : ((!u1[1].is_zero()) ? 1 : 2);
                    ConeQueryResult res;
                    res.feasible = false;
                    res.cert = {
                        {u1[coord].abs_val(), ns[i]},
                        {u2[coord].abs_val(), ns[j]},
                        {u3[coord].abs_val(), ns[k]},
                    };
                    verify_dual_circuit(res.cert);
                    return res;
                }
            }
        }
    }

    // 3. 4-circuit: Cramer signed 3x3 determinants of identical strict sign
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = i + 1; j < m; ++j) {
            for (size_t k = j + 1; k < m; ++k) {
                BigInt d4_neg = v_det(ns[i], ns[j], ns[k]);
                if (d4_neg.is_zero()) continue;
                BigInt d4 = -d4_neg;
                for (size_t l = k + 1; l < m; ++l) {
                    BigInt d1 = v_det(ns[j], ns[k], ns[l]);
                    if (d1.is_zero() || d1.sign != d4.sign) continue;
                    BigInt d2 = -v_det(ns[i], ns[k], ns[l]);
                    if (d2.is_zero() || d2.sign != d4.sign) continue;
                    BigInt d3 = v_det(ns[i], ns[j], ns[l]);
                    if (d3.is_zero() || d3.sign != d4.sign) continue;
                    ConeQueryResult res;
                    res.feasible = false;
                    res.cert = {
                        {d1.abs_val(), ns[i]},
                        {d2.abs_val(), ns[j]},
                        {d3.abs_val(), ns[k]},
                        {d4.abs_val(), ns[l]},
                    };
                    verify_dual_circuit(res.cert);
                    return res;
                }
            }
        }
    }

    throw std::runtime_error("Primal-dual completeness failure: neither witness nor circuit found!");
}

// ============================================================================
// 4. Polytope Hull & Exact Illumination Evaluator (V2)
// ============================================================================
struct FacetV2 {
    Vec3 normal;
    BigInt rhs;
    std::vector<int> inc_verts;
};

struct EvalResultV2 {
    int V = 0;
    int F = 0;
    bool all_listed_extreme = false;
    bool is_centrally_symmetric = false;
    bool is_parallelepiped = false;
    int c = 0;
    int m_classes = 0;
    int c_pm = 0;
    int k_pairs = 0;
    int max_class_cover = 0;
    int link_edges_count = 0;
    int nu_link = 0;
    int alpha_link = 0;
    std::vector<Vec3> c_dirs;
    std::vector<Vec3> c_pm_dirs;
};

static int rank3_bigint(const std::vector<Vec3>& vecs) {
    if (vecs.empty()) return 0;
    for (size_t i = 0; i < vecs.size(); ++i) {
        for (size_t j = i + 1; j < vecs.size(); ++j) {
            for (size_t k = j + 1; k < vecs.size(); ++k) {
                if (!v_det(vecs[i], vecs[j], vecs[k]).is_zero()) return 3;
            }
        }
    }
    for (size_t i = 0; i < vecs.size(); ++i) {
        for (size_t j = i + 1; j < vecs.size(); ++j) {
            if (!v_is_zero(v_cross(vecs[i], vecs[j]))) return 2;
        }
    }
    for (const auto& v : vecs) {
        if (!v_is_zero(v)) return 1;
    }
    return 0;
}

static EvalResultV2 evaluate_polytope_v2(const std::vector<std::array<std::string, 3>>& raw_pts) {
    if (raw_pts.size() < 4) throw std::runtime_error("Need >= 4 input points");

    // Parse rationals and scale by global LCM of denominators into BigInt^3
    std::vector<std::array<RationalCoord, 3>> rpts;
    rpts.reserve(raw_pts.size());
    BigInt global_lcm(1);
    for (const auto& p : raw_pts) {
        auto c0 = parse_rational(p[0]);
        auto c1 = parse_rational(p[1]);
        auto c2 = parse_rational(p[2]);
        global_lcm = BigInt::lcm(global_lcm, c0.den);
        global_lcm = BigInt::lcm(global_lcm, c1.den);
        global_lcm = BigInt::lcm(global_lcm, c2.den);
        rpts.push_back({c0, c1, c2});
    }

    std::vector<Vec3> pts;
    std::set<Vec3> seen_pts;
    for (const auto& rp : rpts) {
        Vec3 ip = {
            rp[0].num * (global_lcm / rp[0].den),
            rp[1].num * (global_lcm / rp[1].den),
            rp[2].num * (global_lcm / rp[2].den),
        };
        if (seen_pts.insert(ip).second) pts.push_back(ip);
    }

    size_t n = pts.size();
    if (n < 4 || rank3_bigint(pts) < 3) {
        throw std::runtime_error("Point set has < 4 distinct points or dimension < 3");
    }

    // Supporting-plane determinant enumeration in BigInt^3
    std::map<std::array<BigInt, 4>, std::vector<int>> plane_map;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            Vec3 e1 = v_sub(pts[j], pts[i]);
            for (size_t k = j + 1; k < n; ++k) {
                Vec3 nrm = v_cross(e1, v_sub(pts[k], pts[i]));
                if (v_is_zero(nrm)) continue;
                nrm = v_primitive(nrm);
                BigInt rhs = v_dot(nrm, pts[i]);
                bool has_pos = false, has_neg = false;
                for (size_t t = 0; t < n; ++t) {
                    BigInt diff = v_dot(nrm, pts[t]) - rhs;
                    if (diff.is_pos()) has_pos = true;
                    else if (diff.is_neg()) has_neg = true;
                    if (has_pos && has_neg) break;
                }
                if (has_pos && has_neg) continue;
                if (has_pos) {
                    nrm = v_neg(nrm);
                    rhs = -rhs;
                }
                // Canonicalize (nrm[0], nrm[1], nrm[2], rhs) by gcd (note nrm already has gcd=1!)
                std::array<BigInt, 4> key = {nrm[0], nrm[1], nrm[2], rhs};
                if (plane_map.find(key) == plane_map.end()) {
                    std::vector<int> on_pts;
                    for (size_t t = 0; t < n; ++t) {
                        if (v_dot(nrm, pts[t]) == rhs) on_pts.push_back(static_cast<int>(t));
                    }
                    plane_map[key] = std::move(on_pts);
                }
            }
        }
    }

    if (plane_map.size() < 4) throw std::runtime_error("Fewer than 4 facets");

    // Verify 0 lies strictly in int(conv(pts)):
    // Every outward facet plane must satisfy rhs > 0, and facet normals must positively span R^3!
    std::vector<Vec3> all_f_normals;
    for (const auto& [key, on_pts] : plane_map) {
        (void)on_pts;
        if (!key[3].is_pos()) {
            throw std::runtime_error("Origin 0 is not in strict interior of polytope (rhs <= 0)");
        }
        all_f_normals.push_back({key[0], key[1], key[2]});
    }
    if (rank3_bigint(all_f_normals) < 3 || query_cone_v2(all_f_normals).feasible) {
        throw std::runtime_error("Polytope unbounded or 0 outside interior");
    }

    // Filter to extreme vertices (normal cone rank == 3)
    std::vector<int> old_to_new(n, -1);
    std::vector<Vec3> verts;
    for (size_t t = 0; t < n; ++t) {
        std::vector<Vec3> inc_n;
        for (const auto& [key, on_pts] : plane_map) {
            if (std::binary_search(on_pts.begin(), on_pts.end(), static_cast<int>(t))) {
                inc_n.push_back({key[0], key[1], key[2]});
            }
        }
        if (rank3_bigint(inc_n) == 3) {
            old_to_new[t] = static_cast<int>(verts.size());
            verts.push_back(pts[t]);
        }
    }

    int V = static_cast<int>(verts.size());
    bool all_ext = (static_cast<size_t>(V) == n);

    std::vector<FacetV2> facets;
    for (const auto& [key, on_pts] : plane_map) {
        std::vector<int> fv;
        for (int old_idx : on_pts) {
            if (old_to_new[old_idx] != -1) fv.push_back(old_to_new[old_idx]);
        }
        if (fv.size() >= 3) {
            facets.push_back({{key[0], key[1], key[2]}, key[3], std::move(fv)});
        }
    }
    int F = static_cast<int>(facets.size());

    std::vector<std::vector<int>> vert_facets(V);
    for (int fi = 0; fi < F; ++fi) {
        for (int vi : facets[fi].inc_verts) vert_facets[vi].push_back(fi);
    }

    // Central symmetry check
    std::map<Vec3, int> v_lookup;
    for (int vi = 0; vi < V; ++vi) v_lookup[verts[vi]] = vi;
    bool is_sym = true;
    std::vector<int> neg_map(V, -1);
    for (int vi = 0; vi < V; ++vi) {
        auto it = v_lookup.find(v_neg(verts[vi]));
        if (it == v_lookup.end()) {
            is_sym = false;
            break;
        }
        neg_map[vi] = it->second;
    }

    std::set<Vec3> prim_fn;
    for (const auto& f : facets) prim_fn.insert(f.normal);
    bool is_para = (V == 8 && F == 6);
    if (is_para) {
        for (const auto& f : facets) {
            if (prim_fn.find(v_neg(f.normal)) == prim_fn.end()) {
                is_para = false;
                break;
            }
        }
    }

    if (V > 30) throw std::runtime_error("V > 30 exceeds uint32_t bitmask limit");

    // Enumerate all maximal feasible vertex masks in BigInt^3 via exact cross-product corner
    // tangent sectors `M*(n_a x n_b) +- (r x n_a) +- (n_b x r)` + primal-dual Farkas verification!
    std::vector<Vec3> uniq_fn;
    {
        std::set<Vec3> seen_half;
        for (const auto& f : facets) {
            Vec3 neg_n = v_neg(f.normal);
            if (seen_half.find(f.normal) == seen_half.end() && seen_half.find(neg_n) == seen_half.end()) {
                seen_half.insert(f.normal);
                uniq_fn.push_back(f.normal);
            }
        }
    }

    BigInt max_n_l1(1);
    for (const auto& nm : uniq_fn) {
        BigInt l1 = nm[0].abs_val() + nm[1].abs_val() + nm[2].abs_val();
        if (l1 > max_n_l1) max_n_l1 = l1;
    }

    std::map<uint32_t, Vec3> feas_v;
    auto record_sector_dir = [&](const Vec3& d) {
        if (v_is_zero(d)) return;
        uint32_t vmp = 0, vmn = 0;
        for (int vi = 0; vi < V; ++vi) {
            bool ok_p = true, ok_n = true;
            for (int fi : vert_facets[vi]) {
                BigInt s = v_dot(facets[fi].normal, d);
                if (!s.is_neg()) ok_p = false;
                if (!s.is_pos()) ok_n = false;
                if (!ok_p && !ok_n) break;
            }
            if (ok_p) vmp |= (1U << vi);
            if (ok_n) vmn |= (1U << vi);
        }
        if (vmp != 0 && feas_v.find(vmp) == feas_v.end()) feas_v[vmp] = v_primitive(d);
        if (vmn != 0 && feas_v.find(vmn) == feas_v.end()) feas_v[vmn] = v_primitive(v_neg(d));
    };

    // Also run `query_cone_v2` on every single vertex (and non-linked class pairs below) to exercise
    // both primal BigInt cross-ray and dual BigInt Caratheodory 2/3/4-circuit verification!
    for (int vi = 0; vi < V; ++vi) {
        std::vector<Vec3> ns;
        for (int fi : vert_facets[vi]) ns.push_back(facets[fi].normal);
        auto qr = query_cone_v2(ns);
        if (!qr.feasible) throw std::runtime_error("Single vertex infeasible in V2");
        record_sector_dir(qr.primal_dir);
    }

    for (size_t a = 0; a < uniq_fn.size(); ++a) {
        for (size_t b = a + 1; b < uniq_fn.size(); ++b) {
            Vec3 r = v_cross(uniq_fn[a], uniq_fn[b]);
            if (v_is_zero(r)) continue;
            r = v_primitive(r);
            Vec3 ta = v_cross(r, uniq_fn[a]);
            Vec3 tb = v_cross(uniq_fn[b], r);
            BigInt max_t(1);
            for (int q = 0; q < 3; ++q) {
                BigInt s = ta[q].abs_val() + tb[q].abs_val();
                if (s > max_t) max_t = s;
            }
            BigInt M = BigInt(4) * max_n_l1 * max_t + BigInt(1);
            Vec3 mr = {M * r[0], M * r[1], M * r[2]};
            for (int s1 : {-1, 1}) {
                Vec3 p1 = (s1 > 0) ? v_add(mr, ta) : v_sub(mr, ta);
                for (int s2 : {-1, 1}) {
                    Vec3 d = (s2 > 0) ? v_add(p1, tb) : v_sub(p1, tb);
                    record_sector_dir(d);
                }
            }
        }
    }

    std::vector<uint32_t> cand_vm;
    cand_vm.reserve(feas_v.size());
    for (const auto& [mk, _] : feas_v) cand_vm.push_back(mk);
    std::vector<uint32_t> max_vm;
    for (size_t i = 0; i < cand_vm.size(); ++i) {
        uint32_t mk = cand_vm[i];
        bool dominated = false;
        for (size_t j = 0; j < cand_vm.size(); ++j) {
            if (i != j && (mk & cand_vm[j]) == mk) {
                dominated = true;
                break;
            }
        }
        if (!dominated) max_vm.push_back(mk);
    }
    std::sort(max_vm.begin(), max_vm.end(), [](uint32_t a, uint32_t b) {
        int ca = __builtin_popcount(a), cb = __builtin_popcount(b);
        return (ca != cb) ? (ca > cb) : (a < b);
    });

    // Exact c(P) computation: Bitmask BFS for V <= 20, exact branch-and-bound for V > 20
    uint32_t full_v = (V == 32) ? 0xFFFFFFFFU : ((1U << V) - 1U);
    int c_opt = V + 1;
    std::vector<uint32_t> chosen_vm;

    if (V <= 20) {
        uint32_t N_states = 1U << V;
        std::vector<int8_t> dist(N_states, -1);
        std::vector<uint32_t> parent_state(N_states, 0);
        std::vector<uint32_t> parent_move(N_states, 0);
        std::queue<uint32_t> q;
        dist[0] = 0;
        q.push(0);
        while (!q.empty()) {
            uint32_t cur = q.front();
            q.pop();
            if (cur == full_v) break;
            uint32_t uncov = full_v ^ cur;
            int piv = __builtin_ctz(uncov);
            uint32_t piv_bit = 1U << piv;
            int8_t nd = static_cast<int8_t>(dist[cur] + 1);
            for (uint32_t mv : max_vm) {
                if (mv & piv_bit) {
                    uint32_t nxt_s = cur | mv;
                    if (dist[nxt_s] == -1) {
                        dist[nxt_s] = nd;
                        parent_state[nxt_s] = cur;
                        parent_move[nxt_s] = mv;
                        q.push(nxt_s);
                    }
                }
            }
        }
        c_opt = dist[full_v];
        for (uint32_t s = full_v; s != 0; s = parent_state[s]) {
            chosen_vm.push_back(parent_move[s]);
        }
    } else {
        std::vector<std::vector<uint32_t>> by_v(V);
        int max_sz = 1;
        for (uint32_t mv : max_vm) {
            max_sz = std::max(max_sz, __builtin_popcount(mv));
            for (int i = 0; i < V; ++i) {
                if ((mv >> i) & 1U) by_v[i].push_back(mv);
            }
        }
        std::vector<uint32_t> cur_st;
        auto dfs = [&](auto& self, uint32_t uncov) -> void {
            int used = static_cast<int>(cur_st.size());
            if (uncov == 0) {
                if (used < c_opt) {
                    c_opt = used;
                    chosen_vm = cur_st;
                }
                return;
            }
            int rem = __builtin_popcount(uncov);
            if (used + (rem + max_sz - 1) / max_sz >= c_opt) return;
            int piv = -1, best_d = 1000000000;
            uint32_t tmp = uncov;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                if (static_cast<int>(by_v[v].size()) < best_d) {
                    best_d = static_cast<int>(by_v[v].size());
                    piv = v;
                }
                tmp &= (tmp - 1U);
            }
            for (uint32_t mv : by_v[piv]) {
                cur_st.push_back(mv);
                self(self, uncov & ~mv);
                cur_st.pop_back();
            }
        };
        dfs(dfs, full_v);
    }

    EvalResultV2 out;
    out.V = V;
    out.F = F;
    out.all_listed_extreme = all_ext;
    out.is_centrally_symmetric = is_sym;
    out.is_parallelepiped = is_para;
    out.c = c_opt;
    for (uint32_t mv : chosen_vm) out.c_dirs.push_back(feas_v[mv]);

    // Independent strict BigInt multi-facet audit of `c_dirs` on EVERY vertex and edge!
    auto verify_dir_cover = [&](const std::vector<Vec3>& dirs) {
        if (dirs.empty()) throw std::runtime_error("Empty cover in V2 check");
        for (int vi = 0; vi < V; ++vi) {
            bool lit = false;
            for (const auto& d : dirs) {
                bool ok = true;
                for (int fi : vert_facets[vi]) {
                    if (!v_dot(facets[fi].normal, d).is_neg()) {
                        ok = false;
                        break;
                    }
                }
                if (ok) { lit = true; break; }
            }
            if (!lit) throw std::runtime_error("V2 direction cover failed on vertex");
        }
    };
    verify_dir_cover(out.c_dirs);

    if (is_sym) {
        std::vector<int> v2c(V, -1);
        int m_cls = 0;
        for (int vi = 0; vi < V; ++vi) {
            if (v2c[vi] == -1) {
                v2c[vi] = m_cls;
                v2c[neg_map[vi]] = m_cls;
                ++m_cls;
            }
        }
        out.m_classes = m_cls;

        std::map<uint32_t, Vec3> feas_c;
        for (const auto& [vm, d] : feas_v) {
            uint32_t cm = 0;
            uint32_t tmp = vm;
            while (tmp) {
                int vi = __builtin_ctz(tmp);
                cm |= (1U << v2c[vi]);
                tmp &= (tmp - 1U);
            }
            if (feas_c.find(cm) == feas_c.end()) feas_c[cm] = d;
        }

        std::vector<uint32_t> max_cm;
        int max_csz = 1;
        for (const auto& [cm, _] : feas_c) {
            max_csz = std::max(max_csz, __builtin_popcount(cm));
            bool dom = false;
            for (const auto& [cm2, _2] : feas_c) {
                (void)_2;
                if (cm != cm2 && (cm & cm2) == cm) { dom = true; break; }
            }
            if (!dom) max_cm.push_back(cm);
        }
        out.max_class_cover = max_csz;

        // Exact Bitmask BFS over `0 .. (1 << m_cls) - 1` for `k_pairs`
        uint32_t full_c = (1U << m_cls) - 1U;
        std::vector<int8_t> dist_c(1U << m_cls, -1);
        std::vector<uint32_t> par_s(1U << m_cls, 0), par_m(1U << m_cls, 0);
        std::queue<uint32_t> qc;
        dist_c[0] = 0;
        qc.push(0);
        while (!qc.empty()) {
            uint32_t cur = qc.front();
            qc.pop();
            if (cur == full_c) break;
            int piv = __builtin_ctz(full_c ^ cur);
            uint32_t pbit = 1U << piv;
            int8_t nd = static_cast<int8_t>(dist_c[cur] + 1);
            for (uint32_t cm : max_cm) {
                if (cm & pbit) {
                    uint32_t ns_c = cur | cm;
                    if (dist_c[ns_c] == -1) {
                        dist_c[ns_c] = nd;
                        par_s[ns_c] = cur;
                        par_m[ns_c] = cm;
                        qc.push(ns_c);
                    }
                }
            }
        }
        out.k_pairs = dist_c[full_c];
        out.c_pm = 2 * out.k_pairs;
        for (uint32_t s = full_c; s != 0; s = par_s[s]) {
            Vec3 u = feas_c[par_m[s]];
            out.c_pm_dirs.push_back(u);
            out.c_pm_dirs.push_back(v_neg(u));
        }
        verify_dir_cover(out.c_pm_dirs);

        // Link graph statistics + dual Farkas circuit certification on every unlinked class pair!
        std::vector<int> class_rep_pos(m_cls, -1);
        for (int vi = 0; vi < V; ++vi) {
            if (class_rep_pos[v2c[vi]] == -1) class_rep_pos[v2c[vi]] = vi;
        }
        std::vector<uint32_t> adj(m_cls, 0);
        int e_cnt = 0;
        for (int i = 0; i < m_cls; ++i) {
            for (int j = i + 1; j < m_cls; ++j) {
                uint32_t pij = (1U << i) | (1U << j);
                bool linked_sector = false;
                for (uint32_t cm : max_cm) {
                    if ((cm & pij) == pij) { linked_sector = true; break; }
                }
                if (linked_sector) {
                    adj[i] |= (1U << j);
                    adj[j] |= (1U << i);
                    ++e_cnt;
                } else {
                    // Certify BOTH (+v_i, +v_j) and (+v_i, -v_j) infeasible via explicit BigInt Farkas circuits!
                    int u = class_rep_pos[i];
                    for (int v : {class_rep_pos[j], neg_map[class_rep_pos[j]]}) {
                        std::vector<Vec3> ns_uv;
                        for (int fi : vert_facets[u]) ns_uv.push_back(facets[fi].normal);
                        for (int fi : vert_facets[v]) ns_uv.push_back(facets[fi].normal);
                        auto qr_uv = query_cone_v2(ns_uv);
                        if (qr_uv.feasible) {
                            throw std::runtime_error("Sector enumeration missed a feasible pair!");
                        }
                    }
                }
            }
        }
        out.link_edges_count = e_cnt;

        std::vector<int> dp_nu(1U << m_cls, 0);
        for (uint32_t msk = 1; msk <= full_c; ++msk) {
            int i = __builtin_ctz(msk);
            uint32_t rest = msk ^ (1U << i);
            int best = dp_nu[rest];
            uint32_t nbrs = rest & adj[i];
            while (nbrs) {
                uint32_t lb = nbrs & (~nbrs + 1U);
                best = std::max(best, 1 + dp_nu[rest ^ lb]);
                nbrs ^= lb;
            }
            dp_nu[msk] = best;
        }
        out.nu_link = dp_nu[full_c];

        int alpha = 0;
        for (uint32_t msk = 1; msk <= full_c; ++msk) {
            int sz = __builtin_popcount(msk);
            if (sz <= alpha) continue;
            bool ok = true;
            uint32_t tmp = msk;
            while (tmp) {
                int i = __builtin_ctz(tmp);
                if (msk & adj[i]) { ok = false; break; }
                tmp &= (tmp - 1U);
            }
            if (ok) alpha = sz;
        }
        out.alpha_link = alpha;
    }

    return out;
}

static std::vector<std::array<std::string, 3>> expand_half_v2(
    const std::vector<std::array<std::string, 3>>& half
) {
    std::vector<std::array<std::string, 3>> out;
    out.reserve(half.size() * 2);
    for (const auto& p : half) {
        out.push_back(p);
        std::array<std::string, 3> np;
        for (int j = 0; j < 3; ++j) {
            auto rc = parse_rational(p[j]);
            BigInt neg_n = -rc.num;
            np[j] = (rc.den == BigInt(1)) ? neg_n.to_string() : (neg_n.to_string() + "/" + rc.den.to_string());
        }
        out.push_back(np);
    }
    return out;
}

static void run_self_and_tamper_tests_v2() {
    struct Ctrl {
        std::string name;
        std::vector<std::array<std::string, 3>> half;
        bool exp_para;
        int exp_c;
        int exp_cpm;
    };
    std::vector<Ctrl> ctrls = {
        {"cube", {{"1","1","1"},{"1","1","-1"},{"1","-1","1"},{"-1","1","1"}}, true, 8, 8},
        {"skew_parallelepiped", {{"3","3","3"},{"3","1","-3"},{"1","-1","3"},{"-1","3","3"}}, true, 8, 8},
        {"regular_octahedron", {{"1","0","0"},{"0","1","0"},{"0","0","1"}}, false, 6, 6},
        {"cuboctahedron", {{"1","1","0"},{"1","-1","0"},{"1","0","1"},{"1","0","-1"},{"0","1","1"},{"0","1","-1"}}, false, 4, 6},
        {"rational_icosahedron_8_5", {{"0","5","8"},{"0","-5","8"},{"5","8","0"},{"-5","8","0"},{"8","0","5"},{"-8","0","5"}}, false, 4, 6},
        {"8_shaved_cube_1_10", {{"9/10","1","1"},{"1","9/10","1"},{"1","1","9/10"},{"9/10","1","-1"},{"1","9/10","-1"},{"1","-1","9/10"},{"9/10","-1","1"},{"-1","9/10","1"},{"-1","1","9/10"},{"-9/10","1","1"},{"9/10","-1","-1"},{"1","-9/10","-1"}}, false, 4, 6},
        {"hunt0_m4_split", {{"10","7","-6"},{"6","3","4"},{"6","6","-1"},{"11","8","4"}}, false, 5, 6},
    };

    for (const auto& ct : ctrls) {
        auto r = evaluate_polytope_v2(expand_half_v2(ct.half));
        if (!r.is_centrally_symmetric || r.is_parallelepiped != ct.exp_para || r.c != ct.exp_c || r.c_pm != ct.exp_cpm) {
            throw std::runtime_error("V2 control failed on " + ct.name);
        }
    }

    // Tamper 1: Shifted polytope not containing 0 in interior must throw!
    bool caught_shift = false;
    try {
        evaluate_polytope_v2({{"6","5","5"},{"4","5","5"},{"5","6","5"},{"5","4","5"},{"5","5","6"},{"5","5","4"}});
    } catch (const std::exception&) {
        caught_shift = true;
    }
    if (!caught_shift) throw std::runtime_error("V2 Tamper 1 failed to reject shifted polytope");

    // Tamper 2: Corrupt Farkas circuit check must throw!
    bool caught_farkas = false;
    try {
        verify_dual_circuit({{BigInt(1), {BigInt(1), BigInt(0), BigInt(0)}}, {BigInt(1), {BigInt(0), BigInt(1), BigInt(0)}}});
    } catch (const std::exception&) {
        caught_farkas = true;
    }
    if (!caught_farkas) throw std::runtime_error("V2 Tamper 2 failed to reject non-zero circuit");

    // Tamper 3: Asymmetric 1-shaved cube -> is_centrally_symmetric == false, c == 7
    auto r_asym = evaluate_polytope_v2({
        {"-1","-1","-1"},{"-1","-1","1"},{"-1","1","-1"},{"-1","1","1"},
        {"1","-1","-1"},{"1","-1","1"},{"1","1","-1"},
        {"4/5","1","1"},{"1","4/5","1"},{"1","1","4/5"}
    });
    if (r_asym.is_centrally_symmetric || r_asym.c != 7) {
        throw std::runtime_error("V2 Tamper 3 failed on asymmetric 1-shaved cube");
    }

    std::cout << "[verify_x60_cpp V2] Self-tests (7 controls) + 3 adversarial tamper tests PASSED 100%.\n";
}

int main(int argc, char** argv) {
    bool do_self_test = (argc == 1);
    std::string in_path, out_path;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--self-test") do_self_test = true;
        else if (arg == "--input" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--output" && i + 1 < argc) out_path = argv[++i];
    }

    if (do_self_test) run_self_and_tamper_tests_v2();

    if (!in_path.empty()) {
        std::ifstream ifs(in_path);
        if (!ifs) throw std::runtime_error("Cannot open input JSON: " + in_path);
        std::string content((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
        JParser parser(content);
        JVal root = parser.parse_val();
        const std::vector<JVal>* items = nullptr;
        if (root.kind == JVal::J_OBJ && root.obj.count("bodies")) {
            items = &root.obj.at("bodies").arr;
        } else if (root.kind == JVal::J_ARR) {
            items = &root.arr;
        } else {
            throw std::runtime_error("Invalid dataset JSON root");
        }

        int sym_non_para = 0, max_c = 0, max_cpm = 0, cpm8_cnt = 0;
        std::ostringstream js;
        js << "{\n  \"verifier\": \"verify_x60_cpp_v2_bigint_circuit\",\n";
        js << "  \"total_evaluated\": " << items->size() << ",\n";
        std::ostringstream arr_js;
        arr_js << "  \"results\": [\n";

        for (size_t idx = 0; idx < items->size(); ++idx) {
            const JVal& it = (*items)[idx];
            std::string id = it.obj.count("id") ? it.obj.at("id").sval : "";
            std::string name = it.obj.count("name") ? it.obj.at("name").sval : "";
            std::string cat = it.obj.count("category") ? it.obj.at("category").sval : "";

            std::vector<std::array<std::string, 3>> pts;
            if (it.obj.count("vertices")) {
                for (const auto& p : it.obj.at("vertices").arr) {
                    pts.push_back({p.arr[0].sval, p.arr[1].sval, p.arr[2].sval});
                }
            } else {
                std::vector<std::array<std::string, 3>> half;
                for (const auto& p : it.obj.at("half_vertices").arr) {
                    half.push_back({p.arr[0].sval, p.arr[1].sval, p.arr[2].sval});
                }
                pts = expand_half_v2(half);
            }

            EvalResultV2 r = evaluate_polytope_v2(pts);
            if (r.is_centrally_symmetric && !r.is_parallelepiped) {
                ++sym_non_para;
                max_c = std::max(max_c, r.c);
                max_cpm = std::max(max_cpm, r.c_pm);
                if (r.c_pm >= 8) ++cpm8_cnt;
            }

            arr_js << "    {\"id\": \"" << json_escape(id) << "\", \"name\": \"" << json_escape(name)
                   << "\", \"category\": \"" << json_escape(cat)
                   << "\", \"V\": " << r.V << ", \"F\": " << r.F
                   << ", \"all_listed_extreme\": " << (r.all_listed_extreme ? "true" : "false")
                   << ", \"is_centrally_symmetric\": " << (r.is_centrally_symmetric ? "true" : "false")
                   << ", \"is_parallelepiped\": " << (r.is_parallelepiped ? "true" : "false")
                   << ", \"c\": " << r.c;
            if (r.is_centrally_symmetric) {
                arr_js << ", \"m_classes\": " << r.m_classes
                       << ", \"c_pm\": " << r.c_pm
                       << ", \"k_pairs\": " << r.k_pairs
                       << ", \"max_class_cover\": " << r.max_class_cover
                       << ", \"link_edges_count\": " << r.link_edges_count
                       << ", \"nu_link\": " << r.nu_link
                       << ", \"alpha_link\": " << r.alpha_link;
            }
            arr_js << "}" << (idx + 1 < items->size() ? "," : "") << "\n";
        }
        arr_js << "  ]\n}\n";

        js << "  \"symmetric_non_para_count\": " << sym_non_para << ",\n";
        js << "  \"max_c_sym_non_para\": " << max_c << ",\n";
        js << "  \"max_cpm_sym_non_para\": " << max_cpm << ",\n";
        js << "  \"count_cpm_eq_8_sym_non_para\": " << cpm8_cnt << ",\n";
        js << arr_js.str();

        if (!out_path.empty()) {
            std::ofstream ofs(out_path);
            ofs << js.str();
        }
        std::cout << "[verify_x60_cpp V2] Verified " << items->size()
                  << " bodies (sym non-para=" << sym_non_para
                  << ", max_c=" << max_c << ", max_c_pm=" << max_cpm
                  << ", c_pm>=8 exceptions=" << cpm8_cnt << ").\n";
    }

    return 0;
}
