// Clean-Room V2 Verifier for X-46a: Ancilla-Free Photonic Pair-Source Realizability on K_4,
// 4-Herald K_8 Blueprint over Q(zeta_8), and Exact-vs-Border Rank Separation
// Built strictly from first principles and arXiv:2611.26300 (Krenn et al., Nov 2026)
// Zero floats in all verification logic and JSON parsing: exact int64/__int128 modular arithmetic,
// exact rational Q, Eisenstein Q(omega_3), cyclotomic Q(zeta_8) = Q[z]/(z^4+1),
// algebraic integer ring Z[lambda]/(lambda^3+3*lambda^2-1), and Laurent ring Q[eps, eps^-1].

#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <array>
#include <map>
#include <cstdint>
#include <cctype>
#include <numeric>
#include <stdexcept>
#include <string>
#include <random>
#include <algorithm>
#include <cstdlib>

using i64 = int64_t;
using i128 = __int128_t;

// ============================================================================
// 0. Minimal Zero-Float Recursive-Descent JSON Parser
//    Explicitly rejects any '.' or exponent token ('e'/'E') in numbers!
// ============================================================================
struct JsonVal {
    enum Type { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } type = J_NULL;
    bool b_val = false;
    i64 i_val = 0;
    std::string s_val;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
    const JsonVal& operator[](size_t idx) const {
        if (idx >= arr.size()) throw std::runtime_error("JSON array index out of bounds");
        return arr[idx];
    }
};

struct JsonParser {
    const std::string& src;
    size_t pos = 0;

    explicit JsonParser(const std::string& s) : src(s), pos(0) {}

    void skip_ws() {
        while (pos < src.size() && std::isspace((unsigned char)src[pos])) ++pos;
    }

    char peek() {
        skip_ws();
        if (pos >= src.size()) throw std::runtime_error("Unexpected EOF in JSON");
        return src[pos];
    }

    std::string parse_str() {
        skip_ws();
        if (pos >= src.size() || src[pos] != '"') throw std::runtime_error("Expected '\"'");
        ++pos;
        std::string out;
        while (pos < src.size() && src[pos] != '"') {
            if (src[pos] == '\\') {
                ++pos;
                if (pos >= src.size()) throw std::runtime_error("Unterminated escape");
                char esc = src[pos++];
                if (esc == '"' || esc == '\\' || esc == '/') out.push_back(esc);
                else if (esc == 'n') out.push_back('\n');
                else if (esc == 't') out.push_back('\t');
                else if (esc == 'r') out.push_back('\r');
                else throw std::runtime_error("Unsupported escape in JSON");
            } else {
                out.push_back(src[pos++]);
            }
        }
        if (pos >= src.size() || src[pos] != '"') throw std::runtime_error("Unterminated string");
        ++pos;
        return out;
    }

    JsonVal parse_val() {
        char c = peek();
        if (c == '"') {
            JsonVal v; v.type = JsonVal::J_STR; v.s_val = parse_str(); return v;
        }
        if (c == '[') {
            ++pos;
            JsonVal v; v.type = JsonVal::J_ARR;
            if (peek() == ']') { ++pos; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                char sep = peek();
                if (sep == ']') { ++pos; break; }
                if (sep != ',') throw std::runtime_error("Expected ',' in JSON array");
                ++pos;
            }
            return v;
        }
        if (c == '{') {
            ++pos;
            JsonVal v; v.type = JsonVal::J_OBJ;
            if (peek() == '}') { ++pos; return v; }
            while (true) {
                std::string k = parse_str();
                if (peek() != ':') throw std::runtime_error("Expected ':' in JSON object");
                ++pos;
                v.obj[k] = parse_val();
                char sep = peek();
                if (sep == '}') { ++pos; break; }
                if (sep != ',') throw std::runtime_error("Expected ',' in JSON object");
                ++pos;
            }
            return v;
        }
        if (c == 't' && src.substr(pos, 4) == "true") {
            pos += 4; JsonVal v; v.type = JsonVal::J_BOOL; v.b_val = true; return v;
        }
        if (c == 'f' && src.substr(pos, 5) == "false") {
            pos += 5; JsonVal v; v.type = JsonVal::J_BOOL; v.b_val = false; return v;
        }
        if (c == 'n' && src.substr(pos, 4) == "null") {
            pos += 4; JsonVal v; v.type = JsonVal::J_NULL; return v;
        }
        if (c == '-' || std::isdigit((unsigned char)c)) {
            bool neg = false;
            if (src[pos] == '-') { neg = true; ++pos; }
            if (pos >= src.size() || !std::isdigit((unsigned char)src[pos]))
                throw std::runtime_error("Invalid integer token in JSON");
            i64 val = 0;
            while (pos < src.size() && std::isdigit((unsigned char)src[pos])) {
                val = val * 10 + (src[pos] - '0');
                ++pos;
            }
            if (pos < src.size() && (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E')) {
                throw std::runtime_error("FLOAT LITERAL REJECTED BY ZERO-FLOAT JSON PARSER");
            }
            JsonVal v; v.type = JsonVal::J_INT; v.i_val = neg ? -val : val;
            return v;
        }
        throw std::runtime_error(std::string("Unexpected character in JSON: ") + c);
    }
};

JsonVal parse_json_strict(const std::string& text) {
    JsonParser p(text);
    JsonVal root = p.parse_val();
    p.skip_ws();
    if (p.pos != text.size()) throw std::runtime_error("Trailing data after JSON root");
    return root;
}

// ============================================================================
// 1. Exact Algebraic Rings: Rat, Q(omega_3), Q(zeta_8), Z[lambda], LaurentRat
// ============================================================================
struct Rat {
    i128 num;
    i128 den;

    static i128 abs128(i128 x) { return x < 0 ? -x : x; }
    static i128 gcd128(i128 a, i128 b) {
        a = abs128(a); b = abs128(b);
        while (b != 0) { i128 t = a % b; a = b; b = t; }
        return a == 0 ? 1 : a;
    }

    Rat(i128 n = 0, i128 d = 1) {
        if (d == 0) throw std::runtime_error("Zero denominator in Rat");
        if (d < 0) { n = -n; d = -d; }
        i128 g = gcd128(n, d);
        num = n / g;
        den = d / g;
    }

    static Rat from_str(const std::string& s) {
        for (char c : s) {
            if (c == '.' || c == 'e' || c == 'E')
                throw std::runtime_error("Float string rejected in Rat::from_str: " + s);
        }
        auto slash = s.find('/');
        if (slash == std::string::npos) {
            return Rat((i128)std::stoll(s), 1);
        }
        i128 n = (i128)std::stoll(s.substr(0, slash));
        i128 d = (i128)std::stoll(s.substr(slash + 1));
        return Rat(n, d);
    }

    bool is_zero() const { return num == 0; }
    bool operator==(const Rat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Rat& o) const { return !(*this == o); }

    Rat operator+(const Rat& o) const { return Rat(num * o.den + o.num * den, den * o.den); }
    Rat operator-(const Rat& o) const { return Rat(num * o.den - o.num * den, den * o.den); }
    Rat operator-() const { return Rat(-num, den); }
    Rat operator*(const Rat& o) const { return Rat(num * o.num, den * o.den); }
    Rat operator/(const Rat& o) const {
        if (o.num == 0) throw std::runtime_error("Division by zero in Rat");
        return Rat(num * o.den, den * o.num);
    }
};

// Element a + b * omega in Q(omega_3), where omega^2 + omega + 1 = 0
struct QOmega {
    Rat a, b;
    QOmega(Rat a_ = Rat(0), Rat b_ = Rat(0)) : a(a_), b(b_) {}
    static QOmega omega() { return QOmega(Rat(0), Rat(1)); }
    static QOmega omega2() { return QOmega(Rat(-1), Rat(-1)); }

    bool is_zero() const { return a.is_zero() && b.is_zero(); }
    bool operator==(const QOmega& o) const { return a == o.a && b == o.b; }
    bool operator!=(const QOmega& o) const { return !(*this == o); }

    QOmega operator+(const QOmega& o) const { return QOmega(a + o.a, b + o.b); }
    QOmega operator-(const QOmega& o) const { return QOmega(a - o.a, b - o.b); }
    QOmega operator-() const { return QOmega(-a, -b); }
    QOmega operator*(const QOmega& o) const {
        Rat ac = a * o.a, bd = b * o.b, ad_bc = a * o.b + b * o.a;
        return QOmega(ac - bd, ad_bc - bd);
    }
};

// Element c0 + c1*z + c2*z^2 + c3*z^3 in Q(zeta_8) = Q[z]/(z^4 + 1)
struct QZeta8 {
    std::array<Rat, 4> c;
    QZeta8(Rat c0 = Rat(0), Rat c1 = Rat(0), Rat c2 = Rat(0), Rat c3 = Rat(0))
        : c{c0, c1, c2, c3} {}

    static QZeta8 from_json(const JsonVal& v) {
        if (v.type != JsonVal::J_ARR || v.arr.size() != 4)
            throw std::runtime_error("Invalid QZeta8 JSON entry");
        return QZeta8(Rat::from_str(v[0].s_val), Rat::from_str(v[1].s_val),
                      Rat::from_str(v[2].s_val), Rat::from_str(v[3].s_val));
    }

    bool operator==(const QZeta8& o) const { return c == o.c; }
    bool operator!=(const QZeta8& o) const { return c != o.c; }

    QZeta8 operator+(const QZeta8& o) const {
        return QZeta8(c[0] + o.c[0], c[1] + o.c[1], c[2] + o.c[2], c[3] + o.c[3]);
    }
    QZeta8 operator-(const QZeta8& o) const {
        return QZeta8(c[0] - o.c[0], c[1] - o.c[1], c[2] - o.c[2], c[3] - o.c[3]);
    }
    QZeta8 operator-() const {
        return QZeta8(-c[0], -c[1], -c[2], -c[3]);
    }
    QZeta8 operator*(const QZeta8& o) const {
        // z^4 = -1, z^5 = -z, z^6 = -z^2
        std::array<Rat, 4> res = {Rat(0), Rat(0), Rat(0), Rat(0)};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                Rat prod = c[i] * o.c[j];
                if (i + j < 4) res[i + j] = res[i + j] + prod;
                else res[i + j - 4] = res[i + j - 4] - prod;
            }
        return QZeta8(res[0], res[1], res[2], res[3]);
    }
};

// Element a0 + a1*lam + a2*lam^2 in Z[lambda]/(lambda^3 + 3*lambda^2 - 1), so lam^3 = 1 - 3*lam^2
struct ZLam {
    std::array<i64, 3> a;
    ZLam(i64 a0 = 0, i64 a1 = 0, i64 a2 = 0) : a{a0, a1, a2} {}

    static ZLam from_json(const JsonVal& v) {
        if (v.type != JsonVal::J_ARR || v.arr.size() != 3)
            throw std::runtime_error("Invalid ZLam JSON entry");
        return ZLam(v[0].i_val, v[1].i_val, v[2].i_val);
    }

    bool operator==(const ZLam& o) const { return a == o.a; }
    bool operator!=(const ZLam& o) const { return a != o.a; }

    ZLam operator+(const ZLam& o) const { return ZLam(a[0] + o.a[0], a[1] + o.a[1], a[2] + o.a[2]); }
    ZLam operator*(const ZLam& o) const {
        // Degree up to 4: p0 + p1*L + p2*L^2 + p3*L^3 + p4*L^4
        // L^3 = 1 - 3*L^2
        // L^4 = L - 3*L^3 = L - 3*(1 - 3*L^2) = -3 + L + 9*L^2
        i128 p[5] = {0, 0, 0, 0, 0};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                p[i + j] += (i128)a[i] * o.a[j];
        i128 c0 = p[0] + p[3] - 3 * p[4];
        i128 c1 = p[1] + p[4];
        i128 c2 = p[2] - 3 * p[3] + 9 * p[4];
        return ZLam((i64)c0, (i64)c1, (i64)c2);
    }
};

// Exact Laurent polynomial sum_{k=-2}^{2} c[k+2] * eps^k over Rat (zero truncation on quadratic products of [-1..1] weights!)
struct LaurentRat {
    std::array<Rat, 5> c; // index k+2 for power k in {-2, -1, 0, 1, 2}
    LaurentRat() : c{Rat(0), Rat(0), Rat(0), Rat(0), Rat(0)} {}

    Rat coeff(int deg) const { return c[deg + 2]; }
    void set_coeff(int deg, Rat val) { c[deg + 2] = val; }

    static LaurentRat from_json_deg1(const JsonVal& v) {
        LaurentRat out;
        out.set_coeff(-1, Rat::from_str(v.at("-1").s_val));
        out.set_coeff(0,  Rat::from_str(v.at("0").s_val));
        out.set_coeff(1,  Rat::from_str(v.at("1").s_val));
        return out;
    }

    LaurentRat operator+(const LaurentRat& o) const {
        LaurentRat out;
        for (int i = 0; i < 5; ++i) out.c[i] = c[i] + o.c[i];
        return out;
    }
    // Multiply two [-1..1]-supported Laurent polynomials into exact [-2..2] Laurent polynomial
    static LaurentRat mul_deg1(const LaurentRat& x, const LaurentRat& y) {
        LaurentRat out;
        for (int dx = -1; dx <= 1; ++dx)
            for (int dy = -1; dy <= 1; ++dy)
                out.set_coeff(dx + dy, out.coeff(dx + dy) + x.coeff(dx) * y.coeff(dy));
        return out;
    }
};

// ============================================================================
// 2. Generic K_4 Pair-Source Semantics & Constructive AME(4,3) Separator
// ============================================================================
enum PairIdx { P01 = 0, P23 = 1, P02 = 2, P13 = 3, P03 = 4, P12 = 5 };

template <typename Ring, int D>
struct WeightsK4 {
    Ring W[6][D][D];
    WeightsK4() {
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < D; ++i)
                for (int j = 0; j < D; ++j)
                    W[p][i][j] = Ring();
    }
};

template <typename Ring, int D>
using Tensor4 = std::array<Ring, D * D * D * D>;

template <int D>
constexpr int idx4(int i, int j, int k, int l) {
    return ((i * D + j) * D + k) * D + l;
}

template <typename Ring, int D>
Tensor4<Ring, D> eval_k4_amplitudes(const WeightsK4<Ring, D>& g) {
    Tensor4<Ring, D> out{};
    for (int i = 0; i < D; ++i)
        for (int j = 0; j < D; ++j)
            for (int k = 0; k < D; ++k)
                for (int l = 0; l < D; ++l) {
                    out[idx4<D>(i, j, k, l)] =
                        g.W[P01][i][j] * g.W[P23][k][l] +
                        g.W[P02][i][k] * g.W[P13][j][l] +
                        g.W[P03][i][l] * g.W[P12][j][k];
                }
    return out;
}

template <int D>
Tensor4<LaurentRat, D> eval_k4_laurent(const WeightsK4<LaurentRat, D>& g) {
    Tensor4<LaurentRat, D> out{};
    for (int i = 0; i < D; ++i)
        for (int j = 0; j < D; ++j)
            for (int k = 0; k < D; ++k)
                for (int l = 0; l < D; ++l) {
                    out[idx4<D>(i, j, k, l)] =
                        LaurentRat::mul_deg1(g.W[P01][i][j], g.W[P23][k][l]) +
                        LaurentRat::mul_deg1(g.W[P02][i][k], g.W[P13][j][l]) +
                        LaurentRat::mul_deg1(g.W[P03][i][l], g.W[P12][j][k]);
                }
    return out;
}

template <typename Ring, int D>
bool tensors_equal(const Tensor4<Ring, D>& A, const Tensor4<Ring, D>& B) {
    for (size_t idx = 0; idx < A.size(); ++idx)
        if (A[idx] != B[idx]) return false;
    return true;
}

QOmega det3(const QOmega M[3][3]) {
    return M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
         - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
         + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
}

void contract01(const Tensor4<QOmega, 3>& T, const std::array<QOmega, 3>& u,
                const std::array<QOmega, 3>& v, QOmega M[3][3]) {
    for (int k = 0; k < 3; ++k)
        for (int l = 0; l < 3; ++l) {
            QOmega s;
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j)
                    s = s + u[i] * v[j] * T[idx4<3>(i, j, k, l)];
            M[k][l] = s;
        }
}

bool is_valid_ame43_standard(const Tensor4<QOmega, 3>& T) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 3; ++k)
                for (int l = 0; l < 3; ++l) {
                    QOmega expected = (k == (i + j) % 3 && l == (i + 2 * j) % 3) ? QOmega(Rat(1)) : QOmega(Rat(0));
                    if (T[idx4<3>(i, j, k, l)] != expected) return false;
                }
    return true;
}

bool construct_ame43_separator_witness(const WeightsK4<QOmega, 3>& g, const QOmega& c,
                                       std::array<QOmega, 3>& u_out, std::array<QOmega, 3>& v_out) {
    if (c.is_zero()) return false;
    auto find_orth_nonzero_prod = [](const std::array<QOmega, 3>& w) -> std::pair<bool, std::array<QOmega, 3>> {
        bool z0 = w[0].is_zero(), z1 = w[1].is_zero(), z2 = w[2].is_zero();
        if (z0 && z1 && z2) return {true, {QOmega(Rat(1)), QOmega(Rat(1)), QOmega(Rat(1))}};
        if (!z0 && !z1 && z2) return {true, {w[1], -w[0], QOmega(Rat(1))}};
        if (!z0 && z1 && !z2) return {true, {w[2], QOmega(Rat(1)), -w[0]}};
        if (z0 && !z1 && !z2) return {true, {QOmega(Rat(1)), w[2], -w[1]}};
        if (!z0 && !z1 && !z2) return {true, {w[1] * w[2], w[0] * w[2], QOmega(Rat(-2)) * w[0] * w[1]}};
        return {false, {QOmega(Rat(0)), QOmega(Rat(0)), QOmega(Rat(0))}};
    };

    {
        std::array<QOmega, 3> col0 = {g.W[P01][0][0], g.W[P01][1][0], g.W[P01][2][0]};
        auto [ok, u] = find_orth_nonzero_prod(col0);
        if (ok) { u_out = u; v_out = {QOmega(Rat(1)), QOmega(Rat(0)), QOmega(Rat(0))}; return true; }
    }
    {
        std::array<QOmega, 3> col1 = {g.W[P01][0][1], g.W[P01][1][1], g.W[P01][2][1]};
        auto [ok, u] = find_orth_nonzero_prod(col1);
        if (ok) { u_out = u; v_out = {QOmega(Rat(0)), QOmega(Rat(1)), QOmega(Rat(0))}; return true; }
    }
    {
        std::array<QOmega, 3> col01 = {
            g.W[P01][0][0] + g.W[P01][0][1],
            g.W[P01][1][0] + g.W[P01][1][1],
            g.W[P01][2][0] + g.W[P01][2][1]
        };
        auto [ok, u] = find_orth_nonzero_prod(col01);
        if (ok) { u_out = u; v_out = {QOmega(Rat(1)), QOmega(Rat(1)), QOmega(Rat(0))}; return true; }
    }
    for (int r = 0; r < 3; ++r) {
        std::array<QOmega, 3> row_r = {g.W[P01][r][0], g.W[P01][r][1], g.W[P01][r][2]};
        auto [ok, v] = find_orth_nonzero_prod(row_r);
        if (ok) {
            u_out = {QOmega(Rat(r == 0 ? 1 : 0)), QOmega(Rat(r == 1 ? 1 : 0)), QOmega(Rat(r == 2 ? 1 : 0))};
            v_out = v;
            return true;
        }
    }
    return false;
}

// ============================================================================
// 3. Perfect Matchings Generator for General Even K_N & Exact F_p Jacobians
// ============================================================================
using Edge = std::pair<int, int>;
using Matching = std::vector<Edge>;

void gen_perfect_matchings_rec(int mask, int n, Matching& cur, std::vector<Matching>& all) {
    if (mask == (1 << n) - 1) {
        all.push_back(cur);
        return;
    }
    int u = 0;
    while (mask & (1 << u)) ++u;
    for (int v = u + 1; v < n; ++v) {
        if (!(mask & (1 << v))) {
            cur.push_back({u, v});
            gen_perfect_matchings_rec(mask | (1 << u) | (1 << v), n, cur, all);
            cur.pop_back();
        }
    }
}

std::vector<Matching> get_perfect_matchings(int n) {
    std::vector<Matching> all;
    Matching cur;
    gen_perfect_matchings_rec(0, n, cur, all);
    return all;
}

i64 mod_norm(i128 x, i64 p) {
    i64 r = (i64)(x % p);
    return r < 0 ? r + p : r;
}

i64 mod_pow(i64 base, i64 exp, i64 mod) {
    i64 res = 1;
    base = mod_norm(base, mod);
    while (exp > 0) {
        if (exp & 1) res = mod_norm((i128)res * base, mod);
        base = mod_norm((i128)base * base, mod);
        exp >>= 1;
    }
    return res;
}

int rank_mod_p(std::vector<std::vector<i64>>& M, i64 p) {
    int nrows = (int)M.size();
    if (nrows == 0) return 0;
    int ncols = (int)M[0].size();
    int r = 0;
    for (int col = 0; col < ncols && r < nrows; ++col) {
        int piv = -1;
        for (int i = r; i < nrows; ++i) {
            if (M[i][col] % p != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        std::swap(M[r], M[piv]);
        i64 inv = mod_pow(M[r][col], p - 2, p);
        for (int j = col; j < ncols; ++j)
            M[r][j] = mod_norm((i128)M[r][j] * inv, p);
        for (int i = 0; i < nrows; ++i) {
            if (i != r && M[i][col] != 0) {
                i64 fac = M[i][col];
                for (int j = col; j < ncols; ++j)
                    M[i][j] = mod_norm((i128)M[i][j] - (i128)fac * M[r][j], p);
            }
        }
        ++r;
    }
    return r;
}

// Model A: K_4 pair sources
int jacobian_rank_model_A(int d, i64 p, uint64_t seed = 20261127ULL) {
    std::mt19937_64 rng(seed);
    int nvars = 6 * d * d, neqs = d * d * d * d;
    std::vector<i64> W(nvars);
    for (int i = 0; i < nvars; ++i) W[i] = (i64)(rng() % (p - 1) + 1);
    std::vector<std::vector<i64>> J(neqs, std::vector<i64>(nvars, 0));
    int row = 0;
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            for (int k = 0; k < d; ++k)
                for (int l = 0; l < d; ++l) {
                    int id01 = 0 * d * d + i * d + j, id23 = 1 * d * d + k * d + l;
                    int id02 = 2 * d * d + i * d + k, id13 = 3 * d * d + j * d + l;
                    int id03 = 4 * d * d + i * d + l, id12 = 5 * d * d + j * d + k;
                    J[row][id01] = W[id23]; J[row][id23] = W[id01];
                    J[row][id02] = W[id13]; J[row][id13] = W[id02];
                    J[row][id03] = W[id12]; J[row][id12] = W[id03];
                    ++row;
                }
    return rank_mod_p(J, p);
}

// Model B: K_4 loop-Hafnian (pair sources W + 1-photon coherent sources V)
int jacobian_rank_model_B(int d, i64 p, uint64_t seed = 20261128ULL) {
    std::mt19937_64 rng(seed);
    int base_v = 6 * d * d;
    int nvars = base_v + 4 * d, neqs = d * d * d * d;
    std::vector<i64> X(nvars);
    for (int i = 0; i < nvars; ++i) X[i] = (i64)(rng() % (p - 1) + 1);
    std::vector<std::vector<i64>> J(neqs, std::vector<i64>(nvars, 0));
    // Ordered edges matching PairIdx: (0,1), (2,3), (0,2), (1,3), (0,3), (1,2)
    const int pairs[6][4] = {
        {0,1, 2,3}, {2,3, 0,1}, {0,2, 1,3}, {1,3, 0,2}, {0,3, 1,2}, {1,2, 0,3}
    };
    const int comp_edge[6] = {1, 0, 3, 2, 5, 4};
    int row = 0;
    for (int c0 = 0; c0 < d; ++c0)
        for (int c1 = 0; c1 < d; ++c1)
            for (int c2 = 0; c2 < d; ++c2)
                for (int c3 = 0; c3 < d; ++c3) {
                    int c[4] = {c0, c1, c2, c3};
                    // Pair-pair + (2+1+1) terms
                    for (int e = 0; e < 6; ++e) {
                        int r = pairs[e][0], s = pairs[e][1], t = pairs[e][2], u = pairs[e][3];
                        int id_w = e * d * d + c[r] * d + c[s];
                        int id_w_comp = comp_edge[e] * d * d + c[t] * d + c[u];
                        int vt = base_v + t * d + c[t], vu = base_v + u * d + c[u];
                        // d/d(W_e): W_{comp} + V_t * V_u
                        J[row][id_w] = mod_norm((i128)X[id_w_comp] + (i128)X[vt] * X[vu], p);
                        // d/d(V_t) and d/d(V_u) from W_e * V_t * V_u
                        J[row][vt] = mod_norm((i128)J[row][vt] + (i128)X[id_w] * X[vu], p);
                        J[row][vu] = mod_norm((i128)J[row][vu] + (i128)X[id_w] * X[vt], p);
                    }
                    // (1+1+1+1) term: V0 * V1 * V2 * V3
                    for (int r = 0; r < 4; ++r) {
                        i64 prod = 1;
                        for (int q = 0; q < 4; ++q)
                            if (q != r) prod = mod_norm((i128)prod * X[base_v + q * d + c[q]], p);
                        int vr = base_v + r * d + c[r];
                        J[row][vr] = mod_norm((i128)J[row][vr] + prod, p);
                    }
                    ++row;
                }
    return rank_mod_p(J, p);
}

// Model C1 (include_pairs=false) & Model C2 (include_pairs=true): (3+1) [+ (2+2)] hypergraph
int jacobian_rank_model_C1_C2(int d, bool include_pairs, i64 p, uint64_t seed = 20261129ULL) {
    std::mt19937_64 rng(seed);
    int h_block = d * d * d;
    int base_v = 4 * h_block;
    int base_w = base_v + 4 * d;
    int nvars = base_w + (include_pairs ? 6 * d * d : 0);
    int neqs = d * d * d * d;
    std::vector<i64> X(nvars);
    for (int i = 0; i < nvars; ++i) X[i] = (i64)(rng() % (p - 1) + 1);
    std::vector<std::vector<i64>> J(neqs, std::vector<i64>(nvars, 0));
    int row = 0;
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            for (int k = 0; k < d; ++k)
                for (int l = 0; l < d; ++l) {
                    int h0 = 0 * h_block + (j * d + k) * d + l, v0 = base_v + 0 * d + i;
                    int h1 = 1 * h_block + (i * d + k) * d + l, v1 = base_v + 1 * d + j;
                    int h2 = 2 * h_block + (i * d + j) * d + l, v2 = base_v + 2 * d + k;
                    int h3 = 3 * h_block + (i * d + j) * d + k, v3 = base_v + 3 * d + l;
                    J[row][h0] = X[v0]; J[row][v0] = mod_norm(J[row][v0] + X[h0], p);
                    J[row][h1] = X[v1]; J[row][v1] = mod_norm(J[row][v1] + X[h1], p);
                    J[row][h2] = X[v2]; J[row][v2] = mod_norm(J[row][v2] + X[h2], p);
                    J[row][h3] = X[v3]; J[row][v3] = mod_norm(J[row][v3] + X[h3], p);
                    if (include_pairs) {
                        int id01 = base_w + 0 * d * d + i * d + j, id23 = base_w + 1 * d * d + k * d + l;
                        int id02 = base_w + 2 * d * d + i * d + k, id13 = base_w + 3 * d * d + j * d + l;
                        int id03 = base_w + 4 * d * d + i * d + l, id12 = base_w + 5 * d * d + j * d + k;
                        J[row][id01] = X[id23]; J[row][id23] = X[id01];
                        J[row][id02] = X[id13]; J[row][id13] = X[id02];
                        J[row][id03] = X[id12]; J[row][id12] = X[id03];
                    }
                    ++row;
                }
    return rank_mod_p(J, p);
}

// Model C3: 6-vertex 3-uniform hypergraph with 2 heralds {4,5} in mode 0
// 6 splits {r,s,4} | {t,u,5}: 12 tensors of size d^2 (108 vars at d=3)
int jacobian_rank_model_C3(int d, i64 p, uint64_t seed = 20261130ULL) {
    std::mt19937_64 rng(seed);
    // 6 ordered pairs (r<s) for herald 4, and 6 ordered pairs (t<u) for herald 5
    int block = d * d;
    int nvars = 12 * block, neqs = d * d * d * d;
    std::vector<i64> X(nvars);
    for (int i = 0; i < nvars; ++i) X[i] = (i64)(rng() % (p - 1) + 1);
    std::vector<std::vector<i64>> J(neqs, std::vector<i64>(nvars, 0));
    const int splits[6][4] = {
        {0,1, 2,3}, {2,3, 0,1}, {0,2, 1,3}, {1,3, 0,2}, {0,3, 1,2}, {1,2, 0,3}
    };
    const int comp[6] = {1, 0, 3, 2, 5, 4};
    int row = 0;
    for (int c0 = 0; c0 < d; ++c0)
        for (int c1 = 0; c1 < d; ++c1)
            for (int c2 = 0; c2 < d; ++c2)
                for (int c3 = 0; c3 < d; ++c3) {
                    int c[4] = {c0, c1, c2, c3};
                    for (int s = 0; s < 6; ++s) {
                        int r0 = splits[s][0], r1 = splits[s][1], t0 = splits[s][2], t1 = splits[s][3];
                        int id4 = s * block + c[r0] * d + c[r1];
                        int id5 = (6 + comp[s]) * block + c[t0] * d + c[t1];
                        J[row][id4] = mod_norm(J[row][id4] + X[id5], p);
                        J[row][id5] = mod_norm(J[row][id5] + X[id4], p);
                    }
                    ++row;
                }
    return rank_mod_p(J, p);
}

// Model D: K_{4+h} pair sources with h heralds fixed to mode 0 (h=2 -> K_6, 15 PMs; h=4 -> K_8, 105 PMs)
int jacobian_rank_model_D_heralded(int n_total, int d, i64 p, uint64_t seed = 20261131ULL) {
    std::mt19937_64 rng(seed);
    auto pms = get_perfect_matchings(n_total);
    // Map each edge (u < v) and active mode pair (cu, cv) to a variable index:
    // Signal vertices {0..3} have modes {0..d-1}; herald vertices {4..n_total-1} are fixed to mode 0.
    std::map<std::tuple<int,int,int,int>, int> var_idx;
    int nvars = 0;
    for (int u = 0; u < n_total; ++u)
        for (int v = u + 1; v < n_total; ++v) {
            int du = (u < 4) ? d : 1;
            int dv = (v < 4) ? d : 1;
            for (int cu = 0; cu < du; ++cu)
                for (int cv = 0; cv < dv; ++cv)
                    var_idx[{u, v, cu, cv}] = nvars++;
        }
    std::vector<i64> X(nvars);
    for (int i = 0; i < nvars; ++i) X[i] = (i64)(rng() % (p - 1) + 1);

    int neqs = d * d * d * d;
    std::vector<std::vector<i64>> J(neqs, std::vector<i64>(nvars, 0));
    int row = 0;
    int m_edges = n_total / 2;
    for (int c0 = 0; c0 < d; ++c0)
        for (int c1 = 0; c1 < d; ++c1)
            for (int c2 = 0; c2 < d; ++c2)
                for (int c3 = 0; c3 < d; ++c3) {
                    std::vector<int> c(n_total, 0);
                    c[0] = c0; c[1] = c1; c[2] = c2; c[3] = c3;
                    for (const auto& pm : pms) {
                        std::vector<int> ids(m_edges);
                        for (int e = 0; e < m_edges; ++e) {
                            auto [u, v] = pm[e];
                            ids[e] = var_idx[{u, v, c[u], c[v]}];
                        }
                        for (int e = 0; e < m_edges; ++e) {
                            i64 prod = 1;
                            for (int f = 0; f < m_edges; ++f)
                                if (f != e) prod = mod_norm((i128)prod * X[ids[f]], p);
                            J[row][ids[e]] = mod_norm((i128)J[row][ids[e]] + prod, p);
                        }
                    }
                    ++row;
                }
    return rank_mod_p(J, p);
}

// ============================================================================
// 4. Exhaustive F_2 Census of M_{4,2}(F_2) (16-bit Bitmask Engine)
// ============================================================================
int count_m42_f2_and_check_tmiss(bool& tmiss_absent_out) {
    // Build the 226 rank-<=1 4x4 matrices over F_2 on a bipartition (A0, A1) | (B0, B1)
    auto build_bip_cone = [](int a0, int a1, int b0, int b1) -> std::vector<uint16_t> {
        std::vector<uint16_t> cone;
        std::vector<bool> seen(65536, false);
        for (int u = 0; u < 16; ++u) {
            for (int v = 0; v < 16; ++v) {
                uint16_t tensor = 0;
                for (int idx = 0; idx < 16; ++idx) {
                    int c[4] = {(idx >> 3) & 1, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1};
                    int ua = (c[a0] << 1) | c[a1];
                    int vb = (c[b0] << 1) | c[b1];
                    if (((u >> ua) & 1) && ((v >> vb) & 1)) {
                        tensor ^= (uint16_t)(1u << idx);
                    }
                }
                if (!seen[tensor]) {
                    seen[tensor] = true;
                    cone.push_back(tensor);
                }
            }
        }
        return cone;
    };

    auto C01 = build_bip_cone(0, 1, 2, 3);
    auto C02 = build_bip_cone(0, 2, 1, 3);
    auto C03 = build_bip_cone(0, 3, 1, 2);

    std::vector<bool> sum01_02(65536, false);
    for (uint16_t x : C01)
        for (uint16_t y : C02)
            sum01_02[x ^ y] = true;

    std::vector<bool> reachable(65536, false);
    for (int xy = 0; xy < 65536; ++xy) {
        if (!sum01_02[xy]) continue;
        for (uint16_t z : C03)
            reachable[xy ^ z] = true;
    }

    int count = 0;
    for (int t = 0; t < 65536; ++t)
        if (reachable[t]) ++count;

    // T_miss = |0000> + |0111> + |1001> + |1010> + |1100>
    uint16_t t_miss = (1u << 0) | (1u << 7) | (1u << 9) | (1u << 10) | (1u << 12);
    tmiss_absent_out = !reachable[t_miss];
    return count;
}

// ============================================================================
// 5. 105-Matching K_8 4-Herald Evaluator & Closed-Form Q(zeta_8) Blueprint
// ============================================================================
struct K8WeightsQZeta8 {
    QZeta8 W_sig[6][3][3];
    QZeta8 U_sh[4][4][3]; // [s in 0..3][h_idx in 0..3 -> vertex 4+h_idx][mode 0..2]
    QZeta8 H_hh[6];       // (4,5),(4,6),(4,7),(5,6),(5,7),(6,7)
};

K8WeightsQZeta8 build_closed_form_k8_qzeta8() {
    QZeta8 z(Rat(0), Rat(1), Rat(0), Rat(0));
    QZeta8 ii(Rat(0), Rat(0), Rat(1), Rat(0)); // z^2 = i
    QZeta8 alpha(Rat(0), Rat(1, 2), Rat(0), Rat(1, 2)); // (z + z^3)/2, alpha^2 = -1/2

    K8WeightsQZeta8 out;
    out.H_hh[0] = QZeta8(Rat(1));
    out.H_hh[5] = QZeta8(Rat(1));

    // Parity basis U_hat_{s, h}
    QZeta8 U_hat[4][4][3];
    Rat lam[4] = {Rat(1), Rat(1), Rat(-1), Rat(-1)};
    QZeta8 cc[4] = {ii, -ii, ii, -ii};
    QZeta8 dd[4] = {-ii, ii, -ii, ii};
    for (int s = 0; s < 4; ++s) {
        U_hat[s][0][0] = alpha;                     U_hat[s][0][1] = QZeta8(Rat(1));       U_hat[s][0][2] = QZeta8(Rat(0));
        U_hat[s][1][0] = QZeta8(lam[s]) * alpha;    U_hat[s][1][1] = QZeta8(-lam[s]);      U_hat[s][1][2] = QZeta8(Rat(0));
        U_hat[s][2][0] = QZeta8(Rat(0));            U_hat[s][2][1] = QZeta8(Rat(1));       U_hat[s][2][2] = QZeta8(Rat(0));
        U_hat[s][3][0] = cc[s];                     U_hat[s][3][1] = dd[s];                U_hat[s][3][2] = QZeta8(Rat(0));
    }

    // Signal pairs: 0:(0,1), 1:(2,3), 2:(0,2), 3:(1,3), 4:(0,3), 5:(1,2)
    const int sig_pairs[6][2] = {{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
    const int comp[6] = {1, 0, 3, 2, 5, 4};
    const Rat gamma[6] = {Rat(1), Rat(-3, 2), Rat(1), Rat(3), Rat(1), Rat(-3, 2)};
    const Rat s_sgn[6] = {Rat(2), Rat(2), Rat(-2), Rat(2), Rat(-2), Rat(-2)};

    QZeta8 W_hat[6][3][3];
    for (int b = 0; b < 6; ++b) {
        int bp = comp[b];
        int t = sig_pairs[b][0], u = sig_pairs[b][1];
        Rat scale = s_sgn[bp] / gamma[bp];
        W_hat[b][2][2] = QZeta8(gamma[b]);
        for (int r = 0; r < 2; ++r) {
            for (int c = 0; c < 2; ++c) {
                QZeta8 j_rc = (r == 0 && c == 1) ? QZeta8(-scale) : ((r == 1 && c == 0) ? QZeta8(scale) : QZeta8(Rat(0)));
                QZeta8 m_eff = U_hat[t][0][r] * U_hat[u][1][c]
                             + U_hat[t][1][r] * U_hat[u][0][c]
                             + U_hat[t][2][r] * U_hat[u][3][c]
                             + U_hat[t][3][r] * U_hat[u][2][c];
                W_hat[b][r][c] = j_rc - m_eff;
            }
        }
    }

    // Transform back via B^{-1} = diag(1, (1/2)[[1, 1], [1, -1]])
    QZeta8 Binv[3][3];
    Binv[0][0] = QZeta8(Rat(1));
    Binv[1][1] = QZeta8(Rat(1, 2)); Binv[1][2] = QZeta8(Rat(1, 2));
    Binv[2][1] = QZeta8(Rat(1, 2)); Binv[2][2] = QZeta8(Rat(-1, 2));

    for (int s = 0; s < 4; ++s)
        for (int h = 0; h < 4; ++h)
            for (int i = 0; i < 3; ++i) {
                QZeta8 sum;
                for (int k = 0; k < 3; ++k) sum = sum + Binv[i][k] * U_hat[s][h][k];
                out.U_sh[s][h][i] = sum;
            }

    for (int b = 0; b < 6; ++b)
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                QZeta8 sum;
                for (int r = 0; r < 3; ++r)
                    for (int c = 0; c < 3; ++c)
                        sum = sum + Binv[i][r] * W_hat[b][r][c] * Binv[c][j]; // Binv symmetric
                out.W_sig[b][i][j] = sum;
            }
    return out;
}

int sig_pair_id(int u, int v) {
    if (u == 0 && v == 1) return 0;
    if (u == 2 && v == 3) return 1;
    if (u == 0 && v == 2) return 2;
    if (u == 1 && v == 3) return 3;
    if (u == 0 && v == 3) return 4;
    if (u == 1 && v == 2) return 5;
    throw std::runtime_error("Invalid signal pair");
}

int her_pair_id(int u, int v) {
    if (u == 4 && v == 5) return 0;
    if (u == 4 && v == 6) return 1;
    if (u == 4 && v == 7) return 2;
    if (u == 5 && v == 6) return 3;
    if (u == 5 && v == 7) return 4;
    if (u == 6 && v == 7) return 5;
    throw std::runtime_error("Invalid herald pair");
}

Tensor4<QZeta8, 3> eval_k8_105pm_qzeta8(const K8WeightsQZeta8& K, const std::vector<Matching>& pms105) {
    Tensor4<QZeta8, 3> out{};
    for (int c0 = 0; c0 < 3; ++c0)
        for (int c1 = 0; c1 < 3; ++c1)
            for (int c2 = 0; c2 < 3; ++c2)
                for (int c3 = 0; c3 < 3; ++c3) {
                    int c[8] = {c0, c1, c2, c3, 0, 0, 0, 0};
                    QZeta8 amp;
                    for (const auto& pm : pms105) {
                        QZeta8 prod(Rat(1));
                        for (auto [u, v] : pm) {
                            if (v < 4) prod = prod * K.W_sig[sig_pair_id(u, v)][c[u]][c[v]];
                            else if (u < 4 && v >= 4) prod = prod * K.U_sh[u][v - 4][c[u]];
                            else prod = prod * K.H_hh[her_pair_id(u, v)];
                        }
                        amp = amp + prod;
                    }
                    out[idx4<3>(c0, c1, c2, c3)] = amp;
                }
    return out;
}

bool verify_k8_105pm_mod_p(const JsonVal& cert, i64 p, const std::vector<Matching>& pms105) {
    i64 W_sig[6][3][3]{}, U_sh[4][4][3]{}, H_hh[6]{};
    for (int b = 0; b < 6; ++b)
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                W_sig[b][i][j] = mod_norm(cert.at("W_sig")[b][i][j].i_val, p);
    for (int s = 0; s < 4; ++s)
        for (int h = 0; h < 4; ++h)
            for (int m = 0; m < 3; ++m)
                U_sh[s][h][m] = mod_norm(cert.at("U_sh")[s][h][m].i_val, p);
    for (int b = 0; b < 6; ++b)
        H_hh[b] = mod_norm(cert.at("H_hh")[b].i_val, p);

    for (int c0 = 0; c0 < 3; ++c0)
        for (int c1 = 0; c1 < 3; ++c1)
            for (int c2 = 0; c2 < 3; ++c2)
                for (int c3 = 0; c3 < 3; ++c3) {
                    int c[8] = {c0, c1, c2, c3, 0, 0, 0, 0};
                    i64 amp = 0;
                    for (const auto& pm : pms105) {
                        i64 prod = 1;
                        for (auto [u, v] : pm) {
                            i64 w = 0;
                            if (v < 4) w = W_sig[sig_pair_id(u, v)][c[u]][c[v]];
                            else if (u < 4 && v >= 4) w = U_sh[u][v - 4][c[u]];
                            else w = H_hh[her_pair_id(u, v)];
                            prod = mod_norm((i128)prod * w, p);
                        }
                        amp = mod_norm(amp + prod, p);
                    }
                    i64 expected = (c2 == (c0 + c1) % 3 && c3 == (c0 + 2 * c1) % 3) ? 1 : 0;
                    if (amp != expected) return false;
                }
    return true;
}

// ============================================================================
// 6. Main Clean-Room V2 Audit Suite
// ============================================================================
int main(int argc, char** argv) {
    std::string cert_path = "02_DISCOVERIES/campaigns/x46a-photonic-ame43/certificates/x46a_certificates.json";
    if (argc > 1) cert_path = argv[1];

    int passed = 0, total = 0;
    auto check = [&](bool cond, const std::string& msg) {
        ++total;
        if (!cond) {
            std::cerr << "[FAIL] " << msg << "\n";
            std::exit(1);
        }
        ++passed;
        std::cout << "[PASS] " << msg << "\n";
    };

    std::cout << "=== Clean-Room V2 Verifier: X-46a (Photonic Pair Sources, K_8 Blueprint & Border Separation) ===\n";

    // Gate 0: Strict zero-float JSON ingestion
    std::ifstream ifs(cert_path);
    check(ifs.good(), "Opened X-46a certificate bundle: " + cert_path);
    std::stringstream buffer;
    buffer << ifs.rdbuf();
    JsonVal root = parse_json_strict(buffer.str());
    check(root.at("campaign").s_val == "x46a-photonic-ame43",
          "Strict zero-float JSON parser ingested x46a_certificates.json (0 float tokens)");

    // Gate 1: All 7 physical models' exact F_p Jacobian ranks (mod 101 and mod 65537)
    const auto& exp_ranks = root.at("expected_jacobian_ranks");
    for (int d : {2, 3, 4, 5}) {
        int exp_r = (int)exp_ranks.at("model_A_k4_pair").at(std::to_string(d)).i_val;
        check(jacobian_rank_model_A(d, 101) == exp_r && jacobian_rank_model_A(d, 65537) == exp_r,
              "Model A (K_4 pair) Jacobian rank at d=" + std::to_string(d) + " equals " + std::to_string(exp_r) + " (mod 101 & 65537)");
    }
    for (int d : {2, 3, 4}) {
        int exp_r = (int)exp_ranks.at("model_B_k4_loop_hafnian").at(std::to_string(d)).i_val;
        check(jacobian_rank_model_B(d, 101) == exp_r && jacobian_rank_model_B(d, 65537) == exp_r,
              "Model B (K_4 loop-Hafnian) Jacobian rank at d=" + std::to_string(d) + " equals " + std::to_string(exp_r) + " (mod 101 & 65537)");
    }
    // Verify exact polynomial identity lhaf(W, V) == omega_{K_4}(W + V^V) - 2 V0 x V1 x V2 x V3 over Rat at d=3
    {
        WeightsK4<Rat, 3> W, W_shift;
        Rat V[4][3];
        std::mt19937_64 rng_id(99991ULL);
        for (int r = 0; r < 4; ++r)
            for (int c = 0; c < 3; ++c)
                V[r][c] = Rat((int)(rng_id() % 9) - 4, (int)(rng_id() % 3) + 1);
        const int pairs[6][4] = {{0,1,2,3},{2,3,0,1},{0,2,1,3},{1,3,0,2},{0,3,1,2},{1,2,0,3}};
        for (int e = 0; e < 6; ++e) {
            int r = pairs[e][0], s = pairs[e][1];
            for (int a = 0; a < 3; ++a)
                for (int b = 0; b < 3; ++b) {
                    W.W[e][a][b] = Rat((int)(rng_id() % 11) - 5, (int)(rng_id() % 3) + 1);
                    W_shift.W[e][a][b] = W.W[e][a][b] + V[r][a] * V[s][b];
                }
        }
        auto om_base = eval_k4_amplitudes<Rat, 3>(W);
        auto om_shift = eval_k4_amplitudes<Rat, 3>(W_shift);
        bool lhaf_ok = true;
        for (int c0 = 0; c0 < 3; ++c0)
            for (int c1 = 0; c1 < 3; ++c1)
                for (int c2 = 0; c2 < 3; ++c2)
                    for (int c3 = 0; c3 < 3; ++c3) {
                        int c[4] = {c0, c1, c2, c3};
                        Rat lhs = om_base[idx4<3>(c0, c1, c2, c3)] + V[0][c0] * V[1][c1] * V[2][c2] * V[3][c3];
                        for (int e = 0; e < 6; ++e)
                            lhs = lhs + W.W[e][c[pairs[e][0]]][c[pairs[e][1]]] * V[pairs[e][2]][c[pairs[e][2]]] * V[pairs[e][3]][c[pairs[e][3]]];
                        Rat rhs = om_shift[idx4<3>(c0, c1, c2, c3)] - Rat(2) * V[0][c0] * V[1][c1] * V[2][c2] * V[3][c3];
                        if (lhs != rhs) lhaf_ok = false;
                    }
        check(lhaf_ok, "Exact Loop-Hafnian collapse identity lhaf(W,V) = omega(W + V^V) - 2 V^{x4} verified over Q (81/81 entries)");
    }
    for (int d : {2, 3, 4}) {
        int exp_r = (int)exp_ranks.at("model_C1_hyper_3plus1").at(std::to_string(d)).i_val;
        check(jacobian_rank_model_C1_C2(d, false, 101) == exp_r && jacobian_rank_model_C1_C2(d, false, 65537) == exp_r,
              "Model C1 ((3+1)-hypergraph) Jacobian rank at d=" + std::to_string(d) + " equals " + std::to_string(exp_r) + " (mod 101 & 65537)");
    }
    {
        int exp_c2 = (int)exp_ranks.at("model_C2_hyper_le3").at("3").i_val;
        check(jacobian_rank_model_C1_C2(3, true, 101) == exp_c2 && jacobian_rank_model_C1_C2(3, true, 65537) == exp_c2,
              "Model C2 (<=3-photon hypergraph) Jacobian rank at d=3 equals " + std::to_string(exp_c2) + "/81 (full)");
        int exp_c3 = (int)exp_ranks.at("model_C3_6v_3uniform_2herald").at("3").i_val;
        check(jacobian_rank_model_C3(3, 101) == exp_c3 && jacobian_rank_model_C3(3, 65537) == exp_c3,
              "Model C3 (6-vertex 3-uniform 2-herald) Jacobian rank at d=3 equals " + std::to_string(exp_c3) + "/81 (full)");
        int exp_k6 = (int)exp_ranks.at("model_D_k6_2herald_pair").at("3").i_val;
        check(jacobian_rank_model_D_heralded(6, 3, 101) == exp_k6 && jacobian_rank_model_D_heralded(6, 3, 65537) == exp_k6,
              "Model D (K_6 15-PM 2-herald pair) Jacobian rank at d=3 equals " + std::to_string(exp_k6) + "/81 (mod 101 & 65537)");
        int exp_k8 = (int)exp_ranks.at("model_D_k8_4herald_pair").at("3").i_val;
        check(jacobian_rank_model_D_heralded(8, 3, 101) == exp_k8 && jacobian_rank_model_D_heralded(8, 3, 65537) == exp_k8,
              "Model D (K_8 105-PM 4-herald pair) Jacobian rank at d=3 equals " + std::to_string(exp_k8) + "/81 (full, mod 101 & 65537)");
    }

    // Gate 2: Exact K_4 positive witnesses from JSON + F_2 exhaustive census + Z[lambda] witness
    const auto& exact_w = root.at("k4_exact_witnesses");
    auto load_rat_k4_d2 = [&](const std::string& name) {
        WeightsK4<Rat, 2> g;
        const auto& jw = exact_w.at(name);
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < 2; ++i)
                for (int j = 0; j < 2; ++j)
                    g.W[p][i][j] = Rat::from_str(jw[p][i][j].s_val);
        return g;
    };
    auto load_rat_k4_d3 = [&](const std::string& name) {
        WeightsK4<Rat, 3> g;
        const auto& jw = exact_w.at(name);
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j)
                    g.W[p][i][j] = Rat::from_str(jw[p][i][j].s_val);
        return g;
    };

    {
        Tensor4<Rat, 2> T_ghz42{}, T_dicke42_d2{};
        T_ghz42[idx4<2>(0,0,0,0)] = Rat(1); T_ghz42[idx4<2>(1,1,1,1)] = Rat(1);
        for (int m = 0; m < 16; ++m)
            if (__builtin_popcount((unsigned)m) == 2) T_dicke42_d2[m] = Rat(1);
        check(tensors_equal<Rat, 2>(eval_k4_amplitudes(load_rat_k4_d2("ghz_4_2")), T_ghz42),
              "JSON witness 'ghz_4_2' verified exact (16/16 amplitudes)");
        check(tensors_equal<Rat, 2>(eval_k4_amplitudes(load_rat_k4_d2("dicke_4_2_half")), T_dicke42_d2),
              "JSON witness 'dicke_4_2_half' verified exact over Q (16/16 amplitudes)");
        check(tensors_equal<Rat, 2>(eval_k4_amplitudes(load_rat_k4_d2("dicke_4_2_int")), T_dicke42_d2),
              "JSON witness 'dicke_4_2_int' verified exact over {0,1} (16/16 amplitudes)");

        Tensor4<Rat, 3> T_ghz43{}, T_bell2{}, T_w4{}, T_dicke2200{};
        for (int i = 0; i < 3; ++i) T_ghz43[idx4<3>(i,i,i,i)] = Rat(1);
        for (int a = 0; a < 2; ++a)
            for (int c = 0; c < 2; ++c)
                T_bell2[idx4<3>(a, 1 - a, c, 1 - c)] = Rat(1);
        T_w4[idx4<3>(1,0,0,0)] = Rat(1); T_w4[idx4<3>(0,1,0,0)] = Rat(1);
        T_w4[idx4<3>(0,0,1,0)] = Rat(1); T_w4[idx4<3>(0,0,0,1)] = Rat(1);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k < 3; ++k)
                    for (int l = 0; l < 3; ++l)
                        if ((i == 0 || i == 2) && (j == 0 || j == 2) && (k == 0 || k == 2) && (l == 0 || l == 2) && (i + j + k + l == 4))
                            T_dicke2200[idx4<3>(i,j,k,l)] = Rat(1);

        check(tensors_equal<Rat, 3>(eval_k4_amplitudes(load_rat_k4_d3("ghz_4_3")), T_ghz43),
              "JSON witness 'ghz_4_3' verified exact (81/81 amplitudes)");
        check(tensors_equal<Rat, 3>(eval_k4_amplitudes(load_rat_k4_d3("w2_tensor_2")), T_bell2),
              "JSON witness 'w2_tensor_2' (|W_2>^{x2}) verified exact (81/81 amplitudes)");
        check(tensors_equal<Rat, 3>(eval_k4_amplitudes(load_rat_k4_d3("w4")), T_w4),
              "JSON witness 'w4' (7-entry {0,1} realization) verified exact (81/81 amplitudes)");
        check(tensors_equal<Rat, 3>(eval_k4_amplitudes(load_rat_k4_d3("dicke_4_2200_int")), T_dicke2200),
              "JSON witness 'dicke_4_2200_int' verified exact (81/81 amplitudes)");
    }

    // Monochromatic Z[omega_3] Dicke |D_4^(2)> witness (from Krenn et al.)
    WeightsK4<QOmega, 3> g_dicke_om;
    Tensor4<QOmega, 3> T_dicke_om{};
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            for (int k = 0; k < 2; ++k)
                for (int l = 0; l < 2; ++l)
                    if (i + j + k + l == 2) T_dicke_om[idx4<3>(i,j,k,l)] = QOmega(Rat(1));
    QOmega w1 = QOmega::omega(), w2 = QOmega::omega2();
    g_dicke_om.W[P01][0][0] = QOmega(Rat(1)); g_dicke_om.W[P01][1][1] = QOmega(Rat(1));
    g_dicke_om.W[P23][0][0] = QOmega(Rat(1)); g_dicke_om.W[P23][1][1] = QOmega(Rat(1));
    g_dicke_om.W[P02][0][0] = w1;             g_dicke_om.W[P02][1][1] = QOmega(Rat(1));
    g_dicke_om.W[P13][0][0] = QOmega(Rat(1)); g_dicke_om.W[P13][1][1] = w2;
    g_dicke_om.W[P03][0][0] = w2;             g_dicke_om.W[P03][1][1] = QOmega(Rat(1));
    g_dicke_om.W[P12][0][0] = QOmega(Rat(1)); g_dicke_om.W[P12][1][1] = w1;
    check(tensors_equal<QOmega, 3>(eval_k4_amplitudes(g_dicke_om), T_dicke_om),
          "Monochromatic Z[omega_3] realization of |D_4^(2)> verified (81/81 amplitudes)");

    // Exhaustive F_2 census & Z[lambda]/(lambda^3+3*lambda^2-1) witness for T_miss
    {
        bool tmiss_absent = false;
        int m42_f2_cnt = count_m42_f2_and_check_tmiss(tmiss_absent);
        check(m42_f2_cnt == 64240 && (65536 - m42_f2_cnt == 1296) && tmiss_absent,
              "Exhaustive F_2 census: |M_{4,2}(F_2)| = 64,240 / 65,536 (missing orbit 1,296) and T_miss not in M_{4,2}(F_2)");

        // Check irreducibility mod 2 of lambda^3 + 3*lambda^2 - 1 === lambda^3 + lambda^2 + 1 (mod 2)
        bool has_f2_root = false;
        for (int x : {0, 1})
            if (((x * x * x + 3 * x * x - 1) & 1) == 0) has_f2_root = true;
        check(!has_f2_root, "Cubic lambda^3 + 3*lambda^2 - 1 has no root in F_2 (irreducible over F_2)");

        WeightsK4<ZLam, 2> g_zlam;
        const auto& jz = exact_w.at("f2_missing_4qubit_zlam");
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < 2; ++i)
                for (int j = 0; j < 2; ++j)
                    g_zlam.W[p][i][j] = ZLam::from_json(jz[p][i][j]);
        Tensor4<ZLam, 2> T_miss_zlam{};
        T_miss_zlam[idx4<2>(0,0,0,0)] = ZLam(1);
        T_miss_zlam[idx4<2>(0,1,1,1)] = ZLam(1);
        T_miss_zlam[idx4<2>(1,0,0,1)] = ZLam(1);
        T_miss_zlam[idx4<2>(1,0,1,0)] = ZLam(1);
        T_miss_zlam[idx4<2>(1,1,0,0)] = ZLam(1);
        check(tensors_equal<ZLam, 2>(eval_k4_amplitudes(g_zlam), T_miss_zlam),
              "JSON witness 'f2_missing_4qubit_zlam' realizes T_miss exact over Z[lambda]/(lambda^3+3*lambda^2-1) (16/16 amplitudes)");
    }

    // Gate 3: Theorem 1 Step 2 exhaustive 216-permutation audit + 200-trial Rank-2 Determinant Separator
    Tensor4<QOmega, 3> T_ame43{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            T_ame43[idx4<3>(i, j, (i + j) % 3, (i + 2 * j) % 3)] = QOmega(Rat(1));
    check(is_valid_ame43_standard(T_ame43), "Standard 9-term AME(4,3) target verified");

    {
        const int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        int one_hot_survivors = 0;
        bool step2_eliminates_all = true;
        for (int pa = 0; pa < 6; ++pa)
            for (int pb = 0; pb < 6; ++pb)
                for (int pc = 0; pc < 6; ++pc) {
                    const int* piA = perms[pa];
                    const int* piB = perms[pb];
                    const int* piC = perms[pc];
                    bool survives_onehot = true;
                    for (int i = 0; i < 3; ++i)
                        for (int j = 0; j < 3; ++j) {
                            int k = (i + j) % 3;
                            bool hit = (piA[i] == j) || (piB[i] == k) || (piC[j] == k);
                            if (!hit) survives_onehot = false;
                        }
                    if (!survives_onehot) continue;
                    ++one_hot_survivors;
                    // Test constructive Theorem 1 Step 2 witness with generic nonzero integer entries
                    i64 A[3][3]{}, B[3][3]{}, C[3][3]{};
                    for (int r = 0; r < 3; ++r) {
                        A[r][piA[r]] = r + 2;
                        B[r][piB[r]] = r + 5;
                        C[r][piC[r]] = r + 11;
                    }
                    int j1 = piB[0];
                    int j2 = 3 - piA[0] - j1;
                    i64 lam1[3] = {1, 0, 0};
                    i64 lam2[3] = {0, 0, 0}; lam2[j1] = 1; lam2[j2] = 1;
                    i64 lam3[3] = {0, 0, 0};
                    lam3[piC[j1]] += C[j2][j2];
                    lam3[j2]      -= C[j1][piC[j1]];
                    auto quad = [](const i64 u[3], const i64 M[3][3], const i64 v[3]) {
                        i64 s = 0;
                        for (int a = 0; a < 3; ++a)
                            for (int b = 0; b < 3; ++b) s += u[a] * M[a][b] * v[b];
                        return s;
                    };
                    i64 v4_lstar = 0;
                    int lstar = (2 * j2) % 3;
                    for (int i = 0; i < 3; ++i)
                        for (int j = 0; j < 3; ++j)
                            if ((i + 2 * j) % 3 == lstar)
                                v4_lstar += lam1[i] * lam2[j] * lam3[(i + j) % 3];
                    if (quad(lam1, A, lam2) != 0 || quad(lam1, B, lam3) != 0 || quad(lam2, C, lam3) != 0 || v4_lstar == 0)
                        step2_eliminates_all = false;
                }
        check(one_hot_survivors == 6 && step2_eliminates_all,
              "Theorem 1 Step 2 verified across all 216 S_3^3 permutation triples (6 one-hot survivors, 6/6 killed by constructive witness)");
    }

    {
        std::mt19937_64 rng(424242ULL);
        bool all_separated = true;
        for (int trial = 0; trial < 200; ++trial) {
            WeightsK4<QOmega, 3> g_test;
            if (trial < 18) {
                int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
                int p_id = trial % 6;
                for (int i = 0; i < 3; ++i)
                    g_test.W[P01][i][perms[p_id][i]] = QOmega(Rat((trial / 6) + i + 1), Rat(trial % 2));
            } else {
                for (int p = 0; p < 6; ++p)
                    for (int i = 0; i < 3; ++i)
                        for (int j = 0; j < 3; ++j)
                            g_test.W[p][i][j] = QOmega(Rat((int)(rng() % 7) - 3), Rat((int)(rng() % 5) - 2));
            }
            std::array<QOmega, 3> u, v;
            bool ok = construct_ame43_separator_witness(g_test, QOmega(Rat(1)), u, v);
            if (!ok) { all_separated = false; break; }
            QOmega dot;
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j)
                    dot = dot + u[i] * v[j] * g_test.W[P01][i][j];
            QOmega M_graph[3][3], M_ame[3][3];
            contract01(eval_k4_amplitudes(g_test), u, v, M_graph);
            contract01(T_ame43, u, v, M_ame);
            if (!dot.is_zero() || !det3(M_graph).is_zero() || det3(M_ame).is_zero()) {
                all_separated = false; break;
            }
        }
        check(all_separated, "Constructive rank-2 determinant separator separates 200/200 random & adversarial monomial K_4 graphs from |AME(4,3)>");
    }

    // Gate 4: 4-Herald K_8 105-Matching Blueprint (Q(zeta_8), F_65537, F_101) & (3+1)-Hypergraph Witness
    auto pms105 = get_perfect_matchings(8);
    check(pms105.size() == 105, "Enumerated all 7!! = 105 perfect matchings of K_8 from scratch");

    const auto& k8_certs = root.at("k8_4herald_ame43_witnesses");
    K8WeightsQZeta8 k8_formula = build_closed_form_k8_qzeta8();
    K8WeightsQZeta8 k8_json;
    {
        const auto& jq = k8_certs.at("qzeta8");
        bool matches_closed_form = true;
        for (int b = 0; b < 6; ++b)
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j) {
                    k8_json.W_sig[b][i][j] = QZeta8::from_json(jq.at("W_sig")[b][i][j]);
                    if (k8_json.W_sig[b][i][j] != k8_formula.W_sig[b][i][j]) matches_closed_form = false;
                }
        for (int s = 0; s < 4; ++s)
            for (int h = 0; h < 4; ++h)
                for (int m = 0; m < 3; ++m) {
                    k8_json.U_sh[s][h][m] = QZeta8::from_json(jq.at("U_sh")[s][h][m]);
                    if (k8_json.U_sh[s][h][m] != k8_formula.U_sh[s][h][m]) matches_closed_form = false;
                }
        for (int b = 0; b < 6; ++b) {
            k8_json.H_hh[b] = QZeta8::from_json(jq.at("H_hh")[b]);
            if (k8_json.H_hh[b] != k8_formula.H_hh[b]) matches_closed_form = false;
        }
        check(matches_closed_form, "Closed-form Theorem 2b Q(zeta_8) formulas match JSON 'qzeta8' witness entry-for-entry");

        Tensor4<QZeta8, 3> T_ame_qz8{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                T_ame_qz8[idx4<3>(i, j, (i + j) % 3, (i + 2 * j) % 3)] = QZeta8(Rat(1));
        check(tensors_equal<QZeta8, 3>(eval_k8_105pm_qzeta8(k8_json, pms105), T_ame_qz8),
              "4-Herald K_8 Q(zeta_8) blueprint verified across all 105 matchings & 81 basis kets (0/81 mismatches)");
    }
    check(mod_pow(16, 4, 65537) == 65536 && verify_k8_105pm_mod_p(k8_certs.at("gf65537"), 65537, pms105),
          "4-Herald K_8 F_65537 witness verified across all 105 matchings & 81 basis kets (z=16, 0/81 mismatches)");
    check(verify_k8_105pm_mod_p(k8_certs.at("gf101"), 101, pms105),
          "4-Herald K_8 F_101 witness verified across all 105 matchings & 81 basis kets (0/81 mismatches)");

    // (3+1)-Hypergraph {0,1} witness for |AME(4,3)>
    {
        const auto& hyp = root.at("hyper31_ame43_witness");
        bool hyp_ok = true;
        for (int c0 = 0; c0 < 3; ++c0)
            for (int c1 = 0; c1 < 3; ++c1)
                for (int c2 = 0; c2 < 3; ++c2)
                    for (int c3 = 0; c3 < 3; ++c3) {
                        i64 amp = hyp.at("v1")[0][c0].i_val * hyp.at("H3")[0][c1][c2][c3].i_val
                                + hyp.at("v1")[1][c1].i_val * hyp.at("H3")[1][c0][c2][c3].i_val
                                + hyp.at("v1")[2][c2].i_val * hyp.at("H3")[2][c0][c1][c3].i_val
                                + hyp.at("v1")[3][c3].i_val * hyp.at("H3")[3][c0][c1][c2].i_val;
                        i64 exp_amp = (c2 == (c0 + c1) % 3 && c3 == (c0 + 2 * c1) % 3) ? 1 : 0;
                        if (amp != exp_amp) hyp_ok = false;
                    }
        check(hyp_ok, "Model C1 (3+1)-hypergraph {0,1} witness realizes |AME(4,3)> exact over Z (81/81 amplitudes)");
    }

    // Gate 5: Exact Laurent Border-Rank Certificates over Q[eps, eps^-1] & Contraction Homomorphisms
    const auto& laur_certs = root.at("k4_laurent_border_witnesses");
    auto load_laurent_d3 = [&](const std::string& name) {
        WeightsK4<LaurentRat, 3> g;
        const auto& jw = laur_certs.at(name);
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j)
                    g.W[p][i][j] = LaurentRat::from_json_deg1(jw[p][i][j]);
        return g;
    };
    auto load_laurent_d4 = [&](const std::string& name) {
        WeightsK4<LaurentRat, 4> g;
        const auto& jw = laur_certs.at(name);
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    g.W[p][i][j] = LaurentRat::from_json_deg1(jw[p][i][j]);
        return g;
    };

    Tensor4<Rat, 3> T_exc2{}, T_d2100{}, T_x0{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 3; ++k)
                for (int l = 0; l < 3; ++l) {
                    if (i + j + k + l == 2) T_exc2[idx4<3>(i,j,k,l)] = Rat(1);
                    int cnt[3] = {0, 0, 0};
                    ++cnt[i]; ++cnt[j]; ++cnt[k]; ++cnt[l];
                    if (cnt[2] == 1 && cnt[1] == 1 && cnt[0] == 2) T_d2100[idx4<3>(i,j,k,l)] = Rat(1);
                    if ((j == 1 || j == 2) && k == (i + j) % 3 && l == (i + 2 * j) % 3)
                        T_x0[idx4<3>(i,j,k,l)] = Rat(1);
                }

    Tensor4<Rat, 4> T_w4_sq{};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                for (int l = 0; l < 4; ++l) {
                    int a_sum = (i >> 1) + (j >> 1) + (k >> 1) + (l >> 1);
                    int b_sum = (i & 1) + (j & 1) + (k & 1) + (l & 1);
                    if (a_sum == 1 && b_sum == 1) T_w4_sq[idx4<4>(i,j,k,l)] = Rat(1);
                }

    auto verify_border_limit = []<int D>(const Tensor4<LaurentRat, D>& L, const Tensor4<Rat, D>& Target) {
        for (size_t idx = 0; idx < L.size(); ++idx) {
            if (!L[idx].coeff(-2).is_zero() || !L[idx].coeff(-1).is_zero() || L[idx].coeff(0) != Target[idx])
                return false;
        }
        return true;
    };

    check(verify_border_limit.operator()<3>(eval_k4_laurent<3>(load_laurent_d3("qutrit_exc_sum2")), T_exc2),
          "Laurent border witness 'qutrit_exc_sum2' verified: poles eps^-2, eps^-1 vanish & O(eps^0) == |Psi_{exc,2}> (81/81)");
    check(verify_border_limit.operator()<3>(eval_k4_laurent<3>(load_laurent_d3("qutrit_dicke_2100")), T_d2100),
          "Laurent border witness 'qutrit_dicke_2100' verified: poles eps^-2, eps^-1 vanish & O(eps^0) == |D_4^(2,1,0,0)> (81/81)");
    check(verify_border_limit.operator()<4>(eval_k4_laurent<4>(load_laurent_d4("w4_kronecker_sq")), T_w4_sq),
          "Laurent border witness 'w4_kronecker_sq' verified: poles eps^-2, eps^-1 vanish & O(eps^0) == |W_4>^{boxtimes 2} (256/256)");
    check(verify_border_limit.operator()<3>(eval_k4_laurent<3>(load_laurent_d3("ame43_6ket_f23")), T_x0),
          "Laurent border witness 'ame43_6ket_f23' verified: poles eps^-2, eps^-1 vanish & O(eps^0) == X_0 (81/81)");

    // Exact fidelity & L2-distance of X_0 against |AME(4,3)> + Corollary 3c projections L^{x4} and L'^{x4}
    {
        Rat norm_ame(0), norm_x0(0), inner(0), l2_diff(0);
        for (int idx = 0; idx < 81; ++idx) {
            Rat a = T_ame43[idx].a;
            Rat b = T_x0[idx];
            norm_ame = norm_ame + a * a;
            norm_x0  = norm_x0 + b * b;
            inner    = inner + a * b;
            l2_diff  = l2_diff + (a - b) * (a - b);
        }
        Rat fidelity = (inner * inner) / (norm_ame * norm_x0);
        check(norm_ame == Rat(9) && norm_x0 == Rat(6) && l2_diff == Rat(3) && fidelity == Rat(2, 3),
              "Exact border-approximation metrics for X_0 verified: ||Psi_AME - X_0||_2^2 = 3, F = 2/3");

        // Check L^{x4}(|W_4>^{boxtimes 2}) == 2 |Psi_{exc,2}> and L'^{x4}(|W_4>^{boxtimes 2}) == |D_4^(2,1,0,0)>
        Rat L1[3][4] = {{Rat(1), Rat(0), Rat(0), Rat(0)},
                        {Rat(0), Rat(1), Rat(1), Rat(0)},
                        {Rat(0), Rat(0), Rat(0), Rat(2)}};
        Rat L2[3][4] = {{Rat(1), Rat(0), Rat(0), Rat(0)},
                        {Rat(0), Rat(1), Rat(0), Rat(0)},
                        {Rat(0), Rat(0), Rat(1), Rat(0)}};
        Tensor4<Rat, 3> img1{}, img2{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k < 3; ++k)
                    for (int l = 0; l < 3; ++l) {
                        Rat s1(0), s2(0);
                        for (int a = 0; a < 4; ++a)
                            for (int b = 0; b < 4; ++b)
                                for (int c = 0; c < 4; ++c)
                                    for (int d = 0; d < 4; ++d) {
                                        Rat w = T_w4_sq[idx4<4>(a,b,c,d)];
                                        if (!w.is_zero()) {
                                            s1 = s1 + w * L1[i][a] * L1[j][b] * L1[k][c] * L1[l][d];
                                            s2 = s2 + w * L2[i][a] * L2[j][b] * L2[k][c] * L2[l][d];
                                        }
                                    }
                        img1[idx4<3>(i,j,k,l)] = s1;
                        img2[idx4<3>(i,j,k,l)] = s2;
                    }
        bool proj_ok = true;
        for (int idx = 0; idx < 81; ++idx)
            if (img1[idx] != Rat(2) * T_exc2[idx] || img2[idx] != T_d2100[idx]) proj_ok = false;
        check(proj_ok, "Corollary 3c local contractions L^{x4}(|W_4>^{boxtimes 2}) = 2|Psi_{exc,2}> and L'^{x4} = |D_4^(2,1,0,0)> verified");
    }

    // Gate 6: Mandatory Adversarial Tamper-Rejection Suite (12 distinct tamper modes)
    {
        auto g_tamper = load_rat_k4_d3("ghz_4_3");
        g_tamper.W[P01][0][0] = Rat(1001, 1000);
        Tensor4<Rat, 3> T_ghz43{};
        for (int i = 0; i < 3; ++i) T_ghz43[idx4<3>(i,i,i,i)] = Rat(1);
        check(!tensors_equal<Rat, 3>(eval_k4_amplitudes(g_tamper), T_ghz43),
              "Tamper 1 rejected: +1/1000 edge perturbation on |GHZ(4,3)> caught");
    }
    {
        auto g_tamper = load_rat_k4_d3("w4");
        g_tamper.W[P03][0][1] = Rat(0);
        Tensor4<Rat, 3> T_w4{};
        T_w4[idx4<3>(1,0,0,0)] = Rat(1); T_w4[idx4<3>(0,1,0,0)] = Rat(1);
        T_w4[idx4<3>(0,0,1,0)] = Rat(1); T_w4[idx4<3>(0,0,0,1)] = Rat(1);
        check(!tensors_equal<Rat, 3>(eval_k4_amplitudes(g_tamper), T_w4),
              "Tamper 2 rejected: dropping 3rd-matching |0001> term in |W_4> caught");
    }
    {
        auto g_tamper = load_rat_k4_d2("dicke_4_2_int");
        g_tamper.W[P01][1][0] = Rat(-1);
        Tensor4<Rat, 2> T_d42{};
        for (int m = 0; m < 16; ++m) if (__builtin_popcount((unsigned)m) == 2) T_d42[m] = Rat(1);
        check(!tensors_equal<Rat, 2>(eval_k4_amplitudes(g_tamper), T_d42),
              "Tamper 3 rejected: sign flip on Bogdanov disjoint edge in |D_4^(2)> caught");
    }
    {
        auto g_tamper = g_dicke_om;
        g_tamper.W[P13][1][1] = w1;
        check(!tensors_equal<QOmega, 3>(eval_k4_amplitudes(g_tamper), T_dicke_om),
              "Tamper 4 rejected: cyclotomic conjugation error (omega vs omega^2) in |D_4^(2)> caught");
    }
    {
        auto T_tamper = T_ame43;
        T_tamper[idx4<3>(2, 2, 1, 0)] = QOmega(Rat(0));
        check(!is_valid_ame43_standard(T_tamper),
              "Tamper 5 rejected: dropping 1 of 9 support terms of |AME(4,3)> caught");
    }
    {
        auto T_tamper = T_ame43;
        T_tamper[idx4<3>(1, 1, 2, 0)] = QOmega(Rat(-1));
        check(!is_valid_ame43_standard(T_tamper),
              "Tamper 6 rejected: unauthorized phase flip on |AME(4,3)> target caught");
    }
    {
        auto g_tamper = load_rat_k4_d3("w2_tensor_2");
        g_tamper.W[P01][0][2] = Rat(1, 1000000);
        Tensor4<Rat, 3> T_bell2{};
        for (int a = 0; a < 2; ++a) for (int c = 0; c < 2; ++c) T_bell2[idx4<3>(a,1-a,c,1-c)] = Rat(1);
        check(!tensors_equal<Rat, 3>(eval_k4_amplitudes(g_tamper), T_bell2),
              "Tamper 7 rejected: 10^-6 mode-2 leakage on |W_2>^{x2} caught");
    }
    {
        std::array<QOmega, 3> u, v;
        WeightsK4<QOmega, 3> g_zero;
        check(!construct_ame43_separator_witness(g_zero, QOmega(Rat(0)), u, v),
              "Tamper 8 rejected: zero global scalar c=0 rejected by projective separator check");
    }
    {
        auto k8_tamper = k8_json;
        k8_tamper.W_sig[0][0][1] = k8_tamper.W_sig[0][0][1] + QZeta8(Rat(0), Rat(1, 1000));
        Tensor4<QZeta8, 3> T_ame_qz8{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                T_ame_qz8[idx4<3>(i, j, (i + j) % 3, (i + 2 * j) % 3)] = QZeta8(Rat(1));
        check(!tensors_equal<QZeta8, 3>(eval_k8_105pm_qzeta8(k8_tamper, pms105), T_ame_qz8),
              "Tamper 9 rejected: +z/1000 perturbation in K_8 Q(zeta_8) blueprint caught across 105 matchings");
    }
    {
        JsonVal gf101_tamper = k8_certs.at("gf101");
        gf101_tamper.obj["U_sh"].arr[0].arr[0].arr[0].i_val = (gf101_tamper.obj["U_sh"].arr[0].arr[0].arr[0].i_val + 1) % 101;
        check(!verify_k8_105pm_mod_p(gf101_tamper, 101, pms105),
              "Tamper 10 rejected: +1 mod 101 perturbation in K_8 F_101 signal-herald edge caught");
    }
    {
        auto g_laur_tamper = load_laurent_d4("w4_kronecker_sq");
        g_laur_tamper.W[P23][0][0].set_coeff(-1, g_laur_tamper.W[P23][0][0].coeff(-1) + Rat(1));
        check(!verify_border_limit.operator()<4>(eval_k4_laurent<4>(g_laur_tamper), T_w4_sq),
              "Tamper 11 rejected: broken eps^-1 pole cancellation in |W_4>^{boxtimes 2} Laurent certificate caught");
    }
    {
        bool float_caught = false;
        try {
            (void)parse_json_strict("{\"bad_float\": 0.5}");
        } catch (const std::exception&) {
            float_caught = true;
        }
        WeightsK4<ZLam, 2> g_zlam_bad;
        const auto& jz = exact_w.at("f2_missing_4qubit_zlam");
        for (int p = 0; p < 6; ++p)
            for (int i = 0; i < 2; ++i)
                for (int j = 0; j < 2; ++j)
                    g_zlam_bad.W[p][i][j] = ZLam::from_json(jz[p][i][j]);
        g_zlam_bad.W[P02][1][1].a[1] += 1;
        Tensor4<ZLam, 2> T_miss_zlam{};
        T_miss_zlam[idx4<2>(0,0,0,0)] = ZLam(1); T_miss_zlam[idx4<2>(0,1,1,1)] = ZLam(1);
        T_miss_zlam[idx4<2>(1,0,0,1)] = ZLam(1); T_miss_zlam[idx4<2>(1,0,1,0)] = ZLam(1);
        T_miss_zlam[idx4<2>(1,1,0,0)] = ZLam(1);
        check(float_caught && !tensors_equal<ZLam, 2>(eval_k4_amplitudes(g_zlam_bad), T_miss_zlam),
              "Tamper 12 rejected: float literal in JSON & +lambda perturbation in Z[lambda] witness both caught");
    }

    std::cout << "=== ALL " << passed << "/" << total << " CLEAN-ROOM V2 CHECKS PASSED FOR X-46a ===\n";
    return 0;
}
