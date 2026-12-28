// Exact verifier (program 2, C++17 + GMP) for the density theorem
// (Green's Problem 12 at density 4/39, ceiling C* = 39/4).
//
// No code shared with generator/generate_cert.py or density_check.py.
// Zero floating-point arithmetic anywhere in the verification path (100% GMP mpz_t / mpq_t).
//
// Build (macOS Homebrew GMP):
//   bash run_cpp.sh   (compiles with -O3 -std=c++17 -Wall -Wextra -Werror and runs)

#include <gmp.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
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

// ============================================================================
// Minimal RAII wrappers for GMP arbitrary-precision integers & rationals
// ============================================================================
struct BigInt {
    mpz_t v;
    BigInt() { mpz_init(v); }
    BigInt(long long x) { mpz_init_set_si(v, static_cast<long>(x)); }
    BigInt(const std::string& s) {
        if (mpz_init_set_str(v, s.c_str(), 10) != 0)
            throw std::runtime_error("Invalid BigInt: " + s);
    }
    BigInt(const BigInt& o) { mpz_init_set(v, o.v); }
    BigInt(BigInt&& o) noexcept { mpz_init(v); mpz_swap(v, o.v); }
    ~BigInt() { mpz_clear(v); }
    BigInt& operator=(const BigInt& o) { if (this != &o) mpz_set(v, o.v); return *this; }
    BigInt& operator=(BigInt&& o) noexcept { if (this != &o) mpz_swap(v, o.v); return *this; }

    BigInt operator+(const BigInt& o) const { BigInt r; mpz_add(r.v, v, o.v); return r; }
    BigInt operator-(const BigInt& o) const { BigInt r; mpz_sub(r.v, v, o.v); return r; }
    BigInt operator*(const BigInt& o) const { BigInt r; mpz_mul(r.v, v, o.v); return r; }
    BigInt& operator+=(const BigInt& o) { mpz_add(v, v, o.v); return *this; }
    int sgn() const { return mpz_sgn(v); }
    static BigInt lcm(const BigInt& a, const BigInt& b) { BigInt r; mpz_lcm(r.v, a.v, b.v); return r; }
    static BigInt comb(unsigned long n, unsigned long k) { BigInt r; mpz_bin_uiui(r.v, n, k); return r; }
};

struct Rat {
    mpq_t v;
    Rat() { mpq_init(v); }
    Rat(long long n, long long d = 1) {
        if (d <= 0) throw std::runtime_error("Non-positive denominator");
        mpq_init(v);
        mpq_set_si(v, static_cast<long>(n), static_cast<unsigned long>(d));
        mpq_canonicalize(v);
    }
    Rat(const BigInt& n, const BigInt& d) {
        if (d.sgn() <= 0) throw std::runtime_error("Non-positive BigInt denominator");
        mpq_init(v);
        mpz_set(mpq_numref(v), n.v);
        mpz_set(mpq_denref(v), d.v);
        mpq_canonicalize(v);
    }
    Rat(const Rat& o) { mpq_init(v); mpq_set(v, o.v); }
    Rat(Rat&& o) noexcept { mpq_init(v); mpq_swap(v, o.v); }
    ~Rat() { mpq_clear(v); }
    Rat& operator=(const Rat& o) { if (this != &o) mpq_set(v, o.v); return *this; }
    Rat& operator=(Rat&& o) noexcept { if (this != &o) mpq_swap(v, o.v); return *this; }

    Rat operator+(const Rat& o) const { Rat r; mpq_add(r.v, v, o.v); return r; }
    Rat operator-(const Rat& o) const { Rat r; mpq_sub(r.v, v, o.v); return r; }
    Rat operator-() const { Rat r; mpq_neg(r.v, v); return r; }
    Rat operator*(const Rat& o) const { Rat r; mpq_mul(r.v, v, o.v); return r; }
    Rat operator/(const Rat& o) const {
        if (mpq_sgn(o.v) == 0) throw std::runtime_error("Division by zero");
        Rat r; mpq_div(r.v, v, o.v); return r;
    }
    Rat& operator+=(const Rat& o) { mpq_add(v, v, o.v); return *this; }
    Rat& operator-=(const Rat& o) { mpq_sub(v, v, o.v); return *this; }
    int sgn() const { return mpq_sgn(v); }
    bool operator==(const Rat& o) const { return mpq_equal(v, o.v) != 0; }
    bool operator!=(const Rat& o) const { return !(*this == o); }
    bool operator<(const Rat& o) const { return mpq_cmp(v, o.v) < 0; }
    bool operator<=(const Rat& o) const { return mpq_cmp(v, o.v) <= 0; }
    bool operator>(const Rat& o) const { return mpq_cmp(v, o.v) > 0; }
    bool operator>=(const Rat& o) const { return mpq_cmp(v, o.v) >= 0; }

    BigInt num() const { BigInt r; mpz_set(r.v, mpq_numref(v)); return r; }
    BigInt den() const { BigInt r; mpz_set(r.v, mpq_denref(v)); return r; }
    Rat pow(int e) const {
        Rat r(1), b(*this);
        while (e > 0) { if (e & 1) r = r * b; b = b * b; e >>= 1; }
        return r;
    }
    std::string str() const {
        char* s = mpq_get_str(nullptr, 10, v);
        std::string res(s);
        void (*freefn)(void*, size_t);
        mp_get_memory_functions(nullptr, nullptr, &freefn);
        freefn(s, res.size() + 1);
        return res;
    }
};

// ============================================================================
// Minimal Exact-Integer JSON Parser (no floats accepted!)
// ============================================================================
struct JVal {
    enum Type { JNull, JInt, JStr, JArr, JObj } type = JNull;
    std::string s;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;
    const JVal& at(const std::string& k) const {
        if (type != JObj) throw std::runtime_error("Expected JSON object");
        auto it = obj.find(k);
        if (it == obj.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
};

struct JParser {
    const std::string& src;
    size_t pos = 0;
    void skip_ws() {
        while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\n' || src[pos] == '\r' || src[pos] == '\t'))
            ++pos;
    }
    char peek() { skip_ws(); if (pos >= src.size()) throw std::runtime_error("Unexpected EOF"); return src[pos]; }
    JVal parse() {
        char c = peek();
        if (c == '{') return parse_obj();
        if (c == '[') return parse_arr();
        if (c == '"') { JVal v; v.type = JVal::JStr; v.s = parse_str(); return v; }
        if (c == 'n') {
            if (src.compare(pos, 4, "null") != 0) throw std::runtime_error("Expected null");
            pos += 4; JVal v; v.type = JVal::JNull; return v;
        }
        if (c == '-' || (c >= '0' && c <= '9')) return parse_int();
        throw std::runtime_error(std::string("Unexpected JSON char: ") + c);
    }
    std::string parse_str() {
        if (peek() != '"') throw std::runtime_error("Expected '\"'");
        ++pos;
        std::string out;
        while (pos < src.size() && src[pos] != '"') {
            if (src[pos] == '\\') { ++pos; if (pos >= src.size()) throw std::runtime_error("Bad escape"); }
            out.push_back(src[pos++]);
        }
        if (pos >= src.size()) throw std::runtime_error("Unterminated string");
        ++pos;
        return out;
    }
    JVal parse_int() {
        skip_ws();
        size_t start = pos;
        if (src[pos] == '-') ++pos;
        while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
        if (pos < src.size() && (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E'))
            throw std::runtime_error("Floating-point literal forbidden in exact certificate!");
        JVal v; v.type = JVal::JInt; v.s = src.substr(start, pos - start); return v;
    }
    JVal parse_arr() {
        ++pos; // '['
        JVal v; v.type = JVal::JArr;
        if (peek() == ']') { ++pos; return v; }
        while (true) {
            v.arr.push_back(parse());
            char c = peek();
            if (c == ']') { ++pos; break; }
            if (c != ',') throw std::runtime_error("Expected ',' or ']'");
            ++pos;
        }
        return v;
    }
    JVal parse_obj() {
        ++pos; // '{'
        JVal v; v.type = JVal::JObj;
        if (peek() == '}') { ++pos; return v; }
        while (true) {
            std::string k = parse_str();
            if (peek() != ':') throw std::runtime_error("Expected ':'");
            ++pos;
            v.obj[k] = parse();
            char c = peek();
            if (c == '}') { ++pos; break; }
            if (c != ',') throw std::runtime_error("Expected ',' or '}'");
            ++pos;
        }
        return v;
    }
};

Rat parse_rat(const JVal& v) {
    if (v.type != JVal::JArr || v.arr.size() != 2 || v.arr[0].type != JVal::JInt || v.arr[1].type != JVal::JInt)
        throw std::runtime_error("Invalid rational pair in JSON");
    return Rat(BigInt(v.arr[0].s), BigInt(v.arr[1].s));
}

// ============================================================================
// Exact 1D & 3D Polynomial / Bernstein Arithmetic over Q (GMP)
// ============================================================================
std::vector<Rat> bern1d(const std::vector<Rat>& c, const Rat& lo, const Rat& hi) {
    if (!(hi > lo)) throw std::runtime_error("Degenerate 1D interval");
    size_t d = c.size() - 1;
    Rat w = hi - lo;
    std::vector<Rat> q(d + 1, Rat(0));
    for (size_t k = 0; k <= d; ++k) {
        if (c[k].sgn() == 0) continue;
        for (size_t j = 0; j <= k; ++j) {
            Rat bin(BigInt::comb(k, j), BigInt(1));
            q[j] += c[k] * bin * lo.pow(static_cast<int>(k - j)) * w.pow(static_cast<int>(j));
        }
    }
    std::vector<Rat> b(d + 1, Rat(0));
    for (size_t i = 0; i <= d; ++i) {
        for (size_t j = 0; j <= i; ++j) {
            Rat ratio(BigInt::comb(i, j), BigInt::comb(d, j));
            b[i] += q[j] * ratio;
        }
    }
    return b;
}

std::vector<Rat> shift1d(const std::vector<Rat>& c, const Rat& h0) {
    size_t d = c.size() - 1;
    std::vector<Rat> out(d + 1, Rat(0));
    for (size_t k = 0; k <= d; ++k) {
        if (c[k].sgn() == 0) continue;
        for (size_t j = 0; j <= k; ++j) {
            Rat bin(BigInt::comb(k, j), BigInt(1));
            out[j] += c[k] * bin * h0.pow(static_cast<int>(k - j));
        }
    }
    return out;
}

using Key3 = std::tuple<int, int, int>;
struct Poly3 {
    std::map<Key3, Rat> t;
    static Poly3 cst(const Rat& r) { Poly3 p; if (r.sgn() != 0) p.t[{0,0,0}] = r; return p; }
    static Poly3 var(int idx) {
        Poly3 p;
        Key3 k = (idx == 0) ? Key3{1,0,0} : (idx == 1 ? Key3{0,1,0} : Key3{0,0,1});
        p.t[k] = Rat(1);
        return p;
    }
    Poly3 operator+(const Poly3& o) const {
        Poly3 r = *this;
        for (const auto& kv : o.t) {
            r.t[kv.first] += kv.second;
            if (r.t[kv.first].sgn() == 0) r.t.erase(kv.first);
        }
        return r;
    }
    Poly3 operator-(const Poly3& o) const {
        Poly3 r = *this;
        for (const auto& kv : o.t) {
            r.t[kv.first] -= kv.second;
            if (r.t[kv.first].sgn() == 0) r.t.erase(kv.first);
        }
        return r;
    }
    Poly3 scale(const Rat& s) const {
        Poly3 r;
        if (s.sgn() == 0) return r;
        for (const auto& kv : t) r.t[kv.first] = kv.second * s;
        return r;
    }
    Poly3 operator*(const Poly3& o) const {
        Poly3 r;
        for (const auto& a : t) {
            for (const auto& b : o.t) {
                Key3 k{std::get<0>(a.first)+std::get<0>(b.first),
                       std::get<1>(a.first)+std::get<1>(b.first),
                       std::get<2>(a.first)+std::get<2>(b.first)};
                r.t[k] += a.second * b.second;
            }
        }
        for (auto it = r.t.begin(); it != r.t.end(); ) {
            if (it->second.sgn() == 0) it = r.t.erase(it); else ++it;
        }
        return r;
    }
    Poly3 pow(int e) const {
        Poly3 r = cst(Rat(1)), b = *this;
        while (e > 0) { if (e & 1) r = r * b; b = b * b; e >>= 1; }
        return r;
    }
};

struct IntMat {
    int n;
    std::vector<std::vector<BigInt>> m;
};

std::map<std::tuple<int, std::string, std::string>, IntMat> g_mat_cache;

const IntMat& bern_int_mat(int deg, const Rat& lo, const Rat& hi) {
    auto key = std::make_tuple(deg, lo.str(), hi.str());
    auto it = g_mat_cache.find(key);
    if (it != g_mat_cache.end()) return it->second;
    std::vector<std::vector<Rat>> cols(deg + 1);
    for (int k = 0; k <= deg; ++k) {
        std::vector<Rat> mono(deg + 1, Rat(0));
        mono[k] = Rat(1);
        cols[k] = bern1d(mono, lo, hi);
    }
    BigInt lcm_d(1);
    for (int k = 0; k <= deg; ++k)
        for (int i = 0; i <= deg; ++i)
            lcm_d = BigInt::lcm(lcm_d, cols[k][i].den());
    IntMat im;
    im.n = deg + 1;
    im.m.assign(deg + 1, std::vector<BigInt>(deg + 1));
    for (int i = 0; i <= deg; ++i) {
        for (int k = 0; k <= deg; ++k) {
            Rat scaled = cols[k][i] * Rat(lcm_d, BigInt(1));
            im.m[i][k] = scaled.num();
        }
    }
    return g_mat_cache.emplace(std::move(key), std::move(im)).first->second;
}

void assert_poly3_nonneg(const Poly3& p, const Rat& xL, const Rat& xR,
                         const Rat& za, const Rat& zb, const Rat& va, const Rat& vb,
                         const std::string& label) {
    if (p.t.empty()) return;
    int dx = 0, dz = 0, dv = 0;
    BigInt den_p(1);
    for (const auto& kv : p.t) {
        dx = std::max(dx, std::get<0>(kv.first));
        dz = std::max(dz, std::get<1>(kv.first));
        dv = std::max(dv, std::get<2>(kv.first));
        den_p = BigInt::lcm(den_p, kv.second.den());
    }
    std::vector<std::vector<std::vector<BigInt>>> G(
        dx + 1, std::vector<std::vector<BigInt>>(dz + 1, std::vector<BigInt>(dv + 1, BigInt(0))));
    for (const auto& kv : p.t) {
        Rat sc = kv.second * Rat(den_p, BigInt(1));
        G[std::get<0>(kv.first)][std::get<1>(kv.first)][std::get<2>(kv.first)] = sc.num();
    }
    const auto& Mx = bern_int_mat(dx, xL, xR);
    const auto& Mz = bern_int_mat(dz, za, zb);
    const auto& Mv = bern_int_mat(dv, va, vb);

    std::vector<std::vector<std::vector<BigInt>>> G1(
        dx + 1, std::vector<std::vector<BigInt>>(dz + 1, std::vector<BigInt>(dv + 1, BigInt(0))));
    for (int ix = 0; ix <= dx; ++ix)
        for (int iz = 0; iz <= dz; ++iz)
            for (int jv = 0; jv <= dv; ++jv) {
                BigInt acc(0);
                for (int iv = 0; iv <= dv; ++iv)
                    if (G[ix][iz][iv].sgn() != 0 && Mv.m[jv][iv].sgn() != 0)
                        acc += Mv.m[jv][iv] * G[ix][iz][iv];
                G1[ix][iz][jv] = std::move(acc);
            }
    std::vector<std::vector<std::vector<BigInt>>> G2(
        dx + 1, std::vector<std::vector<BigInt>>(dz + 1, std::vector<BigInt>(dv + 1, BigInt(0))));
    for (int ix = 0; ix <= dx; ++ix)
        for (int jz = 0; jz <= dz; ++jz)
            for (int jv = 0; jv <= dv; ++jv) {
                BigInt acc(0);
                for (int iz = 0; iz <= dz; ++iz)
                    if (G1[ix][iz][jv].sgn() != 0 && Mz.m[jz][iz].sgn() != 0)
                        acc += Mz.m[jz][iz] * G1[ix][iz][jv];
                G2[ix][jz][jv] = std::move(acc);
            }
    for (int jx = 0; jx <= dx; ++jx)
        for (int jz = 0; jz <= dz; ++jz)
            for (int jv = 0; jv <= dv; ++jv) {
                BigInt acc(0);
                for (int ix = 0; ix <= dx; ++ix)
                    if (G2[ix][jz][jv].sgn() != 0 && Mx.m[jx][ix].sgn() != 0)
                        acc += Mx.m[jx][ix] * G2[ix][jz][jv];
                if (acc.sgn() < 0)
                    throw std::runtime_error(label + ": negative 3D Bernstein coefficient!");
            }
}

void verify_2d_cover(const std::vector<JVal>& boxes, const Rat& z_lo, const Rat& z_hi,
                     const std::string& label) {
    struct Rect { Rat za, zb, va, vb; };
    std::vector<Rect> rs;
    std::set<Rat> zev{z_lo, z_hi};
    for (const auto& b : boxes) {
        Rat za = parse_rat(b.at("z").arr[0]), zb = parse_rat(b.at("z").arr[1]);
        Rat va = parse_rat(b.at("v").arr[0]), vb = parse_rat(b.at("v").arr[1]);
        if (!(z_lo <= za && za < zb && zb <= z_hi && Rat(0) <= va && va < vb && vb <= Rat(1)))
            throw std::runtime_error(label + ": box out of domain or degenerate");
        rs.push_back({za, zb, va, vb});
        zev.insert(za);
        zev.insert(zb);
    }
    std::vector<Rat> zs(zev.begin(), zev.end());
    for (size_t i = 0; i + 1 < zs.size(); ++i) {
        std::vector<std::pair<Rat, Rat>> act;
        for (const auto& r : rs)
            if (r.za <= zs[i] && r.zb >= zs[i + 1]) act.emplace_back(r.va, r.vb);
        if (act.empty()) throw std::runtime_error(label + ": 2D cover empty z-strip");
        std::sort(act.begin(), act.end());
        Rat cov(0);
        for (const auto& iv : act) {
            if (iv.first > cov) throw std::runtime_error(label + ": 2D cover v-gap");
            if (iv.second > cov) cov = iv.second;
        }
        if (cov < Rat(1)) throw std::runtime_error(label + ": 2D cover top gap");
    }
}

size_t verify_sec2(const Rat& C_star, const Rat& a, const Rat& b, const Rat& r,
                   const Rat& thV, const Rat& thM3, const Rat& m, const Rat& n,
                   const Rat& xL, const Rat& xR, const JVal& bern_arr, const std::string& label) {
    if (b.sgn() < 0 || r.sgn() < 0 || thV.sgn() < 0 || thM3.sgn() < 0)
        throw std::runtime_error(label + ": negative sec2 param");
    std::vector<Rat> anchors;
    anchors.push_back(xL);
    if (thM3.sgn() > 0 && xL != xR) anchors.push_back(xR);
    if (bern_arr.arr.size() != anchors.size())
        throw std::runtime_error(label + ": anchor count mismatch");
    Rat C2 = C_star * C_star;
    size_t tot_ivs = 0;
    for (size_t idx = 0; idx < anchors.size(); ++idx) {
        const auto& ent = bern_arr.arr[idx];
        Rat xa = parse_rat(ent.at("x_anchor"));
        if (xa != anchors[idx]) throw std::runtime_error(label + ": anchor mismatch");
        Rat m1 = Rat(1) + xa;
        std::vector<Rat> B(7, Rat(0));
        B[0] = n + thV - m;
        B[1] = -(Rat(32, 9) * b * a * a + Rat(4, 3) * b * b + n + Rat(2) * thV) - thM3 * m1 * m1;
        B[2] = Rat(64, 9) * a * b + Rat(8, 3) * b * r + thV - C2 * r * r / Rat(3) + Rat(2) * thM3 * m1;
        B[3] = -Rat(4, 3) * b + C2 * r / Rat(9) - thM3;
        B[4] = -C2 / Rat(108);
        Rat R0 = -r * r, R1 = -Rat(7, 3) * r, R2(1, 12);
        std::vector<Rat> P_lo = B, P_hi = B;
        P_lo[4] += R0; P_lo[5] += R1; P_lo[6] += R2;
        P_hi[2] += C2 * R0; P_hi[3] += C2 * R1; P_hi[4] += C2 * R2;
        for (const auto& pr : std::vector<std::pair<std::string, std::vector<Rat>>>{{"lo", P_lo}, {"hi", P_hi}}) {
            const auto& sub = ent.at(pr.first);
            Rat hs = parse_rat(sub.at("h_split"));
            if (hs.sgn() <= 0) throw std::runtime_error(label + ": h_split <= 0");
            for (const auto& tc : shift1d(pr.second, hs))
                if (tc.sgn() < 0) throw std::runtime_error(label + "/" + pr.first + ": negative tail");
            Rat cur(0);
            for (const auto& iv : sub.at("intervals").arr) {
                Rat lo = parse_rat(iv.arr[0]), hi = parse_rat(iv.arr[1]);
                if (lo != cur || !(hi > lo)) throw std::runtime_error(label + ": sec2 tiling gap");
                for (const auto& bc : bern1d(pr.second, lo, hi))
                    if (bc.sgn() < 0) throw std::runtime_error(label + "/" + pr.first + ": negative bern");
                cur = hi;
                ++tot_ivs;
            }
            if (cur != hs) throw std::runtime_error(label + ": sec2 incomplete cover");
        }
    }
    return tot_ivs;
}

int main(int argc, char** argv) try {
    if (argc < 2) {
        std::cerr << "Usage: density_check_cpp <cert_green12_4of39.json>\n";
        return 2;
    }
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream ifs(argv[1]);
    if (!ifs) { std::cerr << "Cannot open " << argv[1] << "\n"; return 2; }
    std::ostringstream ss; ss << ifs.rdbuf();
    std::string raw = ss.str();
    JParser jp{raw};
    JVal cert = jp.parse();

    Rat C_star = parse_rat(cert.at("C_star"));
    if (C_star != Rat(39, 4)) throw std::runtime_error("C_star != 39/4");
    Rat K = C_star - Rat(1);
    Rat polyK = Rat(10) + Rat(10) * K + Rat(5) * K * K + K * K * K;

    // Part 1: small_x
    const auto& sm = cert.at("small_x");
    Rat x0 = parse_rat(sm.at("x0")), gamma = parse_rat(sm.at("gamma"));
    Rat K14 = parse_rat(sm.at("K14")), K12 = parse_rat(sm.at("K12")), K34 = parse_rat(sm.at("K34"));
    Rat x0_14 = parse_rat(sm.at("x0_14")), x0_12 = parse_rat(sm.at("x0_12")), inv_s3 = parse_rat(sm.at("inv_sqrt3"));
    Rat d_sm = parse_rat(sm.at("d_bilat")), eta_sm = parse_rat(sm.at("eta_bilat"));
    if (!(x0.sgn() > 0 && gamma.sgn() > 0 && K14.sgn() > 0 && K12.sgn() > 0 && K34.sgn() > 0 &&
          x0_14.sgn() > 0 && x0_12.sgn() > 0 && inv_s3.sgn() > 0))
        throw std::runtime_error("small_x non-positive parameter");
    if (!(K14.pow(4) >= K && K12.pow(2) >= K && K34.pow(4) >= K.pow(3) &&
          x0_14.pow(4) >= x0 && x0_12.pow(2) >= x0 && Rat(3) * inv_s3.pow(2) >= Rat(1)))
        throw std::runtime_error("small_x power bounds invalid");
    Rat c_sm = d_sm + Rat(4) * eta_sm, gam_sm = d_sm + Rat(2) * eta_sm;
    if (!(Rat(0) < d_sm && d_sm < Rat(1) && eta_sm.sgn() > 0 && c_sm > Rat(1)))
        throw std::runtime_error("small_x bilateral params invalid");
    Rat L_sm = std::max({c_sm / (c_sm - Rat(1)), d_sm / (Rat(1) - d_sm), (Rat(1) + d_sm) * (Rat(1) + c_sm) / (c_sm - d_sm)});
    Rat Ab_sm = Rat(1) + eta_sm * eta_sm / gam_sm, Bb_sm = L_sm / gam_sm;
    if (Bb_sm < Ab_sm) throw std::runtime_error("small_x Bb < Ab");
    Rat max_q = (Ab_sm + Bb_sm).pow(2) / (Rat(4) * Bb_sm);
    Rat tc_sm = Rat(3, 20) * ((Rat(4, 27) + Rat(3, 20) * x0) / gamma.pow(4)
                              + Rat(4, 3) * inv_s3 * x0_14 / gamma.pow(3)
                              + Rat(3) * x0_12 / gamma.pow(2));
    Rat kc_sm = Rat(1) + tc_sm;
    Rat C1(3125, 46656);
    Rat C2 = Rat(3, 4) + Rat(9, 320) * K + Rat(3, 5) * gamma * K14
             + Rat(9, 100) * gamma * K34 * x0_12 + Rat(9, 20) * gamma.pow(2) * K12
             + Rat(3, 10) * gamma.pow(3) * K34 + kc_sm * ((Rat(1) + Rat(5) * x0_14) / Rat(2)) * x0_14.pow(2);
    Rat C3 = kc_sm * (polyK / Rat(4)) * max_q;
    std::vector<Rat> p_sm = {Rat(5) - C1, Rat(10) - C2, Rat(10) - C3, Rat(5), Rat(1)};
    for (const auto& bc : bern1d(p_sm, Rat(0), x0))
        if (bc.sgn() <= 0) throw std::runtime_error("small_x Bernstein FAILED");

    // Part 2: sec2_xmax
    const auto& sx = cert.at("sec2_xmax");
    Rat x_max = parse_rat(sx.at("x_max"));
    Rat ax = parse_rat(sx.at("a")), bx = parse_rat(sx.at("b")), rx = parse_rat(sx.at("r"));
    Rat mx = parse_rat(sx.at("m")), nx = parse_rat(sx.at("n"));
    if (mx + nx * x_max < Rat(1) || nx.sgn() <= 0) throw std::runtime_error("sec2_xmax < 1");
    size_t tot_sec2 = verify_sec2(C_star, ax, bx, rx, Rat(0), Rat(0), mx, nx, x_max, x_max, sx.at("bernstein"), "sec2_xmax");

    // Part 3: intervals
    Poly3 Px = Poly3::var(0), Pz = Poly3::var(1), Pv = Poly3::var(2), P1 = Poly3::cst(Rat(1));
    Poly3 Pz2 = Pz.pow(2), Pz4 = Pz.pow(4), Pz6 = Pz.pow(6), Pz8 = Pz.pow(8);
    Poly3 P1mz2 = P1 - Pz2, P1pz2 = P1 + Pz2;
    Poly3 P1mz2_2 = P1mz2.pow(2), P1mz2_3 = P1mz2.pow(3), P1mz2_5 = P1mz2.pow(5), P1pz2_2 = P1pz2.pow(2);
    Poly3 Dv = P1 + Pv.scale(Rat(2)) - Pv * Pv, Dv2 = Dv * Dv;
    Poly3 P1mv = P1 - Pv, P1mv2 = P1mv * P1mv, Pv1mv = Pv * P1mv;
    Poly3 P_L = Px - Pz8;
    Poly3 P_Pnum = P1mv2 * P_L, P_Enum = Pv1mv * P_L, P_MRnum = P1mv * P_L;
    Poly3 P_xmPnum = P1mv2 * Pz8 + (Pv.scale(Rat(4)) - (Pv * Pv).scale(Rat(2))) * Px;

    const auto& ivs = cert.at("intervals").arr;
    Rat cur_x = x0;
    size_t tot_A = 0, tot_B = 0;
    for (size_t idx = 0; idx < ivs.size(); ++idx) {
        const auto& ic = ivs[idx];
        Rat xL = parse_rat(ic.at("x").arr[0]), xR = parse_rat(ic.at("x").arr[1]);
        if (xL != cur_x || !(xR > xL)) throw std::runtime_error("x-interval tiling gap");
        cur_x = xR;
        Rat dg = parse_rat(ic.at("dg")), tau = parse_rat(ic.at("tau")), qref = parse_rat(ic.at("qref"));
        Rat tc = parse_rat(ic.at("tc")), u0 = parse_rat(ic.at("u0")), xi = parse_rat(ic.at("xi"));
        Rat d5 = parse_rat(ic.at("d_bilat")), eta5 = parse_rat(ic.at("eta_bilat"));
        Rat um = parse_rat(ic.at("um")), z_cut = parse_rat(ic.at("z_cut")), z_max = parse_rat(ic.at("z_max"));
        if (!(dg.sgn() >= 0 && tau.sgn() >= 0 && tc.sgn() > 0 && Rat(0) <= u0 && u0 <= Rat(1) && um.sgn() > 0))
            throw std::runtime_error("invalid spectral parameters (dg/tau/tc/u0/um)");
        if (!(um.pow(4) >= xR && Rat(0) < z_cut && z_cut <= z_max && z_max < Rat(1) &&
              z_cut.pow(8) <= xL && z_max.pow(8) >= xR))
            throw std::runtime_error("um/z_cut/z_max bound FAILED");
        Rat c5 = d5 + Rat(4) * eta5, gam5 = d5 + Rat(2) * eta5;
        if (!(Rat(0) < d5 && d5 < Rat(1) && eta5.sgn() > 0 && c5 > Rat(1)))
            throw std::runtime_error("invalid bilateral parameters");
        Rat L5 = std::max({c5 / (c5 - Rat(1)), d5 / (Rat(1) - d5), (Rat(1) + d5) * (Rat(1) + c5) / (c5 - d5)});
        Rat Ab = Rat(1) + eta5 * eta5 / gam5, Bb = L5 / gam5;
        Rat kc = Rat(1) + tc;
        Rat Cx3 = kc * (polyK / Rat(4)) * (Ab + Bb * u0 * u0);
        Rat Cxe = kc * (polyK / Rat(4)) * (Ab - Bb + Rat(2) * Bb * u0);
        Rat Cxw = kc * (Rat(1) + Rat(5) * um) / Rat(2);
        if (Cxe.sgn() < 0) throw std::runtime_error("Cxe < 0");

        std::vector<Rat> cs_x;
        if (tau.sgn() > 0) {
            const auto& sV = ic.at("sec2_V0");
            const auto& sC = ic.at("sec2_coupled");
            Rat a0 = parse_rat(sV.at("a")), b0 = parse_rat(sV.at("b")), r0 = parse_rat(sV.at("r"));
            Rat thV0 = parse_rat(sV.at("thV")), m0 = parse_rat(sV.at("m")), n0 = parse_rat(sV.at("n")), V0 = parse_rat(sV.at("V0"));
            if (!(thV0.sgn() > 0 && V0.sgn() >= 0)) throw std::runtime_error("invalid thV0/V0");
            tot_sec2 += verify_sec2(C_star, a0, b0, r0, thV0, Rat(0), m0, n0, xL, xR, sV.at("bernstein"), "int_V0");
            if (m0 + n0 * xL - thV0 * xL * xL - Rat(1) < thV0 * V0 ||
                m0 + n0 * xR - thV0 * xR * xR - Rat(1) < thV0 * V0)
                throw std::runtime_error("V0 endpoint bound FAILED");
            Rat m1R = Rat(1) + xR;
            Rat c0_t = Rat(2) * tau - tau * tau * m1R;
            if (c0_t.sgn() <= 0 || qref.sgn() <= 0) throw std::runtime_error("invalid tau/qref");
            Rat alpha_V = (c0_t + Rat(4, 3) * tau * tau * V0 / m1R) / (Rat(1) + tau * tau * V0);
            Rat wV = Rat(5) * dg + Rat(5) * qref.pow(4) * alpha_V;
            Rat wM3 = Rat(5) * qref.pow(4) * tau * tau / Rat(3);
            Rat ac = parse_rat(sC.at("a")), bc = parse_rat(sC.at("b")), rc = parse_rat(sC.at("r"));
            Rat sc = parse_rat(sC.at("sc")), mc = parse_rat(sC.at("m")), nc = parse_rat(sC.at("n"));
            if (sc.sgn() <= 0) throw std::runtime_error("sc <= 0");
            Rat thVc = sc * wV, thM3c = sc * wM3;
            tot_sec2 += verify_sec2(C_star, ac, bc, rc, thVc, thM3c, mc, nc, xL, xR, sC.at("bernstein"), "int_coupled");
            cs_x = {
                (qref.pow(5) + Rat(5) * qref.pow(4) * (Rat(1) - qref) - Rat(1) + (mc - Rat(1)) / sc) / K,
                (Rat(5) * qref.pow(4) + nc / sc + xi) / K,
                (Rat(5) * dg - thVc / sc) / K,
                (-Cx3) / K
            };
        } else {
            cs_x = {Rat(0), (Rat(5) + xi) / K, (Rat(10) + Rat(5) * dg) / K, (Rat(10) - Cx3) / K, Rat(5) / K, Rat(1) / K};
        }
        for (const auto& bc : bern1d(cs_x, xL, xR))
            if (bc.sgn() < 0) throw std::runtime_error("cs(x) Bernstein FAILED");

        Poly3 P_cs;
        for (size_t k = 0; k < cs_x.size(); ++k)
            if (cs_x[k].sgn() != 0) P_cs.t[{static_cast<int>(k), 0, 0}] = cs_x[k];

        Rat Lhi_B = xR - z_cut.pow(8);
        for (int reg = 0; reg < 2; ++reg) {
            const auto& boxes = (reg == 0) ? ic.at("boxes_A").arr : ic.at("boxes_B").arr;
            Rat zlo = (reg == 0) ? Rat(0) : z_cut;
            Rat zhi = (reg == 0) ? z_cut : z_max;
            verify_2d_cover(boxes, zlo, zhi, "int" + std::to_string(idx) + (reg == 0 ? "_A" : "_B"));
            Poly3 Enum = (reg == 0) ? P_Enum : Pv1mv.scale(Lhi_B);
            Poly3 xmPnum = (reg == 0) ? P_xmPnum : (Px * Dv - P1mv2.scale(Lhi_B));
            Poly3 Pnum = (reg == 0) ? P_Pnum : Poly3{};
            Poly3 MRnum = (reg == 0) ? P_MRnum : P1mv.scale(Lhi_B);

            Poly3 Base_D2 = (P_cs - Pz4.scale(xi) - (Px * Pz8).scale(Cxw)) * Dv2
                            - (Pz6 * P1mz2_5) * Dv2
                            - (Pz4 * P1mz2_3 * Enum * Dv).scale(Rat(5))
                            - (Pz2 * P1mz2 * Enum * Enum).scale(Rat(5))
                            + (Px * Pz4 * xmPnum * Dv).scale(Cxe);

            for (size_t bi = 0; bi < boxes.size(); ++bi) {
                const auto& box = boxes[bi];
                Rat za = parse_rat(box.at("z").arr[0]), zb = parse_rat(box.at("z").arr[1]);
                Rat va = parse_rat(box.at("v").arr[0]), vb = parse_rat(box.at("v").arr[1]);
                Rat c_lam = parse_rat(box.at("c_lam"));
                const std::string& mode = box.at("mode").s;
                Rat pf = parse_rat(box.at("param"));
                if (c_lam.sgn() <= 0) throw std::runtime_error("c_lam <= 0");

                Poly3 inner1 = Pz2 * P1mz2_2 * Dv + Enum + (Pz * P1mz2 * Dv).scale(Rat(2) * c_lam) + Dv.scale(Rat(3) * c_lam * c_lam);
                Poly3 cond1 = Dv2.scale(tc * c_lam.pow(4)) - Enum * inner1;
                assert_poly3_nonneg(cond1, xL, xR, za, zb, va, vb, "cond1");

                Poly3 mix_D2 = Enum * (Pz2 * Pz * P1mz2_2 * Dv).scale(Rat(4) * c_lam)
                               + (Pz * Enum * Enum).scale(Rat(4) * c_lam)
                               + Enum * (Pz2 * P1mz2 * Dv).scale(Rat(3) * c_lam * c_lam)
                               + Enum * (Pz * Dv).scale(Rat(2) * c_lam.pow(3));
                Poly3 rem_D2 = Base_D2 - mix_D2;
                Poly3 H_poly;
                if (mode == "U_const") {
                    if (pf.sgn() <= 0) throw std::runtime_error("sig0 <= 0");
                    Poly3 sec3 = Pz4.scale(Rat(5) * dg) + Pz6.scale(Rat(10) * dg)
                                 - (Pz2 * P1pz2).scale(Rat(3) * pf * dg)
                                 - (Pz8 * P1pz2_2).scale((dg * dg) / pf.pow(3));
                    H_poly = rem_D2 + sec3 * Dv2 + (Pz2 * Pnum * Dv).scale(Rat(5) * dg);
                } else if (mode == "U_lin") {
                    if (pf.sgn() <= 0) throw std::runtime_error("tau0 <= 0");
                    Poly3 sec3 = Pz4.scale(Rat(5) * dg) + Pz6.scale(Rat(10) * dg)
                                 - (Pz4 * P1pz2).scale(Rat(3) * pf * dg)
                                 - (Pz2 * P1pz2_2).scale((dg * dg) / pf.pow(3));
                    H_poly = rem_D2 + sec3 * Dv2 + (Pz2 * Pnum * Dv).scale(Rat(5) * dg);
                } else if (mode == "C") {
                    if (pf.sgn() < 0 || dg * (Rat(1) + zb * zb) < pf.pow(4) * zb * zb)
                        throw std::runtime_error("Mode C validity FAILED");
                    H_poly = rem_D2 * P1pz2;
                    if (pf.sgn() > 0) {
                        H_poly = H_poly + (Pz4 * (Pz2 * P1pz2_2 * Dv2 + Pnum * Dv)).scale(Rat(5) * pf.pow(4));
                        H_poly = H_poly - (Pz6 * P1pz2 * Dv2).scale(Rat(4) * pf.pow(5));
                    }
                    H_poly = H_poly - (Pz8 * P1pz2 * Dv2).scale(Rat(5) * dg);
                    Poly3 coef_MR = P1pz2.scale(dg) - Pz2.scale(pf.pow(4));
                    H_poly = H_poly - (Pz2 * coef_MR * MRnum * Dv).scale(Rat(5));
                } else {
                    throw std::runtime_error("Unknown mode: " + mode);
                }
                assert_poly3_nonneg(H_poly, xL, xR, za, zb, va, vb, "H_poly");
            }
            if (reg == 0) tot_A += boxes.size(); else tot_B += boxes.size();
        }
    }
    if (cur_x != x_max) throw std::runtime_error("x-interval tiling incomplete");
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "DENSITY_CHECK_CPP_PASS | C*=" << C_star.str()
              << " (density 4/39) | intervals=" << ivs.size()
              << " | boxes A=" << tot_A << " B=" << tot_B
              << " | sec2_ivs=" << tot_sec2
              << " | time=" << secs << "s\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "VERIFIER_CPP_GMP_FAIL: " << e.what() << "\n";
    return 1;
}
