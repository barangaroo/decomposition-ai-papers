/*
 * Clean-Room Independent C++17 Integer-Only Fixed-Point Interval Verifier
 * for Bring's Curve X_4 (Genus 4) Strict Local Maximality in T_4.
 *
 * No code shared with the author certifier verify/certify_bring_core.c. It shares the per-cell quadrature rule
 * (midpoint + c20, c02 terms + mixed term) with that certifier, so it is not independent on that rule.
 * Distinct scale SHIFT = 52 (vs author 56), distinct grids (96x96 PoU,
 * 240x270 edge / 140x210 diag overlaps, 40x40 quadrature), plus direct
 * Area(X_4) = 12*pi integration check, multi-threaded with std::thread.
 *
 * Build:
 *   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread cleanroom_bring_v3_part2.cpp -o cleanroom_bring_v3_part2
 */

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int SH = 52;
static constexpr i128 SC = (i128(1) << SH);
static constexpr i128 LIM = (i128(1) << 116);

[[noreturn]] static void fail(const char *m) {
    std::fprintf(stderr, "CLEANROOM_FAIL: %s\n", m);
    std::exit(77);
}

static inline void chk(i128 x) {
    if (x > LIM || x < -LIM) fail("i128 range overflow");
}

static inline void mul256(u128 a, u128 b, u128 &hi, u128 &lo) {
    uint64_t a0 = static_cast<uint64_t>(a), a1 = static_cast<uint64_t>(a >> 64);
    uint64_t b0 = static_cast<uint64_t>(b), b1 = static_cast<uint64_t>(b >> 64);
    u128 p00 = u128(a0) * b0;
    u128 p01 = u128(a0) * b1;
    u128 p10 = u128(a1) * b0;
    u128 p11 = u128(a1) * b1;
    u128 carry_mid = (p00 >> 64) + static_cast<uint64_t>(p01) + static_cast<uint64_t>(p10);
    lo = (p00 & 0xFFFFFFFFFFFFFFFFULL) | (carry_mid << 64);
    hi = p11 + (p01 >> 64) + (p10 >> 64) + (carry_mid >> 64);
}

static inline void div256(u128 nh, u128 nl, u128 d, u128 &q, u128 &r) {
    if (d == 0) fail("div256 by zero");
    if (nh >= d) fail("div256 overflow");
    u128 rem = nh, quo = 0;
    for (int k = 127; k >= 0; --k) {
        int top = static_cast<int>(rem >> 127);
        rem = (rem << 1) | ((nl >> k) & 1);
        quo <<= 1;
        if (top || rem >= d) {
            rem -= d;
            quo |= 1;
        }
    }
    q = quo;
    r = rem;
}

static inline void mul_fl_cl(i128 a, i128 b, i128 &fl, i128 &cl) {
    if (a == 0 || b == 0) { fl = cl = 0; return; }
    bool neg = (a < 0) != (b < 0);
    u128 ua = static_cast<u128>(a < 0 ? -a : a);
    u128 ub = static_cast<u128>(b < 0 ? -b : b);
    u128 hi, lo;
    mul256(ua, ub, hi, lo);
    if (hi >= (u128(1) << (SH - 6))) fail("mul_fl_cl overflow");
    u128 q = (hi << (128 - SH)) | (lo >> SH);
    u128 rem = lo & ((u128(1) << SH) - 1);
    if (!neg) { fl = static_cast<i128>(q); cl = static_cast<i128>(q + (rem != 0 ? 1 : 0)); }
    else      { cl = -static_cast<i128>(q); fl = -static_cast<i128>(q + (rem != 0 ? 1 : 0)); }
}

static inline void div_fl_cl(i128 a, i128 b, i128 &fl, i128 &cl) {
    if (b == 0) fail("div_fl_cl by zero");
    if (a == 0) { fl = cl = 0; return; }
    bool neg = (a < 0) != (b < 0);
    u128 ua = static_cast<u128>(a < 0 ? -a : a);
    u128 ub = static_cast<u128>(b < 0 ? -b : b);
    u128 q, r;
    div256(ua >> (128 - SH), ua << SH, ub, q, r);
    if (q > static_cast<u128>(LIM)) fail("div_fl_cl overflow");
    if (!neg) { fl = static_cast<i128>(q); cl = static_cast<i128>(q + (r != 0 ? 1 : 0)); }
    else      { cl = -static_cast<i128>(q); fl = -static_cast<i128>(q + (r != 0 ? 1 : 0)); }
}

static inline i128 isqrt_sc(i128 x, bool up) {
    if (x < 0) fail("sqrt negative");
    if (x == 0) return 0;
    u128 ux = static_cast<u128>(x);
    u128 nh = ux >> (128 - SH), nl = ux << SH;
    u128 lo = 0, hi = (u128(1) << 88);
    while (lo < hi) {
        u128 mid = lo + ((hi - lo + 1) >> 1), sh, sl;
        mul256(mid, mid, sh, sl);
        if (sh < nh || (sh == nh && sl <= nl)) lo = mid;
        else hi = mid - 1;
    }
    u128 sh, sl, sh2, sl2;
    mul256(lo, lo, sh, sl);
    mul256(lo + 1, lo + 1, sh2, sl2);
    if (sh > nh || (sh == nh && sl > nl)) fail("isqrt lo");
    if (sh2 < nh || (sh2 == nh && sl2 <= nl)) fail("isqrt hi");
    bool exact = (sh == nh && sl == nl);
    return static_cast<i128>((up && !exact) ? (lo + 1) : lo);
}

struct Iv {
    i128 lo, hi;
    static Iv raw(i128 a, i128 b) {
        if (a > b) fail("inverted Iv");
        chk(a); chk(b);
        return {a, b};
    }
    static Iv from_i(int64_t n) { i128 v = i128(n) << SH; return raw(v, v); }
    static Iv from_rat(int64_t p, int64_t q) {
        i128 fl, cl; div_fl_cl(i128(p), i128(q), fl, cl); return raw(fl, cl);
    }
    Iv operator+(const Iv &o) const { return raw(lo + o.lo, hi + o.hi); }
    Iv operator-(const Iv &o) const { return raw(lo - o.hi, hi - o.lo); }
    Iv operator-() const { return raw(-hi, -lo); }
    Iv operator*(const Iv &o) const {
        i128 fl[4], cl[4];
        mul_fl_cl(lo, o.lo, fl[0], cl[0]);
        mul_fl_cl(lo, o.hi, fl[1], cl[1]);
        mul_fl_cl(hi, o.lo, fl[2], cl[2]);
        mul_fl_cl(hi, o.hi, fl[3], cl[3]);
        i128 a = fl[0], b = cl[0];
        for (int k = 1; k < 4; ++k) { if (fl[k] < a) a = fl[k]; if (cl[k] > b) b = cl[k]; }
        return raw(a, b);
    }
    Iv operator/(const Iv &o) const {
        if (o.lo <= 0 && o.hi >= 0) fail("Iv div zero");
        i128 fl[4], cl[4];
        div_fl_cl(lo, o.lo, fl[0], cl[0]);
        div_fl_cl(lo, o.hi, fl[1], cl[1]);
        div_fl_cl(hi, o.lo, fl[2], cl[2]);
        div_fl_cl(hi, o.hi, fl[3], cl[3]);
        i128 a = fl[0], b = cl[0];
        for (int k = 1; k < 4; ++k) { if (fl[k] < a) a = fl[k]; if (cl[k] > b) b = cl[k]; }
        return raw(a, b);
    }
    Iv scale_i(int64_t n) const { return n >= 0 ? raw(lo * n, hi * n) : raw(hi * n, lo * n); }
    Iv div_i(int64_t n) const {
        if (n == 0) fail("div_i zero");
        Iv x = *this;
        if (n < 0) { x = -x; n = -n; }
        i128 a = x.lo >= 0 ? (x.lo / n) : -(((-x.lo) + n - 1) / n);
        i128 b = x.hi >= 0 ? ((x.hi + n - 1) / n) : -((-x.hi) / n);
        return raw(a, b);
    }
    Iv sqr() const {
        if (lo <= 0 && hi >= 0) {
            i128 m = (-lo > hi) ? -lo : hi, fl, cl;
            mul_fl_cl(m, m, fl, cl);
            return raw(0, cl);
        }
        return (*this) * (*this);
    }
    Iv sqrt() const {
        if (lo < 0) fail("Iv sqrt neg");
        return raw(isqrt_sc(lo, false), isqrt_sc(hi, true));
    }
    i128 absmax() const { i128 a = lo < 0 ? -lo : lo, b = hi < 0 ? -hi : hi; return a > b ? a : b; }
    Iv absmax_iv() const { i128 m = absmax(); return raw(m, m); }
};

static inline Iv hull(const Iv &a, const Iv &b) {
    return Iv::raw(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi);
}

static i128 parse_i128_str(const char *s) {
    while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') ++s;
    bool neg = false;
    if (*s == '-') { neg = true; ++s; } else if (*s == '+') ++s;
    if (*s < '0' || *s > '9') fail("bad i128");
    u128 v = 0;
    while (*s >= '0' && *s <= '9') { v = v * 10 + static_cast<u128>(*s - '0'); ++s; }
    i128 r = neg ? -static_cast<i128>(v) : static_cast<i128>(v);
    chk(r);
    return r;
}

static void print_i128(i128 x) {
    if (x < 0) { std::putchar('-'); x = -x; }
    if (x == 0) { std::putchar('0'); return; }
    char buf[48]; int n = 0; u128 u = static_cast<u128>(x);
    while (u > 0) { buf[n++] = static_cast<char>('0' + static_cast<int>(u % 10)); u /= 10; }
    for (int i = n - 1; i >= 0; --i) std::putchar(buf[i]);
}

static Iv iv_from_dec(const char *s) {
    while (*s == ' ' || *s == '\t') ++s;
    bool neg = false;
    if (*s == '-') { neg = true; ++s; } else if (*s == '+') ++s;
    const char *sl = std::strchr(s, '/');
    if (sl) {
        int64_t p = std::strtoll(s, nullptr, 10), q = std::strtoll(sl + 1, nullptr, 10);
        if (neg) p = -p;
        return Iv::from_rat(p, q);
    }
    u128 m = 0; int e10 = 0, sig = 0; bool dot = false, trunc = false;
    while (*s && *s != 'e' && *s != 'E' && *s != ' ' && *s != '\n' && *s != '\r') {
        if (*s == '.') dot = true;
        else if (*s >= '0' && *s <= '9') {
            int d = *s - '0';
            if (sig < 24) { m = m * 10 + static_cast<u128>(d); if (m != 0) ++sig; if (dot) --e10; }
            else { if (d != 0) trunc = true; if (!dot) ++e10; }
        } else fail("bad dec char");
        ++s;
    }
    if (*s == 'e' || *s == 'E') e10 += static_cast<int>(std::strtol(s + 1, nullptr, 10));
    if (m == 0 && !trunc) return Iv::from_i(0);
    u128 ml = m, mh = m + (trunc ? 1 : 0);
    if (e10 >= 0) {
        if (e10 > 18) fail("large dec exp");
        u128 p10 = 1; for (int k = 0; k < e10; ++k) p10 *= 10;
        i128 lo = static_cast<i128>((ml * p10) << SH);
        i128 hi = static_cast<i128>((mh * p10) << SH);
        return neg ? Iv::raw(-hi, -lo) : Iv::raw(lo, hi);
    }
    int e = -e10;
    u128 lh = ml >> (128 - SH), ll = ml << SH;
    u128 hh = mh >> (128 - SH), hl = mh << SH;
    while (e > 0) {
        int st = e > 18 ? 18 : e;
        u128 d10 = 1; for (int k = 0; k < st; ++k) d10 *= 10;
        u128 q1, r1, q2, r2;
        div256(lh, ll, d10, q1, r1);
        div256(hh, hl, d10, q2, r2);
        if (r2 != 0) ++q2;
        lh = 0; ll = q1; hh = 0; hl = q2;
        e -= st;
    }
    return neg ? Iv::raw(-static_cast<i128>(hl), -static_cast<i128>(ll))
               : Iv::raw(static_cast<i128>(ll), static_cast<i128>(hl));
}

/* ==================== Jet2 & Jet3 (Taylor series) ==================== */

struct J2 {
    Iv c00, c10, c01, c20, c11, c02;
    static J2 C(Iv c) { Iv z = Iv::from_i(0); return {c, z, z, z, z, z}; }
    static J2 X(Iv x) { Iv z = Iv::from_i(0), o = Iv::from_i(1); return {x, o, z, z, z, z}; }
    static J2 Y(Iv y) { Iv z = Iv::from_i(0), o = Iv::from_i(1); return {y, z, o, z, z, z}; }
    J2 operator+(const J2 &b) const { return {c00+b.c00, c10+b.c10, c01+b.c01, c20+b.c20, c11+b.c11, c02+b.c02}; }
    J2 operator-(const J2 &b) const { return {c00-b.c00, c10-b.c10, c01-b.c01, c20-b.c20, c11-b.c11, c02-b.c02}; }
    J2 operator-() const { return {-c00, -c10, -c01, -c20, -c11, -c02}; }
    J2 addc(Iv c) const { return {c00+c, c10, c01, c20, c11, c02}; }
    J2 sc(Iv s) const { return {c00*s, c10*s, c01*s, c20*s, c11*s, c02*s}; }
    J2 sci(int64_t n) const { return {c00.scale_i(n), c10.scale_i(n), c01.scale_i(n), c20.scale_i(n), c11.scale_i(n), c02.scale_i(n)}; }
    J2 divi(int64_t n) const { return {c00.div_i(n), c10.div_i(n), c01.div_i(n), c20.div_i(n), c11.div_i(n), c02.div_i(n)}; }
    J2 operator*(const J2 &b) const {
        return {
            c00*b.c00,
            c00*b.c10 + c10*b.c00,
            c00*b.c01 + c01*b.c00,
            c00*b.c20 + c10*b.c10 + c20*b.c00,
            c00*b.c11 + c10*b.c01 + c01*b.c10 + c11*b.c00,
            c00*b.c02 + c01*b.c01 + c02*b.c00
        };
    }
    J2 inv() const {
        Iv inv0 = Iv::from_i(1) / c00, z = Iv::from_i(0);
        J2 d = {z, c10*inv0, c01*inv0, c20*inv0, c11*inv0, c02*inv0};
        J2 d2 = d * d;
        return {inv0, -(d.c10*inv0), -(d.c01*inv0), (d2.c20-d.c20)*inv0, (d2.c11-d.c11)*inv0, (d2.c02-d.c02)*inv0};
    }
    J2 operator/(const J2 &b) const { return (*this) * b.inv(); }
    J2 sqrt() const {
        Iv s0 = c00.sqrt(), inv0 = Iv::from_i(1) / c00, z = Iv::from_i(0);
        J2 d = {z, c10*inv0, c01*inv0, c20*inv0, c11*inv0, c02*inv0};
        J2 d2 = d * d;
        return {s0, s0*d.c10.div_i(2), s0*d.c01.div_i(2),
                s0*(d.c20.div_i(2) - d2.c20.div_i(8)),
                s0*(d.c11.div_i(2) - d2.c11.div_i(8)),
                s0*(d.c02.div_i(2) - d2.c02.div_i(8))};
    }
};

struct J3 {
    Iv c00, c10, c01, c20, c11, c02, c30, c21, c12, c03;
    static J3 C(Iv c) { Iv z = Iv::from_i(0); return {c, z, z, z, z, z, z, z, z, z}; }
    static J3 X(Iv x) { Iv z = Iv::from_i(0), o = Iv::from_i(1); return {x, o, z, z, z, z, z, z, z, z}; }
    static J3 Y(Iv y) { Iv z = Iv::from_i(0), o = Iv::from_i(1); return {y, z, o, z, z, z, z, z, z, z}; }
    J3 operator+(const J3 &b) const {
        return {c00+b.c00, c10+b.c10, c01+b.c01, c20+b.c20, c11+b.c11, c02+b.c02,
                c30+b.c30, c21+b.c21, c12+b.c12, c03+b.c03};
    }
    J3 operator-(const J3 &b) const {
        return {c00-b.c00, c10-b.c10, c01-b.c01, c20-b.c20, c11-b.c11, c02-b.c02,
                c30-b.c30, c21-b.c21, c12-b.c12, c03-b.c03};
    }
    J3 operator-() const { return {-c00, -c10, -c01, -c20, -c11, -c02, -c30, -c21, -c12, -c03}; }
    J3 addc(Iv c) const { return {c00+c, c10, c01, c20, c11, c02, c30, c21, c12, c03}; }
    J3 sc(Iv s) const {
        return {c00*s, c10*s, c01*s, c20*s, c11*s, c02*s, c30*s, c21*s, c12*s, c03*s};
    }
    J3 operator*(const J3 &b) const {
        return {
            c00*b.c00,
            c00*b.c10 + c10*b.c00,
            c00*b.c01 + c01*b.c00,
            c00*b.c20 + c10*b.c10 + c20*b.c00,
            c00*b.c11 + c10*b.c01 + c01*b.c10 + c11*b.c00,
            c00*b.c02 + c01*b.c01 + c02*b.c00,
            c00*b.c30 + c10*b.c20 + c20*b.c10 + c30*b.c00,
            c00*b.c21 + c10*b.c11 + c01*b.c20 + c20*b.c01 + c11*b.c10 + c21*b.c00,
            c00*b.c12 + c10*b.c02 + c01*b.c11 + c11*b.c01 + c02*b.c10 + c12*b.c00,
            c00*b.c03 + c01*b.c02 + c02*b.c01 + c03*b.c00
        };
    }
    J3 inv() const {
        Iv inv0 = Iv::from_i(1) / c00, z = Iv::from_i(0);
        J3 d = {z, c10*inv0, c01*inv0, c20*inv0, c11*inv0, c02*inv0, c30*inv0, c21*inv0, c12*inv0, c03*inv0};
        J3 d2 = d * d, d3 = d2 * d;
        return (J3::C(Iv::from_i(1)) - d + d2 - d3).sc(inv0);
    }
};

/* ==================== Geometry & Certificate ==================== */

struct Mode { int kind, pos, m, sgn; Iv c; Iv a[34]; };
struct QMode { int kind, pos, n, sgn; Iv c; };
struct TTerm { int a, i, j; Iv w; };

struct Geom {
    Iv phi, cs[5], sn[5], c_pi5, s_pi5, t_pi5, rm, rd;
    Iv R3_6m[6][6], Gd_6m[6][6], R3_5p[5][5], Gd_5p[5][5], R3_5pp[5][5], Gd_5pp[5][5], R3_4p[4][4], Gd_4p[4][4];
};

struct Data {
    int M_ang, N_rad, N_Q;
    Iv tau_in, tau_out, lam[3];
    std::vector<Mode> eig[3];
    std::vector<QMode> Q[2];
    std::vector<TTerm> T[7];
};

static void mm_d(int d, const Iv A[6][6], const Iv B[6][6], Iv C[6][6]) {
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j) {
            Iv s = Iv::from_i(0);
            for (int k = 0; k < d; ++k) s = s + A[i][k] * B[k][j];
            C[i][j] = s;
        }
}

static void init_geom(Geom &G) {
    // Independent exact enclosure of phi = (1 + sqrt(5))/2 via integer isqrt:
    G.phi = (Iv::from_i(1) + Iv::from_i(5).sqrt()).div_i(2);
    Iv pchk = G.phi.sqr() - G.phi - Iv::from_i(1);
    if (!(pchk.lo <= 0 && pchk.hi >= 0)) fail("phi enclosure check failed");
    Iv one = Iv::from_i(1), z0 = Iv::from_i(0);
    Iv c1 = (G.phi - one).div_i(2), c2 = -G.phi.div_i(2);
    Iv s1 = (one - c1.sqr()).sqrt(), s2 = (one - c2.sqr()).sqrt();
    G.cs[0] = one; G.cs[1] = c1; G.cs[2] = c2; G.cs[3] = c2; G.cs[4] = c1;
    G.sn[0] = z0;  G.sn[1] = s1; G.sn[2] = s2; G.sn[3] = -s2; G.sn[4] = -s1;
    G.c_pi5 = G.phi.div_i(2);
    G.s_pi5 = (one - G.c_pi5.sqr()).sqrt();
    G.t_pi5 = G.s_pi5 / G.c_pi5;
    G.rm = c1.sqrt();
    G.rd = (one - G.t_pi5.sqr()).sqrt();

    int p2[5] = {2,1,0,4,3}, p3[5] = {0,1,4,3,2};
    Iv sq25 = Iv::from_rat(2, 5).sqrt(), F5[4][5];
    for (int k = 1; k <= 2; ++k)
        for (int i = 0; i < 5; ++i) {
            int j = (i + 2) % 5;
            F5[2*k-2][i] = sq25 * G.cs[(k*j)%5];
            F5[2*k-1][i] = sq25 * G.sn[(k*j)%5];
        }
    Iv R2_4[6][6], R3_4[6][6], T23[6][6], Gd[6][6];
    for (int r = 0; r < 4; ++r)
        for (int c = 0; c < 4; ++c) {
            Iv a2 = z0, a3 = z0;
            for (int i = 0; i < 5; ++i) {
                a2 = a2 + F5[r][p2[i]] * F5[c][i];
                a3 = a3 + F5[r][p3[i]] * F5[c][i];
            }
            R2_4[r][c] = a2; R3_4[r][c] = a3; G.R3_4p[r][c] = a3;
        }
    mm_d(4, R2_4, R3_4, T23); mm_d(4, T23, T23, Gd);
    for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) G.Gd_4p[r][c] = Gd[r][c];

    int subs[10][2];
    for (int j = 0; j < 5; ++j) {
        int u = (j+3)%5, v = (j+2)%5; if (u > v) std::swap(u, v); subs[j][0]=u; subs[j][1]=v;
        u = (j+4)%5; v = (j+1)%5; if (u > v) std::swap(u, v); subs[5+j][0]=u; subs[5+j][1]=v;
    }
    int p2j[5], p3j[5], m2[10], m3[10];
    for (int j = 0; j < 5; ++j) { p2j[j]=(p2[(j+3)%5]+2)%5; p3j[j]=(p3[(j+3)%5]+2)%5; }
    for (int k = 0; k < 10; ++k) {
        int u2=p2j[subs[k][0]], v2=p2j[subs[k][1]]; if (u2>v2) std::swap(u2,v2);
        int u3=p3j[subs[k][0]], v3=p3j[subs[k][1]]; if (u3>v3) std::swap(u3,v3);
        m2[k] = m3[k] = -1;
        for (int r = 0; r < 10; ++r) {
            if (subs[r][0]==u2 && subs[r][1]==v2) m2[k]=r;
            if (subs[r][0]==u3 && subs[r][1]==v3) m3[k]=r;
        }
        if (m2[k]<0 || m3[k]<0) fail("subs map");
    }
    Iv Q5[5][10], is10 = one / Iv::from_i(10).sqrt(), snrm = Iv::from_rat(8, 15).sqrt();
    for (int j = 0; j < 5; ++j) {
        Q5[0][j] = is10; Q5[0][5+j] = -is10;
        Q5[1][j] = snrm*c1*G.cs[j];         Q5[1][5+j] = -(snrm*c2*G.cs[j]);
        Q5[2][j] = snrm*c1*G.sn[j];         Q5[2][5+j] = -(snrm*c2*G.sn[j]);
        Q5[3][j] = snrm*c2*G.cs[(2*j)%5];   Q5[3][5+j] = -(snrm*c1*G.cs[(2*j)%5]);
        Q5[4][j] = snrm*c2*G.sn[(2*j)%5];   Q5[4][5+j] = -(snrm*c1*G.sn[(2*j)%5]);
    }
    Iv R2_5[6][6], R3_5[6][6];
    for (int r = 0; r < 5; ++r)
        for (int c = 0; c < 5; ++c) {
            Iv a2 = z0, a3 = z0;
            for (int k = 0; k < 10; ++k) { a2 = a2 + Q5[r][m2[k]]*Q5[c][k]; a3 = a3 + Q5[r][m3[k]]*Q5[c][k]; }
            R2_5[r][c] = a2; R3_5[r][c] = a3; G.R3_5p[r][c] = a3; G.R3_5pp[r][c] = -a3;
        }
    mm_d(5, R2_5, R3_5, T23); mm_d(5, T23, T23, Gd);
    for (int r = 0; r < 5; ++r) for (int c = 0; c < 5; ++c) { G.Gd_5p[r][c] = Gd[r][c]; G.Gd_5pp[r][c] = Gd[r][c]; }

    int pr6[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    Iv is2 = one / Iv::from_i(2).sqrt(), nis2 = -is2;
    Iv U6[6][6] = {
        {one,z0,z0,z0,z0,z0}, {z0,z0,z0,nis2,z0,nis2}, {z0,z0,is2,z0,nis2,z0},
        {z0,z0,nis2,z0,nis2,z0}, {z0,z0,z0,nis2,z0,is2}, {z0,one,z0,z0,z0,z0}
    }, U6T[6][6], W2[6][6], W3[6][6], tmp[6][6], R2_6[6][6], R3_6[6][6];
    for (int i=0;i<6;++i) for (int j=0;j<6;++j) U6T[i][j]=U6[j][i];
    for (int r=0;r<6;++r) for (int c=0;c<6;++c) {
        int a=pr6[r][0], b=pr6[r][1], u=pr6[c][0], v=pr6[c][1];
        W2[r][c] = -(R2_4[a][u]*R2_4[b][v] - R2_4[a][v]*R2_4[b][u]);
        W3[r][c] = -(R3_4[a][u]*R3_4[b][v] - R3_4[a][v]*R3_4[b][u]);
    }
    mm_d(6, U6T, W2, tmp); mm_d(6, tmp, U6, R2_6);
    mm_d(6, U6T, W3, tmp); mm_d(6, tmp, U6, R3_6);
    mm_d(6, R2_6, R3_6, T23); mm_d(6, T23, T23, G.Gd_6m);
    for (int r=0;r<6;++r) for (int c=0;c<6;++c) G.R3_6m[r][c] = R3_6[r][c];
}

static void load_data(const char *path, Data &D) {
    FILE *f = std::fopen(path, "r");
    if (!f) fail("open input");
    char b1[128], b2[128];
    if (std::fscanf(f, "%d %d %d %127s %127s", &D.M_ang, &D.N_rad, &D.N_Q, b1, b2) != 5) fail("hdr");
    D.tau_in = iv_from_dec(b1); D.tau_out = iv_from_dec(b2);
    for (int r = 0; r < 3; ++r) {
        int nm;
        if (std::fscanf(f, "%127s %d", b1, &nm) != 2) fail("eig hdr");
        D.lam[r] = iv_from_dec(b1);
        D.eig[r].resize(nm);
        for (int j = 0; j < nm; ++j) {
            auto &md = D.eig[r][j];
            if (std::fscanf(f, "%d %d %d %d %127s", &md.kind, &md.pos, &md.m, &md.sgn, b1) != 5) fail("eig");
            md.c = iv_from_dec(b1);
            md.a[0] = Iv::from_i(1);
            for (int n = 0; n <= D.N_rad; ++n) {
                Iv ap = n >= 1 ? md.a[n-1] : Iv::from_i(0);
                Iv t1 = (Iv::from_i(int64_t(2)*n*(md.m+n)) - D.lam[r]) * md.a[n];
                Iv t2 = n >= 1 ? ap.scale_i(int64_t(n-1)*(md.m+n-1)) : Iv::from_i(0);
                md.a[n+1] = (t1 - t2).div_i(int64_t(n+1)*(md.m+n+1));
            }
        }
    }
    for (int q = 0; q < 2; ++q) {
        int nm;
        if (std::fscanf(f, "%d", &nm) != 1) fail("Q hdr");
        D.Q[q].resize(nm);
        for (int j = 0; j < nm; ++j) {
            auto &qm = D.Q[q][j];
            if (std::fscanf(f, "%d %d %d %d %127s", &qm.kind, &qm.pos, &qm.n, &qm.sgn, b1) != 5) fail("Q");
            qm.c = iv_from_dec(b1);
        }
    }
    for (int tid = 0; tid < 7; ++tid) {
        int nt;
        if (std::fscanf(f, "%d", &nt) != 1) fail("T hdr");
        D.T[tid].resize(nt);
        for (int k = 0; k < nt; ++k) {
            auto &tt = D.T[tid][k];
            if (std::fscanf(f, "%d %d %d %127s %127s", &tt.a, &tt.i, &tt.j, b1, b2) != 5) fail("T");
            tt.w = Iv::raw(parse_i128_str(b1), parse_i128_str(b2));
        }
    }
    std::fclose(f);
}

/* ==================== Phase A: Quintic Hermite PoU ==================== */

static Iv p_val(Iv s) {
    Iv s2 = s.sqr(), s3 = s2 * s;
    return Iv::from_i(1) - s3 * (Iv::from_i(10) - s.scale_i(15) + s2.scale_i(6));
}
static Iv p_d1(Iv s) {
    Iv sl = Iv::raw(s.lo, s.lo), sh = Iv::raw(s.hi, s.hi);
    Iv vl = (sl.sqr() * (Iv::from_i(1) - sl).sqr()).scale_i(-30);
    Iv vh = (sh.sqr() * (Iv::from_i(1) - sh).sqr()).scale_i(-30);
    Iv r = hull(vl, vh);
    if (s.lo <= (SC >> 1) && s.hi >= (SC >> 1)) r = hull(r, Iv::from_rat(-15, 8));
    return r;
}
static Iv p_d2(Iv s) {
    Iv s3 = Iv::from_i(3).sqrt();
    Iv c1 = (Iv::from_i(3) - s3).div_i(6), c2 = (Iv::from_i(3) + s3).div_i(6), ex = s3.scale_i(10).div_i(3);
    Iv sl = Iv::raw(s.lo, s.lo), sh = Iv::raw(s.hi, s.hi);
    Iv vl = (sl * (Iv::from_i(1)-sl) * (Iv::from_i(1)-sl.scale_i(2))).scale_i(-60);
    Iv vh = (sh * (Iv::from_i(1)-sh) * (Iv::from_i(1)-sh.scale_i(2))).scale_i(-60);
    Iv r = hull(vl, vh);
    if (s.lo <= c1.hi && s.hi >= c1.lo) r = hull(r, -ex);
    if (s.lo <= c2.hi && s.hi >= c2.lo) r = hull(r, ex);
    return r;
}
static J2 psi_j2(const J2 &tau, Iv tin, Iv tout) {
    if (tau.c00.hi <= tin.lo) return J2::C(Iv::from_i(1));
    if (tau.c00.lo >= tout.hi) return J2::C(Iv::from_i(0));
    Iv invw = Iv::from_i(1) / (tout - tin);
    Iv sr = (tau.c00 - tin) * invw;
    i128 slo = sr.lo > 0 ? sr.lo : 0, shi = sr.hi < SC ? sr.hi : SC;
    if (slo > shi) slo = shi;
    Iv scl = Iv::raw(slo, shi);
    Iv pv = Iv::raw(p_val(Iv::raw(shi, shi)).lo, p_val(Iv::raw(slo, slo)).hi);
    Iv d1 = p_d1(scl) * invw, d2 = p_d2(scl) * (invw * invw);
    return {pv, d1*tau.c10, d1*tau.c01, d1*tau.c20 + d2.div_i(2)*tau.c10.sqr(),
            d1*tau.c11 + d2*(tau.c10*tau.c01), d1*tau.c02 + d2.div_i(2)*tau.c01.sqr()};
}
static J2 tau_pt(const J2 &jx, const J2 &jy, Iv wx, Iv wy) {
    J2 dx = jx.addc(-wx), dy = jy.addc(-wy);
    J2 dr = (-(jx.sc(wx)) - jy.sc(wy)).addc(Iv::from_i(1));
    J2 di = jx.sc(wy) - jy.sc(wx);
    return (dx*dx + dy*dy) / (dr*dr + di*di);
}

/* ==================== Phase B: Jet3 Evaluators ==================== */

struct U3 { Iv u0; J3 du, du2, du3; };
struct Z3 { Iv zr[36], zi[36]; J3 dx, dy, d2r, d2i, d3r, d3i; };

static U3 mk_u3(const J3 &u) {
    U3 p; p.u0 = u.c00; p.du = u; p.du.c00 = Iv::from_i(0); p.du2 = p.du * p.du; p.du3 = p.du2 * p.du; return p;
}
static J3 rad3(const Iv *a, const U3 &u, int N) {
    Iv z = Iv::from_i(0), r0 = a[N], r1 = z, r2 = z, r3 = z;
    for (int n = N - 1; n >= 0; --n) {
        r3 = r3*u.u0 + r2; r2 = r2*u.u0 + r1; r1 = r1*u.u0 + r0; r0 = r0*u.u0 + a[n];
    }
    return (u.du.sc(r1) + u.du2.sc(r2) + u.du3.sc(r3)).addc(r0);
}
static Z3 mk_z3(const J3 &jx, const J3 &jy, int M) {
    Z3 z; Iv x0 = jx.c00, y0 = jy.c00;
    z.zr[0] = Iv::from_i(1); z.zi[0] = Iv::from_i(0);
    for (int m = 0; m < M; ++m) { z.zr[m+1] = z.zr[m]*x0 - z.zi[m]*y0; z.zi[m+1] = z.zr[m]*y0 + z.zi[m]*x0; }
    z.dx = jx; z.dx.c00 = Iv::from_i(0); z.dy = jy; z.dy.c00 = Iv::from_i(0);
    z.d2r = z.dx*z.dx - z.dy*z.dy; z.d2i = (z.dx*z.dy).sc(Iv::from_i(2));
    z.d3r = z.d2r*z.dx - z.d2i*z.dy; z.d3i = z.d2r*z.dy + z.d2i*z.dx;
    return z;
}
static void zpow3(const Z3 &z, int m, J3 &re, J3 &im) {
    if (m == 0) { re = J3::C(Iv::from_i(1)); im = J3::C(Iv::from_i(0)); return; }
    re = J3::C(z.zr[m]) + z.dx.sc(z.zr[m-1].scale_i(m)) - z.dy.sc(z.zi[m-1].scale_i(m));
    im = J3::C(z.zi[m]) + z.dx.sc(z.zi[m-1].scale_i(m)) + z.dy.sc(z.zr[m-1].scale_i(m));
    if (m >= 2) {
        int64_t b2 = int64_t(m)*(m-1)/2;
        re = re + z.d2r.sc(z.zr[m-2].scale_i(b2)) - z.d2i.sc(z.zi[m-2].scale_i(b2));
        im = im + z.d2r.sc(z.zi[m-2].scale_i(b2)) + z.d2i.sc(z.zr[m-2].scale_i(b2));
    }
    if (m >= 3) {
        int64_t b3 = int64_t(m)*(m-1)*(m-2)/6;
        re = re + z.d3r.sc(z.zr[m-3].scale_i(b3)) - z.d3i.sc(z.zi[m-3].scale_i(b3));
        im = im + z.d3r.sc(z.zi[m-3].scale_i(b3)) + z.d3i.sc(z.zr[m-3].scale_i(b3));
    }
}
static void encl3(const J3 &jm, const J3 &jb, Iv hx, Iv hy, Iv &v, Iv &fx, Iv &fy) {
    Iv U = Iv::raw(-hx.hi, hx.hi), V = Iv::raw(-hy.hi, hy.hi);
    Iv hx2 = hx.sqr(), hy2 = hy.sqr(), hxy = hx * hy;
    Iv U2 = Iv::raw(0, hx2.hi), V2 = Iv::raw(0, hy2.hi), UV = Iv::raw(-hxy.hi, hxy.hi);
    Iv U3 = Iv::raw(-(hx2*hx).hi, (hx2*hx).hi), U2V = Iv::raw(-(hx2*hy).hi, (hx2*hy).hi);
    Iv UV2 = Iv::raw(-(hx*hy2).hi, (hx*hy2).hi), V3 = Iv::raw(-(hy2*hy).hi, (hy2*hy).hi);
    v = jm.c00 + jm.c10*U + jm.c01*V + jm.c20*U2 + jm.c11*UV + jm.c02*V2
        + jb.c30*U3 + jb.c21*U2V + jb.c12*UV2 + jb.c03*V3;
    fx = jm.c10 + jm.c20.scale_i(2)*U + jm.c11*V + jb.c30.scale_i(3)*U2 + jb.c21.scale_i(2)*UV + jb.c12*V2;
    fy = jm.c01 + jm.c11*U + jm.c02.scale_i(2)*V + jb.c21*U2 + jb.c12.scale_i(2)*UV + jb.c03.scale_i(3)*V2;
}

/* ==================== Phase C: Jet2 Quadrature ==================== */

struct U2 { Iv u0; J2 du, du2; };
struct Z2 { Iv zr[36], zi[36]; J2 dx, dy, d2r, d2i; };

static U2 mk_u2(const J2 &u) { U2 p; p.u0 = u.c00; p.du = u; p.du.c00 = Iv::from_i(0); p.du2 = p.du * p.du; return p; }
static void rad2(const Iv *a, const U2 &u, int N, J2 &R, J2 &Rp) {
    Iv z = Iv::from_i(0), r0 = a[N], r1 = z, r2 = z, r3 = z;
    for (int n = N - 1; n >= 0; --n) { r3 = r3*u.u0+r2; r2 = r2*u.u0+r1; r1 = r1*u.u0+r0; r0 = r0*u.u0+a[n]; }
    R  = (u.du.sc(r1) + u.du2.sc(r2)).addc(r0);
    Rp = (u.du.sc(r2.scale_i(2)) + u.du2.sc(r3.scale_i(3))).addc(r1);
}
static Z2 mk_z2(const J2 &jx, const J2 &jy, int M) {
    Z2 z; Iv x0 = jx.c00, y0 = jy.c00;
    z.zr[0] = Iv::from_i(1); z.zi[0] = Iv::from_i(0);
    for (int m = 0; m < M; ++m) { z.zr[m+1] = z.zr[m]*x0 - z.zi[m]*y0; z.zi[m+1] = z.zr[m]*y0 + z.zi[m]*x0; }
    z.dx = jx; z.dx.c00 = Iv::from_i(0); z.dy = jy; z.dy.c00 = Iv::from_i(0);
    z.d2r = z.dx*z.dx - z.dy*z.dy; z.d2i = (z.dx*z.dy).sci(2);
    return z;
}
static void zpow2(const Z2 &z, int m, J2 &re, J2 &im) {
    if (m == 0) { re = J2::C(Iv::from_i(1)); im = J2::C(Iv::from_i(0)); return; }
    re = J2::C(z.zr[m]) + z.dx.sc(z.zr[m-1].scale_i(m)) - z.dy.sc(z.zi[m-1].scale_i(m));
    im = J2::C(z.zi[m]) + z.dx.sc(z.zi[m-1].scale_i(m)) + z.dy.sc(z.zr[m-1].scale_i(m));
    if (m >= 2) {
        int64_t b2 = int64_t(m)*(m-1)/2;
        re = re + z.d2r.sc(z.zr[m-2].scale_i(b2)) - z.d2i.sc(z.zi[m-2].scale_i(b2));
        im = im + z.d2r.sc(z.zi[m-2].scale_i(b2)) + z.d2i.sc(z.zr[m-2].scale_i(b2));
    }
}

static void eval_eig_j2(const std::vector<Mode> &ms, int d, const U2 &up, int N,
                        const J2 &xj, const J2 &yj, const Z2 &zp, J2 *p, J2 *dr, J2 *di) {
    Iv z0 = Iv::from_i(0);
    for (int k = 0; k < d; ++k) p[k] = dr[k] = di[k] = J2::C(z0);
    for (const auto &md : ms) {
        J2 R, Rp, zmr, zmi, zzr, zzi;
        rad2(md.a, up, N, R, Rp);
        zpow2(zp, md.m, zmr, zmi);
        zpow2(zp, md.m + 1, zzr, zzi);
        J2 czr = xj*zmr + yj*zmi, czi = xj*zmi - yj*zmr;
        J2 dzfr = Rp*czr, dzfi = Rp*czi;
        if (md.m >= 1) {
            J2 m1r, m1i; zpow2(zp, md.m - 1, m1r, m1i);
            dzfr = dzfr + (R*m1r).sci(md.m);
            dzfi = dzfi + (R*m1i).sci(md.m);
        }
        J2 dzbr = Rp*zzr, dzbi = Rp*zzi;
        p[md.pos]  = p[md.pos]  + (R*zmr).sc(md.c);
        dr[md.pos] = dr[md.pos] + (dzfr + dzbr).divi(2).sc(md.c);
        di[md.pos] = di[md.pos] + (dzfi - dzbi).divi(2).sc(md.c);
        if (md.kind == 1) {
            Iv sc = md.sgn == 1 ? md.c : -md.c;
            p[md.pos+1]  = p[md.pos+1]  + (R*zmi).sc(sc);
            dr[md.pos+1] = dr[md.pos+1] + (dzfi + dzbi).divi(2).sc(sc);
            di[md.pos+1] = di[md.pos+1] + (dzbr - dzfr).divi(2).sc(sc);
        }
    }
}

static void eval_quad_sv(const J2 &sj, const J2 &vj, const Data &D, const Geom &G,
                         J2 out[18], J2 &q4r2, J2 &q5r2, J2 &fphi) {
    Iv one = Iv::from_i(1), z0 = Iv::from_i(0);
    J2 ms = sj.sc(G.t_pi5);
    J2 q2 = (ms * ms).addc(one);
    Iv rm2 = G.rm.sqr();
    J2 xmax = (-((-q2.sc(rm2)).addc(one)).sqrt()).addc(one) / q2.sc(G.rm);
    J2 xj = vj * xmax, yj = ms * xj;
    J2 jac_xy = (vj * xmax * xmax).sc(G.t_pi5.scale_i(240));
    J2 t2 = xj*xj + yj*yj, omr2 = (-t2).addc(one), omr2sq = omr2*omr2;
    J2 rho = omr2sq.inv().sci(4), irho = omr2sq.divi(4), jac_dA = jac_xy * rho;

    U2 up = mk_u2(t2);
    Z2 zp = mk_z2(xj, yj, (D.M_ang > D.N_Q ? D.M_ang : D.N_Q) + 1);

    J2 p6[6], d6r[6], d6i[6], p5[5], d5r[5], d5i[5], p5p[5], d5pr[5], d5pi[5];
    eval_eig_j2(D.eig[0], 6, up, D.N_rad, xj, yj, zp, p6, d6r, d6i);
    eval_eig_j2(D.eig[1], 5, up, D.N_rad, xj, yj, zp, p5, d5r, d5i);
    eval_eig_j2(D.eig[2], 5, up, D.N_rad, xj, yj, zp, p5p, d5pr, d5pi);

    J2 q4r[4], q4i[4], q5r[5], q5i[5];
    for (int a=0;a<4;++a) q4r[a]=q4i[a]=J2::C(z0);
    for (int a=0;a<5;++a) q5r[a]=q5i[a]=J2::C(z0);
    for (const auto &qm : D.Q[0]) {
        J2 re, im; zpow2(zp, qm.n, re, im);
        q4r[qm.pos] = q4r[qm.pos] + re.sc(qm.c); q4i[qm.pos] = q4i[qm.pos] + im.sc(qm.c);
        Iv sc = qm.sgn==1 ? qm.c : -qm.c;
        q4r[qm.pos+1] = q4r[qm.pos+1] - im.sc(sc); q4i[qm.pos+1] = q4i[qm.pos+1] + re.sc(sc);
    }
    for (const auto &qm : D.Q[1]) {
        J2 re, im; zpow2(zp, qm.n, re, im);
        q5r[qm.pos] = q5r[qm.pos] + re.sc(qm.c); q5i[qm.pos] = q5i[qm.pos] + im.sc(qm.c);
        if (qm.kind == 1) {
            Iv sc = qm.sgn==1 ? qm.c : -qm.c;
            q5r[qm.pos+1] = q5r[qm.pos+1] - im.sc(sc); q5i[qm.pos+1] = q5i[qm.pos+1] + re.sc(sc);
        }
    }
    J2 m4pr[4], m4pi[4], m4mr[4], m4mi[4], m5pr[5], m5pi[5], m5mr[5], m5mi[5];
    for (int a=0;a<4;++a) { m4pr[a]=q4r[a]*irho; m4pi[a]=-(q4i[a]*irho); m4mr[a]=m4pi[a]; m4mi[a]=-m4pr[a]; }
    for (int a=0;a<5;++a) { m5pr[a]=q5r[a]*irho; m5pi[a]=-(q5i[a]*irho); m5mr[a]=m5pi[a]; m5mi[a]=-m5pr[a]; }

    J2 phi2 = J2::C(z0), dz6_2 = J2::C(z0), u5_2 = J2::C(z0), dz5_2 = J2::C(z0), u5p_2 = J2::C(z0), dz5p_2 = J2::C(z0);
    for (int k=0;k<6;++k) { phi2 = phi2 + p6[k]*p6[k]; dz6_2 = dz6_2 + d6r[k]*d6r[k] + d6i[k]*d6i[k]; }
    for (int k=0;k<5;++k) {
        u5_2 = u5_2 + p5[k]*p5[k]; dz5_2 = dz5_2 + d5r[k]*d5r[k] + d5i[k]*d5i[k];
        u5p_2 = u5p_2 + p5p[k]*p5p[k]; dz5p_2 = dz5p_2 + d5pr[k]*d5pr[k] + d5pi[k]*d5pi[k];
    }
    J2 q4s = J2::C(z0), q5s = J2::C(z0);
    for (int a=0;a<4;++a) q4s = q4s + q4r[a]*q4r[a] + q4i[a]*q4i[a];
    for (int a=0;a<5;++a) q5s = q5s + q5r[a]*q5r[a] + q5i[a]*q5i[a];
    q4r2 = q4s * irho * irho; q5r2 = q5s * irho * irho; fphi = phi2;

    J2 tc[7];
    for (int tid = 0; tid < 7; ++tid) {
        const J2 *mr = tid==0 ? m4pr : (tid<=2 ? m5pr : (tid<=4 ? m4mr : m5mr));
        const J2 *mi = tid==0 ? m4pi : (tid<=2 ? m5pi : (tid<=4 ? m4mi : m5mi));
        const J2 *cr = tid<=2 ? d6r : ((tid==3||tid==5) ? d5r : d5pr);
        const J2 *ci = tid<=2 ? d6i : ((tid==3||tid==5) ? d5i : d5pi);
        J2 acc = J2::C(z0);
        for (const auto &tt : D.T[tid]) {
            J2 p12r = mr[tt.a]*d6r[tt.i] - mi[tt.a]*d6i[tt.i];
            J2 p12i = mr[tt.a]*d6i[tt.i] + mi[tt.a]*d6r[tt.i];
            acc = acc + (p12r*cr[tt.j] - p12i*ci[tt.j]).sc(tt.w);
        }
        tc[tid] = acc.sci(-8);
    }
    J2 g6e = dz6_2.sci(4);
    out[0] = phi2*jac_dA; out[1] = g6e*jac_xy; out[2] = u5_2*jac_dA; out[3] = dz5_2.sci(4)*jac_xy;
    out[4] = u5p_2*jac_dA; out[5] = dz5p_2.sci(4)*jac_xy; out[6] = (q4s*irho)*jac_xy; out[7] = (q5s*irho)*jac_xy;
    out[8] = tc[0]*jac_xy; out[9] = tc[1]*jac_xy; out[10] = tc[2]*jac_xy;
    out[11] = (q4r2*g6e)*jac_xy; out[12] = (q5r2*g6e)*jac_xy;
    out[13] = tc[3]*jac_xy; out[14] = tc[4]*jac_xy; out[15] = tc[5]*jac_xy; out[16] = tc[6]*jac_xy;
    out[17] = jac_dA; // Direct Area(X_4) = 12*pi check!
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    int N_pou = (argc >= 3) ? std::atoi(argv[2]) : 96;
    int N_ex  = (argc >= 4) ? std::atoi(argv[3]) : 240;
    int N_ey  = (argc >= 5) ? std::atoi(argv[4]) : 270;
    int N_q   = (argc >= 6) ? std::atoi(argv[5]) : 40;
    int nthr  = (argc >= 7) ? std::atoi(argv[6]) : 8;

    Geom G; init_geom(G);
    Data D; load_data(argv[1], D);
    Iv one = Iv::from_i(1), rm2 = G.rm.sqr(), rd2 = G.rd.sqr();

    // PHASE A (PoU):
    Iv mx[5], my[5], dx_c[5], dy_c[5];
    for (int k = 0; k < 5; ++k) {
        mx[k] = G.rm * G.cs[k]; my[k] = G.rm * G.sn[k];
        Iv ck = G.c_pi5*G.cs[k] - G.s_pi5*G.sn[k], sk = G.s_pi5*G.cs[k] + G.c_pi5*G.sn[k];
        dx_c[k] = G.rd * ck; dy_c[k] = G.rd * sk;
    }
    i128 max_t0 = 0, min_to = 10 * SC, mg[3] = {0,0,0}, ml[3] = {0,0,0};
    for (int i = 0; i < N_pou; ++i) {
        Iv sb = Iv::raw(Iv::from_rat(i, N_pou).lo, Iv::from_rat(i+1, N_pou).hi);
        Iv ms = G.t_pi5 * sb, q2 = one + ms.sqr();
        Iv xm = (one - (one - rm2*q2).sqrt()) / (G.rm * q2);
        for (int j = 0; j < N_pou; ++j) {
            Iv vb = Iv::raw(Iv::from_rat(j, N_pou).lo, Iv::from_rat(j+1, N_pou).hi);
            Iv xb = vb * xm, yb = ms * xb, t2 = xb.sqr() + yb.sqr();
            if (t2.hi > max_t0) max_t0 = t2.hi;
            Iv ox[7] = {mx[2],mx[3],mx[4],dx_c[1],dx_c[2],dx_c[3],dx_c[4]};
            Iv oy[7] = {my[2],my[3],my[4],dy_c[1],dy_c[2],dy_c[3],dy_c[4]};
            for (int k = 0; k < 7; ++k) {
                Iv dx = xb - ox[k], dy = yb - oy[k];
                Iv dr = one - ox[k]*xb - oy[k]*yb, di = oy[k]*xb - ox[k]*yb;
                Iv tk = (dx.sqr() + dy.sqr()) / (dr.sqr() + di.sqr());
                if (tk.lo < min_to) min_to = tk.lo;
            }
            J2 jx = J2::X(xb), jy = J2::Y(yb);
            J2 t1 = tau_pt(jx, jy, mx[0], my[0]), t2j = tau_pt(jx, jy, mx[1], my[1]), t3 = tau_pt(jx, jy, dx_c[0], dy_c[0]);
            if (t1.c00.lo >= D.tau_out.hi && t2j.c00.lo >= D.tau_out.hi && t3.c00.lo >= D.tau_out.hi) continue;
            J2 p1 = psi_j2(t1, D.tau_in, D.tau_out), p2 = psi_j2(t2j, D.tau_in, D.tau_out), p3 = psi_j2(t3, D.tau_in, D.tau_out);
            J2 invd = (p1 + p2 + p3).addc(one).inv();
            J2 ch[3] = {p1*invd, p2*invd, p3*invd};
            Iv omr2 = one - t2, s1 = omr2.div_i(2), s2 = omr2.sqr().div_i(4);
            for (int c = 0; c < 3; ++c) {
                Iv gc = s1 * (ch[c].c10.absmax_iv().sqr() + ch[c].c01.absmax_iv().sqr()).sqrt();
                Iv lc = s2 * (ch[c].c20 + ch[c].c02).scale_i(2).absmax_iv();
                if (gc.hi > mg[c]) mg[c] = gc.hi;
                if (lc.hi > ml[c]) ml[c] = lc.hi;
            }
        }
    }

    // PHASE B (Edge + Diag Jet3 overlaps, parallelized over rows):
    i128 dD_sq[3] = {0,0,0}, dgD_sq[3] = {0,0,0}, dmu_sq[2] = {0,0};
    int boxes_cnt[2] = {0, 0};
    Iv rt = D.tau_out.sqrt();
    for (int mode = 0; mode < 2; ++mode) {
        Iv rpar = mode == 0 ? G.rm : G.rd;
        Iv ompsq = (one - (mode == 0 ? rm2 : rd2)).sqr();
        int nx = mode == 0 ? N_ex : (N_ex / 2 + 20);
        int ny = mode == 0 ? N_ey : ((N_ey * 3) / 4 + 8);
        int max_m = D.M_ang > D.N_Q ? D.M_ang : D.N_Q;
        Iv xl_ex = (rpar - rt) / (one - rpar * rt);
        Iv xmin = Iv::raw(xl_ex.lo, xl_ex.lo), xmax = Iv::raw(rt.hi, rt.hi);
        Iv ymax_t = (D.tau_out - xmin.sqr()).sqrt();
        Iv ymax = Iv::raw(ymax_t.hi, ymax_t.hi);
        Iv dx = (xmax - xmin).div_i(nx), dy = ymax.div_i(ny);

        struct ResB { i128 dD[3]={0,0,0}, dgD[3]={0,0,0}, dmu[2]={0,0}; int cnt=0; };
        std::vector<ResB> rvec(nthr);
        std::vector<std::thread> ths;
        for (int t = 0; t < nthr; ++t) {
            ths.emplace_back([&, t]() {
                auto &R = rvec[t];
                for (int i = t; i < nx; i += nthr) {
                    Iv xl = xmin + dx.scale_i(i), xh = xmin + dx.scale_i(i + 1);
                    Iv xb = Iv::raw(xl.lo, xh.hi);
                    i128 xm_v = xl.lo + ((xh.hi - xl.lo) >> 1);
                    Iv x0 = Iv::raw(xm_v, xm_v), hxb = Iv::raw(xh.hi - xm_v, xh.hi - xm_v);
                    for (int j = 0; j < ny; ++j) {
                        Iv yl = dy.scale_i(j), yh = dy.scale_i(j + 1);
                        Iv yb = Iv::raw(yl.lo, yh.hi);
                        i128 ym_v = yl.lo + ((yh.hi - yl.lo) >> 1);
                        Iv y0 = Iv::raw(ym_v, ym_v), hyb = Iv::raw(yh.hi - ym_v, yh.hi - ym_v);
                        Iv t0b = xb.sqr() + yb.sqr();
                        if (t0b.lo > D.tau_out.hi) continue;
                        Iv d1x = xb - rpar, d1r = one - rpar*xb, d1i = -(rpar*yb);
                        Iv t1b = (d1x.sqr() + yb.sqr()) / (d1r.sqr() + d1i.sqr());
                        if (t1b.lo > D.tau_out.hi) continue;
                        ++R.cnt;

                        J3 ju0 = J3::X(x0), jv0 = J3::Y(y0), jub = J3::X(xb), jvb = J3::Y(yb);
                        J3 jx0, jy0, rx0, ry0, jxb, jyb, rxb, ryb;
                        auto do_map = [&](const J3 &u, const J3 &v, J3 &zx, J3 &zy, J3 &gx, J3 &gy) {
                            if (mode == 0) {
                                zx = u; zy = v;
                                J3 om = (-u.sc(G.rm)).addc(one), rv = v.sc(G.rm);
                                J3 invd = (om*om + rv*rv).inv();
                                gx = (((-u).addc(G.rm))*om + rv*v) * invd;
                                gy = v.sc(one - rm2) * invd;
                            } else {
                                zx = u.sc(G.c_pi5) - v.sc(G.s_pi5);
                                zy = u.sc(G.s_pi5) + v.sc(G.c_pi5);
                                J3 om = (-u.sc(G.rd)).addc(one), rv = v.sc(G.rd);
                                J3 invd = (om*om + rv*rv).inv();
                                J3 wr = (((-u).addc(G.rd))*om + rv*v) * invd;
                                J3 wi = -(v.sc(one - rd2)) * invd;
                                gx = wr.sc(G.c_pi5) - wi.sc(G.s_pi5);
                                gy = wr.sc(G.s_pi5) + wi.sc(G.c_pi5);
                            }
                        };
                        do_map(ju0, jv0, jx0, jy0, rx0, ry0);
                        do_map(jub, jvb, jxb, jyb, rxb, ryb);

                        U3 up0 = mk_u3(jx0*jx0+jy0*jy0), upr0 = mk_u3(rx0*rx0+ry0*ry0);
                        U3 upb = mk_u3(jxb*jxb+jyb*jyb), uprb = mk_u3(rxb*rxb+ryb*ryb);
                        Z3 zp0 = mk_z3(jx0,jy0,max_m), zpr0 = mk_z3(rx0,ry0,max_m);
                        Z3 zpb = mk_z3(jxb,jyb,max_m), zprb = mk_z3(rxb,ryb,max_m);
                        Iv gfac = Iv::raw((one - t0b).hi, (one - t0b).hi).div_i(2).sqr();
                        Iv rlo = Iv::from_i(4) / (one - Iv::raw(t0b.lo, t0b.lo)).sqr();

                        for (int rid = 0; rid < 3; ++rid) {
                            int d = rid == 0 ? 6 : 5;
                            auto eval_e = [&](const U3 &u, const Z3 &z, J3 *out) {
                                for (int k=0;k<d;++k) out[k]=J3::C(Iv::from_i(0));
                                for (const auto &md : D.eig[rid]) {
                                    J3 rad = rad3(md.a, u, D.N_rad), re, im; zpow3(z, md.m, re, im);
                                    out[md.pos] = out[md.pos] + (rad*re).sc(md.c);
                                    if (md.kind == 1) out[md.pos+1] = out[md.pos+1] + (rad*im).sc(md.sgn==1 ? md.c : -md.c);
                                }
                            };
                            J3 p0[6], pr0[6], pb[6], prb[6];
                            eval_e(up0,zp0,p0); eval_e(upr0,zpr0,pr0); eval_e(upb,zpb,pb); eval_e(uprb,zprb,prb);
                            Iv vsq = Iv::from_i(0), gsq = Iv::from_i(0);
                            for (int r = 0; r < d; ++r) {
                                J3 dm = -p0[r], db = -pb[r];
                                for (int c = 0; c < d; ++c) {
                                    Iv M = rid==0 ? (mode==0 ? G.R3_6m[r][c] : G.Gd_6m[r][c])
                                         : rid==1 ? (mode==0 ? G.R3_5p[r][c] : G.Gd_5p[r][c])
                                                  : (mode==0 ? G.R3_5pp[r][c] : G.Gd_5pp[r][c]);
                                    dm = dm + pr0[c].sc(M); db = db + prb[c].sc(M);
                                }
                                Iv v, fx, fy; encl3(dm, db, hxb, hyb, v, fx, fy);
                                vsq = vsq + v.absmax_iv().sqr();
                                gsq = gsq + gfac * (fx.absmax_iv().sqr() + fy.absmax_iv().sqr());
                            }
                            if (vsq.hi > R.dD[rid]) R.dD[rid] = vsq.hi;
                            if (gsq.hi > R.dgD[rid]) R.dgD[rid] = gsq.hi;
                        }

                        auto jac4 = [&](const J3 &u, const J3 &v, J3 &jr, J3 &ji) {
                            J3 ar = (-u.sc(rpar)).addc(one), ai = -v.sc(rpar);
                            J3 b2r = ar*ar - ai*ai, b2i = (ar*ai).sc(Iv::from_i(2));
                            J3 b4r = b2r*b2r - b2i*b2i, b4i = (b2r*b2i).sc(Iv::from_i(2));
                            J3 ib = (b4r*b4r + b4i*b4i).inv().sc(ompsq);
                            jr = b4r * ib; ji = -(b4i * ib);
                        };
                        J3 jr0, ji0, jrb, jib; jac4(ju0, jv0, jr0, ji0); jac4(jub, jvb, jrb, jib);
                        for (int qid = 0; qid < 2; ++qid) {
                            int d = qid == 0 ? 4 : 5;
                            auto eval_q = [&](const Z3 &z, J3 *qr, J3 *qi) {
                                for (int a=0;a<d;++a) qr[a]=qi[a]=J3::C(Iv::from_i(0));
                                for (const auto &qm : D.Q[qid]) {
                                    J3 re, im; zpow3(z, qm.n, re, im);
                                    qr[qm.pos] = qr[qm.pos] + re.sc(qm.c); qi[qm.pos] = qi[qm.pos] + im.sc(qm.c);
                                    if (qm.kind == 1) {
                                        Iv sc = qm.sgn==1 ? qm.c : -qm.c;
                                        qr[qm.pos+1] = qr[qm.pos+1] - im.sc(sc); qi[qm.pos+1] = qi[qm.pos+1] + re.sc(sc);
                                    }
                                }
                            };
                            J3 q0r[5],q0i[5],qrr0[5],qri0[5],qbr[5],qbi[5],qrrb[5],qrib[5];
                            eval_q(zp0,q0r,q0i); eval_q(zpr0,qrr0,qri0); eval_q(zpb,qbr,qbi); eval_q(zprb,qrrb,qrib);
                            Iv ssq = Iv::from_i(0);
                            for (int r = 0; r < d; ++r) {
                                J3 pmr, pmi, pbr, pbi;
                                if (mode == 0) {
                                    pmr = qrr0[r]*jr0 + qri0[r]*ji0; pmi = qrr0[r]*ji0 - qri0[r]*jr0;
                                    pbr = qrrb[r]*jrb + qrib[r]*jib; pbi = qrrb[r]*jib - qrib[r]*jrb;
                                } else {
                                    pmr = qrr0[r]*jr0 - qri0[r]*ji0; pmi = qrr0[r]*ji0 + qri0[r]*jr0;
                                    pbr = qrrb[r]*jrb - qrib[r]*jib; pbi = qrrb[r]*jib + qrib[r]*jrb;
                                }
                                for (int c = 0; c < d; ++c) {
                                    Iv M = qid==0 ? (mode==0 ? G.R3_4p[r][c] : G.Gd_4p[r][c])
                                                  : (mode==0 ? G.R3_5p[r][c] : G.Gd_5p[r][c]);
                                    pmr = pmr - q0r[c].sc(M); pmi = pmi - q0i[c].sc(M);
                                    pbr = pbr - qbr[c].sc(M); pbi = pbi - qbi[c].sc(M);
                                }
                                Iv vr, vi, t1, t2;
                                encl3(pmr, pbr, hxb, hyb, vr, t1, t2);
                                encl3(pmi, pbi, hxb, hyb, vi, t1, t2);
                                ssq = ssq + vr.absmax_iv().sqr() + vi.absmax_iv().sqr();
                            }
                            Iv msq = ssq / rlo.sqr();
                            if (msq.hi > R.dmu[qid]) R.dmu[qid] = msq.hi;
                        }
                    }
                }
            });
        }
        for (auto &th : ths) th.join();
        for (const auto &R : rvec) {
            boxes_cnt[mode] += R.cnt;
            for (int r=0;r<3;++r) { if (R.dD[r]>dD_sq[r]) dD_sq[r]=R.dD[r]; if (R.dgD[r]>dgD_sq[r]) dgD_sq[r]=R.dgD[r]; }
            for (int q=0;q<2;++q) if (R.dmu[q]>dmu_sq[q]) dmu_sq[q]=R.dmu[q];
        }
    }

    // PHASE C (Quadrature + Ranges, parallelized):
    Iv hs = Iv::from_rat(1, 2*N_q), hv = hs, abox = (hs*hv).scale_i(4);
    Iv es = hs.sqr().div_i(3), ev = hv.sqr().div_i(3);
    Iv euh = (hs*hv).div_i(4), eu = Iv::raw(-euh.hi, euh.hi);  // mixed remainder |c11| hs hv / 4 per unit area
    Iv Uq = Iv::raw(-hs.hi, hs.hi), Vq = Iv::raw(-hv.hi, hv.hi);
    Iv Uq2 = Iv::raw(0, hs.sqr().hi), Vq2 = Iv::raw(0, hv.sqr().hi), UVq = Iv::raw(-(hs*hv).hi, (hs*hv).hi);

    struct ResC { Iv tot[18]; i128 q4=0, q5=0, flo=100*SC, fhi=0; };
    std::vector<ResC> cvec(nthr);
    for (auto &R : cvec) for (int k=0;k<18;++k) R.tot[k] = Iv::from_i(0);
    std::vector<std::thread> thc;
    for (int t = 0; t < nthr; ++t) {
        thc.emplace_back([&, t]() {
            auto &R = cvec[t];
            for (int i = t; i < N_q; i += nthr) {
                Iv s0 = Iv::from_rat(2*i+1, 2*N_q), sb = Iv::raw(Iv::from_rat(i, N_q).lo, Iv::from_rat(i+1, N_q).hi);
                for (int j = 0; j < N_q; ++j) {
                    Iv v0 = Iv::from_rat(2*j+1, 2*N_q), vb = Iv::raw(Iv::from_rat(j, N_q).lo, Iv::from_rat(j+1, N_q).hi);
                    J2 im[18], ib[18], q4m, q4b, q5m, q5b, fm, fb;
                    eval_quad_sv(J2::X(s0), J2::Y(v0), D, G, im, q4m, q5m, fm);
                    eval_quad_sv(J2::X(sb), J2::Y(vb), D, G, ib, q4b, q5b, fb);
                    for (int k = 0; k < 18; ++k) R.tot[k] = R.tot[k] + abox * (im[k].c00 + es*ib[k].c20 + ev*ib[k].c02 + eu*ib[k].c11);
                    Iv e4 = q4m.c00 + q4m.c10*Uq + q4m.c01*Vq + q4b.c20*Uq2 + q4b.c11*UVq + q4b.c02*Vq2;
                    Iv e5 = q5m.c00 + q5m.c10*Uq + q5m.c01*Vq + q5b.c20*Uq2 + q5b.c11*UVq + q5b.c02*Vq2;
                    Iv ef = fm.c00  + fm.c10*Uq  + fm.c01*Vq  + fb.c20*Uq2  + fb.c11*UVq  + fb.c02*Vq2;
                    if (e4.hi > R.q4) R.q4 = e4.hi;
                    if (e5.hi > R.q5) R.q5 = e5.hi;
                    if (ef.lo < R.flo) R.flo = ef.lo;
                    if (ef.hi > R.fhi) R.fhi = ef.hi;
                }
            }
        });
    }
    for (auto &th : thc) th.join();
    Iv tot[18]; for (int k=0;k<18;++k) tot[k] = Iv::from_i(0);
    i128 q4h=0, q5h=0, flo=100*SC, fhi=0;
    for (const auto &R : cvec) {
        for (int k=0;k<18;++k) tot[k] = tot[k] + R.tot[k];
        if (R.q4 > q4h) q4h = R.q4; if (R.q5 > q5h) q5h = R.q5;
        if (R.flo < flo) flo = R.flo; if (R.fhi > fhi) fhi = R.fhi;
    }

    auto pj = [](const char *k, Iv a, bool comma) {
        std::printf("  \"%s\": [\"", k); print_i128(a.lo); std::printf("\", \""); print_i128(a.hi);
        std::printf("\"]%s\n", comma ? "," : "");
    };
    std::printf("{\n  \"shift\": %d,\n  \"ov_edge_boxes\": %d,\n  \"ov_diag_boxes\": %d,\n", SH, boxes_cnt[0], boxes_cnt[1]);
    pj("phi", G.phi, true);
    pj("max_tau0", Iv::raw(0, max_t0), true);
    pj("min_tau_other", Iv::raw(min_to, 10*SC), true);
    pj("grad_chi_sum", Iv::raw(0, mg[0]+mg[1]+mg[2]), true);
    pj("lap_chi_sum", Iv::raw(0, ml[0]+ml[1]+ml[2]), true);
    pj("dD1", Iv::raw(0, dD_sq[0]).sqrt(), true); pj("dgD1", Iv::raw(0, dgD_sq[0]).sqrt(), true);
    pj("dD2", Iv::raw(0, dD_sq[1]).sqrt(), true); pj("dgD2", Iv::raw(0, dgD_sq[1]).sqrt(), true);
    pj("dD3", Iv::raw(0, dD_sq[2]).sqrt(), true); pj("dgD3", Iv::raw(0, dgD_sq[2]).sqrt(), true);
    pj("dmu4_ov", Iv::raw(0, dmu_sq[0]).sqrt(), true); pj("dmu5_ov", Iv::raw(0, dmu_sq[1]).sqrt(), true);
    for (int k = 0; k < 18; ++k) {
        char nm[16]; std::snprintf(nm, sizeof(nm), "tot_%d", k);
        pj(nm, tot[k], true);
    }
    pj("Q4_rho2_max", Iv::raw(0, q4h), true);
    pj("Q5_rho2_max", Iv::raw(0, q5h), true);
    pj("Fphi_raw_range", Iv::raw(flo, fhi), false);
    std::printf("}\n");
    return 0;
}
