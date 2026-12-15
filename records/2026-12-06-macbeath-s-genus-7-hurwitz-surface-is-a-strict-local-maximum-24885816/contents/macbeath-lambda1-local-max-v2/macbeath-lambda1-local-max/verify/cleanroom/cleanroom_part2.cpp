// cleanroom_macbeath_v2_part2.cpp — independently written integer-only C++17 fixed-point interval certifier
// DISTINCT fixed-point scale SHIFT = 52 (vs author's 56), multi-threaded (8 threads),
// DISTINCT grids (N_pou=64, N_ov=180x210, N_quad=28x28), DIRECT Area(X_7) = 24*pi enclosure,
// ZERO floating-point types or math library calls.
//
// Compile: clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread cleanroom_macbeath_v2_part2.cpp -o cleanroom_macbeath_v2_part2

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

using i128 = __int128;
using u128 = unsigned __int128;

constexpr int SHIFT = 52;
constexpr i128 SCALE = (i128)1 << SHIFT;
constexpr i128 LIMIT = (i128)1 << 116;

[[noreturn]] void fail(const char *msg) {
    std::fprintf(stderr, "CLEANROOM_V2 FATAL: %s\n", msg);
    std::exit(77);
}

inline i128 abs128(i128 x) { return x < 0 ? -x : x; }

inline void u128_mul256(u128 a, u128 b, u128 &hi, u128 &lo) {
    uint64_t a0 = static_cast<uint64_t>(a), a1 = static_cast<uint64_t>(a >> 64);
    uint64_t b0 = static_cast<uint64_t>(b), b1 = static_cast<uint64_t>(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    lo = ((u128)(uint64_t)p00) | (mid << 64);
    hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

inline void u256_div128(u128 nh, u128 nl, u128 d, u128 &q, u128 &r) {
    if (d == 0) fail("div0");
    if (nh >= d) fail("div_ovf");
    u128 rem = nh, quo = 0;
    for (int bit = 127; bit >= 0; --bit) {
        int carry = static_cast<int>(rem >> 127);
        rem = (rem << 1) | ((nl >> bit) & 1);
        quo <<= 1;
        if (carry || rem >= d) { rem -= d; quo |= 1; }
    }
    q = quo; r = rem;
}

struct I {
    i128 lo, hi;
    I() : lo(0), hi(0) {}
    I(i128 l, i128 h) : lo(l), hi(h) {
        if (lo > hi) fail("inverted_interval");
        if (lo > LIMIT || lo < -LIMIT || hi > LIMIT || hi < -LIMIT) fail("range_ovf");
    }
    static I from_int(int64_t n) { i128 v = (i128)n << SHIFT; return I(v, v); }
    static I from_rat(int64_t p, int64_t q);
    i128 mag() const { i128 a = abs128(lo), b = abs128(hi); return a > b ? a : b; }
    I abs_max() const { i128 m = mag(); return I(m, m); }
};

inline void mul_bd(i128 a, i128 b, i128 &fl, i128 &cl) {
    if (a == 0 || b == 0) { fl = cl = 0; return; }
    bool neg = (a < 0) != (b < 0);
    u128 ua = (u128)abs128(a), ub = (u128)abs128(b), hi, lo;
    u128_mul256(ua, ub, hi, lo);
    if (hi >= ((u128)1 << (SHIFT - 4))) fail("mul_ovf");
    u128 q = (hi << (128 - SHIFT)) | (lo >> SHIFT);
    u128 rem = lo & (((u128)1 << SHIFT) - 1);
    if (!neg) { fl = (i128)q; cl = (i128)(q + (rem ? 1 : 0)); }
    else      { cl = -(i128)q; fl = -(i128)(q + (rem ? 1 : 0)); }
}

inline void div_bd(i128 a, i128 b, i128 &fl, i128 &cl) {
    if (b == 0) fail("div0");
    if (a == 0) { fl = cl = 0; return; }
    bool neg = (a < 0) != (b < 0);
    u128 ua = (u128)abs128(a), ub = (u128)abs128(b), q, rem;
    u256_div128(ua >> (128 - SHIFT), ua << SHIFT, ub, q, rem);
    if (q > (u128)LIMIT) fail("div_q_ovf");
    if (!neg) { fl = (i128)q; cl = (i128)(q + (rem ? 1 : 0)); }
    else      { cl = -(i128)q; fl = -(i128)(q + (rem ? 1 : 0)); }
}

inline I I::from_rat(int64_t p, int64_t q) {
    i128 fl, cl; div_bd((i128)p, (i128)q, fl, cl); return I(fl, cl);
}

inline I operator+(I a, I b) { return I(a.lo + b.lo, a.hi + b.hi); }
inline I operator-(I a, I b) { return I(a.lo - b.hi, a.hi - b.lo); }
inline I operator-(I a) { return I(-a.hi, -a.lo); }
inline I hull(I a, I b) { return I(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi); }

inline I operator*(I a, I b) {
    i128 fl[4], cl[4];
    mul_bd(a.lo, b.lo, fl[0], cl[0]); mul_bd(a.lo, b.hi, fl[1], cl[1]);
    mul_bd(a.hi, b.lo, fl[2], cl[2]); mul_bd(a.hi, b.hi, fl[3], cl[3]);
    i128 l = fl[0], h = cl[0];
    for (int k = 1; k < 4; ++k) { if (fl[k] < l) l = fl[k]; if (cl[k] > h) h = cl[k]; }
    return I(l, h);
}
inline I mul_i(I a, int64_t n) { return n >= 0 ? I(a.lo * n, a.hi * n) : I(a.hi * n, a.lo * n); }
inline I div_i(I a, int64_t n) {
    if (n == 0) fail("div_i0");
    if (n < 0) { a = -a; n = -n; }
    i128 l = a.lo >= 0 ? (a.lo / n) : -(((-a.lo) + n - 1) / n);
    i128 h = a.hi >= 0 ? ((a.hi + n - 1) / n) : -((-a.hi) / n);
    return I(l, h);
}
inline I sqr(I a) {
    if (a.lo <= 0 && a.hi >= 0) { i128 m = a.mag(), fl, cl; mul_bd(m, m, fl, cl); return I(0, cl); }
    return a * a;
}
inline I operator/(I a, I b) {
    if (b.lo <= 0 && b.hi >= 0) fail("div_straddle_0");
    i128 fl[4], cl[4];
    div_bd(a.lo, b.lo, fl[0], cl[0]); div_bd(a.lo, b.hi, fl[1], cl[1]);
    div_bd(a.hi, b.lo, fl[2], cl[2]); div_bd(a.hi, b.hi, fl[3], cl[3]);
    i128 l = fl[0], h = cl[0];
    for (int k = 1; k < 4; ++k) { if (fl[k] < l) l = fl[k]; if (cl[k] > h) h = cl[k]; }
    return I(l, h);
}
inline I inv(I b) { return I::from_int(1) / b; }

inline i128 isqrt_s(i128 x, bool up) {
    if (x < 0) fail("sqrt_neg");
    if (x == 0) return 0;
    u128 ux = (u128)x, nh = ux >> (128 - SHIFT), nl = ux << SHIFT;
    u128 lo = 0, hi = (u128)1 << 88;
    while (lo < hi) {
        u128 mid = lo + ((hi - lo + 1) >> 1), sh, sl;
        u128_mul256(mid, mid, sh, sl);
        if (sh < nh || (sh == nh && sl <= nl)) lo = mid; else hi = mid - 1;
    }
    u128 sh, sl; u128_mul256(lo, lo, sh, sl);
    bool exact = (sh == nh && sl == nl);
    return (up && !exact) ? (i128)(lo + 1) : (i128)lo;
}
inline I isqrt(I a) {
    if (a.lo < 0) fail("isqrt_neg");
    return I(isqrt_s(a.lo, false), isqrt_s(a.hi, true));
}

i128 parse_i128_s(const std::string &s) {
    size_t i = 0; bool neg = false;
    if (s[i] == '-') { neg = true; ++i; } else if (s[i] == '+') ++i;
    u128 acc = 0;
    for (; i < s.size(); ++i) {
        if (s[i] < '0' || s[i] > '9') fail("bad_i128");
        acc = acc * 10 + (u128)(s[i] - '0');
    }
    return neg ? -(i128)acc : (i128)acc;
}

std::string i128_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    u128 u = (u128)(neg ? -x : x);
    std::string s;
    while (u > 0) { s.push_back(static_cast<char>('0' + (int)(u % 10))); u /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

// Jet2 and Jet3
struct J2 {
    I c00, c10, c01, c20, c11, c02;
    static J2 cst(I c) { return {c, {}, {}, {}, {}, {}}; }
    static J2 vx(I x) { return {x, I::from_int(1), {}, {}, {}, {}}; }
    static J2 vy(I y) { return {y, {}, I::from_int(1), {}, {}, {}}; }
};
inline J2 operator+(const J2 &a, const J2 &b) { return {a.c00+b.c00, a.c10+b.c10, a.c01+b.c01, a.c20+b.c20, a.c11+b.c11, a.c02+b.c02}; }
inline J2 operator-(const J2 &a, const J2 &b) { return {a.c00-b.c00, a.c10-b.c10, a.c01-b.c01, a.c20-b.c20, a.c11-b.c11, a.c02-b.c02}; }
inline J2 operator-(const J2 &a) { return {-a.c00, -a.c10, -a.c01, -a.c20, -a.c11, -a.c02}; }
inline J2 addc(J2 a, I c) { a.c00 = a.c00 + c; return a; }
inline J2 scl(const J2 &a, I s) { return {a.c00*s, a.c10*s, a.c01*s, a.c20*s, a.c11*s, a.c02*s}; }
inline J2 scli(const J2 &a, int64_t n) { return {mul_i(a.c00,n), mul_i(a.c10,n), mul_i(a.c01,n), mul_i(a.c20,n), mul_i(a.c11,n), mul_i(a.c02,n)}; }
inline J2 divi(const J2 &a, int64_t n) { return {div_i(a.c00,n), div_i(a.c10,n), div_i(a.c01,n), div_i(a.c20,n), div_i(a.c11,n), div_i(a.c02,n)}; }
inline J2 operator*(const J2 &a, const J2 &b) {
    return {
        a.c00*b.c00,
        a.c00*b.c10 + a.c10*b.c00,
        a.c00*b.c01 + a.c01*b.c00,
        a.c00*b.c20 + a.c10*b.c10 + a.c20*b.c00,
        a.c00*b.c11 + a.c10*b.c01 + a.c01*b.c10 + a.c11*b.c00,
        a.c00*b.c02 + a.c01*b.c01 + a.c02*b.c00
    };
}
inline J2 jinv(const J2 &a) {
    I i0 = inv(a.c00);
    J2 d = {{}, a.c10*i0, a.c01*i0, a.c20*i0, a.c11*i0, a.c02*i0};
    J2 d2 = d * d;
    return {i0, -(d.c10*i0), -(d.c01*i0), (d2.c20-d.c20)*i0, (d2.c11-d.c11)*i0, (d2.c02-d.c02)*i0};
}
inline J2 jsqrt(const J2 &a) {
    I s0 = isqrt(a.c00), i0 = inv(a.c00);
    J2 d = {{}, a.c10*i0, a.c01*i0, a.c20*i0, a.c11*i0, a.c02*i0};
    J2 d2 = d * d;
    return {s0, s0*div_i(d.c10,2), s0*div_i(d.c01,2),
            s0*(div_i(d.c20,2)-div_i(d2.c20,8)),
            s0*(div_i(d.c11,2)-div_i(d2.c11,8)),
            s0*(div_i(d.c02,2)-div_i(d2.c02,8))};
}

struct J3 {
    I c00, c10, c01, c20, c11, c02, c30, c21, c12, c03;
    static J3 cst(I c) { return {c, {}, {}, {}, {}, {}, {}, {}, {}, {}}; }
    static J3 vx(I x) { return {x, I::from_int(1), {}, {}, {}, {}, {}, {}, {}, {}}; }
    static J3 vy(I y) { return {y, {}, I::from_int(1), {}, {}, {}, {}, {}, {}, {}}; }
};
inline J3 operator+(const J3 &a, const J3 &b) {
    return {a.c00+b.c00, a.c10+b.c10, a.c01+b.c01, a.c20+b.c20, a.c11+b.c11, a.c02+b.c02,
            a.c30+b.c30, a.c21+b.c21, a.c12+b.c12, a.c03+b.c03};
}
inline J3 operator-(const J3 &a, const J3 &b) {
    return {a.c00-b.c00, a.c10-b.c10, a.c01-b.c01, a.c20-b.c20, a.c11-b.c11, a.c02-b.c02,
            a.c30-b.c30, a.c21-b.c21, a.c12-b.c12, a.c03-b.c03};
}
inline J3 operator-(const J3 &a) {
    return {-a.c00, -a.c10, -a.c01, -a.c20, -a.c11, -a.c02, -a.c30, -a.c21, -a.c12, -a.c03};
}
inline J3 addc(J3 a, I c) { a.c00 = a.c00 + c; return a; }
inline J3 scl(const J3 &a, I s) {
    return {a.c00*s, a.c10*s, a.c01*s, a.c20*s, a.c11*s, a.c02*s, a.c30*s, a.c21*s, a.c12*s, a.c03*s};
}
inline J3 operator*(const J3 &a, const J3 &b) {
    return {
        a.c00*b.c00,
        a.c00*b.c10 + a.c10*b.c00,
        a.c00*b.c01 + a.c01*b.c00,
        a.c00*b.c20 + a.c10*b.c10 + a.c20*b.c00,
        a.c00*b.c11 + a.c10*b.c01 + a.c01*b.c10 + a.c11*b.c00,
        a.c00*b.c02 + a.c01*b.c01 + a.c02*b.c00,
        a.c00*b.c30 + a.c10*b.c20 + a.c20*b.c10 + a.c30*b.c00,
        a.c00*b.c21 + a.c10*b.c11 + a.c01*b.c20 + a.c20*b.c01 + a.c11*b.c10 + a.c21*b.c00,
        a.c00*b.c12 + a.c10*b.c02 + a.c01*b.c11 + a.c11*b.c01 + a.c02*b.c10 + a.c12*b.c00,
        a.c00*b.c03 + a.c01*b.c02 + a.c02*b.c01 + a.c03*b.c00
    };
}
inline J3 jinv(const J3 &a) {
    I i0 = inv(a.c00);
    J3 d = {{}, a.c10*i0, a.c01*i0, a.c20*i0, a.c11*i0, a.c02*i0, a.c30*i0, a.c21*i0, a.c12*i0, a.c03*i0};
    J3 d2 = d * d, d3 = d2 * d;
    return scl(J3::cst(I::from_int(1)) - d + d2 - d3, i0);
}

struct Mode { int kind, pos, m, sgn; I coeff; std::vector<I> rad; };
struct Term { int a, i, j; I w; };

struct InputData {
    int M_ang, N_rad, N_Q;
    I tau_in, tau_out, rm, t_pi7;
    I cs7[7], sn7[7];
    I R3_7[7][7], R3_91[9][9], R3_92[9][9], R3_93[9][9];
    I lams[3];
    std::vector<Mode> eig[3], qm[2];
    std::vector<Term> tens[6];
};

I read_iv(std::istream &in) {
    std::string a, b;
    if (!(in >> a >> b)) fail("eof_iv");
    return I(parse_i128_s(a), parse_i128_s(b));
}

void build_rad(I lam, int m, int N_rad, std::vector<I> &a) {
    a.resize(N_rad + 2);
    a[0] = I::from_int(1);
    for (int n = 0; n <= N_rad; ++n) {
        I ap = (n >= 1) ? a[n - 1] : I::from_int(0);
        I t1 = (I::from_int((int64_t)2 * n * (m + n)) - lam) * a[n];
        I t2 = (n >= 1) ? mul_i(ap, (int64_t)(n - 1) * (m + n - 1)) : I::from_int(0);
        a[n + 1] = div_i(t1 - t2, (int64_t)(n + 1) * (m + n + 1));
    }
}

void check_d7_eig(int r, const Mode &md, int M_ang) {
    if (md.m < 0 || md.m > M_ang) fail("d7_m_oob");
    if (md.kind == 0) {
        if (!(md.pos == 0 && md.m % 7 == 0 && md.sgn == 1)) fail("d7_cos0");
    } else if (md.kind == 1) {
        int k = 0;
        if (r == 0) { if (md.pos != 1 && md.pos != 3 && md.pos != 5) fail("d7_p7"); k = (md.pos + 1) / 2; }
        else if (r == 1) { const int kt[4] = {1,1,2,3}; if (md.pos<1||md.pos>7||md.pos%2==0) fail("d7_p91"); k = kt[(md.pos-1)/2]; }
        else { const int kt[4] = {1,2,2,3}; if (md.pos<1||md.pos>7||md.pos%2==0) fail("d7_p92"); k = kt[(md.pos-1)/2]; }
        if (!(md.m >= 1 && ((md.m % 7 == k && md.sgn == 1) || (md.m % 7 == 7 - k && md.sgn == -1)))) fail("d7_pair");
    } else fail("d7_kind");
}

void check_d7_q(int qid, const Mode &md, int N_Q) {
    if (md.m < 0 || md.m > N_Q) fail("d7_qn_oob");
    if (md.kind == 0) {
        if (!(md.pos == 0 && (md.m + 2) % 7 == 0 && md.sgn == 1)) fail("d7_q1d");
    } else if (md.kind == 1) {
        const int kt0[4] = {1,2,2,3}, kt1[4] = {1,2,3,3};
        if (md.pos < 1 || md.pos > 7 || md.pos % 2 == 0) fail("d7_qp");
        int k = (qid == 0) ? kt0[(md.pos - 1) / 2] : kt1[(md.pos - 1) / 2];
        int rem = (md.m + 2) % 7;
        if (!((rem == k && md.sgn == -1) || (rem == 7 - k && md.sgn == 1))) fail("d7_q2d");
    } else fail("d7_qkind");
}

void load_input(const std::string &path, InputData &D) {
    std::ifstream in(path);
    if (!in) fail("open_in");
    if (!(in >> D.M_ang >> D.N_rad >> D.N_Q)) fail("hdr");
    D.tau_in = read_iv(in); D.tau_out = read_iv(in);
    D.rm = read_iv(in); D.t_pi7 = read_iv(in);
    for (int k = 0; k < 7; ++k) { D.cs7[k] = read_iv(in); D.sn7[k] = read_iv(in); }
    for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) D.R3_7[i][j] = read_iv(in);
    for (int i = 0; i < 9; ++i) for (int j = 0; j < 9; ++j) D.R3_91[i][j] = read_iv(in);
    for (int i = 0; i < 9; ++i) for (int j = 0; j < 9; ++j) D.R3_92[i][j] = read_iv(in);
    for (int i = 0; i < 9; ++i) for (int j = 0; j < 9; ++j) D.R3_93[i][j] = read_iv(in);
    for (int r = 0; r < 3; ++r) {
        D.lams[r] = read_iv(in);
        int nm; in >> nm;
        D.eig[r].resize(nm);
        for (int j = 0; j < nm; ++j) {
            in >> D.eig[r][j].kind >> D.eig[r][j].pos >> D.eig[r][j].m >> D.eig[r][j].sgn;
            D.eig[r][j].coeff = read_iv(in);
            check_d7_eig(r, D.eig[r][j], D.M_ang);
            build_rad(D.lams[r], D.eig[r][j].m, D.N_rad, D.eig[r][j].rad);
        }
    }
    for (int q = 0; q < 2; ++q) {
        int nm; in >> nm;
        D.qm[q].resize(nm);
        for (int j = 0; j < nm; ++j) {
            in >> D.qm[q][j].kind >> D.qm[q][j].pos >> D.qm[q][j].m >> D.qm[q][j].sgn;
            D.qm[q][j].coeff = read_iv(in);
            check_d7_q(q, D.qm[q][j], D.N_Q);
        }
    }
    for (int t = 0; t < 6; ++t) {
        int nt; in >> nt;
        D.tens[t].resize(nt);
        for (int k = 0; k < nt; ++k) {
            in >> D.tens[t][k].a >> D.tens[t][k].i >> D.tens[t][k].j;
            D.tens[t][k].w = read_iv(in);
        }
    }
}

// Quintic PoU helpers
I pq_val(I s) { I s2 = sqr(s), s3 = s2 * s; return I::from_int(1) - s3 * (I::from_int(10) - mul_i(s, 15) + mul_i(s2, 6)); }
I pq_d1(I s) {
    I sl(s.lo, s.lo), sh(s.hi, s.hi);
    I r = hull(mul_i(sqr(sl)*sqr(I::from_int(1)-sl), -30), mul_i(sqr(sh)*sqr(I::from_int(1)-sh), -30));
    if (s.lo <= (SCALE >> 1) && s.hi >= (SCALE >> 1)) r = hull(r, I::from_rat(-15, 8));
    return r;
}
I pq_d2(I s) {
    I s3 = isqrt(I::from_int(3));
    I c1 = div_i(I::from_int(3) - s3, 6), c2 = div_i(I::from_int(3) + s3, 6), ex = div_i(mul_i(s3, 10), 3);
    I sl(s.lo, s.lo), sh(s.hi, s.hi);
    I r = hull(mul_i(sl*(I::from_int(1)-sl)*(I::from_int(1)-mul_i(sl,2)), -60),
               mul_i(sh*(I::from_int(1)-sh)*(I::from_int(1)-mul_i(sh,2)), -60));
    if (s.lo <= c1.hi && s.hi >= c1.lo) r = hull(r, -ex);
    if (s.lo <= c2.hi && s.hi >= c2.lo) r = hull(r, ex);
    return r;
}
J2 psi_j2(const J2 &tj, I tin, I tout) {
    if (tj.c00.hi <= tin.lo) return J2::cst(I::from_int(1));
    if (tj.c00.lo >= tout.hi) return J2::cst(I::from_int(0));
    I iw = inv(tout - tin), sr = (tj.c00 - tin) * iw;
    i128 sl = sr.lo > 0 ? sr.lo : 0, sh = sr.hi < SCALE ? sr.hi : SCALE;
    if (sl > sh) sl = sh;
    I sc(sl, sh);
    I pv(pq_val(I(sh, sh)).lo, pq_val(I(sl, sl)).hi);
    I p1 = pq_d1(sc) * iw, p2 = pq_d2(sc) * (iw * iw);
    return {pv, p1*tj.c10, p1*tj.c01,
            p1*tj.c20 + div_i(p2,2)*sqr(tj.c10),
            p1*tj.c11 + p2*(tj.c10*tj.c01),
            p1*tj.c02 + div_i(p2,2)*sqr(tj.c01)};
}
J2 tau_fn(const J2 &jx, const J2 &jy, I wx, I wy) {
    J2 dx = addc(jx, -wx), dy = addc(jy, -wy);
    J2 num = dx*dx + dy*dy;
    J2 dr = addc(-(scl(jx, wx) + scl(jy, wy)), I::from_int(1));
    J2 di = scl(jx, wy) - scl(jy, wx);
    return num * jinv(dr*dr + di*di);
}

// Jet3 overlap helpers
struct U3 { I u0; J3 du, du2, du3; };
struct Z3 { std::vector<I> zr, zi; J3 dx, dy, dz2r, dz2i, dz3r, dz3i; };

U3 mk_u3(const J3 &u) {
    U3 p; p.u0 = u.c00; p.du = u; p.du.c00 = {}; p.du2 = p.du*p.du; p.du3 = p.du2*p.du; return p;
}
J3 rad3(const std::vector<I> &a, const U3 &u, int N) {
    I r0 = a[N], r1{}, r2{}, r3{};
    for (int n = N - 1; n >= 0; --n) { r3 = r3*u.u0 + r2; r2 = r2*u.u0 + r1; r1 = r1*u.u0 + r0; r0 = r0*u.u0 + a[n]; }
    return addc(scl(u.du, r1) + scl(u.du2, r2) + scl(u.du3, r3), r0);
}
Z3 mk_z3(const J3 &jx, const J3 &jy, int M) {
    Z3 z; z.zr.resize(M+2); z.zi.resize(M+2);
    z.zr[0] = I::from_int(1); z.zi[0] = {};
    for (int m = 0; m < M; ++m) { z.zr[m+1] = z.zr[m]*jx.c00 - z.zi[m]*jy.c00; z.zi[m+1] = z.zr[m]*jy.c00 + z.zi[m]*jx.c00; }
    z.dx = jx; z.dx.c00 = {}; z.dy = jy; z.dy.c00 = {};
    z.dz2r = z.dx*z.dx - z.dy*z.dy; z.dz2i = scl(z.dx*z.dy, I::from_int(2));
    z.dz3r = z.dz2r*z.dx - z.dz2i*z.dy; z.dz3i = z.dz2r*z.dy + z.dz2i*z.dx;
    return z;
}
void zpow3(const Z3 &z, int m, J3 &re, J3 &im) {
    if (m == 0) { re = J3::cst(I::from_int(1)); im = J3::cst({}); return; }
    re = J3::cst(z.zr[m]) + scl(z.dx, mul_i(z.zr[m-1], m)) - scl(z.dy, mul_i(z.zi[m-1], m));
    im = J3::cst(z.zi[m]) + scl(z.dx, mul_i(z.zi[m-1], m)) + scl(z.dy, mul_i(z.zr[m-1], m));
    if (m >= 2) {
        int64_t b2 = (int64_t)m*(m-1)/2;
        re = re + scl(z.dz2r, mul_i(z.zr[m-2], b2)) - scl(z.dz2i, mul_i(z.zi[m-2], b2));
        im = im + scl(z.dz2r, mul_i(z.zi[m-2], b2)) + scl(z.dz2i, mul_i(z.zr[m-2], b2));
    }
    if (m >= 3) {
        int64_t b3 = (int64_t)m*(m-1)*(m-2)/6;
        re = re + scl(z.dz3r, mul_i(z.zr[m-3], b3)) - scl(z.dz3i, mul_i(z.zi[m-3], b3));
        im = im + scl(z.dz3r, mul_i(z.zi[m-3], b3)) + scl(z.dz3i, mul_i(z.zr[m-3], b3));
    }
}
void r3_j3(const J3 &jx, const J3 &jy, I rm, J3 &rx, J3 &ry) {
    I one = I::from_int(1);
    J3 omrx = addc(-scl(jx, rm), one), rys = scl(jy, rm);
    J3 id = jinv(omrx*omrx + rys*rys);
    J3 rmx = addc(-jx, rm);
    rx = (rmx*omrx + rys*jy) * id;
    ry = scl(jy, one - sqr(rm)) * id;
}
void jac4_j3(const J3 &jx, const J3 &jy, I rm, I omr2sq, J3 &jr, J3 &ji) {
    J3 ar = addc(-scl(jx, rm), I::from_int(1)), ai = -scl(jy, rm);
    J3 b2r = ar*ar - ai*ai, b2i = scl(ar*ai, I::from_int(2));
    J3 b4r = b2r*b2r - b2i*b2i, b4i = scl(b2r*b2i, I::from_int(2));
    J3 ib = scl(jinv(b4r*b4r + b4i*b4i), omr2sq);
    jr = b4r * ib; ji = -(b4i * ib);
}
void encl3(const J3 &m, const J3 &b, I hx, I hy, I &v, I &fx, I &fy) {
    I U(-hx.hi, hx.hi), V(-hy.hi, hy.hi);
    I hx2 = sqr(hx), hy2 = sqr(hy), hxy = hx*hy;
    I U2(0, hx2.hi), V2(0, hy2.hi), UV(-hxy.hi, hxy.hi);
    I U3b(-(hx2*hx).hi, (hx2*hx).hi), U2V(-(hx2*hy).hi, (hx2*hy).hi);
    I UV2(-(hx*hy2).hi, (hx*hy2).hi), V3b(-(hy2*hy).hi, (hy2*hy).hi);
    v = m.c00 + m.c10*U + m.c01*V + m.c20*U2 + m.c11*UV + m.c02*V2
        + b.c30*U3b + b.c21*U2V + b.c12*UV2 + b.c03*V3b;
    fx = m.c10 + mul_i(m.c20,2)*U + m.c11*V + mul_i(b.c30,3)*U2 + mul_i(b.c21,2)*UV + b.c12*V2;
    fy = m.c01 + m.c11*U + mul_i(m.c02,2)*V + b.c21*U2 + mul_i(b.c12,2)*UV + mul_i(b.c03,3)*V2;
}

// Jet2 quadrature helpers
struct U2 { I u0; J2 du, du2; };
struct Z2 { std::vector<I> zr, zi; J2 dx, dy, dz2r, dz2i; };
U2 mk_u2(const J2 &u) { U2 p; p.u0 = u.c00; p.du = u; p.du.c00 = {}; p.du2 = p.du*p.du; return p; }
void rad2_d(const std::vector<I> &a, const U2 &u, int N, J2 &R, J2 &Rp) {
    I r0 = a[N], r1{}, r2{}, r3{};
    for (int n = N - 1; n >= 0; --n) { r3 = r3*u.u0 + r2; r2 = r2*u.u0 + r1; r1 = r1*u.u0 + r0; r0 = r0*u.u0 + a[n]; }
    R = addc(scl(u.du, r1) + scl(u.du2, r2), r0);
    Rp = addc(scl(u.du, mul_i(r2, 2)) + scl(u.du2, mul_i(r3, 3)), r1);
}
Z2 mk_z2(const J2 &jx, const J2 &jy, int M) {
    Z2 z; z.zr.resize(M+3); z.zi.resize(M+3);
    z.zr[0] = I::from_int(1); z.zi[0] = {};
    for (int m = 0; m < M; ++m) { z.zr[m+1] = z.zr[m]*jx.c00 - z.zi[m]*jy.c00; z.zi[m+1] = z.zr[m]*jy.c00 + z.zi[m]*jx.c00; }
    z.dx = jx; z.dx.c00 = {}; z.dy = jy; z.dy.c00 = {};
    z.dz2r = z.dx*z.dx - z.dy*z.dy; z.dz2i = scli(z.dx*z.dy, 2);
    return z;
}
void zpow2(const Z2 &z, int m, J2 &re, J2 &im) {
    if (m == 0) { re = J2::cst(I::from_int(1)); im = J2::cst({}); return; }
    re = J2::cst(z.zr[m]) + scl(z.dx, mul_i(z.zr[m-1], m)) - scl(z.dy, mul_i(z.zi[m-1], m));
    im = J2::cst(z.zi[m]) + scl(z.dx, mul_i(z.zi[m-1], m)) + scl(z.dy, mul_i(z.zr[m-1], m));
    if (m >= 2) {
        int64_t b2 = (int64_t)m*(m-1)/2;
        re = re + scl(z.dz2r, mul_i(z.zr[m-2], b2)) - scl(z.dz2i, mul_i(z.zi[m-2], b2));
        im = im + scl(z.dz2r, mul_i(z.zi[m-2], b2)) + scl(z.dz2i, mul_i(z.zr[m-2], b2));
    }
}

void eval_eig2(const std::vector<Mode> &ms, int d, const U2 &up, int N_rad, const J2 &xj, const J2 &yj,
               const Z2 &zp, J2 *p, J2 *dzr, J2 *dzi) {
    for (int k = 0; k < d; ++k) p[k] = dzr[k] = dzi[k] = J2::cst({});
    for (const auto &md : ms) {
        J2 R, Rp, zmr, zmi, zzr, zzi;
        rad2_d(md.rad, up, N_rad, R, Rp);
        zpow2(zp, md.m, zmr, zmi); zpow2(zp, md.m + 1, zzr, zzi);
        J2 czr = xj*zmr + yj*zmi, czi = xj*zmi - yj*zmr;
        J2 dzfr, dzfi;
        if (md.m >= 1) {
            J2 zm1r, zm1i; zpow2(zp, md.m - 1, zm1r, zm1i);
            dzfr = Rp*czr + scli(R*zm1r, md.m); dzfi = Rp*czi + scli(R*zm1i, md.m);
        } else { dzfr = Rp*czr; dzfi = Rp*czi; }
        J2 dzbr = Rp*zzr, dzbi = Rp*zzi;
        p[md.pos] = p[md.pos] + scl(R*zmr, md.coeff);
        dzr[md.pos] = dzr[md.pos] + scl(divi(dzfr + dzbr, 2), md.coeff);
        dzi[md.pos] = dzi[md.pos] + scl(divi(dzfi - dzbi, 2), md.coeff);
        if (md.kind == 1) {
            I sc = md.sgn == 1 ? md.coeff : -md.coeff;
            p[md.pos+1] = p[md.pos+1] + scl(R*zmi, sc);
            dzr[md.pos+1] = dzr[md.pos+1] + scl(divi(dzfi + dzbi, 2), sc);
            dzi[md.pos+1] = dzi[md.pos+1] + scl(divi(dzbr - dzfr, 2), sc);
        }
    }
}

void eval_q2(const std::vector<Mode> &ms, const Z2 &zp, J2 *qr, J2 *qi) {
    for (int a = 0; a < 9; ++a) qr[a] = qi[a] = J2::cst({});
    for (const auto &md : ms) {
        J2 re, im; zpow2(zp, md.m, re, im);
        qr[md.pos] = qr[md.pos] + scl(re, md.coeff);
        qi[md.pos] = qi[md.pos] + scl(im, md.coeff);
        if (md.kind == 1) {
            I sc = md.sgn == 1 ? md.coeff : -md.coeff;
            qr[md.pos+1] = qr[md.pos+1] - scl(im, sc);
            qi[md.pos+1] = qi[md.pos+1] + scl(re, sc);
        }
    }
}

void eval_quad_sv(const J2 &sj, const J2 &vj, const InputData &D,
                  J2 out[17], J2 &q92r2, J2 &q93r2, J2 &fphi) {
    I one = I::from_int(1);
    J2 ms = scl(sj, D.t_pi7), q2 = addc(ms*ms, one);
    J2 xmax = addc(-jsqrt(addc(-scl(q2, sqr(D.rm)), one)), one) * jinv(scl(q2, D.rm));
    J2 xj = vj * xmax, yj = ms * xj;
    J2 jdx = scl(vj * xmax * xmax, mul_i(D.t_pi7, 1008));
    J2 t2 = xj*xj + yj*yj;
    J2 om = addc(-t2, one), om2 = om*om;
    J2 rho = scli(jinv(om2), 4), irho = divi(om2, 4);
    J2 jdA = jdx * rho;
    U2 up = mk_u2(t2);
    int maxm = (D.M_ang > D.N_Q ? D.M_ang : D.N_Q) + 1;
    Z2 zp = mk_z2(xj, yj, maxm);

    J2 p7[7], d7r[7], d7i[7], p91[9], d91r[9], d91i[9], p92[9], d92r[9], d92i[9];
    eval_eig2(D.eig[0], 7, up, D.N_rad, xj, yj, zp, p7, d7r, d7i);
    eval_eig2(D.eig[1], 9, up, D.N_rad, xj, yj, zp, p91, d91r, d91i);
    eval_eig2(D.eig[2], 9, up, D.N_rad, xj, yj, zp, p92, d92r, d92i);
    J2 q92r[9], q92i[9], q93r[9], q93i[9];
    eval_q2(D.qm[0], zp, q92r, q92i);
    eval_q2(D.qm[1], zp, q93r, q93i);
    J2 m2pr[9], m2pi[9], m2mr[9], m2mi[9], m3pr[9], m3pi[9], m3mr[9], m3mi[9];
    for (int a = 0; a < 9; ++a) {
        m2pr[a] = q92r[a]*irho; m2pi[a] = -(q92i[a]*irho); m2mr[a] = m2pi[a]; m2mi[a] = -m2pr[a];
        m3pr[a] = q93r[a]*irho; m3pi[a] = -(q93i[a]*irho); m3mr[a] = m3pi[a]; m3mi[a] = -m3pr[a];
    }
    J2 phi2{}, g7{}, u1{}, g1{}, u2{}, g2{}, q2s{}, q3s{};
    for (int k = 0; k < 7; ++k) { phi2 = phi2 + p7[k]*p7[k]; g7 = g7 + d7r[k]*d7r[k] + d7i[k]*d7i[k]; }
    for (int k = 0; k < 9; ++k) {
        u1 = u1 + p91[k]*p91[k]; g1 = g1 + d91r[k]*d91r[k] + d91i[k]*d91i[k];
        u2 = u2 + p92[k]*p92[k]; g2 = g2 + d92r[k]*d92r[k] + d92i[k]*d92i[k];
        q2s = q2s + q92r[k]*q92r[k] + q92i[k]*q92i[k];
        q3s = q3s + q93r[k]*q93r[k] + q93i[k]*q93i[k];
    }
    q92r2 = q2s * irho * irho; q93r2 = q3s * irho * irho; fphi = phi2;

    // Pairwise derivative products
    J2 p77r[7][7], p77i[7][7], p71r[7][9], p71i[7][9], p72r[7][9], p72i[7][9];
    for (int i = 0; i < 7; ++i) {
        for (int j = i; j < 7; ++j) { p77r[i][j] = d7r[i]*d7r[j] - d7i[i]*d7i[j]; p77i[i][j] = d7r[i]*d7i[j] + d7i[i]*d7r[j]; }
        for (int j = 0; j < 9; ++j) {
            p71r[i][j] = d7r[i]*d91r[j] - d7i[i]*d91i[j]; p71i[i][j] = d7r[i]*d91i[j] + d7i[i]*d91r[j];
            p72r[i][j] = d7r[i]*d92r[j] - d7i[i]*d92i[j]; p72i[i][j] = d7r[i]*d92i[j] + d7i[i]*d92r[j];
        }
    }
    J2 tc[6];
    for (int tid = 0; tid < 6; ++tid) {
        J2 sr[9], si[9];
        for (const auto &tm : D.tens[tid]) {
            const J2 &pr = (tid <= 1) ? p77r[tm.i][tm.j] : (tid == 2 || tid == 4) ? p71r[tm.i][tm.j] : p72r[tm.i][tm.j];
            const J2 &pi = (tid <= 1) ? p77i[tm.i][tm.j] : (tid == 2 || tid == 4) ? p71i[tm.i][tm.j] : p72i[tm.i][tm.j];
            sr[tm.a] = sr[tm.a] + scl(pr, tm.w);
            si[tm.a] = si[tm.a] + scl(pi, tm.w);
        }
        const J2 *mr = (tid == 0) ? m2pr : (tid == 1) ? m3pr : (tid <= 3) ? m2mr : m3mr;
        const J2 *mi = (tid == 0) ? m2pi : (tid == 1) ? m3pi : (tid <= 3) ? m2mi : m3mi;
        J2 acc{};
        for (int a = 0; a < 9; ++a) acc = acc + (mr[a]*sr[a] - mi[a]*si[a]);
        tc[tid] = scli(acc, -8);
    }
    J2 g7e = scli(g7, 4);
    out[0] = phi2 * jdA; out[1] = g7e * jdx;
    out[2] = u1 * jdA;   out[3] = scli(g1, 4) * jdx;
    out[4] = u2 * jdA;   out[5] = scli(g2, 4) * jdx;
    out[6] = q2s * irho * jdx; out[7] = q3s * irho * jdx;
    out[8] = tc[0] * jdx; out[9] = tc[1] * jdx;
    out[10] = q92r2 * g7e * jdx; out[11] = q93r2 * g7e * jdx;
    out[12] = tc[2] * jdx; out[13] = tc[3] * jdx;
    out[14] = tc[4] * jdx; out[15] = tc[5] * jdx;
    out[16] = jdA; // Direct Area(X_7) = 1008 * int_T rho dx dy!
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 6) fail("usage: bin input N_pou N_ovx N_ovy N_quad [nthreads]");
    InputData D;
    load_input(argv[1], D);
    int N_pou = std::atoi(argv[2]), N_ovx = std::atoi(argv[3]), N_ovy = std::atoi(argv[4]), N_quad = std::atoi(argv[5]);
    int nthr = (argc >= 7) ? std::atoi(argv[6]) : 8;
    if (nthr < 1) nthr = 1;

    I one = I::from_int(1), rm = D.rm, rm2 = sqr(rm);
    I mx[7], my[7];
    for (int k = 0; k < 7; ++k) { mx[k] = rm * D.cs7[k]; my[k] = rm * D.sn7[k]; }

    // Phase A: PoU
    i128 max_t0 = 0, min_to = 10 * SCALE, mg1 = 0, mg2 = 0, ml1 = 0, ml2 = 0;
    for (int i = 0; i < N_pou; ++i) {
        I sb(I::from_rat(i, N_pou).lo, I::from_rat(i + 1, N_pou).hi);
        I ms = D.t_pi7 * sb, q2 = one + sqr(ms);
        I xm = (one - isqrt(one - rm2 * q2)) / (rm * q2);
        for (int j = 0; j < N_pou; ++j) {
            I vb(I::from_rat(j, N_pou).lo, I::from_rat(j + 1, N_pou).hi);
            I xb = vb * xm, yb = ms * xb, t2 = sqr(xb) + sqr(yb);
            if (t2.hi > max_t0) max_t0 = t2.hi;
            for (int k = 2; k < 7; ++k) {
                I dx = xb - mx[k], dy = yb - my[k];
                I dr = one - mx[k]*xb - my[k]*yb, di = my[k]*xb - mx[k]*yb;
                I tk = (sqr(dx) + sqr(dy)) / (sqr(dr) + sqr(di));
                if (tk.lo < min_to) min_to = tk.lo;
            }
            J2 jx = J2::vx(xb), jy = J2::vy(yb);
            J2 t1 = tau_fn(jx, jy, mx[0], my[0]), t2j = tau_fn(jx, jy, mx[1], my[1]);
            if (t1.c00.lo >= D.tau_out.hi && t2j.c00.lo >= D.tau_out.hi) continue;
            J2 p1 = psi_j2(t1, D.tau_in, D.tau_out), p2 = psi_j2(t2j, D.tau_in, D.tau_out);
            J2 id = jinv(addc(p1 + p2, one));
            J2 c1 = p1 * id, c2 = p2 * id;
            I om = one - t2, sc1 = div_i(om, 2), sc2 = div_i(sqr(om), 4);
            I g1 = sc1 * isqrt(sqr(c1.c10.abs_max()) + sqr(c1.c01.abs_max()));
            I g2 = sc1 * isqrt(sqr(c2.c10.abs_max()) + sqr(c2.c01.abs_max()));
            I l1 = sc2 * mul_i(c1.c20 + c1.c02, 2).abs_max();
            I l2 = sc2 * mul_i(c2.c20 + c2.c02, 2).abs_max();
            if (g1.hi > mg1) mg1 = g1.hi; if (g2.hi > mg2) mg2 = g2.hi;
            if (l1.hi > ml1) ml1 = l1.hi; if (l2.hi > ml2) ml2 = l2.hi;
        }
    }

    // Phase B: L_+ Jet3 overlap (multi-threaded)
    I rt = isqrt(D.tau_out);
    I xmin_ex = (rm - rt) / (one - rm * rt);
    I xmin(xmin_ex.lo, xmin_ex.lo), xmax(rt.hi, rt.hi);
    I ymax_ex = isqrt(D.tau_out - sqr(xmin));
    I ymax(ymax_ex.hi, ymax_ex.hi);
    I dx = div_i(xmax - xmin, N_ovx), dy = div_i(ymax, N_ovy);
    I omr2sq = sqr(one - rm2);
    int maxm_ov = D.M_ang > D.N_Q ? D.M_ang : D.N_Q;

    struct OvRes { i128 d1=0,g1=0,d2=0,g2=0,d3=0,g3=0,q2=0,q3=0; int boxes=0; };
    std::vector<OvRes> ov_res(nthr);
    std::vector<std::thread> thrs;
    for (int tid = 0; tid < nthr; ++tid) {
        thrs.emplace_back([&, tid]() {
            OvRes loc;
            for (int i = tid; i < N_ovx; i += nthr) {
                I xl = xmin + mul_i(dx, i), xh = xmin + mul_i(dx, i + 1);
                I xb(xl.lo, xh.hi);
                i128 x0v = xl.lo + ((xh.hi - xl.lo) >> 1);
                I x0(x0v, x0v), hx(xh.hi - x0v, xh.hi - x0v);
                for (int j = 0; j < N_ovy; ++j) {
                    I yl = mul_i(dy, j), yh = mul_i(dy, j + 1);
                    I yb(yl.lo, yh.hi);
                    i128 y0v = yl.lo + ((yh.hi - yl.lo) >> 1);
                    I y0(y0v, y0v), hy(yh.hi - y0v, yh.hi - y0v);
                    I t0b = sqr(xb) + sqr(yb);
                    if (t0b.lo > D.tau_out.hi) continue;
                    I d1x = xb - rm, d1r = one - rm*xb, d1i = -(rm*yb);
                    I t1b = (sqr(d1x) + sqr(yb)) / (sqr(d1r) + sqr(d1i));
                    if (t1b.lo > D.tau_out.hi) continue;
                    loc.boxes++;

                    J3 jx0 = J3::vx(x0), jy0 = J3::vy(y0), jxb = J3::vx(xb), jyb = J3::vy(yb);
                    J3 rx0, ry0, rxb, ryb;
                    r3_j3(jx0, jy0, rm, rx0, ry0); r3_j3(jxb, jyb, rm, rxb, ryb);
                    U3 up0 = mk_u3(jx0*jx0 + jy0*jy0), upr0 = mk_u3(rx0*rx0 + ry0*ry0);
                    U3 upb = mk_u3(jxb*jxb + jyb*jyb), uprb = mk_u3(rxb*rxb + ryb*ryb);
                    Z3 zp0 = mk_z3(jx0, jy0, maxm_ov), zpr0 = mk_z3(rx0, ry0, maxm_ov);
                    Z3 zpb = mk_z3(jxb, jyb, maxm_ov), zprb = mk_z3(rxb, ryb, maxm_ov);

                    I omh((one - t0b).hi, (one - t0b).hi);
                    I gsqf = sqr(div_i(omh, 2));
                    I rhol = I::from_int(4) / sqr(one - I(t0b.lo, t0b.lo));

                    auto eval_e3 = [&](int rid, const U3 &up, const Z3 &zp, int d, J3 *out) {
                        for (int k = 0; k < d; ++k) out[k] = J3::cst({});
                        for (const auto &md : D.eig[rid]) {
                            J3 R = rad3(md.rad, up, D.N_rad), re, im;
                            zpow3(zp, md.m, re, im);
                            out[md.pos] = out[md.pos] + scl(R*re, md.coeff);
                            if (md.kind == 1) {
                                I sc = md.sgn == 1 ? md.coeff : -md.coeff;
                                out[md.pos+1] = out[md.pos+1] + scl(R*im, sc);
                            }
                        }
                    };
                    for (int rid = 0; rid < 3; ++rid) {
                        int d = (rid == 0) ? 7 : 9;
                        J3 p0[9], pr0[9], pb[9], prb[9];
                        eval_e3(rid, up0, zp0, d, p0); eval_e3(rid, upr0, zpr0, d, pr0);
                        eval_e3(rid, upb, zpb, d, pb); eval_e3(rid, uprb, zprb, d, prb);
                        I vsq{}, gsq{};
                        for (int r = 0; r < d; ++r) {
                            J3 dm = -p0[r], db = -pb[r];
                            for (int c = 0; c < d; ++c) {
                                I mrc = (rid == 0) ? D.R3_7[r][c] : (rid == 1 ? D.R3_91[r][c] : D.R3_92[r][c]);
                                dm = dm + scl(pr0[c], mrc); db = db + scl(prb[c], mrc);
                            }
                            I v, fx, fy; encl3(dm, db, hx, hy, v, fx, fy);
                            vsq = vsq + sqr(v.abs_max());
                            gsq = gsq + gsqf * (sqr(fx.abs_max()) + sqr(fy.abs_max()));
                        }
                        if (rid == 0) { if (vsq.hi > loc.d1) loc.d1 = vsq.hi; if (gsq.hi > loc.g1) loc.g1 = gsq.hi; }
                        else if (rid == 1) { if (vsq.hi > loc.d2) loc.d2 = vsq.hi; if (gsq.hi > loc.g2) loc.g2 = gsq.hi; }
                        else { if (vsq.hi > loc.d3) loc.d3 = vsq.hi; if (gsq.hi > loc.g3) loc.g3 = gsq.hi; }
                    }
                    J3 jr0, ji0, jrb, jib;
                    jac4_j3(jx0, jy0, rm, omr2sq, jr0, ji0); jac4_j3(jxb, jyb, rm, omr2sq, jrb, jib);
                    auto eval_q3 = [&](int qid, const Z3 &zp, J3 *qr, J3 *qi) {
                        for (int a = 0; a < 9; ++a) qr[a] = qi[a] = J3::cst({});
                        for (const auto &md : D.qm[qid]) {
                            J3 re, im; zpow3(zp, md.m, re, im);
                            qr[md.pos] = qr[md.pos] + scl(re, md.coeff); qi[md.pos] = qi[md.pos] + scl(im, md.coeff);
                            if (md.kind == 1) {
                                I sc = md.sgn == 1 ? md.coeff : -md.coeff;
                                qr[md.pos+1] = qr[md.pos+1] - scl(im, sc); qi[md.pos+1] = qi[md.pos+1] + scl(re, sc);
                            }
                        }
                    };
                    for (int qid = 0; qid < 2; ++qid) {
                        J3 q0r[9], q0i[9], qrr0[9], qri0[9], qbr[9], qbi[9], qrrb[9], qrib[9];
                        eval_q3(qid, zp0, q0r, q0i); eval_q3(qid, zpr0, qrr0, qri0);
                        eval_q3(qid, zpb, qbr, qbi); eval_q3(qid, zprb, qrrb, qrib);
                        I ssq{};
                        for (int r = 0; r < 9; ++r) {
                            J3 pmr = qrr0[r]*jr0 + qri0[r]*ji0, pmi = qrr0[r]*ji0 - qri0[r]*jr0;
                            J3 pbr = qrrb[r]*jrb + qrib[r]*jib, pbi = qrrb[r]*jib - qrib[r]*jrb;
                            for (int c = 0; c < 9; ++c) {
                                I mrc = (qid == 0) ? D.R3_92[r][c] : D.R3_93[r][c];
                                pmr = pmr - scl(q0r[c], mrc); pmi = pmi - scl(q0i[c], mrc);
                                pbr = pbr - scl(qbr[c], mrc); pbi = pbi - scl(qbi[c], mrc);
                            }
                            I vr, vi, d1, d2;
                            encl3(pmr, pbr, hx, hy, vr, d1, d2); encl3(pmi, pbi, hx, hy, vi, d1, d2);
                            ssq = ssq + sqr(vr.abs_max()) + sqr(vi.abs_max());
                        }
                        I ms = ssq / sqr(rhol);
                        if (qid == 0) { if (ms.hi > loc.q2) loc.q2 = ms.hi; }
                        else { if (ms.hi > loc.q3) loc.q3 = ms.hi; }
                    }
                }
            }
            ov_res[tid] = loc;
        });
    }
    for (auto &t : thrs) t.join();
    OvRes ov;
    for (const auto &r : ov_res) {
        ov.boxes += r.boxes;
        if (r.d1 > ov.d1) ov.d1 = r.d1; if (r.g1 > ov.g1) ov.g1 = r.g1;
        if (r.d2 > ov.d2) ov.d2 = r.d2; if (r.g2 > ov.g2) ov.g2 = r.g2;
        if (r.d3 > ov.d3) ov.d3 = r.d3; if (r.g3 > ov.g3) ov.g3 = r.g3;
        if (r.q2 > ov.q2) ov.q2 = r.q2; if (r.q3 > ov.q3) ov.q3 = r.q3;
    }

    // Phase C: 2D Midpoint Quadrature (multi-threaded, 17 integrals including Area(X_7)!)
    I hs = I::from_rat(1, 2 * N_quad), hv = hs;
    I abox = mul_i(hs * hv, 4), es = div_i(sqr(hs), 3), ev = div_i(sqr(hv), 3);
    I euh = div_i(hs * hv, 4), eu(-euh.hi, euh.hi);  // mixed remainder |c11| hs hv / 4 per unit area
    I Uq(-hs.hi, hs.hi), Vq(-hv.hi, hv.hi), Uq2(0, sqr(hs).hi), Vq2(0, sqr(hv).hi), UVq(-(hs*hv).hi, (hs*hv).hi);

    struct QRes { I tot[17]; i128 q2=0, q3=0, flo=100*SCALE, fhi=0; };
    std::vector<QRes> q_res(nthr);
    thrs.clear();
    for (int tid = 0; tid < nthr; ++tid) {
        thrs.emplace_back([&, tid]() {
            QRes loc;
            for (int i = tid; i < N_quad; i += nthr) {
                I s0 = I::from_rat(2*i+1, 2*N_quad), sb(I::from_rat(i, N_quad).lo, I::from_rat(i+1, N_quad).hi);
                for (int j = 0; j < N_quad; ++j) {
                    I v0 = I::from_rat(2*j+1, 2*N_quad), vb(I::from_rat(j, N_quad).lo, I::from_rat(j+1, N_quad).hi);
                    J2 im[17], ib[17], q2m, q2b, q3m, q3b, fm, fb;
                    eval_quad_sv(J2::vx(s0), J2::vy(v0), D, im, q2m, q3m, fm);
                    eval_quad_sv(J2::vx(sb), J2::vy(vb), D, ib, q2b, q3b, fb);
                    for (int k = 0; k < 17; ++k) loc.tot[k] = loc.tot[k] + abox * (im[k].c00 + es*ib[k].c20 + ev*ib[k].c02 + eu*ib[k].c11);
                    I e2 = q2m.c00 + q2m.c10*Uq + q2m.c01*Vq + q2b.c20*Uq2 + q2b.c11*UVq + q2b.c02*Vq2;
                    I e3 = q3m.c00 + q3m.c10*Uq + q3m.c01*Vq + q3b.c20*Uq2 + q3b.c11*UVq + q3b.c02*Vq2;
                    I ef = fm.c00 + fm.c10*Uq + fm.c01*Vq + fb.c20*Uq2 + fb.c11*UVq + fb.c02*Vq2;
                    if (e2.hi > loc.q2) loc.q2 = e2.hi; if (e3.hi > loc.q3) loc.q3 = e3.hi;
                    if (ef.lo < loc.flo) loc.flo = ef.lo; if (ef.hi > loc.fhi) loc.fhi = ef.hi;
                }
            }
            q_res[tid] = loc;
        });
    }
    for (auto &t : thrs) t.join();
    QRes qr;
    for (const auto &r : q_res) {
        for (int k = 0; k < 17; ++k) qr.tot[k] = qr.tot[k] + r.tot[k];
        if (r.q2 > qr.q2) qr.q2 = r.q2; if (r.q3 > qr.q3) qr.q3 = r.q3;
        if (r.flo < qr.flo) qr.flo = r.flo; if (r.fhi > qr.fhi) qr.fhi = r.fhi;
    }

    auto pj = [](const char *k, I v, bool comma) {
        std::printf("  \"%s\": [\"%s\", \"%s\"]%s\n", k, i128_str(v.lo).c_str(), i128_str(v.hi).c_str(), comma ? "," : "");
    };
    std::printf("{\n  \"shift\": %d,\n  \"ov_boxes\": %d,\n", SHIFT, ov.boxes);
    pj("max_tau0", I(0, max_t0), true);
    pj("min_tau_other", I(min_to, 10*SCALE), true);
    pj("grad_chi_sum", I(0, mg1 + mg2), true);
    pj("lap_chi_sum", I(0, ml1 + ml2), true);
    pj("dD1", isqrt(I(0, ov.d1)), true); pj("dgD1", isqrt(I(0, ov.g1)), true);
    pj("dD2", isqrt(I(0, ov.d2)), true); pj("dgD2", isqrt(I(0, ov.g2)), true);
    pj("dD3", isqrt(I(0, ov.d3)), true); pj("dgD3", isqrt(I(0, ov.g3)), true);
    pj("dmu92_ov", isqrt(I(0, ov.q2)), true); pj("dmu93_ov", isqrt(I(0, ov.q3)), true);
    for (int k = 0; k < 17; ++k) {
        char nm[16]; std::snprintf(nm, sizeof(nm), "tot_%d", k);
        pj(nm, qr.tot[k], true);
    }
    pj("Q92_rho2_max", I(0, qr.q2), true);
    pj("Q93_rho2_max", I(0, qr.q3), true);
    pj("Fphi_raw_range", I(qr.flo, qr.fhi), false);
    std::printf("}\n");
    return 0;
}
