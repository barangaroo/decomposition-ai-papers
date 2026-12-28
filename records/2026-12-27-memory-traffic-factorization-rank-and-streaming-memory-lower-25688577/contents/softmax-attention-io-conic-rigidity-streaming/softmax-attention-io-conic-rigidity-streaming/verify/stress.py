#!/usr/bin/env python3
"""Stress verifier for softmax-attention-io-conic-rigidity-streaming (revision 2).

Pure Python 3.10+ standard library only.  Independent of micro_test.py: its own arithmetic route is
exact `Fraction` arithmetic plus dyadic rational intervals (230-bit) whose exp / ln / sqrt are
evaluated by Taylor / atanh series with explicit, proved remainder bounds (stated next to each
series).  Performs:
  1. Independent recomputation, from hard-coded parameters, of the headline constants and of every
     row of the paper's numeric tables that exact_metrics.json records (Theorem I.1 and I.2 tables,
     the constant-beta table, the Theorem II.2B crossovers, the GPU table with its delta_P, and the
     polynomial-degree table including both Taylor columns), then a field-by-field comparison with
     exact_metrics.json.  A corrupted exact_metrics.json fails even when its payload hash is recomputed.
  2. Boundary and excluded-case assertions across all four parts.
  3. Deliberate stress mutations (each MUST raise AssertionError).
  4. python3 -O refusal checks across all 5 packaged Python verification scripts.
"""
from __future__ import annotations

import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import hashlib
import itertools
import json
import math
import subprocess
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
METRICS_PATH = HERE / "exact_metrics.json"

# ---------------------------------------------------------------------------
# Dyadic rational interval arithmetic (independent route)
# ---------------------------------------------------------------------------

PBITS = 230
SCALE = 1 << PBITS


def _down(x: Fraction) -> Fraction:
    return Fraction((x.numerator * SCALE) // x.denominator, SCALE)


def _up(x: Fraction) -> Fraction:
    return Fraction(-((-x.numerator * SCALE) // x.denominator), SCALE)


class Q:
    """Closed rational interval [lo, hi] containing the exact real value (endpoints rounded outward to 2^-230)."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        assert lo <= hi
        self.lo, self.hi = _down(lo), _up(hi)

    def __add__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return Q(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        c = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Q(min(c), max(c))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        assert o.lo > 0 or o.hi < 0
        c = (self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi)
        return Q(min(c), max(c))

    def __rtruediv__(self, o):
        return Q(o) / self

    def __pow__(self, n: int):
        r = Q(1)
        for _ in range(n):
            r = r * self
        return r

    def absval(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Q(0, max(-self.lo, self.hi))


_GB = PBITS + 40
_GS = 1 << _GB          # guard scale for integer fixed-point interval series


def _fl(num: int, den: int) -> int:
    return num // den


def _ce(num: int, den: int) -> int:
    return -((-num) // den)


def _imul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    c = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return _fl(min(c), _GS), _ce(max(c), _GS)


def _to_fix(x: Fraction) -> tuple[int, int]:
    return _fl(x.numerator * _GS, x.denominator), _ce(x.numerator * _GS, x.denominator)


def _exp_point(v: Fraction) -> Q:
    # exp(v) = exp(y)^(2^k) with y = v / 2^k, |y| <= 1/2.  Taylor: |sum_{n>=N} y^n/n!| <= 2 |y|^N / N! for |y| <= 1/2.
    # Evaluated in integer fixed-point interval arithmetic at scale 2^(PBITS+40) with outward rounding.
    k = 0
    while abs(v) > Fraction(1, 2) * (1 << k):
        k += 1
    y = v / (1 << k)
    N = 45
    yf = _to_fix(y)
    s_lo = s_hi = 0
    t = (_GS, _GS)
    for n in range(N):
        s_lo += t[0]
        s_hi += t[1]
        t = _imul(t, yf)
        t = (_fl(t[0], n + 1), _ce(t[1], n + 1))
    r = 2 * abs(y) ** N / math.factorial(N)
    val = Q(Fraction(s_lo, _GS) - r, Fraction(s_hi, _GS) + r)
    for _ in range(k):
        val = val * val
    return val


def qexp(x: Q) -> Q:
    return Q(_exp_point(x.lo).lo, _exp_point(x.hi).hi)


def _atanh_series(z: Fraction, K: int = 70) -> Q:
    # atanh z = sum_k z^{2k+1}/(2k+1); for 0 <= z <= 1/3 the remainder after K terms is <= z^{2K+1}/((2K+1)(1-z^2)).
    # Evaluated in integer fixed-point interval arithmetic (outward rounding).
    assert 0 <= z <= Fraction(1, 3)
    zf = _to_fix(z)
    z2 = _imul(zf, zf)
    p = zf
    s_lo = s_hi = 0
    for kk in range(K):
        s_lo += _fl(p[0], 2 * kk + 1)
        s_hi += _ce(p[1], 2 * kk + 1)
        p = _imul(p, z2)
    r = Fraction(p[1], _GS) / ((2 * K + 1) * (1 - z * z))
    return Q(Fraction(s_lo, _GS), Fraction(s_hi, _GS) + r)


QLN2 = 2 * _atanh_series(Fraction(1, 3))


def _ln_point(v: Fraction) -> Q:
    assert v > 0
    e = 0
    while v >= 2:
        v /= 2
        e += 1
    while v < 1:
        v *= 2
        e -= 1
    return e * QLN2 + 2 * _atanh_series((v - 1) / (v + 1))


def qln(x: Q) -> Q:
    return Q(_ln_point(x.lo).lo, _ln_point(x.hi).hi)


def qsqrt(x: Q) -> Q:
    assert x.lo >= 0

    def lo_pt(v):
        n = (v.numerator * SCALE * SCALE) // v.denominator
        return Fraction(math.isqrt(n), SCALE)

    def hi_pt(v):
        n = -((-v.numerator * SCALE * SCALE) // v.denominator)
        r = math.isqrt(n)
        return Fraction(r if r * r == n else r + 1, SCALE)
    return Q(lo_pt(x.lo), hi_pt(x.hi))


def qpow(x: Q, y: Q) -> Q:
    return qexp(y * qln(x))


def _mono(f, x: Q, inc: bool = True) -> Q:
    a, b = f(Q(x.lo)), f(Q(x.hi))
    return Q(a.lo, b.hi) if inc else Q(b.lo, a.hi)


def qtanh(x: Q) -> Q:
    return _mono(lambda v: 1 - 2 / (qexp(2 * v) + 1), x)


def qcosh(x: Q) -> Q:
    if x.lo >= 0:
        return _mono(lambda v: (qexp(v) + qexp(-v)) / 2, x)
    raise AssertionError("qcosh used only on nonnegative intervals here")


def qsinh(x: Q) -> Q:
    return _mono(lambda v: (qexp(v) - qexp(-v)) / 2, x)


def qlog2(x: Q) -> Q:
    return qln(x) / QLN2


def qh2(p: Q) -> Q:
    def pt(v):
        return -(v * qln(v) + (1 - v) * qln(1 - v)) / QLN2
    assert 0 < p.lo and p.hi <= Fraction(1, 2)
    return _mono(pt, p)


def qacosh(x: Q) -> Q:
    return _mono(lambda v: qln(v + qsqrt(v * v - 1)), x)


def qasinh(x: Q) -> Q:
    return _mono(lambda v: qln(v + qsqrt(v * v + 1)), x)


def _round_half_even(x: Fraction, nd: int) -> str:
    scaled = x * 10 ** nd
    fl = scaled.numerator // scaled.denominator
    rem = scaled - fl
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and fl % 2 == 1):
        fl += 1
    sign = "-" if fl < 0 else ""
    st = str(abs(fl)).rjust(nd + 1, "0")
    return f"{sign}{st[:-nd]}.{st[-nd:]}" if nd else f"{sign}{st}"


def rnd(x, nd: int) -> str:
    """Certified round-half-even of an interval (or exact Fraction) to nd decimals."""
    if isinstance(x, Q):
        a, b = _round_half_even(x.lo, nd), _round_half_even(x.hi, nd)
        assert a == b, f"rounding of [{float(x.lo)}, {float(x.hi)}] to {nd} decimals not certified"
        return a
    return _round_half_even(Fraction(x), nd)


def _floor_nd(v: Fraction, nd: int) -> Fraction:
    s = v * 10 ** nd
    return Fraction(s.numerator // s.denominator, 10 ** nd)


def rfloor(x: Q, nd: int) -> str:
    a, b = _floor_nd(x.lo, nd), _floor_nd(x.hi, nd)
    assert a == b
    return _round_half_even(a, nd)


def rceil(x: Q, nd: int) -> str:
    a, b = -_floor_nd(-x.lo, nd), -_floor_nd(-x.hi, nd)
    assert a == b
    return _round_half_even(a, nd)


def qceil_int(x: Q) -> int:
    a, b = -((-x.lo.numerator) // x.lo.denominator), -((-x.hi.numerator) // x.hi.denominator)
    assert a == b
    return a


def bisect_root(F, lo: Fraction, hi: Fraction, iters: int = 130) -> Q:
    """Certified bracket of a sign change of F on [lo, hi]: the endpoint values must have certified opposite signs
    (otherwise the bracket proves nothing), and every step keeps them opposite."""
    flo, fhi = F(Q(lo)), F(Q(hi))
    neg_lo = flo.hi < 0
    assert neg_lo or flo.lo > 0, "bisection: sign of F at the lower endpoint not certified"
    assert (fhi.lo > 0) if neg_lo else (fhi.hi < 0), "bisection: F has no certified sign change on [lo, hi]"
    for _ in range(iters):
        mid = _down((lo + hi) / 2)
        fm = F(Q(mid))
        if fm.hi < 0:
            lo, hi = (mid, hi) if neg_lo else (lo, mid)
        elif fm.lo > 0:
            lo, hi = (lo, mid) if neg_lo else (mid, hi)
        else:
            break
    flo, fhi = F(Q(lo)), F(Q(hi))
    assert (flo.hi < 0 < fhi.lo) or (fhi.hi < 0 < flo.lo), "bisection: final bracket lost the sign change"
    return Q(lo, hi)


# ---------------------------------------------------------------------------
# 1. Independent recomputation of the metrics the paper's tables use
# ---------------------------------------------------------------------------

THM1_PARAMS = [(4096, 4096, 1024), (16384, 4096, 1024), (65536, 4096, 1024),
               (16384, 16384, 16384), (65536, 16384, 16384), (262144, 16384, 16384)]
THM2_PARAMS = [(4096, 64, 4096), (16384, 64, 16384), (65536, 64, 16384),
               (16384, 128, 16384), (16384, 128, 65536), (65536, 128, 65536)]
BETAS = ["0.2", "0.3", "0.5", "0.7", "1.0", "1.2", "1.5"]
GPU_PARAMS = [(9, 8, "0.10"), (4, 16, "0.10"), (4, 32, "0.10"), (0, 1, "0.25")]
DEG_RS = [1, 4, 16, 40]
CROSS_PARAMS = [("crossover_B2_d30000", 30000, "2.0"), ("crossover_B25_d10000", 10000, "2.5")]


_CRIT_CACHE: dict = {}


def unimodal_critical_point(a: Q, b, c: Q, lo: Fraction, hi: Fraction) -> Q:
    """Certified bracket of the unique critical point of F(lam) = (a lam - b ln cosh lam - c)/(1 - e^{-2 lam}), b > 0,
    c >= 0, which is unimodal (Theorem II.2, proof of Part A): a sign change of H = n' D - n D' (F' = H / D^2)."""
    def H(lam: Q) -> Q:
        e2 = qexp(-2 * lam)
        n_l = lam * a - b * qln(qcosh(lam)) - c
        return (a - b * qtanh(lam)) * (1 - e2) - 2 * e2 * n_l
    key = (a.lo, a.hi, b, c.lo, c.hi, lo, hi)      # the result depends only on these exact inputs
    if key not in _CRIT_CACHE:
        br = bisect_root(H, lo, hi, iters=150)
        assert br.hi - br.lo < Fraction(1, 10 ** 40), "critical point not bracketed tightly"
        _CRIT_CACHE[key] = br
    return _CRIT_CACHE[key]


def alpha_enclosure(t: Q) -> Q:
    """Certified enclosure of alpha_hyp = sup_{lam>0} g(lam)/ln 2, g = (lam t - ln cosh lam)/(1 - e^{-2 lam}).
    g is unimodal (Theorem II.2, proof of Part A).  For t <= 1/2 the supremum is the lam -> 0+ limit t/(2 ln 2)
    (Theorem II.2A(2)); for t > 1/2 it is attained at the unique critical point, bracketed by a certified sign change."""
    if t.hi <= Fraction(1, 2):
        return t / (2 * QLN2)
    assert t.lo > Fraction(1, 2)
    # H = n'D - nD' is positive just right of 0 when t > 1/2 (H(0) = H'(0) = 0, H''(0) = 2(2t - 1) > 0); halve the lower
    # endpoint until its sign is certified positive, so that the bracket contains the critical point even for t near 1/2.
    def H0(lam: Q) -> Q:
        e2 = qexp(-2 * lam)
        return (t - qtanh(lam)) * (1 - e2) - 2 * e2 * (lam * t - qln(qcosh(lam)))
    lo_b = Fraction(1, 1000)
    for _ in range(200):
        if H0(Q(lo_b)).lo > 0:
            break
        lo_b /= 2
    else:
        raise AssertionError("no certified positive value of H near 0")
    br = unimodal_critical_point(t, 1, Q(0), lo_b, Fraction(5))
    g = (br * t - qln(qcosh(br))) / (1 - qexp(-2 * br))
    return g / QLN2


# FP8 E4M3 from its definition (Micikevicius et al., arXiv:2209.05433, Table 1): 1 sign bit, 4 exponent bits with
# bias 7, 3 mantissa bits, subnormals at exponent field 0, only S.1111.111 is NaN (no infinities).
def fp8_e4m3_values() -> list:
    vals = []
    for e in range(16):
        for m in range(8):
            if e == 15 and m == 7:
                continue                                   # NaN
            v = Fraction(m, 8) * Fraction(2) ** (1 - 7) if e == 0 else (1 + Fraction(m, 8)) * Fraction(2) ** (e - 7)
            vals += [v, -v]
    return vals


def fp8_e4m3_lattice_exponent() -> int:
    vals = fp8_e4m3_values()
    assert max(vals) == 448 and min(v for v in vals if v > 0) == Fraction(1, 2 ** 9)   # Table 1 of Micikevicius et al.
    b = 0
    while any((v * 2 ** b).denominator != 1 for v in vals):
        b += 1
    return b


def _eta_float(beta: float, a: float, q: float) -> float:
    g = math.log2(math.cosh(q * beta)) / q - math.log2(math.cosh(beta))
    return ((1 - 1 / q) * a - g) / (2 - 1 / q)


def _golden_grid_argmax(f, lo: float, hi: float, scale: int) -> Fraction:
    """Golden-section search for the maximizer of a unimodal f on [lo, hi], then the best point of the 1/scale grid
    within 5 grid steps of it (float evaluation; the caller certifies the result in interval arithmetic)."""
    gr = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    c, d = b - gr * (b - a), a + gr * (b - a)
    for _ in range(200):
        if f(c) > f(d):
            b, d = d, c
            c = b - gr * (b - a)
        else:
            a, c = c, d
            d = a + gr * (b - a)
    x0 = round((a + b) / 2 * scale)
    best = max(range(x0 - 5, x0 + 6), key=lambda k: f(k / scale))
    return Fraction(best, scale)


def butterfly_counts(d: int) -> tuple[int, int, bool]:
    """Run the monotone butterfly o = K^{(x)d} v at d with rational weights, counting additions and multiplications,
    and compare with the dense product (exact)."""
    a, b = Fraction(3, 4), Fraction(1, 4)
    N = 1 << d
    v = [Fraction((7 * j) % 11 + 1, 3) for j in range(N)]
    x = list(v)
    adds = mults = 0
    for s in range(d):
        bit = 1 << s
        y = [Fraction(0)] * N
        for i in range(N):
            j = i ^ bit
            same, other = x[i], x[j]
            y[i] = a * same + b * other
            mults += 2
            adds += 1
        x = y
    dense = []
    for i in range(N):
        acc = Fraction(0)
        for j in range(N):
            h = bin(i ^ j).count("1")
            acc += a ** (d - h) * b ** h * v[j]
        dense.append(acc)
    return adds, mults, x == dense


_A10_CACHE: list = []


def _int_rank(rows: list) -> int:
    """Exact rank over Q of an integer matrix (fraction-free Bareiss elimination)."""
    a = [list(r) for r in rows]
    m, n = len(a), len(a[0])
    rank, prev, col = 0, 1, 0
    while rank < m and col < n:
        piv = next((i for i in range(rank, m) if a[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        a[rank], a[piv] = a[piv], a[rank]
        for i in range(rank + 1, m):
            for j in range(col + 1, n):
                a[i][j] = (a[i][j] * a[rank][col] - a[i][col] * a[rank][j]) // prev
            a[i][col] = 0
        prev = a[rank][col]
        rank += 1
        col += 1
    return rank


def a10_primary_ranks() -> tuple:
    """Section 7.1, Part II(a), on the 160 x 160 submatrix sampled by micro_test.py (its seeded sampling rule,
    re-implemented): exact rank of 2 A_10(0.5) (entries 2 cut - 1), and the exact rank of the integer stack
    [1...1; [cut=3]; [cut=5]], an upper bound for rank(ln A_10(0.5)) because ln A = -ln2 J + ln5 [cut=3] + 2 ln3 [cut=5].
    The paper's value 109 is asserted to equal this upper bound; the matching lower bound is certified by interval
    elimination in micro_test.py and verify_independent.py."""
    if _A10_CACHE:
        return _A10_CACHE[0]
    import random as _random
    rng = _random.Random(20261226)
    verts = list(range(10))
    ms = set()
    while len(ms) < 160:
        perm = verts[:]
        rng.shuffle(perm)
        ms.add(tuple(sorted((min(perm[2 * i], perm[2 * i + 1]), max(perm[2 * i], perm[2 * i + 1])) for i in range(5))))
    ms_l = sorted(ms)
    odd = [frozenset(c) for k in range(1, 10, 2) for c in itertools.combinations(verts, k)]
    rng.shuffle(odd)
    odd = odd[:160]
    cuts = [[sum(1 for (u, v) in M if (u in U) != (v in U)) for M in ms_l] for U in odd]
    rank_a = _int_rank([[2 * c - 1 for c in r] for r in cuts])
    stack = [[1] * 160] + [[1 if c == 3 else 0 for c in r] for r in cuts] + [[1 if c == 5 else 0 for c in r] for r in cuts]
    ub = _int_rank(stack)
    assert rank_a == 36 and ub == 109, (rank_a, ub)
    _A10_CACHE.append((rank_a, ub))
    return rank_a, ub


def independent_expected(metrics: dict) -> dict:
    exp: dict = {}
    # Part I
    C_gen = 16 * qexp(-Q(Fraction(3, 8)) * qln(Q(864)))
    exp["C_gen"] = rnd(C_gen, 10)
    # necessary condition M < (C_gen/4)^8 d^2 for exceeding 4Nd: (4/C_gen)^8 = 864^3/4^8 = 3^9/2, exactly
    m_nec = Fraction(864 ** 3, 4 ** 8)
    assert m_nec == Fraction(3 ** 9, 2)
    exp["M_denom_4d2_necessary"] = str(m_nec.numerator // m_nec.denominator) + "." + str(10 * (m_nec.numerator % m_nec.denominator) // m_nec.denominator)
    assert exp["M_denom_4d2_necessary"] == "9841.5" and Fraction(exp["M_denom_4d2_necessary"]) == m_nec
    lb_d = {}
    for d in (100, 101, 102, 103):
        lb_d[d] = C_gen * qpow(Q(d * d * (d - 1)), Q(Fraction(3, 4))) - 16
    assert all(lb_d[d].hi < 4 * d * d for d in (100, 101, 102)) and lb_d[103].lo > 4 * 103 * 103
    exp["lb_d100_M1"] = rnd(lb_d[100], 2)
    # rounded-up cache thresholds of Theorem I.1(1)-(2): roots of C_gen u^{1/4} - 16/u^2 = 3 (square case) and = 4
    # (N = d, d -> infinity), bracketed by certified sign changes; quoted rounded up (ceil) to 6 resp. 3 decimals
    for c_rhs, key_u, key_m in ((3, "u_3d2_crossover", "M_denom_3d2"), (4, "u_4d2_crossover", "M_denom_4d2")):
        root = bisect_root(lambda u: C_gen * qpow(u, Q(Fraction(1, 4))) - 16 / (u * u) - c_rhs, Fraction(20), Fraction(200))
        exp[key_u], exp[key_m] = rceil(root, 6), rceil(root * root, 3)
    assert (exp["u_3d2_crossover"], exp["M_denom_3d2"]) == ("32.046027", "1026.948")
    exp["A10_rank"], exp["ln_A10_rank"] = a10_primary_ranks()
    exp["d_min_N_eq_d_M1"] = 103
    t1 = []
    for N, d, M in THM1_PARAMS:
        lb = C_gen * (N // d) * qpow(Q(d * d * (d - 1)), Q(Fraction(3, 4))) / qpow(Q(M), Q(Fraction(1, 8))) - 16 * M
        sm = math.isqrt(M)
        t1.append({"N": N, "d": d, "M": M, "d_over_sqrtM": rnd(Fraction(d, sm), 1), "thm1_lb_norm": rnd(lb, 2),
                   "floor_4Nd": 4 * N * d, "ratio_over_4Nd": rnd(lb / (4 * N * d), 4),
                   "mausberg_nn1_over_4M_minus_M": rnd(Fraction(N * (N - 1), 4 * M) - M, 2),
                   "mausberg_thm11": rnd((Fraction(N * d) + Fraction(N * N, M)) / 32, 2)})
    exp["table_thm1"] = t1
    t2 = []
    for N, d, M in THM2_PARAMS:
        s = min(N, d * d)
        lb = Fraction(N * (N - 1) * s, 2 * M) - 2 * M
        assert lb.denominator == 1
        t2.append({"N": N, "d": d, "M": M, "M_over_d2": rnd(Fraction(M, d * d), 1), "s_min_N_d2": s,
                   "thm2_lb": int(lb), "floor_6Nd": 6 * N * d, "ratio_over_6Nd": rnd(lb / (6 * N * d), 2),
                   "std_1simp_lb": rnd(Fraction(N * (N - 1), 2 * M) - 2 * M, 2)})
    exp["table_thm2"] = t2

    # Part II: constant-beta table (q used is taken from the metrics; every value is recomputed AT it)
    tb = []
    rows_m = metrics["part2_conic_rank_monotone_io"]["table_beta"]
    assert [r["beta"] for r in rows_m] == BETAS
    for bs, rm in zip(BETAS, rows_m):
        b = Q(Fraction(bs))
        t = qtanh(b)
        p = (1 - t) / 2
        h = qh2(p)
        a_lo = alpha_enclosure(t)
        def eta_at(qq: Q) -> Q:
            return ((1 - 1 / qq) * a_lo - (qlog2(qcosh(qq * b)) / qq - qlog2(qcosh(b)))) / (2 - 1 / qq)
        # q is located independently (golden-section search on a float model of eta over q in [1.01, 4]), rounded to
        # the 1e-4 grid, and certified only as a local maximizer on that grid (against its two neighbours) in interval
        # arithmetic; q is not claimed optimal.  Its printed string must equal the one in exact_metrics.json.
        hq = Fraction(1, 10 ** 4)
        q_grid = _golden_grid_argmax(lambda x: _eta_float(float(Fraction(bs)), float((a_lo.lo + a_lo.hi) / 2), x), 1.01, 4.0, 10 ** 4)
        qd = Q(q_grid)
        eta_lo = eta_at(qd)
        assert eta_lo.lo > 0
        assert eta_lo.lo >= max(eta_at(qd - hq).hi, eta_at(qd + hq).hi), f"local grid maximizer of eta at beta={bs} not certified"
        q_str = f"{float(q_grid):.4f}"
        assert q_str == rm["q_used"], f"q_used={rm['q_used']} differs from the independently located maximizer {q_str} (beta={bs})"
        cw = 1 + h - 2 * qh2((1 - qsqrt(t)) / 2)
        assert cw.lo > Fraction(rm["alpha_hyp"]) + Fraction(5, 100000)
        tb.append({"beta": bs, "t": rnd(t, 4), "p": rnd(p, 4), "h2_p": rnd(h, 4), "alpha_hyp": rnd(a_lo, 4),
                   "single_write_exp": rnd(h + a_lo, 4), "splitk_eta": rnd(eta_lo, 4), "q_used": q_str,
                   "splitk_M_exp": rnd((1 - 1 / qd) / (2 - 1 / qd), 4), "signed_exp_shannon": rnd(1 - h, 4),
                   "wyner_CW": rnd(cw, 4)})
    exp["table_beta"] = tb

    # Part II: Theorem II.2B crossovers, directed rounding (LB down, UB up)
    eps, dl, u = Q(Fraction(1, 100)), Q(Fraction(1, 100)), Q(Fraction(126, 100))
    C = (1 + 2 * eps) / (1 - qexp(-u * u / 2) - dl - 10 * eps)
    lnC = qln(C)
    cross = {}
    for key, d, Bs in CROSS_PARAMS:
        B = Q(Fraction(Bs))
        beta = B * B / qsqrt(Q(d))
        theta = d * qtanh(beta) - u * qsqrt(Q(d))

        def lb_at(lam: Q) -> Q:
            r = qtanh(lam)
            return (lam * theta - d * qln(qcosh(lam)) - lnC) / (2 * r / (1 + r)) + qln(dl / 2)
        # lam* is the unique critical point of the unimodal bound (Theorem II.2, proof of Part A), bracketed here by a
        # certified sign change of its derivative; by unimodality it is the global maximizer.  The printed string
        # (13 decimals) must equal the one in exact_metrics.json.
        lam_br = unimodal_critical_point(theta, d, lnC, Fraction(1, 1000), Fraction(1, 10))
        lam_s = rnd(lam_br, 13)
        assert lam_s == metrics["part2_conic_rank_monotone_io"][key]["lam_opt"], \
            f"lam_opt={metrics['part2_conic_rank_monotone_io'][key]['lam_opt']} differs from the independently located {lam_s} ({key})"
        lb_c, lb_s = lb_at(qsqrt(2 * lnC / d)), lb_at(lam_br)
        assert lb_s.lo >= lb_c.lo
        s = qtanh(beta / 2)
        pb = s * s / (1 + s * s)
        lq = qln(1 - pb)
        cdf, k_found = Q(0), None
        for j in range(60):
            # log form keeps relative accuracy (Q rounds to an absolute 2^-230 grid)
            cdf = cdf + qexp(qln(Q(math.comb(d, j))) + j * qln(pb) + (d - j) * lq)
            tail = 1 - cdf
            if tail.hi <= Fraction(1, 10 ** 4):
                k_found = j
                break
            assert tail.lo > Fraction(1, 10 ** 4)
        ub = qln(Q(sum(math.comb(d, j) for j in range(k_found + 1))))
        assert lb_c.lo > ub.hi
        cross[key] = {"k_psd": k_found, "ln_rank_plus_lb_floor2": rfloor(lb_c, 2),
                      "ln_rank_plus_lb_opt_floor2": rfloor(lb_s, 2), "lam_opt": lam_s,
                      "ln_rank_psd_ub_ceil2": rceil(ub, 2)}
    exp["crossovers"] = cross
    adds, mults, exact = butterfly_counts(6)
    assert exact and mults == 2 * adds
    exp["butterfly_d6_additions"] = adds

    # Part III: Theorem III.1B table (exact) and Theorem III.6 GPU table with its own delta_P
    bc = []
    for N, S in [(1024, 32), (65536, 256), (1048576, 1024)]:
        w = N.bit_length() - 1
        t_lb = Fraction(5, 12) * (N // (S + 2)) * (N // 4 - 1)
        bc.append({"N": N, "S_bits": S, "T_bit_lb": t_lb.numerator // t_lb.denominator, "T_bit_lb_exact": rnd(t_lb, 2),
                   "input_bits_K_2Nw": 2 * N * w, "ratio_over_K_2Nw": rnd(t_lb / (2 * N * w), 2),
                   "input_bits_QKV_5Nw": 5 * N * w, "ratio_over_QKV_5Nw": rnd(t_lb / (5 * N * w), 2)})
    exp["bc_table"] = bc
    e2, e4 = qexp(Q(-18)), qexp(Q(-36))
    pdg = 1 / (1 + e2) ** 10
    dP = qsqrt((1 - pdg) ** 2 + (1 + e4) ** 10 / (1 + e2) ** 20 - pdg ** 2)
    assert Fraction(1, 10 ** 7) <= dP.lo and dP.hi < Fraction(1, 10 ** 6)
    exp["delta_P_N1024_a3"] = rnd(dP * 10 ** 7, 6) + "e-7"
    gpu = []
    b_e4m3 = fp8_e4m3_lattice_exponent()
    assert b_e4m3 == GPU_PARAMS[0][0]
    labels = [f"FP8 E4M3 values (all in 2^-{b_e4m3} Z, b={b_e4m3}) + INT8 wraparound (q=8)",
              "values in 2^-4 Z (b=4) + INT16 wraparound (q=16)", "values in 2^-4 Z (b=4) + INT32 wraparound (q=32)",
              "1-bit binary (b=0) + mod-2 wraparound (q=1)"]
    for (b, q, es), label in zip(GPU_PARAMS, labels):
        ee = Q(Fraction(es)) + dP
        om = 1 - ee * ee
        lb = om * 1024 * (q - qlog2(1 + ee / qsqrt(om))) / (q + b)
        c = qceil_int(lb)
        gpu.append({"format": label, "b": b, "q": q, "eps": es, "lb_exact_6dp": rnd(lb, 6), "lb_ceil": c,
                    "exact_pct_2dp": rnd(lb * 100 / 1024, 2) + "%", "ceil_pct_2dp": rnd(Fraction(c * 100, 1024), 2) + "%"})
    exp["gpu_table"] = gpu

    # Part IV: roots, c(1.268), and the polynomial-degree table (all five columns)
    c_tay = bisect_root(lambda c: c * (qln(c) - 1) - 1, Fraction(7, 2), Fraction(37, 10))
    c_cheb = bisect_root(lambda c: 1 + qsqrt(1 + c * c) - c * qasinh(c), Fraction(21, 10), Fraction(24, 10))
    exp["c_tay"], exp["c_cheb"], exp["c_ratio"] = rnd(c_tay, 10), rnd(c_cheb, 10), rnd(c_tay / c_cheb, 6)
    th = Q(Fraction(1268, 1000))
    c_low = th / qacosh((2 + th) / (2 - th))
    assert c_low.lo >= Fraction(58258285, 10 ** 8) and c_low.hi < Fraction(58258286, 10 ** 8)
    exp["c_low_theta1268_floor8"] = rfloor(c_low, 8)
    exp["c_low_theta1268_value12"] = rnd(c_low, 12)
    eps_t = Fraction(1, 10 ** 4)
    deg = []
    for R in DEG_RS:
        eR, emR = qexp(Q(R)), qexp(Q(-R))
        # exact Taylor degree: least p with max(|S_p(-R) - e^{-R}| e^R, |S_p(R) e^{-R} - 1|) <= eps; the maximum of the
        # relative error over [-R, R] is attained at an endpoint (Theorem IV.4, proof of (2))
        t_sum, term, p_ex = Fraction(1), Fraction(1), None
        t_pos, term_pos = Fraction(1), Fraction(1)
        for p in range(1, 400):
            term = term * (-R) / p
            t_sum += term
            term_pos = term_pos * R / p
            t_pos += term_pos
            vn, vp = (Q(t_sum) - emR).absval() * eR, (Q(t_pos) * emR - 1).absval()
            v = Q(max(vn.lo, vp.lo), max(vn.hi, vp.hi))
            if v.hi <= eps_t:
                p_ex = p
                break
            assert v.lo > eps_t
        # leading-term bound: least p >= max(1, R) with e^R R^{p+1}/(p+1)! <= eps
        p_1t = None
        for p in range(max(1, R), 400):
            v = eR * Fraction(R ** (p + 1), math.factorial(p + 1))
            if v.hi <= eps_t:
                p_1t = p
                break
            assert v.lo > eps_t
        # Chebyshev-Bessel: I_k(R) as exact partial sums; after the summed term t_M with ratio rho_M <= 1/2 the
        # remainder is <= t_M.  Beyond K = 170: sum_{k>=K} I_k(R) <= 2 (R/2)^K/K! exp(R^2/(4(K+1))).
        K = 170
        Is = []
        for k in range(K):
            h = Fraction(R, 2)
            tm = h ** k / math.factorial(k)
            s, m = Fraction(0), 0
            while True:
                s += tm
                rho = h * h / ((m + 1) * (m + k + 1))
                if rho <= Fraction(1, 2) and tm * rho < s / 10 ** 66:
                    Is.append(Q(s, s + tm))
                    break
                tm *= rho
                m += 1
        tailK = Q(0, 2 * Fraction(R, 2) ** K / math.factorial(K) * qexp(Q(Fraction(R * R, 4 * (K + 1)))).hi)
        p_ch = None
        for p in range(1, K - 1):
            tri = 2 * eR * (sum(Is[p + 1:], Q(0)) + tailK)
            if tri.hi <= eps_t:
                p_ch = p
                break
            assert tri.lo > eps_t
        ext = max(0, qceil_int(c_low * R - 3))
        deg.append({"R": R, "p_tay_exact": p_ex, "p_tay_first_term_ub": p_1t, "p_cheb": p_ch, "extremal_lb": ext})
    exp["deg_table"] = deg
    return exp


PINNED_METRICS_PAYLOAD_SHA256 = "d1ced0ff7b7d4f0b14c44cff7f939e5787ddcd0caec686724d03cb30e78a9d95"
METRICS_SHAPE_SHA256 = "69d815f0150ffe08436c216fe865e6744c04bcdbe221465a1d62015118fe321b"


def metrics_shape_sha(metrics: dict) -> str:
    """SHA-256 of the key tree of exact_metrics.json (every key, every list length; values replaced by 0)."""
    def shape(o):
        if isinstance(o, dict):
            return {k: shape(v) for k, v in sorted(o.items())}
        if isinstance(o, list):
            return [shape(x) for x in o]
        return 0
    body = {k: v for k, v in metrics.items() if k != "payload_sha256"}
    return hashlib.sha256(json.dumps(shape(body), separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()


def compare_metrics(metrics: dict, exp: dict) -> tuple:
    """Field-by-field comparison of exact_metrics.json with the independent recomputation.  Returns (number of field
    values compared with an independent recomputation, number of structural comparisons: the key tree hash, the row
    counts of the tables and the pinned payload hash)."""
    n = {"value": 0, "struct": 0}

    def eq(label, got, want, kind="value"):
        assert got == want, f"exact_metrics.json mismatch [{label}]: {got!r} != independent {want!r}"
        n[kind] += 1

    # no row or field may be added or deleted (a deleted row would otherwise escape the zip-based comparisons)
    eq("metrics key tree", metrics_shape_sha(metrics), METRICS_SHAPE_SHA256, "struct")

    m1, m2 = metrics["part1_analytic_jet"], metrics["part2_conic_rank_monotone_io"]
    m3, m4 = metrics["part3_rigidity_approx_quantized"], metrics["part4_streaming_kv"]
    eq("C_gen", m1["C_gen"], exp["C_gen"])
    eq("M_denom_4d2_necessary", m1["M_denom_4d2_necessary"], exp["M_denom_4d2_necessary"])
    eq("lb_d100_M1", m1["lb_d100_M1"], exp["lb_d100_M1"])
    for k in ("u_3d2_crossover", "M_denom_3d2", "u_4d2_crossover", "M_denom_4d2"):
        eq(k, m1[k], exp[k])
    eq("A10_rank", m2["A10_rank"], exp["A10_rank"])
    eq("ln_A10_rank", m2["ln_A10_rank"], exp["ln_A10_rank"])
    eq("d_min", m1["d_min_N_eq_d_M1"], exp["d_min_N_eq_d_M1"])
    eq("table_thm1 rows", len(m1["table_thm1"]), len(exp["table_thm1"]), "struct")
    for rm, re_ in zip(m1["table_thm1"], exp["table_thm1"]):
        for k, v in re_.items():
            eq(f"table_thm1[{re_['N']},{re_['M']}].{k}", rm[k], v)
    eq("table_thm2 rows", len(m1["table_thm2"]), len(exp["table_thm2"]), "struct")
    for rm, re_ in zip(m1["table_thm2"], exp["table_thm2"]):
        for k, v in re_.items():
            eq(f"table_thm2[{re_['N']},{re_['d']},{re_['M']}].{k}", rm[k], v)
    eq("table_beta rows", len(m2["table_beta"]), len(exp["table_beta"]), "struct")
    for rm, re_ in zip(m2["table_beta"], exp["table_beta"]):
        for k, v in re_.items():
            eq(f"table_beta[{re_['beta']}].{k}", rm[k], v)
    for key, v in exp["crossovers"].items():
        # one comparison per field of each crossover record (its key set is fixed by the key tree hash above)
        for fk, fv in v.items():
            eq(f"{key}.{fk}", m2[key][fk], fv)
    eq("butterfly_d6_additions", m2["butterfly_d6_additions"], exp["butterfly_d6_additions"])
    eq("bc_table rows", len(m3["bc_table"]), len(exp["bc_table"]), "struct")
    for rm, re_ in zip(m3["bc_table"], exp["bc_table"]):
        for k, v in re_.items():
            eq(f"bc_table[{re_['N']}].{k}", rm[k], v)
    eq("delta_P_N1024_a3", m3["delta_P_N1024_a3"], exp["delta_P_N1024_a3"])
    eq("gpu rows", len(m3["gpu_table_N1024"]), len(exp["gpu_table"]), "struct")
    for rm, re_ in zip(m3["gpu_table_N1024"], exp["gpu_table"]):
        for k, v in re_.items():
            eq(f"gpu[{re_['b']},{re_['q']}].{k}", rm[k], v)
    for k in ("c_tay", "c_cheb", "c_ratio", "c_low_theta1268_floor8", "c_low_theta1268_value12"):
        eq(k, m4[k], exp[k])
    eq("deg rows", len(m4["deg_table_eps1e_4"]), len(exp["deg_table"]), "struct")
    for rm, re_ in zip(m4["deg_table_eps1e_4"], exp["deg_table"]):
        for k, v in re_.items():
            eq(f"deg_table[R={re_['R']}].{k}", rm[k], v)
    # every other field (including simulation output that is not recomputed here) is pinned by the payload hash that the
    # primary verifier micro_test.py prints for this release; the hash stored in the file and quoted in the prose is not
    # trusted for this, since it can be recomputed after a change
    body = {k: v for k, v in metrics.items() if k != "payload_sha256"}
    eq("payload hash pinned to the primary verifier",
       hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest(),
       PINNED_METRICS_PAYLOAD_SHA256, "struct")
    return n["value"], n["struct"]


def payload_ok(metrics: dict) -> bool:
    body = {k: v for k, v in metrics.items() if k != "payload_sha256"}
    canon = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(canon).hexdigest() == metrics["payload_sha256"]


def rehash(metrics: dict) -> dict:
    body = {k: v for k, v in metrics.items() if k != "payload_sha256"}
    body["payload_sha256"] = hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    return body


# ---------------------------------------------------------------------------
# 2. Boundary and excluded-case assertions
# ---------------------------------------------------------------------------

def check_boundaries() -> int:
    checks = 0
    # alpha_hyp just above t = 1/2: the critical point is close to 0, and the enclosure must still bracket it.  The
    # supremum is at least the lam -> 0+ limit t/(2 ln 2) = 0.36074589...
    t5001 = Q(Fraction(5001, 10000))
    a5001 = alpha_enclosure(t5001)
    lim5001 = t5001 / (2 * QLN2)
    assert a5001.lo >= lim5001.lo - Fraction(1, 10 ** 30) and a5001.lo > Fraction(36074588, 10 ** 8), a5001
    assert a5001.hi - a5001.lo < Fraction(1, 10 ** 20)
    checks += 1
    for L in range(0, 17):
        u, v = 1 + L, 1 + 16 - L
        assert u * u * v <= 864
        if L == 11:
            assert u * u * v == 864
        checks += 1
    for M in (1, 2, 7, 64):
        for Lam in (1, M, 2 * M, 4 * M, 16 * M):
            assert (2 * M + Lam) ** 2 - 8 * M * Lam == (Lam - 2 * M) ** 2 >= 0
            checks += 1
    assert Fraction(4, 400) == Fraction(1, 100)
    checks += 1
    h2_011 = qh2(Q(Fraction(11, 100)))
    assert h2_011.hi < Fraction(1, 2)
    checks += 1
    for w in range(1, 129):
        d_req = -((-22 * w) // 100)
        assert sum(math.comb(2 * w - 1, j) for j in range(max(0, d_req - 1))) < (1 << w)
        checks += 1
    # Theorem III.1B: 16^{-1.539} < 0.0141 (and > 0.014, so the old 0.014 margin was wrong)
    c16 = qpow(Q(16), Q(Fraction(-1539, 1000)))
    assert Fraction(14, 1000) < c16.lo and c16.hi < Fraction(141, 10000)
    checks += 1
    for M in range(1, 200):
        lhs = 13 * M * (M + 1) * (M + 2) + 12 * M
        assert lhs <= 90 * M ** 3 and (M != 1 or lhs == 90)
        checks += 1
    for eps_n in (1, 100, 500, 800, 1000):           # eps = eps_n / 10^4 in (0, 0.10]
        e = Fraction(eps_n, 10 ** 4)
        u_lo = min(Fraction(1), 20 * e)
        assert qtanh(Q(u_lo / 2)).lo > 2 * e
        checks += 1
    for num in range(1, 26):
        e = Fraction(num, 100)
        diff = (1 - e) * (1 + 4 * e + 8 * e * e) - (1 + e)
        assert diff == 2 * e * (1 + 2 * e - 4 * e * e) > 0
        checks += 1
    # Wyner common-information exponent exceeds the hypercontractive nonnegative-rank exponent at beta = 0.5
    t5 = qtanh(Q(Fraction(1, 2)))
    assert (1 + qh2((1 - t5) / 2) - 2 * qh2((1 - qsqrt(t5)) / 2)).lo > (t5 / (2 * QLN2)).hi
    checks += 1
    return checks


# ---------------------------------------------------------------------------
# 3. Deliberate stress mutations
# ---------------------------------------------------------------------------

def run_stress_mutations(metrics: dict, exp: dict) -> tuple[int, int]:
    def m1_corrupt_amgm():
        assert 12 * 12 * 6 <= 800

    def m2_corrupt_d100_crossover():
        C = 16 * qexp(-Q(Fraction(3, 8)) * qln(Q(864)))
        assert (C * qpow(Q(100 * 100 * 99), Q(Fraction(3, 4))) - 16).lo > 40000

    def m3_corrupt_order22_rank():
        M = [[1, 0, 0], [0, 2, 0], [0, 0, 1]]
        assert M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) == 0

    def m4_corrupt_wyner_below_alpha():
        # False claim: the Wyner exponent C_W(p) does not exceed alpha_hyp at beta = 0.5 (0.5708 vs 0.3333)
        t = qtanh(Q(Fraction(1, 2)))
        cw = 1 + qh2((1 - t) / 2) - 2 * qh2((1 - qsqrt(t)) / 2)
        assert cw.hi <= (t / (2 * QLN2)).lo

    def m5_corrupt_clow_upward():
        # False claim: c(1.268) >= 0.58258286 (true value 0.5825828593)
        th = Q(Fraction(1268, 1000))
        assert (th / qacosh((2 + th) / (2 - th))).lo >= Fraction(58258286, 10 ** 8)

    def m6_corrupt_varshamov_012():
        assert qh2(Q(Fraction(12, 100))).hi < Fraction(1, 2)

    def m7_corrupt_batcher_89():
        assert 13 * 1 * 2 * 3 + 12 * 1 <= 89

    def m8_corrupt_gpu_rank_drop_denom():
        ep = Q(Fraction(1, 4))
        om = 1 - ep * ep
        assert (om * 2 * (1 - qlog2(1 + ep / qsqrt(om)))).hi <= 1

    def m9_corrupt_n1_attention_lb():
        assert (200 - 1).bit_length() >= 2000

    def m10_corrupt_spherical_cap_e085():
        e = Fraction(85, 100)
        assert 1 + 4 * e + 8 * e * e > (1 + e) / (1 - e)

    def m11_corrupt_cheb_slope_20():
        c = Q(2)
        assert (1 + qsqrt(1 + c * c) - c * qasinh(c)).hi <= 0

    def m12_corrupt_metrics_payload_hash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part1_analytic_jet"]["d_min_N_eq_d_M1"] = 100
        assert payload_ok(tampered)

    def m13_taylor_degrees_corrupt_rehash():
        tampered = json.loads(json.dumps(metrics))
        for row in tampered["part4_streaming_kv"]["deg_table_eps1e_4"]:
            row["p_tay_exact"] = 1
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, exp)

    def m14_delta_P_corrupt_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part3_rigidity_approx_quantized"]["delta_P_N1024_a3"] = "1.597335e-7"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, exp)

    def m15_table3_floor_corrupt_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part1_analytic_jet"]["table_thm2"][0]["floor_6Nd"] = 1
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, exp)

    def m16_lam_opt_shift_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part2_conic_rank_monotone_io"]["crossover_B2_d30000"]["lam_opt"] = "0.007581"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m17_q_used_shift_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part2_conic_rank_monotone_io"]["table_beta"][2]["q_used"] = "1.4842"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m18_delete_bc_row_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part3_rigidity_approx_quantized"]["bc_table"].pop()
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, exp)

    def m19_delete_scalar_rehash():
        tampered = json.loads(json.dumps(metrics))
        del tampered["part4_streaming_kv"]["c_diff"]
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, exp)

    def m20_lam_opt_extra_digit_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part2_conic_rank_monotone_io"]["crossover_B2_d30000"]["lam_opt"] = "0.0075714"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m21_q_used_extra_digits_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part2_conic_rank_monotone_io"]["table_beta"][2]["q_used"] = "1.474201"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m23_fp8_format_label_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part3_rigidity_approx_quantized"]["gpu_table_N1024"][0]["format"] = \
            "FP8 E5M2 values (all in 2^-9 Z, b=9) + INT8 wraparound (q=8)"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m24_alpha_hyp_beta15_shift_rehash():
        tampered = json.loads(json.dumps(metrics))
        row = tampered["part2_conic_rank_monotone_io"]["table_beta"][6]
        assert row["beta"] == "1.5"
        row["alpha_hyp"] = "0.7867"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m25_M_denom_necessary_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part1_analytic_jet"]["M_denom_4d2_necessary"] = "1.0"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m27_M_denom_3d2_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part1_analytic_jet"]["M_denom_3d2"] = "1.0"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m28_ln_A10_rank_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part2_conic_rank_monotone_io"]["ln_A10_rank"] = 1
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m29_four_unrecomputed_fields_rehash():
        # four fields at once, with the payload hash recomputed (fields that an earlier version did not recompute)
        tampered = json.loads(json.dumps(metrics))
        p1_, p3_ = tampered["part1_analytic_jet"], tampered["part3_rigidity_approx_quantized"]
        p1_["u_4d2_asymptotic"] = "99.204326"
        p3_["e4m3_lattice_exponent_b"] = 3
        p3_["explicit_2x2_b1_q1_lb"] = "5.112"
        tampered["part4_streaming_kv"]["killed_pair_excess"] = "1.0"
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    def m26_bisection_without_sign_change():
        # a bracket on which the function has no sign change must be refused (the earlier code returned a bogus
        # enclosure near -2.6062 for alpha_hyp at t = 0.5001 by bisecting such a bracket)
        bisect_root(lambda lam: lam + 1, Fraction(1, 1000), Fraction(5))

    def m22_butterfly_768_rehash():
        tampered = json.loads(json.dumps(metrics))
        tampered["part2_conic_rank_monotone_io"]["butterfly_d6_additions"] = 768
        tampered = rehash(tampered)
        assert payload_ok(tampered)
        compare_metrics(tampered, independent_expected(tampered))

    mutations = [
        m1_corrupt_amgm, m2_corrupt_d100_crossover, m3_corrupt_order22_rank, m4_corrupt_wyner_below_alpha,
        m5_corrupt_clow_upward, m6_corrupt_varshamov_012, m7_corrupt_batcher_89, m8_corrupt_gpu_rank_drop_denom,
        m9_corrupt_n1_attention_lb, m10_corrupt_spherical_cap_e085, m11_corrupt_cheb_slope_20,
        m12_corrupt_metrics_payload_hash, m13_taylor_degrees_corrupt_rehash, m14_delta_P_corrupt_rehash,
        m15_table3_floor_corrupt_rehash, m16_lam_opt_shift_rehash, m17_q_used_shift_rehash,
        m18_delete_bc_row_rehash, m19_delete_scalar_rehash, m20_lam_opt_extra_digit_rehash,
        m21_q_used_extra_digits_rehash, m22_butterfly_768_rehash, m23_fp8_format_label_rehash,
        m24_alpha_hyp_beta15_shift_rehash, m25_M_denom_necessary_rehash, m26_bisection_without_sign_change,
        m27_M_denom_3d2_rehash, m28_ln_A10_rank_rehash, m29_four_unrecomputed_fields_rehash,
    ]
    killed = 0
    for fn in mutations:
        try:
            fn()
        except AssertionError:
            killed += 1
        else:
            raise AssertionError(f"Stress mutation survived: {fn.__name__}")
    assert killed == len(mutations)
    return killed, len(mutations)


def check_optimized_refusal() -> int:
    scripts = [
        HERE / "micro_test.py",
        HERE / "verify_independent.py",
        HERE / "checks" / "recheck_parts12.py",
        HERE / "checks" / "recheck_parts34.py",
        HERE / "stress.py",
    ]
    refused = 0
    for sp in scripts:
        assert sp.is_file(), f"Missing packaged verifier: {sp}"
        r = subprocess.run([sys.executable, "-O", str(sp)], capture_output=True, text=True, timeout=30)
        assert r.returncode != 0, f"{sp.name} did NOT refuse -O (exit 0)"
        out = (r.stdout + r.stderr).lower()
        assert "refuse" in out or "assertion" in out or "-o" in out or "__debug__" in out, (
            f"Unexpected -O output from {sp.name}: {out!r}"
        )
        refused += 1
    assert refused == 5
    return refused


def main() -> int:
    metrics = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
    assert payload_ok(metrics), "exact_metrics.json payload_sha256 mismatch"
    exp = independent_expected(metrics)
    n_val, n_struct = compare_metrics(metrics, exp)
    n_bnd = check_boundaries()
    n_mut, n_tot = run_stress_mutations(metrics, exp)
    n_opt = check_optimized_refusal()
    print(
        f"STRESS_VERIFY: OK ({n_val} metric values compared with independent recomputations, plus {n_struct} structural "
        f"comparisons: key tree, table row counts, pinned payload hash; {n_bnd} boundary checks, "
        f"{n_mut}/{n_tot} stress mutations rejected, {n_opt}/5 -O refusals verified)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
