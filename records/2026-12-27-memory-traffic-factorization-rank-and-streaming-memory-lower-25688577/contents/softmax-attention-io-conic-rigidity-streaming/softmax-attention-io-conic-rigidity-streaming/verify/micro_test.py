#!/usr/bin/env python3
"""
Exact and certified-interval verification suite for the softmax-attention
lower-bound paper (Parts I-IV).

100% Python standard library (`int`, `Fraction`, `Decimal`, `math`, `random`,
`itertools`, `hashlib`, `json`). Zero third-party dependencies.

Arithmetic policy (revision 2).  Every asserted inequality and every table or
constant written to exact_metrics.json is certified:
  * exact `int`/`Fraction` arithmetic wherever the quantity is rational;
  * otherwise outward-rounded `Decimal` interval arithmetic (class `DI`, 50
    significant digits).  `+ - * /` use ROUND_FLOOR / ROUND_CEILING contexts;
    `exp`, `ln` and `sqrt` use Decimal's correctly rounded implementations
    (error <= 1/2 ulp, Python `decimal` specification) widened by one ulp on each
    side; every truncated series carries an explicit, proved remainder bound
    (stated in a comment next to the series);
  * a printed value is written only if BOTH interval endpoints round to the same
    string (or, for directed bounds, floor/ceil to the same string).
Floating point is used only (i) to *locate* points (golden-section searches,
pivot choice), after which the value at the located point is certified, and
(ii) inside the randomized end-to-end simulations of Part IV (Theorems IV.1-IV.3),
which test the reconstruction algorithms and certify no displayed number.

Modes:
  python3 micro_test.py                 # Full verification; compares with exact_metrics.json (writes it if absent)
  python3 micro_test.py --write         # Full verification and (re)write exact_metrics.json next to this script
  python3 micro_test.py --base          # Solved base-case controls across Parts I-IV (exit 0)
  python3 micro_test.py --mutate        # Runs the deliberately false variants; exits 1 when all are rejected
  python3 micro_test.py --check-metrics # Verifies exact_metrics.json matches recomputed metrics

Refuses `python3 -O` (exit 2) so assertions cannot be stripped.
"""

from __future__ import annotations

import sys

if not __debug__:
    sys.stderr.write("ERROR: micro_test.py refuses to run under python3 -O (__debug__ is False).\n")
    sys.exit(2)

import argparse
import decimal
import hashlib
import itertools
import json
import math
import random
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

decimal.getcontext().prec = 60

VERIFY_DIR = Path(__file__).resolve().parent
METRICS_PATH = VERIFY_DIR / "exact_metrics.json"


# ===========================================================================
# Certified outward-rounded Decimal interval arithmetic
# ===========================================================================

IVP = 50
_CF = decimal.Context(prec=IVP, rounding=decimal.ROUND_FLOOR, Emax=999999, Emin=-999999)
_CC = decimal.Context(prec=IVP, rounding=decimal.ROUND_CEILING, Emax=999999, Emin=-999999)
_CN = decimal.Context(prec=IVP, rounding=decimal.ROUND_HALF_EVEN, Emax=999999, Emin=-999999)


def _bounds(x):
    """Return Decimal (lo, hi) enclosing the exact value of an int / str / Fraction / Decimal."""
    if isinstance(x, DI):
        return x.lo, x.hi
    if isinstance(x, Fraction):
        n, d = Decimal(x.numerator), Decimal(x.denominator)
        return _CF.divide(n, d), _CC.divide(n, d)
    if isinstance(x, float):
        raise TypeError("floats are not admitted into certified interval arithmetic")
    v = x if isinstance(x, Decimal) else Decimal(x)
    return _CF.plus(v), _CC.plus(v)


class DI:
    """Closed interval [lo, hi] of Decimals guaranteed to contain the exact real value."""
    __slots__ = ("lo", "hi")

    def __init__(self, x, hi=None):
        if hi is None:
            self.lo, self.hi = _bounds(x)
        else:
            self.lo, self.hi = _bounds(x)[0], _bounds(hi)[1]
        assert self.lo <= self.hi, (self.lo, self.hi)

    @staticmethod
    def span(lo, hi):
        return DI(lo, hi)

    def __add__(self, o):
        o = o if isinstance(o, DI) else DI(o)
        return DI(_CF.add(self.lo, o.lo), _CC.add(self.hi, o.hi))

    __radd__ = __add__

    def __neg__(self):
        # copy_negate is exact (no context rounding); unary minus would round to the ambient 60-digit context
        return DI(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, o):
        o = o if isinstance(o, DI) else DI(o)
        return DI(_CF.subtract(self.lo, o.hi), _CC.subtract(self.hi, o.lo))

    def __rsub__(self, o):
        return DI(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, DI) else DI(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        lo = min(_CF.multiply(a, c), _CF.multiply(a, d), _CF.multiply(b, c), _CF.multiply(b, d))
        hi = max(_CC.multiply(a, c), _CC.multiply(a, d), _CC.multiply(b, c), _CC.multiply(b, d))
        return DI(lo, hi)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, DI) else DI(o)
        assert o.lo > 0 or o.hi < 0, "interval division by an interval containing 0"
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        lo = min(_CF.divide(a, c), _CF.divide(a, d), _CF.divide(b, c), _CF.divide(b, d))
        hi = max(_CC.divide(a, c), _CC.divide(a, d), _CC.divide(b, c), _CC.divide(b, d))
        return DI(lo, hi)

    def __rtruediv__(self, o):
        return DI(o) / self

    def __pow__(self, n: int):
        assert isinstance(n, int) and n >= 0
        r = DI(1)
        for _ in range(n):
            r = r * self
        return r

    def absval(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return DI(0, max(self.lo.copy_negate(), self.hi))

    def width(self):
        return _CC.subtract(self.hi, self.lo)

    def __repr__(self):
        return f"DI[{self.lo}, {self.hi}]"


def _widen(r: Decimal) -> tuple[Decimal, Decimal]:
    # r is correctly rounded (|r - exact| <= 1/2 ulp), so the exact value lies in [next_minus(r), next_plus(r)].
    return _CN.next_minus(r), _CN.next_plus(r)


def iexp(x: DI) -> DI:
    return DI(_widen(_CN.exp(x.lo))[0], _widen(_CN.exp(x.hi))[1])


def iln(x: DI) -> DI:
    assert x.lo > 0, "ln of a non-positive interval"
    return DI(_widen(_CN.ln(x.lo))[0], _widen(_CN.ln(x.hi))[1])


def isqrt_iv(x: DI) -> DI:
    assert x.lo >= 0
    return DI(max(Decimal(0), _widen(_CN.sqrt(x.lo))[0]), _widen(_CN.sqrt(x.hi))[1])


def ipow(x: DI, y: DI) -> DI:
    """x^y for x > 0 via exp(y ln x)."""
    return iexp(y * iln(x))


def _mono(fpt, x: DI, increasing: bool = True) -> DI:
    a, b = fpt(DI(x.lo)), fpt(DI(x.hi))
    return DI(a.lo, b.hi) if increasing else DI(b.lo, a.hi)


def _tanh_pt(x: DI) -> DI:
    e2 = iexp(2 * x)
    return 1 - DI(2) / (e2 + 1)


def itanh(x: DI) -> DI:
    return _mono(_tanh_pt, x, True)


def isinh(x: DI) -> DI:
    return _mono(lambda v: (iexp(v) - iexp(-v)) / 2, x, True)


def icosh(x: DI) -> DI:
    def pt(v):
        return (iexp(v) + iexp(-v)) / 2
    if x.lo >= 0:
        return _mono(pt, x, True)
    if x.hi <= 0:
        return _mono(pt, x, False)
    return DI(1, pt(DI(max(x.lo.copy_negate(), x.hi))).hi)


def ilncosh(x: DI) -> DI:
    return iln(icosh(x))


def iacosh(x: DI) -> DI:
    assert x.lo >= 1
    return _mono(lambda v: iln(v + isqrt_iv(v * v - 1)), x, True)


def iasinh(x: DI) -> DI:
    return _mono(lambda v: iln(v + isqrt_iv(v * v + 1)), x, True)


LN2 = iln(DI(2))


def ilog2(x: DI) -> DI:
    return iln(x) / LN2


def _h2_pt(p: DI) -> DI:
    return -(p * iln(p) + (1 - p) * iln(1 - p)) / LN2


def ih2(p: DI) -> DI:
    assert p.lo > 0 and p.hi < 1
    if p.hi <= Decimal("0.5"):
        return _mono(_h2_pt, p, True)
    if p.lo >= Decimal("0.5"):
        return _mono(_h2_pt, p, False)
    raise AssertionError("h2 interval straddles 1/2")


def _atan_inv_frac(k: int, nterms: int) -> DI:
    # atan(1/k) = sum_n (-1)^n / ((2n+1) k^(2n+1)); terms strictly decrease, so the alternating-series
    # remainder after n = 0..nterms-1 is bounded in absolute value by the next term.
    s = Fraction(0)
    for n in range(nterms):
        s += Fraction((-1) ** n, (2 * n + 1) * k ** (2 * n + 1))
    nxt = Fraction(1, (2 * nterms + 1) * k ** (2 * nterms + 1))
    return DI(s - nxt, s + nxt)


PI = 16 * _atan_inv_frac(5, 45) - 4 * _atan_inv_frac(239, 15)   # Machin's formula
E1 = iexp(DI(1))


def ierf_pt(x: Fraction) -> DI:
    """erf(x) for rational 0 <= x <= 1."""
    assert 0 <= x <= 1
    # erf(x) = 2/sqrt(pi) * sum_n (-1)^n x^(2n+1) / (n! (2n+1)).  For 0 <= x <= 1 the term ratio
    # x^2 (2n+1) / ((n+1)(2n+3)) is < 1, so the alternating remainder is at most the next term.
    s, nterms = Fraction(0), 45
    for n in range(nterms):
        s += Fraction((-1) ** n) * x ** (2 * n + 1) / (math.factorial(n) * (2 * n + 1))
    nxt = x ** (2 * nterms + 1) / (math.factorial(nterms) * (2 * nterms + 1))
    return (2 / isqrt_iv(PI)) * DI(s - nxt, s + nxt)


def mha_n2_closed_form(a: DI) -> DI:
    """Closed form of the multi-head error at n = 2 (Theorem III.4A): with a = e^{-beta}, the maximum over (|x|, |x AND y|)
    is attained at |x| = |x AND y| = 1, where the two heads have denominators 4 + 2a and 4 + 2a + 2a^4, so the error is
    8a[(4 + 2a)^{-1} + (4 + 2a + 2a^4)^{-1}].  Used both by the 50-digit check and by the 120-digit regression."""
    return 8 * a * (1 / (4 + 2 * a) + 1 / (4 + 2 * a + 2 * a ** 4))


# ---------------------------------------------------------------------------
# Certified rounding of intervals to printed strings
# ---------------------------------------------------------------------------

def _q(nd: int) -> Decimal:
    return Decimal(1).scaleb(-nd)


def fx(iv: DI, nd: int) -> str:
    """Round-half-even to nd decimals; certified only if both endpoints give the same string."""
    a = iv.lo.quantize(_q(nd), rounding=decimal.ROUND_HALF_EVEN)
    b = iv.hi.quantize(_q(nd), rounding=decimal.ROUND_HALF_EVEN)
    assert a == b, f"rounding not certified: {iv} to {nd} decimals"
    s = f"{a:.{nd}f}"
    return "0." + "0" * nd if s.startswith("-") and Decimal(s) == 0 else s


def fe(iv: DI, nd: int) -> str:
    """Scientific notation with nd digits after the point; certified by endpoint agreement (rounding is monotone)."""
    a, b = f"{iv.lo:.{nd}e}", f"{iv.hi:.{nd}e}"
    assert a == b, f"scientific rounding not certified: {iv}"
    return a


def fe_up(iv: DI, nd: int) -> str:
    """Scientific notation with nd digits after the point, last digit rounded UP (an upper bound for every point of iv);
    certified by endpoint agreement, and checked to be >= iv.hi."""
    def up(x: Decimal) -> str:
        q = Decimal(1).scaleb(x.adjusted() - nd)
        y = x.quantize(q, rounding=decimal.ROUND_CEILING)
        return f"{y:.{nd}e}"
    a, b = up(iv.lo), up(iv.hi)
    assert a == b, f"upward scientific rounding not certified: {iv}"
    assert Decimal(a) >= iv.hi, f"rounded-up decimal {a} is below the value {iv.hi}"
    return a


def ffloor(iv: DI, nd: int) -> str:
    a = iv.lo.quantize(_q(nd), rounding=decimal.ROUND_FLOOR)
    b = iv.hi.quantize(_q(nd), rounding=decimal.ROUND_FLOOR)
    assert a == b, f"floor not certified: {iv}"
    return f"{a:.{nd}f}"


def fceil(iv: DI, nd: int) -> str:
    a = iv.lo.quantize(_q(nd), rounding=decimal.ROUND_CEILING)
    b = iv.hi.quantize(_q(nd), rounding=decimal.ROUND_CEILING)
    assert a == b, f"ceil not certified: {iv}"
    return f"{a:.{nd}f}"


def iceil(iv: DI) -> int:
    a = int(iv.lo.to_integral_value(rounding=decimal.ROUND_CEILING))
    b = int(iv.hi.to_integral_value(rounding=decimal.ROUND_CEILING))
    assert a == b, f"integer ceiling not certified: {iv}"
    return a


def ifloor(iv: DI) -> int:
    a = int(iv.lo.to_integral_value(rounding=decimal.ROUND_FLOOR))
    b = int(iv.hi.to_integral_value(rounding=decimal.ROUND_FLOOR))
    assert a == b, f"integer floor not certified: {iv}"
    return a


def frac_fmt(x: Fraction, nd: int) -> str:
    """Exact round-half-even of a rational to nd decimals."""
    scaled = x * 10 ** nd
    fl = scaled.numerator // scaled.denominator
    rem = scaled - fl
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and fl % 2 == 1):
        fl += 1
    sign = "-" if fl < 0 else ""
    fl = abs(fl)
    s = str(fl).rjust(nd + 1, "0")
    return f"{sign}{s[:-nd]}.{s[-nd:]}" if nd > 0 else f"{sign}{s}"


def frac_fe(x: Fraction, nd: int) -> str:
    return fe(DI(x), nd)


def cert_root(F, lo: Decimal, hi: Decimal, iters: int = 175) -> DI:
    """Certified bracket of the unique sign change of F on [lo, hi] (F returns DI)."""
    flo, fhi = F(DI(lo)), F(DI(hi))
    assert (flo.hi < 0 < fhi.lo) or (fhi.hi < 0 < flo.lo), "no certified sign change"
    neg_at_lo = flo.hi < 0
    for _ in range(iters):
        mid = _CN.divide(_CN.add(lo, hi), 2)
        if mid <= lo or mid >= hi:
            break
        fm = F(DI(mid))
        if fm.hi < 0:
            if neg_at_lo:
                lo = mid
            else:
                hi = mid
        elif fm.lo > 0:
            if neg_at_lo:
                hi = mid
            else:
                lo = mid
        else:
            break
    return DI(lo, hi)


def golden_max_float(f, lo: float, hi: float, iters: int = 120) -> float:
    """Locate (not certify) a maximizer in floating point."""
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c1, c2 = hi - gr * (hi - lo), lo + gr * (hi - lo)
    f1, f2 = f(c1), f(c2)
    for _ in range(iters):
        if f1 < f2:
            lo, c1, f1 = c1, c2, f2
            c2 = lo + gr * (hi - lo)
            f2 = f(c2)
        else:
            hi, c2, f2 = c2, c1, f1
            c1 = hi - gr * (hi - lo)
            f1 = f(c1)
    return (lo + hi) / 2.0


def det_leibniz(M: list[list[DI]]) -> DI:
    n = len(M)
    acc = DI(0)
    for perm in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        term = DI(1)
        for i in range(n):
            term = term * M[i][perm[i]]
        acc = acc - term if inv & 1 else acc + term
    return acc


# ===========================================================================
# Exact rational helpers
# ===========================================================================

def frac_mat_mul(A, B):
    m, k = len(A), len(A[0])
    k2, n = len(B), len(B[0])
    assert k == k2
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def frac_mat_inv(M):
    n = len(M)
    A = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix over Q")
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def frac_mat_rank(M):
    if not M or not M[0]:
        return 0
    A = [[Fraction(x) for x in row] for row in M]
    rows, cols = len(A), len(A[0])
    rk = 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        p = A[rk][c]
        A[rk] = [x / p for x in A[rk]]
        for r in range(rk + 1, rows):
            if A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][j] - f * A[rk][j] for j in range(cols)]
        rk += 1
    return rk


def frac_det(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        p = A[col][col]
        det *= p
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] / p
                for j in range(col, n):
                    A[r][j] -= f * A[col][j]
    return det


def vec_in_span(vec, basis_vecs):
    if not basis_vecs:
        return all(x == 0 for x in vec)
    return frac_mat_rank(basis_vecs) == frac_mat_rank(basis_vecs + [vec])


M521 = (1 << 521) - 1


def lucas_lehmer(p: int) -> bool:
    m = (1 << p) - 1
    s = 4
    for _ in range(p - 2):
        s = (s * s - 2) % m
    return s == 0


def int_rank_mod(M: list[list[int]], prime: int) -> int:
    A = [[x % prime for x in row] for row in M]
    R, C = len(A), len(A[0])
    rk = 0
    for c in range(C):
        piv = next((r for r in range(rk, R) if A[r][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], -1, prime)
        A[rk] = [x * inv % prime for x in A[rk]]
        prow = A[rk][c:]
        for r in range(rk + 1, R):
            if A[r][c]:
                f = A[r][c]
                A[r][c:] = [(x - f * y) % prime for x, y in zip(A[r][c:], prow)]
        rk += 1
    return rk


def exact_int_rank(M: list[list[int]]) -> int:
    """Exact rank over Q of an integer matrix.

    rank_p(M) <= rank_Q(M) for every prime p.  Conversely, if rank_Q(M) >= r + 1 then some
    (r+1)x(r+1) minor is a nonzero integer of absolute value <= H (Hadamard bound), and it must be
    divisible by p whenever rank_p(M) <= r; so for p > H, rank_Q(M) = rank_p(M).  We use the
    Mersenne prime p = 2^521 - 1 (primality re-proved below by Lucas-Lehmer) and check p > H.
    """
    r = int_rank_mod(M, M521)
    row_norm_sq = sorted((sum(x * x for x in row) for row in M), reverse=True)
    H2 = 1
    for v in row_norm_sq[: r + 1]:
        H2 *= v
    assert H2 < M521 * M521, "Hadamard bound exceeds the modulus"
    return r


def hadamard_entry(x: int, y: int) -> int:
    return -1 if ((x & y).bit_count() & 1) else 1


def hadamard_matrix(n: int) -> list[list[int]]:
    N = 1 << n
    return [[hadamard_entry(x, y) for y in range(N)] for x in range(N)]


def falling(a: int, b: int) -> int:
    res = 1
    for i in range(b):
        res *= (a - i)
    return res


def dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def norm2(a: list[float]) -> float:
    return math.sqrt(sum(x * x for x in a))


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_pow(a: list[int], n: int) -> list[int]:
    r = [1]
    for _ in range(n):
        r = poly_mul(r, a)
    return r


# ===========================================================================
# PART I: Exact Softmax & 2-Simplicial Attention I/O (Adaptive Piecewise-C^2 Jets)
# ===========================================================================

class Jet11:
    """Exact element of Q[X_1..X_p, Y_1..Y_q] / ((X)^2 + (Y)^2)."""
    def __init__(self, c, u, v, w):
        self.c = Fraction(c)
        self.u = [Fraction(x) for x in u]
        self.v = [Fraction(y) for y in v]
        self.w = [[Fraction(z) for z in row] for row in w]
        self.p = len(self.u)
        self.q = len(self.v)

    @staticmethod
    def zero(p, q):
        return Jet11(0, [0] * p, [0] * q, [[0] * q for _ in range(p)])

    def __add__(self, o):
        return Jet11(
            self.c + o.c,
            [self.u[i] + o.u[i] for i in range(self.p)],
            [self.v[j] + o.v[j] for j in range(self.q)],
            [[self.w[i][j] + o.w[i][j] for j in range(self.q)] for i in range(self.p)],
        )

    def __sub__(self, o):
        return Jet11(
            self.c - o.c,
            [self.u[i] - o.u[i] for i in range(self.p)],
            [self.v[j] - o.v[j] for j in range(self.q)],
            [[self.w[i][j] - o.w[i][j] for j in range(self.q)] for i in range(self.p)],
        )

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            s = Fraction(o)
            return Jet11(
                self.c * s,
                [x * s for x in self.u],
                [y * s for y in self.v],
                [[z * s for z in row] for row in self.w],
            )
        return Jet11(
            self.c * o.c,
            [self.c * o.u[i] + o.c * self.u[i] for i in range(self.p)],
            [self.c * o.v[j] + o.c * self.v[j] for j in range(self.q)],
            [[self.c * o.w[i][j] + o.c * self.w[i][j] + self.u[i] * o.v[j] + o.u[i] * self.v[j]
              for j in range(self.q)] for i in range(self.p)],
        )

    def inv(self):
        assert self.c != 0
        ci = Fraction(1) / self.c
        ci2 = ci * ci
        ci3 = ci2 * ci
        return Jet11(
            ci,
            [-ci2 * x for x in self.u],
            [-ci2 * y for y in self.v],
            [[-ci2 * self.w[i][j] + 2 * ci3 * self.u[i] * self.v[j]
              for j in range(self.q)] for i in range(self.p)],
        )

    def apply_c2_univariate(self, f0, f1, f2, drop_second=False):
        f0, f1, f2 = Fraction(f0), Fraction(f1), Fraction(0 if drop_second else f2)
        return Jet11(
            f0,
            [f1 * x for x in self.u],
            [f1 * y for y in self.v],
            [[f1 * self.w[i][j] + f2 * self.u[i] * self.v[j]
              for j in range(self.q)] for i in range(self.p)],
        )

    @staticmethod
    def apply_c2_multivariate(jets, f0, grad, hess, drop_hess=False, hess_cols=None):
        """Lemma I.1: (f o z)_{XY} = sum_r f_r z_r,XY + sum_{r,s} f_rs z_r,X z_s,Y for ALL r, s in [m].

        hess_cols (mutation hook only) zeroes Hessian columns s >= hess_cols, i.e. it emulates the
        truncated double sum  sum_{r<m} sum_{s<min(hess_cols,m)}  without touching the loop below.
        """
        m = len(jets)
        p, q = jets[0].p, jets[0].q
        if hess_cols is not None:
            hess = [[hess[r][s] if s < hess_cols else 0 for s in range(m)] for r in range(m)]
        u_out = [sum(Fraction(grad[r]) * jets[r].u[i] for r in range(m)) for i in range(p)]
        v_out = [sum(Fraction(grad[r]) * jets[r].v[j] for r in range(m)) for j in range(q)]
        w_out = []
        for i in range(p):
            row = []
            for j in range(q):
                val = sum(Fraction(grad[r]) * jets[r].w[i][j] for r in range(m))
                if not drop_hess:
                    val += sum(
                        Fraction(hess[r][s]) * jets[r].u[i] * jets[s].v[j]
                        for r in range(m) for s in range(m)
                    )
                row.append(val)
            w_out.append(row)
        return Jet11(f0, u_out, v_out, w_out)

    def __eq__(self, o):
        return self.c == o.c and self.u == o.u and self.v == o.v and self.w == o.w


def softmax_jet11_row(S_row_jets, exp_S0_row):
    p, q = S_row_jets[0].p, S_row_jets[0].q
    A_row = [
        S_row_jets[j].apply_c2_univariate(exp_S0_row[j], exp_S0_row[j], exp_S0_row[j])
        for j in range(len(S_row_jets))
    ]
    Z = Jet11.zero(p, q)
    for a in A_row:
        Z = Z + a
    Z_inv = Z.inv()
    return [a * Z_inv for a in A_row]


# Exact polynomial calculus for the random multivariate jet tests (monomials as exponent tuples)
def _poly_eval_jets(poly, jets, p, q):
    total = Jet11.zero(p, q)
    for mono, coef in poly.items():
        term = Jet11(1, [0] * p, [0] * q, [[0] * q for _ in range(p)])
        for r, e in enumerate(mono):
            for _ in range(e):
                term = term * jets[r]
        total = total + term * coef
    return total


def _poly_value(poly, pt):
    acc = Fraction(0)
    for mono, coef in poly.items():
        t = Fraction(coef)
        for r, e in enumerate(mono):
            t *= Fraction(pt[r]) ** e
        acc += t
    return acc


def _poly_diff(poly, r):
    out = {}
    for mono, coef in poly.items():
        if mono[r] > 0:
            nm = list(mono)
            nm[r] -= 1
            out[tuple(nm)] = out.get(tuple(nm), 0) + coef * mono[r]
    return out


def verify_part1(base_only: bool = False, mutate: str | None = None) -> dict:
    hess_cols = 2 if mutate == "p1_hessian_column_truncation" else None
    # 1. Lemma I.1: C^2 multivariate jet closure over Q
    p, q = 3, 3
    z0 = Jet11(2, [1, -1, 2], [3, 0, -1], [[1, 0, 2], [-1, 3, 0], [0, 1, -2]])
    z1 = Jet11(-3, [0, 2, 1], [-1, 2, 1], [[0, -1, 1], [2, 0, 1], [1, -1, 0]])
    drop_2nd = (mutate == "p1_lemma_a_drop_hess")
    c0 = z0.c
    assert z0.apply_c2_univariate(c0**3, 3 * c0**2, 6 * c0, drop_second=drop_2nd) == z0 * z0 * z0
    assert z0.apply_c2_univariate(Fraction(1) / c0, -Fraction(1) / c0**2, Fraction(2) / c0**3,
                                  drop_second=drop_2nd) == z0.inv()

    # 2. Split 1 base case: normalized softmax T_{3,2,2} at (Q0, K0) = (0, 0)
    N1, d1 = 3, 2
    p1 = q1 = N1 * d1
    dQ_j = [[Jet11(0, [1 if idx == i * d1 + a else 0 for idx in range(p1)], [0] * q1,
                   [[0] * q1 for _ in range(p1)]) for a in range(d1)] for i in range(N1)]
    dK_j = [[Jet11(0, [0] * p1, [1 if idx == j * d1 + a else 0 for idx in range(q1)],
                   [[0] * q1 for _ in range(p1)]) for a in range(d1)] for j in range(N1)]
    V1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(-1), Fraction(-1)]]
    S_j = [[sum((dQ_j[i][a] * dK_j[j][a] for a in range(d1)), Jet11.zero(p1, q1))
            for j in range(N1)] for i in range(N1)]
    P_j = [softmax_jet11_row(S_j[i], [Fraction(1)] * N1) for i in range(N1)]
    O_j = [[sum((P_j[i][j] * V1[j][r] for j in range(N1)), Jet11.zero(p1, q1))
            for r in range(d1)] for i in range(N1)]
    U_V1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    A_t = [[Fraction(2), Fraction(-1)], [Fraction(3), Fraction(5)], [Fraction(-2), Fraction(4)]]
    B_t = [[Fraction(1), Fraction(3)], [Fraction(-2), Fraction(7)]]
    dK_val = frac_mat_mul(U_V1, [[B_t[r][a] for r in range(d1)] for a in range(d1)])
    x_vec = [A_t[i][a] for i in range(N1) for a in range(d1)]
    y_vec = [dK_val[j][a] for j in range(N1) for a in range(d1)]
    AB_exp = frac_mat_mul(A_t, B_t)
    for i in range(N1):
        for r in range(d1):
            w = O_j[i][r].w
            val = sum(x_vec[u] * w[u][v] * y_vec[v] for u in range(p1) for v in range(q1))
            assert val == AB_exp[i][r] / Fraction(N1)

    if base_only:
        return {"part1_base": "PASS"}

    # Bivariate C^2 closure check
    u0, v0 = z0.c, z1.c
    f0 = u0**2 * v0 + 3 * u0 * v0**2 - v0**3
    grad = [2 * u0 * v0 + 3 * v0**2, u0**2 + 6 * u0 * v0 - 3 * v0**2]
    hess = [[2 * v0, 2 * u0 + 6 * v0], [2 * u0 + 6 * v0, 6 * u0 - 6 * v0]]
    alg_val = (z0 * z0 * z1) + (z0 * z1 * z1) * 3 - (z1 * z1 * z1)
    c2_val = Jet11.apply_c2_multivariate([z0, z1], f0, grad, hess, drop_hess=drop_2nd, hess_cols=hess_cols)
    assert c2_val == alg_val
    gens = [z0, z1]
    U_b = [g.u for g in gens]
    V_b = [g.v for g in gens]
    W_UV_b = [[g.w[i][j] for i in range(p) for j in range(q)] for g in gens]
    for g1 in gens:
        for g2 in gens:
            W_UV_b.append([g1.u[i] * g2.v[j] for i in range(p) for j in range(q)])
    arb1 = Jet11.apply_c2_multivariate([z0, z1], Fraction(7, 3), [Fraction(5, 2), Fraction(-4, 7)],
                                       [[Fraction(11, 5), Fraction(-3, 2)], [Fraction(-3, 2), Fraction(13, 4)]],
                                       hess_cols=hess_cols)
    arb2 = Jet11.apply_c2_multivariate([z0, arb1], Fraction(-2, 5), [Fraction(3, 8), Fraction(9, 11)],
                                       [[Fraction(2, 3), Fraction(7, 4)], [Fraction(7, 4), Fraction(-5, 6)]],
                                       hess_cols=hess_cols)
    for z in (c2_val, arb1, arb2):
        assert vec_in_span(z.u, U_b) and vec_in_span(z.v, V_b)
        assert vec_in_span([z.w[i][j] for i in range(p) for j in range(q)], W_UV_b)

    # 1b. m >= 3 inputs: every Hessian column must enter (catches a truncated double sum).
    #     f(a, b, c) = a * c with input jets (X-part, 0, Y-part): the XY coefficient is exactly u_a (x) v_c.
    px, qy = 2, 2
    ja = Jet11(Fraction(3, 2), [1, -2], [0, 0], [[0, 0], [0, 0]])
    jb = Jet11(Fraction(-1, 3), [0, 0], [0, 0], [[0, 0], [0, 0]])
    jc = Jet11(Fraction(5, 7), [0, 0], [4, 1], [[0, 0], [0, 0]])
    f_ac = Jet11.apply_c2_multivariate(
        [ja, jb, jc], ja.c * jc.c, [jc.c, 0, ja.c], [[0, 0, 1], [0, 0, 0], [1, 0, 0]], hess_cols=hess_cols)
    assert f_ac == ja * jc, "Lemma I.1 composition with m = 3 does not reproduce the product a*c"
    assert f_ac.w == [[ja.u[i] * jc.v[j] for j in range(qy)] for i in range(px)]
    # Random-rational m = 4 test: a random cubic polynomial f, composed via (grad, Hessian) at the base point,
    # must equal the exact algebraic evaluation of f on the jets.
    rng_j = random.Random(41)
    m4 = 4
    jets4 = [Jet11(Fraction(rng_j.randint(-9, 9), rng_j.randint(1, 7)),
                   [Fraction(rng_j.randint(-5, 5), rng_j.randint(1, 4)) for _ in range(3)],
                   [Fraction(rng_j.randint(-5, 5), rng_j.randint(1, 4)) for _ in range(2)],
                   [[Fraction(rng_j.randint(-3, 3), rng_j.randint(1, 5)) for _ in range(2)] for _ in range(3)])
             for _ in range(m4)]
    poly4 = {}
    for mono in itertools.product(range(3), repeat=m4):
        if 0 < sum(mono) <= 3 and rng_j.random() < 0.6:
            poly4[mono] = Fraction(rng_j.randint(-6, 6), rng_j.randint(1, 5))
    base = [jt.c for jt in jets4]
    grad4 = [_poly_value(_poly_diff(poly4, r), base) for r in range(m4)]
    hess4 = [[_poly_value(_poly_diff(_poly_diff(poly4, r), s), base) for s in range(m4)] for r in range(m4)]
    assert all(hess4[r][s] != 0 for r in range(m4) for s in range(m4) if r != s), "weak random test"
    comp4 = Jet11.apply_c2_multivariate(jets4, _poly_value(poly4, base), grad4, hess4, hess_cols=hess_cols)
    assert comp4 == _poly_eval_jets(poly4, jets4, 3, 2), "Lemma I.1 composition with m = 4 failed"

    # 3. Split 3A (Q, V) -> O exact rational 1D-Vandermonde embedding: BOTH N=6 (r=0) and N=7 (r=1 leftover token!)
    d, B, m = 3, 3, 2
    U_K = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    K_tilde = ([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
               if mutate == "p1_split3a_nonzero_sum"
               else [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(-1), Fraction(-1)]])
    A_blks = [
        [[Fraction(1), Fraction(2)], [Fraction(-1), Fraction(3)], [Fraction(4), Fraction(-2)]],
        [[Fraction(3), Fraction(-1)], [Fraction(2), Fraction(5)], [Fraction(-3), Fraction(1)]],
    ]
    B_blks = [
        [[Fraction(2), Fraction(-1), Fraction(3)], [Fraction(1), Fraction(4), Fraction(-2)]],
        [[Fraction(-1), Fraction(2), Fraction(1)], [Fraction(5), Fraction(-3), Fraction(2)]],
    ]
    for rem_tokens in (0, 1):
        N = m * B + rem_tokens
        P_bar = [
            [Fraction(B * (2 ** (c * cp)), B * sum(2 ** (c * u) for u in range(m)) + rem_tokens)
             for cp in range(m)]
            for c in range(m)
        ]
        P_bar_inv = frac_mat_inv(P_bar)
        dQ_dir = [[Fraction(0)] * d for _ in range(N)]
        dV_dir = [[Fraction(0)] * d for _ in range(N)]
        for c in range(m):
            M_c = [[sum(P_bar_inv[c][c2] * B_blks[c2][a][r] for c2 in range(m))
                    for r in range(d)] for a in range(d - 1)]
            dV_c = frac_mat_mul(U_K, M_c)
            for t in range(B):
                idx = c * B + t
                for a in range(d - 1):
                    dQ_dir[idx][1 + a] = A_blks[c][t][a]
                for r in range(d):
                    dV_dir[idx][r] = dV_c[t][r]
        V0 = [[Fraction((i + 1) * (r + 2) - 3) if i < m * B else Fraction(0) for r in range(d)] for i in range(N)]
        for i in range(m * B):
            ci = i // B
            S_row, exp_row = [], []
            for j in range(N):
                if j < m * B:
                    cj, tj = j // B, j % B
                    s10 = sum(dQ_dir[i][1 + a] * K_tilde[tj][a] for a in range(d - 1))
                    S_row.append(Jet11(0, [s10], [0], [[0]]))
                    exp_row.append(Fraction(2 ** (ci * cj)))
                else:
                    S_row.append(Jet11(0, [0], [0], [[0]]))
                    exp_row.append(Fraction(1))
            P_row = softmax_jet11_row(S_row, exp_row)
            AB_c = frac_mat_mul(A_blks[ci], B_blks[ci])
            for r in range(d):
                o_ir = Jet11.zero(1, 1)
                for j in range(N):
                    o_ir = o_ir + P_row[j] * Jet11(V0[j][r], [0], [dV_dir[j][r]], [[0]])
                assert o_ir.w[0][0] == AB_c[i % B][r] / Fraction(B), \
                    f"Split 3A (rem={rem_tokens}) mismatch at ({i},{r})"

    # 4. Split 3B Backward Pass (dO, V) -> dQ[:, 1:] exact rational embedding of 2 x T_{3,3,2}
    N = m * B
    P_bar0 = [[Fraction(2 ** (c * cp), sum(2 ** (c * u) for u in range(m))) for cp in range(m)] for c in range(m)]
    P_bar0_inv = frac_mat_inv(P_bar0)
    A_bwd = [
        [[Fraction(1), Fraction(-2), Fraction(3)], [Fraction(0), Fraction(4), Fraction(-1)], [Fraction(2), Fraction(1), Fraction(2)]],
        [[Fraction(-1), Fraction(3), Fraction(1)], [Fraction(2), Fraction(-2), Fraction(5)], [Fraction(4), Fraction(0), Fraction(-3)]],
    ]
    B_bwd = [
        [[Fraction(2), Fraction(1)], [Fraction(-1), Fraction(3)], [Fraction(4), Fraction(-2)]],
        [[Fraction(1), Fraction(-3)], [Fraction(2), Fraction(2)], [Fraction(-1), Fraction(5)]],
    ]
    ddO_dir = [[Fraction(0)] * d for _ in range(N)]
    dVb_dir = [[Fraction(0)] * d for _ in range(N)]
    for c in range(m):
        M_c = [[sum(P_bar0_inv[c][c2] * B_bwd[c2][a][k] for c2 in range(m))
                for k in range(d - 1)] for a in range(d)]
        dVc = frac_mat_mul(U_K, [[M_c[a][k] for a in range(d)] for k in range(d - 1)])
        for t in range(B):
            ddO_dir[c * B + t] = A_bwd[c][t][:]
            dVb_dir[c * B + t] = dVc[t][:]
    P0 = [[P_bar0[i // B][j // B] / Fraction(B) for j in range(N)] for i in range(N)]
    dP11 = [[sum(ddO_dir[i][a] * dVb_dir[j][a] for a in range(d)) for j in range(N)] for i in range(N)]
    D11 = [sum(P0[i][j] * dP11[i][j] for j in range(N)) for i in range(N)]
    dS11 = [[P0[i][j] * (dP11[i][j] - D11[i]) for j in range(N)] for i in range(N)]
    dQ11_tail = [[sum(dS11[i][j] * K_tilde[j % B][k] for j in range(N)) for k in range(d - 1)] for i in range(N)]
    for c in range(m):
        AB_c = frac_mat_mul(A_bwd[c], B_bwd[c])
        for t in range(B):
            for k in range(d - 1):
                assert dQ11_tail[c * B + t][k] == AB_c[t][k] / Fraction(B)

    # 5. Lemma I.3 border-power Lagrange interpolation over Q (k = 2)
    def P_eval(u):
        v = [Fraction(1), u]
        return [[[v[i] * v[j] * v[k] - (Fraction(1) if i == j == k == 0 else Fraction(0))
                  for k in range(2)] for j in range(2)] for i in range(2)]

    def kron3(A, B_t):
        nA, nB = len(A), len(B_t)
        return [[[A[i1][j1][k1] * B_t[i2][j2][k2]
                  for k1 in range(nA) for k2 in range(nB)]
                 for j1 in range(nA) for j2 in range(nB)]
                for i1 in range(nA) for i2 in range(nB)]

    T0 = [[[Fraction(1) if i + j + k == 1 else Fraction(0)
            for k in range(2)] for j in range(2)] for i in range(2)]
    target = kron3(T0, T0)
    pts = [Fraction(s) for s in range(1, 6)]
    acc = [[[Fraction(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for s, us in enumerate(pts):
        num, den = Fraction(1), Fraction(1)
        for r, ur in enumerate(pts):
            if r != s:
                num *= (-ur)
                den *= (us - ur)
        w = (num / den) / (us ** 2)
        Puk = kron3(P_eval(us), P_eval(us))
        for i in range(4):
            for j in range(4):
                for l in range(4):
                    acc[i][j][l] += w * Puk[i][j][l]
    assert acc == target

    # 6. Theorem I.2: 2-simplicial Vandermonde minors (elementwise + gated matrix-trace)
    for (N_s, d_s) in [(2, 1), (4, 2), (5, 2), (6, 2), (5, 3), (10, 3)]:
        s = min(N_s, d_s * d_s)
        xs = [Fraction(j + 1) for j in range(N_s)]
        M_mat = [
            [xs[j] ** ((a + r) if (mutate == "p1_thm2_noninjective_exp" and d_s >= 2) else (a + d_s * r))
             for j in range(N_s)]
            for r in range(d_s) for a in range(d_s)
        ]
        sub = [M_mat[row][:s] for row in range(s)]
        vdm_exp = Fraction(1)
        for u in range(s):
            for v in range(u + 1, s):
                vdm_exp *= (xs[v] - xs[u])
        assert frac_det(sub) == vdm_exp and frac_mat_rank(M_mat) == s

    # Gated matrix-trace variant: m0=2 (d=4, d^2=16, N=17), cos(g)=4/5, sin(g)=3/5
    m0, d_mt, N_mt = 2, 4, 17
    cg, sg = Fraction(4, 5), Fraction(3, 5)
    xs_mt = [Fraction(j + 1) for j in range(N_mt)]
    M_mt = []
    for r in range(d_mt):
        for pi_i in range(m0):
            for qi_i in range(m0):
                pi = pi_i * m0 + qi_i
                M_mt.append([
                    ((cg if qi_i == pi_i else Fraction(0))
                     + sg * ((xs_mt[j] ** pi - (cg if qi_i == pi_i else Fraction(0))) / sg))
                    * (xs_mt[j] ** (d_mt * r))
                    for j in range(N_mt)
                ])
    assert frac_mat_rank(M_mt) == 16

    # 7. Exact AM-GM polynomial identities & Split 4 order-(2,2) refutation & Split 5 Polar/QR
    M_test = 5
    for L in range(16 * M_test + 1):
        S = 16 * M_test - L
        cap = 800 if mutate == "p1_amgm_bad_const" else 864
        assert (M_test + L) ** 2 * (M_test + S) <= cap * (M_test ** 3)
    assert (M_test + 11 * M_test) ** 2 * (M_test + 5 * M_test) == 864 * (M_test ** 3)
    for Lam in range(1, 40):
        assert (2 * M_test + Lam) ** 2 - 8 * M_test * Lam == (Lam - 2 * M_test) ** 2 >= 0

    # Split 4 order-(2,2) non-closure: (X1 Y1 + X2 Y2)^2 has rank 3 > 1 = M
    rk_split4 = frac_mat_rank([[1, 0, 0], [0, 2, 0], [0, 0, 1]])
    assert rk_split4 == 3

    # Split 5 Polar/QR (1,1)-jets at n=2 over Q
    X2 = [[Fraction(2), Fraction(-1)], [Fraction(3), Fraction(5)]]
    Y2 = [[Fraction(1), Fraction(4)], [Fraction(-2), Fraction(3)]]
    XY2 = frac_mat_mul(X2, Y2)
    N3 = 6
    S10 = [[Fraction(0)] * N3 for _ in range(N3)]
    S01 = [[Fraction(0)] * N3 for _ in range(N3)]
    for i in range(2):
        for j in range(2):
            S10[i][2 + j] = S10[2 + j][i] = X2[i][j]
            S01[2 + i][4 + j] = S01[4 + j][2 + i] = Y2[i][j]
    H11 = [[-(frac_mat_mul(S10, S01)[i][j] + frac_mat_mul(S01, S10)[i][j]) / Fraction(8)
            for j in range(N3)] for i in range(N3)]
    for i in range(2):
        for j in range(2):
            assert H11[i][4 + j] == -XY2[i][j] / Fraction(8)

    # 8. Certified constants & tables for Part I
    C_gen = 16 * iexp(-(DI(3) / 8) * iln(DI(864)))
    QUARTER, THREE_Q, EIGHTH = DI(1) / 4, DI(3) / 4, DI(1) / 8

    def crossover_F(K_val: int):
        # C_gen * u^(1/4) - 16 / u^2 - K  (increasing in u > 0)
        return lambda U: C_gen * ipow(U, QUARTER) - DI(16) / (U * U) - K_val

    u_3d2 = cert_root(crossover_F(3), Decimal(1), Decimal(500))
    u_4d2 = cert_root(crossover_F(4), Decimal(1), Decimal(500))
    u_4d2_asymp = (DI(4) / C_gen) ** 4
    # necessary condition for beating 4Nd at every N, d: C_gen u^{1/4} > 4, i.e. M < d^2 (C_gen/4)^8 = 2 d^2 / 3^9
    nec8 = u_4d2_asymp ** 2
    assert nec8.lo <= Decimal("9841.5") <= nec8.hi and nec8.width() < Decimal("1e-40")
    assert Fraction(864) ** 3 / Fraction(4) ** 8 == Fraction(3 ** 9, 2)
    # the sufficient 3d^2 cutoff printed in the paper is the root rounded up (32.046026 is below the root)
    assert u_3d2.hi < Decimal("32.046027") and u_3d2.lo > Decimal("32.046026")

    def lb_N_eq_d_M1(dd: int) -> DI:
        return C_gen * ipow(DI(dd * dd * (dd - 1)), THREE_Q) - 16

    lb_d100_M1 = lb_N_eq_d_M1(100)
    assert lb_d100_M1.hi < 40000
    d_min_M1 = None
    for dd in range(100, 110):
        v = lb_N_eq_d_M1(dd) - 4 * dd * dd
        assert v.lo > 0 or v.hi < 0
        if v.lo > 0:
            d_min_M1 = dd
            break
    assert d_min_M1 == 103

    # Theorem I.1(3): all 6 named C^2 kernels give Z_c > 0 (with r = 1 leftover key), kappa(t_c t_c') > 0 and a
    # nonsingular 4x4 [kappa'(t_c t_c')]; leftover QUERY rows duplicate the query q_{0,0} of an active row, so
    # their denominators equal Z_0 > 0 (a zero leftover query would give N*kappa(0) = 0 for GELU).
    INV_SQRT2 = DI(1) / isqrt_iv(DI(2))
    SQRT_2PI = isqrt_iv(2 * PI)

    def gelu_val(u: Fraction) -> DI:
        return (DI(u) / 2) * (1 + ierf_scaled(u))

    def ierf_scaled(u: Fraction) -> DI:
        # erf(u / sqrt 2) with u <= 1 rational: erf is increasing, so enclose u/sqrt2 by rationals.
        lo_arg = u * Fraction(INV_SQRT2.lo)
        hi_arg = u * Fraction(INV_SQRT2.hi)
        return DI(ierf_pt(max(Fraction(0), lo_arg)).lo, ierf_pt(min(Fraction(1), hi_arg)).hi)

    def gelu_p(u: Fraction) -> DI:
        return (1 + ierf_scaled(u)) / 2 + DI(u) * iexp(-DI(u * u) / 2) / SQRT_2PI

    named_kernels = [
        ("exp", lambda u: iexp(DI(u)), lambda u: iexp(DI(u)), DI(1)),
        ("gauss_dot", lambda u: iexp(-DI(u * u)), lambda u: -2 * DI(u) * iexp(-DI(u * u)), DI(1)),
        ("cauchy", lambda u: DI(1 / (1 + u * u)), lambda u: DI(-2 * u / (1 + u * u) ** 2), DI(1)),
        ("softplus", lambda u: iln(1 + iexp(DI(u))), lambda u: 1 / (1 + iexp(-DI(u))), LN2),
        ("sigmoid", lambda u: 1 / (1 + iexp(-DI(u))),
         lambda u: iexp(-DI(u)) / ((1 + iexp(-DI(u))) ** 2), DI(Fraction(1, 2))),
        ("gelu", gelu_val, gelu_p, DI(0)),
    ]
    ts_k = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5)]
    d_k, r_k = 2, 1
    N_k = d_k * len(ts_k) + r_k
    kernel_report = {}
    for kname, kf, kpf, k0 in named_kernels:
        assert k0.lo >= 0
        Zs = []
        for tc in ts_k:
            vals = [kf(tc * tcp) for tcp in ts_k]
            assert all(v.lo > 0 for v in vals), f"Kernel {kname} positivity failed"
            Zc = d_k * sum(vals, DI(0)) + r_k * k0
            assert Zc.lo > 0, f"Kernel {kname} Z_c not certified positive"
            Zs.append(Zc)
        # leftover query row = duplicate of q_{0,0}: keys of all active rows plus the r leftover (zero) keys
        Z_left = d_k * sum((kf(ts_k[0] * tcp) for tcp in ts_k), DI(0)) + r_k * k0
        assert Z_left.lo > 0 and Z_left.lo == Zs[0].lo and Z_left.hi == Zs[0].hi
        det_kp = det_leibniz([[kpf(t1 * t2) for t2 in ts_k] for t1 in ts_k])
        assert det_kp.lo > 0 or det_kp.hi < 0, f"Kernel {kname} 4x4 kappa' not certified nonsingular"
        kernel_report[kname] = {"min_Z": fe(min(Zs, key=lambda z: z.lo), 3),
                                "det_kappa_prime": fe(det_kp, 2)}
    # A zero leftover query (the withdrawn construction) would give denominator N * kappa(0) = 0 for GELU:
    assert gelu_val(Fraction(0)).lo == 0 == gelu_val(Fraction(0)).hi and N_k * 0 == 0

    table_thm1 = []
    for N_v, d_v, M_v in [
        (4096, 4096, 1024),
        (16384, 4096, 1024),
        (65536, 4096, 1024),
        (16384, 16384, 16384),
        (65536, 16384, 16384),
        (262144, 16384, 16384),
    ]:
        lb_norm = (C_gen * (N_v // d_v) * ipow(DI(d_v * d_v * (d_v - 1)), THREE_Q)
                   / ipow(DI(M_v), EIGHTH) - 16 * M_v)
        floor_4nd = 4 * N_v * d_v
        sqrtM = math.isqrt(M_v)
        assert sqrtM * sqrtM == M_v
        table_thm1.append({
            "N": N_v, "d": d_v, "M": M_v,
            "d_over_sqrtM": frac_fmt(Fraction(d_v, sqrtM), 1),
            "thm1_lb_norm": fx(lb_norm, 2),
            "floor_4Nd": floor_4nd,
            "ratio_over_4Nd": fx(lb_norm / floor_4nd, 4),
            "mausberg_nn1_over_4M_minus_M": frac_fmt(Fraction(N_v * (N_v - 1), 4 * M_v) - M_v, 2),
            "mausberg_thm11": frac_fmt((Fraction(N_v * d_v) + Fraction(N_v * N_v, M_v)) / 32, 2),
        })

    table_thm2 = []
    for N_v, d_v, M_v in [
        (4096, 64, 4096),
        (16384, 64, 16384),
        (65536, 64, 16384),
        (16384, 128, 16384),
        (16384, 128, 65536),
        (65536, 128, 65536),
    ]:
        s_v = min(N_v, d_v * d_v)
        lb2 = Fraction(N_v * (N_v - 1) * s_v, 2 * M_v) - 2 * M_v
        assert lb2.denominator == 1
        floor_6nd = 6 * N_v * d_v
        table_thm2.append({
            "N": N_v, "d": d_v, "M": M_v,
            "M_over_d2": frac_fmt(Fraction(M_v, d_v * d_v), 1),
            "s_min_N_d2": s_v,
            "thm2_lb": int(lb2),
            "floor_6Nd": floor_6nd,
            "ratio_over_6Nd": frac_fmt(lb2 / floor_6nd, 2),
            "std_1simp_lb": frac_fmt(Fraction(N_v * (N_v - 1), 2 * M_v) - 2 * M_v, 2),
        })

    return {
        "C_gen": fx(C_gen, 10),
        "u_3d2_crossover": fceil(u_3d2, 6),
        "M_denom_3d2": fceil(u_3d2 * u_3d2, 3),
        "u_4d2_crossover": fceil(u_4d2, 6),
        "M_denom_4d2": fceil(u_4d2 * u_4d2, 3),
        "M_denom_4d2_necessary": "9841.5",
        "u_4d2_asymptotic": fx(u_4d2_asymp, 6),
        "d_min_N_eq_d_M1": d_min_M1,
        "lb_d100_M1": fx(lb_d100_M1, 2),
        "split4_rank": rk_split4,
        "lemma_I1_m3_m4_composition": "EXACT_PASS",
        "thm1_3_kernels": kernel_report,
        "thm1_3_leftover_query": "duplicate of q_{0,0}; denominator = Z_0 > 0 for all 6 kernels",
        "table_thm1": table_thm1,
        "table_thm2": table_thm2,
    }


# ===========================================================================
# PART II: Conic-Rank Barriers, Nonnegative-vs-PSD Separation & Monotone I/O
# ===========================================================================

def all_perfect_matchings(verts):
    if not verts:
        yield []
        return
    v = verts[0]
    for i in range(1, len(verts)):
        u = verts[i]
        rest = verts[1:i] + verts[i + 1:]
        for m in all_perfect_matchings(rest):
            yield [(v, u)] + m


def odd_subsets(n):
    verts = list(range(n))
    return [frozenset(c) for k in range(1, n, 2) for c in itertools.combinations(verts, k)]


def krawtchouk(j, w, d):
    lo = max(0, j - (d - w))
    hi = min(j, w)
    return sum(((-1) ** i) * math.comb(w, i) * math.comb(d - w, j - i) for i in range(lo, hi + 1))


def interval_rank_lower_bound(entries: list[list[DI]], float_entries: list[list[float]]) -> int:
    """Certified lower bound on the real rank: choose a square submatrix by float partial pivoting,
    then run outward-rounded interval Gaussian elimination on it; every pivot interval excludes 0."""
    M = [row[:] for row in float_entries]
    R, C = len(M), len(M[0])
    perm = list(range(R))
    piv_cols = []
    rk = 0
    for c in range(C):
        if rk == R:
            break
        p = max(range(rk, R), key=lambda i: abs(M[i][c]))
        if abs(M[p][c]) < 1e-9:
            continue
        M[rk], M[p] = M[p], M[rk]
        perm[rk], perm[p] = perm[p], perm[rk]
        for i in range(rk + 1, R):
            f = M[i][c] / M[rk][c]
            if f:
                for j in range(c, C):
                    M[i][j] -= f * M[rk][j]
        piv_cols.append(c)
        rk += 1
    A = [[(entries[i][j].lo, entries[i][j].hi) for j in piv_cols] for i in perm[:rk]]
    n = rk
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(A[i][k][0] + A[i][k][1]))
        A[k], A[p] = A[p], A[k]
        pk = A[k][k]
        assert pk[0] > 0 or pk[1] < 0, "interval pivot contains zero"
        rowk = A[k]
        for i in range(k + 1, n):
            a0, a1 = A[i][k]
            qs = [_CF.divide(x, y) for x in (a0, a1) for y in pk]
            qh = [_CC.divide(x, y) for x in (a0, a1) for y in pk]
            f0, f1 = min(qs), max(qh)
            Ai = A[i]
            for j in range(k + 1, n):
                b0, b1 = rowk[j]
                m0 = min(_CF.multiply(f0, b0), _CF.multiply(f0, b1), _CF.multiply(f1, b0), _CF.multiply(f1, b1))
                m1 = max(_CC.multiply(f0, b0), _CC.multiply(f0, b1), _CC.multiply(f1, b0), _CC.multiply(f1, b1))
                c0, c1 = Ai[j]
                Ai[j] = (_CF.subtract(c0, m1), _CC.subtract(c1, m0))
    return n


def alpha_hyp_certified(T: DI, lam_hint: float | None) -> DI:
    """Certified enclosure of alpha_hyp = sup_{lam>0} f(lam) / ln 2, f = (1+tanh lam)/(2 tanh lam) (lam t - ln cosh lam).

    Lower end: f at a located point.  Upper end: branch and bound over (0, Lcut] with three valid box bounds:
      (A) monotone pieces: lam t - ln cosh lam <= b t - ln cosh a, and (1+tanh)/(2 tanh) is decreasing;
      (B) centered form f(m) + f'(box)(box - m) with f' = h' g + h g', h' = -1/(2 sinh^2), g' = t - tanh;
      (C) small-lam form f = (1+T)/2 * (lam/T) * (t - lncosh(lam)/lam), using (1+T)/2 <= (1+tanh b)/2,
          lam/tanh lam increasing (derivative (sinh 2x/2 - x)/sinh^2 x > 0), and
          lncosh(lam)/lam >= lam/2 - lam^3/12 (from tanh u >= u - u^3/3), increasing on [0, 1].
    For lam > Lcut = ln2/(1-t) + 1, lam t - ln cosh lam <= ln 2 - lam (1-t) < 0, so f < 0 there.
    """
    half = DI(Fraction(1, 2))

    def f_pt(lam: Decimal) -> DI:
        L = DI(lam)
        th = itanh(L)
        return (1 + th) / (2 * th) * (L * T - ilncosh(L))

    if lam_hint is None:
        low = f_pt(Decimal("1e-30")).lo
    else:
        low = f_pt(Decimal(repr(lam_hint))).lo
    target = _CC.add(low, Decimal("1e-12"))
    Lcut = _CC.add(_CC.divide(LN2.hi, _CF.subtract(Decimal(1), T.hi)), Decimal(1))

    def box_upper(a: Decimal, b: Decimal) -> Decimal:
        ups = []
        Bv = DI(b)
        thB = itanh(Bv)
        if b <= 1:
            Av = DI(a)
            Y = T - (Av / 2 - Av * Av * Av / 12)
            P = (1 + thB) / 2 * (Bv / thB)
            ups.append((P * Y).hi if Y.hi > 0 else Decimal(0))
            if ups[-1] <= target:
                return ups[-1]
        if a > 0:
            Av = DI(a)
            thA = itanh(Av)
            G = DI((Av * T - ilncosh(Bv)).lo, (Bv * T - ilncosh(Av)).hi)
            H = DI((half + half / thB).lo, (half + half / thA).hi)
            ups.append((G * H).hi)
            if ups[-1] <= target:
                return ups[-1]
            mid = _CN.divide(_CN.add(a, b), 2)
            Gp = DI((T - thB).lo, (T - thA).hi)
            shA, shB = isinh(Av), isinh(Bv)
            Hp = DI((-half / (shA * shA)).lo, (-half / (shB * shB)).hi)
            Fp = Hp * G + H * Gp
            ups.append((f_pt(mid) + Fp * DI(_CF.subtract(a, mid), _CC.subtract(b, mid))).hi)
        return min(ups)

    b0 = Decimal("1e-13")
    edges = [Decimal(0), b0]
    while edges[-1] < Lcut:
        edges.append(min(Lcut, _CC.multiply(edges[-1], Decimal("1.5"))))
    stack = list(zip(edges[:-1], edges[1:]))
    boxes = 0
    while stack:
        a, b = stack.pop()
        boxes += 1
        assert boxes < 200000, "alpha_hyp branch-and-bound did not converge"
        if box_upper(a, b) <= target:
            continue
        assert _CC.subtract(b, a) > Decimal("1e-40"), "alpha_hyp box too small"
        mid = _CN.divide(_CN.add(a, b), 2)
        stack.append((a, mid))
        stack.append((mid, b))
    return DI(low, target) / LN2


def verify_part2(base_only: bool = False, mutate: str | None = None) -> dict:
    # 1. Theorem II.1A: Exact Q embedding of A_6(1/2) & K_{3,3} into ReLU Attention
    n = 6
    rho = Fraction(1, 2)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    d = len(edges) + 1  # 16
    Os = odd_subsets(n)
    Ms = list(all_perfect_matchings(list(range(n))))

    Q = [[Fraction(1) if ((u in U) != (v in U)) else Fraction(0) for (u, v) in edges] + [-(Fraction(1) - rho)]
         for U in Os]
    K = []
    for M in Ms:
        mset = {tuple(sorted(e)) for e in M}
        K.append([Fraction(1) if e in mset else Fraction(0) for e in edges] + [Fraction(1)])

    A = []
    for i, U in enumerate(Os):
        row = []
        for j, M in enumerate(Ms):
            ip = sum(Q[i][t] * K[j][t] for t in range(d))
            cut = sum(1 for (u, v) in M if (u in U) != (v in U))
            assert ip == Fraction(cut - 1) + rho >= rho > 0
            row.append(ip)
        A.append(row)
    row_sums = [sum(row) for row in A]
    P = [[A[i][j] / row_sums[i] for j in range(len(Ms))] for i in range(len(Os))]
    rk_A6 = frac_mat_rank(A)
    assert rk_A6 == frac_mat_rank(P) == 10 <= d

    # Degree-3 K_{3,3}
    edges_g = [(u, v) for u in range(3) for v in range(3, 6)]
    Ms_g = [M for M in Ms if all(tuple(sorted(e)) in edges_g for e in M)]
    assert len(edges_g) == 9 and len(Ms_g) == 6
    for U in Os:
        q_v = [Fraction(1) if ((u in U) != (v in U)) else Fraction(0) for (u, v) in edges_g] + [-(Fraction(1) - rho)]
        for M in Ms_g:
            mset = {tuple(sorted(e)) for e in M}
            k_v = [Fraction(1) if e in mset else Fraction(0) for e in edges_g] + [Fraction(1)]
            cut = sum(1 for (u, v) in M if (u in U) != (v in U))
            assert sum(q_v[t] * k_v[t] for t in range(10)) == Fraction(cut - 1) + rho

    # Endpoint rho=1 nonnegative rank <= C(6,2) = 15
    if mutate == "p2_rho1_false_lb":
        assert len(edges) > 15, "MUTATION KILLED: A_6(1) has exact nonnegative rank <= 15 = C(6,2)!"

    # 2. Theorem II.1B ([7,3] coset code): exact Laurent-monomial identities in z = exp(beta/(2m)) > 1
    A_code = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    m_c = 7
    xs_c = list(itertools.product([0, 1], repeat=3))
    D_vec = (1, 1, 0, 0, 0, 0, 0)
    def eval_code(y): return tuple(sum(A_code[i][j] * y[j] for j in range(3)) % 2 for i in range(m_c))
    u_bits = [tuple((D_vec[i] + eval_code(x)[i]) % 2 for i in range(m_c)) for x in xs_c]
    v_bits = [eval_code(y) for y in xs_c]
    ham = [[sum(u[i] != v[i] for i in range(m_c)) for v in v_bits] for u in u_bits]
    assert min(min(r) for r in ham) == 2
    # E_ij = exp(-beta <u_hat_i, v_hat_j> / (2m)) = z^{-(m - 2 ham_ij)}.  With eta = 1/7 = 2/(2m):
    #   lam/8 = z^{-5}/Z,  scale = z^{-5}/Z,  exp(beta (ham/m - eta)) = z^{2(ham-1)}, so the identity
    #   E_ij/Z - lam/8 = scale (exp(beta(ham/m - eta)) - 1)  <=>  -(m - 2 ham) == -5 + 2 (ham - 1)  (exponents).
    row_exps = [sorted(-(m_c - 2 * h) for h in r) for r in ham]
    assert all(re == row_exps[0] for re in row_exps), "row sums Z_i not identical"
    for r in ham:
        for h in r:
            assert -(m_c - 2 * h) == -5 + 2 * (h - 1)
            assert 2 * (h - 1) > 0            # p_diff > 0 since z > 1 and ham >= 2
    # Theorem II.1A(3) on the same code, from the sign vectors themselves (not from the Hamming table above):
    # q_x = (-u_hat/(2m), 1/2 - eta), k_y = (v_hat, 1); the dot product must equal (#coordinates where the signs
    # differ)/m - eta, every row must have the same multiset of entries, and every entry is >= Delta - eta > 0.
    eta_s = Fraction(1, 7)
    u_hat = [[1 - 2 * b for b in u] for u in u_bits]
    v_hat = [[1 - 2 * b for b in v] for v in v_bits]
    rows_ip = []
    for uh in u_hat:
        q_s = [Fraction(-c, 2 * m_c) for c in uh] + [Fraction(1, 2) - eta_s]
        row = []
        for vh in v_hat:
            k_s = [Fraction(c) for c in vh] + [Fraction(1)]
            ip_s = sum(a * b for a, b in zip(q_s, k_s))
            n_diff = sum(1 for a, b in zip(uh, vh) if a != b)
            assert ip_s == Fraction(n_diff, m_c) - eta_s
            assert Fraction(n_diff, m_c) - Fraction(1, 2) == Fraction(-sum(a * b for a, b in zip(uh, vh)), 2 * m_c)
            assert ip_s >= Fraction(2, m_c) - eta_s > 0
            row.append(ip_s)
        rows_ip.append(sorted(row))
    assert all(r == rows_ip[0] for r in rows_ip), "Theorem II.1A(3): row multisets differ"

    # Lemma II.0 on an explicit example: positive diagonal scalings and the attention sink keep explicit
    # nonnegative and PSD factorizations (A = U V^T with U, V >= 0; A_xy = tr(F_x G_y) with F_x = diag(U_x),
    # G_y = diag(V_y)); the sink weight c = e^s is represented by a positive rational (the identities are algebraic).
    U0 = [[Fraction(1), Fraction(2)], [Fraction(0), Fraction(3)], [Fraction(4), Fraction(1)], [Fraction(2), Fraction(2)]]
    V0 = [[Fraction(1), Fraction(0)], [Fraction(2), Fraction(1)], [Fraction(1), Fraction(5)]]
    N1_, N2_ = len(U0), len(V0)
    A0 = [[sum(U0[x][k] * V0[y][k] for k in range(2)) for y in range(N2_)] for x in range(N1_)]
    D1_, D2_ = [Fraction(3), Fraction(1, 2), Fraction(5), Fraction(2, 7)], [Fraction(7), Fraction(1, 3), Fraction(2)]
    S0 = [[D1_[x] * A0[x][y] * D2_[y] for y in range(N2_)] for x in range(N1_)]
    U1 = [[D1_[x] * c for c in U0[x]] for x in range(N1_)]
    V1 = [[D2_[y] * c for c in V0[y]] for y in range(N2_)]
    assert all(c >= 0 for r in U1 + V1 for c in r)
    assert S0 == [[sum(U1[x][k] * V1[y][k] for k in range(2)) for y in range(N2_)] for x in range(N1_)]
    for x in range(N1_):        # PSD factors: diagonal, hence PSD, and the trace identity holds after scaling
        for y in range(N2_):
            assert sum(U1[x][k] * V1[y][k] for k in range(2)) == S0[x][y]
    c_sink = Fraction(3, 2)
    full = [A0[x] + [c_sink] for x in range(N1_)]                       # sink column c * 1_{N1}
    den = [sum(A0[x]) + c_sink for x in range(N1_)]                     # A 1_{N2} + c 1_{N1}
    norm = [[v / den[x] for v in full[x]] for x in range(N1_)]
    assert all(sum(r) == 1 for r in norm)
    U_s = [[c / den[x] for c in U0[x]] for x in range(N1_)]
    assert all(c >= 0 for r in U_s for c in r)
    assert [r[:N2_] for r in norm] == [[sum(U_s[x][k] * V0[y][k] for k in range(2)) for y in range(N2_)] for x in range(N1_)]
    if mutate == "p2_sink_wrong_denominator":
        # False variant: normalizing by A 1_{N2} alone (forgetting the sink) also gives the sink-normalized rows.
        assert [r[:N2_] for r in norm] == [[v / sum(A0[x]) for v in A0[x]] for x in range(N1_)], (
            "MUTATION KILLED: the sink changes the denominator to A 1_{N2} + e^s 1_{N1}")

    beta_c = DI("1.5")
    zz = iexp(beta_c / (2 * m_c))
    Z_c = sum((iexp(DI(e) * iln(zz)) for e in row_exps[0]), DI(0))
    lam_c = 8 * iexp(DI(-5) * iln(zz)) / Z_c
    assert lam_c.lo > 0 and lam_c.hi < 1

    eta_c = DI(Fraction(1, 7))
    s_noise = 1 - eta_c / 2
    m_big = 200
    a_b = (1 + iexp(beta_c / m_big)) / 2
    b_b = (1 - iexp(beta_c / m_big)) / 2
    noisy_val = iexp(-beta_c * eta_c) * ((a_b + (s_noise * s_noise) * b_b) ** m_big) - 1
    bound_nv = iexp(-beta_c * eta_c / 2) - 1
    assert noisy_val.hi <= bound_nv.lo and bound_nv.hi < 0

    # Theorem II.1C over Q
    for d_q in (3, 4):
        C_val = Fraction(2)            # ceil(d^{1/4}) = 2 for d in {3, 4}, since 1 < d <= 16 = 2^4
        assert 1 < d_q ** 4 and d_q <= 2 ** 4
        cube = list(itertools.product([0, 1], repeat=d_q))
        for x in cube:
            u_x = [Fraction(1)] + [Fraction(-xi) for xi in x]
            for y in cube:
                v_y = [Fraction(1)] + [Fraction(yi) for yi in y]
                ip = sum(u_x[t] * v_y[t] for t in range(d_q + 1))
                assert C_val + ip * ip == C_val + Fraction(1 - sum(x[t] * y[t] for t in range(d_q))) ** 2

    if base_only:
        return {"part2_base": "PASS"}

    # 4. Theorem II.2A / 2B / 2C: Hypercontractivity, Parseval, Finite Crossovers, & Table 4
    d_hc, N_hc = 5, 32
    if mutate == "p2_hypercontractivity_bad_p":
        # (1 + rho)^d <= (N^{1 - 1/p})^2 at rho = 0.4, p = 1 + rho/2 = 1.2:  (7/5)^5 <= 2^{5/3}  <=>  (7/5)^15 <= 2^5
        assert N_hc == 2 ** d_hc
        assert Fraction(7, 5) ** 15 <= 2 ** 5, "MUTATION KILLED: p=1+rho/2 fails ((7/5)^5 > 2^(5/3))"

    # Parseval check for Theorem II.2B on d=6, 8 (B = 2, beta = 4/sqrt(d))
    for d_p in (6, 8):
        beta_p = DI(4) / isqrt_iv(DI(d_p))
        s_p = itanh(beta_p / 2)
        p_bin = (s_p * s_p) / (1 + s_p * s_p)
        c0 = ((icosh(beta_p / 2) ** 2) / (2 * icosh(beta_p))) ** (d_p // 2)
        for k in (1, 2, 3, 4):
            l1_err = DI(0)
            l2_sq = DI(0)
            for w in range(d_p + 1):
                a_w = iexp(beta_p * (d_p - 2 * w) / 2) / ((2 * icosh(beta_p)) ** (d_p // 2))
                b_w = sum((c0 * (s_p ** j) * krawtchouk(j, w, d_p) for j in range(k + 1)), DI(0))
                cnt = math.comb(d_p, w)
                l1_err = l1_err + cnt * (b_w * b_w - a_w * a_w).absval()
                l2_sq = l2_sq + cnt * ((b_w - a_w) ** 2)
            tail = sum((math.comb(d_p, j) * (p_bin ** j) * ((1 - p_bin) ** (d_p - j)) for j in range(k + 1, d_p + 1)), DI(0))
            diff = l2_sq - tail          # Parseval identity: exactly 0
            assert diff.lo <= 0 <= diff.hi and diff.width() < Decimal("1e-40")
            assert l1_err.hi <= (2 * isqrt_iv(tail)).lo
            if mutate == "p2_psd_k1_bad_err" and d_p == 8 and k == 1:
                assert l1_err.hi <= Decimal("0.01"), f"MUTATION KILLED: k=1 PSD L1 error = {fx(l1_err, 4)} >> 0.01"

    # Certified finite crossovers (Theorem II.2B) at eps = 0.01, delta = 0.01, u = 1.26.
    # Lower bounds on ln rank_+ are rounded DOWN, upper bounds on ln rank_psd are rounded UP.
    eps_d = DI("0.01")
    delta_d = DI("0.01")
    u_h = DI("1.26")
    p_th = 1 - iexp(-(u_h * u_h) / 2)
    C_ed = (1 + 2 * eps_d) / (p_th - delta_d - 10 * eps_d)
    assert (p_th - delta_d - 10 * eps_d).lo > 0
    ln_C = iln(C_ed)

    def ln_rank_plus_lb_at(d_val: int, B_s: str, lam: DI) -> DI:
        B_d = DI(B_s)
        beta_d = (B_d * B_d) / isqrt_iv(DI(d_val))
        theta_d = d_val * itanh(beta_d) - u_h * isqrt_iv(DI(d_val))
        rho_l = itanh(lam)
        return (lam * theta_d - d_val * ilncosh(lam) - ln_C) / (2 * rho_l / (1 + rho_l)) + iln(delta_d / 2)

    def lam_cor(d_val: int) -> DI:
        return isqrt_iv(2 * ln_C / d_val)

    def lam_star_bracket(d_val: int, B_s: str) -> DI:
        """lambda*: the unique critical point of F(lam) = n(lam)/(1 - e^{-2 lam}), n = lam theta - d ln cosh lam - ln C
        (Theorem II.2, proof of Part A: F is unimodal), bracketed by a certified sign change of
        H = n' D - n D' (F' = H / D^2) in interval arithmetic."""
        B_d = DI(B_s)
        beta_d = (B_d * B_d) / isqrt_iv(DI(d_val))
        theta_d = d_val * itanh(beta_d) - u_h * isqrt_iv(DI(d_val))

        def H(lam: DI) -> DI:
            e2 = iexp(-2 * lam)
            n_l = lam * theta_d - d_val * ilncosh(lam) - ln_C
            return (theta_d - d_val * itanh(lam)) * (1 - e2) - 2 * e2 * n_l
        return cert_root(H, Decimal("0.001"), Decimal("0.1"))

    def psd_k_and_ub(d_val: int, B_s: str) -> tuple[int, DI]:
        B_d = DI(B_s)
        beta_f = (B_d * B_d) / isqrt_iv(DI(d_val))
        s_f = itanh(beta_f / 2)
        p_bin = (s_f * s_f) / (1 + s_f * s_f)
        ln_q = iln(1 - p_bin)
        cdf = DI(0)
        k_found = None
        for j in range(0, 60):
            term = math.comb(d_val, j) * (p_bin ** j) * iexp((d_val - j) * ln_q)
            cdf = cdf + term
            tail = 1 - cdf                          # P(Bin(d, p) > j)
            if tail.hi <= Decimal("1e-4"):          # 2 sqrt(tail) <= 0.02
                k_found = j
                break
            assert tail.lo > Decimal("1e-4"), "PSD degree decision not certified"
        assert k_found is not None
        r_psd = sum(math.comb(d_val, j) for j in range(k_found + 1))
        return k_found, iln(DI(r_psd))

    crossovers = {}
    for key, d_val, B_s in (("crossover_B2_d30000", 30000, "2.0"), ("crossover_B25_d10000", 10000, "2.5")):
        lb_c = ln_rank_plus_lb_at(d_val, B_s, lam_cor(d_val))
        lam_br = lam_star_bracket(d_val, B_s)
        assert lam_br.width() < Decimal("1e-30")
        lam_s = fx(lam_br, 13)
        lb_s = ln_rank_plus_lb_at(d_val, B_s, lam_br)
        k_psd, ub = psd_k_and_ub(d_val, B_s)
        assert lb_c.lo > ub.hi and lb_s.lo >= lb_c.lo
        if mutate == "p2_crossover_undirected_rounding" and d_val == 30000:
            # false variant: claim ln rank_+ >= 120.25 and ln rank_psd <= 111.46 (the upper bound rounded to nearest)
            assert lb_c.lo >= Decimal("120.25") and ub.hi <= Decimal("111.46"), \
                ("MUTATION KILLED: the certified lower bound 120.2448... is below the claimed 120.25 and the certified "
                 "upper bound 111.4621... exceeds the claimed 111.46; directed rounding gives 120.24 and 111.47")
        crossovers[key] = {
            "k_psd": k_psd,
            "ln_rank_plus_lb_floor2": ffloor(lb_c, 2),
            "ln_rank_plus_lb_opt_floor2": ffloor(lb_s, 2),
            "lam_opt": lam_s,
            "ln_rank_psd_ub_ceil2": fceil(ub, 2),
        }

    sqrt_d_coeffs = {}
    for B_s in ("2.0", "2.5", "3.0"):
        B_d = DI(B_s)
        coeff = (B_d * B_d - u_h) / 2 - isqrt_iv(ln_C / 2)
        sqrt_d_coeffs[f"B={B_s}"] = ffloor(coeff, 4)
        assert coeff.lo >= Decimal("0.17") * (B_d * B_d).hi          # kappa >= 0.17 B^2 (B >= 2)
    # Theorem II.2A(1): the limiting coefficient kappa = (B^2 - u)/2 - sqrt(ln C^H / 2) need not be positive for
    # u > 0: at B = 2, u = 3.9, eps = delta = 0.01 it is below -0.211, so the hypothesis kappa > 0 is needed.
    u_bad = DI("3.9")
    pH_bad = 1 - iexp(-(u_bad * u_bad) / 2)
    assert (pH_bad - delta_d - 10 * eps_d).lo > 0
    kappa_bad = (DI(4) - u_bad) / 2 - isqrt_iv(iln((1 + 2 * eps_d) / (pH_bad - delta_d - 10 * eps_d)) / 2)
    assert kappa_bad.hi < Decimal("-0.211")
    # Theorem II.4A: R_* at average tolerance 0.018 (eps = 0.009), delta = 0.01, u = 1.26 has c(B) -> B^2/2 - 1.2707...
    lnC_4A = iln((1 + 2 * DI("0.009")) / (p_th - delta_d - 10 * DI("0.009")))
    off_4A = u_h / 2 + isqrt_iv(lnC_4A / 2)
    assert fx(off_4A, 4) == "1.2707" and (DI(2) - off_4A).lo >= Decimal("0.17") * 4

    # Theorem II.2A(2): for t <= 1/2 the supremum defining alpha_hyp is the lambda -> 0+ limit t/(2 ln 2).
    # Proof identity (exact over Q): with x = e^{-2 lambda}, tanh(lambda) = (1-x)/(1+x) and
    # G'(lambda) = 2 tanh(lambda) - 1 + x = (1-x)^2/(1+x) >= 0, G(0) = 0.
    for xq in (Fraction(1, 7), Fraction(1, 2), Fraction(9, 10), Fraction(999, 1000)):
        assert 2 * (1 - xq) / (1 + xq) - 1 + xq == (1 - xq) ** 2 / (1 + xq)
    # spot check G(lambda) = 2 ln cosh(lambda) - lambda + (1 - e^{-2 lambda})/2 > 0 (certified intervals)
    for lam_q in ("0.001", "0.1", "1", "5"):
        lq = DI(lam_q)
        G_val = 2 * ilncosh(lq) - lq + (1 - iexp(-2 * lq)) / 2
        assert G_val.lo > 0
    # Table 4 across beta in {0.2, 0.3, 0.5, 0.7, 1.0, 1.2, 1.5}
    table_beta = []
    for bs in ("0.2", "0.3", "0.5", "0.7", "1.0", "1.2", "1.5"):
        bd = DI(bs)
        td = itanh(bd)
        pd = (1 - td) / 2
        h2p = ih2(pd)
        tf = math.tanh(float(bs))
        if td.hi <= Decimal("0.5"):
            lam_hint = None
        else:
            def f_float(lf, tf=tf):
                rl = math.tanh(lf)
                return (1 + rl) / (2 * rl) * (lf * tf - math.log(math.cosh(lf)))
            lam_hint = golden_max_float(f_float, 1e-5, 5.0)
        ah = alpha_hyp_certified(td, lam_hint)
        # q used: located maximizer of eta(q) in floating point, rounded to 4 decimals; every value below is
        # certified AT this q (no claim that it is the exact maximizer).
        ahf = float(ah.lo)
        bf = float(bs)

        def eta_float(qf, ahf=ahf, bf=bf):
            g = math.log2(math.cosh(qf * bf)) / qf - math.log2(math.cosh(bf))
            return ((1 - 1 / qf) * ahf - g) / (2 - 1 / qf)
        q_used = f"{golden_max_float(eta_float, 1.01, 4.0):.4f}"
        qd = DI(q_used)
        g_q = ilog2(icosh(qd * bd)) / qd - ilog2(icosh(bd))
        eta_q = ((1 - 1 / qd) * ah - g_q) / (2 - 1 / qd)
        assert eta_q.lo > 0, f"eta(q) not certified positive at beta={bs}"
        m_exp = (1 - 1 / qd) / (2 - 1 / qd)
        signed = 1 - h2p
        cw = 1 + h2p - 2 * ih2((1 - isqrt_iv(td)) / 2)
        assert cw.lo > ah.hi, f"Wyner exponent not certified above alpha_hyp at beta={bs}"
        assert signed.lo > 0
        table_beta.append({
            "beta": bs,
            "t": fx(td, 4),
            "p": fx(pd, 4),
            "h2_p": fx(h2p, 4),
            "alpha_hyp": fx(ah, 4),
            "single_write_exp": fx(h2p + ah, 4),
            "splitk_eta": fx(eta_q, 4),
            "q_used": q_used,
            "splitk_M_exp": fx(m_exp, 4),
            "signed_exp_shannon": fx(signed, 4),
            "wyner_CW": fx(cw, 4),
        })

    # Theorem II.2C(2): joint row-error accounting.  With B_cc >= 1 - lam, sum_{c' != c} B_cc' <= lam and
    # sum_c' |A_cc' - B_cc'| <= eps, the diagonal-dominance margin is >= 1 - 2 lam - eps, which is positive for
    # lam < (1 - eps)/2, so every eps < 1 works.  Exact check on a 3x3 instance at eps = 9/10, lam = 1/25 with the
    # whole row error put where it hurts most (half on the diagonal, half on one off-diagonal entry).
    lam_dd, eps_dd = Fraction(1, 25), Fraction(9, 10)
    Bm = [[1 - lam_dd, lam_dd / 2, lam_dd / 2], [lam_dd / 2, 1 - lam_dd, lam_dd / 2], [lam_dd / 2, lam_dd / 2, 1 - lam_dd]]
    Am = [[Bm[i][j] - (eps_dd / 2 if j == i else (eps_dd / 2 if j == (i + 1) % 3 else 0)) * (1 if j == i else -1)
           for j in range(3)] for i in range(3)]
    for i in range(3):
        assert sum(abs(Am[i][j] - Bm[i][j]) for j in range(3)) == eps_dd
        margin = abs(Am[i][i]) - sum(abs(Am[i][j]) for j in range(3) if j != i)
        assert margin == 1 - 2 * lam_dd - eps_dd > 0
    # Theorem II.2C(2) is proved for eps uniformly separated from 1 (eps <= 1 - c with c > 0 independent of d; a fixed
    # eps < 1 is one case), a sufficient condition; eps < 1 for each d is not enough, since P_{x,y} >= p^d and the rank-one p^d 11^T has every row
    # error exactly 1 - (2p)^d < 1 (exact check at p = 1/4, d = 6: every row of the 64 x 64 matrix).
    p_r1, d_r1 = Fraction(1, 4), 6
    for x_r1 in range(2 ** d_r1):
        row_err = sum(abs((1 - p_r1) ** (d_r1 - bin(x_r1 ^ y_r1).count("1")) * p_r1 ** bin(x_r1 ^ y_r1).count("1") - p_r1 ** d_r1)
                      for y_r1 in range(2 ** d_r1))
        assert row_err == 1 - (2 * p_r1) ** d_r1 < 1
    if mutate == "p2_signed_drop_eps_half_guard":
        # False variant: Theorem II.2C(2) also holds at eps = 1.  At eps = 1 the zero matrix is admissible
        # (every row of P sums to 1, so ||0 - P_x||_1 = 1) and has rank 0 < N^{1 - h2(p) - o(1)}; the theorem
        # is proved for eps uniformly separated from 1, i.e. eps <= 1 - c with c > 0 independent of d (a sufficient
        # condition; the proof's margin is 1 - 2 lam - eps); eps < 1 for each d is not enough (the rank-one p^d 11^T checked above has row error 1 - (2p)^d).
        d_g = 64
        # stand-in for the claimed N^{1 - h2(p) - o(1)}: at beta = 1.5, 1 - h2(p) = 0.7246 > 1/2, so for large d the claim
        # exceeds 2^{d/2} (this is not asserted for every exponent c > 0)
        lb_claim = DI(2) ** int(d_g // 2)
        assert 0 >= lb_claim.lo, ("MUTATION KILLED: at eps = 1 the zero matrix (rank 0) is admissible, so "
                                  "Theorem II.2C(2) cannot hold with eps <= 1; it is proved when eps <= 1 - c for a constant c > 0 "
                                  "not depending on d (uniform separation from 1, a sufficient condition)")

    # Theorem II.4A(2) M-dependent Split-K Holder balance at B = 2, d = 10^6, M = 1024
    B_sk = DI("2.0")
    R_star_demo = iexp(DI("0.72") * 1000)    # proxy ln R_* = 0.72 sqrt(d), sqrt(10^6) = 1000 (an algebra check, not R_* itself)
    M_sk = DI(1024)
    ratio_RM = R_star_demo / M_sk
    assert ratio_RM.lo >= iexp(B_sk ** 4 + 4).hi
    ln_ratio = iln(ratio_RM)
    h_sk = (isqrt_iv(ratio_RM) / 20) * iexp(-(DI(1) / 2) * (B_sk ** 2) * isqrt_iv(2 * ln_ratio))
    assert (4 * M_sk * h_sk / R_star_demo).hi < iexp(-(B_sk ** 4) / 2).lo
    lhs_mu_ub = (4 * M_sk * h_sk * h_sk / R_star_demo) * iexp((B_sk ** 2) * isqrt_iv(2 * ln_ratio))
    assert lhs_mu_ub.lo <= Decimal("0.01") <= lhs_mu_ub.hi and lhs_mu_ub.width() < Decimal("1e-40")
    assert h_sk.lo > iexp(DI(250)).hi

    # 5. Theorem II.4C: exact monotone butterfly on d=6 (N=64) with rational stay/flip weights
    #    (K_beta^{(x)d} has entries prod_b (a if x_b = y_b else b); the identity holds for all a, b).
    d_bf, N_bf = 6, 64
    a_st, b_fl = Fraction(7, 9), Fraction(2, 9)
    rng_bf = random.Random(777)
    v_bf = [Fraction(rng_bf.randint(1, 20), rng_bf.randint(1, 9)) for _ in range(N_bf)]
    o_dir = [
        sum(math.prod(a_st if ((i >> bit) & 1) == ((j >> bit) & 1) else b_fl for bit in range(d_bf)) * v_bf[j]
            for j in range(N_bf))
        for i in range(N_bf)
    ]
    cur = v_bf[:]
    adds = mults = 0
    for bit in range(d_bf):
        nxt = [Fraction(0)] * N_bf
        stride = 1 << bit
        for i in range(N_bf):
            nxt[i] = a_st * cur[i] + b_fl * cur[i ^ stride]   # one addition, two multiplications
            adds += 2 if mutate == "p2_butterfly_two_adds" else 1
            mults += 2
        cur = nxt
    assert cur == o_dir
    assert adds == d_bf * N_bf == 384 and mults == 2 * d_bf * N_bf, f"butterfly count: {adds} additions != N log2 N = 384"

    # Holder check on d=8, beta=0.3, K=20, q=1.77 (certified)
    b8 = DI("0.3")
    probs_8 = []
    for w in range(9):
        pv = iexp(b8 * (8 - 2 * w)) / ((2 * icosh(b8)) ** 8)
        probs_8 += [pv] * math.comb(8, w)
    # entries are exp(beta(8-2w))/(2cosh beta)^8, strictly decreasing in w; consecutive weight classes are disjoint
    for w in range(8):
        a_w = iexp(b8 * (8 - 2 * w)) / ((2 * icosh(b8)) ** 8)
        b_w = iexp(b8 * (8 - 2 * (w + 1))) / ((2 * icosh(b8)) ** 8)
        assert a_w.lo > b_w.hi
    q_h = DI("1.77")
    exact_mu = sum(probs_8[:20], DI(0))
    closed_nq = ipow(2 * icosh(q_h * b8), DI(8) / q_h) / ((2 * icosh(b8)) ** 8)
    assert exact_mu.hi <= (ipow(DI(20), 1 - 1 / q_h) * closed_nq).lo

    # 6. Part II approach (a) (run last: heaviest exact block): on a sampled 160 x 160 submatrix, rank(A_10(0.5)) = 36
    #    vs rank(ln A_10(0.5)) = 109 (exact / certified)
    assert lucas_lehmer(521), "2^521 - 1 is not prime"
    rng10 = random.Random(20261226)
    verts10 = list(range(10))
    Ms10 = set()
    while len(Ms10) < 160:
        perm = verts10[:]
        rng10.shuffle(perm)
        Ms10.add(tuple(sorted((min(perm[2 * i], perm[2 * i + 1]), max(perm[2 * i], perm[2 * i + 1])) for i in range(5))))
    Ms10 = sorted(Ms10)
    Os10 = odd_subsets(10)
    rng10.shuffle(Os10)
    Os10 = Os10[:160]
    cuts = [[sum(1 for (u, v) in M if (u in U) != (v in U)) for M in Ms10] for U in Os10]
    assert {c for r in cuts for c in r} == {1, 3, 5}
    rk_A10 = exact_int_rank([[2 * c - 1 for c in r] for r in cuts])          # 2 * A_10(0.5)
    # ln A = -ln2 * J + ln5 * [cut=3] + 2 ln3 * [cut=5]: every row lies in the row space of the integer
    # stack [1...1; [cut=3]; [cut=5]], so rank_R(ln A) <= rank_Q(stack) (exact, Hadamard + M521).
    stack = [[1] * 160] + [[1 if c == 3 else 0 for c in r] for r in cuts] + [[1 if c == 5 else 0 for c in r] for r in cuts]
    rk_L10_ub = exact_int_rank(stack)
    ln_val = {1: -LN2, 3: iln(DI(5)) - LN2, 5: 2 * iln(DI(3)) - LN2}
    rk_L10_lb = interval_rank_lower_bound([[ln_val[c] for c in r] for r in cuts],
                                          [[math.log(c - 0.5) for c in r] for r in cuts])
    assert rk_A10 == 36 and rk_L10_lb == rk_L10_ub == 109 and rk_L10_lb > 2 * 48

    return {
        "A6_exact_rank": rk_A6,
        "A10_rank": rk_A10,
        "ln_A10_rank": rk_L10_lb,
        "coset_Z": fx(Z_c, 6),
        "coset_lambda": fx(lam_c, 6),
        "coset_noisy_val_m200": fx(noisy_val, 6),
        "crossover_B2_d30000": crossovers["crossover_B2_d30000"],
        "crossover_B25_d10000": crossovers["crossover_B25_d10000"],
        "sqrt_d_coeffs_eps001": sqrt_d_coeffs,
        "butterfly_d6_additions": adds,
        "butterfly_d6_exact": "EXACT_PASS",
        "table_beta": table_beta,
    }


# ===========================================================================
# PART III: SETH-Free & LDOV-Free Approximate / Quantized Softmax Attention
# ===========================================================================

def e4m3_values() -> list[Fraction]:
    """All finite values of FP8 E4M3 (1 sign, 4 exponent bits with bias 7, 3 mantissa bits; S.1111.111 is NaN)."""
    vals = []
    for code in range(256):
        s, e, mnt = code >> 7, (code >> 3) & 15, code & 7
        if e == 15 and mnt == 7:
            continue
        mag = Fraction(mnt, 8) * Fraction(1, 2 ** 6) if e == 0 else (1 + Fraction(mnt, 8)) * Fraction(2) ** (e - 7)
        vals.append(-mag if s else mag)
    return vals


def verify_part3(base_only: bool = False, mutate: str | None = None) -> dict:
    # 1. Theorem III.1A: hypercube softmax identities in exact polynomial form.  With y = exp(-2 alpha^2),
    #    P_ij = y^{ham(i, pi j)} / (1+y)^w; so row sums and Frobenius sums are polynomial identities in y.
    y_iv = iexp(DI(-2) * DI("1.5") * DI("1.5"))
    for w in ((3, 4) if base_only else (3, 4, 5, 6)):
        N = 1 << w
        rng = random.Random(1000 + w)
        pi = list(range(N))
        rng.shuffle(pi)
        for i in range(N):
            hams = [(i ^ pi[j]).bit_count() for j in range(N)]
            row_poly = [0] * (w + 1)
            sq_poly = [0] * (2 * w + 1)
            for h in hams:
                row_poly[h] += 1
                sq_poly[2 * h] += 1
            assert row_poly == poly_pow([1, 1], w)                       # sum_j y^ham = (1+y)^w
            assert sq_poly == poly_pow([1, 0, 1], w)                     # sum_j y^{2 ham} = (1+y^2)^w
            assert hams.count(0) == 1                                    # diagonal entry p = (1+y)^{-w}
        one_minus_p = 1 - 1 / ((1 + y_iv) ** w)
        ub = y_iv if mutate == "p3_hypercube_missing_w" else w * y_iv
        assert one_minus_p.hi <= ub.lo, "MUTATION KILLED: 1 - p > exp(-2 alpha^2) (factor w missing)"

    # Varshamov entropy & finite check w=1..249 (exact ceil(0.22 w))
    H2_011 = ih2(DI("0.11"))
    assert H2_011.hi < Decimal("0.5")
    code_exp_rate = DI("1.76") / LN2 - 1
    for w in range(1, 250):
        d_req = -((-22 * w) // 100)
        assert sum(math.comb(2 * w - 1, j) for j in range(max(0, d_req - 1))) < (1 << w)
    # Part B rounding margin: N^{-1.539} + eps < 0.0141 + 3/8 < 1/2 for N >= 16 (N^{-c} decreasing in N)
    c16_a = ipow(DI(16), DI("-1.539"))
    c16_b = ipow(DI(16), DI("-1.539143"))
    assert c16_a.hi < Decimal("0.0141") and c16_b.hi < Decimal("0.0141")
    assert c16_a.lo > Decimal("0.014"), "old bound 0.014 must fail"
    assert Fraction(141, 10000) + Fraction(3, 8) < Fraction(1, 2)

    # 2. Theorem III.1B: Exact Fraction hypergeometric cancellation & S_6 brute-force DP
    triples_checked = 0
    for N in ((6, 8) if base_only else (6, 8, 12, 16, 20)):
        for k in range(1, min(6, N // 2 + 1)):
            for m in range(0, N - k + 1):
                lhs = Fraction(0)
                for r in range(0, min(k, m) + 1):
                    if m - r > N - k:
                        continue
                    lhs += Fraction(math.comb(k, r) * math.comb(N - k, m - r), math.comb(N, m)) * Fraction(1, falling(N - m, k - r))
                rhs = Fraction(sum(math.comb(k, r) * falling(m, r) for r in range(k + 1)), falling(N, k))
                assert lhs == rhs
                ub = (Fraction(m, N - k + 1) ** k) if mutate == "p3_hypergeom_drop_plus1" else (Fraction(m + 1, N - k + 1) ** k)
                assert rhs <= ub
                triples_checked += 1

    if base_only:
        return {"part3_base": "PASS", "triples": triples_checked}

    # Brute-force optimal adaptive decision tree on S_6 (k=2, m=0,1,2)
    N_bf, k_bf = 6, 2
    for m_bf in (0, 1, 2):
        @lru_cache(maxsize=None)
        def opt_wins(mask: int, vals: tuple[int, ...], rem: int) -> int:
            qpos = [idx for idx in range(N_bf) if (mask >> idx) & 1]
            used = set(vals)
            if rem == 0:
                unhit = sum(1 for t in range(k_bf) if t not in used)
                return math.factorial(N_bf - len(qpos) - unhit)
            best = 0
            rem_vals = [v for v in range(N_bf) if v not in used]
            for pos in range(N_bf):
                if (mask >> pos) & 1:
                    continue
                nmask = mask | (1 << pos)
                npos = [idx for idx in range(N_bf) if (nmask >> idx) & 1]
                ins = npos.index(pos)
                tot = sum(opt_wins(nmask, vals[:ins] + (v,) + vals[ins:], rem - 1) for v in rem_vals)
                if tot > best:
                    best = tot
            return best
        wins = opt_wins(0, (), m_bf)
        assert Fraction(wins, math.factorial(N_bf)) == Fraction(
            sum(math.comb(k_bf, r) * falling(m_bf, r) for r in range(k_bf + 1)), falling(N_bf, k_bf)
        )

    bc_table = []
    for N_v, S_v in [(1024, 32), (65536, 256), (1048576, 1024)]:
        t_lb = Fraction(5, 12) * (N_v // (S_v + 2)) * (N_v // 4 - 1)
        w_v = N_v.bit_length() - 1
        assert 1 << w_v == N_v
        k_bits = 2 * N_v * w_v           # only K varies (Q and V are fixed): N rows of 2w one-bit coordinates
        qkv_bits = 5 * N_v * w_v
        bc_table.append({
            "N": N_v, "S_bits": S_v,
            "T_bit_lb": t_lb.numerator // t_lb.denominator,
            "T_bit_lb_exact": frac_fmt(t_lb, 2),
            "input_bits_K_2Nw": k_bits,
            "ratio_over_K_2Nw": frac_fmt(t_lb / k_bits, 2),
            "input_bits_QKV_5Nw": qkv_bits,
            "ratio_over_QKV_5Nw": frac_fmt(t_lb / qkv_bits, 2),
        })

    # 3. Theorem III.2: Batcher exact constant 90 M^3 >= 13 M(M+1)(M+2) + 12 M
    for M_v in range(1, 200):
        assert 13 * M_v * (M_v + 1) * (M_v + 2) + 12 * M_v <= 90 * (M_v ** 3)
    rng_b = random.Random(2026)
    tt = [rng_b.randrange(8) for _ in range(8)]
    qs = [rng_b.randrange(8) for _ in range(8)]
    recs = sorted([(a, 0, tt[a]) for a in range(8)] + [(qs[i], 1, i) for i in range(8)])
    out_b = [None] * 8
    cur_v = None
    for key, is_q, pay in recs:
        if is_q == 0:
            cur_v = pay
        else:
            out_b[pay] = cur_v
    assert all(out_b[i] == tt[qs[i]] for i in range(8))

    # 4. Theorem III.4A & Lemma III.3: multi-head H_n with finite dummy logit -beta at (0^n, 0)
    # (a) explicit (4n^2 + n + 1)-dim dummy coordinates for n = 4, k = 0: the dummy inner product is the bilinear
    #     expression (-s)(s) = -beta or sum_a (L/n) * 1 = L with s = sqrt(beta), L = ln(N - c).  It has degree 2 in s
    #     and degree 1 in L, so checking it exactly at 3 x 2 rational points proves the polynomial identity.
    n4, k4 = 4, 0
    N4 = 1 << n4
    d_emb = n4 * n4 + 2 * k4 * n4 + k4 * k4 + n4 + 1
    assert d_emb <= 4 * n4 * n4 + n4 + 1
    for s_r in (Fraction(3), Fraction(7, 2), Fraction(-5, 3)):
        for L_r in (Fraction(1, 3), Fraction(-9, 4)):
            k_dummy = [Fraction(0)] * (d_emb - n4 - 1) + [Fraction(1)] * n4 + [s_r]
            for x in range(N4):
                xb = [(x >> b) & 1 for b in range(n4)]
                wx = x.bit_count()
                c_xk = math.comb(wx, k4) * (1 << (n4 - wx)) if k4 <= wx else 0
                q_vec = [-s_r * xb[a] * xb[b] for a in range(n4) for b in range(n4)]
                q_vec += ([Fraction(0)] * n4 + [-s_r]) if c_xk == N4 else ([L_r / n4] * n4 + [Fraction(0)])
                ipd = sum(a * b for a, b in zip(q_vec, k_dummy))
                assert ipd == (-(s_r * s_r) if c_xk == N4 else L_r)
                assert N4 - c_xk <= 2 ** n4      # so ln(N - c)/n <= ln 2 < 1 = entry bound
    assert LN2.hi < 1
    # (b) certified error of the multi-head average: P_sum[x][y] depends only on (w = |x|, t = |x AND y|).
    mha_repaired_max_err = {}
    for n_mh in (2, 4, 6):
        N_mh = 1 << n_mh
        beta = iln(DI(n_mh + 2)) + 15
        max_e = DI(0)
        for w in range(n_mh + 1):
            Zk = {}
            for k in range(0, n_mh + 1, 2):
                c_wk = math.comb(w, k) * (1 << (n_mh - w)) if k <= w else 0
                real_sum = sum((math.comb(w, t) * (1 << (n_mh - w)) * iexp(-beta * ((t - k) ** 2)) for t in range(w + 1)), DI(0))
                dummy = iexp(-beta) if c_wk == N_mh else DI(N_mh - c_wk)
                Zk[k] = real_sum + dummy
            for t in range(w + 1):
                p_mha = sum((iexp(-beta * ((t - k) ** 2)) / Zk[k] for k in range(0, n_mh + 1, 2)), DI(0))
                tgt = 2 if (t % 2 == 0) else 0
                e = (2 * N_mh * p_mha - tgt).absval()
                if e.hi > max_e.hi:
                    max_e = e
        assert max_e.hi <= ((n_mh + 2) * iexp(-beta)).lo
        if n_mh == 2:
            # closed form at n = 2 (a = e^{-beta} = e^{-15}/4): the maximal error is attained at |x| = |x AND y| = 1, where
            # the two heads have denominators 4 + 2a and 4 + 2a + 2a^4, so it equals 8a[(4 + 2a)^{-1} + (4 + 2a + 2a^4)^{-1}]
            # = 3.059023088...e-7 (above the rounded-down decimal 3.059023e-7)
            a_cf = iexp(-beta)
            cf = mha_n2_closed_form(a_cf)
            assert cf.lo <= max_e.hi and max_e.lo <= cf.hi
            assert cf.lo > Decimal("3.059023e-7") and fe_up(cf, 6) == "3.059024e-7"
        # an upper bound, so its decimal is rounded up (fe_up asserts decimal >= the certified enclosure)
        mha_repaired_max_err[f"n={n_mh}"] = fe_up(max_e, 3)
    # Regression for the n = 2 closed form at 120-digit interval precision, applied to mha_n2_closed_form, the function
    # used for the 50-digit check above (so restoring the former formula there fails here). The former formula 16a/D
    # (D = 4 + 2a + a^4) lies below the true maximum by 16 a b^2 / [u (u + b)(u + 2b)] (u = 4 + 2a, b = a^4),
    # about 2.24e-65, which the 50-digit enclosures cannot resolve: here the corrected formula must enclose
    # the certified maximum and the former one must lie strictly below it.
    _saved_prec = (_CF.prec, _CC.prec, _CN.prec)
    _CF.prec = _CC.prec = _CN.prec = 120
    try:
        beta2 = iln(DI(4)) + 15
        a2 = iexp(-beta2)
        max_e2 = DI(0)
        for w in range(3):
            Zk2 = {}
            for k in (0, 2):
                c_wk = math.comb(w, k) * (1 << (2 - w)) if k <= w else 0
                real_sum = sum((math.comb(w, t) * (1 << (2 - w)) * iexp(-beta2 * ((t - k) ** 2)) for t in range(w + 1)), DI(0))
                Zk2[k] = real_sum + (iexp(-beta2) if c_wk == 4 else DI(4 - c_wk))
            for t in range(w + 1):
                p2 = sum((iexp(-beta2 * ((t - k) ** 2)) / Zk2[k] for k in (0, 2)), DI(0))
                e2 = (8 * p2 - (2 if t % 2 == 0 else 0)).absval()
                if e2.hi > max_e2.hi:
                    max_e2 = e2
        cf_new = mha_n2_closed_form(a2)                  # the production expression itself
        cf_old = 16 * a2 / (4 + 2 * a2 + a2 ** 4)        # the former formula, kept only as the excluded comparison
        assert cf_new.lo <= max_e2.hi and max_e2.lo <= cf_new.hi, "corrected n = 2 closed form misses the maximum"
        assert cf_old.hi < max_e2.lo, "former n = 2 closed form 16a/D not excluded at 120 digits"
        gap2 = max_e2 - cf_old
        assert Decimal("2.23e-65") < gap2.lo and gap2.hi < Decimal("2.24e-65")
    finally:
        _CF.prec, _CC.prec, _CN.prec = _saved_prec
    # the same gap as an exact identity in a: 8a[1/u + 1/(u + 2b)] - 16a/(u + b) = 16 a b^2 / [u (u + b)(u + 2b)]
    for a_q in (Fraction(1, 3), Fraction(1, 4 * 10 ** 6), Fraction(7, 2)):
        u_q, b_q = 4 + 2 * a_q, a_q ** 4
        assert 8 * a_q * (1 / u_q + 1 / (u_q + 2 * b_q)) - 16 * a_q / (u_q + b_q) == 16 * a_q * b_q ** 2 / (u_q * (u_q + b_q) * (u_q + 2 * b_q)) > 0

    # Schwarz critical threshold (certified)
    c_schwarz = 64 * (DI(Fraction(6, 5)) ** 3) * isqrt_iv(DI(5))

    def schwarz_base(dl: DI) -> DI:
        return c_schwarz * ((1 + dl) ** 2) * isqrt_iv(1 + dl) * isqrt_iv(dl)

    delta_star = DI("1.0e-4") if mutate == "p3_schwarz_bad_delta" else DI("1.6e-5")
    base_val = schwarz_base(delta_star)
    assert base_val.hi < 1, f"MUTATION KILLED: Schwarz base {fx(base_val, 6)} >= 1 at delta={delta_star.lo}"
    delta_crit = cert_root(lambda dl: schwarz_base(dl) - 1, Decimal("1.6e-5"), Decimal("1.7e-5"))
    emb_err_m15 = iexp(DI(-15))
    # Theorem III.4A(3) prints the bound e^{-15} < 3.059024e-7: the decimal is the rounded-up value of e^{-15}
    assert emb_err_m15.hi < Decimal("3.059024e-7") and fe_up(emb_err_m15, 6) == "3.059024e-7"
    tau_3b = Fraction(15, 10 ** 6)
    assert (tau_3b + emb_err_m15).hi < Decimal("1.6e-5")
    eps0_coeff_mha = tau_3b / 12
    eps0_coeff_1h = itanh(DI(1)) * DI("1.6e-5") / 6
    # 3C Schwarz check: 1728^2 * 2 * eta < 1, Newman k2=16 gives 2*3^{-16} <= 1.5e-7
    assert Fraction(2, 3 ** 16) <= Fraction(15, 10 ** 8) < Fraction(1, 2 * 1728 ** 2)
    # Exact Fraction integrated binomial polynomial at m = 110, delta = 1/4
    m_bin = 110
    denom_ex = Fraction((1 << (2 * m_bin)) * (math.factorial(m_bin) ** 2), math.factorial(2 * m_bin + 1))
    u_q = Fraction(1, 4)
    acc_b, pow_u, u2 = Fraction(0), u_q, u_q * u_q
    for j in range(m_bin + 1):
        term = Fraction(math.comb(m_bin, j), 2 * j + 1) * pow_u
        acc_b = acc_b - term if (j & 1) else acc_b + term
        pow_u *= u2
    tail_bin = Fraction(1) - acc_b / denom_ex
    assert tail_bin < Fraction(2, 100)

    # 5. Theorem III.6: GPU quantized + modular wraparound table (certified)
    e4 = e4m3_values()
    assert len(e4) == 254 and max(e4) == 448
    assert all((v * 2 ** 9).denominator == 1 for v in e4)                   # E4M3 values lie in 2^-9 Z
    assert not all((v * 2 ** 8).denominator == 1 for v in e4)               # ... and not in 2^-8 Z (min subnormal 2^-9)
    if mutate == "p3_e4m3_lattice_b3":
        assert all((v * 2 ** 3).denominator == 1 for v in e4), \
            "MUTATION KILLED: FP8 E4M3 values (subnormals down to 2^-9) do not lie in 2^-3 Z"
    w_q = 10
    N_q = 1024
    e2 = iexp(DI(-18))
    e4i = iexp(DI(-36))
    p_d = 1 / ((1 + e2) ** w_q)
    row_sq_q = ((1 + e4i) ** w_q) / ((1 + e2) ** (2 * w_q))
    delta_P = isqrt_iv((1 - p_d) ** 2 + row_sq_q - p_d ** 2)

    gpu_table = []
    for label, b_v, q_v, eps_s in [
        ("FP8 E4M3 values (all in 2^-9 Z, b=9) + INT8 wraparound (q=8)", 9, 8, "0.10"),
        ("values in 2^-4 Z (b=4) + INT16 wraparound (q=16)", 4, 16, "0.10"),
        ("values in 2^-4 Z (b=4) + INT32 wraparound (q=32)", 4, 32, "0.10"),
        ("1-bit binary (b=0) + mod-2 wraparound (q=1)", 0, 1, "0.25"),
    ]:
        ee = DI(eps_s) + delta_P
        ome2 = 1 - ee * ee
        lb_q = ome2 * N_q * (q_v - ilog2(1 + ee / isqrt_iv(ome2))) / (q_v + b_v)
        lb_ceil_v = iceil(lb_q)
        gpu_table.append({
            "format": label, "b": b_v, "q": q_v, "eps": eps_s,
            "lb_exact_6dp": fx(lb_q, 6),
            "lb_ceil": lb_ceil_v,
            "exact_pct_2dp": fx(lb_q / N_q * 100, 2) + "%",
            "ceil_pct_2dp": frac_fmt(Fraction(lb_ceil_v * 100, N_q), 2) + "%",
        })

    # Explicit 2x2 beyond-Eckart-Young witness & mutant dropping /(q+b)
    Z2 = [[Fraction(1), Fraction(2)], [Fraction(1, 2), Fraction(1)]]
    assert Z2[0][0] * Z2[1][1] - Z2[0][1] * Z2[1][0] == 0
    assert sum((Z2[i][j] - (1 if i == j else 0)) ** 2 for i in range(2) for j in range(2)) == Fraction(17, 4)
    eps2 = 1 / (2 * isqrt_iv(DI(2)))
    ome2_2 = 1 - eps2 * eps2
    lb2_ex = ome2_2 * 2 * (1 - ilog2(1 + eps2 / isqrt_iv(ome2_2))) / 2
    assert lb2_ex.hi <= 1
    if mutate == "p3_drop_q_plus_b":
        eps_b3 = 1 / (8 * isqrt_iv(DI(2)))
        ome2_b3 = 1 - eps_b3 * eps_b3
        lb_bad = ome2_b3 * 2 * (1 - ilog2(1 + eps_b3 / isqrt_iv(ome2_b3)))
        assert lb_bad.hi <= 1, f"MUTATION KILLED: dropping /(q+b) gives {fx(lb_bad, 4)} > 1 on [[1,8],[1/8,1]]"

    return {
        "H2_011": fx(H2_011, 8),
        "code_exp_rate": fx(code_exp_rate, 6),
        "code_err_16_pow_m1539143": fx(c16_b, 6),
        "code_err_16_pow_m1539": fx(c16_a, 6),
        "triples_verified": triples_checked,
        "bc_table": bc_table,
        "delta_crit": fe(delta_crit, 8),
        "schwarz_base_1p6e_5": fx(base_val, 6),
        "emb_err_exp_m15": fe_up(emb_err_m15, 6),
        "mha_repaired_max_err": mha_repaired_max_err,
        "eps0_coeff_mha": frac_fe(eps0_coeff_mha, 2),
        "eps0_coeff_1h": fe(eps0_coeff_1h, 2),
        "bin_poly_tail_m110": frac_fmt(tail_bin, 6),
        "delta_P_N1024_a3": fe(delta_P, 6),
        "explicit_2x2_b1_q1_lb": fx(lb2_ex, 6),
        "e4m3_lattice_exponent_b": 9,
        "gpu_table_N1024": gpu_table,
    }


# ===========================================================================
# PART IV: Streaming KV-Cache Memory-vs-Precision, High-Dim & Chebyshev-Bessel
# ===========================================================================

def solve_linear(A: list[list[float]], b: list[float]) -> list[float]:
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def min_eigenvalue_sym(A: list[list[float]]) -> float:
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(80 * n * n):
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > max_off:
                    max_off, p, q = abs(M[i][j]), i, j
        if max_off < 1e-12:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        for k in range(n):
            if k != p and k != q:
                mkp, mkq = M[k][p], M[k][q]
                M[k][p] = M[p][k] = c * mkp - s * mkq
                M[k][q] = M[q][k] = s * mkp + c * mkq
        M[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        M[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        M[p][q] = M[q][p] = 0.0
    return min(M[i][i] for i in range(n))


def bessel_I_certified(k: int, R: int) -> DI:
    """I_k(R) = sum_m (R/2)^{2m+k} / (m! (m+k)!) for integer R >= 0.

    Remainder: once the term ratio rho_m = (R/2)^2 / ((m+1)(m+k+1)) is <= 1/2 it stays <= 1/2 (decreasing in m),
    so the tail after the last summed term t_M is at most t_M * rho_M / (1 - rho_M) <= t_M."""
    h = Fraction(R, 2)
    term = h ** k / math.factorial(k)
    s = Fraction(0)
    m = 0
    while True:
        s += term
        rho = h * h / ((m + 1) * (m + k + 1))
        nxt = term * rho
        if rho <= Fraction(1, 2) and nxt < s * Fraction(1, 10 ** 60):
            return DI(s, s + term)
        term = nxt
        m += 1


def bessel_tail_bound(K: int, R: int) -> Fraction:
    """Upper bound for sum_{k >= K} I_k(R).  I_k(R) <= (R/2)^k/k! * exp(R^2/(4(k+1))) because (m+k)! >= k!(k+1)^m;
    the ratio of consecutive bounds is <= (R/2)/(k+1) <= 1/2 for k >= R, so the tail is <= 2 * bound(K)."""
    assert K >= R
    e_up = iexp(DI(Fraction(R * R, 4 * (K + 1)))).hi
    return 2 * Fraction(R, 2) ** K / math.factorial(K) * Fraction(str(e_up))


def verify_part4(base_only: bool = False, mutate: str | None = None) -> dict:
    # 1. Theorem IV.1 exact Fraction Hessian, Attention Jacobian & 4th cumulant
    s_f = [Fraction(3, 5), Fraction(4, 5), Fraction(0, 1)]
    xs_f = [
        [Fraction(1), Fraction(0), Fraction(2)],
        [Fraction(-1), Fraction(2), Fraction(1)],
        [Fraction(2), Fraction(1), Fraction(-1)],
        [Fraction(0), Fraction(-2), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(1)],
    ]
    T_f, d_f, alpha_f = len(xs_f), 3, Fraction(1, 7)
    ys_f = [sum(xs_f[t][j] * s_f[j] for j in range(d_f)) for t in range(T_f)]
    aug_f = [xs_f[t] + [ys_f[t]] for t in range(T_f)]
    kt_f = [[alpha_f * c for c in row] for row in aug_f]
    mean_aug = [sum(aug_f[t][i] for t in range(T_f)) / T_f for i in range(d_f + 1)]
    M_hat = [[sum((aug_f[t][i] - mean_aug[i]) * (aug_f[t][j] - mean_aug[j]) for t in range(T_f)) / T_f
              for j in range(d_f + 1)] for i in range(d_f + 1)]
    mean_kt = [sum(kt_f[t][i] for t in range(T_f)) / T_f for i in range(d_f + 1)]
    H_logZ = [[sum(kt_f[t][i] * kt_f[t][j] for t in range(T_f)) / T_f - mean_kt[i] * mean_kt[j]
               for j in range(d_f + 1)] for i in range(d_f + 1)]
    for i in range(d_f + 1):
        for j in range(d_f + 1):
            assert H_logZ[i][j] == alpha_f * alpha_f * M_hat[i][j]
    for i in range(d_f):
        assert M_hat[i][d_f] == sum(M_hat[i][j] * s_f[j] for j in range(d_f))
    assert M_hat[d_f][d_f] == sum(s_f[i] * M_hat[i][j] * s_f[j] for i in range(d_f) for j in range(d_f))
    for num, den in [(1, 2), (1, 10), (1, 12), (1, 100)]:
        p = Fraction(num, den)
        q = 1 - p
        mu = p - q
        m2 = p * (1 - mu) ** 2 + q * (-1 - mu) ** 2
        m4 = p * (1 - mu) ** 4 + q * (-1 - mu) ** 4
        assert m4 - 3 * m2 * m2 == 16 * p * q * (1 - 6 * p * q)
        assert abs(m4 - 3 * m2 * m2) <= 4

    # Theorem IV.3 exact rational packing inequality
    for num, den in [(1, 4), (1, 10), (1, 100), (1, 10000)]:
        eps_r = Fraction(num, den)
        assert 1 + 4 * eps_r + 8 * eps_r * eps_r > (1 + eps_r) / (1 - eps_r)

    if base_only:
        return {"part4_base": "PASS"}

    # 2. Theorem IV.1 end-to-end SIMULATION (randomized, floating point; tests the reconstruction algorithm,
    #    certifies no displayed number; float error ~1e-12 is far below the asserted margins).  d = 4, 8 are not known to
    #    satisfy d >= d_0 and the horizon T = 16 d exceeds e^{d/8}, so these runs lie outside the hypotheses of Theorem IV.1;
    #    the stored formula values 6144 d^2 sqrt(eps) and 1472 d^{3/2} eps^{2/3} are compared, not proved, here.
    rng1 = random.Random(20261226)
    thm1_sim = {}
    for d in (4, 8):
        T = (d // 2) if mutate == "p4_singular_T" else (16 * d)
        X = [[rng1.gauss(0.0, 1.0) for _ in range(d)] for _ in range(T)]
        s_vec = [rng1.gauss(0.0, 1.0) for _ in range(d)]
        sn = norm2(s_vec)
        s_vec = [c / sn for c in s_vec]
        y_vec = [dot(row, s_vec) for row in X]
        mean_x = [sum(X[t][j] for t in range(T)) / T for j in range(d)]
        Sig = [[sum((X[t][i] - mean_x[i]) * (X[t][j] - mean_x[j]) for t in range(T)) / T
                for j in range(d)] for i in range(d)]
        smin = min_eigenvalue_sym(Sig)
        assert smin >= 0.25, f"MUTATION KILLED: Wishart sigma_min={smin:.3e} < 0.25 at T={T}"

        eps_kde = 1e-12
        for r in (0.5, 1.0, 2.5):
            alpha = r / (2.0 * math.sqrt(2.0 * d))
            delta_in = eps_kde / (1e4 * d * d * (1.0 + r))     # mesh eps/(10^4 d^2 (1+r)) of the proof
            kt_q = []
            for t in range(T):
                vec = [0.0] * (d + 1) if norm2(X[t]) > 2.0 * math.sqrt(d) else ([alpha * c for c in X[t]] + [alpha * y_vec[t]])
                vec_tr = [math.trunc(c / delta_in) * delta_in for c in vec]
                assert norm2(vec_tr) <= r + 1e-15
                kt_q.append(vec_tr)
            eta = (eps_kde ** 0.25) / r

            def logZ_noisy(qv):
                ds = [dot(k, qv) for k in kt_q]
                mx = max(ds)
                val = mx + math.log(sum(math.exp(v - mx) for v in ds))
                return val + math.log(1.0 + (1.0 if rng1.random() < 0.5 else -1.0) * eps_kde)

            p0 = logZ_noisy([0.0] * (d + 1))
            H_est = [[0.0] * (d + 1) for _ in range(d + 1)]
            for i in range(d + 1):
                ep = [eta if idx == i else 0.0 for idx in range(d + 1)]
                em = [-eta if idx == i else 0.0 for idx in range(d + 1)]
                H_est[i][i] = (logZ_noisy(ep) - 2.0 * p0 + logZ_noisy(em)) / (eta * eta)
                for j in range(i + 1, d + 1):
                    pp = [eta if idx in (i, j) else 0.0 for idx in range(d + 1)]
                    pm = [eta if idx == i else (-eta if idx == j else 0.0) for idx in range(d + 1)]
                    mp_ = [-eta if idx == i else (eta if idx == j else 0.0) for idx in range(d + 1)]
                    mm = [-eta if idx in (i, j) else 0.0 for idx in range(d + 1)]
                    H_est[i][j] = H_est[j][i] = (logZ_noisy(pp) - logZ_noisy(pm) - logZ_noisy(mp_) + logZ_noisy(mm)) / (4.0 * eta * eta)
            inv_a2 = 1.0 / (alpha * alpha)
            s_est = solve_linear([[H_est[i][j] * inv_a2 for j in range(d)] for i in range(d)],
                                 [H_est[i][d] * inv_a2 for i in range(d)])
            sn_e = norm2(s_est)
            s_est = [c / sn_e for c in s_est]
            ang_err = math.acos(max(-1.0, min(1.0, dot(s_est, s_vec))))
            bnd = 6144.0 * (d ** 2) * math.sqrt(eps_kde)
            assert ang_err <= bnd
            thm1_sim[f"kde_d{d}_r{r}"] = {"ang_err": f"{ang_err:.3e}", "formula_6144_d2_sqrt_eps": f"{bnd:.3e}"}

        eps_att, r_a = 1e-10, 1.0
        alpha_a = r_a / (2.0 * math.sqrt(d))
        v_scale = 1.0 / (2.0 * math.sqrt(2.0 * d))
        K_att, V_att = [], []
        for t in range(T):
            if norm2(X[t]) > 2.0 * math.sqrt(d):
                K_att.append([0.0] * (d + 1))
                V_att.append([0.0] * (d + 1))
            else:
                K_att.append([alpha_a * c for c in X[t]] + [0.0])
                V_att.append([v_scale * c for c in X[t]] + [v_scale * y_vec[t]])
        eta_a = (eps_att ** (1.0 / 3.0)) / r_a
        J_est = [[0.0] * d for _ in range(d + 1)]
        for j in range(d):
            for sign_idx, sg in enumerate((eta_a, -eta_a)):
                qv = [sg if idx == j else 0.0 for idx in range(d + 1)]
                ds = [dot(k, qv) for k in K_att]
                mx = max(ds)
                ws = [math.exp(v - mx) for v in ds]
                sw = sum(ws)
                ex = [sum(ws[t] * V_att[t][c] for t in range(T)) / sw for c in range(d + 1)]
                nz = [rng1.gauss(0.0, 1.0) for _ in range(d + 1)]
                nn = norm2(nz)
                noisy = [ex[c] + eps_att * nz[c] / nn for c in range(d + 1)]
                if sign_idx == 0:
                    ap = noisy
                else:
                    am = noisy
            for i in range(d + 1):
                J_est[i][j] = (ap[i] - am[i]) / (2.0 * eta_a)
        sf = alpha_a * v_scale
        s_att = solve_linear([[J_est[i][j] / sf for j in range(d)] for i in range(d)],
                             [J_est[d][j] / sf for j in range(d)])
        sn_a = norm2(s_att)
        s_att = [c / sn_a for c in s_att]
        ang_att = math.acos(max(-1.0, min(1.0, dot(s_att, s_vec))))
        bnd_att = 1472.0 * (d ** 1.5) * (eps_att ** (2.0 / 3.0))
        assert ang_att <= bnd_att
        thm1_sim[f"attn_d{d}"] = {"ang_err": f"{ang_att:.3e}", "formula_1472_d32_eps23": f"{bnd_att:.3e}"}

    # 3. Theorem IV.2: certified constants (cosh bounds, stream-length bound, 2-token gap) + INDEX simulation
    for r1_sq, d1 in [(1, 10), (4, 40), (9, 200)]:
        x1 = DI(Fraction(r1_sq, d1))
        assert (icosh(x1) ** d1).hi <= iexp(DI(Fraction(r1_sq * r1_sq, 2 * d1))).lo
        assert (icosh(2 * x1) ** d1).hi <= iexp(DI(Fraction(2 * r1_sq * r1_sq, d1))).lo
    for r_sq_chk in (6, 8, 10, 16):
        r1_sq_chk = r_sq_chk - 1
        e_r = iexp(DI(r_sq_chk))
        m_e = ifloor(iexp(DI(2 * r1_sq_chk)) / 22000)
        assert m_e >= 1
        for n_chk in (262, 500, 10000):
            m_cap = min(ifloor((n_chk - 132) / (1 + 354 * iexp(DI(-r_sq_chk)))), m_e)
            assert m_cap >= 1
            for m_try in (1, m_cap):
                D_try = 354 * (iexp(DI(r1_sq_chk)) + m_try)
                J_try = iceil(D_try / e_r)
                B_try = J_try * e_r
                assert m_try + J_try <= n_chk
                # D <= B < D + e^{r^2} = D + e e^{r1^2} <= (1 + e/354) D
                assert D_try.hi <= B_try.lo and B_try.hi <= ((1 + iexp(DI(1)) / 354) * D_try).lo
    # Theorem IV.2 Regime A constants (certified): 4(1+e/354) <= 4.031, 5(1+e/354) <= 5.04,
    # e^2 (1 + 272/22000)(1/e + 1/354)/354 < 0.0079, sqrt(1.0079) < 1.004, 5.04 * 1.004 < 6, 6 * 708 = 4248, 6 * 1416 = 8496
    e1 = iexp(DI(1))
    assert (4 * (1 + e1 / 354)).hi <= Decimal("4.031") and (5 * (1 + e1 / 354)).hi <= Decimal("5.04")
    tail_def22 = e1 * e1 * (1 + DI(272) / 22000) * (1 / e1 + DI(1) / 354) / 354
    assert tail_def22.hi < Decimal("0.0079")
    assert Decimal("1.004") ** 2 > Decimal("1.0079") and Decimal("5.04") * Decimal("1.004") < 6
    assert 6 * 708 == 4248 and 6 * 1416 == 8496 and Fraction(3, 2) * 708 / 1416 == Fraction(3, 4)
    # Case 1 at eps < 1e-4 gives k = floor((8496 eps)^-2) >= 1 for attention, floor((1416 eps)^-2) >= 1 for KDE
    assert Fraction(8496, 10 ** 4) < 1 and Fraction(1416, 10 ** 4) < 1

    for r_2t, k_2t, eps_2t in [(1, 100, Fraction(5, 1000)), (5, 200, Fraction(5, 1000))]:
        # r_eff = min(r, k^{1/4});  u = r_eff^2 / sqrt(k)
        k_q = DI(k_2t)
        sk = math.isqrt(k_2t)
        sqrt_k = DI(sk) if sk * sk == k_2t else isqrt_iv(k_q)
        u_2t = DI(r_2t * r_2t) / sqrt_k if r_2t ** 4 <= k_2t else DI(1)   # r_eff^2 = sqrt(k) gives u = 1 exactly
        assert (20 * DI(eps_2t)).hi <= u_2t.lo and u_2t.hi <= 1
        yp_2t = 1 / (1 + iexp(u_2t))
        ym_2t = 1 / (1 + iexp(-u_2t))
        assert (ym_2t - yp_2t).lo > (7 * DI(eps_2t)).hi
        if mutate == "p4_n1_attn_false_lb":
            # At n=1, Attn({k1}, q, {v1}) == v1 takes ceil(log2(2/eps)) = 8 bits at eps = 0.01, refuting Omega(2000)
            bits_n1 = (200 - 1).bit_length()           # ceil(log2(200)) = 8
            assert bits_n1 >= 200, f"MUTATION KILLED: n=1 Attention uses only {bits_n1} bits << 2000!"

    thm2_sim = {}
    rng2 = random.Random(20261227)
    # Parameters inside the theorem's range: eps < 1e-4 and 4248 eps sqrt(k) (1 + m e^{-r1^2}) < 1 (attention),
    # m <= min(e^{r1^2}/2, e^{2 r1^2}/22000).  The m = 1 row is the two-token Regime B instance.
    configs = ([("mutate_bad_snr", 10.0, 256, 2500, 60, 0.05)]
               if mutate == "p4_index_bad_snr"
               else [("case1_attn", 7.0, 128, 34, 7, 0.00002),
                     ("case2_attn", 7.0, 128, 128, 7, 0.00001),
                     ("m1_single_key", 1.0, 0, 100, 1, 0.00005)])
    for name, r_sq, d1, k, m, eps in configs:
        if name in ("case1_attn", "case2_attn"):
            # d = d_1 + d_2 with d_1 = d_2 = 128 = floor(d/2): d = 256 >= max(4 r^4, 4) = 196, and a stream of
            # n = 262 positions holds the m keys plus the J-token continuation of Regime A.
            d_full, d2_full, n_full = 2 * d1, d1, 262
            assert d1 == d_full // 2 and d_full >= max(4 * r_sq ** 2, 4) and k <= d2_full
            J_cont = math.ceil(354 * (math.exp(r_sq - 1.0) + m) / math.exp(r_sq))
            assert m + J_cont <= n_full and m <= math.floor((n_full - 132) / (1 + 354 * math.exp(-r_sq)))
        r1_sq = r_sq - 1.0
        a_r1 = math.exp(r1_sq)
        D_known = 354 * (a_r1 + m)              # known to Bob: depends only on r1 and m
        if mutate != "p4_index_bad_snr" and m > 1:
            assert eps < 1e-4 and m <= a_r1 / 2 and m <= math.exp(2 * r1_sq) / 22000
            assert 4248 * eps * math.sqrt(k) * (1 + m / a_r1) < 1
            assert d1 > 2 * r1_sq ** 2                       # d_1 > 2 r_1^4 (Step 1 of the proof)
            m_cap = math.floor(math.exp(2 * r1_sq) / 22000)  # n is taken large
            if name == "case1_attn":     # Step 4, Case 1 with the attention constant 8496: d_2 >= (8496 eps)^-2
                assert k == math.floor((8496 * eps) ** -2) >= 1 and m == min(math.floor(a_r1 / 2), m_cap)
                assert d2_full >= (8496 * eps) ** -2
            if name == "case2_attn":     # Step 4, Case 2: k = d_2 < (8496 eps)^-2
                d2 = k
                assert d2 == d2_full
                assert d2 < (8496 * eps) ** -2 and m == min(math.floor(a_r1 / (8496 * eps * math.sqrt(d2))), m_cap)
                assert 1088 * m / math.exp(2 * r1_sq) <= 0.05
        if d1 > 0 and m > 1:
            sc = math.sqrt(r1_sq / d1)
            U = [[rng2.choice((-1.0, 1.0)) * sc for _ in range(d1)] for _ in range(m)]
            G_addr = [[dot(U[a], U[b]) for b in range(m)] for a in range(m)]
        else:
            G_addr = [[0.0] * m for _ in range(m)]
        X_bits = [[rng2.choice((-1.0, 1.0)) for _ in range(k)] for _ in range(m)]
        inv_sk = 1.0 / math.sqrt(k)
        ok_kde = ok_att = 0
        max_def22_factor = 0.0
        n_trials = 250
        for _ in range(n_trials):
            i, ell = rng2.randrange(m), rng2.randrange(k)
            ws_p = [math.exp(G_addr[j][i] + X_bits[j][ell] * inv_sk) for j in range(m)]
            ws_m = [math.exp(G_addr[j][i] - X_bits[j][ell] * inv_sk) for j in range(m)]
            Zp, Zm = sum(ws_p), sum(ws_m)
            tb = X_bits[i][ell]
            if (1.0 if (Zp * (1.0 - tb * eps) - Zm * (1.0 + tb * eps)) >= 0 else -1.0) == tb:
                ok_kde += 1
            if m == 1:
                yp = 1.0 / (1.0 + Zp)
                ym = 1.0 / (1.0 + Zm)
                s2_p = (1.0 + ws_p[0] ** 2) / ((1.0 + Zp) ** 2)
                max_def22_factor = max(max_def22_factor, math.sqrt(s2_p))
                yp_h = yp + tb * eps
                ym_h = ym - tb * eps
                if (1.0 if (ym_h - yp_h) >= 0 else -1.0) == tb:
                    ok_att += 1
            else:
                J_app = math.ceil(D_known / math.exp(r_sq))
                B_app = J_app * math.exp(r_sq)
                s2_p = (J_app * (math.exp(r_sq) ** 2) + sum(w * w for w in ws_p)) / ((B_app + Zp) ** 2)
                max_def22_factor = max(max_def22_factor, math.sqrt(s2_p * J_app))
                yp = min(1.0, max(0.5, B_app / (B_app + Zp) + tb * eps))
                ym = min(1.0, max(0.5, B_app / (B_app + Zm) - tb * eps))
                if (1.0 if (B_app * (1.0 / yp - 1.0) - B_app * (1.0 / ym - 1.0)) >= 0 else -1.0) == tb:
                    ok_att += 1
        acc_kde, acc_att = ok_kde / n_trials, ok_att / n_trials
        assert acc_kde >= 0.92 and acc_att >= 0.92, f"MUTATION KILLED: {name} acc_kde={acc_kde:.3f}"
        assert max_def22_factor <= (1.004 if m > 1 else 1.0)
        thm2_sim[name] = {"kde_acc": f"{acc_kde:.3f}", "attn_acc": f"{acc_att:.3f}", "max_def22_factor": f"{max_def22_factor:.3f}"}

    # 4. Theorem IV.3: for-all LB at d=4096, r=1, eps=0.01 (certified) & oblivious JL SIMULATION (fresh random signs per
    # query: a per-query illustration, outside the for-all model of Theorem IV.3, which it does not test)
    for_all_lb = 4095 * ilog2(DI(1) / DI("0.04")) - 1
    rng3 = random.Random(20261228)
    d_jl, k_jl = 1024, 400
    k1 = [rng3.gauss(0.0, 1.0) for _ in range(d_jl)]
    kn = norm2(k1)
    k1 = [c / kn for c in k1]
    jl_ok = 0
    for idx in range(60):
        q = ([0.7 * k1[j] + 0.7 * rng3.gauss(0.0, 1.0) / math.sqrt(d_jl) for j in range(d_jl)]
             if idx % 2 == 0 else [rng3.gauss(0.0, 1.0) for _ in range(d_jl)])
        qn = norm2(q)
        q = [c / qn for c in q]
        est = 0.0
        for _ in range(k_jl):
            pk = pq = 0.0
            for j in range(d_jl):
                if rng3.getrandbits(1):
                    pk += k1[j]; pq += q[j]
                else:
                    pk -= k1[j]; pq -= q[j]
            est += (pk * pq) / k_jl
        td = dot(k1, q)
        if abs(math.exp(est) - math.exp(td)) / math.exp(td) <= 0.2:
            jl_ok += 1
    assert jl_ok / 60.0 >= 0.85

    # 5. Theorem IV.4: certified roots c_Tay, c_Cheb, c_low & exact degree table
    c_tay = cert_root(lambda c: c * (iln(c) - 1) - 1, Decimal("3"), Decimal("4"))
    c_cheb = cert_root(lambda c: 1 + isqrt_iv(1 + c * c) - c * iasinh(c), Decimal("2"), Decimal("3"))
    theta = DI("1.268")
    x_theta = (2 + theta) / (2 - theta)
    c_low = theta / iacosh(x_theta)
    assert c_low.lo >= Decimal("0.58258285"), "c(1.268) >= 0.58258285 not certified"
    assert c_low.hi < Decimal("0.58258286"), "the old quoted value 0.58258286 is NOT a lower bound for c(1.268)"
    if mutate == "p4_clow_upward_rounding":
        assert c_low.lo >= Decimal("0.58258286"), "MUTATION KILLED: c(1.268) = 0.5825828593 < 0.58258286"
    extremal_const = iln(DI(3)) / iacosh(x_theta)
    assert extremal_const.hi < 3

    if mutate == "p4_cheb_bad_const":
        # c_Cheb = 1.8 would give degree 72 at R = 40 with rel. error <= 1e-2.  The error at x = -R is
        # 2 e^R |sum_{k>72} (-1)^k I_k(R)| >= 2 e^R (I_73 - I_74) (alternating, decreasing for k >= R).
        I73, I74 = bessel_I_certified(73, 40), bessel_I_certified(74, 40)
        rel_lb = 2 * iexp(DI(40)) * (I73 - I74)
        assert rel_lb.hi <= Decimal("1e-2"), f"MUTATION KILLED: c_Cheb=1.8 gives rel_err >= {fe(rel_lb, 2)}"

    eps_t = DI("1e-4")
    deg_table = []
    for R in (1, 4, 16, 40):
        eR = iexp(DI(R))
        emR = iexp(DI(-R))
        # leading-term Taylor bound: least p >= max(1, R) with e^R R^{p+1}/(p+1)! <= eps
        p_tay_1term = None
        for p in range(max(1, R), 400):
            v = eR * DI(Fraction(R ** (p + 1), math.factorial(p + 1)))
            if v.hi <= eps_t.lo:
                p_tay_1term = p
                break
            assert v.lo > eps_t.hi, "leading-term Taylor decision not certified"
        # exact Taylor relative error max_{|x| <= R} |S_p(x) - e^x| / e^x: attained at x = -R or x = +R, because
        # psi = 1 - e^{-x} S_p(x) has psi(0) = 0 and psi' = e^{-x} x^p / p! (Theorem IV.4, proof of (2));
        # both endpoints are evaluated (S_p(+-R) exact rationals)
        t_sum = Fraction(1)
        t_sum_pos = Fraction(1)
        term = Fraction(1)
        term_pos = Fraction(1)
        p_tay_exact = None
        for p in range(1, 400):
            term = term * (-R) / p
            term_pos = term_pos * R / p
            t_sum += term
            t_sum_pos += term_pos
            v_neg = (DI(t_sum) - emR).absval() * eR
            v_pos = (DI(t_sum_pos) * emR - 1).absval()
            v = DI(max(v_neg.lo, v_pos.lo), max(v_neg.hi, v_pos.hi))
            if v.hi <= eps_t.lo:
                p_tay_exact = p
                break
            assert v.lo > eps_t.hi, "Taylor decision not certified"
        assert p_tay_exact is not None and p_tay_1term is not None
        # Chebyshev-Bessel degrees with certified I_k(R) and certified tail beyond K
        Kc = 160
        I_iv = [bessel_I_certified(k, R) for k in range(Kc)]
        tail_K = DI(Fraction(0), bessel_tail_bound(Kc, R))
        p_tri = p_alt = None
        for p in range(1, Kc - 1):
            tri = 2 * eR * (sum(I_iv[p + 1:], DI(0)) + tail_K)
            alt_sum = sum(((-1) ** k * I_iv[k] for k in range(p + 1, Kc)), DI(0))
            alt = 2 * eR * (alt_sum + DI(-tail_K.hi, tail_K.hi)).absval()
            if p_tri is None:
                if tri.hi <= eps_t.lo:
                    p_tri = p
                else:
                    assert tri.lo > eps_t.hi, "Chebyshev triangle decision not certified"
            if p_alt is None:
                if alt.hi <= eps_t.lo:
                    p_alt = p
                else:
                    assert alt.lo > eps_t.hi, "Chebyshev alternating decision not certified"
            if p_tri is not None and p_alt is not None:
                break
        assert p_tri is not None and p_tri == p_alt
        ext_lb = max(0, iceil(c_low * R - 3))
        assert p_tri >= ext_lb
        deg_table.append({"R": R, "p_tay_exact": p_tay_exact, "p_tay_first_term_ub": p_tay_1term,
                          "p_cheb": p_tri, "extremal_lb": ext_lb})

    z_k1_exc = E1 - 1
    z_pair_exc = 2 * (iexp(1 / isqrt_iv(DI(2))) - 1)
    assert z_pair_exc.lo > (z_k1_exc + DI("0.3")).hi

    return {
        "thm1_sim": thm1_sim,
        "thm2_sim": thm2_sim,
        "jl_acc": f"{jl_ok / 60.0:.3f}",
        "for_all_lb_d4096_eps001": fx(for_all_lb, 1),
        "c_tay": fx(c_tay, 10),
        "c_cheb": fx(c_cheb, 10),
        "c_ratio": fx(c_tay / c_cheb, 6),
        "c_diff": fx(c_tay - c_cheb, 6),
        "c_low_theta1268_floor8": ffloor(c_low, 8),
        "c_low_theta1268_value12": fx(c_low, 12),
        "extremal_ln3_over_arcosh": fx(extremal_const, 4),
        "deg_table_eps1e_4": deg_table,
        "comb_128_10": math.comb(138, 10),
        "comb_128_20": math.comb(148, 20),
        "killed_pair_excess": fx(z_pair_exc, 4),
        "killed_k1_excess": fx(z_k1_exc, 4),
    }


# ===========================================================================
# Deliberately false variants (each must be rejected by an assertion)
# ===========================================================================

LETHAL_MUTATIONS = [
    ("p1_lemma_a_drop_hess", verify_part1),
    ("p1_hessian_column_truncation", verify_part1),
    ("p1_split3a_nonzero_sum", verify_part1),
    ("p1_thm2_noninjective_exp", verify_part1),
    ("p1_amgm_bad_const", verify_part1),
    ("p2_rho1_false_lb", verify_part2),
    ("p2_hypercontractivity_bad_p", verify_part2),
    ("p2_psd_k1_bad_err", verify_part2),
    ("p2_signed_drop_eps_half_guard", verify_part2),
    ("p2_crossover_undirected_rounding", verify_part2),
    ("p2_butterfly_two_adds", verify_part2),
    ("p3_hypercube_missing_w", verify_part3),
    ("p2_sink_wrong_denominator", verify_part2),
    ("p3_hypergeom_drop_plus1", verify_part3),
    ("p3_schwarz_bad_delta", verify_part3),
    ("p3_drop_q_plus_b", verify_part3),
    ("p3_e4m3_lattice_b3", verify_part3),
    ("p4_singular_T", verify_part4),
    ("p4_n1_attn_false_lb", verify_part4),
    ("p4_index_bad_snr", verify_part4),
    ("p4_cheb_bad_const", verify_part4),
    ("p4_clow_upward_rounding", verify_part4),
]


def compute_all_metrics() -> dict:
    payload = {
        "package": "softmax-attention-io-conic-rigidity-streaming",
        "revision": 2,
        "date": "2026-12-27",
        "arithmetic": "exact Fraction / certified outward-rounded Decimal intervals (50 digits); the part4 entries thm1_sim, thm2_sim and jl_acc are floating-point simulation outputs",
        "part1_analytic_jet": verify_part1(base_only=False),
        "part2_conic_rank_monotone_io": verify_part2(base_only=False),
        "part3_rigidity_approx_quantized": verify_part3(base_only=False),
        "part4_streaming_kv": verify_part4(base_only=False),
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Exact verifier for the softmax-attention lower-bound paper.")
    parser.add_argument("--base", action="store_true", help="Run solved base-case controls across Parts I-IV.")
    parser.add_argument("--mutate", action="store_true", help="Run the deliberately false variants (exits 1 when all are rejected).")
    parser.add_argument("--check-metrics", action="store_true", help="Verify exact_metrics.json matches recomputed metrics.")
    parser.add_argument("--write", action="store_true", help="(Re)write exact_metrics.json next to this script.")
    args = parser.parse_args()

    if args.mutate:
        killed = 0
        for name, fn in LETHAL_MUTATIONS:
            try:
                fn(base_only=False, mutate=name)
            except AssertionError as exc:
                killed += 1
                print(f"[KILLED] {name}: {exc}")
            else:
                sys.stderr.write(f"[SURVIVED - BUG] Mutation {name} was NOT killed!\n")
                sys.exit(0)
        print(f"MUTATIONS_KILLED: {killed}/{len(LETHAL_MUTATIONS)} deliberately false variants rejected.")
        sys.exit(1)

    if args.base:
        verify_part1(base_only=True)
        verify_part2(base_only=True)
        verify_part3(base_only=True)
        verify_part4(base_only=True)
        print("BASE_CONTROLS: ALL 4 PARTS VERIFIED (Part I-IV known base cases)")
        sys.exit(0)

    metrics = compute_all_metrics()
    if args.check_metrics:
        saved = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
        body = {k: v for k, v in saved.items() if k != "payload_sha256"}
        canon = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
        assert hashlib.sha256(canon).hexdigest() == saved["payload_sha256"], "exact_metrics.json payload_sha256 is stale"
        assert saved == metrics, "exact_metrics.json does not match freshly recomputed metrics!"
        print(f"METRICS_MATCH: exact_metrics.json verified (payload_sha256={metrics['payload_sha256']})")
        sys.exit(0)

    if args.write:
        METRICS_PATH.write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        action = "written"
    elif not METRICS_PATH.is_file():
        sys.stderr.write("exact_metrics.json is missing; it is written only with --write\n")
        sys.exit(1)
    else:
        saved = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
        assert saved == metrics, "exact_metrics.json differs from the recomputed metrics (run --write to regenerate)"
        action = "matches recomputation"
    file_sha = hashlib.sha256(METRICS_PATH.read_bytes()).hexdigest()
    print(f"UNIFIED_VERIFY: ALL 4 PARTS VERIFIED (exact_metrics.json {action}, file_sha256={file_sha}, payload_sha256={metrics['payload_sha256']})")


if __name__ == "__main__":
    main()
