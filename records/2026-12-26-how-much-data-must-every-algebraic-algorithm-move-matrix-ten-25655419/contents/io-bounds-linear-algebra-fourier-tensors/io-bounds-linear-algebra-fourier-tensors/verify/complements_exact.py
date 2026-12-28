#!/usr/bin/env python3
"""
Exact checks for Section 10 (added in version 2): Lemma 21, Proposition 1,
Theorem 7 and Proposition 2.

Standard library only. Every assertion is decided in exact integer or Fraction
arithmetic, except the comparisons that involve irrational powers (items 3, 4
and 7), which use 60-digit decimal arithmetic with a stated margin.

  1. Proposition 1(1): the constant (gamma/2)^gamma / prod alpha_i^alpha_i at
     alpha_i = 3/8, gamma = 1/8 equals 16/6^{9/8} (eighth powers compared as
     rationals), its ratio to 16/864^{3/8} is 2^{3/4}, and the square segment
     cap K_bil (18M)^{9/8} equals (6M)^{9/8}.
  2. The three-term AM-GM step of Proposition 1 in the square case, for every
     integer triple (a, b, c) with a + b + c <= 18M, M <= 6 (integer test
     3^9 (abc)^3 <= (18M)^9).
  3. Proposition 1(2): at random rational points Y of the active cone the
     weights alpha, gamma are rational; the identity
     Lambda*/(K_bil (2M + Lambda*)^sigma) = (gamma/2)^gamma M^{-gamma} / prod alpha_i^alpha_i,
     the rounding inequality for Lambda = floor(2M/gamma), and the comparison
     with the general constant of Theorem 3(3) are checked to 60 digits.
  4. The thresholds of the remark after Proposition 1: the bound exceeds 3n^2
     exactly when n > c* sqrt(M), with c* = 6.4011... (bilinear) and
     32.046... (general); bisection to 30 digits.
  5. Theorem 7: a red-blue pebble machine (fast memory of M words, unbounded
     slow memory, every Load and Store counted, peak fast-memory occupancy
     recorded) runs the d-level recursive algorithm of Theorem 7 with three
     bilinear witnesses (Strassen <2,2,2;7>, <2,2,4;14> built from two
     Strassen copies, schoolbook <2,2,3;12>), for leaf sizes s = 1, 2, 3
     (M = 3, 12, 27), depths up to 3, and the dimensions
     n_i = ceil(s N^{y_i}) of the theorem (structural zero padding). Checks:
     the product is exact, peak occupancy <= M, and
     Q <= (3 + c0 d) s^2 r0^d with c0 = 2(i0 j0 + j0 k0 + k0 i0).
  6. Proposition 2, divisibility step: for random integer data, if rank Z <= R
     then 2^{bR} det(Z + G) is an integer divisible by m^{s-R}.
  7. Proposition 2, full inequality on random instances Y = J_{k x l} (x) I_r
     (exact ranks and exact eps^2, the logarithms to 60 digits).

Usage (run from verify/):
  python3 complements_exact.py                    # all checks (exit 0)
  python3 complements_exact.py --base             # solved base cases (exit 0)
  python3 complements_exact.py --audit-mutations  # every false variant must be rejected (exit 0)
Refuses to run under `python3 -O`.
"""
import argparse
import itertools
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)

getcontext().prec = 60
D = Decimal


class Fail(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------------------
# 1-4. Constants of Proposition 1
# ---------------------------------------------------------------------------

def dpow(x, y):
    """x ** y for Decimal x > 0 and Decimal y (60 digits)."""
    return (D(x).ln() * D(y)).exp()


def const_square(mut=None):
    a, g = Fraction(3, 8), Fraction(1, 8)
    # c_bil^8 = (gamma/2) / prod alpha^(8 alpha)  with 8*alpha = 3, sum 9
    c_bil8 = (g / 2) / (a ** 9)
    target = Fraction(16) ** 8 / Fraction(6) ** 9
    if mut == "const":
        target = target * Fraction(101, 100) ** 8
    check(c_bil8 == target, "bilinear square constant is not 16/6^(9/8)")
    # general constant 16/864^(3/8):  (gamma/2)^gamma / ((3/4)^(3/4) (3/8)^(3/8))
    c_gen8 = (g / 2) / ((Fraction(3, 4) ** 6) * (Fraction(3, 8) ** 3))
    check(c_gen8 == Fraction(16) ** 8 / Fraction(864) ** 3, "general square constant")
    check(c_bil8 / c_gen8 == Fraction(2) ** 6, "ratio is not 2^(3/4)")
    # square cap: K_bil (18M)^{9/8} = (6M)^{9/8}: eighth powers (1/3)^9 18^9 = 6^9
    check(Fraction(1, 3) ** 9 * Fraction(18) ** 9 == Fraction(6) ** 9, "square segment cap")
    return 3


def amgm_square(mut=None):
    n = 0
    for M in range(1, 7):
        B = 18 * M
        rhs = B ** 9
        for a in range(0, B + 1):
            for b in range(0, B + 1 - a):
                c = B - a - b
                lhs = (3 ** 9) * (a * b * c) ** 3
                if mut == "amgm":
                    lhs = (3 ** 9) * (a * b * c) ** 3 * 2
                check(lhs <= rhs, f"AM-GM fails at M={M} ({a},{b},{c})")
                n += 1
    return n


def active_point(rng):
    while True:
        Y = [Fraction(rng.randint(1, 40), rng.randint(1, 9)) for _ in range(3)]
        t1 = 1 / Y[1] + 1 / Y[2] - 1 / Y[0]
        t2 = 1 / Y[0] + 1 / Y[2] - 1 / Y[1]
        t3 = 1 / Y[0] + 1 / Y[1] - 1 / Y[2]
        if t1 > 0 and t2 > 0 and t3 > 0:
            return Y, (t1, t2, t3)


def weights(t):
    t1, t2, t3 = t
    a = (1 / t3, 1 / t1, 1 / t2)
    h = 1 / (1 / a[0] + 1 / a[1] + 1 / a[2])
    ds = a[0] + a[1] + a[2] - h
    al = tuple(x / ds for x in a)
    g = h / ds
    return al, g


def rect_constants(mut=None, trials=60):
    rng = random.Random(20261226)
    n = 0
    for _ in range(trials):
        Y, t = active_point(rng)
        al, g = weights(t)
        sig = al[0] + al[1] + al[2]
        check(sig == 1 + g, "sigma = 1 + gamma")
        check(0 < g <= Fraction(1, 8), "gamma in (0,1/8]")
        check(g == Y[0] * Y[1] * Y[2] * t[0] * t[1] * t[2] / 8, "gamma = Pi t1 t2 t3 / 8")
        for M in (1, 3, 17, 256, 4096):
            Ls = 2 * M / g  # Lambda*
            Kb = D(1)
            for x in al:
                Kb *= dpow(D(x.numerator) / D(x.denominator) / (D(sig.numerator) / D(sig.denominator)),
                           D(x.numerator) / D(x.denominator))
            gD = D(g.numerator) / D(g.denominator)
            sD = 1 + gD
            LsD = D(Ls.numerator) / D(Ls.denominator)
            lhs = LsD / (Kb * dpow(2 * D(M) + LsD, sD))
            pa = D(1)
            for x in al:
                xd = D(x.numerator) / D(x.denominator)
                pa *= dpow(xd, xd)
            rhs = dpow(gD / 2, gD) * dpow(D(M), -gD) / pa
            if mut == "rectconst":
                rhs = rhs * D("1.001")
            check(abs(lhs - rhs) <= D(10) ** -45 * rhs, "Lambda* optimum constant")
            # integer budget: Lambda/(2M+Lambda)^sigma >= rho * Lambda*/(2M+Lambda*)^sigma
            L = (2 * M * g.denominator) // g.numerator
            check(L == int(Ls) and L >= 16 * M, "floor(2M/gamma) >= 16M")
            rho = D(L) / LsD
            left = D(L) / dpow(2 * D(M) + D(L), sD)
            right = rho * LsD / dpow(2 * D(M) + LsD, sD)
            check(left >= right * (1 - D(10) ** -50), "integer-budget rounding inequality")
            # comparison with the general constant of Theorem 3(3)
            gen_den = dpow(D((al[0] + al[1]).numerator) / D((al[0] + al[1]).denominator),
                           D((al[0] + al[1]).numerator) / D((al[0] + al[1]).denominator)) \
                * dpow(D(al[2].numerator) / D(al[2].denominator), D(al[2].numerator) / D(al[2].denominator))
            check(pa <= gen_den * (1 + D(10) ** -50), "bilinear constant >= general constant")
            n += 1
    return n


def threshold(cst, add):
    """Smallest c > 1 with cst*c^(9/4) - 3c^2 - add > 0 (unique sign change), by bisection."""
    lo, hi = D(1), D(1000)
    f = lambda c: cst * dpow(c, D(9) / 4) - 3 * c * c - add
    check(f(lo) < 0 and f(hi) > 0, "bracket")
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi


def thresholds(mut=None):
    c_bil = D(16) / dpow(D(6), D(9) / 8)
    c_gen = D(16) / dpow(D(864), D(3) / 8)
    tb = threshold(c_bil, D(16))
    tg = threshold(c_gen, D(16))
    claim_b, claim_g = D("6.4011"), D("32.046")
    if mut == "threshold":
        claim_b = D("6.0")
    check(abs(tb - claim_b) < D("0.0001"), f"bilinear threshold {tb}")
    check(abs(tg - claim_g) < D("0.001"), f"general threshold {tg}")
    # unique crossing: g(c) = cst c^{1/4} - 3 - add/c^2 is strictly increasing in c > 0,
    # and cst c^{9/4} - 3c^2 - add = c^2 g(c); check g increasing on a grid and the sign around the root
    for cst, root in ((c_bil, tb), (c_gen, tg)):
        g = lambda c: cst * dpow(c, D(1) / 4) - 3 - D(16) / (c * c)
        grid = [D(1) + D(k) / 4 for k in range(0, 4000)]
        vals = [g(c) for c in grid]
        check(all(vals[i] < vals[i + 1] for i in range(len(vals) - 1)), "g increasing")
        check(g(root * (1 - D(10) ** -20)) < 0 < g(root * (1 + D(10) ** -20)), "sign change at root")
    return tb, tg


# ---------------------------------------------------------------------------
# 5. Theorem 7: red-blue pebble simulation of the recursive algorithm
# ---------------------------------------------------------------------------

class Machine:
    def __init__(self, M):
        self.M = M
        self.slow = {}
        self.fast = {}
        self.next = 0
        self.io = 0
        self.peak = 0

    def _new(self, val):
        k = self.next
        self.next += 1
        self.fast[k] = val
        check(len(self.fast) <= self.M, "fast memory overflow")
        self.peak = max(self.peak, len(self.fast))
        return k

    def load(self, loc):
        self.io += 1
        return self._new(self.slow[loc])

    def const(self, c):
        return self._new(c)

    def store(self, k, loc):
        self.io += 1
        self.slow[loc] = self.fast[k]

    def evict(self, k):
        del self.fast[k]

    def op(self, f, x, y, into):
        """Compute f(x, y); place the result into slot `into` (an operand slot) or a new slot if into is None."""
        v = f(self.fast[x], self.fast[y])
        if into is None:
            return self._new(v)
        self.fast[into] = v
        return into


def lincomb(mc, terms, dest):
    """Store sum c*slow[src] at dest, dropping terms whose source is a structural zero (absent)."""
    acc = None
    for c, src in terms:
        if c == 0 or src not in mc.slow:
            continue
        x = mc.load(src)
        k = mc.const(c)
        mc.op(lambda p, q: p * q, x, k, into=x)
        mc.evict(k)
        if acc is None:
            acc = x
        else:
            mc.op(lambda p, q: p + q, acc, x, into=acc)
            mc.evict(x)
    if acc is not None:
        mc.store(acc, dest)
        mc.evict(acc)


def leaf(mc, A, B, C, s):
    if s == 1:
        if (A, 0, 0) in mc.slow and (B, 0, 0) in mc.slow:
            x = mc.load((A, 0, 0))
            y = mc.load((B, 0, 0))
            mc.op(lambda p, q: p * q, x, y, into=x)
            mc.evict(y)
            mc.store(x, (C, 0, 0))
            mc.evict(x)
        return
    ra, rb = {}, {}
    for u in range(s):
        for w in range(s):
            if (A, u, w) in mc.slow:
                ra[u, w] = mc.load((A, u, w))
            if (B, u, w) in mc.slow:
                rb[u, w] = mc.load((B, u, w))
    for u in range(s):
        for v in range(s):
            acc = None
            for w in range(s):
                if (u, w) in ra and (w, v) in rb:
                    p = mc.op(lambda p_, q_: p_ * q_, ra[u, w], rb[w, v], into=None)
                    if acc is None:
                        acc = p
                    else:
                        mc.op(lambda p_, q_: p_ + q_, acc, p, into=acc)
                        mc.evict(p)
            if acc is not None:
                mc.store(acc, (C, u, v))
                mc.evict(acc)
    for k in list(ra.values()) + list(rb.values()):
        mc.evict(k)


def recurse(mc, wit, A, B, C, s, depth, tag):
    i0, j0, k0, dec = wit
    if depth == 0:
        leaf(mc, A, B, C, s)
        return
    hA, wA = s * i0 ** (depth - 1), s * j0 ** (depth - 1)
    hB, wB = s * j0 ** (depth - 1), s * k0 ** (depth - 1)
    for q, (U, V, W) in enumerate(dec):
        Aq, Bq, Cq = (tag, q, "A"), (tag, q, "B"), (tag, q, "C")
        for x in range(hA):
            for y in range(wA):
                lincomb(mc, [(U[i][j], (A, i * hA + x, j * wA + y)) for i in range(i0) for j in range(j0)], (Aq, x, y))
        for x in range(hB):
            for y in range(wB):
                lincomb(mc, [(V[j][k], (B, j * hB + x, k * wB + y)) for j in range(j0) for k in range(k0)], (Bq, x, y))
        recurse(mc, wit, Aq, Bq, Cq, s, depth - 1, (tag, q))
    hC, wC = s * i0 ** (depth - 1), s * k0 ** (depth - 1)
    for i in range(i0):
        for k in range(k0):
            for x in range(hC):
                for z in range(wC):
                    lincomb(mc, [(dec[q][2][i][k], ((tag, q, "C"), x, z)) for q in range(len(dec))], (C, i * hC + x, k * wC + z))


def strassen():
    # (U[i][j], V[j][k], W[i][k]) for M1..M7
    E = lambda rows: [list(r) for r in rows]
    U = [E([[1, 0], [0, 1]]), E([[0, 0], [1, 1]]), E([[1, 0], [0, 0]]), E([[0, 0], [0, 1]]),
         E([[1, 1], [0, 0]]), E([[-1, 0], [1, 0]]), E([[0, 1], [0, -1]])]
    V = [E([[1, 0], [0, 1]]), E([[1, 0], [0, 0]]), E([[0, 1], [0, -1]]), E([[-1, 0], [1, 0]]),
         E([[0, 0], [0, 1]]), E([[1, 1], [0, 0]]), E([[0, 0], [1, 1]])]
    W = [E([[1, 0], [0, 1]]), E([[0, 0], [1, -1]]), E([[0, 1], [0, 1]]), E([[1, 0], [1, 0]]),
         E([[-1, 1], [0, 0]]), E([[0, 0], [0, 1]]), E([[1, 0], [0, 0]])]
    return (2, 2, 2, list(zip(U, V, W)))


def strassen_224():
    _, _, _, dec = strassen()
    out = []
    for half in (0, 1):
        for U, V, W in dec:
            V2 = [[V[j][k - 2 * half] if 2 * half <= k < 2 * half + 2 else 0 for k in range(4)] for j in range(2)]
            W2 = [[W[i][k - 2 * half] if 2 * half <= k < 2 * half + 2 else 0 for k in range(4)] for i in range(2)]
            out.append((U, V2, W2))
    return (2, 2, 4, out)


def schoolbook(i0, j0, k0):
    dec = []
    for i in range(i0):
        for j in range(j0):
            for k in range(k0):
                U = [[1 if (a, b) == (i, j) else 0 for b in range(j0)] for a in range(i0)]
                V = [[1 if (a, b) == (j, k) else 0 for b in range(k0)] for a in range(j0)]
                W = [[1 if (a, b) == (i, k) else 0 for b in range(k0)] for a in range(i0)]
                dec.append((U, V, W))
    return (i0, j0, k0, dec)


def check_decomposition(wit):
    i0, j0, k0, dec = wit
    for i, j, j2, k, i2, k2 in itertools.product(range(i0), range(j0), range(j0), range(k0), range(i0), range(k0)):
        v = sum(U[i][j] * V[j2][k] * W[i2][k2] for U, V, W in dec)
        check(v == (1 if (i == i2 and j == j2 and k == k2) else 0), "decomposition identity")


def ceil_pow(s, N, y):
    # ceil(s * N^y) for integer N and integer y
    return s * N ** y


def run_theorem7(mut=None, quick=False):
    rng = random.Random(7)
    cases = []
    wits = [("strassen", strassen(), (1, 1, 1)), ("2x2x4", strassen_224(), (1, 1, 2)),
            ("school223", schoolbook(2, 2, 3), None)]
    for name, wit, y in wits:
        check_decomposition(wit)
        i0, j0, k0, dec = wit
        r0 = len(dec)
        mu = max(i0 * j0, j0 * k0, k0 * i0)
        check(mu <= r0, "max(i0j0, j0k0, k0i0) <= r0")
        for M in ((3, 12) if quick else (3, 12, 27)):
            s = int((M // 3) ** 0.5)
            while (s + 1) ** 2 * 3 <= M:
                s += 1
            while s * s * 3 > M:
                s -= 1
            for depth in ((1, 2) if quick else (1, 2, 3)):
                if r0 ** depth * s ** 3 > 60000:
                    continue
                # dimensions: theorem's choice n_i = ceil(s N^{y_i}) with m0 = 2, d = ceil(log2 N);
                # for the schoolbook witness use random dims <= s * (i0,j0,k0)^depth
                if y is not None:
                    N = 2 ** (depth - 1) + 1 if depth > 1 else 2
                    dims = (ceil_pow(s, N, y[0]), ceil_pow(s, N, y[1]), ceil_pow(s, N, y[2]))
                    dims = tuple(min(dd, s * b ** depth) for dd, b in zip(dims, (i0, j0, k0)))
                else:
                    dims = tuple(rng.randint(1, s * b ** depth) for b in (i0, j0, k0))
                n1, n2, n3 = dims
                Am = [[rng.randint(-9, 9) for _ in range(n2)] for _ in range(n1)]
                Bm = [[rng.randint(-9, 9) for _ in range(n3)] for _ in range(n2)]
                mc = Machine(M)
                for x in range(n1):
                    for z in range(n2):
                        mc.slow[("A0", x, z)] = Am[x][z]
                for x in range(n2):
                    for z in range(n3):
                        mc.slow[("B0", x, z)] = Bm[x][z]
                recurse(mc, wit, "A0", "B0", "C0", s, depth, "r")
                for x in range(n1):
                    for z in range(n3):
                        want = sum(Am[x][w] * Bm[w][z] for w in range(n2))
                        got = mc.slow.get(("C0", x, z), 0)
                        check(got == want, f"{name}: wrong product entry")
                c0 = 2 * (i0 * j0 + j0 * k0 + k0 * i0)
                bound = (3 + c0 * depth) * s * s * r0 ** depth
                if mut == "t7bound":
                    bound = 3 * s * s * r0 ** depth
                check(mc.io <= bound, f"{name}: Q={mc.io} > bound {bound}")
                cap = 3 if s == 1 else 2 * s * s + 2
                if mut == "t7peak":
                    cap = cap - 1
                check(mc.peak <= cap and cap <= M, f"{name}: peak {mc.peak} > {cap}")
                cases.append((name, M, depth, dims, mc.io, bound, mc.peak))
    return cases


# ---------------------------------------------------------------------------
# 6-7. Proposition 2
# ---------------------------------------------------------------------------

def rank_frac(rows):
    m = [list(map(Fraction, r)) for r in rows]
    rk, cols = 0, (len(m[0]) if m else 0)
    for c in range(cols):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def det_frac(rows):
    m = [list(map(Fraction, r)) for r in rows]
    n, det = len(m), Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det *= m[c][c]
        for i in range(c + 1, n):
            f = m[i][c] / m[c][c]
            m[i] = [a - f * b for a, b in zip(m[i], m[c])]
    return det


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def divisibility(mut=None, trials=400):
    rng = random.Random(42)
    n, hit = 0, 0
    for _ in range(trials):
        s = rng.randint(2, 5)
        R = rng.randint(0, s)
        b = rng.randint(0, 3)
        m = rng.randint(2, 12)
        if R == 0:
            Zi = [[0] * s for _ in range(s)]
        else:
            P = [[rng.randint(-3, 3) for _ in range(R)] for _ in range(s)]
            Qm = [[rng.randint(-3, 3) for _ in range(s)] for _ in range(R)]
            Zi = matmul(P, Qm)
        Z = [[Fraction(x, 2 ** b) for x in r] for r in Zi]
        G = [[m * rng.randint(-2, 2) for _ in range(s)] for _ in range(s)]
        check(rank_frac(Z) <= R, "constructed rank")
        Dt = det_frac([[Z[i][j] + G[i][j] for j in range(s)] for i in range(s)])
        val = Dt * 2 ** (b * R)
        check(val.denominator == 1, "2^{bR} det not integral")
        e = s - R + (1 if mut == "divis" else 0)
        check(val.numerator % (m ** e) == 0, f"divisibility by m^(s-R) fails (s={s},R={R},m={m})")
        n += 1
        hit += val != 0
    check(hit >= trials // 4, "too few nonzero minors tested")
    return n


def prop2_rhs(r, eps2, m, mut=None):
    """(1 - eps^2) r (log2 m - log2(1 + eps/sqrt(1-eps^2))) as a Decimal."""
    e2 = D(eps2.numerator) / D(eps2.denominator)
    eps = e2.sqrt()
    ln2 = D(2).ln()
    fac = (D(m).ln() - (1 + eps / (1 - e2).sqrt()).ln()) / ln2
    pre = (1 - e2) * r
    if mut == "noeps":
        pre = D(r)
    return pre * fac


def prop2_random(mut=None, trials=500):
    rng = random.Random(9)
    n = 0
    for t in range(trials):
        k, l, r = rng.randint(1, 2), rng.randint(1, 2), rng.randint(1, 4)
        b, m = rng.randint(0, 2), rng.choice([2, 3, 4, 5, 7, 8, 12, 16, 1024])
        rows, cols = k * r, l * r
        Y = [[1 if (i % r) == (j % r) else 0 for j in range(cols)] for i in range(rows)]
        style = t % 3
        G = [[m * rng.choice([0, 0, 0, 1, -1]) for _ in range(cols)] for _ in range(rows)]
        if style == 0:  # low-rank Z: keep the diagonal of some identity positions, absorb a multiple of m into G
            keep = set(rng.sample(range(r), rng.randint(1, r)))
            G = [[0] * cols for _ in range(rows)]
            shift = rng.random() < 0.5
            Z = [[Fraction(0)] * cols for _ in range(rows)]
            for i in range(rows):
                for j in range(cols):
                    if (i % r) == (j % r) and (i % r) in keep:
                        Z[i][j] = Fraction(1 - (m if shift else 0))
                        G[i][j] = m if shift else 0
        elif style == 1:  # Z = Y - G - E with small E in 2^-b Z (Z then lies in 2^-b Z)
            Z = [[Y[i][j] - G[i][j] - Fraction(rng.choice([0, 0, 0, 0, 1, -1]), 2 ** b)
                  for j in range(cols)] for i in range(rows)]
        else:  # random rank-<=R0 matrix in 2^-b Z near Y (only some instances are admissible)
            R0 = rng.randint(1, r)
            P = [[rng.randint(-1, 1) for _ in range(R0)] for _ in range(rows)]
            Qm = [[rng.randint(-1, 1) for _ in range(cols)] for _ in range(R0)]
            Z = [[Fraction(x, 2 ** b) for x in rr] for rr in matmul(P, Qm)]
            G = [[0] * cols for _ in range(rows)]
        E = [[Y[i][j] - Z[i][j] - G[i][j] for j in range(cols)] for i in range(rows)]
        nE = sum(x * x for rr in E for x in rr)
        nY = sum(x * x for rr in Y for x in rr)
        eps2 = Fraction(nE) / nY
        if eps2 >= 1:
            continue
        R = rank_frac(Z)
        lhs = D(R) * (D(b) + D(m).ln() / D(2).ln())
        rhs = prop2_rhs(r, eps2, m, mut)
        check(lhs >= rhs - D(10) ** -40, f"Proposition 2 fails: r={r} R={R} m={m} b={b} eps2={eps2}")
        n += 1
    check(n >= 150, "too few admissible instances")
    return n


def prop2_exact_case():
    """eps = 0, b = 0: R >= r; exhaustive for r = 2, entries in [-4, 4], m in 2..5."""
    n = 0
    for m in range(2, 6):
        for z in itertools.product(range(-4, 5), repeat=4):
            Z = [[z[0], z[1]], [z[2], z[3]]]
            if all((Z[i][j] - (1 if i == j else 0)) % m == 0 for i in range(2) for j in range(2)):
                check(rank_frac(Z) >= 2, "R >= r at eps = 0")
                n += 1
    return n


# ---------------------------------------------------------------------------
# drivers
# ---------------------------------------------------------------------------

def run_all():
    const_square()
    na = amgm_square()
    nr = rect_constants()
    tb, tg = thresholds()
    cases = run_theorem7()
    nd = divisibility()
    np_ = prop2_random()
    ne = prop2_exact_case()
    worst = max(c[4] / c[5] for c in cases)
    print(f"complements_exact: Proposition 1 constants exact; AM-GM on {na} integer triples; "
          f"{nr} active-cone constant checks; thresholds c* = {float(tb):.4f} (bilinear), {float(tg):.3f} (general)")
    print(f"complements_exact: Theorem 7 pebble simulation on {len(cases)} runs, exact products, "
          f"peak <= M, Q/bound <= {worst:.3f}")
    print(f"complements_exact: Proposition 2 divisibility on {nd} instances, inequality on {np_} instances, "
          f"eps = 0 case on {ne} matrices")
    print("complements_exact: all checks verified")


def run_base():
    const_square()
    mc_cases = run_theorem7(quick=True)
    check(any(c[0] == "strassen" and c[1] == 3 and c[2] == 1 for c in mc_cases), "Strassen base case")
    ne = prop2_exact_case()
    print(f"complements_exact: base cases hold (square constants, Strassen d=1 at M=3, eps=0 case on {ne} matrices)")


MUTANTS = [
    ("const", lambda m: const_square(m)),
    ("amgm", lambda m: amgm_square(m)),
    ("rectconst", lambda m: rect_constants(m, trials=5)),
    ("threshold", lambda m: thresholds(m)),
    ("t7bound", lambda m: run_theorem7(m, quick=True)),
    ("t7peak", lambda m: run_theorem7(m, quick=True)),
    ("divis", lambda m: divisibility(m, trials=60)),
    ("noeps", lambda m: prop2_random(m)),
]


def run_mutations():
    killed = 0
    for name, fn in MUTANTS:
        try:
            fn(name)
        except Fail:
            killed += 1
            continue
        print(f"mutant survived: {name}")
    check(killed == len(MUTANTS), "a false variant was not rejected")
    print(f"complements_exact: MUTATION_AUDIT OK ({killed}/{len(MUTANTS)} false variants rejected)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--audit-mutations", action="store_true")
    args = ap.parse_args()
    try:
        if args.audit_mutations:
            run_mutations()
        elif args.base:
            run_base()
        else:
            run_all()
    except Fail as e:
        print(f"FAIL: {e}")
        sys.exit(1)


if __name__ == "__main__":
    main()
