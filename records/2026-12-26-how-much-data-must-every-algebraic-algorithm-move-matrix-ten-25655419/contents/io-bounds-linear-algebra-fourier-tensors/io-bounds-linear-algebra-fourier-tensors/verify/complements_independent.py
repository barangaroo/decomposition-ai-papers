#!/usr/bin/env python3
"""
Independent checks for Section 10 (added in version 2), written separately from
complements_exact.py and sharing no code with it.

Standard library only.

  1. Proposition 1: the constants 16/6^{9/8} and 16/864^{3/8} evaluated
     directly in 50-digit decimal arithmetic from (gamma/2)^gamma divided by
     the alpha-products; the optimum of Lambda -> Lambda/(K(2M + Lambda)^sigma)
     located by golden-section search (no closed form used) at random
     active-cone weights, and compared with Lambda* = 2M/gamma and with the
     closed-form value.
  2. The three-term AM-GM bound max { x0^a0 x1^a1 x2^a2 : x >= 0, x0+x1+x2 = 1 }
     = prod (a_i/sigma)^{a_i}, by grid search on the simplex.
  3. The thresholds 6.4011 (bilinear) and 32.046 (general) by Newton's method.
  4. Theorem 7: a second implementation of the recursive algorithm, depth
     first, with its own fast-memory model (a list of live words) and its own
     I/O counter, on different witnesses (Strassen; <4,2,2;14> from two
     Strassen copies stacked along A; schoolbook <3,2,2;12>). For dense
     inputs the I/O count must equal the closed form
       Q = 3 s^2 r0^d + sum_l r0^l [ sum_q (nnz U_q + 1) s^2 (i0 j0)^{d-l-1}
            + sum_q (nnz V_q + 1) s^2 (j0 k0)^{d-l-1}
            + sum_{i,k} (nnz W_{.,i,k} + 1) s^2 (i0 k0)^{d-l-1} ]
     (terms with nnz = 0 contribute 0), must not exceed (3 + c0 d) s^2 r0^d,
     and the product is checked by Freivalds' test modulo 2^61 - 1.
  5. Proposition 2: adversarial local search over small instances (Y = I_r,
     r <= 3, and Y = J_2 (x) I_2), maximizing the right side minus the left
     side; ranks computed modulo two large primes (taking the maximum).

Usage (run from verify/):
  python3 complements_independent.py                    # all checks (exit 0)
  python3 complements_independent.py --base             # solved base cases (exit 0)
  python3 complements_independent.py --audit-mutations  # every false variant must be rejected (exit 0)
Refuses to run under `python3 -O`.
"""
import argparse
import math
import random
import sys
from decimal import Decimal, getcontext

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)

getcontext().prec = 50


class Rejected(Exception):
    pass


def must(cond, msg):
    if not cond:
        raise Rejected(msg)


# ---------------------------------------------------------------------------
# 1-3. constants
# ---------------------------------------------------------------------------

def P(x, y):
    return Decimal(x) ** Decimal(y)


def constants(mut=None):
    a, g = Decimal(3) / 8, Decimal(1) / 8
    c_bil = P(g / 2, g) / (P(a, a) ** 3)
    c_gen = P(g / 2, g) / (P(2 * a, 2 * a) * P(a, a))
    want_bil = Decimal(16) / P(6, Decimal(9) / 8)
    if mut == "c":
        want_bil = want_bil * Decimal("0.999")
    must(abs(c_bil - want_bil) < Decimal(10) ** -40, "bilinear constant")
    must(abs(c_gen - Decimal(16) / P(864, Decimal(3) / 8)) < Decimal(10) ** -40, "general constant")
    must(abs(c_bil / c_gen - P(2, Decimal(3) / 4)) < Decimal(10) ** -40, "ratio 2^(3/4)")
    must(abs(c_bil - Decimal("2.13157")) < Decimal("0.00001"), "printed value 2.13157")
    return float(c_bil), float(c_gen)


def random_weights(rng):
    while True:
        y = [rng.uniform(0.2, 5.0) for _ in range(3)]
        t = (1 / y[1] + 1 / y[2] - 1 / y[0], 1 / y[0] + 1 / y[2] - 1 / y[1], 1 / y[0] + 1 / y[1] - 1 / y[2])
        if min(t) > 0.01:
            break
    a = (1 / t[2], 1 / t[0], 1 / t[1])
    h = 1 / sum(1 / x for x in a)
    ds = sum(a) - h
    al = [x / ds for x in a]
    return al, h / ds


def golden_max(f, lo, hi, iters=200):
    phi = (math.sqrt(5) - 1) / 2
    x1, x2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
    f1, f2 = f(x1), f(x2)
    for _ in range(iters):
        if f1 < f2:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + phi * (hi - lo)
            f2 = f(x2)
        else:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - phi * (hi - lo)
            f1 = f(x1)
    return (lo + hi) / 2


def optimum(mut=None, trials=40):
    rng = random.Random(11)
    for _ in range(trials):
        al, g = random_weights(rng)
        sig = 1 + g
        K = math.prod((x / sig) ** x for x in al)
        for M in (1.0, 10.0, 1000.0):
            f = lambda L: math.log(L) - math.log(K) - sig * math.log(2 * M + L)
            Lbest = golden_max(f, 1e-9, 1e6 * M)
            Lstar = 2 * M / g
            if mut == "opt":
                Lstar = 3 * M / g
            must(abs(Lbest - Lstar) <= 1e-5 * Lstar, f"argmax {Lbest} vs {Lstar}")
            closed = (g / 2) ** g / math.prod(x ** x for x in al) * M ** (-g)
            must(abs(math.exp(f(Lstar)) - closed) <= 1e-10 * closed, "closed-form value")
    return trials


def simplex_amgm(mut=None, trials=25, grid=300):
    rng = random.Random(5)
    for _ in range(trials):
        al, g = random_weights(rng)
        sig = sum(al)
        bound = math.prod((x / sig) ** x for x in al)
        if mut == "amgm":
            bound = math.prod(x ** x for x in al) / sig ** sig * 0.9
        best = 0.0
        for i in range(grid + 1):
            for j in range(grid + 1 - i):
                x = (i / grid, j / grid, (grid - i - j) / grid)
                v = x[0] ** al[0] * x[1] ** al[1] * x[2] ** al[2]
                must(v <= bound * (1 + 1e-12), "AM-GM exceeded")
                best = max(best, v)
        must(best >= bound * (1 - 1e-2), "AM-GM maximum not approached")
    return trials


def newton(cst, add=16.0):
    c = 50.0
    for _ in range(100):
        f = cst * c ** 2.25 - 3 * c * c - add
        df = 2.25 * cst * c ** 1.25 - 6 * c
        c -= f / df
    return c


def thresholds(mut=None):
    cb, cg = constants()
    tb, tg = newton(cb), newton(cg)
    want = 6.4011 if mut != "thr" else 6.38
    must(abs(tb - want) < 5e-5, f"bilinear threshold {tb}")
    must(abs(tg - 32.046) < 5e-4, f"general threshold {tg}")
    return tb, tg


# ---------------------------------------------------------------------------
# 4. Theorem 7, second implementation
# ---------------------------------------------------------------------------

def strassen_coeffs():
    # rows: M_q = (sum alpha A)(sum beta B); C_ik = sum gamma M_q; indices (0,0),(0,1),(1,0),(1,1)
    al = [(1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 0, 0), (0, 0, 0, 1), (1, 1, 0, 0), (-1, 0, 1, 0), (0, 1, 0, -1)]
    be = [(1, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, -1), (-1, 0, 1, 0), (0, 0, 0, 1), (1, 1, 0, 0), (0, 0, 1, 1)]
    ga = [(1, 0, 0, 1), (0, 0, 1, -1), (0, 1, 0, 1), (1, 0, 1, 0), (-1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 0)]
    rs = lambda v: [[v[0], v[1]], [v[2], v[3]]]
    return [(rs(a), rs(b), rs(c)) for a, b, c in zip(al, be, ga)]


def witness(name):
    if name == "strassen":
        return 2, 2, 2, strassen_coeffs()
    if name == "422":  # A is 4x2 = [A_top; A_bottom]; C = [A_top B; A_bottom B]
        out = []
        for half in (0, 1):
            for U, V, W in strassen_coeffs():
                U4 = [[U[i - 2 * half][j] if 2 * half <= i < 2 * half + 2 else 0 for j in range(2)] for i in range(4)]
                W4 = [[W[i - 2 * half][k] if 2 * half <= i < 2 * half + 2 else 0 for k in range(2)] for i in range(4)]
                out.append((U4, V, W4))
        return 4, 2, 2, out
    if name == "school322":
        out = []
        for i in range(3):
            for j in range(2):
                for k in range(2):
                    out.append(([[int((a, b) == (i, j)) for b in range(2)] for a in range(3)],
                                [[int((a, b) == (j, k)) for b in range(2)] for a in range(2)],
                                [[int((a, b) == (i, k)) for b in range(2)] for a in range(3)]))
        return 3, 2, 2, out
    raise ValueError(name)


def verify_witness(i0, j0, k0, dec):
    for i in range(i0):
        for j in range(j0):
            for jj in range(j0):
                for k in range(k0):
                    for ii in range(i0):
                        for kk in range(k0):
                            s = sum(U[i][j] * V[jj][k] * W[ii][kk] for U, V, W in dec)
                            must(s == int(i == ii and j == jj and k == kk), "witness identity")


class Mem:
    """Fast memory as a list of live words; slow memory as a dict; I/O counted on every transfer."""

    def __init__(self, cap):
        self.cap, self.live, self.slow, self.io, self.peak = cap, [], {}, 0, 0

    def take(self, v):
        self.live.append(v)
        must(len(self.live) <= self.cap, "capacity exceeded")
        self.peak = max(self.peak, len(self.live))
        return len(self.live) - 1

    def drop_all(self):
        self.live.clear()


def stream_comb(mem, coeffs_locs, dest):
    """Streaming linear combination: at most 3 live words (accumulator, loaded word, constant)."""
    terms = [(c, loc) for c, loc in coeffs_locs if c != 0]
    if not terms:
        return
    mem.live.clear()
    acc = None
    for c, loc in terms:
        mem.io += 1
        mem.take(mem.slow[loc])
        mem.take(c)
        prod = mem.live[-1] * mem.live[-2]
        mem.live.pop()
        mem.live[-1] = prod
        if acc is None:
            acc = 0
        else:
            mem.live[0] = mem.live[0] + mem.live[-1]
            mem.live.pop()
    mem.io += 1
    mem.slow[dest] = mem.live[0]
    mem.live.clear()


def leaf_mult(mem, A, B, C, s):
    mem.live.clear()
    if s == 1:
        mem.io += 2
        mem.take(mem.slow[(A, 0, 0)])
        mem.take(mem.slow[(B, 0, 0)])
        mem.live[0] = mem.live[0] * mem.live[1]
        mem.live.pop()
        mem.io += 1
        mem.slow[(C, 0, 0)] = mem.live[0]
        mem.live.clear()
        return
    a = [[None] * s for _ in range(s)]
    b = [[None] * s for _ in range(s)]
    for u in range(s):
        for w in range(s):
            mem.io += 2
            a[u][w] = mem.slow[(A, u, w)]
            b[u][w] = mem.slow[(B, u, w)]
            mem.take(a[u][w])
            mem.take(b[u][w])
    for u in range(s):
        for v in range(s):
            mem.take(0)  # accumulator
            mem.take(0)  # product scratch
            acc = sum(a[u][w] * b[w][v] for w in range(s))
            mem.live.pop()
            mem.live.pop()
            mem.io += 1
            mem.slow[(C, u, v)] = acc
    mem.live.clear()


def run_rec(mem, wit, A, B, C, s, d, key):
    i0, j0, k0, dec = wit
    if d == 0:
        leaf_mult(mem, A, B, C, s)
        return
    ha, wa = s * i0 ** (d - 1), s * j0 ** (d - 1)
    hb, wb = s * j0 ** (d - 1), s * k0 ** (d - 1)
    hc, wc = ha, wb
    for q, (U, V, W) in enumerate(dec):
        a, b, c = key + (q, 0), key + (q, 1), key + (q, 2)
        for x in range(ha):
            for y in range(wa):
                stream_comb(mem, [(U[i][j], (A, i * ha + x, j * wa + y)) for i in range(i0) for j in range(j0)], (a, x, y))
        for x in range(hb):
            for y in range(wb):
                stream_comb(mem, [(V[j][k], (B, j * hb + x, k * wb + y)) for j in range(j0) for k in range(k0)], (b, x, y))
        run_rec(mem, wit, a, b, c, s, d - 1, key + (q,))
    for i in range(i0):
        for k in range(k0):
            for x in range(hc):
                for z in range(wc):
                    stream_comb(mem, [(dec[q][2][i][k], (key + (q, 2), x, z)) for q in range(len(dec))], (C, i * hc + x, k * wc + z))


def closed_form(wit, s, d):
    i0, j0, k0, dec = wit
    r0 = len(dec)
    nnzU = [sum(1 for row in U for v in row if v) for U, _, _ in dec]
    nnzV = [sum(1 for row in V for v in row if v) for _, V, _ in dec]
    nnzW = [[sum(1 for q in range(r0) if dec[q][2][i][k]) for k in range(k0)] for i in range(i0)]
    Q = 3 * s * s * r0 ** d
    for l in range(d):
        ea = s * s * (i0 * j0) ** (d - l - 1)
        eb = s * s * (j0 * k0) ** (d - l - 1)
        ec = s * s * (i0 * k0) ** (d - l - 1)
        per = sum((n + 1) * ea for n in nnzU if n) + sum((n + 1) * eb for n in nnzV if n) \
            + sum((n + 1) * ec for row in nnzW for n in row if n)
        Q += r0 ** l * per
    return Q


PR = (1 << 61) - 1


def freivalds(A, B, C, rng, reps=4):
    n3 = len(C[0])
    for _ in range(reps):
        x = [rng.randrange(PR) for _ in range(n3)]
        Bx = [sum(B[i][j] * x[j] for j in range(n3)) % PR for i in range(len(B))]
        ABx = [sum(A[i][j] * Bx[j] for j in range(len(B))) % PR for i in range(len(A))]
        Cx = [sum(C[i][j] * x[j] for j in range(n3)) % PR for i in range(len(C))]
        if ABx != Cx:
            return False
    return True


def theorem7(mut=None, quick=False):
    rng = random.Random(77)
    runs = 0
    for name in ("strassen", "422", "school322"):
        wit = witness(name)
        i0, j0, k0, dec = wit
        verify_witness(i0, j0, k0, dec)
        r0 = len(dec)
        must(max(i0 * j0, j0 * k0, k0 * i0) <= r0, "mu <= r0")
        for s, M in ((1, 3), (2, 12)) if quick else ((1, 3), (2, 14), (3, 27)):
            for d in (1, 2) if quick else (1, 2, 3):
                if r0 ** d * s ** 3 > 60000:
                    continue
                n1, n2, n3 = s * i0 ** d, s * j0 ** d, s * k0 ** d
                A = [[rng.randint(-50, 50) for _ in range(n2)] for _ in range(n1)]
                B = [[rng.randint(-50, 50) for _ in range(n3)] for _ in range(n2)]
                mem = Mem(M)
                for x in range(n1):
                    for y in range(n2):
                        mem.slow[("A", x, y)] = A[x][y]
                for x in range(n2):
                    for y in range(n3):
                        mem.slow[("B", x, y)] = B[x][y]
                run_rec(mem, wit, "A", "B", "C", s, d, ())
                C = [[mem.slow[("C", x, y)] for y in range(n3)] for x in range(n1)]
                must(freivalds(A, B, C, rng), f"{name}: product wrong")
                cf = closed_form(wit, s, d)
                if mut == "closed":
                    cf += 1
                must(mem.io == cf, f"{name}: I/O {mem.io} != closed form {cf}")
                c0 = 2 * (i0 * j0 + j0 * k0 + k0 * i0)
                bound = (3 + c0 * d) * s * s * r0 ** d
                if mut == "bound":
                    bound = (3 + d) * s * s * r0 ** d
                must(mem.io <= bound, f"{name}: Q {mem.io} > bound {bound}")
                must(mem.peak <= (3 if s == 1 else 2 * s * s + 2) <= M, f"{name}: peak {mem.peak}")
                runs += 1
    return runs


# ---------------------------------------------------------------------------
# 5. Proposition 2, adversarial search
# ---------------------------------------------------------------------------

PRIMES = ((1 << 61) - 1, (1 << 31) - 1)


def rank_mod(mat, p):
    m = [[x % p for x in row] for row in mat]
    rk = 0
    for c in range(len(m[0])):
        piv = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], p - 2, p)
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c] * inv % p
                m[i] = [(x - f * y) % p for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


def slack(Zint, Gint, Y, b, m, r, mut=None):
    """(RHS - LHS) of Proposition 2 for Z = Zint/2^b, G = m*Gint; None if eps >= 1."""
    sc = 2 ** b
    nE2 = 0
    for i in range(len(Y)):
        for j in range(len(Y[0])):
            e = Y[i][j] * sc - Zint[i][j] - m * Gint[i][j] * sc  # = 2^b * E_ij
            nE2 += e * e
    nY2 = sum(v * v for row in Y for v in row) * sc * sc
    if nE2 >= nY2:
        return None
    e2 = nE2 / nY2
    eps = math.sqrt(e2)
    R = max(rank_mod(Zint, p) for p in PRIMES)
    lhs = R * (b + math.log2(m))
    pre = (1 - e2) * r if mut != "pre" else r
    rhs = pre * (math.log2(m) - math.log2(1 + eps / math.sqrt(1 - e2)))
    return rhs - lhs


def adversarial(mut=None, starts=120, steps=150):
    rng = random.Random(123)
    worst = -1e9
    n = 0
    for st in range(starts):
        r = rng.choice([1, 2, 3, 2])
        blocks = rng.choice([1, 1, 2])
        Y = [[int(i % r == j % r) for j in range(r * blocks)] for i in range(r * blocks)]
        b, m = rng.randint(0, 2), rng.choice([2, 3, 5, 6, 9, 16, 31, 64])
        sc = 2 ** b
        Zi = [[Y[i][j] * sc for j in range(len(Y))] for i in range(len(Y))]
        Gi = [[0] * len(Y) for _ in range(len(Y))]
        cur = slack(Zi, Gi, Y, b, m, r, mut)
        for _ in range(steps):
            Z2 = [row[:] for row in Zi]
            G2 = [row[:] for row in Gi]
            i, j = rng.randrange(len(Y)), rng.randrange(len(Y))
            if rng.random() < 0.7:
                Z2[i][j] += rng.choice([-1, 1, -sc, sc, -Z2[i][j]])
            else:
                G2[i][j] += rng.choice([-1, 1])
            val = slack(Z2, G2, Y, b, m, r, mut)
            if val is None:
                continue
            n += 1
            must(val <= 1e-9, f"Proposition 2 violated (r={r}, m={m}, b={b}, slack {val})")
            if cur is None or val >= cur:
                Zi, Gi, cur = Z2, G2, val
            worst = max(worst, val)
    must(n >= 1000, "too few instances")
    return n, worst


# ---------------------------------------------------------------------------

def run_all():
    cb, cg = constants()
    optimum()
    simplex_amgm()
    tb, tg = thresholds()
    runs = theorem7()
    n, worst = adversarial()
    print(f"complements_independent: constants {cb:.5f} and {cg:.5f}, golden-section optimum at 2M/gamma, "
          f"simplex AM-GM, thresholds {tb:.4f} and {tg:.3f}")
    print(f"complements_independent: Theorem 7 second implementation on {runs} runs, I/O equal to the closed form, "
          f"within (3 + c0 d) s^2 r0^d, Freivalds OK")
    print(f"complements_independent: Proposition 2 adversarial search on {n} instances, largest slack {worst:.4f} (must be <= 0)")
    print("complements_independent: all independent checks hold")


def run_base():
    constants()
    runs = theorem7(quick=True)
    print(f"complements_independent: base cases hold (constants; Theorem 7 at d <= 2 on {runs} runs)")


MUTANTS = [("c", constants), ("opt", lambda m: optimum(m, trials=3)), ("amgm", lambda m: simplex_amgm(m, trials=2, grid=60)),
           ("thr", thresholds), ("closed", lambda m: theorem7(m, quick=True)), ("bound", lambda m: theorem7(m, quick=True)),
           ("pre", lambda m: adversarial(m, starts=40))]


def run_mutations():
    killed = 0
    for name, fn in MUTANTS:
        try:
            fn(name)
            print(f"mutant survived: {name}")
        except Rejected:
            killed += 1
    must(killed == len(MUTANTS), "a false variant survived")
    print(f"complements_independent: MUTATION_AUDIT OK ({killed}/{len(MUTANTS)} false variants rejected)")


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
    except Rejected as e:
        print(f"FAIL: {e}")
        sys.exit(1)


if __name__ == "__main__":
    main()
