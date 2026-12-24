#!/usr/bin/env python3
"""Stress tests for check.py: independent recomputation, boundary cases and mutations.

1. Constants of Table 2 and the rho values recomputed by separate code (unrolled recursions, own
   formula for the constant of [GJ26, Theorem 12.2]) and compared with the JSON printed by check.py.
2. Theorem 1 at every point of Omega (not samples), with this file's own field arithmetic.
3. Proposition 5 at its threshold by a second method: B_h spanned by all line codewords;
   dim(B_h cap K^Z) = dim B_h - rank of the restriction to the complement of Z.
4. Theorem 7(b) and Proposition 8 by separate searches.
5. Mutations: altered copies of check.py, each of which must be rejected by its own assertions.
Every check is an assert; refuses to run under python -O.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import math
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------- own field arithmetic (tuples)
def p_clean(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def p_mul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return p_clean(r, p)


def p_rem(a, m, p):
    a = list(a)
    dm = len(m) - 1
    inv = pow(m[-1], -1, p)
    while len(a) - 1 >= dm:
        c = (a[-1] * inv) % p
        sh = len(a) - 1 - dm
        for i in range(dm + 1):
            a[sh + i] = (a[sh + i] - c * m[i]) % p
        a.pop()
        a = p_clean(a, p) if not a or a[-1] == 0 else a
    return p_clean(a, p)


def p_gcd(a, b, p):
    a, b = p_clean(a, p), p_clean(b, p)
    while b:
        a, b = b, p_rem(a, b, p)
    return a


def p_powmod(base, e, mod, p):
    res, b = [1], p_rem(base, mod, p)
    while e:
        if e & 1:
            res = p_rem(p_mul(res, b, p), mod, p)
        b = p_rem(p_mul(b, b, p), mod, p)
        e >>= 1
    return res


def is_irred(f, p):
    d = len(f) - 1
    xp = [0, 1]
    for k in range(1, d // 2 + 1):
        xp = p_powmod(xp, p, f, p)
        diff = list(xp) + [0] * max(0, 2 - len(xp))
        diff[1] = (diff[1] - 1) % p
        if len(p_gcd(p_clean(diff, p), f, p)) > 1:
            return False
    return True


class Field:
    def __init__(self, p, s):
        self.p, self.s, self.q = p, s, p ** s
        rng = random.Random(1000 * p + s)
        while True:
            f = [rng.randrange(1, p)] + [rng.randrange(p) for _ in range(s - 1)] + [1]
            if is_irred(f, p):
                break
        self.mod = f
        self.zero = (0,) * s
        self.one = (1,) + (0,) * (s - 1)

    def c(self, n):
        return (n % self.p,) + (0,) * (self.s - 1)

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % self.p for x, y in zip(a, b))

    def mul(self, a, b):
        p, s = self.p, self.s
        out = [0] * (2 * s - 1)
        for i in range(s):
            if a[i]:
                for j in range(s):
                    out[i + j] += a[i] * b[j]
        for i in range(2 * s - 2, s - 1, -1):
            cc = out[i] % p
            if cc:
                for j in range(s):
                    out[i - s + j] -= cc * self.mod[j]
        return tuple(out[i] % p for i in range(s))

    def pow(self, a, e):
        if e < 0:
            a, e = self.inv(a), -e
        res = self.one
        while e:
            if e & 1:
                res = self.mul(res, a)
            a = self.mul(a, a)
            e >>= 1
        return res

    def inv(self, a):
        assert a != self.zero
        return self.pow(a, self.q - 2)

    def frob_inv(self, a, e):
        return self.pow(a, self.p ** ((-e) % self.s))

    def rand(self, rng):
        while True:
            t = tuple(rng.randrange(self.p) for _ in range(self.s))
            if t != self.zero:
                return t

    def roots_of_unity(self, n):
        assert (self.q - 1) % n == 0
        rng = random.Random(n + 17 * self.s)
        primes = [d for d in range(2, n + 1) if n % d == 0 and all(d % e for e in range(2, d))]
        while True:
            g = self.pow(self.rand(rng), (self.q - 1) // n)
            if all(self.pow(g, n // d) != self.one for d in primes):
                break
        out = [self.one]
        for _ in range(n - 1):
            out.append(self.mul(out[-1], g))
        assert len(set(out)) == n
        return out


class Field2(Field):
    """GF(2^s) with elements packed in Python ints (bit i = coefficient of x^i)."""

    def __init__(self, s):
        self.p, self.s, self.q = 2, s, 2 ** s
        rng = random.Random(2000 + s)
        while True:
            f = [1] + [rng.randrange(2) for _ in range(s - 1)] + [1]
            if is_irred(f, 2):
                break
        self.modint = sum(1 << i for i, c in enumerate(f) if c)
        self.zero, self.one = 0, 1

    def c(self, n):
        return n % 2

    def add(self, a, b):
        return a ^ b

    sub = add

    def mul(self, a, b):
        r, top, m = 0, 1 << self.s, self.modint
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & top:
                a ^= m
        return r

    def rand(self, rng):
        return rng.randrange(1, self.q)


def ev(poly, pt, F):
    acc = F.zero
    for m, c in poly.items():
        t = c
        for x, e in zip(pt, m):
            if e:
                t = F.mul(t, F.pow(x, e))
        acc = F.add(acc, t)
    return acc


def deriv(poly, i, F):
    out = {}
    for m, c in poly.items():
        if m[i] % F.p:
            nm = m[:i] + (m[i] - 1,) + m[i + 1:]
            out[nm] = F.add(out.get(nm, F.zero), F.mul(c, F.c(m[i])))
    return {m: c for m, c in out.items() if c != F.zero}


def rank(rows, F):
    rows = [list(r) for r in rows]
    rk, ncols = 0, (len(rows[0]) if rows else 0)
    for col in range(ncols):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != F.zero), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        iv = F.inv(rows[rk][col])
        rows[rk] = [F.mul(x, iv) for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != F.zero:
                f = rows[i][col]
                rows[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


# ---------------------------------------------------------------- 1. constants
def kU(t, K):
    """Unrolled: kappa^U_t = 2^{e_t} max{10,2K+3} + sum_{m=3}^t 2(m-1) 2^{e_t - e_m}, e_m = sum_{j=3}^m j."""
    if t == 1:
        return 2
    e = lambda m: sum(range(3, m + 1))
    return 2 ** e(t) * max(10, 2 * K + 3) + sum(2 * (m - 1) * 2 ** (e(t) - e(m)) for m in range(3, t + 1))


def kP(t, K):
    vals = {1: 2, 2: 2 * K + 3}
    for m in range(3, t + 1):
        vals[m] = 2 * (m - 1) + sum(math.factorial(m - 1) // (math.factorial(k - 1) * math.factorial(m - k)) * vals[k]
                                    for k in range(1, m))
    return vals[t]


def CG(t, tau):
    a = t * tau if isinstance(tau, int) else math.ceil(t * tau)
    m, c = t - 2, t * 2 ** t
    pm = 0
    for d in range(1, m + 1):
        pm = d * pm + 1
    B = 2 * t * a
    for d in range(1, m + 1):
        B += 4 * c * math.factorial(d) * (2 * a) ** d * t ** (d - 1)
    return t * a * B ** pm


def sci4(n):
    """Correctly rounded 4-digit mantissa and exponent, from the decimal string."""
    s = str(n)
    if len(s) <= 4:
        return [s, 0]
    tail = s[4:]
    q = int(s[:4]) + (1 if 2 * int(tail) >= 10 ** len(tail) else 0)
    k = len(s) - 1
    if q == 10000:
        q, k = 1000, k + 1
    return [f"{str(q)[0]}.{str(q)[1:]}", k]


def stress_constants():
    out = subprocess.run([sys.executable, "-B", "check.py", "--only", "constants"], cwd=HERE,
                         capture_output=True, text=True, check=True).stdout
    js = json.loads(out[out.index("\n{") + 1: out.rindex("}") + 1])["constants"]
    n = 0
    for row in js["table"]:
        t = row["t"]
        tau = 2 ** (t - 1)
        D = 1
        for k in range(1, t):
            D = D * k // math.gcd(D, k)
        assert row["D"] == D
        cg, cn, cp = CG(t, tau), t * tau * kU(t, 2 ** D), t * tau * kP(t, 2 ** D)
        assert row["C_gj26_mod"] == cg % 1000000007 and row["C_new_mod"] == cn % 1000000007 \
            and row["C_pascal_mod"] == cp % 1000000007, f"constants differ at t={t}"
        assert row["C_gj26_sci"] == sci4(cg) and row["C_new_sci"] == sci4(cn) and row["C_pascal_sci"] == sci4(cp)
        n += 1
    # rho at t = 4, tau = 8, eps = 1/4 via logarithms of the exact fractions
    t, tau, eps = 4, 8, Fraction(1, 4)
    rg = Fraction(1, t) * (eps / (2 ** t * CG(t, tau) * tau)) ** t
    rn = Fraction(1, t) * (eps / (kU(t, 2 ** 6) * tau)) ** t
    rp = Fraction(1, t) * (eps / (kP(t, 2 ** 6) * tau)) ** t
    def l10(n):
        s = str(n)
        return (len(s) - 1) + math.log10(int(s[:15]) / 10 ** (len(s[:15]) - 1))

    def lg(x):
        return l10(x.numerator) - l10(x.denominator)

    assert f"{lg(rg):.2f}" == js["rho"]["gj26_log10"] and f"{lg(rn):.2f}" == js["rho"]["new_log10"] \
        and f"{lg(rp):.2f}" == js["rho"]["pascal_log10"], "rho differs"
    # (A), (B) at K'' in a different range, by the unrolled forms
    for K in [1, 2, 3, 7, 81, 3 ** 40]:
        for f in (kU, kP):
            ks = [None] + [f(m, K) for m in range(1, 16)]
            for m in range(2, 16):
                S = sum(math.comb(m - 1, k - 1) * ks[k] for k in range(1, m))
                assert ks[m] >= S + 2 * (m - 1) and ks[m] >= m * (K + m - 1) + (m - 1)
    return n


# ---------------------------------------------------------------- 2. Theorem 1 at every point
def thm1(poly, a, j, F):
    r, p = len(a), F.p
    u = []
    for i in range(r):
        ex = [m[i] for m in poly if m[i]]
        ui = 0
        while ex and all(e % p ** (ui + 1) == 0 for e in ex):
            ui += 1
        u.append(ui)
    P = {tuple(m[i] // p ** u[i] for i in range(r)): c for m, c in poly.items()}
    dP = [max(m[i] for m in P) for i in range(r)]
    b = {tuple(m[i] * p ** u[i] for i in range(r)): c for m, c in deriv(P, j, F).items()}
    D = 0
    for i in range(r):
        for k in range(i + 1, r):
            g = math.gcd(a[i], a[k])
            D = g if D == 0 else D * g // math.gcd(D, g)
    v = [0 if i == j else ((u[i] - u[j]) % D or D) for i in range(r)]
    # solve e = u_i - v_i mod a_i by brute force over one period
    L = 1
    for x in a:
        L = L * x // math.gcd(L, x)
    e = next(e for e in range(L) if all((e - (u[i] - v[i])) % a[i] == 0 for i in range(r)))
    eps = [(-1) ** (((u[i] - v[i] - e) // a[i]) % 2) for i in range(r)]
    pre = [p ** v[i] * dP[i] if eps[i] < 0 else 0 for i in range(r)]
    R = {tuple(pre[i] + eps[i] * p ** v[i] * m[i] for i in range(r)): F.frob_inv(c, e) for m, c in P.items()}
    return R, b, pre, eps, e, D


def stress_thm1():
    rng = random.Random(31)
    cases = [(2, 8, (2, 4), [(2, 1), (0, 3), (2, 0), (1, 2)]), (3, 4, (1, 2), [(3, 1), (0, 2), (3, 0), (1, 1)]),
             (5, 4, (1, 2), [(5, 1), (0, 3), (5, 2), (1, 0)]), (2, 12, (1, 2, 3), [(2, 1, 2), (0, 3, 0), (2, 0, 2), (1, 1, 1)]),
             (3, 4, (2,), [(3,), (6,), (0,)])]
    n = 0
    for p, s, a, mons in cases:
        F = Field2(s) if p == 2 else Field(p, s)
        om = [F.roots_of_unity(p ** ai + 1) for ai in a]
        poly = {m: F.rand(rng) for m in mons}
        for j in range(len(a)):
            if not any(m[j] for m in poly):
                continue
            R, b, pre, eps, e, D = thm1(poly, a, j, F)
            for i in range(len(a)):
                if i != j:
                    assert not deriv(R, i, F), "isolation"
                    assert max(m[i] for m in R) <= p ** D * max(m[i] for m in poly), "degree"
            dR = deriv(R, j, F)
            for x in itertools.product(*om):
                mj = F.one
                for i in range(len(a)):
                    mj = F.mul(mj, F.pow(x[i], pre[i]))
                assert ev(R, x, F) == F.mul(mj, F.frob_inv(ev(poly, x, F), e)), "zero-set identity"
                # planted zero at x: shift the constant term
                sh = dict(poly)
                z = (0,) * len(a)
                sh[z] = F.sub(sh.get(z, F.zero), ev(poly, x, F))
                sh = {m: c for m, c in sh.items() if c != F.zero}
                Rs, bs, pres, epss, es, _ = thm1(sh, a, j, F)
                mjs = F.one
                for i in range(len(a)):
                    mjs = F.mul(mjs, F.pow(x[i], pres[i]))
                lhs = ev(deriv(Rs, j, F), x, F)
                rhs = F.mul(F.mul(F.c(epss[j]), mjs), F.mul(F.pow(x[j], epss[j] - 1), F.frob_inv(ev(bs, x, F), es)))
                assert lhs == rhs and ((lhs != F.zero) == (ev(bs, x, F) != F.zero)), "derivative formula"
            n += 1
    return n


# ---------------------------------------------------------------- 3. Proposition 5, second method
def stress_inner():
    F = Field2(24)
    om = [F.roots_of_unity(9), F.roots_of_unity(17)]
    H = 7                                   # kappa^P_2(2) = 7, d = 1, a = (3, 4)
    grid = list(itertools.product(*om))
    gi = {x: k for k, x in enumerate(grid)}
    gens = []                               # all line codewords of B_h, h = (H, H)
    for i in range(2):
        other = om[1 - i]
        for y in other:
            line = [(z, y) if i == 0 else (y, z) for z in om[i]]
            for dg in range(len(om[i]) - H):
                vec = [F.zero] * len(grid)
                for x in line:
                    vec[gi[x]] = F.pow(x[i], dg)
                gens.append(vec)
    dimB = len(grid) - H * H
    assert rank(gens, F) == dimB, "dim B_h"
    rng = random.Random(5)
    Es = [{(1, 1): F.one, (1, 0): om[1][2], (0, 1): om[0][1], (0, 0): F.mul(om[0][1], om[1][2])}]
    for _ in range(2):
        pts = [(rng.choice(om[0]), rng.choice(om[1])) for _ in range(2)]
        mon = [(0, 0), (1, 0), (0, 1), (1, 1)]
        A = [[ev({m: F.one}, x, F) for m in mon] for x in pts]
        # a null vector: fix the coefficient of X1X2 to 1, solve 2x3 system by brute elimination
        sol = None
        for c11 in [F.one]:
            for trial in range(200):
                c10 = F.rand(rng)
                # solve c00 + c01*y = -(c10 x + c11 x y) at the two points
                (x1, y1), (x2, y2) = pts
                r1 = F.sub(F.zero, F.add(F.mul(c10, x1), F.mul(c11, F.mul(x1, y1))))
                r2 = F.sub(F.zero, F.add(F.mul(c10, x2), F.mul(c11, F.mul(x2, y2))))
                if y1 == y2:
                    continue
                c01 = F.mul(F.sub(r1, r2), F.inv(F.sub(y1, y2)))
                c00 = F.sub(r1, F.mul(c01, y1))
                sol = {(0, 0): c00, (0, 1): c01, (1, 0): c10, (1, 1): c11}
                break
        if sol:
            Es.append(sol)
    n, dims = 0, []
    for E in Es:
        Z = {x for x in grid if ev(E, x, F) == F.zero}
        comp = [gi[x] for x in grid if x not in Z]
        dim_BZ = dimB - rank([[v[k] for k in comp] for v in gens], F)
        Lg = []
        for i in range(2):
            for y in om[1 - i]:
                line = [(z, y) if i == 0 else (y, z) for z in om[i]]
                if all(x in Z for x in line):
                    for dg in range(len(om[i]) - H):
                        vec = [F.zero] * len(grid)
                        for x in line:
                            vec[gi[x]] = F.pow(x[i], dg)
                        Lg.append(vec)
        dimL = rank(Lg, F) if Lg else 0
        assert dim_BZ == dimL, "inner generation (second method)"
        dims.append((len(Z), dimL))
        n += 1
    assert dims[0][1] > 0 and any(z >= 2 and dl == 0 for z, dl in dims[1:]), "cases with and without lines"
    return n


# ---------------------------------------------------------------- 4. separate searches
def stress_boundary():
    rng = random.Random(77)
    # Theorem 7(b) by an independent rank computation
    for p, s, a in [(2, 6, 1), (3, 6, 1)]:
        F = Field2(s) if p == 2 else Field(p, s)
        o1, o2 = F.roots_of_unity(p ** a + 1), F.roots_of_unity(p ** (3 * a) + 1)
        assert set(o1) <= set(o2)
        T = [(z, z) for z in o1]
        for D in range(0, p ** a + 1):
            mons = [(i, j) for i in range(D + 1) for j in range(D + 1 - i)]
            rk = rank([[F.mul(F.pow(x, i), F.pow(y, j)) for (i, j) in mons] for (x, y) in T], F)
            assert (rk == len(T)) == (D >= p ** a), "Theorem 7(b) threshold"
    # Proposition 8 by enumeration of pairs (v1, v2) up to the bound
    for k in range(2, 6):
        p1, q, p2 = 2 * k + 1, 2 * k - 1, 4 * k
        a0 = next(x for x in range(p1 * p2, p1 * p2 * q + 1, p1 * p2) if (x + p1) % q == 0)
        a = (a0, a0 + p1, a0 + p2)
        g01, g02, g12 = math.gcd(a[0], a[1]), math.gcd(a[0], a[2]), math.gcd(a[1], a[2])
        u0 = next(u for u in range(p1 * p2) if u % p1 == 0 and (-u) % p2 == 2 * k)
        best = min(max(v1, v2) for v1 in range(1, 3 * k * k) for v2 in range(1, 3 * k * k)
                   if (v1 + u0) % g01 == 0 and (v2 + u0) % g02 == 0 and (v1 - v2) % g12 == 0)
        assert best == 2 * k * k + k, "Proposition 8"
    return 2


# ---------------------------------------------------------------- 5. mutations
MUTANTS = [
    ("sign eps_i dropped", "        eps.append(1 if (k_i % 2 == 0) else -1)", "        eps.append(1)", "thm1"),
    ("shift v_i = 0", "            v[i] = D if rem == 0 else rem       # v_i in {1, ..., D}", "            v[i] = 0", "thm1"),
    ("D(a) replaced by 1", "    D = math.lcm(*gcds) if gcds else 0          # D(a); 0 for r = 1", "    D = 1 if gcds else 0", "thm1"),
    ("kappa^P_2 = 2K + 2", "    ks = [None, 2, 2 * K + 3]", "    ks = [None, 2, 2 * K + 2]", "constants"),
    ("diagonal of Lemma 9 removed", "acc = F.add(acc, F.mul(F.pow(z, al), F.mul(z, F.pow(z, be))))", "acc = F.add(acc, F.mul(F.pow(z, al), F.pow(z, be)))", "dual"),
    ("Theorem 7(b) bound lowered", "require(Dmin == p ** a, ", "require(Dmin == p ** a - 1, ", "interior"),
    ("Proposition 8 bound raised", "require(W == 2 * k * k + k, ", "require(W == 2 * k * k + k + 1, ", "crt"),
]


def stress_mutations():
    src = (HERE / "check.py").read_text()
    killed = 0
    with tempfile.TemporaryDirectory() as td:
        for name, old, new, section in MUTANTS:
            assert src.count(old) == 1, f"mutation anchor not unique: {name}"
            path = os.path.join(td, "check_mutant.py")
            Path(path).write_text(src.replace(old, new))
            res = subprocess.run([sys.executable, "-B", path, "--only", section], capture_output=True, text=True)
            assert res.returncode != 0 and "AssertionError" in res.stderr, f"mutant survived: {name}"
            killed += 1
    return killed


def main():
    n_const = stress_constants()
    n_thm1 = stress_thm1()
    n_inner = stress_inner()
    n_bd = stress_boundary()
    n_mut = stress_mutations()
    print(f"all stress checks held: {n_const} table rows recomputed, {n_thm1} Theorem 1 cases at every grid point, "
          f"{n_inner} Proposition 5 cases by a second method, {n_bd} separate searches, {n_mut} mutations rejected")


if __name__ == "__main__":
    main()
