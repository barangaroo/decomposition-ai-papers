#!/usr/bin/env python3
"""Stress tests for multishift.py (Section 4): independent recomputation, separate searches and mutations.

1. Theorems 15 and 16 at every point of Omega and at random points of (F^x)^r, with this file's own field
   arithmetic (log tables) and its own pointwise evaluation of the construction: the identities
   B(x) v(x) = R(x), the values at z, det B(x) = 0 at the other zeros, and the "iff" of Theorem 16.
2. The constants of Tables 4 and 5 and the data of Figure 2, recomputed by separate code (the recursion with
   max{2t, .} as first written, the constant of Gay and Jeronimo and kappa^P from stress.py) and compared with
   the JSON printed by multishift.py.
3. Theorem 21 by a full-period search over e (every residue of e modulo lcm(2 a_i)), for k = 2, 3 and p = 2, 3:
   the least max|c_i| subject to p not dividing c_j, for j = 0, 1, 2.
4. Mutations: altered copies of multishift.py, each of which must be rejected by its own assertions.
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
from stress import CG, kP, sci4  # noqa: E402  (independent of check.py and multishift.py)


# ---------------------------------------------------------------- own field GF(p^k) by log tables
class LogField:
    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p ** k
        self.mod = self._irreducible()
        # find a primitive element and build tables; elements are integers 0..q-1 (base-p digits)
        for g in range(2, self.q):
            exp, x, seen = [0] * (self.q - 1), 1, set()
            ok = True
            for i in range(self.q - 1):
                if x in seen:
                    ok = False
                    break
                seen.add(x)
                exp[i] = x
                x = self._mul_raw(x, g)
            if ok and x == 1:
                break
        self.exp = exp
        self.log = {v: i for i, v in enumerate(exp)}

    def _digits(self, x):
        return [(x // self.p ** i) % self.p for i in range(self.k)]

    def _num(self, ds):
        return sum(d * self.p ** i for i, d in enumerate(ds))

    def _mul_raw(self, x, y):
        a, b, p, k = self._digits(x), self._digits(y), self.p, self.k
        prod = [0] * (2 * k - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                prod[i + j] = (prod[i + j] + ai * bj) % p
        for i in range(2 * k - 2, k - 1, -1):
            c = prod[i]
            if c:
                for j in range(k + 1):
                    prod[i - k + j] = (prod[i - k + j] - c * self.mod[j]) % p
        return self._num(prod[:k])

    def _irreducible(self):
        p, k = self.p, self.k
        for tail in itertools.product(range(p), repeat=k):
            f = list(tail) + [1]
            if f[0] == 0:
                continue
            # no factor of degree <= k/2: brute force over monic polynomials (k <= 12, small p)
            if all(self._has_no_factor(f, d) for d in range(1, k // 2 + 1)):
                return f
        raise AssertionError("no irreducible polynomial")

    def _has_no_factor(self, f, d):
        p = self.p
        for tail in itertools.product(range(p), repeat=d):
            g = list(tail) + [1]
            r = list(f)
            while len(r) >= len(g):
                c = r[-1] % p
                if c:
                    for i in range(len(g)):
                        r[len(r) - len(g) + i] = (r[len(r) - len(g) + i] - c * g[i]) % p
                r.pop()
            if not any(r):
                return False
        return True

    def add(self, x, y):
        return self._num([(a + b) % self.p for a, b in zip(self._digits(x), self._digits(y))])

    def neg(self, x):
        return self._num([(-a) % self.p for a in self._digits(x)])

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def mul(self, x, y):
        if x == 0 or y == 0:
            return 0
        return self.exp[(self.log[x] + self.log[y]) % (self.q - 1)]

    def pw(self, x, e):
        if x == 0:
            assert e > 0
            return 0
        return self.exp[(self.log[x] * e) % (self.q - 1)]

    def frob(self, x, s):
        return self.pw(x, pow(self.p, s % self.k))

    def roots_of_unity(self, n):
        assert (self.q - 1) % n == 0
        return [self.exp[(i * (self.q - 1) // n) % (self.q - 1)] for i in range(n)]

    def det(self, M):
        M = [row[:] for row in M]
        n, d = len(M), 1
        for c in range(n):
            piv = next((r for r in range(c, n) if M[r][c]), None)
            if piv is None:
                return 0
            if piv != c:
                M[c], M[piv] = M[piv], M[c]
                d = self.neg(d)
            d = self.mul(d, M[c][c])
            inv = self.pw(M[c][c], self.q - 2)
            for r in range(c + 1, n):
                f = self.mul(M[r][c], inv)
                if f:
                    M[r] = [self.sub(M[r][j], self.mul(f, M[c][j])) for j in range(n)]
        return d


# ---------------------------------------------------------------- pointwise construction
def row_values(F, P, alpha, eps, twist, e, z, x):
    """Value at x of the polynomial M * P^{[twist]}((X_c^{eps p^{e_c}})_c) and of its telescoping cofactors H_c."""
    p, r = F.p, len(e)
    Ptw = {g: F.frob(cf, twist) for g, cf in P.items()}
    Yx = [F.pw(x[c], p ** e[c]) if eps == 1 else F.pw(F.pw(x[c], p ** e[c]), F.q - 2) for c in range(r)]
    y = [F.pw(z[c], p ** e[c]) if eps == 1 else F.pw(F.pw(z[c], p ** e[c]), F.q - 2) for c in range(r)]
    M = 1
    if eps == -1:
        for c in range(r):
            M = F.mul(M, F.pw(x[c], alpha[c] * p ** e[c]))
    g_val = 0
    H = [0] * r
    for g, cf in Ptw.items():
        term = cf
        for c in range(r):
            term = F.mul(term, F.pw(Yx[c], g[c]))
        g_val = F.add(g_val, term)
        for c in range(r):
            if g[c] == 0:
                continue
            t = cf
            for b in range(c):
                t = F.mul(t, F.pw(y[b], g[b]))
            for b in range(c + 1, r):
                t = F.mul(t, F.pw(Yx[b], g[b]))
            dq = 0
            for i in range(g[c]):
                dq = F.add(dq, F.mul(F.pw(Yx[c], i), F.pw(y[c], g[c] - 1 - i)))
            H[c] = F.add(H[c], F.mul(t, dq))
    g_val = F.mul(M, g_val)
    if eps == -1:
        for c in range(r):
            H[c] = F.mul(F.mul(F.neg(y[c]), F.pw(F.pw(x[c], p ** e[c]), F.q - 2)), F.mul(M, H[c]))
    return g_val, H


def b_values(F, P, u, x):
    xu = [F.pw(x[c], F.p ** u[c]) for c in range(len(u))]
    out = []
    for c in range(len(u)):
        v = 0
        for g, cf in P.items():
            if g[c] % F.p:
                t = F.mul(cf, (g[c] % F.p) if F.p > 2 else 1)
                for b in range(len(u)):
                    t = F.mul(t, F.pw(xu[b], g[b] - (1 if b == c else 0)))
                v = F.add(v, t)
        out.append(v)
    return out


def F_value(F, P, u, x):
    v = 0
    for g, cf in P.items():
        t = cf
        for c in range(len(u)):
            t = F.mul(t, F.pw(F.pw(x[c], F.p ** u[c]), g[c]))
        v = F.add(v, t)
    return v


def thm15_matrix(F, P, u, a, z, x):
    """B(x) and R(x) of Theorem 15, evaluated pointwise."""
    p, r = F.p, len(a)
    d = [ai - a[0] for ai in a]
    alpha = [max(g[c] for g in P) for c in range(r)]
    s = [sum(d[:k]) for k in range(r)]
    E = [u[k] + (r - 1 - k) * d[k] + s[k] for k in range(r)]
    rows_x, rows_z = [], []
    for m in range(r):
        e = [u[c] + m * d[c] for c in range(r)]
        eps = 1 if m % 2 == 0 else -1
        rows_x.append(row_values(F, P, alpha, eps, -m * a[0], e, z, x))
        rows_z.append(row_values(F, P, alpha, eps, -m * a[0], e, z, z))
    B, R, Bz = [], [], []
    for k in range(r):
        m = r - 1 - k
        gx, Hx = rows_x[m]
        _, Hz = rows_z[m]
        L = [u[c] + m * d[c] + s[k] for c in range(r)]
        bt = [F.mul(F.pw(F.sub(x[c], z[c]), p ** L[c] - p ** E[c]) if L[c] > E[c] else 1, F.frob(Hx[c], s[k])) for c in range(r)]
        btz = [F.frob(Hz[c], s[k]) if L[c] == E[c] else 0 for c in range(r)]
        Rk = F.frob(gx, s[k])
        if k > 0:
            lam = F.mul(btz[k - 1], F.pw(Bz[k - 1][k - 1], F.q - 2))
            bt = [F.sub(bt[c], F.mul(lam, B[k - 1][c])) for c in range(r)]
            btz = [F.sub(btz[c], F.mul(lam, Bz[k - 1][c])) for c in range(r)]
            Rk = F.sub(Rk, F.mul(lam, R[k - 1]))
        B.append(bt)
        Bz.append(btz)
        R.append(Rk)
    return B, R, Bz, E


def thm16_matrix(F, P, u, a, z, x):
    p = F.p
    d1, d2 = a[1] - a[0], a[2] - a[0]
    alpha = [max(g[c] for g in P) for c in range(3)]
    specs = [(-1, -a[0], [u[0], u[1] + d1, u[2] + d2]), (1, 0, list(u)), (-1, a[2], [u[0] + d2, u[1] + d2 - d1, u[2]])]
    B, vals = [], []
    for eps, tw, e in specs:
        gx, Hx = row_values(F, P, alpha, eps, tw, e, z, x)
        B.append([F.mul(Hx[c], F.pw(F.sub(x[c], z[c]), p ** e[c] - p ** u[c]) if e[c] > u[c] else 1) for c in range(3)])
        vals.append(gx)
    return B, vals


def plant_zero(F, P_rest, u, z):
    """Add a constant so that F vanishes at z."""
    P = dict(P_rest)
    P[tuple(0 for _ in u)] = F.neg(F_value(F, P_rest, u, z))
    return P


def stress_thm15_16():
    rng = random.Random(20261223)
    n_cases, n_points = 0, 0
    configs = [(2, 12, [1, 2, 3], [1, 0, 1]), (2, 12, [1, 2, 6], [0, 1, 0]), (2, 12, [1, 2, 3, 6], [0, 0, 1, 0]),
               (3, 6, [1, 3], [1, 0])]
    fields = {}
    for p, k, a, u in configs:
        F = fields.setdefault((p, k), LogField(p, k))
        oms = [F.roots_of_unity(p ** ai + 1) for ai in a]
        r = len(a)
        for trial in range(2):
            while True:
                z = [rng.choice(om) for om in oms]
                monos = [tuple(rng.randrange(0, 3) for _ in range(r)) for _ in range(4)] + \
                        [tuple(1 if c == i else 0 for c in range(r)) for i in range(r)]
                P_rest = {g: rng.randrange(1, F.q) for g in monos if any(g)}
                P = plant_zero(F, P_rest, u, z)
                alpha = [max(g[c] for g in P) for c in range(r)]
                # P must involve every variable with some exponent prime to p (so that u is the true profile)
                if all(alpha) and all(any(g[c] % p for g in P) for c in range(r)) and all(b_values(F, P, u, z)):
                    break
            grid = list(itertools.product(*oms))
            zeros = [x for x in grid if F_value(F, P, u, x) == 0]
            assert tuple(z) in zeros
            _, _, Bz, E = thm15_matrix(F, P, u, a, z, z)
            for i in range(r):
                for j in range(r):
                    assert (Bz[i][j] != 0) == (i == j), "Theorem 15: B(z) diagonal with nonzero diagonal"
            pts = grid + [tuple(rng.randrange(1, F.q) for _ in range(r)) for _ in range(20)]
            for x in pts:
                B, R, _, _ = thm15_matrix(F, P, u, a, z, x)
                v = [F.pw(F.sub(x[c], z[c]), p ** E[c]) if x[c] != z[c] else 0 for c in range(r)]
                for kk in range(r):
                    acc = 0
                    for c in range(r):
                        acc = F.add(acc, F.mul(B[kk][c], v[c]))
                    assert acc == R[kk], "Theorem 15: B(x) v(x) = R(x)"
                if x in zeros:
                    assert all(Rk == 0 for Rk in R), "Theorem 15: R_k vanishes at zeros"
                    if x != tuple(z):
                        assert F.det(B) == 0, "Theorem 15: det B vanishes at the other zeros"
                n_points += 1
            if r == 3:
                Bg, _ = thm16_matrix(F, P, u, a, z, tuple(z))
                bz = b_values(F, P, u, z)
                assert Bg[0][1] == Bg[0][2] == Bg[2][0] == Bg[2][1] == 0, "Theorem 16: shape of B_G(z)"
                assert Bg[1] == bz, "Theorem 16: middle row is (b_0, b_1, b_2)(z)"
                assert Bg[0][0] != 0 and Bg[2][2] != 0
                for x in pts:
                    Bx, vals = thm16_matrix(F, P, u, a, z, x)
                    v = [F.pw(F.sub(x[c], z[c]), p ** u[c]) if x[c] != z[c] else 0 for c in range(3)]
                    for kk in range(3):
                        acc = 0
                        for c in range(3):
                            acc = F.add(acc, F.mul(Bx[kk][c], v[c]))
                        assert acc == vals[kk], "Theorem 16: rows"
                    if x in zeros and x != tuple(z):
                        assert F.det(Bx) == 0, "Theorem 16: det vanishes at the other zeros"
            n_cases += 1
    # the "iff" of Theorem 16: P = (Y_c - z_c)^2 Y_c + sum_{j != c} (Y_j - z_j) has b_c(z) = 0 (p = 2)
    F = fields[(2, 12)]
    oms = [F.roots_of_unity(2 ** ai + 1) for ai in (1, 2, 3)]
    z = [oms[0][1], oms[1][2], oms[2][4]]
    n_iff = 0
    for c in range(3):
        P = {}
        # (Y_c - z_c)^2 Y_c = Y_c^3 + z_c^2 Y_c  (characteristic 2)
        P[tuple(3 if j == c else 0 for j in range(3))] = 1
        P[tuple(1 if j == c else 0 for j in range(3))] = F.pw(z[c], 2)
        const = F.mul(F.pw(z[c], 2), z[c])
        const = F.add(const, F.pw(z[c], 3))
        for j in range(3):
            if j != c:
                P[tuple(1 if i == j else 0 for i in range(3))] = 1
                const = F.add(const, z[j])
        P[(0, 0, 0)] = const
        assert F_value(F, P, [0, 0, 0], z) == 0 and b_values(F, P, [0, 0, 0], z)[c] == 0
        Bg, _ = thm16_matrix(F, P, [0, 0, 0], [1, 2, 3], z, tuple(z))
        assert F.det(Bg) == 0, "Theorem 16: det B_G(z) = 0 when b_c(z) = 0"
        n_iff += 1
    return n_cases, n_points, n_iff


# ---------------------------------------------------------------- 2. constants
def rho_first_form(t, tau, p):
    """The recursion as first written: q_d = max{2t, 4^d c_d d! a^{d-1} t^{d-1} prod^{d-1}}, r_d = a q_d."""
    a = math.ceil(Fraction(p, p - 1) * tau)
    prod, out = 1, []
    for d in range(1, t - 1):
        qd = max(2 * t, 4 ** d * (1 + t * 2 ** (d - 1)) * math.factorial(d) * a ** (d - 1) * t ** (d - 1) * prod ** (d - 1))
        out.append(a * qd)
        prod *= a * qd
    return t ** 3 * prod


def lcm_upto(L):
    v = 1
    for i in range(1, L + 1):
        v = v * i // math.gcd(v, i)
    return v


def cpas_own(t, tau, p):
    L = 0
    while p ** (L + 1) <= tau:
        L += 1
    K = p ** lcm_upto(L) if L >= 1 else 1
    return math.ceil(t * Fraction(tau)) * kP(t, K)


def tex4(n):
    m, e = sci4(n)
    return m if e == 0 else f"{m}\\cdot10^{{{e}}}"


def stress_constants():
    out = subprocess.run([sys.executable, "-B", "multishift.py", "--only", "constants"], cwd=HERE,
                         capture_output=True, text=True, check=True).stdout
    js = json.loads(out[out.index("\n{") + 1: out.rindex("}") + 1])["constants"]
    n = 0
    for row in js["three"]:
        tau = row["tau"]
        assert row["Csh3"] == 216 * math.ceil(Fraction(7, 4) * tau)
        assert row["Cgj4"] == tex4(CG(4, tau))
        cp = cpas_own(3, tau, 2)
        assert row["Cpas3"] == (tex4(cp) if cp >= 10 ** 6 else f"{cp:,}".replace(",", "{,}"))
        n += 1
    for row in js["highdim"]:
        t, tau = row["t"], row["tau"]
        cs = rho_first_form(t, tau, 2)
        assert row["Csh"] == tex4(cs) and row["Cgj"] == tex4(CG(t, tau))
        cp = cpas_own(t, tau, 2)
        assert row["Cpas"] == (tex4(cp) if cp >= 10 ** 6 else f"{cp:,}".replace(",", "{,}"))
        # exponents: GJ26 1 + m p_m; ours: the tau-slope of log C between two large tau
        m = t - 2
        pm = 0
        for d in range(1, m + 1):
            pm = d * pm + 1
        assert row["exp_gj"] == 1 + m * pm
        c1, c2 = rho_first_form(t, 2 ** 20, 2), rho_first_form(t, 2 ** 21, 2)
        assert c2 % c1 == 0 and c2 // c1 == 2 ** row["exp_sh"], "exponent of tau"
        n += 1
    # Figure 2(a) data
    fa = js["fig2a"]
    for i, k in enumerate(fa["tau_log2"]):
        tau = 2 ** k
        for key, v in (("Csh3", 216 * math.ceil(Fraction(7, 4) * tau)), ("Cgj4", CG(4, tau)), ("Cpas3", cpas_own(3, tau, 2))):
            assert abs(float(fa[key][i]) - math.log10(math.log10(v))) < 1e-3, f"Figure 2(a) {key} at tau=2^{k}"
    # crossover
    ks = [k for k in range(2, 17) if rho_first_form(4, 2 ** k, 2) < cpas_own(4, 2 ** k, 2)]
    assert 2 ** ks[0] == js["cross"]["tau"] and ks == list(range(ks[0], 17))
    return n


# ---------------------------------------------------------------- 3. Theorem 21, full period
def family(k):
    p1, q, p2 = 2 * k + 1, 2 * k - 1, 4 * k
    a0 = p1 * p2
    while (a0 + p1) % q:
        a0 += p1 * p2
    u0 = next(x for x in range(p1 * p2) if (-x) % p1 == 0 and (-x) % p2 == 2 * k)
    return [a0, a0 + p1, a0 + p2], [u0, 0, 0]


def stress_thm21():
    n = 0
    for k in (2, 3):
        a, u = family(k)
        period = math.lcm(*(2 * ai for ai in a))
        for p in (2, 3):
            ns = [p ** ai + 1 for ai in a]
            best = [None, None, None]
            best_ratio = None
            for e in range(period):
                res = [pow(p, (u[i] - e) % (2 * a[i]), ns[i]) for i in range(3)]   # c_i = p^{u_i - e} mod n_i
                small = [min(res[i], ns[i] - res[i]) for i in range(3)]
                c0 = min(abs(res[0] + nu * ns[0]) for nu in range(-2, 3) if (res[0] + nu * ns[0]) % p)
                ratio = max(Fraction(c0, p ** u[0]), small[1], small[2])
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                for j in range(3):
                    cj = min(abs(res[j] + nu * ns[j]) for nu in range(-2, 3) if (res[j] + nu * ns[j]) % p)
                    val = max([cj] + [small[i] for i in range(3) if i != j])
                    if best[j] is None or val < best[j]:
                        best[j] = val
            assert best[0] == p ** (2 * k * k + k), f"Theorem 21(1) at k={k}, p={p}"
            assert u[0] == 4 * k * k + 2 * k and best_ratio == p ** (2 * k * k + k), f"Theorem 21(1), factor form, at k={k}, p={p}"
            assert min(best) == p ** (2 * k * k + k - 1), f"Theorem 21(2) at k={k}, p={p}"
            n += 1
    return n


# ---------------------------------------------------------------- 4. mutations
MUTANTS = [
    ("twist sign flipped", "tw = (+m * a_list[0]) if wrong_twist else (-m * a_list[0])", "tw = (+m * a_list[0])", "thm15"),
    ("shifts s_k = 0", "s = [0] * r if wrong_s_shift else [sum(d[:k]) for k in range(r)]", "s = [0] * r", "thm15"),
    ("Psi_2 exponent of X_1 dropped", "([u_G[0] + dD2, u_G[1] + dd1, u_G[2]], +a2, -1),", "([u_G[0] + dD2, u_G[1], u_G[2]], +a2, -1),", "thm16"),
    ("lowest level 3 ell for r = 3", "b0 = (3 if bad_c3_b0 else 9)", "b0 = 3", "constants"),
    ("weight 2^d instead of 4^d", "w = 2 ** d if wrong_weight else 4 ** d", "w = 2 ** d", "constants"),
    ("Theorem 21 bound raised", "target0 = (2 * k * k + k + 1) if bad_bound else (2 * k * k + k)", "target0 = 2 * k * k + k + 1", "thm21"),
]


def stress_mutations():
    src = (HERE / "multishift.py").read_text()
    env = dict(os.environ, PYTHONPATH=str(HERE))
    killed = 0
    with tempfile.TemporaryDirectory() as td:
        for name, old, new, section in MUTANTS:
            assert src.count(old) == 1, f"mutation anchor not unique: {name}"
            path = os.path.join(td, "multishift_mutant.py")
            Path(path).write_text(src.replace(old, new))
            res = subprocess.run([sys.executable, "-B", path, "--only", section], capture_output=True, text=True, env=env)
            assert res.returncode != 0 and "AssertionError" in res.stderr, f"mutant survived: {name}"
            killed += 1
    return killed


def main():
    n_cases, n_points, n_iff = stress_thm15_16()
    n_rows = stress_constants()
    n_21 = stress_thm21()
    n_mut = stress_mutations()
    print(f"all stress checks held: Theorems 15 and 16 in {n_cases} cases at {n_points} points, {n_iff} iff cases, "
          f"{n_rows} table rows recomputed, Theorem 21 over full periods in {n_21} cases, {n_mut} mutations rejected")


if __name__ == "__main__":
    main()
