#!/usr/bin/env python3
"""Exact checks for Lemma 7 (isolating a derivative in characteristic p) and Lemma 8 (coordinate-wise unions).

usage: python3 charp.py        (do not pass -O; the script refuses to run without assertions)

1. Lemma 7. For each test case (p, f, m_1, ..., m_r, F, j) it works in GF(p^D), D = f * lcm(m_i), which
   contains every K_{m_i} = GF(P^{m_i}), P = p^f. It computes u_i, G, b_j, v_i, e and R_j exactly as in the
   proof, sigma = Frob_p^{-e}, and asserts: b_j != 0, totdeg b_j < totdeg F, deg_i b_j <= deg_i F; (b) the
   formal partial derivatives d_i R_j vanish for i != j; (d) deg_i R_j <= P deg_i F (i != j), deg_j R_j <= deg_j F;
   and (a) R_j(x) = sigma(F(x)), (c) d_j R_j(x) = sigma(b_j(x)) at EVERY point x of prod_i K_{m_i}.
   Cases: p = 2, 3, 5, 7; f = 1, 2, 3; two and three directions; exponents divisible by p (u_i > 0);
   coefficients outside every K_{m_i}.
2. Lemma 8. Random families of subsets of small grids over GF(5) and GF(7): delta interpolants of each set
   with its degree vector, the separating polynomials of part (a) chosen as in its proof, and the products
   Lambda_a of part (b); asserts Lambda_a(b) = [a = b] on the union and deg_j Lambda_a < sum_nu w_{nu,j}.
The last line is printed only after every assertion has held.
"""
from __future__ import annotations

import itertools
import json
import random
import time
from math import gcd

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------- GF(p^D) with exp/log tables; elements are integers 0..q-1 (base-p digit vectors) ----------
def _pmod_irreducible(p, D):
    """Smallest monic irreducible polynomial of degree D over GF(p) whose root is primitive (by brute force)."""
    q = p ** D
    for tail in itertools.product(range(p), repeat=D):
        if tail[0] == 0:
            continue
        coeffs = list(tail) + [1]          # c_0 + c_1 x + ... + x^D
        # multiply-by-x map on digit vectors; test that x has order q - 1
        cur = [1] + [0] * (D - 1)
        seen_one_early = False
        for k in range(1, q - 1):
            top = cur[-1]
            cur = [0] + cur[:-1]
            if top:
                cur = [(cur[i] - top * coeffs[i]) % p for i in range(D)]
            if cur == [1] + [0] * (D - 1):
                seen_one_early = True
                break
        if seen_one_early:
            continue
        top = cur[-1]
        cur = [0] + cur[:-1]
        if top:
            cur = [(cur[i] - top * coeffs[i]) % p for i in range(D)]
        if cur == [1] + [0] * (D - 1):
            return coeffs
    raise RuntimeError("no primitive polynomial")


class GF:
    def __init__(self, p, D):
        self.p, self.D, self.q = p, D, p ** D
        coeffs = _pmod_irreducible(p, D)
        self.exp = [0] * (self.q - 1)
        self.log = {}
        cur = [1] + [0] * (D - 1)
        for k in range(self.q - 1):
            v = sum(c * p ** i for i, c in enumerate(cur))
            self.exp[k] = v
            assert v not in self.log
            self.log[v] = k
            top = cur[-1]
            cur = [0] + cur[:-1]
            if top:
                cur = [(cur[i] - top * coeffs[i]) % p for i in range(D)]
        assert len(self.log) == self.q - 1

    def digits(self, a):
        out = []
        for _ in range(self.D):
            out.append(a % self.p)
            a //= self.p
        return out

    def add(self, a, b):
        da, db = self.digits(a), self.digits(b)
        return sum(((x + y) % self.p) * self.p ** i for i, (x, y) in enumerate(zip(da, db)))

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[(self.log[a] + self.log[b]) % (self.q - 1)]

    def pow(self, a, e):
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp[(self.log[a] * e) % (self.q - 1)]

    def from_int(self, n):
        return n % self.p            # the prime field is {0, ..., p-1} in this encoding

    def subfield(self, k):
        assert self.D % k == 0
        Q = self.p ** k
        return [a for a in range(self.q) if self.pow(a, Q) == a]


# ---------- multivariate polynomials {exponent tuple: nonzero element} ----------
def ev(F, poly, x):
    s = 0
    for e, c in poly.items():
        t = c
        for xi, ei in zip(x, e):
            if ei:
                t = F.mul(t, F.pow(xi, ei))
        s = F.add(s, t)
    return s


def pderiv(F, poly, i):
    out = {}
    for e, c in poly.items():
        if e[i] % F.p:
            ne = list(e)
            ne[i] -= 1
            out[tuple(ne)] = F.mul(c, F.from_int(e[i]))
    return out


def totdeg(poly):
    return max((sum(e) for e in poly), default=-1)


def deg(poly, i):
    return max((e[i] for e in poly), default=-1)


def lemma7(p, f, ms, Fpoly, j, F, mutate=None):
    """Runs the construction of Lemma 7 and asserts (a)-(d) on all of prod K_{m_i}. Returns (u, v, e, #points)."""
    r = len(ms)
    assert all(gcd(ms[a], ms[b]) == 1 for a in range(r) for b in range(a + 1, r))
    assert deg(Fpoly, j) > 0
    P = p ** f
    u = []
    for i in range(r):
        exps = [e[i] for e in Fpoly if e[i] > 0]
        ui = 0
        while exps and all(x % p ** (ui + 1) == 0 for x in exps):
            ui += 1
        u.append(ui)
    G = {tuple(e[i] // p ** u[i] for i in range(r)): c for e, c in Fpoly.items()}
    dG = pderiv(F, G, j)
    assert dG, "d_j G must be nonzero"
    b = {tuple(e[i] * p ** u[i] for i in range(r)): c for e, c in dG.items()}
    assert b and totdeg(b) < totdeg(Fpoly) and all(deg(b, i) <= deg(Fpoly, i) for i in range(r))
    v = [0 if i == j else ((u[i] - u[j]) % f or f) for i in range(r)]
    if mutate == "v_zero":
        v = [0] * r
    assert all(1 <= v[i] <= f for i in range(r) if i != j)
    # e >= 0 with e = u_i - v_i (mod f m_i) for all i (generalized Chinese remainder theorem)
    L = 1
    for mi in ms:
        L = L * mi // gcd(L, mi)
    sols = [c for c in range(f * L) if all((c - (u[i] - v[i])) % (f * ms[i]) == 0 for i in range(r))]
    assert sols, "the congruences for e have no solution"
    e = sols[0]
    inv = (F.D - e % F.D) % F.D                       # sigma = Frob_p^{-e} = Frob_p^{D - e mod D} on GF(p^D)
    sigma = (lambda c: c) if mutate == "sigma_id" else (lambda c: F.pow(c, p ** inv))
    R = {tuple(ex[i] * p ** v[i] for i in range(r)): sigma(c) for ex, c in G.items()}
    assert R
    for i in range(r):
        if i != j:
            assert pderiv(F, R, i) == {}, ("d_i R_j != 0", i, v)
            assert deg(R, i) <= P * deg(Fpoly, i)
    assert deg(R, j) <= deg(Fpoly, j)
    dR = pderiv(F, R, j)
    subs = [F.subfield(f * mi) for mi in ms]
    n = 0
    for x in itertools.product(*subs):
        assert ev(F, R, x) == sigma(ev(F, Fpoly, x)), ("(a) fails", x)
        assert ev(F, dR, x) == sigma(ev(F, b, x)), ("(c) fails", x)
        n += 1
    return u, v, e, n


def lemma7_cases():
    """(p, f, ms, D, list of (F as {exponent: element-producer}, directions j))."""
    cases = []
    for p, f, ms, D, polys in [
        (2, 1, (1, 2, 3), 6, [({(2, 1, 0): 1, (0, 2, 1): 1, (1, 0, 4): "g"}, (0, 1, 2)),
                              ({(4, 2, 0): 1, (0, 6, 3): "g", (2, 0, 2): 1}, (0, 1, 2))]),
        (2, 2, (1, 3), 6, [({(2, 1): 1, (1, 4): "g", (3, 3): 1}, (0, 1)), ({(4, 6): 1, (2, 1): "g"}, (0, 1))]),
        (2, 3, (1, 2), 6, [({(3, 2): 1, (1, 4): "g"}, (0, 1)), ({(8, 2): 1, (4, 6): "g", (0, 1): 1}, (0, 1))]),
        (3, 1, (1, 2, 3), 6, [({(3, 1, 0): 1, (0, 3, 2): "g", (2, 0, 3): "g1"}, (0, 1, 2)),
                              ({(3, 2, 9): 1, (6, 1, 3): "g", (3, 0, 3): 1}, (0, 1, 2))]),
        (3, 2, (1, 2), 4, [({(3, 2): 1, (1, 9): "g", (2, 3): 1}, (0, 1)), ({(3, 9): 1, (6, 0): "g", (0, 18): 1}, (0, 1))]),
        (3, 3, (1, 2), 6, [({(2, 1): 1, (1, 3): "g", (4, 0): 1}, (0, 1)), ({(9, 3): 1, (3, 6): "g"}, (0, 1))]),
        (5, 1, (2, 3), 6, [({(5, 2): 1, (1, 5): "g", (2, 1): 1}, (0, 1)), ({(5, 25): "g", (10, 5): 1}, (0, 1))]),
        (5, 1, (1, 2, 3), 6, [({(5, 1, 5): 1, (10, 2, 1): "g", (5, 0, 5): 1}, (0, 1, 2))]),
        (7, 1, (1, 2), 2, [({(7, 1): 1, (1, 7): "g", (2, 2): 1}, (0, 1)), ({(14, 7): 1, (7, 0): "g", (0, 49): 1}, (0, 1))]),
        (5, 2, (1, 2), 4, [({(5, 2): 1, (1, 5): "g"}, (0, 1))]),
    ]:
        cases.append((p, f, ms, D, polys))
    return cases


def run_lemma7(mutate=None):
    out = []
    for p, f, ms, D, polys in lemma7_cases():
        F = GF(p, D)
        g = F.exp[1]                      # a generator of GF(p^D)^*, outside every proper subfield
        g1 = F.add(1, g)
        for spec, js in polys:
            Fpoly = {e: (g if c == "g" else g1 if c == "g1" else F.from_int(c)) for e, c in spec.items()}
            for j in js:
                if deg(Fpoly, j) <= 0:
                    continue
                u, v, e, n = lemma7(p, f, ms, Fpoly, j, F, mutate)
                out.append({"p": p, "f": f, "m": list(ms), "j": j, "u": u, "v": v, "e": e, "points": n})
    return out


# ---------- Lemma 8 over prime fields ----------
def pf_inv(a, p):
    return pow(a, p - 2, p)


def lagrange_prod(a, proj, p):
    """prod_j Lagrange basis polynomial of the set proj[j] at a_j, as {exponent: coeff} (coordinate degrees < |proj[j]|)."""
    poly = {(0,) * len(a): 1}
    for jj, (aj, Sj) in enumerate(zip(a, proj)):
        uni = {0: 1}
        for c in Sj:
            if c == aj:
                continue
            s = pf_inv((aj - c) % p, p)
            new = {}
            for k, val in uni.items():
                new[k + 1] = (new.get(k + 1, 0) + val * s) % p
                new[k] = (new.get(k, 0) - val * c * s) % p
            uni = new
        nxt = {}
        for e, cv in poly.items():
            for k, val in uni.items():
                ne = list(e)
                ne[jj] += k
                ne = tuple(ne)
                nxt[ne] = (nxt.get(ne, 0) + cv * val) % p
        poly = {e: c for e, c in nxt.items() if c}
    return poly


def pev(poly, x, p):
    s = 0
    for e, c in poly.items():
        t = c
        for xi, ei in zip(x, e):
            t = t * pow(xi, ei, p) % p
        s = (s + t) % p
    return s


def pmul(a, b, p):
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            out[e] = (out.get(e, 0) + c1 * c2) % p
    return {e: c for e, c in out.items() if c}


def padd(a, b, p):
    out = dict(a)
    for e, c in b.items():
        out[e] = (out.get(e, 0) + c) % p
    return {e: c for e, c in out.items() if c}


def run_lemma8(rng, n_cases):
    done = 0
    for _ in range(n_cases):
        p = rng.choice([5, 7])
        m = rng.choice([2, 3])
        grid = [list(range(rng.randint(2, p))) for _ in range(m)]
        pts = list(itertools.product(*grid))
        s = rng.randint(2, 4)
        sets = [rng.sample(pts, rng.randint(1, min(4, len(pts)))) for _ in range(s)]
        projs = [[sorted({x[jj] for x in W}) for jj in range(m)] for W in sets]
        wvec = [[len(pr[jj]) for jj in range(m)] for pr in projs]
        L = [{a: lagrange_prod(a, pr, p) for a in W} for W, pr in zip(sets, projs)]
        for W, Ls, w in zip(sets, L, wvec):           # the delta interpolants of each set
            for a, La in Ls.items():
                assert all(deg(La, jj) < w[jj] for jj in range(m))
                assert all(pev(La, b, p) == int(a == b) for b in W)
        union = sorted(set().union(*map(set, sets)))
        total = [sum(w[jj] for w in wvec) for jj in range(m)]
        for a in union:
            Lam = {(0,) * m: 1}
            for W, Ls, w in zip(sets, L, wvec):
                if a in Ls:
                    Lam = pmul(Lam, Ls[a], p)
                    continue
                # part (a): 1 - sum_b L_b or (X_i - b_i) L_b, whichever does not vanish at a
                one_minus = {(0,) * m: 1}
                for La in Ls.values():
                    one_minus = padd(one_minus, {e: (-c) % p for e, c in La.items()}, p)
                cands = [one_minus]
                for b, Lb in Ls.items():
                    for i in range(m):
                        e1 = [0] * m
                        e1[i] = 1
                        cands.append(pmul(padd({tuple(e1): 1}, {(0,) * m: (-b[i]) % p}, p), Lb, p))
                D = next(c for c in cands if pev(c, a, p))
                assert all(deg(D, jj) <= w[jj] for jj in range(m))
                assert all(pev(D, b, p) == 0 for b in W)
                s_ = pf_inv(pev(D, a, p), p)
                Lam = pmul(Lam, {e: c * s_ % p for e, c in D.items()}, p)
            assert all(pev(Lam, b, p) == int(a == b) for b in union)
            assert all(deg(Lam, jj) < total[jj] for jj in range(m))
        done += 1
    return done


def main():
    t0 = time.time()
    res5 = run_lemma7()
    n6 = run_lemma8(random.Random(5), 60)
    npts = sum(r["points"] for r in res5)
    print(json.dumps({"lemma7": res5, "lemma8_cases": n6}, indent=1))
    primes = sorted({r["p"] for r in res5})
    print(f"elapsed {time.time() - t0:.2f} s")
    print(f"all assertions held: Lemma 7 in {len(res5)} cases (p in {primes}, f <= 3), (a) and (c) at all "
          f"{npts} grid points; Lemma 8 in {n6} random families")


if __name__ == "__main__":
    main()
