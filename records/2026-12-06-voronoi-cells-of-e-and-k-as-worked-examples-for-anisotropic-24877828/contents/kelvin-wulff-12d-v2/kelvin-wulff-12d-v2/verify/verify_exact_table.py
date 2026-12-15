#!/usr/bin/env python3
"""Exact part of the 8-15 dimensional table: R_surf for Z^n, D_n, A_n, A_n^* (n = 8..15) and E_8.

Standard library only; integer and rational arithmetic, plus Decimal for the printed decimals.

Checks (every OK line comes from an assert that can fail):
 1. Voronoi's criterion, exhaustively, for D_8, D_9, A_8, A_9: every nonzero class
    of L/2L is hit by the enumeration, and the classes whose minimum is attained by exactly two
    vectors are exactly the classes of the roots (norm 2). So Vor(L) has one facet per root and every
    facet is at height 1/sqrt2.  For general n this is Lemma 4 of the paper, a hand proof; it is
    checked exhaustively here only for n = 8 and 9.
 2. The constructive step of Lemma 4 for n = 8..15: for random v in D_n or A_n with |v|^2 >= 4 the
    root r built in the proof satisfies r.v >= 2 (a spot check, not an exhaustive one).
 3. Closed forms. If all facets are at height h, the cone identity gives Per = n vol / h, and at
    covolume 1, R_surf^n = covol(L) / (omega_n h^n) with h, covol taken before rescaling. The script
    computes R_surf^(2n) in the form covol^2 / h^(2n) * Gamma(n/2+1)^2 / pi^n (an exact rational times a
    power of pi), asserts that it equals the simplified closed form of Corollary 5, and prints R_surf to
    12 decimals (Decimal, pi to 60 digits by Machin's formula).
 4. A_n^* (Corollary 6): exhaustively for A_8^* and A_9^*, the Voronoi-relevant vectors are the 2^(n+1)-2
    vectors u_S = 1_S - (|S|/(n+1)) 1 (S a nonempty proper subset); for n = 8..15 the exact identities
    behind the facet volumes (cone identity = Abel's identity; volume = covolume), and the perimeter computed from the
    same facet volumes checked against a second expression (a sum over subsets) before the decimals are printed.
"""
import itertools, random, sys, time
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 60
t0 = time.time()


def ok(msg):
    print("OK  " + msg, flush=True)


# ---------------------------------------------------------------- 1. exhaustive coset check
def vectors_Zm(m, maxnorm, coord):
    """All integer vectors in Z^m with |x|^2 <= maxnorm and |x_i| <= coord."""
    out = []
    def rec(pre, left):
        if len(pre) == m:
            out.append(tuple(pre)); return
        for t in range(-coord, coord + 1):
            if t * t <= left: rec(pre + [t], left - t * t)
    rec([], maxnorm)
    return out


def check_cosets(kind, n, maxnorm):
    if kind == "D":
        vecs = [v for v in vectors_Zm(n, maxnorm, 3) if any(v) and sum(v) % 2 == 0]
        def key(v):
            r = tuple(x % 2 for x in v); u = sum((x - x % 2) // 2 for x in v)
            return r, u % 2
        nclasses = 2 ** n
    else:  # A_n in the zero-sum hyperplane of Z^(n+1)
        vecs = [v for v in vectors_Zm(n + 1, maxnorm, 3) if any(v) and sum(v) == 0]
        key = lambda v: tuple(x % 2 for x in v)
        nclasses = 2 ** n
    zero = key(tuple([0] * len(vecs[0])))
    cls = {}
    for v in vecs:
        k = key(v)
        if k == zero: continue
        q = sum(x * x for x in v)
        c = cls.get(k)
        if c is None or q < c[0]: cls[k] = [q, 1]
        elif q == c[0]: c[1] += 1
    assert len(cls) == nclasses - 1, (kind, n, len(cls))
    # every class with minimum attained exactly twice has minimum norm 2, and conversely
    rel = [c for c in cls.values() if c[1] == 2]
    assert all(c[0] == 2 for c in rel)
    assert all(c[1] == 2 for c in cls.values() if c[0] == 2)
    roots = sum(1 for v in vecs if sum(x * x for x in v) == 2)
    assert 2 * len(rel) == roots
    hist = {}
    for c in cls.values(): hist[(c[0], c[1])] = hist.get((c[0], c[1]), 0) + 1
    ok(f"{kind}_{n}: all {nclasses - 1} nonzero classes of L/2L hit (norms <= {maxnorm}); "
       f"(min norm, #minimal vectors) -> #classes: {dict(sorted(hist.items()))}; "
       f"relevant vectors = the {roots} roots")
    return roots


check_cosets("D", 8, 8)
check_cosets("D", 9, 9)
check_cosets("A", 8, 8)
check_cosets("A", 9, 10)


# ---------------------------------------------------------------- 2. constructive step of Lemma 4
def root_for_D(v):
    nz = [i for i, x in enumerate(v) if x != 0]
    big = [i for i in nz if abs(v[i]) >= 2]
    r = [0] * len(v)
    sgn = lambda x: 1 if x > 0 else -1
    if big:
        i = big[0]; others = [j for j in nz if j != i]
        j = others[0] if others else (0 if i != 0 else 1)
        r[i] = sgn(v[i]); r[j] = sgn(v[j]) if v[j] != 0 else 1
    else:
        i, j = nz[0], nz[1]; r[i] = sgn(v[i]); r[j] = sgn(v[j])
    return r


def root_for_A(v):
    i = max(range(len(v)), key=lambda k: v[k]); j = min(range(len(v)), key=lambda k: v[k])
    r = [0] * len(v); r[i], r[j] = 1, -1
    return r


rng = random.Random(2026)
for n in range(8, 16):
    cnt = 0
    while cnt < 4000:
        v = [rng.randint(-3, 3) for _ in range(n)]
        if sum(v) % 2: v[0] += 1
        if sum(x * x for x in v) < 4: continue
        r = root_for_D(v)
        assert sum(x * x for x in r) == 2 and sum(r) % 2 == 0
        assert sum(a * b for a, b in zip(r, v)) >= 2
        w = [rng.randint(-3, 3) for _ in range(n + 1)]; w[-1] -= sum(w)
        if sum(x * x for x in w) >= 4:
            ra = root_for_A(w)
            assert sum(a * b for a, b in zip(ra, w)) >= 2
        cnt += 1
ok("constructive step of Lemma 4 (a root r with r.v >= 2 for |v|^2 >= 4) on 4000 random vectors of D_n and A_n, n = 8..15")


# ---------------------------------------------------------------- 3. closed forms
def pi_machin():
    getcontext().prec = 70
    def arctan_inv(x):
        x = Decimal(x); s = t = 1 / x; k = 1; x2 = x * x
        while True:
            t = -t / x2; term = t / (2 * k + 1); k += 1
            if term == 0 or abs(term) < Decimal(10) ** -68: break
            s += term
        return s
    p = 16 * arctan_inv(5) - 4 * arctan_inv(239)
    getcontext().prec = 60
    return +p


PI = pi_machin()
assert str(PI).startswith("3.14159265358979323846264338327950288419716939937510")


def gamma_half(n):
    """Gamma(n/2 + 1) as (rational, has_sqrt_pi)."""
    if n % 2 == 0:
        g = Fraction(1)
        for k in range(1, n // 2 + 1): g *= k
        return g, False
    g = Fraction(1); k = Fraction(n, 2)
    while k > 0: g *= k; k -= 1
    return g, True      # times sqrt(pi)


def R_closed(name, n):
    """Return (description, Decimal R) for R_surf; R^n = covol / (omega_n h^n)."""
    g, sp = gamma_half(n)
    if name == "Z":   covol_sq, h2 = Fraction(1), Fraction(1, 4)
    elif name == "D": covol_sq, h2 = Fraction(4), Fraction(1, 2)
    elif name == "A": covol_sq, h2 = Fraction(n + 1), Fraction(1, 2)
    elif name == "E": covol_sq, h2 = Fraction(1), Fraction(1, 2)
    # R^(2n) = covol^2 / h^(2n) * Gamma^2 / pi^n   (squared to keep everything rational except pi)
    a2 = covol_sq / h2 ** n * g * g
    num = Decimal(a2.numerator) / Decimal(a2.denominator)
    if sp: num = num * PI          # Gamma contains sqrt(pi): Gamma^2 contains pi
    Rn2 = num / PI ** n
    R = Rn2 ** (Decimal(1) / Decimal(2 * n))
    return a2, sp, R


rows = []
for n in range(8, 16):
    for nm in ("Z", "D", "A"):
        a2, sp, R = R_closed(nm, n)
        rows.append((n, nm, a2, sp, R))
a2, sp, R = R_closed("E", 8); rows.append((8, "E", a2, sp, R))
# E_8 identity from the first record: R^8 = 384 / pi^4
assert a2 == Fraction(384) ** 2 and not sp
ok("E_8: R_surf^16 = 384^2 / pi^8, i.e. R_surf = (384/pi^4)^(1/8)")
# D_n: R = sqrt2 * 2^(1/n) / omega_n^(1/n); A_n: R = sqrt2 (n+1)^(1/(2n)) / omega_n^(1/n); Z^n: 2/omega_n^(1/n)
for n, nm, a2, sp, R in rows:
    g, sp2 = gamma_half(n)
    om_inv2 = g * g          # (1/omega_n)^2 = Gamma^2 / pi^n (times pi if sp)
    expect = {"Z": Fraction(4) ** n, "D": Fraction(2) ** n * 4, "A": Fraction(2) ** n * (n + 1), "E": Fraction(2) ** 8}[nm] * om_inv2
    assert a2 == expect and sp == sp2
ok("closed forms: R(Z^n)^n = 2^n/omega_n, R(D_n)^n = 2^(n/2+1)/omega_n, R(A_n)^n = 2^(n/2) sqrt(n+1)/omega_n, R(E_8)^8 = 2^4/omega_8")

print("\nR_surf (exact closed forms, decimals to 12 places):")
print(" n   Z^n              D_n              A_n              E_8")
table = {}
for n in range(8, 16):
    vals = {nm: R for (m, nm, a2, sp, R) in rows if m == n}
    table[n] = vals
    e = f"{vals['E']:.12f}" if "E" in vals else ""
    print(f"{n:2d}   {vals['Z']:.12f}   {vals['D']:.12f}   {vals['A']:.12f}   {e}")
# sanity: decimals of the first record
assert f"{table[8]['E']:.12f}" == "1.187043042019"
# Comparison of the families (exact): R(D_n) < R(A_n) iff 2 < n+1 under the root-lattice formulas, and
# R(D_n)^n / R(Z^n)^n = 2^(1 - n/2) < 1 for n >= 3
for n in range(8, 16):
    assert table[n]["D"] < table[n]["A"] < table[n]["Z"]
ok("for n = 8..15: R(D_n) < R(A_n) < R(Z^n) (from the closed forms: 2 < sqrt(n+1) and 2^(n/2) sqrt(n+1) < 2^n)")


# ---------------------------------------------------------------- 4. A_n^* (permutohedron)
def check_An_star_relevant(n):
    """Exhaustive Voronoi criterion for A_n^*, scaled by m = n+1: mA_n^* = {y in Z^m : sum y = 0,
    all y_i congruent mod m}. Classes mod 2(mA_n^*): y ~ y' iff (y - y')/2 lies in mA_n^*."""
    m = n + 1
    targets = {}
    for mask in range(1, 2 ** m - 1):
        k = bin(mask).count("1")
        y = tuple(m * ((mask >> i) & 1) - k for i in range(m))
        targets[y] = m * k * (m - k)          # |y|^2
    bound = max(targets.values())
    vecs = []
    for c in range(m):
        vals = [t for t in range(-60, 61) if (t - c) % m == 0 and t * t <= bound]
        def rec(pre, left, ssum):
            if len(pre) == m:
                if ssum == 0 and any(pre): vecs.append(tuple(pre))
                return
            for t in vals:
                if t * t <= left: rec(pre + [t], left - t * t, ssum + t)
        rec([], bound, 0)
    def key(y):
        # canonical representative of y modulo 2(mA*): reduce y mod 2 coordinatewise is not enough;
        # use y mod 2m on each coordinate together with the common residue of (y_i - y_0)/... :
        # (y - y')/2 in mA*  <=>  y_i - y'_i even for all i, and (y_i - y'_i)/2 congruent mod m for all i.
        # Encode: r_i = y_i mod 2, and d_i = ((y_i - r_i)/2 - (y_0 - r_0)/2) mod m.
        r = [t % 2 for t in y]
        h = [(t - ri) // 2 for t, ri in zip(y, r)]
        return tuple(r) + tuple((hi - h[0]) % m for hi in h)
    zero = key(tuple([0] * m))
    cls = {}
    for y in vecs:
        kk = key(y)
        if kk == zero: continue
        q = sum(t * t for t in y)
        cl = cls.get(kk)
        if cl is None or q < cl[0]: cls[kk] = [q, [y]]
        elif q == cl[0]: cl[1].append(y)
    assert len(cls) == 2 ** n - 1, (n, len(cls))
    rel = set()
    for q, ys in cls.values():
        if len(ys) == 2: rel.update(ys)
    assert rel == set(targets), (n, len(rel))
    ok(f"A_{n}^*: all {2 ** n - 1} nonzero classes hit; the Voronoi-relevant vectors are exactly the {len(rel)} vectors u_S")


check_An_star_relevant(8)
check_An_star_relevant(9)

from math import comb, isqrt
def vol_perm(k):
    """(k-1)-volume of the permutohedron Pi_k as (rational a, integer r) meaning a * sqrt(r): k^(k-2) sqrt(k)."""
    return Fraction(k) ** (k - 2), k


astar = {}
for n in range(8, 16):
    m = n + 1
    # Abel's identity: sum_k C(m,k) k^(k-1) (m-k)^(m-k-1) = 2 (m-1) m^(m-2)
    assert sum(comb(m, k) * k ** (k - 1) * (m - k) ** (m - k - 1) for k in range(1, m)) == 2 * (m - 1) * m ** (m - 2)
    # Facet volumes, computed once: Vor(A_n^*) = Pi_m / m, facet for |S| = k is (Pi_k x Pi_{m-k}) / m, so
    # |F_k| = a_k * sqrt(k (m-k)) with a_k = vol(Pi_k) vol(Pi_{m-k}) / m^(m-2) (rational part).
    F = {}
    for k in range(1, m):
        (a1, r1), (a2, r2) = vol_perm(k), vol_perm(m - k)
        assert r1 * r2 == k * (m - k)
        F[k] = a1 * a2 / Fraction(m) ** (m - 2)
    # Cone identity with these facet volumes and heights h_k = sqrt(k(m-k)/m)/2:
    # vol = (1/n) sum_k C(m,k) h_k |F_k| = sum_k C(m,k) a_k k (m-k) / (2 n sqrt(m)); must equal covol = 1/sqrt(m).
    assert sum(comb(m, k) * F[k] * k * (m - k) for k in range(1, m)) == 2 * n
    # Perimeter from the same facet volumes
    per = sum(Decimal(comb(m, k)) * Decimal(F[k].numerator) / Decimal(F[k].denominator) * Decimal(k * (m - k)).sqrt()
              for k in range(1, m))
    # Second expression: sum over all 2^m - 2 subsets S, pairing S with its complement (|F_S| = |F_{S^c}|),
    # with the facet volume written as k^(k-3/2) (m-k)^(m-k-3/2) / m^(m-2).
    per2 = Decimal(0)
    for mask in range(1, 2 ** (m - 1)):          # subsets not containing the last index: one of each pair {S, S^c}
        k = bin(mask).count("1")
        per2 += 2 * Decimal(k) ** (Decimal(2 * k - 3) / 2) * Decimal(m - k) ** (Decimal(2 * (m - k) - 3) / 2)
    per2 /= Decimal(m) ** (m - 2)
    assert abs(per - per2) < Decimal(10) ** -40 * per, (n, per, per2)
    g, sp = gamma_half(n)
    om = PI ** n / (Decimal(g.numerator) / Decimal(g.denominator)) ** 2   # omega_n^2 (times 1/pi if sp)
    if sp: om = om / PI
    om_root = om ** (Decimal(1) / Decimal(2 * n))                        # omega_n^(1/n)
    R = per * Decimal(m) ** (Decimal(n - 1) / Decimal(2 * n)) / (n * om_root)
    astar[n] = R
ok("A_n^*, n = 8..15: Abel's identity; cone identity with the facet volumes = covolume 1/sqrt(n+1); perimeter equals a second (subset-sum) expression")
print("R_surf(A_n^*) (closed form of Corollary 6):", ", ".join(f"{n}: {astar[n]:.12f}" for n in astar))
for n in range(8, 16): table[n]["Astar"] = astar[n]

import json, os
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "exact_table.json")
json.dump({"_note": "Exact R_surf (closed forms in the paper, Corollaries 5 and 6); decimals printed by verify/verify_exact_table.py.",
           "closed_forms": {"Z^n": "2 / omega_n^(1/n)", "D_n": "sqrt2 * 2^(1/n) / omega_n^(1/n)",
                            "A_n": "sqrt2 * (n+1)^(1/(2n)) / omega_n^(1/n)", "E_8": "(384/pi^4)^(1/8)", "Astar": "(n+1)^((n-1)/(2n)) * sum_k C(n+1,k) k^(k-3/2) (n+1-k)^(n-k-1/2) / ((n+1)^(n-1) * n * omega_n^(1/n))"},
           "values": {str(n): {k: f"{v:.12f}" for k, v in table[n].items()} for n in table}},
          open(path, "w"), indent=1)
print(f"\nALL EXACT CHECKS PASSED in {time.time() - t0:.1f} s")
