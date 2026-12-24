"""Stress tests for the exact computations of the paper.

The ten verifiers in this folder confirm the computational steps used in the proofs.
This file tries to break them:

  1. independent recomputations, written from scratch with a different representation
     or algorithm (exponent vectors instead of index multisets, Terracini spans of random
     points, evaluation of quadrics on random points, an exterior flattening implemented
     directly from its definition);
  2. boundary and excluded cases (the Alexander-Hirschowitz exception for seven cubes
     in five variables, one point fewer or one more than needed, a finite difference of
     too low an order);
  3. mutations: each real verifier is copied to a scratch folder, one input or one
     claimed value is corrupted, and the corrupted verifier must exit with an error;
  4. every verifier must refuse to run under python -O.

Standard library only. Ranks modulo the prime p = 1000003 are lower bounds for ranks over
the rationals; where an upper bound is asserted modulo p it is a consistency check
(labelled so below), the upper bound itself being a theorem of the paper.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import os
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 1000003
RNG = random.Random(20261224)
MUTATIONS = 0
VERIFIERS = ["tools_interpolation_checks.py", "lowrank_checks.py", "rank8_jordan_balance.py",
             "rank8_tangent_cone_rank.py", "rank8_grassmann_quadrics.py", "regular_controls.py",
             "singular_checks.py", "nonstable_laza_table.py", "nonstable_beta.py", "nonstable_gamma.py"]


# ---------------------------------------------------------------- exact helpers
def rank_mod(rows, p=P):
    m = [[x % p for x in r] for r in rows if any(x % p for x in r)]
    rk, ncols = 0, (len(m[0]) if m else 0)
    for col in range(ncols):
        piv = next((i for i in range(rk, len(m)) if m[i][col]), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][col], p - 2, p)
        m[rk] = [x * inv % p for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][col]:
                f = m[i][col]
                m[i] = [(a - f * b) % p for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def rank_q(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    rk, ncols = 0, (len(m[0]) if m else 0)
    for col in range(ncols):
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][col] != 0:
                f = m[i][col] / m[rk][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


def exponents(n, d):
    """Exponent vectors of the degree-d monomials in n variables."""
    out = []
    for c in itertools.combinations(range(n + d - 1), n - 1):
        e, prev = [], -1
        for x in c + (n + d - 1,):
            e.append(x - prev - 1)
            prev = x
        out.append(tuple(e))
    return out


def poly_power_coeffs(lin, d, mons):
    """Coefficients of (sum lin_i x_i)^d on the exponent list mons (multinomial expansion)."""
    out = []
    for e in mons:
        c = 1
        rest = d
        for k in e:
            c *= comb(rest, k)
            rest -= k
        for a, k in zip(lin, e):
            c *= a ** k
        out.append(c)
    return out


def must_fail(label, ok):
    """ok is False when the corruption was rejected."""
    global MUTATIONS
    assert not ok, f"mutation accepted: {label}"
    MUTATIONS += 1
    print(f"mutation rejected: {label}")


# ---------------------------------------------------------------- 1. independent recomputations
def laza_weights():
    """Weight-zero cubic monomials of Laza's six one-parameter subgroups, from exponent vectors."""
    sys.path.insert(0, str(HERE))
    import nonstable_laza_table as L
    mons = exponents(6, 3)
    for name, (w, fam) in L.TABLE.items():
        mine = {e for e in mons if sum(wi * ei for wi, ei in zip(w, e)) == 0}
        theirs = set()
        for m in fam:
            e = [0] * 6
            for i in m:
                e[i] += 1
            theirs.add(tuple(e))
        assert mine == theirs, name
    counts = [len({e for e in mons if sum(a * b for a, b in zip(w, e)) == 0}) for w, _ in L.TABLE.values()]
    assert counts == [20, 20, 10, 15, 15, 13], counts
    print("independent: Laza weight-zero families recomputed from exponent vectors, sizes", counts)


def terracini(n, k, p=P):
    """Rank of the span of the tangent spaces l_i^2 V at k random points of nu_3(P^{n-1})."""
    mons = exponents(n, 3)
    idx = {e: j for j, e in enumerate(mons)}
    rows = []
    for _ in range(k):
        l = [RNG.randrange(1, p) for _ in range(n)]
        sq = {}
        for e in exponents(n, 2):
            sq[e] = poly_power_coeffs(l, 2, [e])[0]
        for j in range(n):
            row = [0] * len(mons)
            for e, c in sq.items():
                f = list(e)
                f[j] += 1
                row[idx[tuple(f)]] = (row[idx[tuple(f)]] + c) % p
            rows.append(row)
    return rank_mod(rows, p)


def secant_dimensions():
    """Alexander-Hirschowitz facts used in the paper, by Terracini's lemma at random points."""
    r9, r10 = terracini(6, 9), terracini(6, 10)
    assert r9 == 54 and r10 == 56, (r9, r10)
    r7, r8 = terracini(5, 7), terracini(5, 8)
    assert r7 == 34 and r8 == 35, (r7, r8)       # sigma_7(nu_3(P^4)) is a hypersurface (the exception)
    r5 = terracini(4, 5)
    assert r5 == 20, r5                           # five cubes fill quaternary cubics
    print("independent: Terracini ranks sigma_9, sigma_10 in six variables = 54, 56;"
          " sigma_7, sigma_8 in five variables = 34, 35; sigma_5 in four variables = 20")


def pluecker_quadrics():
    """Quadrics on Lambda^2 C^5 vanishing on decomposable bivectors: dimension 5."""
    pairs = list(itertools.combinations(range(5), 2))
    quad = list(itertools.combinations_with_replacement(range(10), 2))
    rows = []
    for _ in range(80):
        a = [RNG.randrange(P) for _ in range(5)]
        b = [RNG.randrange(P) for _ in range(5)]
        x = [(a[i] * b[j] - a[j] * b[i]) % P for i, j in pairs]
        rows.append([x[s] * x[t] % P for s, t in quad])
    r = rank_mod(rows)
    assert len(quad) - r == 5, r
    print("independent: quadrics through the Grassmannian G(2,5) in its Pluecker space: dimension", len(quad) - r)


def veronese_quadrics():
    """Quadrics through the Veronese surface in P^5 (rank-one symmetric 3x3 matrices): dimension 6."""
    coords = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    quad = list(itertools.combinations_with_replacement(range(6), 2))
    rows = []
    for _ in range(60):
        v = [RNG.randrange(P) for _ in range(3)]
        x = [v[i] * v[j] % P for i, j in coords]
        rows.append([x[s] * x[t] % P for s, t in quad])
    r = rank_mod(rows)
    assert len(quad) - r == 6, r
    print("independent: quadrics through the Veronese surface: dimension", len(quad) - r)


def sym_coords():
    return [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def adj3(X):
    a, b, c = X[0]
    d, e, f = X[1]
    g, h, i = X[2]
    return [[e * i - f * h, c * h - b * i, b * f - c * e],
            [f * g - d * i, a * i - c * g, c * d - a * f],
            [d * h - e * g, b * g - a * h, a * e - b * d]]


def cofactor_polar_rank(A):
    """Rank of the quadratic form X -> tr(adj(X) A) on symmetric 3x3 matrices, by polarization."""
    co = sym_coords()

    def mat(vec):
        X = [[Fraction(0)] * 3 for _ in range(3)]
        for (i, j), t in zip(co, vec):
            X[i][j] = X[j][i] = Fraction(t)
        return X

    def q(vec):
        Ad = adj3(mat(vec))
        return sum(Ad[i][j] * A[j][i] for i in range(3) for j in range(3))

    E = [[1 if k == s else 0 for k in range(6)] for s in range(6)]
    G = [[(q([x + y for x, y in zip(E[s], E[t])]) - q(E[s]) - q(E[t])) / 2 for t in range(6)] for s in range(6)]
    return rank_q(G)


def cofactor_polars():
    ranks = [cofactor_polar_rank(A) for A in ([[1, 0, 0], [0, 0, 0], [0, 0, 0]],
                                             [[1, 0, 0], [0, 1, 0], [0, 0, 0]],
                                             [[1, 0, 0], [0, 1, 0], [0, 0, 1]])]
    assert ranks == [3, 4, 6], ranks
    # a random symmetric A of rank 2 again gives rank 4: rank 5 does not occur
    v, w = [2, -1, 3], [1, 4, -2]
    A2 = [[v[i] * v[j] + w[i] * w[j] for j in range(3)] for i in range(3)]
    assert cofactor_polar_rank(A2) == 4
    print("independent: cofactor polars of ranks 1, 2, 3 are quadrics of ranks", ranks, "(by polarization)")


def perazzo_relation():
    """Five binary cubes u, v, u+v, u+2v, u-v: one relation, all coefficients nonzero."""
    mons = exponents(2, 3)
    forms = [(1, 0), (0, 1), (1, 1), (1, 2), (1, -1)]
    M = [poly_power_coeffs(f, 3, mons) for f in forms]
    assert rank_q(M) == 4
    c = [-3, 6, 3, -1, 1]
    assert all(sum(ci * M[i][j] for i, ci in enumerate(c)) == 0 for j in range(4))
    assert all(ci != 0 for ci in c)
    print("independent: the binary cubes satisfy exactly one relation, proportional to", c)


def finite_difference():
    """sum (-1)^i C(7,i) l(i)^3 = 0 for l(i) = (1, i, i^2); the sixth difference does not vanish."""
    mons = exponents(3, 3)
    for order, zero in ((7, True), (6, False)):
        tot = [0] * len(mons)
        for i in range(order + 1):
            v = poly_power_coeffs((1, i, i * i), 3, mons)
            tot = [a + (-1) ** i * comb(order, i) * b for a, b in zip(tot, v)]
        assert all(x == 0 for x in tot) == zero, order
    print("independent: seventh finite difference of cubes on a conic vanishes, sixth does not")


def exterior_flattening(T, n, u, p=P):
    """K_{T,u}: V* (x) L2(Q) -> V (x) L3(Q), Q = V/<u>, K_{x(x)y(x)z}(phi (x) w) = phi(x) y (x) pi(z) ^ w.
    T is a dict (a,b,c) -> value for a symmetric tensor in V(x)V(x)V, dim V = n; u has u[n-1] = 1,
    and Q is identified with the first n-1 coordinates via pi(e_c) = e_c (c < n-1), pi(e_{n-1}) = -u[:n-1]."""
    m = n - 1
    pi = [[1 if c == k else 0 for k in range(m)] for c in range(m)] + [[(-x) % p for x in u[:m]]]
    l2 = list(itertools.combinations(range(m), 2))
    l3 = list(itertools.combinations(range(m), 3))
    i3 = {s: j for j, s in enumerate(l3)}

    def wedge_vec_l2(vec, pair):
        out = {}
        for k, coef in enumerate(vec):
            if not coef or k in pair:
                continue
            s = tuple(sorted((k,) + pair))
            perm = [k] + list(pair)
            sign = 1
            for x in range(3):
                for y in range(x + 1, 3):
                    if perm[x] > perm[y]:
                        sign = -sign
            out[s] = (out.get(s, 0) + sign * coef) % p
        return out

    rows = []
    for a in range(n):          # phi = e_a^*
        for w in l2:
            col = [0] * (n * len(l3))
            for (x, y, z), t in T.items():
                if x != a or not t:
                    continue
                for s, cf in wedge_vec_l2(pi[z], w).items():
                    j = y * len(l3) + i3[s]
                    col[j] = (col[j] + t * cf) % p
            rows.append(col)
    return rows


def sym_tensor_of_cubic(coeffs, n):
    """Symmetric tensor of sum c_m x^m (exponent dict) with T(x,x,x) = F(x)."""
    T = {}
    for e, c in coeffs.items():
        idx = [i for i, k in enumerate(e) for _ in range(k)]
        perms = set(itertools.permutations(idx))
        for pm in perms:
            T[pm] = (T.get(pm, 0) + Fraction(c, len(perms)))
    return T


def cube_tensor(l):
    n = len(l)
    return {(a, b, c): l[a] * l[b] * l[c] for a in range(n) for b in range(n) for c in range(n)}


def add_t(*Ts):
    out = {}
    for T in Ts:
        for k, v in T.items():
            out[k] = out.get(k, 0) + v
    return out


def to_mod(T, p=P):
    out = {}
    for k, v in T.items():
        v = Fraction(v)
        out[k] = v.numerator * pow(v.denominator, p - 2, p) % p
    return out


def projected_flattening():
    """The projected exterior flattening of the ninth-secant section, implemented from its definition."""
    n = 6
    u = [RNG.randrange(P) for _ in range(5)] + [1]
    gen = {e: RNG.randrange(-9, 10) for e in exponents(n, 3)}
    Tg = to_mod(sym_tensor_of_cubic(gen, n))
    rg = rank_mod(exterior_flattening(Tg, n, u))
    assert rg == 55, rg
    # adding a multiple of u^3 does not change the flattening
    Tu = to_mod(add_t(sym_tensor_of_cubic(gen, n), {k: 7 * v for k, v in cube_tensor(u).items()}))
    assert exterior_flattening(Tu, n, u) == exterior_flattening(Tg, n, u)
    # a single cube has rank <= 6; nine cubes give rank <= 54 (consistency check modulo p)
    one = to_mod(cube_tensor([RNG.randrange(P) for _ in range(n)]))
    assert rank_mod(exterior_flattening(one, n, u)) <= 6
    nine = to_mod(add_t(*[cube_tensor([RNG.randrange(P) for _ in range(n)]) for _ in range(9)]))
    r9 = rank_mod(exterior_flattening(nine, n, u))
    assert r9 <= 54, r9
    # the universal subspace iota_u(Q_u) lies in the kernel for a symmetric tensor
    print(f"independent: projected flattening, generic cubic rank {rg}, nine cubes rank {r9} (<= 54),"
          " one cube <= 6, invariant under adding u^3")
    return rg, r9


def quinary_flattening():
    """Five variables: the unprojected exterior map of a generic cubic has rank 45, seven cubes <= 42."""
    n = 5
    # use the same routine with a sixth dummy coordinate along u = e_5: then Q = V and pi is the identity
    def lift(T):
        return {k: v for k, v in T.items()}
    gen = {e + (0,): RNG.randrange(-9, 10) for e in exponents(n, 3)}
    Tg = to_mod(sym_tensor_of_cubic(gen, 6))
    u = [0, 0, 0, 0, 0, 1]
    rows = exterior_flattening(lift(Tg), 6, u)
    rg = rank_mod(rows)
    assert rg == 45, rg
    seven = to_mod(add_t(*[cube_tensor([RNG.randrange(P) for _ in range(n)] + [0]) for _ in range(7)]))
    r7 = rank_mod(exterior_flattening(seven, 6, u))
    assert r7 <= 42, r7
    print(f"independent: quinary exterior map, generic cubic rank {rg}, seven cubes rank {r7} (<= 42)")


# ---------------------------------------------------------------- 2. boundary cases
def boundary_cases():
    assert terracini(6, 8) == 48                 # eight cubes: no fill-up, expected dimension 48
    assert terracini(5, 6) == 30
    assert terracini(3, 4) == 10                 # four cubes fill ternary cubics
    assert terracini(3, 3) == 9
    print("boundary: one cube fewer gives the expected dimensions 48, 30, 9; four ternary cubes fill (10)")


# ---------------------------------------------------------------- 3. mutations of the real verifiers
MUTANTS = [
    ("nonstable_gamma.py", "assert kappa == 2 ** 63, kappa", "assert kappa == 2 ** 62, kappa",
     "gamma family: constant kappa = 2^62 instead of 2^63"),
    ("nonstable_laza_table.py", '"S3": ((2, 1, 0, 0, -1, -2), BETA)', '"S3": ((2, 1, 0, -1, 0, -2), BETA)',
     "Laza table: two entries of the third weight vector swapped"),
    ("lowrank_checks.py", "c = [Fraction(-3), Fraction(6), Fraction(3), Fraction(-1), Fraction(1)]",
     "c = [Fraction(-3), Fraction(6), Fraction(3), Fraction(-1), Fraction(2)]",
     "five-term relation: last coefficient 2 instead of 1"),
    ("rank8_tangent_cone_rank.py", "(3, 3, 4): 1, (1, 4, 4): 1})", "(3, 3, 4): 1, (1, 4, 4): 0})",
     "tangent-cone cubic H0: one monomial dropped"),
    ("rank8_grassmann_quadrics.py", "assert rank(pluecker) == 5", "assert rank(pluecker) == 6",
     "Pluecker quadrics: dimension 6 claimed"),
    ("singular_checks.py", "assert r1 == 3, r1", "assert r1 == 4, r1",
     "exterior rank of a single product: 4 claimed"),
    ("tools_interpolation_checks.py", "assert r7 == 34, r7", "assert r7 == 35, r7",
     "seven quinary tangent spaces claimed to fill (the Alexander-Hirschowitz exception)"),
    ("rank8_jordan_balance.py", "assert count == 68, count", "assert count == 67, count",
     "Jordan configurations: one dropped from the count"),
    ("rank8_jordan_balance.py", "OFFSETS = (0, 11, 23)", "OFFSETS = (0, 0, 23)",
     "Jordan deformation: a repeated root (the deformed operator is then not semisimple)"),
    ("regular_controls.py", "check(det(B) == 16,", "check(det(B) == 15,",
     "regular polar: determinant 15 claimed"),
    ("nonstable_beta.py", '((0, 0, 1, 0), "d=0, c=1")]', '((1, 2, 3, 5), "d=0, c=1")]',
     "beta family: the control point F(1,2,3,5) put among the zeros of P"),
]


def run_mutants():
    for script, old, new, label in MUTANTS:
        with tempfile.TemporaryDirectory() as tmp:
            for f in HERE.glob("*.py"):
                shutil.copy(f, tmp)
            path = os.path.join(tmp, script)
            src = open(path, encoding="utf-8").read()
            assert src.count(old) == 1, (script, old)
            open(path, "w", encoding="utf-8").write(src.replace(old, new))
            r = subprocess.run([sys.executable, "-B", script], cwd=tmp, capture_output=True, text=True, timeout=600)
            out = r.stdout + r.stderr
            # rejected means: nonzero exit caused by a failed assertion (not a crash of another kind)
            assert r.returncode == 0 or "ASSERTION FAILED" in out or "AssertionError" in out, (script, out[-300:])
            must_fail(label, r.returncode == 0)
    # mutations of the independent checks above
    must_fail("Terracini: eight points claimed to give 54 in six variables", terracini(6, 8) == 54)
    c = [-3, 6, 3, -1, 2]
    mons = exponents(2, 3)
    M = [poly_power_coeffs(f, 3, mons) for f in [(1, 0), (0, 1), (1, 1), (1, 2), (1, -1)]]
    must_fail("perturbed five-term relation", all(sum(ci * M[i][j] for i, ci in enumerate(c)) == 0 for j in range(4)))


# ---------------------------------------------------------------- 4. python -O refused
def optimized_refused():
    for script in VERIFIERS + ["nonstable_lib.py"]:
        r = subprocess.run([sys.executable, "-O", "-B", script], cwd=HERE, capture_output=True, text=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, script
    print("python -O refused by all", len(VERIFIERS) + 1, "verifier files")


if __name__ == "__main__":
    laza_weights()
    secant_dimensions()
    pluecker_quadrics()
    veronese_quadrics()
    cofactor_polars()
    perazzo_relation()
    finite_difference()
    projected_flattening()
    quinary_flattening()
    boundary_cases()
    run_mutants()
    optimized_refused()
    assert MUTATIONS == 13, MUTATIONS
    print(f"stress: all assertions held; independent recomputations agree; {MUTATIONS} mutations rejected.")
