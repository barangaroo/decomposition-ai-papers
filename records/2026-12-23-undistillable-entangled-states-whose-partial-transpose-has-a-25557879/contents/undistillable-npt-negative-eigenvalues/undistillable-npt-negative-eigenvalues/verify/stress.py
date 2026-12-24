#!/usr/bin/env python3
"""Stress tests: a third recomputation, boundary cases, mutations and the -O refusal.

1. Independent recomputation: dense Kronecker products of 9 x 9 rational matrices, a
   global partial transpose and Sylvester inertia by exact symmetric elimination
   (1 x 1 and 2 x 2 pivots).  This is a third method, compared with verify/check.py
   (eigenvalue formulas) and verify/spectrum.py (characteristic polynomials).
2. Boundary cases: n = 1 (rho_1 = tau, equality in the comparison bound), k = n, the
   PPT boundary state pi, the range of d where the corner bound is trivial.
3. Mutations: each corruption must be rejected by the real checking functions.
4. python -O must be refused by every verifier.
"""
import subprocess
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import check
import spectrum

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
MUTATIONS = 0
PAIRS = tuple(product(range(3), repeat=2))


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


# ---------- 1. dense Kronecker products and Sylvester inertia ----------

def dense_one(c_eye, c_swap):
    return [[Q(c_eye * (x == y) + c_swap * (x == (y[1], y[0]))) for y in PAIRS] for x in PAIRS]


TAU = dense_one(Q(1579, 12582), Q(-543, 12582))
PI = dense_one(Q(3, 24), Q(-1, 24))
WHITE = dense_one(Q(1, 9), Q(0))


def kron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def add(a, b, s=Q(1), t=Q(1)):
    return [[s * x + t * y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def kron_all(mats):
    out = [[Q(1)]]
    for m in mats:
        out = kron(out, m)
    return out


def global_pt(m, n):
    """Index of C^(9^n) in Kronecker order is (a1 b1 a2 b2 ...); transpose all b's."""
    dim = 9 ** n

    def split(i):
        digits = []
        for _ in range(2 * n):
            digits.append(i % 3)
            i //= 3
        return digits[::-1]                       # a1 b1 a2 b2 ...

    def join(digits):
        v = 0
        for x in digits:
            v = 3 * v + x
        return v
    out = [[Q(0)] * dim for _ in range(dim)]
    for i in range(dim):
        di = split(i)
        for j in range(dim):
            if m[i][j]:
                dj = split(j)
                ri, rj = di[:], dj[:]
                for t in range(n):
                    ri[2 * t + 1], rj[2 * t + 1] = dj[2 * t + 1], di[2 * t + 1]
                out[join(ri)][join(rj)] = m[i][j]
    return out


def inertia(m):
    """(positive, zero, negative) by exact congruence; m is a symmetric list of Fractions."""
    a = [row[:] for row in m]
    assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(len(a)))
    pos = zero = neg = 0
    while a:
        n = len(a)
        piv = next((i for i in range(n) if a[i][i] != 0), None)
        if piv is not None:
            p = a[piv][piv]
            pos, neg = (pos + 1, neg) if p > 0 else (pos, neg + 1)
            rest = [i for i in range(n) if i != piv]
            a = [[a[i][j] - a[i][piv] * a[piv][j] / p for j in rest] for i in rest]
            continue
        off = next(((i, j) for i in range(n) for j in range(i + 1, n) if a[i][j] != 0), None)
        if off is None:
            zero += n
            break
        i0, j0 = off                              # block [[0, c], [c, 0]]: one + and one -
        c = a[i0][j0]
        pos += 1
        neg += 1
        rest = [i for i in range(n) if i not in (i0, j0)]
        # Schur complement: A_rr - A_r2 [[0,c],[c,0]]^{-1} A_2r, inverse = [[0,1/c],[1/c,0]]
        a = [[a[i][j] - (a[i][i0] * a[j0][j] + a[i][j0] * a[i0][j]) / c for j in rest] for i in rest]
    return pos, zero, neg


def rho_dense(n):
    b = check.B
    total = None
    for s in product((0, 1), repeat=n):
        if any(s):
            w = (1 - b) ** sum(s) * b ** (n - sum(s)) / (1 - b ** n)
            term = kron_all([TAU if u else WHITE for u in s])
            total = [[w * x for x in r] for r in term] if total is None else add(total, term, Q(1), w)
    return total


def independent_recomputation():
    for n in (1, 2):
        rho = rho_dense(n)
        assert inertia(rho) == (9 ** n, 0, 0)
        assert inertia(global_pt(rho, n)) == (8 ** n, 0, 9 ** n - 8 ** n) == (8 ** n, 0, check.theorem2_formula(n))
        for k in range(1, n + 1):
            sig = add(rho, kron_all([TAU] * k + [PI] * (n - k)), Q(1, 2), Q(1, 2))
            neg = inertia(global_pt(sig, n))[2]
            assert neg == check.theorem3(n, k)[0]
    # corner compressions d = 4..9 for n = 2, compared with spectrum.py.
    # Kronecker order is a1 b1 a2 b2; Alice's local index is 3 a1 + a2, Bob's 3 b1 + b2.
    rho = rho_dense(2)

    def local(i):
        a1, b1, a2, b2 = i // 27, (i // 9) % 3, (i // 3) % 3, i % 3
        return 3 * a1 + a2, 3 * b1 + b2
    out = []
    for d in range(4, 10):
        keep = [i for i in range(81) if max(local(i)) < d]
        tr = sum(rho[i][i] for i in keep)
        # partial transpose inside the compressed space
        pos = {i: t for t, i in enumerate(keep)}
        pt = [[Q(0)] * len(keep) for _ in keep]
        for i in keep:
            for j in keep:
                v = rho[i][j]
                if v:
                    (ai, bi), (aj, bj) = local(i), local(j)
                    # swap Bob indices: (ai, bj), (aj, bi)
                    ii = next(x for x in keep if local(x) == (ai, bj))
                    jj = next(x for x in keep if local(x) == (aj, bi))
                    pt[pos[ii]][pos[jj]] = v / tr
        out.append(inertia(pt)[2])
    assert out == [1, 1, 4, 5, 8, 17]
    return out


# ---------- 2. boundary cases ----------

def boundary_cases():
    rho1 = rho_dense(1)
    assert rho1 == TAU                                    # rho_1 is tau itself
    assert check.theorem2_formula(1) == 1 == (3 - 2) ** 2  # equality in Proposition 5 at n = 1
    assert inertia(global_pt(PI, 1)) == (8, 1, 0)         # pi is PPT, on the boundary
    assert inertia(global_pt(TAU, 1)) == (8, 0, 1)
    for n in range(1, 9):
        count, _ = check.theorem3(n, n)                   # k = n: second branch tau^(x)n
        assert count >= 1
    for d in range(10, 28):                               # n = 3: bound positive iff d >= 23
        assert (d * d - 8 ** 3 > 0) == (d >= 23)
    # corner d = 3^n is the full state
    assert check.proposition4(27) == (3, 9 ** 3 - 8 ** 3)


# ---------- 3. mutations ----------

def with_patch(module, name, value, thunk):
    old = getattr(module, name)
    setattr(module, name, value)
    try:
        thunk()
    finally:
        setattr(module, name, old)


def mutations():
    must_fail("mixing weight 26/724", lambda: check.lemma1(3, check.T0, b_claim=Q(26, 724)))
    must_fail("seed coefficient 544 with the old weight", lambda: check.lemma1(3, Q(544, 1579), b_claim=check.B))
    must_fail("eta enlarged", lambda: with_patch(check, "ETA", Q(26, 6291), lambda: check.theorem3(3, 2)))
    must_fail("PPT seed t = 1/3", lambda: check.params(3, Q(1, 3)))
    must_fail("claimed count off by one", lambda: _claim_count(2, 9 ** 2 - 8 ** 2 + 1))
    must_fail("perturbed entry of rho_2^Gamma", _perturbed_entry)
    must_fail("pi in place of tau in sigma", _sigma_with_pi)
    must_fail("non-symmetric input", lambda: spectrum.integer_eigenvalues([[1, 2], [0, 1]]))
    must_fail("irrational eigenvalue", lambda: spectrum.integer_eigenvalues([[1, 1], [1, 0]]))
    must_fail("overstated corner bound d^2 - 7^n", lambda: _corner_bound(26, 7 ** 3))


def _claim_count(n, claimed):
    basis, rho = spectrum.tensor_mixture(n, spectrum.rho_terms(n))
    spec = spectrum.spectrum(basis, spectrum.partial_transpose(rho))
    assert sum(m for l, m in spec.items() if l < 0) == claimed


def _perturbed_entry():
    basis, rho = spectrum.tensor_mixture(2, spectrum.rho_terms(2))
    pt = spectrum.partial_transpose(rho)
    x, y = basis[0], basis[40]
    pt[x, y] = pt.get((x, y), Q(0)) + Q(1, 10 ** 6)
    pt[y, x] = pt[x, y]
    n = 2
    neg = -check.B ** n / (9 ** n * (1 - check.B ** n))
    pos = (Q(1, 8 ** n) - check.B ** n / 9 ** n) / (1 - check.B ** n)
    assert spectrum.spectrum(basis, pt) == {neg: 17, pos: 64}


def _sigma_with_pi():
    n, k = 2, 1
    terms = [(c / 2, kinds) for c, kinds in spectrum.rho_terms(n)] + [(Q(1, 2), ["pi"] * n)]
    basis, sig = spectrum.tensor_mixture(n, terms)
    _, _, norm = spectrum.negatives(spectrum.spectrum(basis, spectrum.partial_transpose(sig)))
    assert norm >= (1 + (1 + 2 * check.ETA) ** k) / 2


def _corner_bound(d, subtract):
    basis, rho = spectrum.tensor_mixture(3, spectrum.rho_terms(3))
    comp = spectrum.compress(3, rho, d)
    local = [x for x in basis if all(sum(p[s] * 3 ** (2 - t) for t, p in enumerate(x)) < d for s in (0, 1))]
    count = spectrum.negative_count(local, spectrum.partial_transpose(comp))
    assert count == 180
    assert count >= d * d - subtract


# ---------- 4. -O refusal ----------

def optimized_python_refused():
    for f in ("check.py", "spectrum.py", "stress.py"):
        r = subprocess.run([sys.executable, "-O", str(HERE / f)], capture_output=True, text=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, f


if __name__ == "__main__":
    corner = independent_recomputation()
    boundary_cases()
    mutations()
    optimized_python_refused()
    assert MUTATIONS >= 10
    print("Third recomputation (Sylvester inertia) agrees for n = 1, 2.")
    print(f"Corners d = 4..9 by Sylvester inertia: {', '.join(map(str, corner))}.")
    print(f"Boundary cases hold; rejected {MUTATIONS} mutations; python -O refused.")
