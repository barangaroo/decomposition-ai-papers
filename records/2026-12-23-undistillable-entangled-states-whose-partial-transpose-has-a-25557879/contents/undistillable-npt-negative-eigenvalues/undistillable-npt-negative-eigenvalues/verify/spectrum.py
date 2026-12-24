#!/usr/bin/env python3
"""Independent exact spectra of the states in Theorems 2 and 3 and Proposition 4.

Method (different from verify/check.py, which evaluates the eigenvalue formulas of the
proofs): every state is built entry by entry from its definition as a mixture of tensor
products of the one-copy matrices tau, pi and I/9.  The partial transpose is taken on
Bob's whole n-qutrit system by exchanging indices.  The matrix is split into the
connected components of its nonzero pattern.  Each component is scaled to an integer
symmetric matrix, its characteristic polynomial is computed by Berkowitz's division-free
algorithm, and its eigenvalues are located exactly: the polynomial of a real symmetric
matrix has only real roots, so Descartes' rule of signs applied to p(x + c) counts the
eigenvalues larger than c exactly, and bisection over the integers finds every eigenvalue.
An eigenvalue that is not an integer after scaling would make an assertion fail.  The
spectra are checked against the trace and the trace of the square.

Scope: the qutrit seed tau for n <= 3 (local dimension up to 27, matrices up to 729 x 729)
and all k <= n; the Werner seeds of Faisal's Table I and Theorem 2(b) with d0 = 4 (n = 2)
and d0 = 5, 7, 8 (n = 1); the corner compressions d = 4..9 (n = 2) and d = 26 (n = 3).  Only rational arithmetic and
Python integers are used.  It does not check the undistillability input.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

QUTRIT_PAIRS = tuple(product(range(3), repeat=2))
B = Q(25, 724)


def one_copy(kind):
    """One-copy matrices on C^3 (x) C^3 as dicts {(x, y): value} built from SWAP and I."""
    out = {}
    for x, y in product(QUTRIT_PAIRS, repeat=2):
        eye, swap = int(x == y), int(x == (y[1], y[0]))
        if kind == "tau":
            v = Q(1579 * eye - 543 * swap, 12582)
        elif kind == "pi":
            v = Q(3 * eye - swap, 24)
        elif kind == "white":
            v = Q(eye, 9)
        else:
            raise ValueError(kind)
        if v:
            out[x, y] = v
    return out


ONE = {k: one_copy(k) for k in ("tau", "pi", "white")}


def seed_one_copy(d0, a, c):
    """Werner seed (a I - c F)/(a d0^2 - c d0), pi_d0 and I/d0^2, and the weight b solving
    pi_d0 = (1-b) seed + b I/d0^2 (found from the SWAP coefficient, then checked)."""
    pairs = tuple(product(range(d0), repeat=2))
    seed_f = Q(-c, a * d0 * d0 - c * d0)
    pi_f = Q(-1, d0 * (d0 * d0 - 1))
    b = 1 - pi_f / seed_f
    one = {"tau": {}, "pi": {}, "white": {}}
    for x, y in product(pairs, repeat=2):
        eye, swap = int(x == y), int(x == (y[1], y[0]))
        vals = {"tau": Q(a * eye - c * swap, a * d0 * d0 - c * d0),
                "pi": Q(d0 * eye - swap, d0 * (d0 * d0 - 1)),
                "white": Q(eye, d0 * d0)}
        assert vals["pi"] == (1 - b) * vals["tau"] + b * vals["white"]
        for k, v in vals.items():
            if v:
                one[k][x, y] = v
    return pairs, one, b


def tensor_mixture(n, terms, pairs=QUTRIT_PAIRS, one=None):
    """sum_j c_j (x)_t one[kinds_j[t]] as a sparse matrix on (C^d0 (x) C^d0)^(x)n.

    Index of a basis vector: tuple of n pairs (a_t, b_t), Alice holds the a_t."""
    one = ONE if one is None else one
    basis = list(product(pairs, repeat=n))
    mat = {}
    for x in basis:
        for y in basis:
            total = Q(0)
            for c, kinds in terms:
                v = c
                for t in range(n):
                    e = one[kinds[t]].get((x[t], y[t]))
                    if e is None:
                        v = 0
                        break
                    v *= e
                total += v
            if total:
                mat[x, y] = total
    return basis, mat


def rho_terms(n, b=B):
    """rho_n = sum over nonempty S of (1-b)^|S| b^(n-|S|) tau_S (x) (I/d0^2)_rest, over (1-b^n)."""
    terms = []
    for s in product((0, 1), repeat=n):
        if any(s):
            c = (1 - b) ** sum(s) * b ** (n - sum(s)) / (1 - b ** n)
            terms.append((c, ["tau" if u else "white" for u in s]))
    return terms


def sigma_terms(n, k):
    return [(c / 2, kinds) for c, kinds in rho_terms(n)] + [(Q(1, 2), ["tau"] * k + ["pi"] * (n - k))]


def partial_transpose(mat):
    """Transpose on Bob's systems: (A,B),(A',B') -> (A,B'),(A',B)."""
    out = {}
    for (x, y), v in mat.items():
        xs = tuple((a, d) for (a, _), (_, d) in zip(x, y))
        ys = tuple((c, b) for (_, b), (c, _) in zip(x, y))
        out[xs, ys] = v
    return out


def compress(n, mat, d):
    """Compress to span of the first d basis vectors of each party's C^(3^n), renormalize."""
    def local(idx):
        return sum(a * 3 ** (n - 1 - t) for t, a in enumerate(idx))
    keep = {}
    for (x, y), v in mat.items():
        ax, bx = tuple(p[0] for p in x), tuple(p[1] for p in x)
        ay, by = tuple(p[0] for p in y), tuple(p[1] for p in y)
        if max(local(ax), local(bx), local(ay), local(by)) < d:
            keep[x, y] = v
    tr = sum(v for (x, y), v in keep.items() if x == y)
    assert tr > 0
    return {key: v / tr for key, v in keep.items()}


def components(mat):
    nbr = {}
    for (x, y) in mat:
        nbr.setdefault(x, set()).add(y)
        nbr.setdefault(y, set()).add(x)
    seen, comps = set(), []
    for v in nbr:
        if v in seen:
            continue
        stack, comp = [v], []
        seen.add(v)
        while stack:
            u = stack.pop()
            comp.append(u)
            for w in nbr[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        comps.append(sorted(comp))
    return comps


def charpoly(m):
    """Berkowitz: coefficients of det(xI - m), highest degree first, integer matrix input."""
    n = len(m)
    vect = [1]
    for k in range(n - 1, -1, -1):
        size = n - k
        row = m[k][k + 1:]
        col = [m[i][k] for i in range(k + 1, n)]
        t = [1, -m[k][k]]
        v = col[:]
        for _ in range(size - 1):
            t.append(-sum(r * x for r, x in zip(row, v)))
            v = [sum(m[k + 1 + i][k + 1 + j] * v[j] for j in range(size - 1)) for i in range(size - 1)]
        vect = [sum(t[i - j] * vect[j] for j in range(len(vect)) if 0 <= i - j <= size) for i in range(size + 1)]
    assert vect[0] == 1
    return vect


def shift(p, c):
    """Coefficients (highest first) of p(x + c), by repeated synthetic division."""
    q = list(p)
    n = len(q) - 1
    for i in range(n):
        for j in range(1, n - i + 1):
            q[j] += c * q[j - 1]
    return q


def sign_changes(p):
    s = [x for x in p if x]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def zero_multiplicity(p):
    m = 0
    for x in reversed(p):
        if x:
            break
        m += 1
    return m


def integer_eigenvalues(m):
    """All eigenvalues of an integer symmetric matrix, asserted to be integers."""
    n = len(m)
    assert all(m[i][j] == m[j][i] for i in range(n) for j in range(n))
    p = charpoly(m)
    g = max(sum(abs(x) for x in r) for r in m)
    above = lambda c: sign_changes(shift(p, c))       # exact: all roots are real
    out = {}

    def rec(lo, hi, clo, chi):
        cnt = clo - chi
        if cnt == 0:
            return
        if hi - lo == 1:
            mult = zero_multiplicity(shift(p, hi))
            assert mult == cnt, "non-integer eigenvalue"
            out[hi] = mult
            return
        mid = (lo + hi) // 2
        cm = above(mid)
        rec(lo, mid, clo, cm)
        rec(mid, hi, cm, chi)

    rec(-g - 1, g, above(-g - 1), above(g))
    assert above(-g - 1) == n and above(g) == 0 and sum(out.values()) == n
    return out


def inertia(m):
    """(positive, zero, negative) eigenvalue counts of an integer symmetric matrix.

    Exact for any real symmetric matrix: all roots of p are real, so the sign changes of
    p(x) count the positive roots and those of p(-x) the negative roots."""
    n = len(m)
    assert all(m[i][j] == m[j][i] for i in range(n) for j in range(n))
    p = charpoly(m)
    pos = sign_changes(p)
    neg = sign_changes([c * (-1) ** (n - i) for i, c in enumerate(p)])
    zero = zero_multiplicity(p)
    assert pos + neg + zero == n
    return pos, zero, neg


def integer_blocks(mat):
    """Connected components of a sparse rational matrix, each scaled to integers."""
    for comp in components(mat):
        idx = {v: i for i, v in enumerate(comp)}
        den = 1
        for x in comp:
            for y in comp:
                e = mat.get((x, y))
                if e is not None:
                    den = den * e.denominator // gcd(den, e.denominator)
        m = [[0] * len(comp) for _ in comp]
        for x in comp:
            for y in comp:
                e = mat.get((x, y))
                if e is not None:
                    m[idx[x]][idx[y]] = int(e * den)
        yield comp, den, m


def negative_count(basis, mat):
    """Number of negative eigenvalues of a sparse rational symmetric matrix (inertia only)."""
    total, neg = 0, 0
    for comp, _, m in integer_blocks(mat):
        _, _, k = inertia(m)
        neg += k
        total += len(comp)
    assert total <= len(basis)
    return neg


def spectrum(basis, mat):
    """Exact spectrum {eigenvalue: multiplicity} of a sparse rational symmetric matrix."""
    spec = {}
    covered = 0
    for comp, den, m in integer_blocks(mat):
        for lam, mult in integer_eigenvalues(m).items():
            key = Q(lam, den)
            spec[key] = spec.get(key, 0) + mult
        covered += len(comp)
    zeros = len(basis) - covered                         # rows with no nonzero entry
    if zeros:
        spec[Q(0)] = spec.get(Q(0), 0) + zeros
    assert sum(spec.values()) == len(basis)
    tr = sum(v for (x, y), v in mat.items() if x == y)
    tr2 = sum(v * v for v in mat.values())
    assert sum(l * m for l, m in spec.items()) == tr
    assert sum(l * l * m for l, m in spec.items()) == tr2
    return spec


def negatives(spec):
    count = sum(m for l, m in spec.items() if l < 0)
    mass = -sum(l * m for l, m in spec.items() if l < 0)
    norm = sum(abs(l) * m for l, m in spec.items())
    return count, mass, norm


def main():
    eta = Q(25, 6291)
    report = []
    for n in (1, 2, 3):
        basis, rho = tensor_mixture(n, rho_terms(n))
        spec = spectrum(basis, rho)
        assert min(spec) > 0                          # rho_n positive definite
        spec_pt = spectrum(basis, partial_transpose(rho))
        neg = -B ** n / (9 ** n * (1 - B ** n))
        pos = (Q(1, 8 ** n) - B ** n / 9 ** n) / (1 - B ** n)
        assert spec_pt == {neg: 9 ** n - 8 ** n, pos: 8 ** n}
        report.append(9 ** n - 8 ** n)
        for k in range(1, n + 1):
            basis, sig = tensor_mixture(n, sigma_terms(n, k))
            assert min(spectrum(basis, sig)) >= 0
            count, mass, norm = negatives(spectrum(basis, partial_transpose(sig)))
            assert count >= 9 ** n - 9 ** k * 8 ** (n - k)
            assert norm >= (1 + (1 + 2 * eta) ** k) / 2
            if k == 1:
                assert count == 9 ** n - 8 ** n and mass >= eta / 2
            if (n, k) == (3, 1):
                s31 = count
    others = []
    for d0, a, c, n in ((4, 23, 6, 2), (5, 23, 5, 1), (7, 17, 3, 1), (8, 47, 6, 1)):
        pairs, one, b = seed_one_copy(d0, a, c)
        basis, rho = tensor_mixture(n, rho_terms(n, b), pairs, one)
        assert min(spectrum(basis, rho)) > 0
        m = d0 * d0 - 1
        neg = -b ** n / (d0 ** (2 * n) * (1 - b ** n))
        pos = (Q(1, m ** n) - b ** n / d0 ** (2 * n)) / (1 - b ** n)
        assert spectrum(basis, partial_transpose(rho)) == {neg: d0 ** (2 * n) - m ** n, pos: m ** n}
        others.append(f"{d0 ** (2 * n) - m ** n} (d0={d0}, n={n})")
    corner = {}
    for n, ds in ((2, range(4, 10)), (3, (26,))):
        basis_full, rho = tensor_mixture(n, rho_terms(n))
        for d in ds:
            comp = compress(n, rho, d)
            keep = sorted({x for (x, _) in comp} | {y for (_, y) in comp})
            local = [x for x in basis_full if all(
                sum(p[s] * 3 ** (n - 1 - t) for t, p in enumerate(x)) < d for s in (0, 1))]
            assert set(keep) <= set(local) and len(local) == d * d
            count = negative_count(local, partial_transpose(comp))
            assert count >= d * d - 8 ** n
            corner[d] = count
    print(f"rho_n^Gamma: {report[0]}, {report[1]}, {report[2]} negative eigenvalues for n = 1, 2, 3.")
    print(f"rho_n positive definite; sigma_(3,1)^Gamma: {s31} negative eigenvalues.")
    print(f"Other seeds: {'; '.join(others)}.")
    print(f"Corners d = 4..9: {', '.join(str(corner[d]) for d in range(4, 10))} negative eigenvalues.")
    print(f"Corner d = 26: {corner[26]} negative eigenvalues (bound 164).")


if __name__ == "__main__":
    main()
