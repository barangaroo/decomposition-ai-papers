#!/usr/bin/env python3
"""Stress tests for check.py: independent recomputation, boundary cases, mutations. Standard library only; run without -O.

  S1  Independent recomputation by other routes:
      - nonzero r x r permanents by brute force (column subsets and permutations) against the
        subset DP of check.py, and against the coefficient formulation with exponents <= 2;
      - flats by testing every subset of labels for closedness, against check.py's closures;
      - the flat excess at n = (p+3)/2 by the hyperplane formula (columns of A^{-1});
      - the ordering threshold of Lemma 9 by a search over (balance, remaining pairs) states;
      - exhaustive two-matrix check over F_3 for n = 3 by orbit reduction (a calibration:
        the statement for n <= 3 already follows from Yu's 3n/4 theorem).
  S2  Boundary cases: excess exactly p+1 when a column of A^{-1} has no zero; J_{r x 2r} at
      r = floor(p/2)+1 has excess 2r > p; the line example at excess p and p+1.
  S3  Mutations: altered copies of check.py must be rejected by its own asserts.
"""
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import os
import random
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check as C  # noqa: E402

rng = random.Random(7)
N = {}


def bump(k, v=1):
    N[k] = N.get(k, 0) + v


# ------------------------------------------------------------------ S1 independent routes
def perm_brute(M, p):
    n = len(M)
    s = 0
    for sig in itertools.permutations(range(n)):
        t = 1
        for i in range(n):
            t = t * M[i][sig[i]] % p
            if not t:
                break
        s += t
    return s % p


def nz_brute(A, p):
    r, n = len(A), len(A[0])
    return any(perm_brute([[A[i][j] for j in cols] for i in range(r)], p)
               for cols in itertools.combinations(range(n), r))


def s1_perm():
    for p, n, trials in ((3, 2, 40), (5, 3, 60), (7, 3, 40)):
        for _ in range(trials):
            A = C.random_invertible(n, p, rng)
            B = C.random_invertible(n, p, rng)
            for M in (C.AA(A), C.AB(A, B)):
                assert nz_brute(M, p) == C.has_nz_perm(M, p)
            if p > 2:
                assert C.has_nz_perm(C.AA(A), p) == C.conclusion(A, [1] * n, [2] * n, p)
            bump("perm_routes", 3)
    # matrices with many zero permanents (sparse), where the two routes could disagree
    for p in (3, 5):
        for _ in range(150):
            r, n = 3, 5
            A = [[rng.randrange(p) if rng.random() < 0.5 else 0 for _ in range(n)] for _ in range(r)]
            assert nz_brute(A, p) == C.has_nz_perm(A, p)
            bump("perm_routes")


def span_contains(vecs, v, p):
    return C.rank_mod(vecs + [v], p) == C.rank_mod(vecs, p) if vecs else all(x % p == 0 for x in v)


def flats_by_subsets(vecs, p):
    m, n = len(vecs), len(vecs[0])
    out = set()
    for k in range(1, m + 1):
        for F in itertools.combinations(range(m), k):
            sub = [vecs[i] for i in F]
            if C.rank_mod(sub, p) >= n:
                continue
            if all((a in F) == span_contains(sub, vecs[a], p) for a in range(m)):
                out.add(frozenset(F))
    return out


def s1_flats():
    for p, n, r in ((3, 2, 2), (5, 3, 2), (5, 3, 3), (7, 3, 3), (2, 3, 3)):
        for _ in range(12):
            A = [[rng.randrange(p) for _ in range(n)] for _ in range(r)]
            if any(all(x % p == 0 for x in row) for row in A):
                continue
            vecs = C.labels_of(A, n)
            assert flats_by_subsets(vecs, p) == C.proper_flats(vecs, p)
            bump("flat_lists")


def hyperplane_excess(A, p):
    """n = (p+3)/2, c_j = 2, p_i = 1. The hyperplane H_k spanned by the rows other than k contains
    x_j iff (A^{-1})_{jk} = 0, so its excess is 2(n-1) - 2 #zeros of column k. Every other proper
    flat contains at most n-2 rows, hence has excess at most 2(n-2) = p-1."""
    n = len(A)
    Ainv = C.inv_mod(A, p)
    return max(2 * (n - 1) - 2 * sum(1 for j in range(n) if Ainv[j][k] == 0) for k in range(n))


def s1_hyperplane():
    for p in (5, 7):
        n = (p + 3) // 2
        for _ in range(60):
            A = C.random_invertible(n, p, rng)
            e1 = C.max_excess(C.labels_of(A, n), [-2] * n + [2] * n, p)
            h = hyperplane_excess(A, p)
            assert h <= e1 <= max(h, 2 * (n - 2)), (A, e1, h)
            assert (e1 <= p) == (h <= p)
            bump("hyperplane")


def threshold_by_search(a, d, p):
    """Is there an ordering of a '+' and d '-' steps with no '+' at a balance divisible by p
    except at the very first step? Memoised search over (step, balance, remaining +, remaining -)."""
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def go(first, k, ra, rd):
        if ra == 0:
            return True
        if ra > 0 and (first or k % p != 0) and go(False, k + 1, ra - 1, rd):
            return True
        if rd > 0 and go(False, k - 1, ra, rd - 1):
            return True
        return False

    return go(True, 0, a, d)


def s1_threshold():
    for p in (2, 3, 5, 7, 11):
        for a in range(0, 2 * p + 4):
            for d in range(0, 2 * p + 4):
                seq = C.proof_ordering(a, d, p)
                ok = seq is not None and C.ordering_good(seq, p)
                assert threshold_by_search(a, d, p) == ok == (a == 0 or a - d <= p)
                bump("threshold")


def s1_alm_f3():
    """Every [A B] with A, B in GL_3(F_3) has a 3 x 3 submatrix with nonzero permanent.
    Reduction: if perm A != 0 or perm B != 0 we are done; (A, B) -> (P A Q1, P B Q2) with monomial
    P, Q1, Q2 preserves the property, so it suffices to test one A per orbit of
    A -> P A Q against every B with perm B = 0."""
    p, n = 3, 3
    mats = []
    for e in itertools.product(range(p), repeat=9):
        A = tuple(tuple(e[3 * i:3 * i + 3]) for i in range(3))
        if C.rank_mod([list(r) for r in A], p) == 3:
            mats.append(A)
    assert len(mats) == 11232
    zero = [A for A in mats if perm_brute([list(r) for r in A], p) == 0]
    zs = set(zero)

    def gens(A):
        rows = [list(r) for r in A]
        out = []
        for i, j in ((0, 1), (1, 2)):
            R = [r[:] for r in rows]
            R[i], R[j] = R[j], R[i]
            out.append(R)
            T = [[r[k] for k in range(3)] for r in rows]
            for r in T:
                r[i], r[j] = r[j], r[i]
            out.append(T)
        R = [r[:] for r in rows]
        R[0] = [(2 * x) % p for x in R[0]]
        out.append(R)
        T = [[(2 * r[0]) % p] + r[1:] for r in rows]
        out.append(T)
        return [tuple(tuple(r) for r in M) for M in out]

    seen, reps, sizes = set(), [], []
    for A in zero:
        if A in seen:
            continue
        stack, orb = [A], {A}
        while stack:
            X = stack.pop()
            for Y in gens(X):
                assert Y in zs
                if Y not in orb:
                    orb.add(Y)
                    stack.append(Y)
        seen |= orb
        reps.append(A)
        sizes.append(len(orb))
    assert sum(sizes) == len(zero)
    for A in reps:
        for B in zero:
            assert C.has_nz_perm(C.AB(A, B), p)
            bump("alm_pairs")
    return len(zero), sorted(sizes)


# ------------------------------------------------------------------ S2 boundary cases
def s2():
    for p in (5, 7):
        n = (p + 3) // 2
        found = 0
        for _ in range(400):
            A = C.random_invertible(n, p, rng)
            if not C.col_zero_flag(A, p):
                e = C.max_excess(C.labels_of(A, n), [-2] * n + [2] * n, p)
                assert e == p + 1
                found += 1
                if found >= 8:
                    break
        assert found >= 8
        bump("boundary_kahn", found)
    for p in (3, 5, 7):
        r = p // 2 + 1
        J = [[1] * (2 * r) for _ in range(r)]
        cp = C.hall_matching(J, [1] * r, [1] * (2 * r), p)
        e = C.max_excess(C.labels_of(J, 2 * r), [-x for x in cp] + [2] * r, p)
        assert e == 2 * r > p
        bump("boundary_J")


# ------------------------------------------------------------------ S3 mutations
MUTANTS = [
    ("ordering limit p+1", "T1", "assert ok == (a - d <= p + limit_shift)", "assert ok == (a - d <= p + 1 + limit_shift)"),
    ("ordering interleaves the wrong way", "T1", 'seq += ["-", "+"]', 'seq += ["+", "-"]'),
    ("row weight p_i+1 replaced by p_i+2", "T3", "[-2] * n + [2] * n, p)\n    return exc", "[-2] * n + [3] * n, p)\n    return exc"),
    ("column criterion negated", "T3", "any(Ainv[i][k] == 0 for i in range(n))", "any(Ainv[i][k] != 0 for i in range(n))"),
    ("exponent bound off by one", "T2", "if row[j] % p and e[j] < c[j]:", "if row[j] % p and e[j] <= c[j]:"),
    ("factorial dropped", "T7", "for k in range(2, a + 1):", "for k in range(2, a):"),
    ("parameter shift omitted", "T8", "        nu[b] -= 1\n        sel, piv", "        sel, piv"),
    ("weighted Hall condition weakened", "T9", "if sum(c[j] for j in J) < sum(pw[i] + 1 for i in S):", "if sum(c[j] for j in J) < sum(pw[i] for i in S):"),
    ("Hall condition weakened", "T5", "if bin(u).count(\"1\") < 2 * bin(s).count(\"1\") - offset:", "if bin(u).count(\"1\") < 2 * bin(s).count(\"1\") - offset - 1:"),
]


def s3():
    src = open(os.path.join(HERE, "check.py"), encoding="utf-8").read()
    rejected = 0
    with tempfile.TemporaryDirectory() as td:
        for name, test, old, new in MUTANTS:
            assert src.count(old) == 1, ("mutation anchor not unique", name)
            path = os.path.join(td, "check.py")
            open(path, "w", encoding="utf-8").write(src.replace(old, new))
            res = subprocess.run([sys.executable, "-B", path, "--only", test], capture_output=True, text=True,
                                 timeout=300)
            assert res.returncode != 0 and "AssertionError" in res.stderr, (name, res.returncode, res.stdout[-300:])
            rejected += 1
    return rejected


def main():
    s1_perm()
    s1_flats()
    s1_hyperplane()
    s1_threshold()
    nzero, sizes = s1_alm_f3()
    print(f"S1 independent routes: {N['perm_routes']} permanent comparisons, {N['flat_lists']} flat lists, "
          f"{N['hyperplane']} hyperplane formulas, {N['threshold']} ordering thresholds")
    print(f"S1 calibration over F_3, n = 3: {nzero} matrices in GL_3(F_3) with zero permanent, "
          f"{len(sizes)} orbits of sizes {sizes}, {N['alm_pairs']} pairs tested")
    s2()
    print(f"S2 boundary: {N['boundary_kahn']} matrices with excess p+1, {N['boundary_J']} all-ones matrices with excess 2r > p")
    k = s3()
    print(f"stress: all assertions held: {N['perm_routes']} permanent comparisons, {N['flat_lists']} flat lists, "
          f"{N['threshold']} ordering thresholds, {N['alm_pairs']} calibration pairs, {k} mutations rejected")


if __name__ == "__main__":
    main()
