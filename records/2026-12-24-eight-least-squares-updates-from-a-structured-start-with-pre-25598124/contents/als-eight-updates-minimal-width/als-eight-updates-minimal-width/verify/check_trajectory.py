"""Independent exact check of the eight- and ten-update schedules on small instances.

The trajectory is produced by alg_eight.run.  Everything checked here is recomputed from the full
tensor with Python Fractions, independently of the two-slice formulation inside the algorithm:

1. every factor has width k = 2r - 1, the mode order is X, Y, X, Y, ..., Z, there are at most
   eight changes (Theorem 1 ranks) or at most ten (Theorem 2 ranks), and exactly one mode changes
   at each step;
2. each new factor satisfies the normal equations of the FULL squared residual over its whole
   mode (so it is a global least-squares minimizer of that mode), and the residual never increases;
3. the final residual is exactly zero, and it is positive before the last change;
4. before the last change both X and Y have rank r and rank-one displacement in the sense
   rank [F; F D] = r + 1 (the interpolation structure used in the completion lemma), and the k
   products of the last design are independent, so the last minimizer is unique;
5. information model: adding to the data of a mode problem any component orthogonal to its design
   leaves the set of minimizers unchanged; the algorithm's canonical description of that set and its
   chosen factor must then be unchanged too (tested at every change before the last).
"""
from fractions import Fraction
import sys

from flint import fmpq_mat as Mat

import alg_current as ls
import alg_eight as eight
from exact import matmul, transpose, hadamard, rank
from instances import sample, to_frac

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def full_normal(Tf, fac, m):
    """Gram matrix and right side of the full mode-m normal equations, from the full tensor."""
    n = len(Tf)
    others = [j for j in range(3) if j != m]
    G = hadamard(matmul(transpose(fac[others[0]]), fac[others[0]]),
                 matmul(transpose(fac[others[1]]), fac[others[1]]))
    k = len(fac[0][0])
    R = [[Fraction(0)] * k for _ in range(n)]
    A, B = fac[others[0]], fac[others[1]]
    for i in range(n):
        for j in range(n):
            for l in range(n):
                v = Tf[i][j][l]
                if not v:
                    continue
                idx = (i, j, l)
                a, o1, o2 = idx[m], idx[others[0]], idx[others[1]]
                for s in range(k):
                    R[a][s] += v * A[o1][s] * B[o2][s]
    return G, R


def residual(Tf, fac):
    n = len(Tf)
    k = len(fac[0][0])
    tot = Fraction(0)
    for i in range(n):
        for j in range(n):
            for l in range(n):
                fit = sum((fac[0][i][s] * fac[1][j][s] * fac[2][l][s] for s in range(k)), Fraction(0))
                tot += (Tf[i][j][l] - fit) ** 2
    return tot


def unfold_flint(slices, n, m):
    """Mode-m unfolding of the tensor T[i][j][l] = slices[l][i, j] as an n x n^2 flint matrix."""
    rows = []
    for a in range(n):
        row = []
        for b in range(n):
            for c in range(n):
                idx = [None, None, None]
                others = [j for j in range(3) if j != m]
                idx[m], idx[others[0]], idx[others[1]] = a, b, c
                i, j, l = idx
                row.append(slices[l][i, j])
        rows.append(row)
    return Mat(rows)


def khatri_rao(A, B):
    n, k = A.nrows(), A.ncols()
    return Mat([[A[b, s] * B[c, s] for s in range(k)] for b in range(n) for c in range(B.nrows())])


def check_flint(slices, hist, nchg, r):
    """Same full normal-equation and residual checks in flint rational matrices (for large heights)."""
    n = r + 1
    unf = [unfold_flint(slices, n, m) for m in range(3)]
    def res(f):
        E = unf[0] - f[0] * khatri_rao(f[1], f[2]).transpose()
        return sum(x * x for x in E.entries())
    prev = res(hist[0])
    for t in range(1, len(hist)):
        m = 2 if t == nchg else (t - 1) % 2
        g, f = hist[t - 1], hist[t]
        others = [j for j in range(3) if j != m]
        KR = khatri_rao(g[others[0]], g[others[1]])
        assert f[m] * (KR.transpose() * KR) == unf[m] * KR, ("not a full-mode minimizer", r, t)
        assert all(f[j] == g[j] for j in range(3) if j != m)
        cur = res(f)
        assert cur <= prev and (cur > 0 if t < nchg else cur == 0)
        prev = cur
    return True


def scale_cols_frac(F, w):
    return [[x * w[j] for j, x in enumerate(row)] for row in F]


def invariance_check(slices, hist, start, nchg):
    """At every change before the last: invisible data leave the affine set and the choice unchanged."""
    tested = 0
    for t in range(1, nchg):
        m = (t - 1) % 2
        M, data = ls.step_data(slices, hist[t - 1], m)
        ker = ls.kernel(M.transpose()).transpose()   # columns spanning the left kernel of the design
        assert ker.ncols() > 0
        pert = ker * Mat([[((a * 7 + b * 3) % 5) - 2 for b in range(data.ncols())] for a in range(ker.ncols())])
        assert M.transpose() * pert == Mat(M.ncols(), data.ncols(), [0] * (M.ncols() * data.ncols()))
        assert pert != Mat(pert.nrows(), pert.ncols(), [0] * (pert.nrows() * pert.ncols()))
        eq1 = ls.affine_equations(M, data)
        eq2 = ls.affine_equations(M, data + pert)
        assert eq1[0] == eq2[0] and eq1[1] == eq2[1], "canonical affine set depends on invisible data"
        T1 = eight.choose(eq1, start, t - 1)
        T2 = eight.choose(eq2, start, t - 1)
        assert T1 == T2 == hist[t][m], "choice depends on more than the affine set"
        tested += 1
    assert tested == nchg - 1
    return tested


def check(r, seed, short=None, invariance=True, fractions=True):
    start, slices, _ = sample(r, seed, short)
    n, k = r + 1, 2 * r - 1
    Tf = [[[Fraction(int(slices[l][i, j].p), int(slices[l][i, j].q)) for l in range(n)] for j in range(n)] for i in range(n)]
    hist, fallback = eight.run(slices, start)
    assert fallback == 0, ("fallback", r, seed, fallback)
    plan = start.plan
    nchg = len(plan)
    limit = 8 if (1 <= r - 2 * ((2 * r - 1) // 5) < (2 * r - 1) // 5 and short is not False) else 10
    assert nchg <= limit, (r, nchg, limit)
    check_flint(slices, hist, nchg, r)
    tested = invariance_check(slices, hist, start, nchg) if invariance else 0
    if not fractions:
        last = [to_frac(M) for M in hist[-2]]
        tnodes = [Fraction(i, k + 1) for i in range(1, k + 1)]
        for F in (last[0], last[1]):
            assert rank(F) == r and rank(F + scale_cols_frac(F, tnodes)) == r + 1
        # the last design X (.) Y has k independent columns (exact flint rank)
        X, Y = hist[-2][0], hist[-2][1]
        assert khatri_rao(X, Y).rank() == k
        return nchg, max(int(x.q).bit_length() for M in hist[-1] for x in M.entries()), tested
    facs = [[to_frac(M) for M in f] for f in hist]
    prev = residual(Tf, facs[0])
    tnodes = [Fraction(i, k + 1) for i in range(1, k + 1)]
    for t in range(1, len(facs)):
        m = 2 if t == nchg else (t - 1) % 2
        f, g = facs[t], facs[t - 1]
        assert all(len(F) == n and all(len(row) == k for row in F) for F in f)
        assert all(f[j] == g[j] for j in range(3) if j != m), "more than one mode changed"
        G, R = full_normal(Tf, g, m)
        assert matmul(f[m], G) == R, ("not a full-mode least-squares minimizer", r, t)
        res = residual(Tf, f)
        assert res <= prev
        if t < nchg:
            assert res > 0
        prev = res
    assert prev == 0, ("final residual", prev)
    # interpolation structure before the last change: rank [F; F D] = r + 1 for X and Y
    last = facs[-2]
    for F in (last[0], last[1]):
        assert rank(F) == r
        assert rank(F + scale_cols_frac(F, tnodes)) == r + 1
    # the last design X (.) Y has k independent columns
    X, Y = last[0], last[1]
    design = [[X[i][s] * Y[j][s] for s in range(k)] for i in range(n) for j in range(n)]
    assert rank(design) == k
    bits = max(max(x.denominator.bit_length() for row in F for x in row) for F in facs[-1])
    return nchg, bits, tested


def main():
    # (r, seed, fractions): Fraction arithmetic for the two smaller eight-update cases, flint
    # rational matrices (unfolded normal equations) for the larger heights.
    # r = 6 takes the shortened ten-update path (8 updates, since l = r); r = 7 runs all ten updates
    # (its invariance test is skipped only to keep the run short: each choice would be recomputed twice).
    cases = [(8, 0, True), (11, 0, True), (13, 0, False), (6, 1, False), (7, 1, False)]
    lines = []
    for r, seed, fr in cases:
        nchg, bits, tested = check(r, seed, None, invariance=(r != 7), fractions=fr)
        if r == 7:
            assert nchg == 10, "the full ten-update path was not exercised"
        inv = ("invariance passed at %d of %d changes" % (tested, nchg)) if tested else "invariance not run"
        lines.append("r=%d seed=%d: %d whole-mode changes at width %d, exact fit, full normal equations hold, last design independent, %s (final denominators up to %d bits)" % (r, seed, nchg, 2 * r - 1, inv, bits))
        print(lines[-1], flush=True)
    print("trajectory checks passed: %d instances (r = %s)" % (len(cases), ", ".join(str(c[0]) for c in cases)))


if __name__ == "__main__":
    main()
