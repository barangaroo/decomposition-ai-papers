"""Exact checks of the linear-algebra lemmas and of every numerical endpoint (Theorems 2-4).

1. Lemma 19: the conditions V_j G q_j = 0 on symmetric G have rank >= (1/2) sum d_j
   (random instances; adversarial paired instances, where equality holds).
2. Lemma 23 (core count): for subspaces L of row U and R of row Q of dimension r-d, where every r
   columns of U and of Q are independent, span{l * w} has dimension >= 2r-1-3d
   (random subspaces, and subspaces forced to vanish on prescribed positions).
3. Lemma 25: the map G -> D^T G W on symmetric G has rank d w - i(i-1)/2.
4. Theorem 2: no integer (r, p) with 3 <= r <= 10^4 satisfies p <= r, r p <= 6r-6 and
   p + r - 1 <= floor((p+1)^2/4).
5. Theorem 3: every parameter case of Lemmas 14 and 17 is contradictory for 37 <= r <= 3000 and
   the polynomial margins are positive for all r >= 37; a case survives at r = 36.
6. Theorem 4: the inequalities of Lemmas 18, 20, 21, 22, 24 and 25 hold at r = 131072 and their
   margins increase with r (checked with exact integer square roots and SymPy).
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt
import random

import sympy as sp

from exact import rank, nullspace, det, transpose, matmul

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def sym_basis(r):
    basis = []
    for a in range(r):
        for b in range(a, r):
            G = [[Fraction(0)] * r for _ in range(r)]
            G[a][b] = G[b][a] = Fraction(1)
            basis.append(G)
    return basis


def constraint_rank(Vs, qs, r):
    """Rank of G -> (V_j G q_j)_j on symmetric r x r matrices."""
    cols = []
    for G in sym_basis(r):
        img = []
        for V, q in zip(Vs, qs):
            Gq = [sum(G[a][b] * q[b] for b in range(r)) for a in range(r)]
            img.extend(sum(V[x][a] * Gq[a] for a in range(r)) for x in range(len(V)))
        cols.append(img)
    return rank(transpose(cols))


def check_lemma19(rng):
    count = 0
    for r in (3, 4, 5, 6):
        for trial in range(25):
            s = rng.randint(1, r)
            while True:
                qs = [[Fraction(rng.randint(-4, 4)) for _ in range(r)] for _ in range(s)]
                if rank(qs) == s:
                    break
            Vs, ds = [], []
            for _ in range(s):
                dj = rng.randint(0, r)
                if dj == 0:
                    V = [[Fraction(0)] * r]
                else:
                    while True:
                        V = [[Fraction(rng.randint(-3, 3)) for _ in range(r)] for _ in range(dj)]
                        if rank(V) == dj:
                            break
                Vs.append(V)
                ds.append(rank(V))
            assert 2 * constraint_rank(Vs, qs, r) >= sum(ds), ("Lemma 19 fails", r, ds)
            count += 1
        # adversarial: q_j = e_j and V_j = e_{pi(j)}^T for a fixed-point-free involution pi
        for s in range(2, r + 1, 2):
            qs = [[Fraction(1 if a == j else 0) for a in range(r)] for j in range(s)]
            Vs = [[[Fraction(1 if a == (j ^ 1) else 0) for a in range(r)]] for j in range(s)]
            cr = constraint_rank(Vs, qs, r)
            assert 2 * cr == s, ("paired example should give equality", r, s, cr)
            count += 1
    return count


def rowspace_combo(M, coeffs):
    return [sum(c * M[i][s] for i, c in enumerate(coeffs)) for s in range(len(M[0]))]


def generic_matrix(r, rng):
    m = 2 * r - 1
    while True:
        M = [[Fraction(rng.randint(-6, 6)) for _ in range(m)] for _ in range(r)]
        if all(det([[M[i][c] for c in cols] for i in range(r)]) != 0 for cols in combinations(range(m), r)):
            return M


def subspace_vanishing(M, positions, dim, rng):
    """A dim-dimensional subspace of row M vanishing at the given positions (needs dim <= r - |positions|)."""
    r = len(M)
    cond = [[M[i][p] for i in range(r)] for p in positions]
    ker = nullspace(cond, r) if positions else [[Fraction(1 if a == b else 0) for a in range(r)] for b in range(r)]
    assert len(ker) >= dim
    words = []
    for _ in range(dim):
        coeffs = [sum(Fraction(rng.randint(-3, 3)) * v[i] for v in ker) for i in range(r)]
        words.append(rowspace_combo(M, coeffs))
    return words


def check_lemma23(rng):
    count = 0
    for r in (3, 4, 5, 6):
        m = 2 * r - 1
        U = generic_matrix(r, rng)
        Q = generic_matrix(r, rng)
        for d in range(0, r):
            for mode in ("random", "vanish_same", "vanish_disjoint"):
                for trial in range(3):
                    if mode == "random":
                        pl, pr = [], []
                    elif mode == "vanish_same":
                        pos = rng.sample(range(m), d)
                        pl, pr = pos, pos
                    else:
                        pos = rng.sample(range(m), 2 * d) if 2 * d <= m else rng.sample(range(m), m)
                        pl, pr = pos[:d], pos[d:2 * d]
                    Lw = subspace_vanishing(U, pl, r - d, rng)
                    Rw = subspace_vanishing(Q, pr, r - d, rng)
                    if rank(Lw) < r - d or rank(Rw) < r - d:
                        continue
                    prods = [[l[s] * w[s] for s in range(m)] for l in Lw for w in Rw]
                    dim = rank(prods)
                    assert dim >= 2 * r - 1 - 3 * d, ("Lemma 23 count fails", r, d, mode, dim)
                    count += 1
    return count


def check_symmetric_pairing(rng):
    count = 0
    for r in (4, 5, 6):
        for d in range(1, r + 1):
            for w in range(1, r + 1):
                for i in range(0, min(d, w) + 1):
                    if d + w - i > r:
                        continue
                    common = [[Fraction(rng.randint(-5, 5)) for _ in range(r)] for _ in range(i)]
                    onlyD = [[Fraction(rng.randint(-5, 5)) for _ in range(r)] for _ in range(d - i)]
                    onlyW = [[Fraction(rng.randint(-5, 5)) for _ in range(r)] for _ in range(w - i)]
                    if rank(common + onlyD + onlyW) != d + w - i:
                        continue
                    Dcols, Wcols = common + onlyD, common + onlyW  # column vectors of D and W
                    cols = []
                    for G in sym_basis(r):
                        cols.append([sum(x[a] * G[a][b] * y[b] for a in range(r) for b in range(r)) for x in Dcols for y in Wcols])
                    rk = rank(transpose(cols))
                    assert rk == d * w - i * (i - 1) // 2, (r, d, w, i, rk)
                    assert 2 * rk >= d * w
                    count += 1
    return count


def theorem2_endpoints(rmax=10 ** 4, drop_lemma11=False):
    survivors = []
    for r in range(3, rmax + 1):
        for p in range(0, r + 1):
            if not drop_lemma11 and r * p > 6 * r - 6:
                continue
            d = p + r - 1
            if d <= (p + 1) ** 2 // 4 and d <= 2 * r - 1:
                survivors.append((r, p, d))
    return survivors


def theorem3_cases(r):
    """All integer cases of Lemmas 14-17 that are not contradicted by (6.3)."""
    m = 2 * r - 1
    survivors = []
    for u in range(1, 6):
        for f in range(0, 2 * u):
            a = r + u - 1 - f
            h = r + a - u
            t = r - 3 * u + 1 + f
            if not (0 <= a and a <= h <= 2 * a and h <= m and h >= r):
                continue
            for big in (True, False):
                if big and a - f >= r:
                    f1 = r - 1 - t  # rank D1 >= t + r
                elif not big and a - f < r:
                    f1 = m - t - (a - f)
                else:
                    continue
                f1 = max(f1, 0)
                if f1 >= min(r, t):
                    survivors.append((u, f, "no (6.3)"))
                    continue
                if (r - f1) * (t - f1) <= 6 * r - 6:
                    survivors.append((u, f, f1))
    return survivors


def check_theorem3():
    for r in range(37, 3001):
        assert (r - 11) * (r - 22) > 6 * r - 5
        assert not theorem3_cases(r), (r, theorem3_cases(r))
    x = sp.symbols("x", real=True)
    for expr in ((x - 11) * (x - 22) - (6 * x - 5), (x - 13) * (x - 27) - (6 * x - 6), (x - 18) * (x - 23) - (6 * x - 6)):
        roots = [float(z) for z in sp.real_roots(sp.Poly(sp.expand(expr), x))]
        assert max(roots) < 37, (expr, roots)
    assert theorem3_cases(36), "expected a surviving case at r = 36"
    return 3000 - 37 + 1


def check_theorem4(r=131072):
    c = 9 * r - 8
    s = isqrt(r)            # floor(sqrt r) = 362
    assert s * s <= r < (s + 1) ** 2
    # Lemma 18: (r/2 - 1)(2 sqrt r - 1) > 6r - 6, using sqrt r >= s
    assert Fraction(r, 2) - 1 > 0 and (Fraction(r, 2) - 1) * (2 * s - 1) > 6 * r - 6
    # Lemma 20: 18 r > 2c, hence s <= 17; and a >= r/34 > 6*17
    assert 18 * r > 2 * c and Fraction(r, 34) > 6 * 17
    # Lemma 21: sqrt(6 r q) + q <= 11 sqrt r for q <= 17: (11 - sqrt(102)) sqrt r >= 17
    assert 102 * r <= (11 * s - 17) ** 2
    # Lemma 22: with t = sqrt r >= 362, t(t - 352) > 261
    assert s * (s - 352) > 261
    assert Fraction(r - 5, 16) - 4 > 22 * s + 12 + 22  # uses sqrt r < s + 1
    # Lemma 24: 4(c+1) < 36 r and c + 3*36 r < 117 r
    assert 4 * (c + 1) < 36 * r and c + 108 * r < 117 * r
    # Lemma 25: d < 468, p <= d + c/(r - d) < 478, and 2 sqrt(r/2) - 1 >= 511
    dmax = 467
    assert dmax + Fraction(c, r - dmax) < 478
    assert 2 * isqrt(r // 2) - 1 >= 478  # p >= 2 sqrt(r/2) - 1 (equals 511 at r = 131072)
    # monotonicity in t = sqrt r: margins are increasing for t >= 362
    t = sp.symbols("t", positive=True)
    margins = [(t ** 2 / 2 - 1) * (2 * t - 1) - (6 * t ** 2 - 6), t * (t - 352) - 261,
               (t ** 2 - 5) / 16 - 4 - (22 * t + 12), 11 * t - 17 - sp.sqrt(102) * t]
    for g in margins:
        dg = sp.diff(g, t)
        crit = [z for z in sp.solve(sp.Eq(dg, 0), t) if z.is_real and z > 362]
        assert not crit and dg.subs(t, 362) > 0 and g.subs(t, 362) > 0, g
    return True


def main():
    rng = random.Random(11)
    n19 = check_lemma19(rng)
    n23 = check_lemma23(rng)
    npair = check_symmetric_pairing(rng)
    assert theorem2_endpoints() == [], "Theorem 2 endpoint survivor"
    n3 = check_theorem3()
    check_theorem4()
    assert isqrt(131072) == 362 and 2 * isqrt(65536) - 1 == 511
    print("Lemma 19 instances: %d; Lemma 23 instances: %d; pairing-rank instances: %d" % (n19, n23, npair))
    print("Theorem 2 endpoints: no survivor for 3 <= r <= 10000; Theorem 3 cases contradictory for %d values of r; Theorem 4 inequalities hold at r = 131072" % n3)
    print("bounds checks passed: %d constraint, %d span, %d pairing instances; all endpoints" % (n19, n23, npair))


if __name__ == "__main__":
    main()
