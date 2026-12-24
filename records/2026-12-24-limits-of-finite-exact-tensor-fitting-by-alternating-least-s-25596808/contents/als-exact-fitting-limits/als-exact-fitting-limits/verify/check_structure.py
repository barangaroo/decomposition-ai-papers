"""Exact checks of the structure of exact outputs at width 2r-1 (Lemmas 7-10).

1. For r = 3..7, an exact decomposition (4.1) of the diagonal tensor with m = 2r-1 terms is built
   by polynomial interpolation (poles d_i, nodes t_s), with random column scalings.  We check
   (4.1) entry by entry, that every r columns of P, Q, U are independent, that no entry is zero,
   that the entrywise reciprocal of P has rank exactly two, the kernel identity
   ker U = P_i * span{Q_l : l != i} of Lemma 10, and that the only diagonal operators preserving
   ker U are scalars.
2. Lemma 8: the identity sum_l lambda_l (U_j/U_l) = c + d t at the m entries of t = U_i/U_j has
   only the solution lambda = c e_j, d = 0 (a one-dimensional solution space).
3. Lemma 9: for random bilinear maps phi(b,c) = D^T (b (x) c) with prescribed supports, the rank p
   of the Jacobian at a random point satisfies rank D <= floor((p+1)^2/4); complete bipartite
   supports a x b give p = a+b-1 and rank D = ab.
"""
from fractions import Fraction
from itertools import combinations, product
import random

from exact import rank, nullspace, det, transpose, matmul

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def lagrange_values(poles, x):
    """Values at x of the Lagrange basis polynomials for the given poles."""
    out = []
    for i, di in enumerate(poles):
        v = Fraction(1)
        for j, dj in enumerate(poles):
            if j != i:
                v *= (x - dj) / (di - dj)
        out.append(v)
    return out


def decomposition(r, rng):
    m = 2 * r - 1
    vals = rng.sample(range(-60, 61), r + m)
    poles = [Fraction(v) for v in vals[:r]]
    nodes = [Fraction(v, 7) for v in vals[r:]]
    lam = [Fraction(rng.choice([1, 2, 3, -1, -2, 5])) for _ in range(m)]
    mu = [Fraction(rng.choice([1, 3, -2, 4, -1])) for _ in range(m)]
    P = [[Fraction(0)] * m for _ in range(r)]
    Q = [[Fraction(0)] * m for _ in range(r)]
    U = [[Fraction(0)] * m for _ in range(r)]
    for s, t in enumerate(nodes):
        Li = lagrange_values(poles, t)
        for i in range(r):
            P[i][s] = lam[s] * Li[i]
            Q[i][s] = mu[s] * Li[i]
    for s in range(m):
        for i, di in enumerate(poles):
            # Lagrange basis on the nodes, evaluated at the pole d_i
            v = Fraction(1)
            for s2, t2 in enumerate(nodes):
                if s2 != s:
                    v *= (di - t2) / (nodes[s] - t2)
            U[i][s] = v / (lam[s] * mu[s])
    return P, Q, U, poles, nodes


def check_decomposition(r, rng):
    m = 2 * r - 1
    P, Q, U, poles, nodes = decomposition(r, rng)
    for i, j, l in product(range(r), repeat=3):
        val = sum(P[i][s] * Q[j][s] * U[l][s] for s in range(m))
        assert val == (1 if i == j == l else 0), ("(4.1) fails", r, i, j, l)
    for M in (P, Q, U):
        assert all(x != 0 for row in M for x in row)
        for cols in combinations(range(m), r):
            assert det([[M[i][c] for c in cols] for i in range(r)]) != 0
    for M in (P, Q, U):
        recip = [[1 / x for x in row] for row in M]
        assert rank(recip) == 2, "reciprocal rank is not two"
    # kernel identity of Lemma 10 (rows as m-vectors; U acts on m-vectors)
    kerU = nullspace(U, m)
    assert len(kerU) == r - 1
    for i in range(r):
        span = [[P[i][s] * Q[l][s] for s in range(m)] for l in range(r) if l != i]
        assert rank(span) == r - 1
        assert rank(span + kerU) == r - 1, "kernel identity fails"
    # diagonal operators preserving ker U: delta * w in ker U for all w in ker U
    # unknowns delta_1..delta_m; conditions U (delta * w) = 0
    rows = []
    for w in kerU:
        for i in range(r):
            rows.append([U[i][s] * w[s] for s in range(m)])
    assert len(nullspace(rows, m)) == 1, "a non-scalar diagonal operator preserves ker U"
    return P, Q, U


def check_rigidity(P, r, npoints=None):
    """Lemma 8 as a linear system; returns the dimension of the solution space."""
    m = len(P[0]) if npoints is None else npoints
    Urec = [[1 / x for x in row[:m]] for row in P]
    j, i = 0, 1
    t = [Urec[i][s] / Urec[j][s] for s in range(m)]
    # unknowns: lambda_1..lambda_r, c, d ; equations at each point s
    rows = []
    for s in range(m):
        row = [Urec[j][s] / Urec[l][s] for l in range(r)] + [Fraction(-1), -t[s]]
        rows.append(row)
    sol = nullspace(rows, r + 2)
    return sol


def jacobian_rank(D, n, rng):
    """Rank of the Jacobian of (b, c) -> D^T (b (x) c) at a random rational point."""
    b = [Fraction(rng.randint(-50, 50)) for _ in range(n)]
    c = [Fraction(rng.randint(-50, 50)) for _ in range(n)]
    m = len(D[0])
    J = []
    for col in range(m):
        row = []
        for s in range(n):  # d/db_s
            row.append(sum(D[s * n + t][col] * c[t] for t in range(n)))
        for t in range(n):  # d/dc_t
            row.append(sum(D[s * n + t][col] * b[s] for s in range(n)))
        J.append(row)
    return rank(J)


def check_bilinear(rng):
    count = 0
    for n in (2, 3, 4):
        monos = list(range(n * n))
        for trial in range(40):
            k = rng.randint(1, n * n)
            supp = rng.sample(monos, rng.randint(1, n * n))
            m = rng.randint(1, n * n)
            D = [[Fraction(rng.randint(-3, 3)) if mono in supp else Fraction(0) for _ in range(m)] for mono in monos]
            dr = rank(D)
            p = jacobian_rank(D, n, rng)
            assert dr <= (p + 1) ** 2 // 4, ("Lemma 9 fails", n, dr, p)
            count += 1
        for a in range(1, n + 1):
            for bb in range(1, n + 1):
                supp = [s * n + t for s in range(a) for t in range(bb)]
                D = [[Fraction(1 if mono == supp[c] else 0) for c in range(len(supp))] for mono in monos]
                dr, p = rank(D), jacobian_rank(D, n, rng)
                assert dr == a * bb and p == a + bb - 1, (a, bb, dr, p)
                assert dr <= (p + 1) ** 2 // 4
                count += 1
    return count


def main():
    rng = random.Random(7)
    ndec = 0
    for r in range(3, 8):
        P, Q, U = check_decomposition(r, rng)
        sol = check_rigidity(P, r)
        assert len(sol) == 1, ("rigidity solution space", r, len(sol))
        v = sol[0]
        assert all(v[l] == 0 for l in range(r) if l != 0) and v[r + 1] == 0 and v[0] == v[r], "unexpected solution"
        ndec += 1
    nbil = check_bilinear(rng)
    print("exact decompositions of length 2r-1 checked for r = 3..7: %d" % ndec)
    print("bilinear observation instances: %d" % nbil)
    print("Lemmas 7-10 checks passed: %d decompositions, %d rigidity systems, %d bilinear maps" % (ndec, ndec, nbil))


if __name__ == "__main__":
    main()
