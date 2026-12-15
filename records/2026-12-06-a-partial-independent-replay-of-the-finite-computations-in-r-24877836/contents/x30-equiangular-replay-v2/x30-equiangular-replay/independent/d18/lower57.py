#!/usr/bin/env python3
"""Independent exact check of the 57-line construction (Prop. 2.3 of arXiv:2611.34855).

Written from the manuscript's prose only. Exact rational arithmetic (fractions.Fraction).
Vectors live in W (+) W, W = 1^perp in Q^10, scaled so that p(B) = sqrt2 * u(B), u(B) = 1_B - |B|/10 * 1.
Gram entries are 2 * (u . u'), all rational. Checks:
  * 57 distinct vectors, Gram diagonal 5, off-diagonal in {+1,-1}  (common cosine 1/5)
  * Gram matrix PSD (exact LDL^T with Fraction pivots, allowing zero pivots only with zero column)
  * exact rank 18 over Q
Exit code nonzero on any failure.
"""
import itertools, sys
from fractions import Fraction as Fr


def u(B):
    B = set(B)
    return [Fr(1 if i in B else 0) - Fr(len(B), 10) for i in range(10)]


def vec(B1, B2):
    """vector (p(B1), p(B2)) / sqrt2 as 20 rationals; B2=None -> zero second factor."""
    return u(B1) + (u(B2) if B2 is not None else [Fr(0)] * 10)


vectors, labels = [], []
# 45 edge vectors: matching E_i, i in Z/9, = {i,9} and {i-j,i+j} (mod 9), j=1..4
for i in range(9):
    Ei = [frozenset({i, 9})] + [frozenset({(i - j) % 9, (i + j) % 9}) for j in range(1, 5)]
    assert all(len(e) == 2 for e in Ei)
    for e in Ei:
        vectors.append(vec({i}, e)); labels.append(("edge", i, tuple(sorted(e))))
# sanity: the nine matchings partition the 45 edges of K10
edges = [l[2] for l in labels]
assert len(set(edges)) == 45 and len(edges) == 45

# 12 block vectors: coordinates 0..3 = vertices of K4, 4..9 = the 6 directed Hamilton cycles
cycles = []
for perm in itertools.permutations([1, 2, 3]):
    cyc = (0,) + perm
    arcs = frozenset((cyc[k], cyc[(k + 1) % 4]) for k in range(4))
    cycles.append(arcs)
assert len(set(cycles)) == 6
for i in range(4):
    for j in range(4):
        if i == j:
            continue
        B = {v for v in range(4) if v != i} | {4 + c for c, arcs in enumerate(cycles) if (i, j) in arcs}
        assert len(B) == 5, B
        vectors.append(vec(B, None)); labels.append(("block", i, j))

n = len(vectors)
G = [[2 * sum(a * b for a, b in zip(x, y)) for y in vectors] for x in vectors]

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok = ok and cond

check(n == 57, f"number of vectors = {n}")
check(len({tuple(v) for v in vectors}) == 57, "vectors distinct")
check(all(G[i][i] == 5 for i in range(n)), "all squared norms = 5")
off = {G[i][j] for i in range(n) for j in range(n) if i != j}
check(off <= {Fr(1), Fr(-1)}, f"off-diagonal Gram values = {sorted(off)}")
# no two vectors are +- each other (distinct lines): follows from |G_ij| = 1 < 5
# coordinates lie in W+W (each factor sums to zero)
check(all(sum(v[:10]) == 0 and sum(v[10:]) == 0 for v in vectors), "vectors lie in 1^perp + 1^perp (dim 18)")

# exact rank & PSD via symmetric Gaussian elimination (LDL^T with diagonal pivots)
A = [row[:] for row in G]
rank, psd = 0, True
m = n
for k in range(m):
    piv = A[k][k]
    if piv < 0:
        psd = False; break
    if piv == 0:
        if any(A[k][j] != 0 for j in range(k, m)):
            psd = False; break
        continue
    rank += 1
    for i in range(k + 1, m):
        if A[i][k] != 0:
            f = A[i][k] / piv
            for j in range(k, m):
                A[i][j] -= f * A[k][j]
check(psd, "Gram matrix PSD (exact LDL^T, nonnegative pivots, zero pivot => zero row)")
check(rank == 18, f"exact rank over Q = {rank}")
# trace bound used in the paper: (tr G)^2 / tr G^2 = 285^2/(57*81)
trG = sum(G[i][i] for i in range(n)); trG2 = sum(G[i][j] ** 2 for i in range(n) for j in range(n))
check(trG == 285 and trG2 == 57 * 81 and Fr(trG ** 2, trG2) > 17, f"trace ratio = {Fr(trG**2, trG2)} > 17")
print("lower57:", "ALL PASS" if ok else "FAILURES")
sys.exit(0 if ok else 1)
