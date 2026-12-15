"""Exact endpoint check for five arbitrary anchors in each edge-length interval."""
from fractions import Fraction as F
from itertools import combinations, permutations, product

EDGES = list(combinations(range(5), 2))
ROWS = [
    (902, 902, 500), (904, 905, 497), (906, 910, 493),
    (911, 920, 485), (915, 930, 477), (920, 940, 469),
    (924, 950, 460), (929, 960, 452), (933, 970, 444),
    (938, 980, 436), (942, 990, 428), (947, 1000, 420),
]


def representatives():
    relabelings = [[EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES]
                   for p in permutations(range(5))]
    seen = set()
    for mask in range(1 << len(EDGES)):
        if mask in seen:
            continue
        orbit = {sum(1 << j for i, j in enumerate(perm) if mask & (1 << i))
                 for perm in relabelings}
        seen.update(orbit)
        yield mask
    assert len(seen) == 1024


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0  # positive leading minors of the symmetric Gram matrix
        rows[i] = [val / pivot for val in rows[i]]
        for j in range(n):
            if i != j:
                mul = rows[j][i]
                rows[j] = [u - mul*v for u, v in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def check(lo, hi, c):
    worst = -1
    for mask in representatives() if lo != hi else [0]:
        D = [[F(0) for _ in range(5)] for _ in range(5)]
        for h, (i, j) in enumerate(EDGES):
            D[i][j] = D[j][i] = (hi if mask & (1 << h) else lo)**2
        means = [sum(row)/5 for row in D]
        variance = sum(means)/10
        lengths = [m-variance for m in means]
        # Coordinates of displacement measured by dot products with p_i-p_4.
        gram = [[(D[i][4] + D[j][4] - D[i][j])/2 for j in range(4)] for i in range(4)]
        inv = inverse(gram)
        # Lower/upper facet pairs stay disjoint throughout the q-interval.
        qmin = F(1,4) - c*c*variance
        for a in lengths:
            assert qmin + a - 1 < (qmin-F(1,4))/c + c*a
        for bits in product([0, 1], repeat=5):
            slopes = [1 if b else 1/c for b in bits]
            constants = [a-1 if b else c*a-F(1,4)/c for a,b in zip(lengths,bits)]
            q = -sum(constants)/sum(slopes)
            z = [(s*q+t)/2 for s,t in zip(slopes,constants)]
            diffs = [v-z[4] for v in z[:4]]
            residual = sum(u*v*inv[i][j] for i,u in enumerate(diffs)
                           for j,v in enumerate(diffs))-q
            worst = max(worst, residual)
    assert worst < 0, (lo, hi, c, worst)
    return worst


if __name__ == '__main__':
    for row in ROWS:
        worst = check(*(F(x,1000) for x in row))
        print(*row, 'maximum residual', str(worst), flush=True)
