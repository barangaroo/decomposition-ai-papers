"""Brute-force reference for gate_count on tiny cases.
Directly sums prod_{i<j} w(x_i^x_j) over ALL x in V^7 (no translation,
no clique logic) with exact Python integers, for n<=3; for n=4 it fixes
x_1 = 0 (Cayley translation) and uses numpy int64 with tiny D.
Writes a random instance file and prints the exact ratio t*2^20."""
import sys, random, itertools
from fractions import Fraction
import numpy as np


def brute_full(n, D, A):
    N = 2 ** n
    tot = 0
    for colour in (0, 1):
        w = A if colour == 0 else [D - a for a in A]
        s = 0
        for x in itertools.product(range(N), repeat=7):
            p = 1
            for i in range(7):
                for j in range(i + 1, 7):
                    p *= w[x[i] ^ x[j]]
                    if p == 0:
                        break
                if p == 0:
                    break
            s += p
        tot += Fraction(s, D ** 21 * N ** 7)
    return tot


def brute_np(n, D, A):
    N = 2 ** n
    tot = Fraction(0)
    grids = np.indices((N,) * 6).reshape(6, -1).astype(np.int64)
    xs = [np.zeros(grids.shape[1], dtype=np.int64)] + [grids[i] for i in range(6)]
    for colour in (0, 1):
        w = np.array(A if colour == 0 else [D - a for a in A], dtype=np.int64)
        p = np.ones(grids.shape[1], dtype=np.int64)
        for i in range(7):
            for j in range(i + 1, 7):
                p *= w[xs[i] ^ xs[j]]
        s = int(p.sum(dtype=np.int64))
        assert D ** 21 * N ** 6 < 2 ** 63
        tot += Fraction(s * N, D ** 21 * N ** 7)
    return tot


if __name__ == "__main__":
    n, D, seed, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = random.Random(seed)
    N = 2 ** n
    A = [rng.choice([0, D] + list(range(1, D))) for _ in range(N)]
    A[0] = int(sys.argv[5]) if len(sys.argv) > 5 else D
    with open(out, "w") as f:
        f.write("%d %d\n%s\n" % (n, D, " ".join(map(str, A))))
    t = brute_full(n, D, A) if n <= 2 else brute_np(n, D, A)
    r = t * 2 ** 20
    print("brute ratio =", r.numerator, "/", r.denominator)
