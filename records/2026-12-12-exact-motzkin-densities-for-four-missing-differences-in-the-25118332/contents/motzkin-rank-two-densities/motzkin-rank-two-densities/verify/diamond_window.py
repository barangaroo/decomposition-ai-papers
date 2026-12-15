"""Finite check of the diamond theorem (paper, Theorem 1) for small a.

For D_a = {(1,0), (0,1), (a,a), (a,-a)} it checks, in exact integer arithmetic:
  1. the 2a(a+1) midpoint images of the edges of the grid {0..a}^2 are distinct
     integer points (window F);
  2. the maximum number of points of F with no difference in +-D_a is exactly a^2,
     computed by an exhaustive branch-and-bound search (no solver);
  3. the stripe {(x, y) : (a x + (a+1) y) mod (2a+2) < a} avoids +-D_a.
By the window lemma (paper, Lemma 2) items 2 and 3 give density a/(2a+2) for each a
checked. The theorem for all a rests on the proof in the paper, not on this script.
Usage: python3 diamond_window.py [A]   (checks a = 1..A, default 5)
"""

import sys

if not __debug__:
    raise RuntimeError("enable assertions")


def window(a):
    pts = []
    for s in range(a + 1):
        for t in range(a + 1):
            if s < a:  # horizontal edge with midpoint (s + 1/2, t)
                pts.append((s + t + 1, s - t + 1))
            if t < a:  # vertical edge with midpoint (s, t + 1/2)
                pts.append((s + t + 1, s - t))
    return pts


def alpha(adj):
    n = len(adj)
    best = 0

    def rec(cand, size):
        nonlocal best
        if cand == 0:
            best = max(best, size)
            return
        # bound: greedy partition of the candidates into cliques of D-graph is
        # expensive; use the simple bound size + popcount and branch on max degree.
        if size + bin(cand).count("1") <= best:
            return
        v, deg = -1, -1
        c = cand
        while c:
            i = (c & -c).bit_length() - 1
            c &= c - 1
            d = bin(adj[i] & cand).count("1")
            if d > deg:
                v, deg = i, d
        if deg == 0:
            best = max(best, size + bin(cand).count("1"))
            return
        rec(cand & ~(1 << v) & ~adj[v], size + 1)
        rec(cand & ~(1 << v), size)

    rec((1 << n) - 1, 0)
    return best


def main(A):
    for a in range(1, A + 1):
        D = [(1, 0), (0, 1), (a, a), (a, -a)]
        diffs = set(D) | {(-x, -y) for x, y in D}
        pts = window(a)
        assert len(pts) == len(set(pts)) == 2 * a * (a + 1)
        idx = {p: i for i, p in enumerate(pts)}
        adj = [0] * len(pts)
        for p, i in idx.items():
            for d in diffs:
                j = idx.get((p[0] + d[0], p[1] + d[1]))
                if j is not None:
                    adj[i] |= 1 << j
        assert alpha(adj) == a * a
        N = 2 * a + 2
        assert all(a <= (a * x + (a + 1) * y) % N <= N - a for x, y in D)
        print(f"a={a}: window of {len(pts)} points, independence number {a * a}, stripe density {a}/{N}")
    print(f"DIAMOND WINDOWS OK for a = 1..{A}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
