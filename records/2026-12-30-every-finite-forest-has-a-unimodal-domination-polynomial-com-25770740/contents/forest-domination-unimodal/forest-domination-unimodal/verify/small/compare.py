"""Cross-check tree counts, coefficient sums and a direct subset enumeration."""

from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O")


def counts(n):
    # OGF for rooted trees = x times the product of multiset series.
    r = [0, 1] + [0]*(n-1)
    for i in range(1, n):
        r = [sum(r[k-j*i]*comb(r[i]-1+j, j) for j in range(k//i+1))
             for k in range(n+1)]
    # Vertex-rooted + edge-rooted - oriented-edge-rooted.
    return [r[k] - (sum(r[j]*r[k-j] for j in range(k+1))
                    - (0 if k % 2 else r[k//2])) // 2 for k in range(n+1)]


def brute(n):
    import networkx as nx
    totals = [0]*(n+1)
    count = 0
    for g in nx.nonisomorphic_trees(n):
        count += 1
        closed = [sum(1 << v for v in {i, *g.neighbors(i)}) for i in range(n)]
        p = [0]*(n+1)
        for s in range(1 << n):
            if all(s & mask for mask in closed):
                p[s.bit_count()] += 1
        for j in range(1, n):
            assert p[j]**2 >= p[j-1]*p[j+1]
        totals = [a+b for a, b in zip(totals, p)]
    return [n, count, *totals]


def main(a, b):
    assert Path(a).read_bytes() == Path(b).read_bytes()
    rows = [[int(x) for x in s.split()] for s in Path(a).read_text().splitlines()]
    limit = 10 if "--base" in sys.argv else 24
    assert len(rows) == limit and rows[0] == [1, 1, 0, 1]
    num = counts(limit)
    for n, row in enumerate(rows, 1):
        assert row[0] == n and row[1] == num[n] and len(row) == n+3
        assert row[2] == 0 and row[-1] == num[n]
        if n >= 2:
            assert row[-2] == n*num[n]
            if n <= 10:
                assert row == brute(n)
    print(sum(num), "trees. Counts and all coefficient sums match through", limit)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
