#!/usr/bin/env python3
"""Upper bounds used as ASSUMPTIONS: table values of cells (a,b) with a<=m, b<=n, (a,b) != target, closed under vertex deletion and the
star bound. Bounds(m,n).u(a,b) is the bound; .trace(a,b) the table cells it rests on."""
import csv, os
P = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../results/bipartite-girth8-rect/exact_table.csv")
TABLE = {(int(r["m"]), int(r["n"])): int(r["ex"]) for r in csv.DictReader(open(P))}


STEPS = {(26, 33): 102, (25, 34): 102}      # (m,n) -> bound of non-table cells proved here as implications (see implications.csv); used for later cells only


class Bounds:
    def __init__(self, m, n):
        self.target = (m, n); self.memo = {}

    def u(self, a, b): return self.get(a, b)[0]
    def trace(self, a, b): return self.get(a, b)[1]

    def get(self, a, b):
        a, b = min(a, b), max(a, b)
        assert (a, b) != self.target and a <= self.target[0] and b <= self.target[1]
        if (a, b) not in self.memo:
            if a == 0: r = (0, frozenset())
            else:
                r = (b + a * a // 4, frozenset())        # star bound
                if (a, b) in TABLE and TABLE[a, b] < r[0]: r = (TABLE[a, b], frozenset({(a, b)}))
                if (a, b) in STEPS and STEPS[a, b] < r[0]: r = (STEPS[a, b], frozenset({(a, b)}))
                for c, d, ax in ((a - 1, b, a), (a, b - 1, b)):
                    if d < c or ax == 1: continue
                    q, tr = self.get(c, d); e = q
                    while e + 1 - (e + 1) // ax <= q: e += 1   # min-degree deletion
                    if e < r[0]: r = (e, tr)
            self.memo[a, b] = r
        return self.memo[a, b]
