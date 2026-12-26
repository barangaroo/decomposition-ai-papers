#!/usr/bin/env python3
"""Lemma W: exact counting certificates for degree data (README.md). Used for cells with all block sizes >= 3 and some block of size > 3.

Class of a point: (d, b), d = degree, b = 1 iff the point lies on a block of size > 3 ("big"). Unknowns (all >= 0 integers):
  N[x] = number of points of class x;   B[s,T] = number of blocks of size s whose points have the multiset T of classes.
Rows of the system, each lb <= row <= ub, valid for every graph of the cell with block sizes D:
  points:    sum N = m;   sum d N = e;   for each size s: sum_T B[s,T] = number of blocks of size s
  incid(x):  sum_T (multiplicity of x in T) B = d(x) N[x]
  reach(x):  Lemma N summed over class x: sum_T mult(x,T) (sum of d-1 over the other points of T) B <= (n - d(x)) N[x]
  big(x):    b = 1: incidences of x with big blocks >= N[x]
  path(i,j,l): from the cut (i,j,l,0) with i = l: a point q of class (j',0), j' <= j, has at most one collinear point of class (<= i, 0)
  deg(d):    N[d,0] + N[d,1] = number of points of degree d in the multiset R
  over(w):   blocks of maximum size with degree sum > w; = 0 for w = degree sum of the root block (choice of the root)
  known(P):  number of blocks matching pattern P >= number of tree blocks with this pattern
Types T excluded outright: pairs forbidden by Lemma G; class (i,0) forbidden by the one-point cut; blocks with negative deficit (Lemma E).
A certificate is an integer vector y over the rows. For any solution v:  L := sum_{y>0} y lb + sum_{y<0} y ub <= sum_i y_i row_i(v) = r.v
<= sum_j max(r_j,0) U_j with U_j an upper bound of v_j (n for blocks, m for points). If L exceeds the right side there is no solution. All integers."""
import itertools
from collections import Counter
from itertools import combinations_with_replacement as cwr
import numpy as np

INF = 10 ** 7


class Counting:
    def __init__(self, cell, D):
        self.cell, self.D = cell, D; m, n, e = cell.m, cell.n, cell.e
        assert min(D) >= 3 and max(D) > 3
        self.lo, self.dm = max(cell.low(D)[0], 1), cell.dmax(D)
        cuts = cell.pair_cuts(D); two = [t for t in cuts if len(t) == 3 and t[2] == 0]
        one = max([t[0] for t in cuts if len(t) == 2 and t[1] == 0], default=0)
        cut = lambda u, v: any(u <= i and v <= j or v <= i and u <= j for i, j, _ in two)
        self.cls = cls = [(d, b) for d in range(self.lo, self.dm + 1) for b in (0, 1) if b or d > one]
        sizes = Counter(D); V = [("N", x) for x in cls]
        for T in cwr(cls, 3):
            if any(cut(a[0], b[0]) and not a[1] and not b[1] for a, b in itertools.combinations(T, 2)): continue
            if sum(2 * d + b for d, b in T) > m + 3: continue               # coll(p) >= 2d + 1 if p is on a big block; deficit >= 0
            V.append((3, T))
        for s in sizes:
            if s > 3:
                for T in cwr([x for x in cls if x[1]], s):
                    if sum(2 * d for d, b in T) + s * (s - 3) <= m - 2 * s + s * s: V.append((s, T))
        self.V = V; self.U = np.array([m if v[0] == "N" else n for v in V], dtype=object)
        ix = {v: i for i, v in enumerate(V)}; rows, lb, ub = [], [], []

        def add(f, l, u): rows.append([f(v) for v in V]); lb.append(l); ub.append(u)
        isN = lambda v: v[0] == "N"
        add(lambda v: int(isN(v)), m, m)
        add(lambda v: v[1][0] if isN(v) else 0, e, e)
        for s in sorted(sizes): add(lambda v: int(v[0] == s), sizes[s], sizes[s])
        for x in cls:
            other = lambda T: sum(y[0] - 1 for y in T) - (x[0] - 1)
            add(lambda v: (-x[0] if v[1] == x else 0) if isN(v) else v[1].count(x), 0, 0)
            add(lambda v: (-(n - x[0]) if v[1] == x else 0) if isN(v) else v[1].count(x) * other(v[1]), -INF, 0)
            if x[1]: add(lambda v: (-1 if v[1] == x else 0) if isN(v) else (v[1].count(x) if v[0] > 3 else 0), 0, INF)
        for i, j, l, c in (t for t in cuts if len(t) == 4):
            if c == 0 and i == l:
                for x in cls:
                    if x[1] == 0 and x[0] <= j:
                        add(lambda v: (-1 if v[1] == x else 0) if isN(v) else v[1].count(x) * (sum(y[1] == 0 and y[0] <= i for y in v[1]) - (x[0] <= i)), -INF, 0)
        self.deg0 = len(rows)
        for d in range(self.lo, self.dm + 1): add(lambda v: int(isN(v) and v[1][0] == d), None, None)
        self.top = max(D); self.over0 = len(rows); self.over = list(range(self.top * self.lo, self.top * self.dm))
        for w in self.over: add(lambda v: int(v[0] == self.top and sum(y[0] for y in v[1]) > w), 0, INF)
        self.known0 = len(rows); self.pat = {}
        # patterns: (3, dq, d1>=d2): block of size 3 with a point of class (dq,1) and further points of degrees d1,d2 (any flag);  (s, degrees): big block
        for dq in range(self.lo, self.dm + 1):
            for d1 in range(self.lo, self.dm + 1):
                for d2 in range(self.lo, d1 + 1):
                    def f(v):
                        if v[0] != 3: return 0
                        return int(any(v[1][a] == (dq, 1) and sorted((v[1][b][0], v[1][c][0])) == [d2, d1] for a, b, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1))))
                    self.pat[3, dq, d1, d2] = len(rows); add(f, 0, INF)
        for s in sizes:
            if s > 3:
                for T in cwr(range(self.dm, self.lo - 1, -1), s):
                    self.pat[(s,) + T] = len(rows); add(lambda v: int(v[0] == s and tuple(sorted((y[0] for y in v[1]), reverse=True)) == T), 0, INF)
        self.A = np.array(rows, dtype=object); self.lb0, self.ub0 = lb, ub
        self.Af = self.A.astype(float); self.pool = []; self.poolr = []; self.hits = Counter()

    def bounds(self, R, known):
        """R = Counter of degrees; known = Counter of patterns"""
        lb, ub = list(self.lb0), list(self.ub0)
        for i, d in enumerate(range(self.lo, self.dm + 1)): lb[self.deg0 + i] = ub[self.deg0 + i] = R.get(d, 0)
        for P, k in known.items():
            if P not in self.pat: return None        # degree outside [lo,dm]: impossible
            lb[self.pat[P]] = k
        roots = [sum(P[1:]) for P in known if P[0] == self.top]      # the root is a tree block of maximum size, and has the largest sum
        if roots and max(roots) in self.over: ub[self.over0 + self.over.index(max(roots))] = 0
        return lb, ub

    def value(self, y, cap, b):
        """exact: > 0 proves infeasibility. cap = sum_j max(r_j,0) U_j"""
        lb, ub = b
        return sum(int(v) * (lb[i] if v > 0 else ub[i]) for i, v in enumerate(y) if v) - cap

    def cap(self, y):
        r = np.dot(np.array(y, dtype=object), self.A)
        return int(sum(max(a, 0) * u for a, u in zip(r, self.U)))

    def refuted(self, R, known, search=True):
        """index of a pool certificate that proves infeasibility (searching a new one by LP if necessary), or None"""
        b = self.bounds(R, known)
        if b is None: return -1
        if self.pool:                               # fast float screening, then the exact test
            if len(self.poolr) != len(self.pool):
                Y = np.array([y for y, _ in self.pool], float); self.poolr = list(range(len(self.pool)))
                self.Yp, self.Yn, self.cp = np.maximum(Y, 0), np.minimum(Y, 0), np.array([c for _, c in self.pool], float)
            for i in np.nonzero(self.Yp @ np.array(b[0], float) + self.Yn @ np.array(b[1], float) - self.cp > 0)[0]:
                if self.value(*self.pool[i], b) > 0: self.hits[int(i)] += 1; return int(i)
        if not search: return None
        from scipy.optimize import linprog
        lb, ub = np.array(b[0], float), np.array(b[1], float); q, nv = self.Af.shape
        use = [(i, 1) for i in range(q) if lb[i] > -INF and not (lb[i] == 0 and (self.A[i] >= 0).all())] + [(i, -1) for i in range(q) if ub[i] < INF]
        G = np.array([-s * self.Af[i] for i, s in use]); h = np.array([-lb[i] if s > 0 else ub[i] for i, s in use])
        k = len(use); res = linprog(np.r_[np.zeros(nv), np.ones(k)], A_ub=np.hstack([G, -np.eye(k)]), b_ub=h, bounds=(0, None), method="highs")
        if res.status != 0 or res.fun < 1e-6: return None
        y = [0] * q
        for (i, s), v in zip(use, res.ineqlin.marginals): y[i] += s * -v
        for scale in (60, 5040, 10 ** 6):
            z = [int(round(v * scale)) for v in y]; c = self.cap(z)
            if self.value(z, c, b) > 0:
                self.pool.append((z, c)); self.hits[len(self.pool) - 1] = 1; return len(self.pool) - 1
        return None
