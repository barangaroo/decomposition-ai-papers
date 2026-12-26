#!/usr/bin/env python3
"""Cover and hash check for a cell run with run_w.py. Usage: check_w.py m n e [--nohash]
1. Walks the case tree again (cases.py, wcases.py). At each node dropped by Lemma W the integer certificate is verified by verify() below, which builds every
   needed row from the definitions on its own, in exact integer arithmetic, and does not use the matrix of lpcut.py.
2. Every full cube of the walk must be a VERIFIED leaf.  3. Every CNF is regenerated and its sha256 compared."""
import hashlib, itertools, sys
from collections import Counter
from multiprocessing import Pool
from cases import Cell, seqs
from encode_block import cnf_text, layout
from lpcut import Counting, INF
from wcases import full
from run_cell import fD, ft, fc, H


def combos(cls, s): return itertools.combinations_with_replacement(cls, s)


class Exact:
    """own construction of variables and rows; a row is (function of a variable, lb, ub), named by a key"""
    def __init__(self, cell, D):
        m, n, e = cell.m, cell.n, cell.e; self.m, self.n = m, n
        cuts = cell.pair_cuts(D); self.lo = lo = max(cell.rowmin, 1); self.dm = dm = cell.dmax(D)
        pair = {(i, j) for i, j, c in [t for t in cuts if len(t) == 3] if c == 0}; single = [t[0] for t in cuts if len(t) == 2 and t[1] == 0]
        self.cls = [(d, b) for d in range(lo, dm + 1) for b in (0, 1) if b == 1 or all(d > i for i in single)]
        banned = lambda p, q: p[1] == q[1] == 0 and any((p[0] <= i and q[0] <= j) or (q[0] <= i and p[0] <= j) for i, j in pair)
        self.vars = [("N", x) for x in self.cls]
        for s in sorted(set(D)):
            for T in combos(self.cls, s):
                if s > 3 and any(b == 0 for _, b in T): continue
                if s == 3 and any(banned(p, q) for p, q in itertools.combinations(T, 2)): continue
                least = sum(2 * d + (s - 3 if s > 3 else b) for d, b in T)          # least possible sum of coll
                if s + least - s * (s - 1) > m: continue
                self.vars.append((s, T))
        self.path = [(i, j) for i, j, l, c in [t for t in cuts if len(t) == 4] if c == 0 and i == l]; self.D = Counter(D); self.e = e

    def total(self, key, v):
        """value of row `key` on the unit vector of variable v"""
        s, T = v; k = key[0]
        if s == "N":
            d, b = T
            return {"points": 1, "ones": d, "size": 0, "incid": -d if key[1:] == (T,) else 0, "reach": -(self.n - d) if key[1:] == (T,) else 0,
                    "big": -1 if key[1:] == (T,) else 0, "path": -1 if key[1:2] == (T,) else 0, "deg": int(key[1:] == (d,)), "known": 0, "over": 0}[k]
        if k in ("points", "ones", "deg"): return 0
        if k == "over": return int(s == max(self.D) and sum(d for d, _ in T) > key[1])
        if k == "size": return int(key[1] == s)
        if k == "incid": return T.count(key[1])
        if k == "reach": return sum(sum(d - 1 for d, _ in T) - (x[0] - 1) for x in T if x == key[1])
        if k == "big": return T.count(key[1]) if s > 3 else 0
        if k == "path":
            c = 0
            for a, x in enumerate(T):
                if x == key[1]: c += sum(1 for b, y in enumerate(T) if b != a and y[1] == 0 and y[0] <= key[2])
            return c
        P = key[1]                                      # known
        if P[0] == 3: return int(s == 3 and any(T[a] == (P[1], 1) and sorted([T[b][0] for b in range(3) if b != a]) == sorted(P[2:]) for a in range(3)))
        return int(s == P[0] and sorted(d for d, _ in T) == sorted(P[1:]))

    def keys(self, K):
        """names of the rows of lpcut.Counting, in its order"""
        out = [("points",), ("ones",)] + [("size", s) for s in sorted(self.D)]
        for x in self.cls: out += [("incid", x), ("reach", x)] + ([("big", x)] if x[1] else [])
        for i, j in self.path: out += [("path", x, i) for x in self.cls if x[1] == 0 and x[0] <= j]
        out += [("deg", d) for d in range(self.lo, self.dm + 1)]
        out += [("over", w) for w in range(max(self.D) * self.lo, max(self.D) * self.dm)]
        return out + [("known", P) for P, _ in sorted(K.pat.items(), key=lambda t: t[1])]

    def rng(self, key, R, known):
        k = key[0]
        if k == "points": return self.m, self.m
        if k == "ones": return self.e, self.e
        if k == "size": return self.D[key[1]], self.D[key[1]]
        if k == "incid": return 0, 0
        if k in ("reach", "path"): return None, 0
        if k == "big": return 0, None
        if k == "over":                                 # no block of maximum size has a larger degree sum than the root, whose pattern is in `known`
            root = [sum(P[1:]) for P in known if P[0] == max(self.D)]
            return 0, (0 if root and key[1] >= max(root) else None)
        if k == "deg": return R.get(key[1], 0), R.get(key[1], 0)
        return known.get(key[1], 0), None


def verify(X, keys, y, R, known, cache):
    if any(P not in dict.fromkeys(k[1] for k in keys if k[0] == "known") for P in known): return False
    L = 0
    for c, k in zip(y, keys):
        if c:
            lo, hi = X.rng(k, R, known); b = lo if c > 0 else hi
            if b is None: return False
            L += c * b
    t = tuple(y)
    if t not in cache:
        cache[t] = sum(max(0, sum(c * X.total(k, v) for c, k in zip(y, keys) if c)) * (X.m if v[0] == "N" else X.n) for v in X.vars)
    return L > cache[t]


def h(a): return hashlib.sha256(cnf_text(*a).encode()).hexdigest()


def job(a):
    (m, n, e), D, t = a; cell = Cell(m, n, e); r = cell.root(D); K = Counting(cell, D); X = Exact(cell, D); keys = X.keys(K); cache = {}; stat = Counter()
    assert len(keys) == len(K.A)
    orig = K.refuted

    def checked(R, known, search=True):
        i = orig(R, known, search)
        if i is None: return None
        if i == -1:                                    # a degree outside [lo, dmax]
            assert any(d < K.lo or d > K.dm for P in known for d in P[1:]); stat["range"] += 1; return i
        assert verify(X, keys, K.pool[i][0], R, known, cache), "bad certificate"
        stat["certified drops"] += 1; return i
    K.refuted = checked
    cubes = []
    for R in seqs(m, e, K.lo, K.dm):
        if not cell.multi(D, R): stat["multisets by M"] += 1; continue
        if K.refuted(Counter(R), {}) is not None: stat["multisets by W"] += 1; continue
        cubes += list(full(cell, K, D, r, t, R))
    return D, r, t, cubes, stat


if __name__ == "__main__":
    m, n, e = map(int, sys.argv[1:4]); cell = Cell(m, n, e); path = H + "leaves/%d_%d_%d.tsv" % (m, n, e)
    rows = [l.rstrip("\n").split("\t") for l in open(path)]; leaf = {tuple(r[:4]): r for r in rows if r[7] == "VERIFIED"}; assert len(leaf) == len(rows)
    J = [((m, n, e), D, t) for D in cell.block_seqs() for t in cell.types(D, cell.root(D))]; used, miss, stat = [], [], Counter()
    with Pool(4) as p:
        for D, r, t, cubes, st in p.imap_unordered(job, J, chunksize=1):
            stat += st
            for q in cubes: (used if (fD(D), str(r), ft(t), fc(q)) in leaf else miss).append((D, r, t, q))
        print("root types", len(J), "full cubes", len(used) + len(miss), "leaves used", len(used), "of", len(leaf), "uncovered", len(miss), miss[:2], dict(stat), flush=True)
        bad = 0
        if "--nohash" not in sys.argv:
            hs = p.map(h, [(m, D, r, t, cell.low(D), q, cell.pair_cuts(D)) for D, r, t, q in used], chunksize=4)
            bad = sum(a != leaf[fD(D), str(r), ft(t), fc(q)][4] for a, (D, r, t, q) in zip(hs, used)); print("CNF hashes regenerated", len(hs), "bad", bad)
    print("ledger sha256", hashlib.sha256(open(path, "rb").read()).hexdigest())
    print("COVER OK" if not miss and not bad else "NOT COVERED")
