#!/usr/bin/env python3
"""Validation of encode_root.py.  Usage: validate.py            (small)
       validate.py m n        (planted)
small: brute-force cross-check. For each (m,n) enumerate ALL girth>=8 m x n 0/1 matrices (own cycle test,
  no SAT); for each E and option set, compare 'does one satisfy the options for SOME choice of row 0'
  with the CNF answer.  planted: published witness at ex, see planted()."""
import itertools as it, sys, random
from collections import deque
from pysat.solvers import Cadical153
from encode_root import build

def girth_ok(N, m, n):
    adj = [[m + j for j in range(n) if N[a][j]] for a in range(m)] + [[a for a in range(m) if N[a][j]] for j in range(n)]
    for s in range(m + n):
        d = {s: 0}; par = {s: -1}; q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in d: d[v] = d[u] + 1; par[v] = u; q.append(v)
                elif par[u] != v and d[u] + d[v] + 1 < 8: return False
    return True

def allg(m, n):
    out = []
    def rec(rows):
        if rows and not girth_ok([[r >> j & 1 for j in range(n)] for r in rows], len(rows), n): return
        if len(rows) == m: out.append(tuple(rows)); return
        for r in range((rows[-1] if rows else (1 << n) - 1) + 1): rec(rows + [r])   # sorted rows: fine, all options are perm-invariant
    rec([]); return out

def feats(rows, m, n):
    r = [bin(x).count("1") for x in rows]; c = [sum(x >> j & 1 for x in rows) for j in range(n)]
    e = lambda a, j: rows[a] >> j & 1
    big = 10**6; t = {}
    t[1, 1] = min([r[a] + c[j] for a in range(m) for j in range(n) if e(a, j)] or [big])
    for s in (2, 3):
        t[s, 1] = min([sum(r[a] for a in q) + c[j] for j in range(n) for q in it.combinations(range(m), s) if all(e(a, j) for a in q)] or [big])
        t[1, s] = min([sum(c[j] for j in q) + r[a] for a in range(m) for q in it.combinations(range(n), s) if all(e(a, j) for j in q)] or [big])
    t[2, 2] = min([r[a] + r[b] + c[j] + c[l] for a, b in it.permutations(range(m), 2) for j, l in it.permutations(range(n), 2) if e(a, j) and e(b, j) and e(b, l)] or [big])
    return sum(r), min(r), max(r), min(c), max(c), t, set(r)

def small():
    rnd = random.Random(1); tests = bad = sat = 0
    for m, n in ((3, 3), (3, 4), (4, 3), (4, 4), (4, 5), (5, 4)):
        fs = {repr(f): f for f in (feats(g, m, n) for g in allg(m, n))}.values()
        mx = max(f[0] for f in fs)
        for _ in range(250):
            E = rnd.randint(max(1, mx - 4), mx + 1); kw = {}
            if rnd.random() < .5: kw["rowmin"] = rnd.randint(1, 2)
            if rnd.random() < .5: kw["colmin"] = rnd.randint(1, 2)
            if rnd.random() < .3: kw["rowmax"] = rnd.randint(2, 4)
            if rnd.random() < .3: kw["colmax"] = rnd.randint(2, 4)
            z = rnd.random()
            if z < .5: kw["root"] = rnd.randint(1, 4)
            elif z < .8: kw["rootge"] = rnd.randint(1, 4)
            shapes = {(1, 1): (3, 6), (2, 1): (4, 8), (1, 2): (4, 8), (2, 2): (6, 10), (3, 1): (6, 10), (1, 3): (6, 10)}
            kw["trees"] = [(s, t, rnd.randint(*shapes[s, t])) for s, t in rnd.sample(sorted(shapes), rnd.randint(0, 2))]
            def ok(f):
                e, r0, r1, c0, c1, t, rs = f
                return (e == E and r0 >= kw.get("rowmin", 0) and c0 >= kw.get("colmin", 0) and r1 <= kw.get("rowmax", 99)
                        and c1 <= kw.get("colmax", 99) and all(t[s, u] >= k for s, u, k in kw["trees"])
                        and ("root" not in kw or kw["root"] in rs) and r1 >= kw.get("rootge", 0))
            want = any(map(ok, fs))
            got = Cadical153(bootstrap_with=build(m, n, E, **kw)[1]).solve()
            tests += 1; sat += got; bad += got != want
            if got != want: print("MISMATCH", m, n, E, kw, got, want)
    print("small: tests=%d sat=%d unsat=%d mismatches=%d" % (tests, sat, tests - sat, bad))

def g6(path):
    d = [ord(ch) - 63 for ch in open(path).read().split()[0].replace(">>graph6<<", "")]
    N = d[0]; bits = [v >> (5 - k) & 1 for v in d[1:] for k in range(6)]
    return N, [(i, j) for (j, i), b in zip(((j, i) for j in range(N) for i in range(j)), bits) if b]

def lexmax_fixing_row0(N):
    """sort rows 1.. and all columns to a fixpoint, as in README Lemma S"""
    while True:
        M = [N[0]] + sorted(N[1:], reverse=True)
        M = [list(r) for r in zip(*sorted(zip(*M), reverse=True))]
        if M == N: return N
        N = M

def planted(m, n):
    """witness graph at ex, random relabelling + random orientation-compatible root row: all options set to
    the graph's own features must be satisfiable with x fixed; each option tightened by 1 must be UNSAT."""
    import glob, os
    f, = glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "../../results/bipartite-girth8-rect/certs/*_m%d_n%d_e*.g6" % (m, n)))
    N, ed = g6(f); assert N == m + n
    adj = [[] for _ in range(N)]
    for a, b in ed: adj[a].append(b); adj[b].append(a)
    comps = []; col = {}
    for s in range(N):
        if s in col: continue
        col[s] = 0; q = [s]
        for u in q:
            for v in adj[u]:
                if v not in col: col[v] = 1 - col[u]; q.append(v)
                assert col[v] != col[u]
        comps.append(q)
    for fl in it.product((0, 1), repeat=len(comps)):
        A = [v for q, z in zip(comps, fl) for v in q if col[v] ^ z == 0]
        if len(A) == m: break
    else: raise SystemExit("no bipartition")
    B = [v for v in range(N) if v not in A]; res = []; rnd = random.Random(5)
    M = [[int(b in adj[a]) for b in B] for a in A]
    assert girth_ok(M, m, n)
    for trial in range(2):
        rnd.shuffle(M); M = [list(r) for r in zip(*rnd.sample(list(zip(*M)), n))]
        P = lexmax_fixing_row0([list(r) for r in M])
        E, r0, r1, c0, c1, t, _ = feats([sum(P[a][j] << j for j in range(n)) for a in range(m)], m, n)
        kw = dict(rowmin=r0, rowmax=r1, colmin=c0, colmax=c1, root=sum(P[0]))
        for sh in [None] + sorted(t):
            for up in ((0, 1) if sh else (0,)):
                tr = [(a, b, k + (up if (a, b) == sh else 0)) for (a, b), k in t.items()] if not sh else [sh + (t[sh] + up,)]
                x = [(1 if P[a][j] else -1) * (a * n + j + 1) for a in range(m) for j in range(n)]
                got = Cadical153(bootstrap_with=build(m, n, E, trees=tr, **kw)[1]).solve(assumptions=x)
                res.append(got == (up == 0))
        S = Cadical153(bootstrap_with=build(m, n, E + 1, **kw)[1]); res.append(not S.solve(assumptions=x))
    print("planted (%d,%d) e=%d girth>=8 ok; rowdeg %d-%d coldeg %d-%d; checks %d, failures %d"
          % (m, n, E, r0, r1, c0, c1, len(res), res.count(False)))

if __name__ == "__main__":
    small() if len(sys.argv) < 2 else planted(*map(int, sys.argv[1:]))
