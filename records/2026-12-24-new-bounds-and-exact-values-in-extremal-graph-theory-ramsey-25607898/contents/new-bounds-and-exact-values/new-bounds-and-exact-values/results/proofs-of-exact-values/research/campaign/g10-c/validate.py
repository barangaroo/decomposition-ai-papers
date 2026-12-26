#!/usr/bin/env python3
"""Tests of encode_col.py / profiles.py.  Usage: validate.py complete|certs|free|small [seed]

complete : random girth>=10 graphs (greedy, sizes 2,3 and optionally one big column) are
           relabelled exactly as in Lemma 4; the CNF for their (w0,t0) must be satisfiable
           with g fixed to the graph.  Tests that no clause cuts off a real graph.
certs    : the same for the certificate graphs of ../../results/bipartite-girth10-rect/certs
           (near-extremal, so the budget of Lemma 2 is nearly tight).
free     : solves at E = ex, which must be SAT with a decoded graph of girth >= 10.
small    : for all small (m,n,E,big): union over cases() SAT  <=>  the OLD encoder
           (encode.py, --nosym, exact E) with the column sizes fixed is SAT.
"""
import glob
import itertools
import os
import random
import re
import sys
from collections import deque

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

import encode_col as ec
from profiles import profiles

HERE = os.path.dirname(os.path.abspath(__file__))
OLD = os.path.join(HERE, "../../results/bipartite-girth10-rect")
sys.path.insert(0, os.path.join(OLD, "certify"))
import encode as old  # noqa: E402


def girth(m, cols):
    """girth of the bipartite graph with rows 0..m-1 and the given columns (BFS)."""
    adj = [[] for _ in range(m + len(cols))]
    for j, c in enumerate(cols):
        for r in c:
            adj[r].append(m + j)
            adj[m + j].append(r)
    best = 10 ** 9
    for s in range(len(adj)):
        dist, par, q = {s: 0}, {s: -1}, deque([s])
        while q:
            v = q.popleft()
            for w in adj[v]:
                if w not in dist:
                    dist[w], par[w] = dist[v] + 1, v
                    q.append(w)
                elif par[v] != w:
                    best = min(best, dist[v] + dist[w] + 1)
    return best


def relabel(m, cols, big):
    """order (list of old labels) as in the proof of Lemma 4, with (w0,t0)."""
    N = {a: set() for a in range(m)}
    for c in cols:
        for a in c:
            N[a] |= set(c) - {a}
    L = next((set(c) for c in cols if len(c) == big), None) if big else set()
    root = max(L if big else range(m), key=lambda a: len(N[a]))
    first = [a for a in L if a != root]
    out = [sorted(set(c) - {root}) for c in cols if root in c and set(c) != L]
    pairs = [p for p in out if len(p) == 2]
    nb = first + [v for p in pairs for v in p] + [v for p in out if len(p) == 1 for v in p]
    rest = [v for v in range(m) if v != root and v not in nb]

    def parent(v):
        ps = [i for i, u in enumerate(nb) if v in N[u]]
        assert len(ps) <= 1
        return ps[0] if ps else len(nb)
    rest.sort(key=parent)
    return [root] + nb + rest, len(nb), len(pairs), N


def check_complete(m, cols, tag):
    sizes = [len(c) for c in cols]
    bigs = [s for s in sizes if s > 3]
    if len(bigs) > 1 or min(sizes) < 2:
        return False
    big = bigs[0] if bigs else 0
    n, E = len(cols), sum(sizes)
    assert girth(m, cols) >= 10
    want = {s: sizes.count(s) for s in set(sizes)}
    assert any(p[0] == want for p in profiles(m, n, E)), ("profile excluded", tag, want)
    order, w0, t0, N = relabel(m, cols, big)
    assert (w0, t0) in ec.cases(m, n, E, big), ("case missing", tag, w0, t0)
    enc, g = ec.build(m, n, E, big, w0, t0)
    ass = [g[i, j] if order[j] in N[order[i]] else -g[i, j]
           for i, j in itertools.combinations(range(m), 2)]
    with Solver("cadical153", bootstrap_with=enc.clauses) as s:
        assert s.solve(assumptions=ass), ("CNF rejects a real graph", tag, m, cols)
    return True


def random_graph(rng, m, big, p3):
    cols = []

    def dist_ok(c, cols):
        """a cycle through a new column uses two of its rows: they must be at distance >= 8,
        i.e. >= 4 column steps apart"""
        for a in c:
            reach = {a}
            for _ in range(3):
                reach = reach.union(*[d for d in cols if reach & set(d)])
            if any(b in reach for b in c if b != a):
                return False
        return True

    if big:
        cols.append(sorted(rng.sample(range(m), big)))
    cand = list(itertools.combinations(range(m), 3))
    rng.shuffle(cand)
    for c in cand[:60]:
        if rng.random() < p3 and dist_ok(list(c), cols):
            cols.append(list(c))
    cand = list(itertools.combinations(range(m), 2))
    rng.shuffle(cand)
    keep = rng.choice((0.6, 1, 1, 1))
    for c in cand:
        if rng.random() < keep and dist_ok(list(c), cols):
            cols.append(list(c))
    return cols


def decode_g6(line):
    d = [ord(ch) - 63 for ch in line.strip()]
    n, bits = d[0], [(v >> (5 - i)) & 1 for v in d[1:] for i in range(6)]
    k, edges = 0, []
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def cert_cols(m, n):
    """columns of the certificate for (m,n); every 2-colouring with sides (m,n) is tried"""
    f = glob.glob(os.path.join(OLD, "certs", "*_m%d_n%d_e*.g6" % (m, n)))[0]
    N, edges = decode_g6(open(f).read().split("\n")[0])
    E = int(re.search(r"_e(\d+)", f).group(1))
    assert N == m + n and len(edges) == E
    adj = [[] for _ in range(N)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    comps, seen = [], set()
    for s in range(N):
        if s in seen:
            continue
        col, st = {s: 0}, [s]
        while st:
            v = st.pop()
            for w in adj[v]:
                if w not in col:
                    col[w] = 1 - col[v]
                    st.append(w)
                assert col[w] != col[v]
        seen |= set(col)
        comps.append(col)
    for flips in itertools.product((0, 1), repeat=len(comps)):
        rows = [v for c, f_ in zip(comps, flips) for v in c if c[v] == f_]
        if len(rows) == m:
            idx = {v: i for i, v in enumerate(sorted(rows))}
            return E, [sorted(idx[r] for r in adj[v]) for v in range(N) if v not in idx]
    raise AssertionError("no bipartition")


def decode_model(m, big, g, model):
    pos = set(l for l in model if l > 0)
    e = {p for p in itertools.combinations(range(m), 2) if g[p] in pos}
    cols = [list(range(big))] if big else []
    used = set(itertools.combinations(range(big), 2))
    for t in itertools.combinations(range(m), 3):
        ps = set(itertools.combinations(t, 2))
        if ps <= e and not ps <= used and not set(t) <= set(range(big)):
            assert not ps & used
            used |= ps
            cols.append(list(t))
    return cols + [list(p) for p in e - used]


def solve_new(m, n, E, big, sym=True):
    for w0, t0 in ec.cases(m, n, E, big) if sym else [(0, 0)]:
        enc, g = ec.build(m, n, E, big, w0, t0, sym)
        with Solver("cadical153", bootstrap_with=enc.clauses) as s:
            if s.solve():
                cols = decode_model(m, big, g, s.get_model())
                assert len(cols) == n and sum(map(len, cols)) == E and girth(m, cols) >= 10
                return True
    return False


def solve_old(m, n, sizes):
    enc, x = old.build(m, n, sum(sizes), "none", exact=True)
    for j, s in enumerate(sizes):
        c = CardEnc.equals(lits=[x[a][j] for a in range(m)], bound=s, top_id=enc.nv,
                           encoding=EncType.seqcounter)
        enc.nv = max(enc.nv, c.nv)
        enc.clauses.extend(c.clauses)
    with Solver("cadical153", bootstrap_with=enc.clauses) as s:
        return s.solve()


def main():
    mode, seed = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 0
    rng = random.Random(seed)
    if mode == "complete":
        k = 0
        for i in range(60):
            m = rng.randint(6, 20)
            big = rng.choice((0, 0, 4, 4, 5, 6))
            cols = random_graph(rng, m, big if big <= m else 0, rng.choice((0, .3, 1)))
            k += check_complete(m, cols, i)
        print("complete seed=%d: %d random graphs accepted, 0 rejected" % (seed, k))
    elif mode == "certs":
        for m, n in ((18, 26), (18, 27), (19, 25), (19, 26), (19, 27), (19, 28), (20, 25),
                     (20, 26), (20, 27), (20, 28), (20, 29), (20, 30), (17, 28), (16, 26)):
            E, cols = cert_cols(m, n)
            print((m, n), "ex", E, "girth", girth(m, cols), "column sizes",
                  {s: [len(c) for c in cols].count(s) for s in sorted(set(map(len, cols)))},
                  "| graph accepted by CNF:", check_complete(m, cols, (m, n)) or
                  "n/a (a column of size 1)", flush=True)
    elif mode == "free":
        # E = ex: the profile "big=0" must be SAT, and the decoded graph is checked
        m, n, E = [(19, 26, 60), (20, 26, 62), (18, 26, 58), (20, 25, 60), (19, 25, 58),
                   (20, 30, 67), (20, 29, 66), (18, 27, 59)][seed]
        print("free solve", (m, n, E), "SAT" if solve_new(m, n, E, 0) else "UNSAT", flush=True)
    elif mode == "small":
        cnt = {True: 0, False: 0}
        lo, hi = (4, 6) if seed == 0 else (seed, seed)
        for m in range(lo, hi + 1):
            for big in (0, 4, 5):
                if big > m:
                    continue
                for t3 in range(0, 5):
                    prev = True
                    for t2 in range(0, 15):
                        n = t2 + t3 + (1 if big else 0)
                        sizes = [big] * (1 if big else 0) + [3] * t3 + [2] * t2
                        if n == 0:
                            continue
                        E = sum(sizes)
                        a = solve_new(m, n, E, big)
                        b = solve_old(m, n, sizes)
                        assert a == b, (m, n, sizes, a, b)
                        if m <= 6:
                            assert solve_new(m, n, E, big, sym=False) == b
                        kept = any(p[0] == {s: sizes.count(s) for s in set(sizes)}
                                   for p in profiles(m, n, E))
                        assert kept or not b, ("profile wrongly excluded", m, sizes)
                        cnt[b] += 1
                        if not b and not prev:
                            break
                        prev = b
        print("small m=%d..%d: %d SAT and %d UNSAT profiles, all agree" % (lo, hi, cnt[True], cnt[False]))


if __name__ == "__main__":
    main()
