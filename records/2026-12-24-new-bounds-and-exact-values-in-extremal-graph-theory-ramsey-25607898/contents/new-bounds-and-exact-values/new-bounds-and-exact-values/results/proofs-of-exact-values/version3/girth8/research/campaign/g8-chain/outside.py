#!/usr/bin/env python3
"""Exact values OUTSIDE exact_table.csv.   outside.report(V, why, mode) is called by chain.py; `outside.py` alone rebuilds the graphs only.
A cell (m,n), 3 <= m <= n, is listed if the proved upper bound equals the edge count of an explicit graph.  Graphs: every table witness (certs/), then repeatedly delete one
vertex of least degree on either side (all choices tied for least degree, at most KEEP graphs per cell).  Each listed graph is re-checked (sides, edges, no C4, no C6).
A pendant vertex added to a graph of a neighbouring cell is tried as well and marked `+pendant`.
"implied by the lists": the value also follows from print: star bound, Afzaly-McKay's totals E(N) and complete lists, min-degree deletion (published() below).  Such cells are NOT new;
our proof only avoids the assumption that the lists are complete.  The remaining cells are not claimed to be new either: no literature search is made here."""
import csv, glob, itertools, os, re
H = os.path.dirname(os.path.abspath(__file__)); G8 = H + "/../../results/bipartite-girth8-rect/"; KEEP = 12
def load(f, m, n):
    b = [ord(c) - 63 for c in open(f).read().split()[0]]; N = b[0]; bits = [x >> (5 - k) & 1 for x in b[1:] for k in range(6)]; adj = [[] for _ in range(N)]; t = 0
    for j in range(N):
        for i in range(j):
            if bits[t]: adj[i].append(j); adj[j].append(i)
            t += 1
    comp = []; seen = set()
    for s in range(N):
        if s in seen: continue
        L = ({s}, set()); q = [(s, 0)]; seen.add(s)
        for u, c in q:
            for v in adj[u]:
                if v not in seen: seen.add(v); L[1 - c].add(v); q.append((v, 1 - c))
        comp.append(L)
    for ch in itertools.product((0, 1), repeat=len(comp)):
        A = sorted(set().union(*[L[c] for L, c in zip(comp, ch)]))
        if len(A) == m: break
    else: raise ValueError(f)
    B = {v: k for k, v in enumerate(v for v in range(N) if v not in set(A))}; return tuple(sum(1 << B[v] for v in adj[u]) for u in A)
def ok(M, m, n, e):
    return len(M) == m and all(x >> n == 0 for x in M) and sum(bin(x).count("1") for x in M) == e and all(bin(x & y).count("1") < 2 for x, y in itertools.combinations(M, 2)) \
        and not any(x & y and y & z and x & z and not x & y & z for x, y, z in itertools.combinations(M, 3))
def transpose(M, n): return tuple(sum((x >> j & 1) << i for i, x in enumerate(M)) for j in range(n))
def drop(M):                                   # delete one least-degree row: all distinct ways
    d = [bin(x).count("1") for x in M]; return {tuple(sorted(M[:i] + M[i + 1:], reverse=True)) for i in range(len(M)) if d[i] == min(d)}
def graphs():
    B = {}                                     # (m,n), m <= n -> (edges, {matrix: origin})
    def put(M, n, o):
        m = len(M)
        if m > n: M, m, n = transpose(M, n), n, m
        if m < 3: return
        e = sum(bin(x).count("1") for x in M); c = B.setdefault((m, n), (e, {}))
        if e > c[0]: B[m, n] = c = (e, {})
        if e == c[0] and len(c[1]) < KEEP: c[1].setdefault(M, o)
    for r in csv.DictReader(open(G8 + "exact_table.csv")): m, n = int(r["m"]), int(r["n"]); put(load(G8 + "certs/" + os.path.basename(r["cert"]), m, n), n, "(%d;%d)" % (m, n))
    top = max(map(sum, B))
    for N in range(top, 6, -1):
        for m, n in [c for c in B if sum(c) == N]:
            for M, o in list(B[m, n][1].items()):
                for X in drop(M): put(X, n, o)
                for X in drop(transpose(M, n)): put(X, m, o)
    P = {}
    for (m, n), (e, g) in B.items():           # one pendant vertex on either side
        M, o = next(iter(g.items()))
        for X, nn in ((M + (1,), n), ((M[0] | 1 << n,) + M[1:], n + 1)):
            a, b = min(len(X), nn), max(len(X), nn)
            if e + 1 > B.get((a, b), (0,))[0] and e + 1 > P.get((a, b), (0,))[0]: P[a, b] = (e + 1, {X if len(X) <= nn else transpose(X, nn): o + "+pendant"})
    B.update(P); return B
def published():
    """bounds that follow from print: star bound; Afzaly-McKay's total E(N), and E(N)-1 when their list for N is complete (unmarked) and has no graph with these sides
    (the argument of exact_table.csv, step 1); then min-degree deletion.  Marks other than '-' ("some", "maybe") mean the list is not known to be complete."""
    E = {}; U = {}
    for a, b, mark, s in re.findall(r"^\s+N=\s*(\d+)\s+E=\s*(\d+)\s+mark=(\S+).*?achievable=\[([\d, ]*)\]", open(G8 + "verification/VERIFY_independent.txt").read(), re.M): E[int(a)] = int(b), mark == "-", {int(x) for x in s.split(",") if x.strip()}
    assert len(E) == 61
    def u(m, n):
        if min(m, n) <= 0: return 0
        if m > n: m, n = n, m
        if (m, n) not in U:
            b = min(n + m * m // 4, m + n * n // 4)
            if m + n in E: e, full, sides = E[m + n]; b = min(b, e - 1 if full and m not in sides else e)
            for p, k in ((u(m - 1, n), m), (u(m, n - 1), n)):          # largest e with e - floor(e/k) <= p
                if k == 1: continue
                e = p
                while e + 1 - (e + 1) // k <= p: e += 1
                b = min(b, e)
            U[m, n] = b
        return U[m, n]
    return u
def one_line(c, table):
    """does min-degree deletion from the TABLE value of a neighbouring smaller cell already give the table value of c?  Returns the neighbour or None"""
    m, n = c; e = table[c] + 1
    for a, k in (((m, n - 1), n), ((m - 1, n), m)):
        a = min(a), max(a)
        if a in table and e - e // k > table[a]: return a
    return None
def report(V, why, table, mode, out=None, B=None, u=None):
    B = B or graphs(); u = u or published(); new, old = [], []
    for c in sorted(B, key=lambda c: (sum(c), c)):
        e, g = B[c]
        if c in table or c not in V: continue
        assert V[c] >= e, ("bound below a graph", c, V[c], e)
        if V[c] == e: M, o = next(iter(g.items())); assert ok(M, *c, e), c; (new if u(*c) > e else old).append((c, e, u(*c), why[c][0], o, M))
    show = lambda L: " ".join("(%d,%d)=%d" % (*c, e) for c, e, *_ in L)
    print("outside the table, %s: %d exact values proved. Not implied by the lists (NOT a novelty claim): %d; m >= 15: %s\n    m <= 14: %s\n    implied by the lists, m >= 15: %s\n    implied by the lists, m <= 14: %d cells" % (mode, len(new) + len(old), len(new), show([x for x in new if x[0][0] >= 15]) or "-", show([x for x in new if x[0][0] < 15]) or "-", show([x for x in old if x[0][0] >= 15]) or "-", sum(x[0][0] < 15 for x in old)))
    if out:
        for c, e, p, r, o, M in new + old: out.writerow([mode, *c, e, p, "no" if p > e else "yes", r, o, " ".join("%x" % x for x in M)])
    return new
if __name__ == "__main__": B = graphs(); print(len(B), "cells with a graph;", {c: B[c][0] for c in ((15, 21), (16, 24), (19, 27), (21, 27), (21, 31), (21, 32), (21, 33), (23, 25))})
