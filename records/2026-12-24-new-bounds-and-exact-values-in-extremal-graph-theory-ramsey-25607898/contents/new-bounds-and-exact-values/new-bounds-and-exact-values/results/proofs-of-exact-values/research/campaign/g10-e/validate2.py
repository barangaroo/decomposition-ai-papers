#!/usr/bin/env python3
"""Validation of enc2.py.  Nothing here is used as a bound.
 A: every witness graph in certs/ is relabelled by the procedure of SOUNDNESS.md, its edges are
    fixed by unit clauses, and the full CNF at E = |edges| must be SAT (tests that no
    constraint group removes the canonical labelling of a real graph).
 P: as A, but with the column profile of the graph; the profile must be listed by enc2.profiles.
 Q: as B, but over all profiles: some profile SAT at ex, every profile UNSAT at ex+1.
 B: cells with m+n <= NMAX, bounds only from smaller cells: SAT at ex (model re-checked by BFS),
    UNSAT at ex+1.   
    Usage: validate2.py A shard k 0 slack | B shard k NMAX slack.  slack >= 0 is added to every bound
    (still true bounds; a further argument 1 switches blocks=True on), which exercises the branches with minimum degree 0 or 1."""
import csv, os, sys
import enc2, ledger
from pysat.solvers import Cadical153
R = ledger.R10
T = {(int(r["m"]), int(r["n"])): (int(r["ex"]), r["cert"]) for r in csv.DictReader(open(R + "/exact_table.csv"))}


def graph6(s):
    d = [ord(c) - 63 for c in s.strip()]
    n = d[0]
    bits = [(v >> (5 - i)) & 1 for v in d[1:] for i in range(6)]
    k, E = 0, []
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                E.append((i, j))
            k += 1
    return n, E


def sides(N, E, m, n):
    adj = [[] for _ in range(N)]
    for a, b in E:
        adj[a].append(b); adj[b].append(a)
    comp, seen = [], {}
    for s in range(N):
        if s in seen: continue
        seen[s] = 0; q = [s]
        for u in q:
            for v in adj[u]:
                if v not in seen: seen[v] = 1 - seen[u]; q.append(v)
                assert seen[v] != seen[u]
        comp.append(([v for v in q if seen[v] == 0], [v for v in q if seen[v] == 1]))
    st = {0: []}
    for c in comp:
        new = {}
        for k, ch in st.items():
            for f in (0, 1): new.setdefault(k + len(c[f]), ch + [f])
        st = new
    ch = st[m]
    A = [v for c, f in zip(comp, ch) for v in c[f]]; B = [v for c, f in zip(comp, ch) for v in c[1 - f]]
    return A, B, adj


def canon(A, B, adj, root):
    """labelling of SOUNDNESS.md: root = max degree row
    (root 'deg') or max (w, degree) (root 'w'), children / grandchildren by degree,
    remaining rows and columns by alternately sorting to a lexicographic fixed point."""
    deg = lambda v: len(adj[v])
    w = lambda a: sum(deg(c) - 1 for c in adj[a])
    r = max(A, key=deg if root == 'deg' else lambda a: (deg(a) >= 2, w(a), deg(a)))
    cols = sorted(adj[r], key=lambda v: (-deg(v), -max([deg(b) for b in adj[v] if b != r] or [0])))
    rows = [r]
    for c in cols: rows += sorted([v for v in adj[c] if v != r], key=lambda v: -deg(v))
    D, s = len(cols), len(rows)
    rest_c = [v for v in B if v not in set(cols)]; rest_r = [v for v in A if v not in set(rows)]
    M = lambda a, j: 1 if j in adj[a] else 0
    while True:
        old = (rest_r[:], rest_c[:])
        rest_c.sort(key=lambda j: [M(a, j) for a in rows + rest_r], reverse=True)
        rest_r.sort(key=lambda a: [M(a, j) for j in cols + rest_c], reverse=True)
        if old == (rest_r, rest_c): break
    return rows + rest_r, cols + rest_c


def girth_ok(m, n, ed):
    adj = [set() for _ in range(m + n)]
    for a, j in ed: adj[a].add(m + j); adj[m + j].add(a)
    for a, j in ed:  # shortest path avoiding the edge must be >= 9
        dist = {a: 0}; q = [a]
        for u in q:
            for v in adj[u]:
                if (u, v) in ((a, m + j), (m + j, a)) or v in dist: continue
                dist[v] = dist[u] + 1; q.append(v)
        if dist.get(m + j, 99) < 9: return False
    return True


def main():
    mode = sys.argv[1]; sh, k = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 2 else (0, 1)
    bad = ok = 0
    slack = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    blocks = len(sys.argv) > 6 and sys.argv[6] == '1'
    low = 0
    cells = sorted(T, key=sum)
    if mode in "AP":
        full = {c: v[0] for c, v in T.items()}
        def U(a, b):
            if a == 1: return b
            if a == 2: return b + 1
            c = [a * b] + [v for (p, q), v in full.items() if p >= a and q >= b]
            for s, nb in ((b, (a, b - 1)), (a, (a - 1, b))):
                nb = (min(nb), max(nb))
                if nb in full:
                    e = full[nb]
                    while (e + 1) - (e + 1) // s <= full[nb]: e += 1
                    c.append(e)
            return min(c)
        for m, n in cells[sh::k]:
            ex, cert = T[m, n]
            N, E = graph6(open(R + "/" + cert).read())
            assert N == m + n and len(E) == ex
            A, B, adj = sides(N, E, m, n)
            for X, Y in ((A, B), (B, A)):
                prof = None
                if mode == "P":
                    prof = {}
                    for v in Y: prof[len(adj[v])] = prof.get(len(adj[v]), 0) + 1
                    clo = max(0, ex - U(len(X), len(Y) - 1) - slack)
                    if ex <= len(X): continue
                    if prof not in enc2.profiles(len(X), len(Y), ex, clo):
                        print("FAIL P profile missing", m, n, prof); bad += 1; continue
                M = enc2.build(len(X), len(Y), ex, lambda a, b: U(a, b) + slack, profile=prof, blocks=blocks)
                low += M.rlo < 2 and M.root == 'w'
                rows, cols = canon(X, Y, adj, M.root)
                S = Cadical153(bootstrap_with=M.enc.clauses)
                un = [M.x[i][j] if cols[j] in adj[rows[i]] else -M.x[i][j] for i in range(len(X)) for j in range(len(Y))]
                r = S.solve(assumptions=un); S.delete()
                ok += r; bad += not r
                if not r: print("FAIL A", m, n, len(X), flush=True)
    elif mode == "Q":
        for m, n in [c for c in cells if sum(c) <= int(sys.argv[4]) and c in ledger.verified()][sh::k]:
            for p, q in {(m, n), (n, m)}:
                for d in (0, 1):
                    L = ledger.Ledger(below=m + n); E = T[m, n][0] + d; UU = lambda a, b: L.U(a, b) + slack
                    if E <= p: continue
                    res = []
                    for prof in enc2.profiles(p, q, E, max(0, E - UU(p, q - 1))):
                        M = enc2.build(p, q, E, UU, profile=prof, blocks=blocks)
                        S = Cadical153(bootstrap_with=M.enc.clauses); r = S.solve(); res.append(r)
                        if r:
                            mo = set(v for v in S.get_model() if 0 < v <= p * q)
                            ed = [(i, j) for i in range(p) for j in range(q) if M.x[i][j] in mo]
                            cd = {}
                            for j in range(q): t = sum(e[1] == j for e in ed); cd[t] = cd.get(t, 0) + 1
                            assert girth_ok(p, q, ed) and len(ed) == E and cd == prof
                        S.delete()
                    good = any(res) == (d == 0); ok += good; bad += not good
                    if not good: print("FAIL Q", p, q, d, res, flush=True)
    else:
        nmax = int(sys.argv[4])
        for m, n in [c for c in cells if sum(c) <= nmax and c in ledger.verified()][sh::k]:
            for p, q in {(m, n), (n, m)}:
                for d in (0, 1):
                    L = ledger.Ledger(below=m + n)
                    M = enc2.build(p, q, T[m, n][0] + d, lambda a, b: L.U(a, b) + slack)
                    low += M.rlo < 2 and M.root == 'w'
                    S = Cadical153(bootstrap_with=M.enc.clauses); r = S.solve()
                    good = r == (d == 0)
                    if r:
                        mo = set(v for v in S.get_model() if 0 < v <= p * q)
                        ed = [(i, j) for i in range(p) for j in range(q) if M.x[i][j] in mo]
                        good = good and girth_ok(p, q, ed) and len(ed) == T[m, n][0]
                    S.delete(); ok += good; bad += not good
                    if not good: print("FAIL B", p, q, d, r, flush=True)
    print("mode", *sys.argv[1:], "ok", ok, "bad", bad, "(root w with rowmin<2:", low, ")", flush=True)


if __name__ == "__main__":
    main()
