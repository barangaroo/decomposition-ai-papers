#!/usr/bin/env python3
"""Validation of encode_root.py (solver answers only, via pysat; no proofs).
A. exhaustive: for all m x n with m*n<=20 (m,n<=6), every k and R in 0..3, the disjunction of the subcase CNFs
   is SAT iff a brute-force scan of all 2^(mn) matrices finds a girth>=8 matrix with k ones and row sums >= R.
   Every model is decoded and checked.
B. certificates: each known extremal graph in ../../results/bipartite-girth8-rect/certs (and random subgraphs of it)
   is put in root form; its type must be in the subcase list and that subcase CNF must be SAT.
"""
import sys, os, itertools, random, glob
from pysat.solvers import Cadical153
from encode_root import *
import numpy as np


def girth_ok(M):
    """no C4/C6, by definition, on a list of row sets"""
    for a, b in itertools.combinations(M, 2):
        if len(a & b) > 1: return False
    for a, b, c in itertools.combinations(M, 3):
        ab, bc, ac = a & b, b & c, a & c
        if ab and bc and ac and not (a & b & c): return False
    return True


def solve(m, n, k, R, S, t, g):
    top, cl, x = build(m, n, k, R, S, t, g)
    nv, c2, mp = simplify(top, cl)
    with Cadical153(bootstrap_with=c2) as s:
        if not s.solve(): return None
        mod = set(l for l in s.get_model() if l > 0)
    val = lambda v: mp[v] if isinstance(mp.get(v, False), bool) and v in mp else (mp[v] in mod if v in mp else False)
    M = [set(j for j in range(n) if val(x[a][j])) for a in range(m)]
    assert girth_ok(M) and sum(map(len, M)) == k and min(map(len, M)) >= R, (m, n, k, R, S, t, g, M)
    return M


def brute(m, n):
    """set of (k, min row sum) of girth>=8 matrices, row by row"""
    masks = [frozenset(j for j in range(n) if u >> j & 1) for u in range(1 << n)]
    res = set()

    def rec(rows, start):
        if len(rows) == m:
            res.add((sum(map(len, rows)), min(map(len, rows)))); return
        for u in range(start, len(masks)):
            r = masks[u]
            if any(len(r & a) > 1 for a in rows): continue
            if any((r & a) and (r & b) and (a & b) and not (r & a & b) for a, b in itertools.combinations(rows, 2)): continue
            rec(rows + [r], u)
    rec([], 0)
    return res


def types(M, n):
    """all admissible root types of a graph (list of row sets), computed from the definitions"""
    m = len(M)
    cols = [frozenset(a for a in range(m) if j in M[a]) for j in range(n)]
    S = [len(set(b for j in M[a] for b in cols[j]) - {a}) for a in range(m)]
    mx = max(S); d = max(len(M[a]) for a in range(m) if S[a] == mx)
    out = set()
    for r in range(m):
        if S[r] == mx and len(M[r]) == d:
            br = sorted((tuple(sorted((len(M[b]) - 1 for b in cols[j] if b != r), reverse=True)) for j in M[r]),
                        key=lambda b: (len(b), b), reverse=True)
            out.add((mx, tuple(map(len, br)), tuple(v for b in br for v in b)))
    return out


def partA():
    n_ok = 0
    for m in range(2, 7):
        for n in range(2, 7):
            if m * n > (20 if len(sys.argv) < 3 else int(sys.argv[2])): continue
            res = brute(m, n)
            for R in range(0, 4):
                for k in range(max(1, m * R), n + m * m // 4 + 2):
                    truth = any(kk == k and mr >= R for kk, mr in res)
                    got = any(solve(m, n, k, R, *c) is not None for c in subcases(m, n, k, R))
                    assert truth == got, (m, n, k, R, truth, got)
                    n_ok += 1
            print("A", m, n, "ex", max(res)[0], "ok", flush=True)
    print("A: levels compared", n_ok)


def partB():
    import csv
    base = "../../results/bipartite-girth8-rect/"
    random.seed(7); cnt = 0
    for row in csv.DictReader(open(base + "exact_table.csv")):
        m, n, ex = int(row["m"]), int(row["n"]), int(row["ex"])
        if m > 16 or n > 23 or m < 6: continue
        E = load(base + "certs/" + os.path.basename(row["cert"]), m, n)
        assert len(E) == ex
        for trans in ((0, 1) if n <= 17 else (0,)):   # long type lists for tall transposes
            mm, nn = (n, m) if trans else (m, n)
            for drop in (0, 1, 3):
                D = random.sample(sorted(E), len(E) - drop)
                M = [set() for _ in range(mm)]
                for a, j in D: M[j if trans else a].add(a if trans else j)
                assert girth_ok(M)
                k = len(D); R = min(3, min(map(len, M)))
                ty = types(M, nn)
                for c in ty:
                    # membership test without generating the whole list
                    S, t, g = c
                    d = len(t); q = mm - 1 - S
                    assert k <= nn + mm * mm // 4 and S >= -(-tmin(nn, k) // mm) and d >= R
                    assert k <= S + nn + nn - d + q * q // 4 and t in set(noninc(d, S, 0, S))
                    assert g in set(l2(d, q, nn - d, k - d - S, t, max(R - 1, 0), R)), (m, n, c)
                c = random.choice(sorted(ty))
                assert solve(mm, nn, k, R, *c) is not None, (m, n, k, c)
                cnt += 1
        print("B", m, n, ex, "ok", flush=True)
    print("B: graphs tested", cnt)


def load(path, m, n):
    """graph6 file -> edge set (row,col); the bipartition with sides m,n is found per component"""
    w = open(path).read().split()[0].encode()
    N = w[0] - 63
    bits = [(b - 63) >> (5 - i) & 1 for b in w[1:] for i in range(6)]
    adj = [set() for _ in range(N)]; i = 0
    for v in range(N):
        for u in range(v):
            if bits[i]: adj[u].add(v); adj[v].add(u)
            i += 1
    assert N == m + n
    seen, comps = set(), []
    for s in range(N):
        if s in seen: continue
        side = {s: 0}; st = [s]
        while st:
            u = st.pop()
            for v in adj[u]:
                if v not in side: side[v] = 1 - side[u]; st.append(v)
                assert side[v] != side[u]
        seen |= set(side)
        comps.append([[v for v in side if side[v] == b] for b in (0, 1)])
    sols = {0: []}
    for c in comps:
        sols = {a + len(c[b]): l + c[b] for a, l in sols.items() for b in (0, 1)}
    A = sorted(sols[m]); B = [v for v in range(N) if v not in set(A)]
    return {(A.index(u), B.index(v)) for u in A for v in adj[u]}


if __name__ == "__main__":
    {"A": partA, "B": partB}[sys.argv[1]]()
