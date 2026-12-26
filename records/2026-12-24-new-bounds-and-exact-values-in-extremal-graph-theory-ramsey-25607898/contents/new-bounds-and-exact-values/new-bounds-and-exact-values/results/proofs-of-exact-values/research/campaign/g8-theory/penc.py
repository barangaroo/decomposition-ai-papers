#!/usr/bin/env python3
"""Residual CNF for one profile (soundness proof: README.md, Lemma 5).
Residual rows: rows at distance >= 4 from the root (all rows outside the tree); residual columns: level-3 columns, then far columns."""
import itertools
import prof as P
from pysat.card import CardEnc, EncType
def layout(M, N, a, b, prof):
    D = len(prof); parents = []; branch = []        # for every level-3 column: its parent row index and its branch index
    p = 0; groups = []                               # groups[branch] = list of lists of level-3 columns
    c = 0
    for bi, t in enumerate(prof):
        g = []
        for d in t:
            g.append(list(range(c, c + d - 1))); c += d - 1; parents += [p] * (d - 1); branch += [bi] * (d - 1); p += 1
        groups.append(g)
    return D, groups, parents, branch, M - 1 - p, N - D       # residual rows, residual columns
def build(M, N, K, a, b, prof, U, mode='w', rows=None, sym=True):
    Dm = P.dmax(M, N, a, b) if mode == 'w' else len(prof); Cm = P.dmax(N, M, b, a)
    D, groups, parents, branch, R, C = layout(M, N, a, b, prof)
    lev3 = len(parents); rows2 = sum(len(t) for t in prof); need = K - D - rows2 - lev3
    X = lambda i, j: i * C + j + 1
    top = max(R * C, 1); cl = []
    if need < 0 or need > R * C: return top, [[1], [-1]]
    s = {}; t = {}
    for i, h in itertools.combinations(range(R), 2): top += 1; s[i, h] = s[h, i] = top
    for i, h in itertools.combinations(range(C), 2): top += 1; t[i, h] = t[h, i] = top
    same = lambda j, h: j < lev3 and h < lev3 and branch[j] == branch[h]
    for j, h in itertools.combinations(range(C), 2):
        if same(j, h): cl.append([-t[j, h]])
        for i in range(R): cl.append([-X(i, j), -X(i, h), t[j, h]])
        if same(j, h) and parents[j] == parents[h]:
            for c in range(C):
                if c != j and c != h: cl.append([-t[j, c], -t[h, c]])
        for i, g in itertools.combinations(range(R), 2): cl.append([-X(i, j), -X(i, h), -X(g, j), -X(g, h)])
    for i, g in itertools.combinations(range(R), 2):
        for j in range(C):
            cl.append([-X(i, j), -X(g, j), s[i, g]])
            for h in range(R):
                if h != i and h != g: cl.append([-X(i, j), -X(g, j), -s[i, h], -s[g, h], X(h, j)])
    for j, h in itertools.combinations(range(C), 2):
        for i in range(R):
            for c in range(C):
                if c != j and c != h: cl.append([-X(i, j), -X(i, h), -t[j, c], -t[h, c], X(i, c)])
    def ge(L, k):
        nonlocal top
        if k <= 0: return
        if k > len(L): cl.append([]); return
        c = CardEnc.atleast(lits=L, bound=k, top_id=top, encoding=EncType.seqcounter); cl.extend(c.clauses); top = max(top, c.nv)
    def le(L, k):
        nonlocal top
        if k < 0: cl.append([]); return
        if k >= len(L): return
        c = CardEnc.atmost(lits=L, bound=k, top_id=top, encoding=EncType.seqcounter); cl.extend(c.clauses); top = max(top, c.nv)
    TS = P.TreeSets(M, N, K, prof, U)
    colmin = [max(b, TS.need((parents[j],), 0, 1) + 1) if j < lev3 else b for j in range(C)]
    if max(colmin, default=0) > Cm: return top, [[1], [-1]]
    def cond(Z, G, k):                          # G -> at most k of Z  (k < len(Z))
        nonlocal top
        if k < 0: cl.append([-G]); return
        if k >= len(Z): return
        c = CardEnc.atmost(lits=Z, bound=k, top_id=top, encoding=EncType.seqcounter); top = max(top, c.nv)
        cl.extend(q + [-G] for q in c.clauses)
    # degree flags: RD[i][v] is true if deg(row i) <= v; CD[j][v] is true if the total degree of column j is <= v
    RD = []; CD = []
    for i in range(R):
        L = [X(i, j) for j in range(C)]; ge(L, a); le(L, Dm); d = {}
        for v in range(a, Dm): top += 1; d[v] = f_ = top; cond([-x for x in L], -f_, C - v - 1); cond(L, f_, v)
        RD.append(d)
    for j in range(C):
        L = [X(i, j) for i in range(R)]; q = 1 if j < lev3 else 0; ge(L, colmin[j] - q); le(L, Cm - q); d = {}
        for v in range(colmin[j], Cm): top += 1; d[v] = f_ = top; cond([-x for x in L], -f_, R - (v - q) - 1)
        CD.append(d)
    if rows is not None:                        # sub-case: outside rows, in order, have exactly these degrees
        assert len(rows) == R and sum(rows) == need and list(rows) == sorted(rows, reverse=True)
        for i in range(R):
            for v in RD[i]: cl.append([RD[i][v] if rows[i] <= v else -RD[i][v]])
    # number of vertices of minimum degree
    nr = [0] + [K - U(M - j, N) for j in range(1, M + 1)]; nc = [0] + [K - U(M, N - j) for j in range(1, N + 1)]
    qr = P.lights(a, nr) - sum(d == a for t_ in prof for d in t_) - (D == a); qc = P.lights(b, nc) - sum(len(t_) + 1 == b for t_ in prof)
    if qr < 0 or qc < 0: return top, [[1], [-1]]
    if Dm > a: le([RD[i][a] for i in range(R)], qr)
    elif R > qr: return top, [[1], [-1]]
    if Cm > b: le([CD[j][b] for j in range(C) if b in CD[j]], qc)
    elif C > qc: return top, [[1], [-1]]
    # deletion of small connected sets
    def atleast(edges, items, T):               # edges present -> total degree of items >= T;  item = (flags, min, max)
        if sum(mx for _, _, mx in items) < T: cl.append([-e for e in edges]); return
        def rec(z, rem, lits):
            if z == len(items):
                if rem == 0: cl.append([-e for e in edges] + lits)
                return
            f, mn, mx = items[z]
            for v in range(mn, min(mx, rem) + 1): rec(z + 1, rem - v, lits if v == mx else lits + [-f[v]])
        rec(0, T - 1, [])
    r_ = lambda i: (RD[i], a, Dm); c_ = lambda j: (CD[j], colmin[j], Cm)
    for j in range(C):
        for z in (1, 2, 3):
            if z > M: break
            T = K - U(M - z, N - 1) + z
            if j < lev3: T = max(T, TS.need((parents[j],), z, 1) + 1 + z)
            if T > colmin[j] + z * a:
                for J in itertools.combinations(range(R), z): atleast([X(i, j) for i in J], [c_(j)] + [r_(i) for i in J], T)
    for z in (2, 3):
        for J in itertools.combinations(range(C), z):
            L3 = [j for j in J if j < lev3]
            if len({branch[j] for j in L3}) < len(L3): continue
            T = K - U(M - 1, N - z) + z
            for q in range(1, len(L3) + 1):
                for Q in itertools.combinations(L3, q): T = max(T, TS.need(tuple(parents[j] for j in Q), 1, z) + z + q)
            if T > a + sum(colmin[j] for j in J):
                for i in range(R): atleast([X(i, j) for j in J], [r_(i)] + [c_(j) for j in J], T)
    # w(row) <= w(root) for every other row
    w = D + lev3; kids = {}
    for j in range(lev3): kids.setdefault(parents[j], []).append(j)
    for i in range(R):
        Y = []
        for j in range(C):
            top += 1; Y.append(top); cl.append([-X(i, j), top])
            for h in range(R):
                if h != i: cl.append([-s[i, h], -X(h, j), top])
            if j < lev3:
                for j2 in kids[parents[j]]:
                    if j2 != j: cl.append([-X(i, j2), top])
        Z = Y + [X(i, j) for j in range(lev3)]
        if mode == 'w': le(Z, w)
        elif w < len(Z):            # only rows of degree D: G true if deg(i) >= D
            top += 1; G = top; ge([-X(i, j) for j in range(C)] + [G], C - D + 1); cond(Z, G, w)
    p = 0
    for bi, t_ in enumerate(prof):
        for d in t_:
            Y = []
            for c in range(C):
                if c < lev3 and branch[c] == bi: continue
                top += 1; Y.append(top)
                for j in kids.get(p, []): cl.append([-t[j, c], top])
            if kids.get(p) and (mode == 'w' or d == D): le(Y, w - (D + sum(e - 1 for e in t_)))
            p += 1
    if [] in cl: return top, [[1], [-1]]
    if 0 < need < R * C:
        c = CardEnc.equals(lits=[X(i, j) for i in range(R) for j in range(C)], bound=need, top_id=top, encoding=EncType.totalizer)
        cl.extend(c.clauses); top = max(top, c.nv)
    elif need == 0: cl += [[-X(i, j)] for i in range(R) for j in range(C)]
    else: cl += [[X(i, j)] for i in range(R) for j in range(C)]
    if sym:
        def leader(rp, cp, first=()):                # rp, cp: involutions given on their moved points
            nonlocal top
            L = list(first); seen = set()
            for i in range(R):
                for j in range(C):
                    p = (i, j); q = (rp.get(i, i), cp.get(j, j))
                    if p != q and (q, p) not in seen: seen.add((p, q)); L.append((X(*p), X(*q)))
            prev = None
            for z, (u, v) in enumerate(L):
                pre = [] if prev is None else [-prev]
                cl.append(pre + [u, -v])
                if z < len(L) - 1: top += 1; cl.append(pre + [-u, -v, top]); cl.append(pre + [u, v, top]); prev = top
        def sw(A, B): return {**dict(zip(A, B)), **dict(zip(B, A))}
        for i in range(R - 1): leader(sw([i], [i + 1]), {}, [(-RD[i][v], -RD[i + 1][v]) for v in range(a, Dm)])
        for j in range(lev3, C - 1): leader({}, sw([j], [j + 1]))
        for g in groups:
            for kids in g:
                for u, v in zip(kids, kids[1:]): leader({}, sw([u], [v]))
            for A, B in zip(g, g[1:]):
                if len(A) == len(B) and A: leader({}, sw(A, B))
        for x in range(D - 1):
            if prof[x] == prof[x + 1]:
                A = [c for k in groups[x] for c in k]; B = [c for k in groups[x + 1] for c in k]
                if A: leader({}, sw(A, B))
    return top, cl
