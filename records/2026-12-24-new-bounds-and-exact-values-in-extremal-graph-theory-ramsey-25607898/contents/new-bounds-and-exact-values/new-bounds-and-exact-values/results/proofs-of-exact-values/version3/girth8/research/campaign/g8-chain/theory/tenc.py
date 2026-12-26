#!/usr/bin/env python3
"""Rooted-tree CNF encoder (see README.md for the soundness proof).

tenc.build(m,n,k,da,db,D): CNF for "there is a bipartite graph, girth >= 8, m rows, n columns, exactly k edges, every row
degree >= da, every column degree >= db, and row 0 has degree exactly D = max row degree".
To root at a column, call it on the transposed cell."""
import itertools
from pysat.card import CardEnc, EncType

def tree(m, n, da, db, D):
    """fixed subtree: row 0; its D columns; db-1 further rows for each; da-1 further columns for each of these."""
    rows = [0]; cols = []; E = set(); L1 = list(range(D)); nc = D; nr = 1; L2 = []; L3 = []
    for c in L1:
        E.add((0, c)); kids = []
        for _ in range(db - 1):
            r = nr; nr += 1; kids.append(r); E.add((r, c)); g = []
            for _ in range(da - 1):
                g.append(nc); E.add((r, nc)); nc += 1
            L3.append(g)
        L2.append(kids)
    return E, L1, L2, L3, nr, nc

def build(m, n, k, da, db, D, sym=True, symlen=None):
    da = max(da, 1); db = max(db, 1)
    E, L1, L2, L3, nr, nc = tree(m, n, da, db, D)
    if nr > m or nc > n: return None          # the subtree does not fit: no such graph
    X = lambda i, j: i * n + j + 1
    top = m * n; cl = []
    # --- fixed tree edges, and row 0 has exactly the D tree columns
    for (i, j) in sorted(E): cl.append([X(i, j)])
    for j in range(D, n): cl.append([-X(0, j)])
    # --- forced non-edges: a pair joined by a tree path of length 3 or 5 is not an edge
    adj = {}
    for (i, j) in E: adj.setdefault(('r', i), []).append(('c', j)); adj.setdefault(('c', j), []).append(('r', i))
    zero = set()
    for i in range(nr):
        dist = {('r', i): 0}; q = [('r', i)]
        for u in q:
            for v in adj.get(u, []):
                if v not in dist: dist[v] = dist[u] + 1; q.append(v)
        for (s, j), d in dist.items():
            if s == 'c' and d in (3, 5): zero.add((i, j))
    for (i, j) in sorted(zero): cl.append([-X(i, j)])
    # --- girth: s(i,i') is implied by a common column; t(j,j') by a common row
    s = {}; t = {}
    for i, i2 in itertools.combinations(range(m), 2): top += 1; s[i, i2] = s[i2, i] = top
    for j, j2 in itertools.combinations(range(n), 2): top += 1; t[j, j2] = t[j2, j] = top
    for i, i2 in itertools.combinations(range(m), 2):
        for j in range(n): cl.append([-X(i, j), -X(i2, j), s[i, i2]])
        for j, j2 in itertools.combinations(range(n), 2):
            cl.append([-X(i, j), -X(i2, j), -X(i, j2), -X(i2, j2)])
    for j, j2 in itertools.combinations(range(n), 2):
        for i in range(m): cl.append([-X(i, j), -X(i, j2), t[j, j2]])
    for i, i2 in itertools.combinations(range(m), 2):
        for j in range(n):
            for h in range(m):
                if h != i and h != i2: cl.append([-X(i, j), -X(i2, j), -s[i, h], -s[i2, h], X(h, j)])
    for j, j2 in itertools.combinations(range(n), 2):
        for i in range(m):
            for h in range(n):
                if h != j and h != j2: cl.append([-X(i, j), -X(i, j2), -t[j, h], -t[j2, h], X(i, h)])
    # --- degrees and total
    def card(kind, lits, b):
        nonlocal top
        if kind == 'ge' and b <= 0 or kind == 'le' and b >= len(lits): return
        c = (CardEnc.atleast if kind == 'ge' else CardEnc.atmost)(lits=lits, bound=b, top_id=top, encoding=EncType.seqcounter)
        cl.extend(c.clauses); top = max(top, c.nv)
    for i in range(1, m):
        L = [X(i, j) for j in range(n)]; card('ge', L, da); card('le', L, D)
    for j in range(n): card('ge', [X(i, j) for i in range(m)], db)
    free = [X(i, j) for i in range(1, m) for j in range(n) if (i, j) not in E and (i, j) not in zero]
    need = k - len(E)
    if need < 0 or need > len(free):         # impossible by counting; X(0,0) is forced true, so -X(0,0) gives a contradiction
        cl.append([-X(0, 0)]); return top, cl
    c = CardEnc.equals(lits=free, bound=need, top_id=top, encoding=EncType.totalizer); cl.extend(c.clauses); top = max(top, c.nv)
    # --- lex-leader for automorphisms of the labelled tree
    if sym:
        order = [(i, j) for i in range(m) for j in range(n)]
        def leader(rp, cp):   # rp,cp: images; demand S >= S o g
            nonlocal top
            prs = [((i, j), (rp.get(i, i), cp.get(j, j))) for (i, j) in order]
            seen = set(); L = []
            for a, b in prs:
                if a == b or a in E and b in E or a in zero and b in zero: continue
                if a[0] == 0 or b[0] == 0: continue
                if (b, a) in seen: continue          # g is an involution: later copy of the pair is redundant
                seen.add((a, b)); L.append((X(*a), X(*b)))
            if symlen: L = L[:symlen]
            prev = None
            for q, (a, b) in enumerate(L):
                p = [] if prev is None else [-prev]
                cl.append(p + [a, -b])
                if q < len(L) - 1:
                    top += 1; cl.append(p + [-a, -b, top]); cl.append(p + [a, b, top]); prev = top
        for a in range(nr, m - 1): leader({a: a + 1, a + 1: a}, {})
        for a in range(nc, n - 1): leader({}, {a: a + 1, a + 1: a})
        for g in L3:
            for a, b in zip(g, g[1:]): leader({}, {a: b, b: a})
        idx = {r: g for r, g in zip([r for kk in L2 for r in kk], L3)}
        def swaprows(a, b):
            return {a: b, b: a}, {**dict(zip(idx[a], idx[b])), **dict(zip(idx[b], idx[a]))}
        for kk in L2:
            for a, b in zip(kk, kk[1:]): leader(*swaprows(a, b))
        for c in range(D - 1):
            rp = {}; cp = {c: c + 1, c + 1: c}
            for a, b in zip(L2[c], L2[c + 1]):
                r1, c1 = swaprows(a, b); rp.update(r1); cp.update(c1)
            leader(rp, cp)
    return top, cl

def write(path, top, cl):
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (top, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
