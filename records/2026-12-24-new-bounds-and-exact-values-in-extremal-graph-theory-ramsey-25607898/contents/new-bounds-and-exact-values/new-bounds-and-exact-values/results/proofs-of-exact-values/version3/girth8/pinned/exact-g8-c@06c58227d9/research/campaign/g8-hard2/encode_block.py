#!/usr/bin/env python3
"""Column-rooted CNF for bipartite graphs of girth >= 8 with prescribed column degrees. Proofs: README.md.

Vocabulary: rows = points, columns = blocks.
build(m, D, root, types, low, cube):
  "m points, blocks of sizes D (all of them), girth >= 8; some block of size root has points q_1..q_k whose other blocks have the
   sizes types[0],...,types[k-1]; a point on a block of size s has degree >= low[s] (low also gives the minimum over all points);
   cube = exact degrees of the first level-2 points, or of all points after q_k (level 2, then Z)."
Row layout: q_1..q_k; then level 2: for each q_i, each of its other blocks (sizes non-increasing), its s-1 other points; then Z.
Column layout: root block; the other blocks of q_1, of q_2, ...; then the free blocks F, sizes non-increasing.
Symmetry breaking: S1 inside a level-2 block, point degrees are non-increasing. S2 equal-size consecutive blocks of one q_i:
  first-point degrees non-increasing. S3 consecutive q_i with equal types: first degree of their first block non-increasing.
  S4 free blocks of equal size lex non-increasing on level-2 and Z rows. S5 Z rows lex non-increasing on the free blocks; if the cube also gives the
  Z degrees, these are non-increasing and only Z rows of equal degree are lex ordered.
  A symmetric cube may be followed by the two rows of the unique free block of size 2; S5, S6 then read that block first.
  S6 (only if symmetric(...)): points of one level-2 block, blocks of one q_i (all rows concatenated) and the q_i themselves (all their
  level-2 rows concatenated) are lex non-increasing on the free blocks.
C4 (root of size 2): the root pair has the largest degree sum W among all blocks of size 2 (choice of the root).
C5 cuts (i,j,c) from cases.py, Lemma G: collinear p,q do not have d(p)<=i and d(q)<=j, unless a block of size > 3 meets {p,q} or
  (c = 1) p is on no block of size 2.
"""
import itertools


def symmetric(m, D, root, types, cube):
    """S6 is used iff all degrees are given, all q_i have the same type with blocks of one size, and all level-2 degrees are equal"""
    if len(cube) != m - root or len(set(types)) != 1 or len(set(types[0])) != 1: return False
    z = layout(m, D, root, types)[2]
    return z > root and len(set(cube[:z - root])) == 1


def layout(m, D, root, types):
    """level-2 groups: list over q_i of list over blocks of row lists; free sizes; None if impossible"""
    left = sorted(D, reverse=True)
    left.remove(root)
    r = len(types)
    assert r == root
    groups = []
    for t in types:
        g = []
        for s in t:
            if s not in left:
                return None
            left.remove(s)
            g.append(list(range(r, r + s - 1)))
            r += s - 1
        groups.append(g)
    if r > m:
        return None
    return groups, left, r


def build(m, D, root, types, low, cube=(), cuts=()):
    n = len(D)
    pos = cube[m - root:]                       # rows of the free pair, if given
    cube = cube[:m - root]
    assert len(pos) in (0, 2) and (not pos or symmetric(m, D, root, types, cube))
    groups, free, zstart = layout(m, D, root, types)
    k = root
    top = 0
    cl = []

    def new():
        nonlocal top
        top += 1
        return top
    x = [[new() for _ in range(n)] for _ in range(m)]
    size = [root] + [s for t in types for s in t] + free
    H = 1 + sum(map(len, types))
    ones = {(i, 0) for i in range(k)}
    j = 1
    for i, g in enumerate(groups):
        for b in g:
            ones.add((i, j))
            ones.update((r, j) for r in b)
            j += 1
    assert j == H
    for a in range(m):
        for j in range(n):
            if j < H or a < k:
                cl.append([x[a][j] if (a, j) in ones else -x[a][j]])
    p = {}
    for a, b in itertools.combinations(range(m), 2):
        p[a, b] = p[b, a] = new()
    for a, b in itertools.combinations(range(m), 2):
        cs = []
        for j in range(n):
            c = new()
            cs.append(c)
            cl += [[-x[a][j], -x[b][j], c], [-c, x[a][j]], [-c, x[b][j]], [-c, p[a, b]]]
            cl += [[-c, -p[a, e], -p[b, e], x[e][j]] for e in range(m) if e != a and e != b]
        cl += [[-u, -v] for u, v in itertools.combinations(cs, 2)]
        cl.append([-p[a, b]] + cs)

    def merge(a, b):
        o = [new() for _ in range(len(a) + len(b))]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                if i + j > 0:
                    cl.append([o[i + j - 1]] + ([-a[i - 1]] if i else []) + ([-b[j - 1]] if j else []))
                if i + j < len(o):
                    cl.append([-o[i + j]] + ([a[i]] if i < len(a) else []) + ([b[j]] if j < len(b) else []))
        return o

    def count(lits):
        l = [[v] for v in lits]
        while len(l) > 1:
            l = [merge(l[i], l[i + 1]) if i + 1 < len(l) else l[i] for i in range(0, len(l), 2)]
        return l[0]
    # block sizes
    for j in range(H, n):
        o = count([x[a][j] for a in range(m)])
        cl.append([o[size[j] - 1]])
        cl.append([-o[size[j]]])
    # degrees
    deg = {a: count(x[a]) for a in range(k, m)}
    lo = min(low.values())
    for a in range(k, m):
        for v in range(lo):
            cl.append([deg[a][v]])
        for j in range(n):
            if low[size[j]] > lo:
                cl.append([-x[a][j], deg[a][low[size[j]] - 1]])
    geq = lambda a, b: cl.extend([-v, u] for u, v in zip(deg[a], deg[b]))
    for i, g in enumerate(groups):
        for b in g:
            for u, v in zip(b, b[1:]):
                geq(u, v)
        for b, c in zip(g, g[1:]):
            if b and len(b) == len(c):
                geq(b[0], c[0])
        if i and types[i] == types[i - 1] and types[i] and g[0]:
            geq(groups[i - 1][0][0], g[0][0])

    dk = [len(t) + 1 for t in types]
    # C4
    if root == 2:
        W = sum(dk)
        dl = lambda a, v: (True if v <= dk[a] else False) if a < k else (True if v <= lo else deg[a][v - 1] if v <= n else False)
        for j in range(1, n):
            if size[j] == 2:
                for a, b in itertools.combinations(range(m), 2):
                    for v in range(1, W + 1):
                        q, r = dl(a, v), dl(b, W + 1 - v)
                        if q is False or r is False: continue
                        cl.append([-x[a][j], -x[b][j]] + [-z for z in (q, r) if z is not True])

    # C5: pair cuts (Lemma G) for collinear points p, q
    bigs = [j for j in range(n) if size[j] > 3]
    twos = [j for j in range(n) if size[j] == 2]
    dg = lambda a, v: (dk[a] >= v) if a < k else (True if v <= lo else deg[a][v - 1] if v <= n else False)
    # C7: Lemma R. (d,w,_,zm,_): a level-2 point p of degree >= d on a tree block {q_i,p,p'} has d(q_i)-1 + d(p')-1 <= w; Z points have degree <= zm
    for d_, w, _, zm, _ in (t for t in cuts if len(t) == 5):
        for i, g in enumerate(groups):
            for b in g:
                if len(b) != 2: continue
                lim = w - (dk[i] - 1) + 1                # d(p') <= lim
                for a, a2 in (b, b[::-1]):
                    z = [dg(a, d_), dg(a2, lim + 1) if lim >= 0 else True]
                    if False in z: continue
                    cl.append([-y for y in z if y is not True])
        if zm < n: cl += [[-deg[a][zm]] for a in range(zstart, m)]
    for t in cuts:
        if len(t) == 1 and t[0] < n:
            cl += [[-deg[a][t[0]]] for a in range(k, m)]
        if len(t) == 2:
            for a in range(m):
                z = dg(a, t[0] + 1)
                if z is True: continue
                base = ([z] if z is not False else []) + [x[a][b] for b in bigs]
                cl += [[-x[a][j]] + base for j in twos] if t[1] else [base]
    for i, j, l, c in (t for t in cuts if len(t) == 4):
        for q in range(m):
            for a in range(m):
                for b in range(m):
                    if q in (a, b) or a == b or (i == l and a > b): continue
                    z = [dg(a, i + 1), dg(q, j + 1), dg(b, l + 1)]
                    if any(t is True for t in z): continue
                    lits = [-p[a, q], -p[q, b]] + [t for t in z if t is not False] + [x[r][t] for t in bigs for r in (a, q, b)]
                    if not c: cl.append(lits)
                    else: cl += [lits + [-x[r][t]] for t in twos for r in (a, q, b)]
    for i, j, c in (t for t in cuts if len(t) == 3):
        for a in range(m):
            for b in range(m):
                if a == b or (not c and i == j and a > b): continue
                da, db = dg(a, i + 1), dg(b, j + 1)
                if da is True or db is True: continue
                lits = [-p[a, b]] + [z for z in (da, db) if z is not False] + [x[r][t] for t in bigs for r in (a, b)]
                for t in (twos if c else [None]):
                    cl.append(lits + ([-x[a][t]] if c else []))

    FO = list(range(H, n))                      # reading order of the free blocks in S5, S6
    if pos:
        L = n - 1
        assert size[L] == 2 and size[L - 1] != 2 and k <= pos[0] < pos[1] < m
        FO = [L] + FO[:-1]
        cl.append([x[pos[0]][L]])
        cl.append([x[pos[1]][L]])
    fr = lambda r: [x[r][j] for j in FO]

    def lex(a, b):
        prev = None
        for i, (u, v) in enumerate(zip(a, b)):
            pre = [] if prev is None else [-prev]
            cl.append(pre + [u, -v])
            if i < len(a) - 1:
                e = new()
                cl.append(pre + [-u, -v, e])
                cl.append(pre + [u, v, e])
                prev = e
    for j in range(H, n - 1):
        if size[j] == size[j + 1]:
            lex([x[a][j] for a in range(k, m)], [x[a][j + 1] for a in range(k, m)])
    if H < n:
        full = len(cube) == m - k
        for a in range(zstart, m - 1):
            if not full or cube[a - k] == cube[a + 1 - k]:
                lex(fr(a), fr(a + 1))
    if len(cube) == m - k and any(len(t) == 1 for t in cuts):       # cells run with the later options (Cell.extra)
        # S7: S6 for all exchangeable parts, not only in the symmetric case
        dv = lambda b: tuple(cube[r - k] for r in b)
        gr = [[b for b in g if b] for g in groups]
        cat = lambda bs: [y for b in bs for r in b for y in fr(r)]
        if H < n:
            for g in gr:
                for b in g:
                    for u, v in zip(b, b[1:]):
                        if cube[u - k] == cube[v - k]: lex(fr(u), fr(v))
                for b, c in zip(g, g[1:]):
                    if dv(b) == dv(c): lex(cat([b]), cat([c]))
            for i in range(k - 1):
                if types[i] == types[i + 1] and gr[i] and list(map(dv, gr[i])) == list(map(dv, gr[i + 1])): lex(cat(gr[i]), cat(gr[i + 1]))
        # C6: reach constraints with constant weights (Lemma H)
        from pysat.card import CardEnc, EncType
        d = dk + list(cube)
        dmn = min(d)

        def atmost(L, b):
            nonlocal top
            if b < 0: cl.append([]); return
            if b >= len(L): return
            e = CardEnc.atmost(lits=L, bound=b, top_id=top, encoding=EncType.totalizer)
            cl.extend(e.clauses)
            top = max(top, e.nv)
        for j in range(H, n):
            s_ = size[j]
            b = m - 2 * s_ + s_ * s_ + len([t for t in twos if t != j]) + (2 if s_ == 2 else 0) - 2 * dmn * s_
            atmost([x[a][j] for a in range(m) for _ in range(d[a] - dmn)], b // 2 if b >= 0 else -1)
        for a in range(m):
            atmost([p[a, b] for b in range(m) if b != a for _ in range(d[b] - 1)], n - d[a])
    elif symmetric(m, D, root, types, cube) and H < n:
        gr = [[b for b in g if b] for g in groups]
        for g in gr:
            for b in g:
                for u, v in zip(b, b[1:]): lex(fr(u), fr(v))
            for b, c in zip(g, g[1:]):
                lex([y for r in b for y in fr(r)], [y for r in c for y in fr(r)])
        for g, h in zip(gr, gr[1:]):
            lex([y for b in g for r in b for y in fr(r)], [y for b in h for r in b for y in fr(r)])
    # cube
    assert len(cube) <= zstart - k or len(cube) == m - k and all(cube[i] >= cube[i + 1] for i in range(zstart - k, m - k - 1))
    for a, v in zip(range(k, m), cube):
        if v > n:
            cl.append([])
            continue
        if v > 0: cl.append([deg[a][v - 1]])
        if v < n: cl.append([-deg[a][v]])
    return top, cl, x


def cnf_text(*args):
    top, cl, _ = build(*args)
    return "p cnf %d %d\n" % (top, len(cl)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
