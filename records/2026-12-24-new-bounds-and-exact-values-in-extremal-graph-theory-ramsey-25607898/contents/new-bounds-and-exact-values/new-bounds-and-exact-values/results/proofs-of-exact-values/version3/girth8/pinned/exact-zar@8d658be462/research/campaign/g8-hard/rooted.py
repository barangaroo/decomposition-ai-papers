#!/usr/bin/env python3
"""Rooted split of one degree pair (R,C) for bipartite girth >= 8.  Rows have exact degrees R, columns exact degrees C.
Root = a row of degree D (D occurs in R).  Its TYPE is the multiset over its D columns of (k; multiset of the k-1 other row degrees).
types(...) lists every type that is not excluded by: class sizes, reach (the other rows are distinct; so are their further columns), and
deletion (any subtree root + columns + rows meets >= req[a][b] edges).  build(...) is the CNF for one type.

Layout.  Row 0 = root; then the rows on its columns, column by column ('inner'); then the rest ('outer', sorted by degree).  Columns 0..D-1 = root's
columns; then the d-1 further columns of each inner row in turn ('children'); then the rest ('far').  By girth >= 8 all these are distinct,
so the root, the inner rows and columns 0..D-1 are completely fixed, and only outer rows x non-root columns are unknown.
Labels inside a class are free, so this is no loss of generality.  Degrees of non-root columns are not fixed; only the number of
columns of each degree is (counted by threshold variables ge(j,k)).
Symmetry breaking: adjacent outer rows of equal degree lex non-increasing; adjacent children of the same inner row, and adjacent far
columns, lex non-increasing.  Each such swap maps solutions with this fixed part to solutions with this fixed part, and an out-of-order
adjacent pair can be swapped to make the row-major string larger, so the solution with the largest string satisfies all of them.
Option blk adds two more kinds of swap: two adjacent inner rows of equal degree on the same root column, together with their blocks of children; and two
adjacent root columns of equal type, together with everything hanging from them.  Both map solutions with this layout to solutions with this layout
(relabel the fixed rows and columns), so the solution with the largest row-major string on outer rows x non-root columns is not improved by them.  Such a
swap exchanges two equally long column blocks A, B with A before B.  The first row where the two blocks differ decides the comparison, so 'not improved'
says exactly: (row y restricted to A, for y = first, second, ...) >=lex (the same for B).
"""
import itertools
from collections import Counter
from pysat.card import CardEnc, EncType

def types(R, C, D, m, n, req):
    CR, CC = Counter(R), Counter(C); CR[D] -= 1; degs = sorted(d for d in CR if CR[d] > 0 and d >= 1)
    star = lambda k, t: all(k + sum(t[:s]) - s >= req[s][1] for s in range(1, len(t) + 1))    # column + s cheapest non-root rows
    cols = [(k, t) for k in sorted(CC) if k >= 1 for t in itertools.combinations_with_replacement(degs, k - 1) if star(k, t)]
    out = []
    def subtree_ok(ty):
        # per column: skip, or take it with its s cheapest rows; value = (rows, cols, edges met)
        st = {(1, 0): D}
        for k, t in ty:
            new = dict(st)
            for (a, b), v in st.items():
                w = v + k - 1
                for s in range(k):
                    if s: w += t[s - 1] - 1
                    q = (a + s, b + 1); new[q] = min(new.get(q, 10**9), w)
            st = new
        return all(v >= req[a][b] for (a, b), v in st.items())
    def go(i, ty):
        if sum(d - 1 for _, t in ty for d in t) > n - D or sum(k - 1 for k, _ in ty) > m - 1: return
        ck = Counter(k for k, _ in ty); cr = Counter(d for _, t in ty for d in t)
        if any(ck[k] > CC[k] for k in ck) or any(cr[d] > CR[d] for d in cr) or not subtree_ok(ty): return
        if len(ty) == D: out.append(tuple(ty)); return
        for j in range(i, len(cols)): go(j, ty + [cols[j]])
    go(0, []); return out

def build(R, C, D, ty, req, cyc=False, blk=False, caps=()):
    m, n = len(R), len(C); CC = Counter(C); left = Counter(R); left[D] -= 1
    deg = [D]; fixed = {}; sib = []            # fixed row -> set of columns
    fixed[0] = set(range(D)); nxt = D
    for j, (k, t) in enumerate(ty):
        for d in t:
            i = len(deg); deg.append(d); left[d] -= 1
            fixed[i] = {j} | set(range(nxt, nxt + d - 1)); sib += [(q, q + 1) for q in range(nxt, nxt + d - 2)]; nxt += d - 1
    assert nxt <= n and all(v >= 0 for v in left.values())
    inner = len(deg); deg += sorted(left.elements(), reverse=True); assert len(deg) == m and sorted(deg) == sorted(R)
    sib += [(q, q + 1) for q in range(nxt, n - 1)]
    top = 0; cl = []; V = {}
    for y in range(inner, m):
        for z in range(D, n): top += 1; V[y, z] = top
    Y = range(inner, m); Z = range(D, n)
    # C4 and C6 among outer rows
    K = {}; P = {}
    for a, b in itertools.combinations(Y, 2):
        for z in Z:
            top += 1; K[a, b, z] = c = top; cl += [[-c, V[a, z]], [-c, V[b, z]], [c, -V[a, z], -V[b, z]]]
        top += 1; P[a, b] = p = top
        cl += [[-K[a, b, z], p] for z in Z]; cl.append([-p] + [K[a, b, z] for z in Z])
        cl += [[-K[a, b, z], -K[a, b, w]] for z, w in itertools.combinations(Z, 2)]
    pp = lambda u, v: P[min(u, v), max(u, v)]
    for t in itertools.combinations(Y, 3):
        for w in t:
            u, v = [q for q in t if q != w]
            cl += [[-K[u, v, z], -pp(u, w), -pp(v, w), V[w, z]] for z in Z]
    # cycles through fixed rows: x(i) = inner row; its children are fixed[i] minus the root column
    kids = {i: sorted(fixed[i] - {min(fixed[i])}) for i in range(1, inner)}; rc = {i: min(fixed[i]) for i in kids}
    for y in Y:
        for j in range(D):       # two columns of one branch at y: C4 (same row) or C6 (two rows on root column j)
            br = [z for i in kids if rc[i] == j for z in kids[i]]
            cl += [[-V[y, a], -V[y, b]] for a, b in itertools.combinations(br, 2)]
    for a, b in itertools.combinations(Y, 2):   # y-z-x-z'-y'-c : C6
        for i in kids:
            for z, w in itertools.permutations(kids[i], 2): cl.append([-V[a, z], -V[b, w], -P[a, b]])
    # row degrees
    for y in Y:
        e = CardEnc.equals(lits=[V[y, z] for z in Z], bound=deg[y], top_id=top, encoding=EncType.seqcounter); cl += e.clauses; top = max(top, e.nv)
    # column degrees through sorted counters: ge[z][q] <-> column z has >= q outer rows
    kmax, kmin = max(CC), min(CC); base = {z: (1 if z < nxt else 0) for z in Z}; ge = {}
    for z in Z:
        prev = None; L = [V[y, z] for y in Y]
        cap = kmax - base[z] + 1
        for l in L:
            cur = [None]
            for q in range(1, cap + 1):
                top += 1; s = top; cur.append(s)
                pq = prev[q] if prev else None; pm = True if q == 1 else (prev[q - 1] if prev else None)
                # s <-> pq or (l and pm)
                if pq: cl.append([-pq, s])
                if pm is True: cl += [[-l, s], [-s, l] + ([pq] if pq else [])]
                elif pm: cl += [[-l, -pm, s], [-s, l] + ([pq] if pq else []), [-s, pm] + ([pq] if pq else [])]
                else: cl.append([-s] + ([pq] if pq else []))
            prev = cur
        cl.append([-prev[cap]])
        for k in range(0, kmax + 1): ge[z, k] = True if k - base[z] <= 0 else prev[k - base[z]]
        if ge[z, kmin] is not True: cl.append([ge[z, kmin]])
    rk = Counter(k for k, _ in ty)
    for k in range(kmin + 1, kmax + 1):
        want = sum(v for q, v in CC.items() if q >= k) - sum(v for q, v in rk.items() if q >= k); assert want >= 0
        e = CardEnc.equals(lits=[ge[z, k] for z in Z], bound=want, top_id=top, encoding=EncType.seqcounter); cl += e.clauses; top = max(top, e.nv)
    # deletion patterns with outer rows: one column, 1..3 rows (children columns also carry their inner row)
    def colpat(z, A, extra, size):
        # rows met: A plus 'extra' (degree of the inner row or None)
        rows = [deg[y] for y in A] + ([extra] if extra else []); s = len(rows)
        if s > 3: return
        for k in range(kmin, kmax + 1):          # smallest admissible column degree
            if sum(rows) + k - s >= req[s][1]: break
        else: cl.append([-V[y, z] for y in A]); return
        if k > kmin and ge[z, k] is not True: cl.append([-V[y, z] for y in A] + [ge[z, k]])
    par = {z: i for i in kids for z in kids[i]}
    for z in Z:
        if z in par: colpat(z, (), deg[par[z]], 0)
        for s in (1, 2, 3):
            for A in itertools.combinations(Y, s):
                colpat(z, A, None, s)
                if z in par: colpat(z, A, deg[par[z]], s)
    if cyc and kmin <= 3 <= kmax: top = cycles3(m, n, D, inner, deg, kids, rc, par, ty, Y, Z, V, K, ge, req, kmin, kmax, cl, top)
    # reach of every row and every column (consequence of girth 8, stated for triples of rows on one column when all columns have degree >= kmin)
    for y in Y:
        if y + 1 < m and deg[y] == deg[y + 1]: top = lex([V[y, z] for z in Z], [V[y + 1, z] for z in Z], cl, top)
    for z, w in sib: top = lex([V[y, z] for y in Y], [V[y, w] for y in Y], cl, top)
    if caps: top = classcaps(R, C, D, ty, inner, m, n, deg, fixed, par, Y, Z, V, ge, kmin, kmax, caps, cl, top)
    if blk:     # swaps of whole branches; see the note on blk in the module docstring
        for i in range(1, inner - 1):
            if rc[i] == rc[i + 1] and deg[i] == deg[i + 1] and kids[i]:
                top = lex([V[y, z] for y in Y for z in kids[i]], [V[y, z] for y in Y for z in kids[i + 1]], cl, top)
        for j in range(D - 1):
            if ty[j] == ty[j + 1]:
                a, b = [[z for i in kids if rc[i] == q for z in kids[i]] for q in (j, j + 1)]
                if a: top = lex([V[y, z] for y in Y for z in a], [V[y, z] for y in Y for z in b], cl, top)
    return top, cl

def classcaps(R, C, D, ty, inner, m, n, deg, fixed, par, Y, Z, V, ge, kmin, kmax, caps, cl, top):
    """caps: list of (side, degree, T, M): at most M vertices of that side (0 = root's side, 1 = the other) and degree have neighbour degree multiset T.
    These are facts about the degree pair, proved by the LP (caps.py), and are invariant under every relabelling, so they fit all symmetry breaking.
    For each unknown vertex a literal is forced true when the vertex is in the class (only this direction is needed for 'at most').  Not counted: inner rows
    (their columns' degrees are open), which only weakens the constraint."""
    def counter(L, cap):       # outputs o[q] (q = 1..cap), forced true if at least q of the literals L are true
        nonlocal top
        o = [True] + [None] * cap
        for l in L:
            new = list(o)
            for q in range(1, cap + 1):
                if o[q - 1] is None: break
                top += 1; new[q] = top
                cl.append([-l, top] + ([] if o[q - 1] is True else [-o[q - 1]]))
                if o[q] is not None: cl.append([-o[q], top])
            o = new
        return o
    cd = {}; rd = {}; K = max(kmax, max(deg))
    for z in Z:
        for d in set(deg):
            if any(s == 1 and d in T for s, k, T, M in caps): cd[z, d] = counter([V[y, z] for y in Y if deg[y] == d], K)
    ek = {}
    for y in Y:
        for k in range(kmin, kmax + 1):
            if any(s == 0 and deg[y] == g and k in T for s, g, T, M in caps):
                L = []
                for z in Z:
                    g1 = ge[z, k]; g2 = ge[z, k + 1] if k < kmax else None
                    if g2 is True: continue
                    if g1 is True and g2 is None: L.append(V[y, z]); continue
                    top += 1; L.append(top); cl.append([-V[y, z], top] + ([] if g1 is True else [-g1]) + ([] if g2 is None else [g2]))
                rd[y, k] = counter(L, deg[y])
    for side, g, T, M in caps:
        cnt = Counter(T); inds = []; base = 0
        if side == 0:
            if g == D and tuple(sorted(k for k, _ in ty)) == tuple(sorted(T)): base += 1
            for y in Y:
                if deg[y] == g:
                    pre = [rd[y, k][q] for k, q in cnt.items()]
                    if all(p is not None for p in pre): inds.append([p for p in pre if p is not True])
        else:
            for k, t in ty:
                if k == g and tuple(sorted(t + (D,))) == tuple(sorted(T)): base += 1
            for z in Z:
                need = Counter(cnt)
                if z in par:
                    if need[deg[par[z]]] == 0: continue
                    need[deg[par[z]]] -= 1
                pre = [cd[z, d][q] for d, q in need.items() if q]
                if g < kmax: pre.append(-ge[z, g + 1] if ge[z, g + 1] is not True else None)
                if all(p is not None for p in pre): inds.append([p for p in pre if p is not True])
        room = M - base
        if room < 0: cl.append([]); continue
        if room == 0: cl += [[-p for p in I] for I in inds]; continue
        if len(inds) <= room: continue
        lits = []
        for I in inds: top += 1; lits.append(top); cl.append([-p for p in I] + [top])
        e = CardEnc.atmost(lits=lits, bound=room, top_id=top, encoding=EncType.seqcounter); cl += e.clauses; top = max(top, e.nv)
    return top

def cycles3(m, n, D, inner, deg, kids, rc, par, ty, Y, Z, V, K, ge, req, kmin, kmax, cl, top):
    """Option cyc.  A cycle of length 2L through L rows and L columns, all of degree 3, meets 3*2L - (edges inside) <= 4L edges, so it is impossible
    when 4L < req[L][L].  q(a,b) <-> rows a,b (both of degree 3) share a column of degree 3.  If q holds round a cyclic sequence of L >= 4 distinct rows
    and for no other pair of them, the L shared columns are distinct (a repeated column would give a chord), so this is such a cycle: one clause each."""
    T = [i for i in range(1, inner) if deg[i] == 3] + [y for y in Y if deg[y] == 3] + ([0] if D == 3 else []); T.sort(); Q = {}
    def big(z): return None if kmax < 4 else ge[z, 4]           # literal 'degree >= 4', None = never
    for a, b in itertools.combinations(T, 2):
        terms = []; fact = False                                  # each term: list of literals whose conjunction is a shared 3-column
        def col(z, lits):
            for low in ([ge[z, 3]] if kmin < 3 else []):
                if low is not True: lits = lits + [low]
            g = big(z)
            if g is True: return
            terms.append(lits + ([-g] if g else []))
        if a >= inner:
            for z in Z: col(z, [K[a, b, z]])
        elif a == 0:
            if b < inner: fact = ty[rc[b]][0] == 3                # root and an inner row share root column rc[b]
        elif b < inner: fact = rc[a] == rc[b] and ty[rc[a]][0] == 3
        else:
            for z in kids[a]: col(z, [V[b, z]])
        if fact: Q[a, b] = True; continue
        if not terms: Q[a, b] = False; continue
        top += 1; q = top; Q[a, b] = q; alts = []
        for t in terms:
            cl.append([-l for l in t] + [q])
            if len(t) == 1: alts.append(t[0])
            else:
                top += 1; alts.append(top); cl += [[-top, l] for l in t]
        cl.append([-q] + alts)
    qq = lambda a, b: Q[min(a, b), max(a, b)]
    for L in (4, 5, 6):
        if L >= min(m, n) or 4 * L >= req[L][L]: continue
        cnt = 1
        for i in range(L): cnt *= len(T) - i
        if cnt // (2 * L) > 60000: continue
        for S in itertools.combinations(T, L):
            for p in itertools.permutations(S[1:]):
                if p[0] > p[-1]: continue
                c = (S[0],) + p; ring = {frozenset((c[i], c[(i + 1) % L])) for i in range(L)}; out = []; ok = True
                for a, b in itertools.combinations(S, 2):
                    v = Q[a, b]
                    if frozenset((a, b)) in ring:
                        if v is False: ok = False; break
                        if v is not True: out.append(-v)
                    else:
                        if v is True: ok = False; break
                        if v is not False: out.append(v)
                if ok: cl.append(out)
    return top

def lex(a, b, cl, top):
    prev = None
    for t in range(len(a)):
        pre = [] if prev is None else [-prev]
        cl.append(pre + [a[t], -b[t]])
        if t < len(a) - 1:
            top += 1; cl.append(pre + [-a[t], -b[t], top]); cl.append(pre + [a[t], b[t], top]); prev = top
    return top
