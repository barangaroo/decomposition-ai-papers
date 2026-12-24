#!/usr/bin/env python3
"""Rooted-tree CNF encoder for girth >= 10 bipartite graphs, m rows, n columns, exactly E edges.
See README.md for the encoding and the soundness proofs (lemmas are cited by name below)."""
import itertools, sys

T, F = 10**9, -10**9     # constant literals


class Enc:
    def __init__(s):
        s.nv = 0; s.cl = []

    def new(s):
        s.nv += 1
        return s.nv

    def add(s, *c):
        o = []
        for l in c:
            if l == T: return
            if l != F: o.append(l)
        s.cl.append(o)

    def AND(s, a, b):
        if a == F or b == F: return F
        if a == T: return b
        if b == T: return a
        v = s.new(); s.add(-v, a); s.add(-v, b); s.add(v, -a, -b)
        return v

    def OR(s, ls):
        if T in ls: return T
        ls = [l for l in ls if l != F]
        if not ls: return F
        if len(ls) == 1: return ls[0]
        v = s.new(); s.add(-v, *ls)
        for l in ls: s.add(v, -l)
        return v


def merge(e, a, b, cap):
    """Exact unary sum of two unary numbers (a[i] <-> A >= i+1), kept up to cap."""
    a = [l for l in a]; b = [l for l in b]
    n = min(cap, len(a) + len(b))
    A = lambda i: T if i <= 0 else (a[i-1] if i <= len(a) else F)
    B = lambda i: T if i <= 0 else (b[i-1] if i <= len(b) else F)
    r = []
    for k in range(1, n + 1):
        # constant folding
        if any(A(i) == T and B(k-i) == T for i in range(0, k+1)): r.append(T); continue
        if all(A(i+1) == F or B(k-i) == F for i in range(0, k)) and \
           all(A(i) == F or B(k-i) == F for i in range(0, k+1)): r.append(F); continue
        r.append(e.new())
    for k in range(1, n + 1):
        for i in range(max(0, k-len(b)), min(k, len(a)) + 1):
            e.add(-A(i), -B(k-i), r[k-1])              # A>=i & B>=k-i -> sum>=k
        for i in range(max(0, k-1-len(b)), min(k-1, len(a)) + 1):
            e.add(A(i+1), B(k-i), -r[k-1])             # A<=i & B<=k-1-i -> sum<=k-1
    return r


def total(e, xs, cap):
    """Balanced totalizer over unary numbers."""
    xs = [list(x) for x in xs]
    if not xs: return []
    while len(xs) > 1:
        xs = [merge(e, xs[i], xs[i+1], cap) if i+1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
    return xs[0]


def ge(u, k):
    return T if k <= 0 else (u[k-1] if k <= len(u) else F)


def lexge(e, A, B):
    prev = T
    for a, b in zip(A, B):
        e.add(-prev, a, -b)
        if prev == F: return
        nx = F if (a == T and b == F) or (a == F and b == T) else e.new()
        e.add(-prev, -a, -b, nx); e.add(-prev, a, b, nx)
        prev = nx


def girth(e, x):
    m, n = len(x), len(x[0])
    c, p = {}, {}
    for a, b in itertools.combinations(range(m), 2):
        for j in range(n): c[a, b, j] = e.AND(x[a][j], x[b][j])
        L = [c[a, b, j] for j in range(n)]
        p[a, b] = p[b, a] = e.OR(L)
        L = [l for l in L if l != F]
        for u, v in itertools.combinations(L, 2): e.add(-u, -v)
    for t in itertools.combinations(range(m), 3):
        for a, b, d in ((t[0], t[1], t[2]), (t[0], t[2], t[1]), (t[1], t[2], t[0])):
            pq, pr = p[b, d], p[a, d]
            if pq == F or pr == F or p[a, b] == F: continue
            k = (min(a, b), max(a, b))
            for j in range(n):
                if c[k + (j,)] != F: e.add(-c[k + (j,)], -pq, -pr, x[d][j])
    for q in itertools.combinations(range(m), 4):
        a = q[0]
        for b, d, f in ((q[1], q[2], q[3]), (q[1], q[3], q[2]), (q[2], q[1], q[3])):
            A, B, C, D = p[a, b], p[b, d], p[d, f], p[f, a]
            if F in (A, B, C, D): continue
            e.add(-A, -B, -C, -D, p[a, d]); e.add(-A, -B, -C, -D, p[b, f])
    return p


def encode(m, n, E, U, d0, es, degs=None, rowmin=0, colmin=0, esum=0, opts=(), leaf=None):
    """Root row 0 of degree d0 whose neighbours 0..d0-1 have degrees es (non-increasing).
    U(a,b): proved upper bound on ex(a,b).  degs: optional dict {row: exact degree} (cube).
    Returns (enc, x) or None if excluded by the ball lemma on these degrees alone."""
    e = Enc()
    assert len(es) == d0 and list(es) == sorted(es, reverse=True)
    x = [[None]*n for _ in range(m)]
    x[0] = [T if j < d0 else F for j in range(n)]
    blocks = []; r = 1
    for j, k in enumerate(es):
        blocks.append(list(range(r, r+k-1))); r += k-1
    R = r
    if R > m: return None
    for j in range(d0):
        for a in range(1, m): x[a][j] = T if a in blocks[j] else F
    for a in range(1, m):
        for j in range(d0, n): x[a][j] = e.new()
    C3 = d0
    if leaf is not None:
        # full depth-4 tree: degs gives all D2 degrees, leaf the D3 column degrees in order
        j = d0; w = R
        for a in range(1, R):
            for k in range(degs[a]-1):
                for b in range(1, m): x[b][j] = F
                x[a][j] = T
                for i in range(leaf[j-d0]-1):
                    if w >= m: return None
                    x[w][j] = T; w += 1
                j += 1
        C3 = j; assert len(leaf) == C3-d0
        for a in range(1, R):
            for j in range(C3, n): x[a][j] = F
        e.D4 = w
    xt = [[x[a][j] for a in range(m)] for j in range(n)]
    p = girth(e, x)
    q = girth(e, xt)
    # degrees
    cap = 13
    rd = [total(e, [[l] for l in x[a] if l != F], cap) for a in range(m)]
    cd = [total(e, [[l] for l in xt[j] if l != F], cap) for j in range(n)]
    for a in range(m):
        e.add(ge(rd[a], rowmin)); e.add(-ge(rd[a], cap))
    for j in range(n):
        e.add(ge(cd[j], colmin)); e.add(-ge(cd[j], cap))
    if esum:
        for a in range(m):
            for j in range(n):
                if x[a][j] == F: continue
                for t in range(1, esum):   # deg a <= t -> deg j >= esum-t
                    e.add(-x[a][j], ge(rd[a], t+1), ge(cd[j], esum-t))
    for dd in (rd, cd):
        s = total(e, dd, E+1)
        e.add(ge(s, E)); e.add(-ge(s, E+1))
    # distance <= 3 relation
    t3 = [[None]*n for _ in range(m)]
    for v in range(m):
        for j in range(n):
            if x[v][j] == T: t3[v][j] = T; continue
            L = [x[v][j]] + [e.AND(p[v, a], x[a][j]) for a in range(m) if a != v]
            t3[v][j] = e.OR(L)
    if 'att' in opts:
        for v in range(m):
            for w in range(m):
                if w == v or p[v, w] == T: continue
                y = [e.AND(x[w][j], t3[v][j]) for j in range(n)]
                y = [l for l in y if l != F]
                for a, b in itertools.combinations(y, 2): e.add(-a, -b, p[v, w])
    bigR = [total(e, [[p[v, a]] for a in range(m) if a != v and p[v, a] != F], m) for v in range(m)]
    bigC = [total(e, [[t3[v][j]] for j in range(n) if t3[v][j] != F], n) for v in range(m)]
    colC = [total(e, [[q[j, l]] for l in range(n) if l != j and q[j, l] != F], n) for j in range(n)]
    colR = [total(e, [[t3[v][j]] for v in range(m) if t3[v][j] != F], m) for j in range(n)]
    # ball lemma
    def ub(a, b):
        return U(a, b) if a >= 0 and b >= 0 else -10**6
    for r in range(1, m+1):
        for c in range(1, n+1):
            if m-1 + c + ub(m-r, n-c) < E and (c == 1 or m-1 + c-1 + ub(m-r, n-c+1) >= E or r == 1):
                for v in range(m): e.add(-ge(bigR[v], r-1), -ge(bigC[v], c))
                break
    for c in range(1, n+1):
        for r in range(1, m+1):
            if n-1 + r + ub(m-r, n-c) < E:
                for j in range(n): e.add(-ge(colC[j], c-1), -ge(colR[j], r))
                break
    # deletion lemmas on balls (README: D2, DE, D4)
    if 'nolow' not in opts:
        def D2(deg, near, far, M, N, u):
            # root side M: deg d, near = |same side within 2|-1, far = |other side within 3|
            for d in range(1, cap):
                for r in range(1, M+1):
                    L = E + 1 - r - u(M-r, N-d) if N >= d else 0
                    if L > 0: e.add(-ge(deg, d), -ge(near, r-1), ge(far, L))
        for v in range(m): D2(rd[v], bigR[v], bigC[v], m, n, ub)
        for j in range(n): D2(cd[j], colC[j], colR[j], n, m, lambda a, b: ub(b, a))
        # DE: edge v-j, deg j>=r, deg v>=k: R(v)+C(j) >= E+1-U(m-r,n-k)
        for v in range(m):
            for j in range(n):
                if x[v][j] == F: continue
                for r in range(1, 8):
                    for k in range(1, 8):
                        L = E + 1 - ub(m-r, n-k)
                        if r > 1 and L <= E + 1 - ub(m-r+1, n-k): continue   # implied by (r-1,k)
                        if k > 1 and L <= E + 1 - ub(m-r, n-k+1): continue   # implied by (r,k-1)
                        for A in range(1, L):      # R(v)<=A -> C(j)>=L-A
                            if L - A > n: continue
                            e.add(-x[v][j], -ge(cd[j], r), -ge(rd[v], k), ge(bigR[v], A), ge(colC[j], L-A-1))
    if 'd4' in opts:
        for v in range(m):
            q4 = []
            for w in range(m):
                if w == v: continue
                q4.append(e.OR([e.AND(x[w][j], t3[v][j]) for j in range(n)]))
            N4 = total(e, [[l] for l in q4 if l != F], m)
            for r in range(1, m+1):
                for c in range(1, n+1):
                    L = E + 1 - ub(m-r, n-c) - c
                    if L > 1: e.add(-ge(bigR[v], r-1), -ge(bigC[v], c), ge(bigC[v], c+1), ge(N4, L-1))
    # root maximality: key (C, deg)
    for v in range(1, m):
        for k in range(1, n+1): e.add(-ge(bigC[v], k), ge(bigC[0], k))
        for k in range(1, n+1):   # C(v)>=k & C(0)<=k -> deg v <= d0
            e.add(-ge(bigC[v], k), ge(bigC[0], k+1), -ge(rd[v], d0+1))
    # order inside blocks, then lex on remaining rows and columns
    for B in blocks:
        for a, b in zip(B, B[1:]):
            for k in range(1, cap+1): e.add(-ge(rd[b], k), ge(rd[a], k))
    for a in range(R, m-1):
        if leaf is None or all(x[a][j] == x[a+1][j] for j in range(C3)): lexge(e, x[a], x[a+1])
    for j in range(C3, n-1): lexge(e, xt[j], xt[j+1])
    if degs:
        for a, d in degs.items():
            e.add(ge(rd[a], d)); e.add(-ge(rd[a], d+1))
    e.bigC = bigC; e.rd = rd; e.blocks = blocks; e.R = R
    return e, x


def write(e, path):
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (e.nv, len(e.cl)))
        f.write(''.join(' '.join(map(str, c + [0])) + '\n' for c in e.cl))
