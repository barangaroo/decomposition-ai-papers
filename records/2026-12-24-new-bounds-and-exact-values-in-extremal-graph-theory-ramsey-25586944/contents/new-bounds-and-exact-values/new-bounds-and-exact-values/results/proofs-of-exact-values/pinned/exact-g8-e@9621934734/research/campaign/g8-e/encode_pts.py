#!/usr/bin/env python3
"""CNF: is there a triangle-free linear hypergraph (all lines of size >=2) on m points with
at least L lines and total excess sum(|line|-2) >= W, in which point 0 has collinearity degree
D = max, with prescribed line sizes through 0?   See PROOF.md for the equivalence with
girth>=8 bipartite graphs and for the soundness of every option.

usage: encode_pts.py m L W D parts out.cnf [--gamma] [--amin A:B+C:D]
  parts: dash-separated list of (line size - 1) of the lines through point 0 ; sum(parts)=D.
         "-" : no structure at point 0 and no degree cap (D ignored).
"""
import argparse, itertools, sys
from pysat.card import CardEnc, EncType, ITotalizer

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int); ap.add_argument('L', type=int); ap.add_argument('W', type=int)
    ap.add_argument('D', type=int); ap.add_argument('parts'); ap.add_argument('out')
    ap.add_argument('--amin', default='', help='comma list of A:B : every point has >=A lines of size>=3 or >=B lines of size 2')
    ap.add_argument('--cap', type=int, default=0, help='degree cap for all points (default D)')
    ap.add_argument('--exact', action='store_true', help='exactly L lines and excess exactly W')
    ap.add_argument('--tie', action='store_true', help='points with degree D have at most as many big lines as point 0')
    ap.add_argument('--gamma', action='store_true', help='redundant: |E(Gamma)| >= L+2W')
    ap.add_argument('--nosb', action='store_true')
    ap.add_argument('--maxline', type=int, default=0, help='no line has more points than this')
    a = ap.parse_args()
    m = a.m; cl = []; top = 0
    def new():
        nonlocal top; top += 1; return top
    P = {}
    for i, j in itertools.combinations(range(m), 2): P[i, j] = P[j, i] = new()
    T = {}
    for t in itertools.combinations(range(m), 3):
        v = new(); T[t] = v; i, j, k = t
        cl += [[-v, P[i, j]], [-v, P[i, k]], [-v, P[j, k]], [v, -P[i, j], -P[i, k], -P[j, k]]]
    tri = lambda x, y, z: T[tuple(sorted((x, y, z)))]
    # diamond-free: two triangles on a common edge span a K4
    for i, j in itertools.combinations(range(m), 2):
        for k, l in itertools.combinations([x for x in range(m) if x != i and x != j], 2):
            cl.append([-tri(i, j, k), -tri(i, j, l), P[k, l]])
    # F[i,j] : i<j are the two smallest points of a line ;  G[i,j,k]: ... and k is a further point
    F = {}
    for i, j in itertools.combinations(range(m), 2):
        f = new(); F[i, j] = f; low = [tri(i, j, c) for c in range(j) if c != i]
        cl.append([-f, P[i, j]])
        for t in low: cl.append([-f, -t])
        cl.append([f, -P[i, j]] + low)
    G = []
    for (i, j, k), t in T.items():
        g = new(); G.append(g)
        cl += [[-g, F[i, j]], [-g, t], [g, -F[i, j], -t]]
    def atleast(lits, b):
        nonlocal top
        if b <= 0: return
        c = CardEnc.atleast(lits=lits, bound=b, top_id=top, encoding=EncType.totalizer)
        cl.extend(c.clauses); top = max(top, c.nv)
    def atmost(lits, b):
        nonlocal top
        if b >= len(lits): return
        c = CardEnc.atmost(lits=lits, bound=b, top_id=top, encoding=EncType.seqcounter)
        cl.extend(c.clauses); top = max(top, c.nv)
    atleast([F[k] for k in sorted(F)], a.L)
    atleast(G, a.W)
    if a.exact: atmost([F[k] for k in sorted(F)], a.L); atmost(G, a.W)
    if a.gamma: atleast([P[i, j] for i, j in itertools.combinations(range(m), 2)], a.L + 2 * a.W)
    if a.maxline:
        s = a.maxline
        if s == 3:
            for i, j in itertools.combinations(range(m), 2):
                for k, l in itertools.combinations([x for x in range(m) if x != i and x != j], 2):
                    cl.append([-tri(i, j, k), -tri(i, j, l)])
        else:
            for c in itertools.combinations(range(m), s + 1):
                cl.append([-P[c[0], x] for x in c[1:]] + [-P[c[1], x] for x in c[2:]])
    blocks = []
    if a.parts != '-':
        parts = [int(x) for x in a.parts.replace(',', '-').split('-')]
        assert sum(parts) == a.D and parts == sorted(parts, reverse=True)
        x = 1
        for s in parts: blocks.append(list(range(x, x + s))); x += s
        blk = {v: b for b, B in enumerate(blocks) for v in B}
        for v in range(1, m): cl.append([P[0, v] if v <= a.D else -P[0, v]])
        for u, v in itertools.combinations(range(1, a.D + 1), 2):
            cl.append([P[u, v] if blk[u] == blk[v] else -P[u, v]])
        for v in range(1, m): atmost([P[v, u] for u in range(m) if u != v], a.cap or a.D)
    rules = [tuple(map(int, r.split(':'))) for r in a.amin.replace('+', ',').split(',') if r]
    if rules:
        def counter(lits, hi):
            """outputs o[0..hi-1] with  o[k] -> at least k+1 of lits  (one direction only)"""
            prev = []
            for x in lits:
                cur = []
                for k in range(min(hi, len(prev) + 1)):
                    o = new(); cur.append(o)
                    # o -> prev[k] or (x and prev[k-1])
                    pk = [prev[k]] if k < len(prev) else []
                    cl.append([-o, x] + pk)
                    if k > 0: cl.append([-o, prev[k - 1]] + pk)
                prev = cur
            return prev
        A = max(r[0] for r in rules); B = max(r[1] for r in rules)
        for v in range(m):
            oth = [u for u in range(m) if u != v]; R = []; Q = []
            for u in oth:
                # r -> u is the smallest other point of a line of size>=3 through v
                r = new(); R.append(r)
                cl.append([-r] + [tri(v, u, w) for w in oth if w > u])
                for w in oth:
                    if w < u: cl.append([-r, -tri(v, u, w)])
                # q -> {v,u} is a line of size 2
                q = new(); Q.append(q); cl.append([-q, P[v, u]])
                for w in oth:
                    if w != u: cl.append([-q, -tri(v, u, w)])
            ca = counter(R, A); cb = counter(Q, B)
            for (x, y) in rules: cl.append([ca[x - 1], cb[y - 1]])
    if a.tie:
        # lo: at least k+1 of lits -> o[k]   (one direction)
        def lower(lits, hi):
            prev = []
            for x in lits:
                cur = []
                for k in range(min(hi, len(prev) + 1)):
                    o = new(); cur.append(o)
                    if k < len(prev): cl.append([-prev[k], o])
                    cl.append([-x, o] + ([-prev[k - 1]] if k > 0 else []))
                prev = cur
            return prev
        a0 = sum(1 for s in parts if s > 1)
        for v in range(1, m):
            oth = [u for u in range(m) if u != v]; big = []
            for u in oth:
                r = new(); big.append(r)     # r <- u is smallest other point of a big line through v
                for w in oth:
                    if w > u: cl.append([r, -tri(v, u, w)] + [tri(v, u, c) for c in oth if c < u])
            dg = lower([P[v, u] for u in oth], a.D); bg = lower(big, a0 + 1)
            if len(bg) > a0: cl.append([-dg[a.D - 1], -bg[a0]])
    # symmetry breaking: lex-leader (row-major upper triangle maximal) for listed permutations
    order = [(i, j) for i, j in itertools.combinations(range(m), 2)]
    def leader(pi):
        x = []; y = []; seen = set()
        for i, j in order:
            q = tuple(sorted((pi[i], pi[j])))
            if q == (i, j): continue
            # involution: once pair {(i,j),q} seen, later copy is implied by equality
            if frozenset(((i, j), q)) in seen: continue
            seen.add(frozenset(((i, j), q)))
            x.append(P[i, j]); y.append(P[q])
        e = None
        for t in range(len(x)):
            pre = [] if e is None else [-e]
            cl.append(pre + [x[t], -y[t]])
            if t < len(x) - 1:
                n = new()
                cl.append(pre + [x[t], n]); cl.append(pre + [-y[t], n])
                e = n
    if not a.nosb:
        idp = list(range(m)); perms = []
        def transp(i, j):
            p = idp[:]; p[i], p[j] = j, i; perms.append(p)
        if a.parts == '-':
            for i, j in itertools.combinations(range(m), 2): transp(i, j)
        else:
            for B in blocks:
                for i, j in itertools.combinations(B, 2): transp(i, j)
            for i, j in itertools.combinations(range(a.D + 1, m), 2): transp(i, j)
            for A, B in itertools.combinations(blocks, 2):
                if len(A) == len(B):
                    for r in range(len(A)):
                        p = idp[:]
                        for q in range(len(A)):
                            u, v = A[q], B[(q + r) % len(A)]; p[u] = v; p[v] = u
                        perms.append(p)
        for p in perms: leader(p)
    with open(a.out, 'w') as f:
        f.write('p cnf %d %d\n' % (top, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
if __name__ == '__main__': main()
