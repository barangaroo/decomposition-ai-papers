#!/usr/bin/env python3
"""CNF encoder: is there an m x n bipartite graph, girth >= 8 (no C4, no C6), with EXACTLY E
edges, satisfying the optional side conditions below?   Needs only stdlib + python-sat.

Usage: encode_root.py m n E out.cnf [--rowmin=a] [--colmin=b] [--rowmax=a] [--colmax=b]
         [--root=D | --rootge=D] [--tree=s,t,k ...] [--sb=root|none] 

Variables: x[a][j] = a*n+j+1 (edge row a -- column j); c[a,b,j] <-> x[a][j] & x[b][j];
p[a,b] <-> OR_j c[a,b,j] ("rows a,b have a common column"); exact unary degree counters.
C4: for rows a<b at most one j has c[a,b,j].
C6: for distinct rows a,b,d and a column j: c[a,b,j] & p[b,d] & p[a,d] -> x[d][j].
    Sound and complete given C4: see README.md, Lemma E.
Side conditions (all invariant under row/column permutations, except --root*):
  --rowmin/--colmin/--rowmax/--colmax : degree bounds.
  --tree=s,t,k : every path/star tree with s rows and t columns (s+t <= 4) has degree sum
     >= k.  (1,1): edge; (2,1),(1,2): 3-vertex paths; (2,2): 4-vertex paths;
     (3,1),(1,3): stars.  Justification: README.md, Lemma T.
  --root=D : row 0 has degree exactly D; --rootge=D : row 0 has degree >= D.
Symmetry breaking (default): rows 1..m-1 lexicographically non-increasing and all columns
lexicographically non-increasing.  Row 0 is NOT compared with the other rows.
README.md, Lemma S, proves this sound for any choice of row 0.
"""
import itertools as it, sys
from pysat.card import CardEnc, EncType


def build(m, n, E, rowmin=0, colmin=0, rowmax=None, colmax=None, root=None, rootge=None,
          trees=(), sb="root"):
    cls = []; top = m * n
    add = cls.append
    X = lambda a, j: a * n + j + 1

    def new():
        nonlocal top
        top += 1
        return top

    c = {}; p = {}
    for a, b in it.combinations(range(m), 2):
        for j in range(n):
            v = c[a, b, j] = c[b, a, j] = new()
            add([-v, X(a, j)]); add([-v, X(b, j)]); add([v, -X(a, j), -X(b, j)])
        v = p[a, b] = p[b, a] = new()
        add([-v] + [c[a, b, j] for j in range(n)])
        for j in range(n):
            add([v, -c[a, b, j]])
        for j, l in it.combinations(range(n), 2):
            add([-c[a, b, j], -c[a, b, l]])
    for t in it.combinations(range(m), 3):
        for d in t:
            a, b = [q for q in t if q != d]
            for j in range(n):
                add([-c[a, b, j], -p[b, d], -p[a, d], X(d, j)])

    # exact unary counters: g[t] <-> degree >= t, for t = 1..len
    def counter(vec):
        prev = []                      # prev[t-1] <-> (prefix sum >= t), t = 1..len(prefix)
        for k, v in enumerate(vec):
            cur = []
            for t in range(1, k + 2):
                w = new()
                hi = prev[t - 1] if t <= k else False       # prefix >= t
                lo = True if t == 1 else prev[t - 2]        # prefix >= t-1
                # w <-> hi | (lo & v)
                if hi is not False: add([-hi, w])
                add([-v, w] + ([] if lo is True else [-lo]))
                h = [] if hi is False else [hi]
                add([-w, v] + h)
                if lo is not True: add([-w, lo] + h)
                cur.append(w)
            prev = cur
        return prev
    rows = [[X(a, j) for j in range(n)] for a in range(m)]
    cols = [[X(a, j) for a in range(m)] for j in range(n)]
    R = [counter(v) for v in rows]; C = [counter(v) for v in cols]
    ge = lambda g, t: True if t <= 0 else (g[t - 1] if t <= len(g) else False)
    def unit(l, sign):             # assert l (sign=True) or not l; l may be a constant
        if l is True or l is False:
            if l is not sign: add([1]); add([-1])
        else:
            add([l if sign else -l])
    for gs, lo, hi in ((R, rowmin, rowmax), (C, colmin, colmax)):
        for g in gs:
            if lo > 0: unit(ge(g, lo), True)
            if hi is not None and hi < len(g): add([-ge(g, hi + 1)])
    if root is not None:
        unit(ge(R[0], root), True); unit(ge(R[0], root + 1), False)
    if rootge is not None:
        unit(ge(R[0], rootge), True)

    def sumrule(gs, lows, k, guard):
        """guard -> sum of degrees >= k, given degree_i >= lows[i]."""
        def rec(i, acc, cl):
            if i == len(gs) - 1:
                if k - acc > lows[i]:
                    l = ge(gs[i], k - acc)
                    add(guard + cl + ([l] if l is not False else []))
                return
            for s in range(lows[i], k - acc - sum(lows[i + 1:])):
                l = ge(gs[i], s + 1)
                rec(i + 1, acc + s, cl + ([l] if l is not False else []))
        rec(0, 0, [])
    r0, c0 = rowmin, colmin
    for s, t, k in trees:
        if (s, t) == (1, 1):
            for a in range(m):
                for j in range(n): sumrule([R[a], C[j]], [r0, c0], k, [-X(a, j)])
        elif (s, t) in ((2, 1), (3, 1)):
            for j in range(n):
                for q in it.combinations(range(m), s):
                    sumrule([R[a] for a in q] + [C[j]], [r0] * s + [c0], k, [-X(a, j) for a in q])
        elif (s, t) in ((1, 2), (1, 3)):
            for a in range(m):
                for q in it.combinations(range(n), t):
                    sumrule([C[j] for j in q] + [R[a]], [c0] * t + [r0], k, [-X(a, j) for j in q])
        elif (s, t) == (2, 2):
            for a, b in it.permutations(range(m), 2):      # path a - j - b - l
                for j, l in it.permutations(range(n), 2):
                    sumrule([R[a], C[j], R[b], C[l]], [r0, c0, r0, c0], k,
                            [-X(a, j), -X(b, j), -X(b, l)])
        else:
            raise ValueError("unsupported tree")

    def lex_geq(A, B):
        pre = []
        for t in range(len(A)):
            add(pre + [A[t], -B[t]])
            if t < len(A) - 1:
                e = new()
                add(pre + [-A[t], -B[t], e]); add(pre + [A[t], B[t], e])
                pre = [-e]
    if sb == "root":
        for a in range(1, m - 1): lex_geq(rows[a], rows[a + 1])
        for j in range(n - 1): lex_geq(cols[j], cols[j + 1])

    cnf = CardEnc.equals(lits=[v for r in rows for v in r], bound=E, top_id=top,
                         encoding=EncType.totalizer)
    cls.extend(cnf.clauses); top = max(top, cnf.nv)
    return top, cls


def main():
    pos = [a for a in sys.argv[1:] if not a.startswith("--")]
    m, n, E = map(int, pos[:3]); kw = {"trees": []}
    for o in sys.argv[1:]:
        if o.startswith("--"):
            k, v = o[2:].split("=", 1)
            if k == "tree": kw["trees"].append(tuple(map(int, v.split(","))))
            elif k == "sb": kw["sb"] = v
            elif k in ("rowmin", "colmin", "rowmax", "colmax", "root", "rootge"): kw[k] = int(v)
            else: sys.exit("unknown option " + o)
    top, cls = build(m, n, E, **kw)
    with open(pos[3], "w") as f:
        f.write("p cnf %d %d\n" % (top, len(cls)))
        f.writelines(" ".join(map(str, c)) + " 0\n" for c in cls)


if __name__ == "__main__":
    main()
