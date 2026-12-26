#!/usr/bin/env python3
"""Rooted encoder for ex(m,n;{C4,C6}) (bipartite graphs, girth >= 8). See README.md for the proofs.

LEVEL (m,n,k,R): "there is an m x n 0/1 matrix, girth >= 8, exactly k ones, every row sum >= R".
SUBCASE (S; t; g) of a level: moreover row 0 is a root of type (S;t;g):
  every row has at most S rows at distance 2, row 0 has exactly S, and every row with exactly S
  has degree <= d = deg(row 0);
  row 0 is on columns 0..d-1, which have t_1>=...>=t_d further ones (sum t = S);
  rows 1..S (L2) are grouped in branches, t_i of them on column i-1; rows S+1..m-1 (L4) are zero on
  columns 0..d-1;
  row a in 1..S has exactly g_a ones in columns d..n-1, these blocks being consecutive from column d.
subcases(m,n,k,R) lists all types that Lemmas 1-3 leave open. If all are UNSAT the level is empty.

Usage: encode_root.py m n k R S t1,..,td g1,..,gS [-o out.cnf]
       encode_root.py m n k R --list
"""
import argparse, itertools, sys


def tmin(n, k):
    """min of sum_c d_c(d_c-1) over n integer column degrees with sum k."""
    q, r = divmod(k, n)
    return (n - r) * q * (q - 1) + r * (q + 1) * q


def noninc(length, mx, mn, budget):
    """non-increasing tuples with entries in [mn,mx] and sum <= budget."""
    if length == 0:
        yield ()
        return
    for a in range(min(mx, budget - mn * (length - 1)), mn - 1, -1):
        for r in noninc(length - 1, a, mn, budget - a):
            yield (a,) + r


def subcases(m, n, k, R):
    if k > n + m * m // 4:                  # star bound
        return
    T = tmin(n, k)
    for S in range(-(-T // m), m):          # Lemma 1
        q = m - 1 - S
        for d in range(R, n + 1):
            fr = n - d
            if k > S + n + fr + q * q // 4:  # Lemma 2
                continue
            for t in noninc(d, S, 0, S):
                if sum(t) == S:
                    for g in l2(d, q, fr, k - d - S, t, max(R - 1, 0), R):
                        yield S, t, g


def l2(d, q, fr, need, t, gm, R):
    S = sum(t)

    def rec(i, acc, tot):
        if i == d or t[i] == 0:
            core = need - tot               # ones of the L4 rows
            if q * R <= core <= fr + q * q // 4:   # row sums; Lemma 2
                yield acc
            return
        left = S - len(acc) - t[i]
        for b in noninc(t[i], fr, gm, fr - tot - gm * left):
            if i and t[i] == t[i - 1] and b > acc[-t[i]:]:
                continue                    # equal branches sorted by degree tuple
            yield from rec(i + 1, acc + b, tot + sum(b))
    yield from rec(0, (), 0)


def build(m, n, k, R, S, t, g):
    d = len(t)
    assert sum(t) == S == len(g) and S <= m - 1 and d + sum(g) <= n
    top = 0
    cl = []

    def new():
        nonlocal top
        top += 1
        return top
    x = [[new() for _ in range(n)] for _ in range(m)]
    # fixed part: row 0, columns 0..d-1, rows 1..S
    ones = {(0, j) for j in range(d)}
    r, c = 1, d
    for i, ti in enumerate(t):
        for _ in range(ti):
            ones.add((r, i))
            ones.update((r, j) for j in range(c, c + g[r - 1]))
            c += g[r - 1]
            r += 1
    for a in range(m):
        for j in range(n):
            if a <= S or j < d:
                cl.append([x[a][j] if (a, j) in ones else -x[a][j]])
    F = range(d, n)
    # p[a,b] <-> rows a,b share a column;  C4: at most one;  C6: triangle-free line system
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
        """unary sum of two unary numbers (exact in both directions)"""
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
        return l[0] if l else []

    def atleast(o, v, pre=()):
        if v > 0:
            cl.append(list(pre) + ([o[v - 1]] if v <= len(o) else []))

    def atmost(o, v, pre=()):
        if v < len(o):
            cl.append(list(pre) + ([-o[v]] if v >= 0 else []))
    L4 = range(S + 1, m)
    deg = {a: count([x[a][j] for j in F]) for a in L4}
    # exact number of ones
    tot = []
    for a in L4:
        tot = merge(tot, deg[a])
        atleast(deg[a], R)
    core = k - d - S - sum(g)
    atleast(tot, core)
    atmost(tot, core)
    # root maximality and Lemma 1
    acc = []
    for a in range(1, m):
        ps = count([p[a, b] for b in range(m) if b != a])
        atmost(ps, S)
        pre = [-ps[S - 1]] if S > 0 else []
        if a in L4:
            atmost(deg[a], d, pre)
        elif g[a - 1] + 1 > d:
            cl.append(pre)
        acc = merge(acc, ps[:S])
    atleast(acc, tmin(n, k) - S)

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
    for j in range(d, n - 1):
        lex([x[a][j] for a in range(1, m)], [x[a][j + 1] for a in range(1, m)])
    for a in range(S + 1, m - 1):
        lex([x[a][j] for j in F], [x[a + 1][j] for j in F])
    return top, cl, x


def simplify(top, cl, keep=()):
    """Unit propagation to fixpoint; drop satisfied clauses and false literals; renumber.
    Equisatisfiable. Returns (nvars, clauses, map old var -> new var or bool)."""
    val = [0] * (top + 1)
    occ = {}
    for i, c in enumerate(cl):
        for l in c:
            occ.setdefault(l, []).append(i)
    left = [len(c) for c in cl]
    sat = [False] * len(cl)
    stack = [c[0] for c in cl if len(c) == 1]
    if any(not c for c in cl):
        return 1, [[1], [-1]], {}
    while stack:
        l = stack.pop()
        v = abs(l)
        s = 1 if l > 0 else -1
        if val[v] == s:
            continue
        if val[v] == -s:
            return 1, [[1], [-1]], {}
        val[v] = s
        for i in occ.get(l, ()):
            sat[i] = True
        for i in occ.get(-l, ()):
            left[i] -= 1
            if not sat[i]:
                if left[i] == 0:
                    return 1, [[1], [-1]], {}
                if left[i] == 1:
                    for u in cl[i]:
                        if val[abs(u)] == 0:
                            stack.append(u)
                            break
    mp = {}
    out = []
    for i, c in enumerate(cl):
        if sat[i]:
            continue
        o = []
        for l in c:
            v = abs(l)
            if val[v] == 0:
                w = mp.setdefault(v, len(mp) + 1)
                o.append(w if l > 0 else -w)
        out.append(o)
    full = dict(mp)
    for v in range(1, top + 1):
        if val[v]:
            full[v] = val[v] > 0
    return max(len(mp), 1), out, full


def cnf_text(m, n, k, R, S, t, g, want_map=False):
    top, cl, x = build(m, n, k, R, S, t, g)
    nv, c2, mp = simplify(top, cl)
    s = "p cnf %d %d\n" % (nv, len(c2)) + "".join(" ".join(map(str, c)) + " 0\n" for c in c2)
    return (s, x, mp) if want_map else s


def main():
    ap = argparse.ArgumentParser()
    for v in "mnkR":
        ap.add_argument(v, type=int)
    ap.add_argument("S", type=int, nargs="?"); ap.add_argument("t", nargs="?"); ap.add_argument("g", nargs="?", default="")
    ap.add_argument("-o", "--out"); ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    f = open(a.out, "w") if a.out else sys.stdout
    if a.list:
        for S, t, g in subcases(a.m, a.n, a.k, a.R):
            f.write("%d %s %s\n" % (S, ",".join(map(str, t)), ",".join(map(str, g))))
        return
    p = lambda s: tuple(map(int, s.split(","))) if s else ()
    f.write(cnf_text(a.m, a.n, a.k, a.R, a.S, p(a.t), p(a.g)))


if __name__ == "__main__":
    main()
