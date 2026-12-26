#!/usr/bin/env python3
"""Rooted encoder.  See SOUNDNESS.md for the written proof of every constraint group.

build(m, n, E, U) returns a CNF that is satisfiable iff there is a bipartite graph with
sides m (rows), n (columns), girth >= 10 and exactly E edges, PROVIDED U(a,b) is a true
upper bound on ex(a,b) for every pair that build() asks for (all recorded in `used`).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "results", "bipartite-girth10-rect", "certify"))
from encode import Enc, lex_geq, side_constraints, unary_counter, pair_rule, triple_rule, sum_rule  # noqa: E402


def merge(enc, A, B, cap):
    """A, B unary (A[i] <-> value_A >= i+1).  Returns unary of the sum up to `cap`
    (outputs beyond cap are not produced; O[cap-1] <-> sum >= cap)."""
    a, b = len(A), len(B)
    L = min(a + b, cap)
    O = [enc.new() for _ in range(L)]
    for i in range(a + 1):
        for j in range(b + 1):
            k = min(i + j, L)
            if k >= 1:  # a>=i & b>=j -> o>=i+j
                enc.add(([-A[i - 1]] if i else []) + ([-B[j - 1]] if j else []) + [O[k - 1]])
            if i + j + 1 <= L:  # a<=i & b<=j -> o<=i+j
                enc.add(([A[i]] if i < a else []) + ([B[j]] if j < b else []) + [-O[i + j]])
    return O


def total(enc, vecs, cap):
    vecs = [v for v in vecs]
    while len(vecs) > 1:
        vecs = [merge(enc, vecs[i], vecs[i + 1], cap) if i + 1 < len(vecs) else vecs[i]
                for i in range(0, len(vecs), 2)]
    return vecs[0]


class Model:
    pass


def build(m, n, E, U, dual=False, root='w', stars=2, p4=False, profile=None, blocks=False):
    enc = Enc()
    used = {}

    def ub(a, b):
        if a <= 0 or b <= 0:
            return 0
        k = (min(a, b), max(a, b))
        used[k] = U(*k)
        return used[k]

    x = [[enc.new() for j in range(n)] for a in range(m)]
    xt = [[x[a][j] for a in range(m)] for j in range(n)]
    side_constraints(enc, x)
    if dual:
        side_constraints(enc, xt)
    for a in range(m - 1):
        lex_geq(enc, x[a], x[a + 1])
    for j in range(n - 1):
        lex_geq(enc, xt[j], xt[j + 1])
    rlo = max(0, E - ub(m - 1, n))
    clo = max(0, E - ub(m, n - 1))
    M = Model()
    M.enc, M.x, M.used, M.rlo, M.clo = enc, x, used, rlo, clo
    if rlo * m > E or clo * n > E:
        # a side needs more than E edges: a small CNF refuted by counting alone
        M.trivial = True
        enc = M.enc = Enc()
        x = M.x = [[enc.new() for j in range(n)] for a in range(m)]
        vecs, k = (x, m) if rlo * m > E else ([list(c) for c in zip(*x)], n)
        lo = E // k + 1  # <= the proved minimum degree, and lo * k > E
        gs = [unary_counter(enc, v, lo) for v in vecs]
        for g in gs:
            enc.add([g[lo]])
        enc.add([-total(enc, [g[1:] for g in gs], E + 1)[E]])
        return M
    M.trivial = False
    # maximum degrees: the other vertices of the side have degree >= the minimum
    rhi = min(n, E - rlo * (m - 1))
    chi = min(m, E - clo * (n - 1))
    M.rhi, M.chi = rhi, chi
    T = max(rhi, chi) + 1
    rg = [unary_counter(enc, v, min(T, n)) for v in x]
    cg = [unary_counter(enc, v, min(T, m)) for v in xt]
    M.rg, M.cg = rg, cg
    for g, lo, hi in [(g, rlo, rhi) for g in rg] + [(g, clo, chi) for g in cg]:
        if lo >= 1:
            enc.add([g[lo]])
        if hi + 1 < len(g):
            enc.add([-g[hi + 1]])
    for gs, lo, hi, k in ((rg, rlo, rhi, m), (cg, clo, chi, n)):
        S = E - lo * k
        o = total(enc, [g[lo + 1:hi + 1] for g in gs], S + 1)
        if S >= 1:
            enc.add([o[S - 1]])
        if S < len(o):
            enc.add([-o[S]])
        # number of low-degree vertices on the side
        for t in range(lo, hi):
            f = (lambda q: ub(m - q, n)) if gs is rg else (lambda q: ub(m, n - q))
            q = 0
            while q < k - 2 and E - (q + 1) * t <= f(q + 1):
                q += 1
            if q >= k - 2:
                continue
            # at most q vertices with degree <= t, i.e. at least k-q with degree >= t+1
            c = total(enc, [[-g[t + 1]] for g in gs], q + 1)
            enc.add([-c[q]])
    # deletion of small trees
    es = E + 1 - ub(m - 1, n - 1)
    if es > rlo + clo:
        for a in range(m):
            for j in range(n):
                pair_rule(enc, rg[a], cg[j], es, guard=x[a][j])
    for (g, gd, k, A) in ((rg, "r", E - ub(m - 2, n), m), (cg, "c", E - ub(m, n - 2), n)):
        lo = rlo if gd == "r" else clo
        if k > 2 * lo:
            for a, b in itertools.combinations(range(A), 2):
                pair_rule(enc, g[a], g[b], k)
    if stars:
        for (y, g1, g2, l1, l2, side) in ((x, rg, cg, rlo, clo, "r"), (xt, cg, rg, clo, rlo, "c")):
            A, B = len(y), len(y[0])
            # stars with s light leaves (degree <= t): deg(centre) >= k_s - s*t
            hi2 = chi if side == "r" else rhi
            for t in range(l2, min(l2 + 3, hi2)):
                rules = []
                for s in range(1, min(B, len(g1[0]) - 1) + 1):
                    u = ub(m - 1, n - s) if side == "r" else ub(m - s, n - 1)
                    need = E + s - u - s * t
                    if need > max(l1, s):
                        rules.append((s, need))
                if not rules:
                    continue
                S = max(s for s, _ in rules)
                for a in range(A):
                    lt = []
                    for j in range(B):
                        v = enc.new()
                        lt.append(v)
                        enc.add([-y[a][j], g2[j][t + 1], v])
                        enc.add([-v, y[a][j]])
                        enc.add([-v, -g2[j][t + 1]])
                    c = unary_counter(enc, lt, S)
                    for s, need in rules:
                        enc.add([-c[s]] + ([g1[a][need]] if need < len(g1[a]) else []))
            for s in range(2, stars + 1):
                u = ub(m - 1, n - s) if side == "r" else ub(m - s, n - 1)
                k = E + s - u
                if k <= max(l1, s) + s * l2:
                    continue
                for a in range(A):
                    for q in itertools.combinations(range(B), s):
                        sum_rule(enc, [g1[a]] + [g2[j] for j in q], [l1] + [l2] * s, k,
                                 guard=tuple(y[a][j] for j in q))
    if p4:
        k = E + 3 - ub(m - 2, n - 2)
        if k > 2 * rlo + 2 * clo:
            for b in range(m):
                for j in range(n):
                    for l in range(n):
                        for a in range(m):
                            if l != j and a != b:
                                sum_rule(enc, [rg[a], cg[j], rg[b], cg[l]], [rlo, clo, rlo, clo],
                                         k, guard=(x[a][j], x[b][j], x[b][l]))
    # w(a) = number of rows at distance 2 from row a = sum of p[a][b]
    M.root = "w" if root == "w" and E > m else "deg"
    if M.root == "w":
        if E <= n:
            raise ValueError('root rule w needs E > n; use root="deg"')
        pv = {}
        for i, (a, b) in enumerate(itertools.combinations(range(m), 2)):
            pv[a, b] = pv[b, a] = m * n + (i + 1) * (n + 1)  # numbering of side_constraints
            assert enc.clauses[i * (4 * n + 1) + 3 * n] == [-pv[a, b]] + [pv[a, b] - n + j for j in range(n)]
        low = [None if rlo >= 2 else -rg[a][2] for a in range(m)]  # true iff deg a <= 1
        if low[0] is not None:
            enc.add([-low[0]])
        # with w = w(a): at least rlo own columns, w(rlo-1) at distance 3, and
        # w(rlo-1)(clo-1) rows at distance 4, all distinct by girth >= 10
        whi = min(m - 1, max(w for w in range(m) if rlo + w * max(0, rlo - 1) <= n
                             and 1 + w + w * max(0, rlo - 1) * max(0, clo - 1) <= m))
        wg = [unary_counter(enc, [pv[a, b] for b in range(m) if b != a], min(m - 1, whi + 1))
              for a in range(m)]
        M.wg, M.whi = wg, whi
        if whi + 1 <= m - 1:
            for a in range(m):
                enc.add([-wg[a][whi + 1]])
        q, r = divmod(E, n)
        P = (n - r) * q * (q - 1) + r * (q + 1) * q  # sum of c_j(c_j-1) is least when balanced
        M.wsum = P
        o = total(enc, [w[1:whi + 1] for w in wg], P)
        enc.add([o[P - 1]] if len(o) >= P else [])
    if profile is not None:
        assert E > n  # so some column has degree >= 2 and W >= 1
        # profile = {column size: multiplicity}; ball counting, SOUNDNESS.md section 5
        assert M.root == "w" and sum(profile.values()) == n
        assert sum(k * c for k, c in profile.items()) == E
        assert max(profile) <= chi and min(profile) >= clo
        for t in range(clo + 1, chi + 1):
            cnt = sum(c for k, c in profile.items() if k >= t)
            c = total(enc, [[g[t]] for g in cg], cnt + 1)
            if cnt:
                enc.add([c[cnt - 1]])
            if cnt < n:
                enc.add([-c[cnt]])
        W, q, slack = ball(m, profile)
        M.W, M.q, M.slack = W, q, slack
        budget = slack // 2
        assert slack >= 0 and slack % 2 == 0
        cost = []
        for a in range(m):
            top = len(wg[a]) - 1
            for i in range(1, m):  # (w-q)(w-q-1)/2 = sum of i over true "w >= q+1+i", "w <= q-i"
                if q + 1 + i <= top:
                    cost.append((wg[a][q + 1 + i], i))
                if q - i + 1 >= 1:
                    cost.append((-wg[a][q - i + 1], i))
        for a, b in itertools.combinations(range(m), 2):
            far = enc.new()  # forced true when a, b are at distance > 4
            cl = [far, pv[a, b]]
            for c in range(m):
                if c != a and c != b:
                    h = enc.new()
                    enc.add([-h, pv[a, c]])
                    enc.add([-h, pv[b, c]])
                    enc.add([h, -pv[a, c], -pv[b, c]])
                    cl.append(h)
            enc.add(cl)
            cost.append((far, 1))
        vecs = []
        for v, i in cost:
            if i > budget:
                enc.add([-v])
            else:
                vecs.append([v] * i)
        vecs.sort(key=len)
        if budget:
            o = total(enc, vecs, budget + 1)
            if len(o) > budget:
                enc.add([-o[budget]])
        o = total(enc, [w[1:whi + 1] for w in wg], W + 1)  # sum of w is exactly W
        enc.add([o[W - 1]] if len(o) >= W else [])
        if len(o) > W:
            enc.add([-o[W]])
    if root:
        def geq(g, h, guard, hi):  # guard -> deg g >= deg h
            for t in range(1, hi + 1):
                enc.add([-v for v in guard] + [-h[t], g[t]])
        if M.root == "w":
            for a in range(1, m):
                esc = [] if low[a] is None else [low[a]]
                for t in range(1, len(wg[0])):
                    enc.add(esc + [-wg[a][t], wg[0][t]])  # w(0) >= w(a), if deg a >= 2
                    for u in range(max(2, rlo + 1), rhi + 1):  # equal w: deg 0 >= deg a
                        enc.add([-wg[a][t], -rg[a][u], rg[0][u]]
                                + ([wg[0][t + 1]] if t + 1 < len(wg[0]) else []))
        else:
            for a in range(1, m):
                geq(rg[0], rg[a], (), rhi)
        for j in range(n - 1):
            geq(cg[j], cg[j + 1], (x[0][j + 1],), chi)
        for a in range(1, m - 1):
            for j in range(rhi):
                geq(rg[a], rg[a + 1], (x[0][j], x[a][j], x[a + 1][j]), rhi)
        if blocks:  # SOUNDNESS.md section 6: equal columns of row 0 sorted by largest row degree
            for j in range(rhi - 1):
                diff = []
                for t in range(clo + 1, chi + 1):
                    v = enc.new()  # v -> deg col j >= t > deg col j+1
                    enc.add([-v, cg[j][t]])
                    enc.add([-v, -cg[j + 1][t]])
                    diff.append(v)
                for t in range(rlo + 1, rhi + 1):
                    has = []
                    for a in range(1, m):
                        v = enc.new()  # v -> row a is on column j and has degree >= t
                        enc.add([-v, x[a][j]])
                        enc.add([-v, rg[a][t]])
                        has.append(v)
                    any_ = enc.new()
                    enc.add([-any_] + has)
                    for b in range(1, m):
                        enc.add([-x[0][j + 1], -x[b][j + 1], -rg[b][t], any_] + diff)
    return M


def ball(m, profile):
    """(W, q, slack) of the ball-counting identity for a column profile"""
    W = sum(k * (k - 1) * c for k, c in profile.items())
    Q = sum(k * (k - 1) ** 2 * c for k, c in profile.items())
    q = W // m
    return W, q, m * m - m - W + Q - (2 * q + 1) * W + q * (q + 1) * m


def profiles(m, n, E, lo):
    """All column profiles with sizes >= lo that ball counting does not exclude."""
    out = []

    def rec(k, left, tot, d):  # sizes >= k remain to be chosen for `left` columns, sum `tot`
        if left == 0:
            if tot == 0:
                big = max(d)
                W, q, slack = ball(m, d)
                Q = sum(j * (j - 1) ** 2 * c for j, c in d.items())
                w = [big - 1] * big + [0] * (m - big)
                if sum(w) > W:
                    return
                for _ in range(W - sum(w)):
                    w[w.index(min(w))] += 1
                if slack >= 0 and m + W + sum(v * v for v in w) - Q <= m * m:
                    out.append(dict(d))
            return
        if k > m or k * left > tot:
            return
        for c in range(left, -1, -1):
            if c * k <= tot:
                if c:
                    d[k] = c
                rec(k + 1, left - c, tot - c * k, d)
                d.pop(k, None)

    rec(max(lo, 0), n, E, {})
    return out


def write(enc, path, units=()):
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (enc.nv, len(enc.clauses) + len(units)))
        buf = []
        for c in enc.clauses:
            buf.append(" ".join(map(str, c)) + " 0\n")
            if len(buf) > 100000:
                f.write("".join(buf))
                buf = []
        f.write("".join(buf))
        for u in units:
            f.write("%d 0\n" % u)
