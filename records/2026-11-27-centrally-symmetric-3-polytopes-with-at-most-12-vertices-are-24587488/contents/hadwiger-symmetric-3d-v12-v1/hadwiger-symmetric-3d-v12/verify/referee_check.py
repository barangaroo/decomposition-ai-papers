#!/usr/bin/env python3
"""Referee check for the paper's proof (exact arithmetic, Python 3 standard library only).

Part A re-implements, independently of the Lean file and of enum_v12_dual.py, the five
finite case tables (T1-T5 of the paper) and prints their counts.

Part B tests the geometric lemmas of the paper on explicit centrally symmetric
3-polytopes with at most 12 vertices, in exact rational arithmetic:
  * Lemma (pair criterion): u, w are illuminated by a common direction
    iff u and -w lie on no common facet;
  * independence number of the link graph is <= 3 unless P is a parallelepiped;
  * isolated class => every facet contains +v0 or -v0, the equator is a cycle with
    antipodal shift m-1, the breakpoint mask is "proper", and EVERY proper cyclic
    interval of upper facets is cut off by a direction (polar polygon lemma);
  * the proof's own route produces three pairs of opposite directions, which are then
    checked directly against every vertex.
Tests are evidence for the lemmas, not a proof.  Usage: referee_check.py [suite.json]
"""
import sys, json, random
from fractions import Fraction as Fr
from itertools import combinations

# ----------------------------------------------------------------------------- Part A
def table_T1():
    pairs = list(combinations(range(6), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    def matchings3():
        out = []
        def rec(rem, cur):
            if not rem:
                out.append(tuple(cur)); return
            a = rem[0]
            for b in rem[1:]:
                rec([x for x in rem if x not in (a, b)], cur + [idx[(a, b)]])
        rec(list(range(6)), [])
        return out
    M3 = matchings3()
    assert len(M3) == 15
    quads = [[idx[p] for p in combinations(q, 2)] for q in combinations(range(6), 4)]
    splits = []
    for A in combinations(range(6), 3):
        if 0 in A:
            Bc = [x for x in range(6) if x not in A]
            splits.append([idx[tuple(sorted((a, b)))] for a in A for b in Bc])
    cnt = dict(alpha_le_3=0, alpha_le_3_no_pm=0, iso=0, split_noiso=0, leaf_rest=0, bad=0)
    for g in range(1 << 15):
        if any(all(not (g >> e) & 1 for e in q) for q in quads):
            continue
        cnt['alpha_le_3'] += 1
        if any(all((g >> e) & 1 for e in M) for M in M3):
            continue
        cnt['alpha_le_3_no_pm'] += 1
        deg = [sum((g >> idx[tuple(sorted((v, w)))]) & 1 for w in range(6) if w != v) for v in range(6)]
        if 0 in deg: cnt['iso'] += 1
        elif any(all(not (g >> e) & 1 for e in s) for s in splits): cnt['split_noiso'] += 1
        elif 1 in deg: cnt['leaf_rest'] += 1
        else: cnt['bad'] += 1
    assert cnt['bad'] == 0
    return cnt

def equator_table(m):
    """Masks B of Z_N, N = 2m-2: returns (#proper, #proper with second isolated class,
    #proper admitting two intervals covering all m-1 equator classes, failures)."""
    N, h = 2 * m - 2, m - 1
    proper = second = cover = 0
    fails = []
    for mask in range(1 << N):
        B = [i for i in range(N) if (mask >> i) & 1]
        k = len(B)
        if k < 3: continue
        arcs = []
        ok = True
        for a, b in zip(B, B[1:] + [B[0] + N]):
            if b - a >= h: ok = False; break
            arcs.append(frozenset(t % N for t in range(a, b + 1)))
        if not ok: continue
        low = [frozenset((t + h) % N for t in A) for A in arcs]
        def good(I):
            if len(I) <= 1: return True
            if len(I) == 2:
                x, y = sorted(I)
                return y - x == 1 or (x == 0 and y == N - 1)
            return False
        if not all(good(A & L) for A in arcs for L in low): continue
        proper += 1
        allF = arcs + low
        share = lambda x, y: any(x in F and y in F for F in allF)
        if any(all(share(p, q) and share(p, (q + h) % N) for q in range(h) if q != p) for p in range(h)):
            second += 1
        Ip = [frozenset(r for r in range(k) if j in arcs[r]) for j in range(N)]
        Im = [frozenset(r for r in range(k) if (j + h) % N in arcs[r]) for j in range(N)]
        csets = set()
        for r0 in range(k):
            for L in range(1, k):
                J = frozenset((r0 + t) % k for t in range(L))
                c = frozenset(j % h for j in range(N) if Ip[j] <= J and not (Im[j] & J))
                if c: csets.add(c)
        full = frozenset(range(h))
        if any(a | b == full for a in csets for b in csets): cover += 1
        else: fails.append(B)
    return proper, second, cover, fails

def table_T2():
    """Family IV: 9-cycle (w0..w7, v5) = (0..7, 8); 9 = -v5, 10 = v0, 11 = -v0."""
    opp = [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 11, 10]
    cyc_edges = {frozenset((i, (i + 1) % 9)) for i in range(9)}
    base_edges = cyc_edges | {frozenset(opp[x] for x in e) for e in cyc_edges}
    proper = hits = 0
    for mask in range(1 << 9):
        B = [i for i in range(9) if (mask >> i) & 1]
        if len(B) < 3: continue
        ups = []
        for a, b in zip(B, B[1:] + [B[0] + 9]):
            ups.append(frozenset([10] + [t % 9 for t in range(a, b + 1)]))
        lows = [frozenset(opp[x] for x in F) for F in ups]
        F = ups + lows + [frozenset((7, 8, 0)), frozenset((3, 9, 4))]
        if any(x in f and opp[x] in f for f in F for x in f): continue
        edges = base_edges | {frozenset((10, b)) for b in B} | {frozenset((11, opp[b])) for b in B}
        if not all(len(f & g) <= 1 or (f & g) in edges for f, g in combinations(F, 2)): continue
        proper += 1
        share = lambda x, y: any(x in f and y in f for f in F)
        reps = [0, 1, 2, 3, 8, 10]
        link = {(a, b): not (share(reps[a], reps[b]) and share(reps[a], opp[reps[b]]))
                for a, b in combinations(range(6), 2)}
        E = lambda a, b: link[(min(a, b), max(a, b))]
        alpha_ok = all(any(E(a, b) for a, b in combinations(q, 2)) for q in combinations(range(6), 4))
        def pm(rem):
            if not rem: return True
            a = rem[0]
            return any(E(a, b) and pm([x for x in rem if x not in (a, b)]) for b in rem[1:])
        iso = any(not any(E(a, b) for b in range(6) if b != a) for a in range(6))
        if alpha_ok and not pm(list(range(6))) and not iso: hits += 1
    return proper, hits

# ----------------------------------------------------------------------------- Part B
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def sub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2])
def neg(a): return (-a[0], -a[1], -a[2])

def hull(P):
    """Facets of conv(P) (0 interior): dict {normal n with <n,x> <= 1 : frozenset of indices}."""
    F = {}
    for i, j, k in combinations(range(len(P)), 3):
        n = cross(sub(P[j], P[i]), sub(P[k], P[i]))
        if n == (0, 0, 0): continue
        b = dot(n, P[i])
        if b == 0: continue
        n = tuple(Fr(x) / b for x in n)
        if all(dot(n, p) <= 1 for p in P):
            F[n] = frozenset(t for t, p in enumerate(P) if dot(n, p) == 1)
    return F

def feasible(Ns):
    """A direction d with <n,d> < 0 for all n in Ns (Ns spanning R^3), or None."""
    rays = []
    for a, b in combinations(Ns, 2):
        c = cross(a, b)
        if c == (0, 0, 0): continue
        for r in (c, neg(c)):
            if all(dot(n, r) <= 0 for n in Ns): rays.append(r)
    if not rays: return None
    d = tuple(sum(r[t] for r in rays) for t in range(3))
    return d if all(dot(n, d) < 0 for n in Ns) else None

class Poly:
    def __init__(self, half):
        self.m = len(half)
        self.V = [tuple(Fr(x) for x in v) for v in half] + [tuple(-Fr(x) for x in v) for v in half]
        self.F = hull(self.V)
        self.at = {v: [n for n, S in self.F.items() if v in S] for v in range(2 * self.m)}
        # every listed point must be a vertex (on >= 3 facets) and the points distinct
        self.ok = (len(self.F) >= 4 and len(set(self.V)) == 2 * self.m
                   and all(len(self.at[v]) >= 3 for v in range(2 * self.m)))
    def opp(self, v): return (v + self.m) % (2 * self.m)
    def share(self, u, w): return any(u in S and w in S for S in self.F.values())
    def illum(self, d, v): return all(dot(n, d) < 0 for n in self.at[v])
    def pairs_cover(self, ds):
        return all(any(self.illum(d, v) or self.illum(neg(d), v) for d in ds) for v in range(2 * self.m))

def max_matching(m, E):
    best = []
    def rec(rem, cur):
        nonlocal best
        if len(cur) > len(best): best = list(cur)
        if len(rem) < 2: return
        a = rem[0]
        rec(rem[1:], cur)
        for b in rem[1:]:
            if (a, b) in E: rec([x for x in rem if x not in (a, b)], cur + [(a, b)])
    rec(list(range(m)), [])
    return best

STATS = dict(bodies=0, parallelepipeds=0, pair_tests=0, via_matching=0, via_isolated=0,
             interval_tests=0, isolated_bodies=0)

def check_body(half, tag):
    P = Poly(half)
    if not P.ok: return False
    m = P.m
    STATS['bodies'] += 1
    # pair criterion (Lemma 2)
    for u in range(2 * m):
        for w in range(2 * m):
            d = feasible(P.at[u] + P.at[w])
            assert (d is not None) == (not P.share(u, P.opp(w))), (tag, 'pair criterion')
            if d is not None: assert P.illum(d, u) and P.illum(d, w)
            STATS['pair_tests'] += 1
    E = {(i, j) for i, j in combinations(range(m), 2)
         if not (P.share(i, j) and P.share(i, P.opp(j)))}
    is_para = (m == 4 and len(P.F) == 6)
    indep4 = any(all((a, b) not in E for a, b in combinations(q, 2)) for q in combinations(range(m), 4))
    assert indep4 == is_para, (tag, 'independence number')
    if is_para:
        STATS['parallelepipeds'] += 1; return True
    if m > 6: return True
    iso = [i for i in range(m) if not any((min(i, j), max(i, j)) in E for j in range(m) if j != i)]
    if iso and m >= 4:
        STATS['isolated_bodies'] += 1
        ds_iso = check_isolated(P, iso[0], tag)
    M = max_matching(m, E)
    if m - len(M) <= 3:
        ds = []
        for i, j in M:
            w = j if not P.share(i, P.opp(j)) else P.opp(j)
            d = feasible(P.at[i] + P.at[w]); assert d is not None
            ds.append(d)
        used = {x for e in M for x in e}
        ds += [P.V[i] for i in range(m) if i not in used]
        assert len(ds) <= 3 and P.pairs_cover(ds), (tag, 'matching route')
        STATS['via_matching'] += 1
    else:
        assert iso and m >= 5, (tag, 'no matching and no isolated class: contradicts the proof')
        assert ds_iso is not None and P.pairs_cover(ds_iso), (tag, 'isolated route')
        STATS['via_isolated'] += 1
    return True

def check_isolated(P, c0, tag):
    m = P.m; N = 2 * m - 2; h = m - 1
    v0, w0 = c0, P.opp(c0)
    up = {n: S for n, S in P.F.items() if v0 in S}
    lo = {n: S for n, S in P.F.items() if w0 in S}
    assert len(up) + len(lo) == len(P.F), (tag, 'facet avoiding both apexes')
    # equator cycle from the link of v0
    adj = {}
    for S in P.F.values():
        for a, b in combinations(sorted(S), 2):
            if sum(1 for T in P.F.values() if a in T and b in T) == 2:
                adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    eq = [v for v in range(2 * m) if v not in (v0, w0)]
    for v in eq: assert len(adj[v] - {v0, w0}) == 2, (tag, 'equator not a cycle')
    cyc = [eq[0]]; prev = None
    while True:
        nxt = [x for x in adj[cyc[-1]] - {v0, w0} if x != prev]
        prev = cyc[-1]
        if nxt[0] == cyc[0] and len(cyc) > 2: break
        cyc.append(nxt[0])
    assert len(cyc) == N, (tag, 'equator length')
    pos = {v: i for i, v in enumerate(cyc)}
    for v in eq: assert (pos[P.opp(v)] - pos[v]) % N == h, (tag, 'antipodal shift')
    B = sorted(pos[v] for v in adj[v0])
    k = len(B)
    arcs = []
    for a, b in zip(B, B[1:] + [B[0] + N]):
        A = frozenset(t % N for t in range(a, b + 1))
        assert b - a < h
        S = frozenset([v0] + [cyc[t] for t in A])
        assert S in up.values(), (tag, 'upper facet is not an arc')
        arcs.append(A)
    normals = [next(n for n, S in up.items() if S == frozenset([v0] + [cyc[t] for t in A])) for A in arcs]
    low = [frozenset((t + h) % N for t in A) for A in arcs]
    for A in arcs:
        for L in low:
            I = sorted(A & L)
            assert len(I) <= 1 or (len(I) == 2 and (I[1] - I[0] == 1 or I == [0, N - 1])), (tag, 'proper')
    # polar polygon lemma: every proper cyclic interval is cut off
    covers = []
    for r0 in range(k):
        for L in range(1, k):
            J = {(r0 + t) % k for t in range(L)}
            u = feasible([normals[r] for r in J] + [neg(normals[s]) for s in range(k) if s not in J])
            assert u is not None, (tag, 'interval not separable', sorted(J))
            STATS['interval_tests'] += 1
            cl = set()
            for j in range(N):
                pred = all(r in J for r in range(k) if j in arcs[r]) and \
                       not any(s in J for s in range(k) if (j + h) % N in arcs[s])
                assert pred == P.illum(u, cyc[j]), (tag, 'illumination rule')
                if pred: cl.add(j % h)
            covers.append((frozenset(cl), u))
    full = frozenset(range(h))
    for (c1, u1), (c2, u2) in combinations(covers, 2):
        if c1 | c2 == full:
            return [u1, u2, P.V[v0]]
    return None

def drum_dual(poly2d):
    """P = polar of conv(+-(p,1)): every facet of P contains (0,0,1) or (0,0,-1)."""
    pts = [(Fr(x), Fr(y), Fr(1)) for x, y in poly2d]
    pts = pts + [neg(p) for p in pts]
    F = hull(pts)
    half = []
    for n in F:
        if neg(n) not in half: half.append(n)
    return half

def main():
    print('== Part A: independent recount of the finite case tables ==')
    t1 = table_T1(); print('T1 graphs on 6 classes:', t1)
    assert t1['alpha_le_3_no_pm'] == 2803
    p, h = table_T2(); print('T2 family IV: proper complexes = %d, with alpha<=3, nu<=2, no isolated = %d' % (p, h))
    assert h == 0
    for m, name in ((6, 'T3'), (5, 'T4'), (4, 'T5')):
        pr, sec, cov, fails = equator_table(m)
        print('%s equator masks m=%d: proper=%d second_isolated=%d two_interval_cover=%d failures=%s'
              % (name, m, pr, sec, cov, fails))
        if m >= 5: assert sec == 0 and cov == pr
        else: assert fails == [[0, 2, 4], [1, 3, 5]]
    pr, sec, cov, fails = equator_table(7)
    print('(not used in the proof) equator masks m=7: proper=%d two_interval_cover=%d' % (pr, cov))
    assert cov == pr
    print('== Part B: geometric lemmas on explicit polytopes (exact rationals) ==')
    rng = random.Random(20261127)
    n_rand = 0
    while n_rand < 400:
        m = rng.choice([3, 4, 5, 5, 6, 6, 6])
        half = [tuple(rng.randint(-9, 9) for _ in range(3)) for _ in range(m)]
        try:
            if check_body(half, 'rand'): n_rand += 1
        except ZeroDivisionError:
            pass
    print('random symmetric polytopes checked:', n_rand)
    n_drum = 0
    shapes = []
    for _ in range(4000):
        if n_drum >= 150: break
        k = rng.choice([3, 4, 5, 5, 5, 6, 6, 7, 8])
        pts = [(rng.randint(-7, 7), rng.randint(-7, 7)) for _ in range(k)]
        if rng.random() < 0.4:  # force parallel edges: centrally symmetric polygon about a point
            cx, cy = rng.randint(-2, 2), rng.randint(-2, 2)
            pts = pts[:k // 2 + 1]; pts = pts + [(2 * cx - x, 2 * cy - y) for x, y in pts]
        # need (0,0) strictly inside and convex position: let hull() decide through Poly.ok
        try:
            half = drum_dual(pts)
        except ZeroDivisionError:
            continue
        if not (4 <= len(half) <= 6): continue
        try:
            if check_body(half, 'drum'):
                n_drum += 1; shapes.append(len(half))
        except ZeroDivisionError:
            pass
    print('apex-type polytopes (duals of drums) checked:', n_drum, 'by m:', {m: shapes.count(m) for m in (4, 5, 6)})
    if len(sys.argv) > 1:
        suite = json.load(open(sys.argv[1]))['bodies']
        n_s = 0
        for b in suite:
            if 'half_vertices' not in b: continue   # the asymmetric control
            half = [tuple(Fr(x) for x in v) for v in b['half_vertices']]
            if len(half) <= 6:
                if check_body(half, b['id']): n_s += 1
        print('benchmark bodies with <= 12 vertices checked:', n_s)
    print('stats:', STATS)
    print('REFEREE CHECK PASSED')

if __name__ == '__main__':
    main()
