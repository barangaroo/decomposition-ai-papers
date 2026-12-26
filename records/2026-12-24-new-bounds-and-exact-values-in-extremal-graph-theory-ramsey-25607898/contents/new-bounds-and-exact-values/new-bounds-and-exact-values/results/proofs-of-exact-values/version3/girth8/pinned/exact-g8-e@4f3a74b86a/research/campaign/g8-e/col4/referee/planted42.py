"""Real graphs with columns 2,3,4 (few of size 2), planted in enc42; generators and types checked.  Sources: published graphs (both orientations), W(3) and GQ(4,2) minus points/lines, published graphs minus points."""
import sys, os, glob, random
from collections import Counter
import lv, planted; from planted import g6, w3, gq42, climb, solve, CERT; sys.path.insert(0, '..'); import enc42
C = Counter()
def clean(M, L):
    L = [set(l) for l in L]
    while True:
        L = [l for l in L if 2 <= len(l) <= 4]; d = Counter(v for l in L for v in l); low = {v for v in d if d[v] < 3}
        if not low: break
        L = [l - low for l in L]
    ix = {v: i for i, v in enumerate(sorted({v for l in L for v in l}))}; return len(ix), [tuple(sorted(ix[v] for v in l)) for l in L]
def rename(M, L, c):
    d = Counter(v for l in L for v in l); th = {p: sorted([l for l in L if p in l and l != c], key=lambda l: -len(l)) for p in c}; n = lambda p, k: sum(len(l) == k for l in th[p]); typ = lambda p: (d[p], n(p, 4), n(p, 2))
    o = sorted(c, key=typ, reverse=True); ty = tuple(map(typ, o)); o += [v for p in list(o) for l in th[p] for v in l if v != p]; assert len(set(o)) == len(o); s = set(o); o += [v for v in range(M) if v not in s]
    q = {v: i for i, v in enumerate(o)}; return ty, [frozenset(q[v] for v in l) for l in L]
def gencheck(M, ty, B, G):
    assert sorted(x for g, l in B.lines for x in l) + B.outer == list(range(4, M))
    for i, (d, f, h) in enumerate(ty): assert sorted(len(l) for g, l in B.lines if g == i) == [1] * h + [2] * (d - 1 - f - h) + [3] * f
    S = Counter((frozenset([g] + l), ty[g]) for g, l in B.lines)
    for p in G: assert sorted(p) == list(range(M)) and all(p[p[i]] == i for i in range(M)) and all(ty[p[i]] == ty[i] for i in range(4)) and Counter((frozenset(p[v] for v in l), t) for l, t in S) == S
def test(nm, M, L, rnd, k, zmax):
    z = sum(len(l) == 2 for l in L); y = sum(len(l) == 4 for l in L)
    if not y or not 1 <= z <= zmax: return False
    assert lv.girth8(M, L); R = sorted(Counter(v for l in L for v in l).values(), reverse=True); assert min(R) >= 3 and len(R) == M; ts = {}
    for c in L:
        if len(c) == 4: ty, N = rename(M, L, c); ts.setdefault(ty, []).append(N)
    al = enc42.types(R, y, z); rs = enc42.roots(R, y, z)
    if not (all(t in al for t in ts) and any(t in rs for t in ts)): C['BAD types'] += 1; print('BAD TYPES', nm, R, y, z, set(ts), flush=True)
    C['graphs', nm] += 1; C['z', z] += 1
    for ty in rnd.sample(sorted(ts), min(k, len(ts))):
        B = enc42.Ball(M, ty); G = B.generators(); gencheck(M, ty, B, G); U = climb(M, R, rnd.choice(ts[ty]), G); a = solve(enc42.build(R, y, z, ty, True, U), 100); C['planted', a] += 1; C['planted with h>0'] += any(h for d, f, h in ty); C['planted with NH>0'] += z > sum(h for d, f, h in ty)
        if a != 'SAT': print('BAD PLANTED', nm, a, R, y, z, ty, L, flush=True)
        if rnd.random() < .5: b = solve(enc42.build(R, y, z - 1 if z > sum(h for d, f, h in ty) else z + 1, ty, True, U), 100); C['planted with z off by one', b] += 1
    return True
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1])); src = []
    for f in sorted(glob.glob(CERT)):
        m = int(f.split('_m')[1].split('_')[0]); N, E = g6(open(f).read()); src += [(m, [[a for a, b in E if b == j] for j in range(m, N)]), (N - m, [[b - m for a, b in E if a == i] for i in range(m)])]
    for M, L in src:
        d = Counter(v for l in L for v in l)
        if all(2 <= len(l) <= 4 for l in L) and len(d) == M and min(d.values()) >= 3: test('published', M, L, rnd, 3, 99)
    print(dict(C), flush=True); i = 0
    while i < int(sys.argv[2]):
        x = rnd.random(); nm, (M, L) = ('W3', w3()) if x < .4 else ('GQ42', gq42()) if x < .6 else ('pub', rnd.choice(src)); k = set(); p = list(range(M)); rnd.shuffle(p); t = {'W3': 1, 'GQ42': 2, 'pub': 1}[nm]; ex = 3
        for v in p:                                            # every line loses at most t points, up to 3 lines lose one more
            c = [len(k & set(l)) for l in L if v in l]; 
            if max(c) < t or max(c) == t and c.count(t) <= ex and rnd.random() < .5: ex -= c.count(t) if max(c) == t else 0; k.add(v)
        L = [set(l) - k for l in L]; r = rnd.choice([0, 0, .05, .1]) if nm != 'GQ42' else 0; L = [set(rnd.sample(sorted(l), 4)) if len(l) > 4 else l for l in L if rnd.random() >= r]; M, L = clean(M, L)
        if L and test(nm, M, L, rnd, 2, 6): i += 1; i % 10 or print(i, dict(C), flush=True)
    print('END', dict(C))
