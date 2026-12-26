"""Realisable instances from W(3), GQ(4,2), the published graphs and random sub-structures; enc4 must accept each true (R,y,type), planted and free."""
import sys, os, glob, random, itertools, subprocess
from collections import Counter
import lv; sys.path.insert(0, '..'); import enc4
W = os.environ['WORK']; CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'
CERT = '/home/user/decomposition.ai/research/results/bipartite-girth8-rect/certs/*.g6'
def g6(s):
    s = s.strip(); n = ord(s[0]) - 63; bits = [(ord(c) - 63) >> k & 1 for c in s[1:] for k in range(5, -1, -1)]; E = []; k = 0
    for j in range(n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E
def clean(M, L):
    """keep lines of size 3,4; strip points of degree < 3 from the lines (a line may shrink 4->3), repeat"""
    L = [set(l) for l in L]
    while True:
        L = [l for l in L if len(l) >= 3]; L = [l for l in L if len(l) <= 4]; d = Counter(v for l in L for v in l); low = {v for v in d if d[v] < 3}
        if not low: break
        L = [l - low for l in L]
    ix = {v: i for i, v in enumerate(sorted({v for l in L for v in l}))}; return len(ix), [tuple(sorted(ix[v] for v in l)) for l in L]
def w3():
    P = [p for p in itertools.product(range(3), repeat=4) if any(p) and next(x for x in p if x) == 1]; om = lambda a, b: (a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2]) % 3
    nb = {p: {q for q in P if q != p and om(p, q) == 0} for p in P}; ln = {frozenset({p, q} | (nb[p] & nb[q])) for p in P for q in nb[p]}
    ln = {l for l in ln if len(l) == 4}; ix = {p: i for i, p in enumerate(P)}; assert len(ln) == 40; return 40, [tuple(ix[p] for p in l) for l in ln]
def gq42():
    """GQ(2,4) = 27 lines of the cubic surface; dual: 45 points, 27 lines of size 5"""
    P = [('a', i) for i in range(6)] + [('b', i) for i in range(6)] + [('c', i, j) for i in range(6) for j in range(i)]; T = []
    for i in range(6):
        for j in range(6):
            if i != j: T.append((('a', i), ('b', j), ('c', max(i, j), min(i, j))))
    c = P[12:]; T += [t for t in itertools.combinations(c, 3) if len({x for y in t for x in y[1:]}) == 6]; assert len(T) == 45
    return 45, [tuple(k for k, t in enumerate(T) if p in t) for p in P]
def rename(M, L, c):
    d = Counter(v for l in L for v in l); th = {p: sorted([l for l in L if p in l and l != c], key=lambda l: -len(l)) for p in c}; typ = lambda p: (d[p], sum(len(l) == 4 for l in th[p]))
    o = sorted(c, key=typ, reverse=True); ty = tuple(map(typ, o)); o += [v for p in list(o) for l in th[p] for v in l if v != p]; assert len(set(o)) == len(o); o += [v for v in range(M) if v not in set(o)]
    q = {v: i for i, v in enumerate(o)}; return ty, [frozenset(q[v] for v in l) for l in L]
def climb(M, R, L, G):
    hi, lo = max(R), min(R)
    def key(L):
        d = Counter(v for l in L for v in l); J = {(a, b) for l in L for a in l for b in l if a < b}
        return tuple(d[v] >= k for k in range(hi, lo, -1) for v in range(4, M)) + tuple(e in J for e in itertools.combinations(range(M), 2)), J
    k = key(L); go = True
    while go:
        go = False
        for p in G:
            N = [frozenset(p[v] for v in l) for l in L]; z = key(N)
            if z[0] > k[0]: k, L, go = z, N, True
    return k[1]
def gencheck(M, ty, B, G):
    ball = [(frozenset(range(4)), 'root')] + [(frozenset([g] + l), ty[g]) for g, l in B.lines]; S = Counter(ball)
    for p in G:
        assert sorted(p) == list(range(M)) and all(p[p[i]] == i for i in range(M)) and all(ty[p[i]] == ty[i] for i in range(4))
        assert Counter((frozenset(p[v] for v in l), t) for l, t in ball) == S
def solve(b, to):
    f = '%s/pl_%d.cnf' % (W, os.getpid()); enc4.write(f, *b); r = subprocess.run([CAD, '-q', '-t', str(to), f], capture_output=True).returncode; os.remove(f); return {10: 'SAT', 20: 'UNSAT', 0: 'TO'}.get(r, r)
def test(name, M, L, rnd, k, freeM, to):
    if not L or not any(len(l) == 4 for l in L): return
    assert lv.girth8(M, L); d = Counter(v for l in L for v in l); R = sorted(d.values(), reverse=True); y = sum(len(l) == 4 for l in L); assert min(R) >= 3 and len(R) == M
    ts = {}; 
    for c in L:
        if len(c) == 4: ty, N = rename(M, L, c); ts.setdefault(ty, []).append(N)
    rs = enc4.roots(R, y); al = enc4.types(R, y); ok = all(t in al for t in ts) and any(t in rs for t in ts)
    if not ok: print('BAD TYPES', name, R, y, set(ts), flush=True); C['bad types'] += 1
    C['graphs ' + name] += 1
    for ty in rnd.sample(sorted(ts), min(k, len(ts))):
        B = enc4.Ball(M, ty); G = B.generators(); gencheck(M, ty, B, G); U = climb(M, R, rnd.choice(ts[ty]), G); a = solve(enc4.build(R, y, ty, True, U), 120); C['planted', a] += 1
        if a != 'SAT': print('BAD PLANTED', name, a, M, R, y, ty, L, flush=True)
        if M <= freeM:
            a = solve(enc4.build(R, y, ty), to); C['free', a] += 1
            if a == 'UNSAT': print('BAD FREE', name, M, R, y, ty, L, flush=True)
            C['free M=%d' % M, a] += 1
C = Counter()
if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); C = Counter(); src = []
    for f in sorted(glob.glob(CERT)):
        m = int(f.split('_m')[1].split('_')[0]); N, E = g6(open(f).read()); 
        A = [[a for a, b in E if b == j] for j in range(m, N)]; Bt = [[b - m for a, b in E if a == i] for i in range(m)]; assert all(a < m <= b for a, b in E)
        for o, (mm, L) in (('', (m, A)), ('T', (N - m, Bt))):
            d = Counter(v for l in L for v in l); full = all(len(l) in (3, 4) for l in L) and len(d) == mm and min(d.values()) >= 3
            src.append((mm, L))
            if full and len(sys.argv) < 4: test('published', mm, L, rnd, 3, 25, 20)
    print(dict(C), flush=True)
    for i in range(n):
        z = rnd.random(); M, L = w3() if z < .45 else gq42() if z < .6 else rnd.choice(src); nm = 'W3sub' if z < .45 else 'GQ42sub' if z < .6 else 'pubsub'
        kill = set(rnd.sample(range(M), rnd.randrange(1, max(2, M // 3)))); L = [set(l) - kill for l in L]
        L = [set(rnd.sample(sorted(l), rnd.choice([3, 4]))) if len(l) > 4 else l for l in L]
        L = [l for l in L if rnd.random() > rnd.choice([0, 0, .05, .1])]; M, L = clean(M, L)
        if L: test(nm, M, L, rnd, 2, 25, 20)
        if i % 10 == 9: print(i + 1, dict(C), flush=True)
    print(C)
