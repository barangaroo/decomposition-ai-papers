#!/usr/bin/env python3
"""False-UNSAT tests: random girth-8 graphs with column sizes 2, 3 and 4 only and all row degrees >= 3 are built by hill climbing; for every size-4 column the graph is numbered,
moved to the lex-largest numbering reachable by the generators, and its joins are fixed as units.  The CNF must be SAT, and UNSAT with one degree or type changed."""
import itertools, os, random, subprocess, sys, enc42 as enc4, decode
from collections import Counter
S = os.environ.get('WORK', '/tmp'); CAD = os.path.dirname(os.path.abspath(__file__)) + '/../../../f42-work/bin/cadical'
def grow(M, rnd, p4):
    """random partial linear space without triangles, line sizes 2/3/4; None unless all degrees >= 3"""
    L = []; J = [set() for _ in range(M)]
    for step in range(5400):
        l = rnd.sample(range(M), 4 if rnd.random() < p4 else 3) if step < 5000 else rnd.sample(range(M), 2)
        if len(l) == 2 and sum(len(q) == 2 for q in L) >= CAP: continue
        if any(b in J[a] or J[a] & J[b] for a, b in itertools.combinations(l, 2)): continue
        L.append(l)
        for a in l: J[a] |= set(l) - {a}
    while L:                                                    # delete points of degree < 3 repeatedly (whole lines through them go too)
        d = Counter(v for l in L for v in l); bad = {v for v in d if d[v] < 3}
        if not bad: break
        L = [l for l in L if not bad & set(l)]
    pts = sorted({v for l in L for v in l}); ix = {v: i for i, v in enumerate(pts)}; return len(pts), [[ix[v] for v in l] for l in L]
def run(R, y, z, ty, U, sb=True):
    f = S + '/t42_%d.cnf' % os.getpid(); enc4.write(f, *enc4.build(R, y, z, ty, sb, U)); r = subprocess.run([CAD, '-q', f], capture_output=True).returncode; os.remove(f); return r == 10
def number(M, L, c):
    deg = Counter(v for l in L for v in l); on = lambda p: [l for l in L if p in l and l is not c]; F = lambda p: sum(len(l) == 4 for l in on(p)); E = lambda p: sum(len(l) == 2 for l in on(p))
    root = sorted(c, key=lambda p: (-deg[p], -F(p), -E(p))); ty = tuple((deg[p], F(p), E(p)) for p in root); o = list(root)
    for p in root:
        for l in sorted(on(p), key=lambda l: -len(l)): o += [v for v in l if v != p]
    assert len(set(o)) == len(o); o += [v for v in range(M) if v not in o]; pos = {v: i for i, v in enumerate(o)}
    return ty, [sorted(pos[v] for v in l) for l in L]
def lexmax(M, R0, ty, L):
    B = enc4.Ball(M, ty); G = B.generators(); hi, lo = max(R0), min(R0); rest = B.second + B.outer; prs = list(itertools.combinations(range(M), 2))
    def key(L):
        d = Counter(v for l in L for v in l); J = {x for l in L for x in itertools.combinations(sorted(l), 2)}; return [d[v] >= k for k in range(hi, lo, -1) for v in rest] + [x in J for x in prs]
    best = key(L); ch = True
    while ch:
        ch = False
        for p in G:
            N = [[p[v] for v in l] for l in L]; k = key(N)
            if k > best: best, L, ch = k, N, True
    return {x for l in L for x in itertools.combinations(sorted(l), 2)}
if __name__ == '__main__':
    CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9; rnd = random.Random(int(sys.argv[1])); want = int(sys.argv[2]); n = bad = 0; seen = Counter()
    while n < want:
        M, L = grow(rnd.choice([22, 24, 26, 28, 30, 34, 38, 42]), rnd, rnd.choice([.1, .3, .5]))
        if not L or not any(len(l) == 4 for l in L) or M < 15: continue
        assert decode.girth8(M, L); R = sorted(Counter(v for l in L for v in l).values(), reverse=True); y = sum(len(l) == 4 for l in L)
        c = rnd.choice([l for l in L if len(l) == 4]); ty, N = number(M, L, c); U = lexmax(M, R, ty, N); s = max(enc4.score(number(M, L, x)[0]) for x in L if len(x) == 4)
        z = sum(len(l) == 2 for l in L); a = run(R, y, z, ty, U); b = not run([R[0] + 1] + R[1:], y, z, ty, U)
        g = ty in enc4.types(R, y, z) and s >= enc4.smin(R, y); n += 1; bad += not (a and b and g); seen[M, y, z] += 1
        if not (a and b and g): print('BAD', M, y, z, ty, R, a, b, g, flush=True)
    print(n, 'graphs, bad', bad, dict(seen))
