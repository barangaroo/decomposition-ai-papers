#!/usr/bin/env python3
"""testC.py SEED COUNT grow|gq : false-UNSAT tests of encC.build.  A girth-8 graph with column sizes 3, 4 and degrees >= 3 is built, its arrangement is read off, any size-4 line is the root,
its joins are fixed as units in the lex-largest numbering: SAT expected; after one change of the arrangement (a degree, or a meeting removed): UNSAT.
grow: test4.grow.  gq: the quadrangle Q(4,3) minus 7-9 points of an ovoid (all size-4 lines then reach every point) minus random lines, so that the cover clauses are used."""
import itertools, os, random, subprocess, sys, encC, enc4, test4, decode, conf6
from collections import Counter
def q43():
    F = range(3); norm = lambda v: next(x for x in v if x) == 1; P = [v for v in itertools.product(F, repeat=5) if any(v) and norm(v) and (v[0] ** 2 + v[1] * v[2] + v[3] * v[4]) % 3 == 0]
    b = lambda u, v: (2 * u[0] * v[0] + u[1] * v[2] + u[2] * v[1] + u[3] * v[4] + u[4] * v[3]) % 3 == 0
    L = {frozenset(w for w in P if b(u, w) and b(v, w)) for u, v in itertools.combinations(P, 2) if b(u, v)}; assert len(P) == 40 and len(L) == 40 and {len(l) for l in L} == {4}
    O = [o for h in itertools.product(F, repeat=5) if any(h) for o in [[p for p in P if sum(a * x for a, x in zip(h, p)) % 3 == 0]] if len(o) == 10 and all(not b(u, v) for u, v in itertools.combinations(o, 2))]
    return P, [sorted(l) for l in L], O
def gq(rnd, Q=[]):
    if not Q: Q.append(q43())
    P, L, O = Q[0]; o = rnd.choice(O); D = set(rnd.sample(o, rnd.choice([7, 8, 9, 9]))); L = [[v for v in l if v not in D] for l in L]; c = rnd.choice([l for l in L if len(l) == 4]); rnd.shuffle(L); goal = rnd.randrange(12)
    for l in list(L):                                                          # lines missing c may go: c still reaches every point
        deg = Counter(v for x in L for v in x)
        if goal and not set(l) & set(c) and all(deg[v] > 3 for v in l): L.remove(l); goal -= 1
    pts = sorted(set(P) - D); ix = {v: i for i, v in enumerate(pts)}; rnd.shuffle(L); return len(pts), [[ix[v] for v in l] for l in L]
def instance(M, L, r):
    """arrangement in the names given by the order of L, and the joins in a numbering that fits encC.place for root r"""
    F = [l for l in L if len(l) == 4]; y = len(F); deg = Counter(v for l in L for v in l); c = (tuple(tuple(sorted(deg[v] for v in l)) for l in F), tuple(sorted((s, deg[v]) for v in range(M) for s in [tuple(i for i, l in enumerate(F) if v in l)] if len(s) > 1)))
    oth = lambda v: tuple(i for i, l in enumerate(F) if v in l and i != r); rootp = sorted(F[r], key=lambda v: (-deg[v], -len(oth(v)), oth(v))); ty, ball, out, lab = encC.place(c, y, r); assert ty == tuple((deg[v], len(oth(v))) for v in rootp)
    o = list(rootp); seq = []
    for v in rootp:
        for l in [F[i] for i in oth(v)] + [l for l in L if v in l and len(l) == 3]: o += [w for w in l if w != v]
        seq += oth(v)
    assert seq == ball and len(set(o)) == len(o); o += [v for v in range(M) if v not in o]; pos = {v: i for i, v in enumerate(o)}; N = [[pos[v] for v in l] for l in L]; B = enc4.Ball(M, ty)
    big = [(g, l) for g, l in B.lines if len(l) == 3]; G = [p for p in B.generators() if all(p[g] == g and {p[v] for v in l} == set(l) for g, l in big)]; R = sorted(deg.values(), reverse=True); prs = list(itertools.combinations(range(M), 2)); rest = B.second + B.outer
    def key(L):
        d = Counter(v for l in L for v in l); J = {x for l in L for x in itertools.combinations(sorted(l), 2)}; return [d[v] >= k for k in range(max(R), min(R), -1) for v in rest] + [x in J for x in prs]
    best = key(N); ch = True
    while ch:
        ch = False
        for p in G:
            Z = [[p[v] for v in l] for l in N]; k = key(Z)
            if k > best: best, N, ch = k, Z, True
    return R, y, c, {x for l in N for x in itertools.combinations(sorted(l), 2)}
def sat(R, y, c, U, r):
    f = test4.S + '/tC_%d.cnf' % os.getpid(); enc4.write(f, *encC.build(R, y, c, U, True, r)); q = subprocess.run([test4.CAD, '-q', '-t', '300', f], capture_output=True).returncode; os.remove(f); assert q in (10, 20), q; return q == 10
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1])); want = int(sys.argv[2]); st = Counter()
    while st['graphs'] < want:
        M, L = gq(rnd) if sys.argv[3] == 'gq' else test4.grow(rnd.choice([20, 22, 24, 26, 28, 32, 36]), rnd, rnd.choice([.1, .3, .5, .8]))
        y = sum(len(l) == 4 for l in L)
        if not 2 <= y <= 14: continue
        assert decode.girth8(M, L); r = rnd.randrange(y); R, y, c, U = instance(M, L, r); assert min(R) >= 3; full = sum(20 + conf6.score(c, l) == M for l in range(y) if l != r); ok = sat(R, y, c, U, r); st['graphs'] += 1
        st['meeting, off the root'] += any(r not in s for s, d in c[1]); st['three on a point'] += any(len(s) > 2 for s, d in c[1]); st['cover clauses'] += full > 0; st['equal roles'] += len(set(encC.place(c, y, r)[3])) < len(encC.place(c, y, r)[3])
        l = rnd.choice([l for l in range(y) if l != r]); on = [d for s, d in c[1] if l in s]; fr = list(c[0][l])
        for d in on: fr.remove(d)
        if fr:                                                                 # a wrong degree of a point on l alone
            d = rnd.choice(fr); D = list(c[0][l]); D.remove(d); D.append(min(R) if d == max(R) else d + 1)
            if max(R) > min(R): st['wrong degree'] += 1; ok &= not sat(R, y, (c[0][:l] + (tuple(sorted(D)),) + c[0][l + 1:], c[1]), U, r)
        z = [i for i, (s, d) in enumerate(c[1]) if r not in s]
        if z: i = rnd.choice(z); st['wrong meeting'] += 1; ok &= not sat(R, y, (c[0], c[1][:i] + c[1][i + 1:]), U, r)
        if not ok: st['BAD'] += 1; print('BAD', M, R, y, r, c, flush=True)
    print(sys.argv[1:], dict(st), 'bad', st['BAD'])
