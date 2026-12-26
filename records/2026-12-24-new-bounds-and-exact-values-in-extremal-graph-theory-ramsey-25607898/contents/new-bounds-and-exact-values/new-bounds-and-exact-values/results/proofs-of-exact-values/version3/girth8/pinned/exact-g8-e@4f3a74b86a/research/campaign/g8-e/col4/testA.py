#!/usr/bin/env python3
"""False-UNSAT tests of encA.build's arrangement clauses: random graphs (test4.grow), rooted at a size-4 line met by no other; the arrangement of the others is read off the graph.
cover clauses: added when every line labelled 'A' really is joined to all points (planted small cases), else off.  SAT expected; UNSAT with a wrong arrangement."""
import itertools, random, sys, encA, enc4, test4, decode
from collections import Counter
def arrangement(L, deg, c):
    F = [l for l in L if len(l) == 4 and l is not c]; f = {id(l): sum(1 for h in F if h is not l and set(h) & set(l)) for l in F}; a4 = lambda l: sum(deg[v] >= 4 for v in l)
    a = [l for l in F if not f[id(l)] and a4(l) == 3]; b = [l for l in F if not any(l is x for x in a)]
    S = tuple((s, 3 if deg[v] == 3 else 4) for v in range(max(deg) + 1) for s in [tuple(i for i, l in enumerate(b) if v in l)] if len(s) > 1); return (len(a) + 1, tuple(map(a4, b)), S), a
def covers(M, L, a):
    J = {frozenset(x) for l in L for x in itertools.combinations(l, 2)}; return all(v in l or any(frozenset((u, v)) in J for u in l) for l in a for v in range(M))
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1])); want = int(sys.argv[2]); n = bad = w = cov = meet = 0
    while n < want:
        M, L = test4.grow(rnd.choice([18, 20, 22, 24, 26, 30, 34]), rnd, rnd.choice([.1, .3, .5, .8]))
        if not L: continue
        assert decode.girth8(M, L); deg = Counter(v for l in L for v in l)
        cand = [l for l in L if len(l) == 4 and not any(len(h) == 4 and h is not l and set(h) & set(l) for h in L)]
        if not cand or max(deg.values()) < 4: continue
        c = rnd.choice(cand); R = sorted(deg.values(), reverse=True); y = sum(len(l) == 4 for l in L); ty, N = test4.number(M, L, c); U = test4.lexmax(M, R, ty, N)
        k, a = arrangement(L, deg, c); cv = bool(a) and covers(M, L, a); cov += cv; meet += bool(k[2])
        def sat(k):
            f = test4.S + '/tA_%d.cnf' % test4.os.getpid(); enc4.write(f, *encA.build(k, R, y, ty, U, True, cv)); r = test4.subprocess.run([test4.CAD, '-q', f], capture_output=True).returncode; test4.os.remove(f); return r == 10
        ok = sat(k); n += 1
        if len(k[1]):
            q = list(k[1]); q[0] += 1 if q[0] < 4 else -1; ok &= not sat((k[0], tuple(q), k[2])); w += 1
        if k[2]: ok &= not sat((k[0], k[1], k[2][1:])); ok &= not sat((k[0], k[1], ((k[2][0][0], 7 - k[2][0][1]),) + k[2][1:]))
        if not ok: bad += 1; print('BAD', M, R, y, ty, k)
    print(n, 'graphs, bad', bad, '| wrong degree counts', w, '| with meetings', meet, '| with cover clauses', cov)
