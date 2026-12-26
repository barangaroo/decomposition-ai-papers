#!/usr/bin/env python3
"""testV.py SEED COUNT grow|gq : false-UNSAT tests of encV.build.  A graph H as in testU.py with all degrees >= 3 and a marked pair; root = a size-4 line of largest score: SAT expected.
Root = a line of smaller score, if there is one: UNSAT expected (the largest-score line breaks its bound).  One row of degree hi fewer than needed is not tested here (testU.py)."""
import os, random, subprocess, sys, encV, confU, enc4, test4, testC, testU
from collections import Counter
def sat(*a, **k):
    f = test4.S + '/tV_%d.cnf' % os.getpid(); enc4.write(f, *encV.build(*a, **k)); q = subprocess.run([test4.CAD, '-q', '-t', '300', f], capture_output=True).returncode; os.remove(f); assert q in (10, 20), q; return q == 10
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1])); want = int(sys.argv[2]); st = Counter()
    while st['graphs'] < want:
        M, L = testC.gq(rnd) if sys.argv[3] == 'gq' else test4.grow(rnd.choice([20, 22, 24, 26, 28, 32, 36]), rnd, rnd.choice([.1, .3, .5, .8]))
        if not L: continue
        deg = Counter(v for l in L for v in l); hi = max(deg.values()); F2 = [q for q in testU.far(M, L)]; F = [l for l in L if len(l) == 4]; y = len(F)
        if min(deg.values()) < 3 or not F2 or not 2 <= y <= 12: continue
        uv = rnd.choice(F2); Gd = {v: deg[v] + (v in uv) for v in range(M)}; hi = max(4, max(Gd.values())); top = sum(d == hi for d in Gd.values()); E = sum(deg.values())
        pat = {v: tuple(i for i, l in enumerate(F) if v in l) for v in range(M)}; S = tuple(sorted(s for s in pat.values() if len(s) > 1)); sc = [confU.fan(S, i) + sum(2 * (deg[v] - 3) for v in l) for i, l in enumerate(F)]
        def run(r):
            at = [v for s in S if r in s for v in F[r] if pat[v] == s]; rd = tuple(deg[v] for v in at) + tuple(sorted(deg[v] for v in F[r] if v not in at)); U = testU.renum(M, L, (S, r, rd, F, at), hi, 2); return sat(M, y, E, top, (S, r, rd), units=U, hi=hi)
        b = max(sc); r = rnd.choice([i for i in range(y) if sc[i] == b]); ok = run(r); st['graphs'] += 1; w = [i for i in range(y) if sc[i] < b]; st['root with excess'] += b > confU.fan(S, r); st['meetings'] += bool(S); st['largest score %d' % b] += 1
        # tight: some other line has excess exactly at its bound
        st['bound tight'] += any(i != r and (b - confU.fan(S, i)) // 2 == (sc[i] - confU.fan(S, i)) // 2 for i in range(y))
        if w:
            q = rnd.choice(w); broken = any((sc[q] - confU.fan(S, i)) // 2 < (sc[i] - confU.fan(S, i)) // 2 for i in range(y)); st['smaller root'] += 1; st['smaller root, a bound broken'] += broken; ok &= run(q) == (not broken)
        if not ok: st['BAD'] += 1; print('BAD', M, L, uv, r, flush=True)
    print(sys.argv[1:], dict(st), 'bad', st['BAD'], flush=True)
