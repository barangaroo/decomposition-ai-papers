"""enc4 against the exhaustive (non-SAT) lists of exh.cpp: for each finished type, ALL (R,y) in a box must be SAT exactly when realised."""
import random, sys, os, glob, itertools, subprocess, time
from collections import Counter
sys.path.insert(0, '..'); import enc4
W = os.environ['WORK']; CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'; tot = Counter(); rnd = random.Random(1)
def enc(R, y, ty, to=60):
    f = '%s/cmp_%d.cnf' % (W, os.getpid()); enc4.write(f, *enc4.build(R, y, ty)); r = subprocess.run([CAD, '-q', '-t', str(to), f], capture_output=True).returncode; os.remove(f); return {10: 'SAT', 20: 'UNSAT'}.get(r, 'TO')
for a in sys.argv[1:]:
    M, *z = map(int, a.split('_')); ty = tuple(zip(z[::2], z[1::2])); tx = open('%s/ex_%s.txt' % (W, a)).read().split('\n')
    if 'END' not in tx: print(a, 'not finished, skipped'); continue
    true = set()
    for l in tx:
        if l and l != 'END': h = list(map(int, l.split())); true.add((tuple(d for d in range(11, 2, -1) for _ in range(h[d - 3])), h[-1]))
    F = sum(z[1::2]); rd = list(z[::2]); hi = max([R[0] for R, y in true] + rd) + 1; cap = max([sum(R) for R, y in true] + [3 * M]) + 3; ym = max([y for R, y in true] + [1 + F]) + 1; res = Counter(); t0 = time.time(); seen = set()
    for rest in itertools.combinations_with_replacement(range(hi, 2, -1), M - 4):
        R = tuple(sorted(rd + list(rest), reverse=True))
        if sum(R) > cap: continue
        for y in range(1 + F, ym + 1):
            if (sum(R) - 4 * y) % 3 and (sum(R) > 3 * M + 2): continue
            if 'SAMPLE' in os.environ and (R, y) not in true and rnd.random() > float(os.environ['SAMPLE']): continue
            if ty not in enc4.types(list(R), y): print('TYPE MISSING', R, y, ty); res['missing'] += 1
            x = enc(list(R), y, ty); b = (R, y) in true; seen.add((R, y)); res[x, 'real' if b else 'none'] += 1
            if (x == 'SAT') != b: print('MISMATCH' if x != 'TO' else 'timeout', R, y, ty, x, b, flush=True)
    assert true <= seen
    # Lemma 2 on the realised data of this type
    print(a, 'box hi=%d sum<=%d y<=%d' % (hi, cap, ym), dict(res), '%.0fs' % (time.time() - t0), flush=True); tot += res
print('TOTAL', dict(tot))
