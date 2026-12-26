"""enc42 against the exhaustive lists of exh42.cpp (z<=3).  All (R,y,z) in a box; realised ones always, the others with probability SAMPLE."""
import random, sys, os, glob, itertools, subprocess, time
from collections import Counter
sys.path.insert(0, '..'); import enc42
W = os.environ['WORK']; CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'; tot = Counter(); rnd = random.Random(1); SM = float(sys.argv[1]); used = Counter()
def enc(R, y, z, ty, to=60):
    f = '%s/cmp_%d.cnf' % (W, os.getpid()); enc42.write(f, *enc42.build(R, y, z, ty)); r = subprocess.run([CAD, '-q', '-t', str(to), f], capture_output=True).returncode; os.remove(f); return {10: 'SAT', 20: 'UNSAT'}.get(r, 'TO')
fs = [f for M in sys.argv[2].split(',') for f in sorted(glob.glob('%s/ex_%s_*.txt' % (W, M)))]; t0 = time.time(); allreal = {}
for fn in fs:
    tx = open(fn).read().split('\n'); a = os.path.basename(fn)[3:-4]
    if 'END' not in tx: continue
    M, *v = map(int, a.split('_')); ty = tuple(sorted(zip(v[::3], v[1::3], v[2::3]), reverse=True)); true = set()
    for l in tx:
        if l and l != 'END': h = list(map(int, l.split())); true.add((tuple(d for d in range(11, 2, -1) for _ in range(h[d - 3])), h[-2], h[-1]))
    F = sum(v[1::3]); Hh = sum(v[2::3]); rd = v[::3]; hi = max([R[0] for R, y, z in true] + rd) + (SM < 1 or M < 20); cap = max([sum(R) for R, y, z in true] + [3 * M]) + 3; ym = max([y for R, y, z in true] + [1 + F]) + 1; res = Counter(); seen = set()
    for rest in itertools.combinations_with_replacement(range(hi, 2, -1), M - 4):
        R = tuple(sorted(rd + list(rest), reverse=True))
        if sum(R) > cap: continue
        for y in range(1 + F, ym + 1):
            for z in range(Hh, 1 + int(os.environ.get('ZM', 3))):
                b = (R, y, z) in true
                if (sum(R) - 4 * y - 2 * z) % 3 or not b and rnd.random() > SM: continue
                assert ty in enc42.types(list(R), y, z), (R, y, z, ty)
                x = enc(list(R), y, z, ty); seen.add((R, y, z)); res[x, 'real' if b else 'none'] += 1; used[z, x] += 1
                if (x == 'SAT') != b: print('MISMATCH' if x != 'TO' else 'timeout', R, y, z, ty, x, b, flush=True)
    assert true <= seen; tot += res; print(a, dict(res), '%.0fs' % (time.time() - t0), flush=True)
print('TOTAL', dict(tot), 'by z', dict(used))
