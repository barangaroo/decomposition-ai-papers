#!/usr/bin/env python3
"""Pick a ball root by timing (heuristic only; every root is sound).  sample_roots.best(m,n,D,R,tmp) times a few random balls of
every root with a manageable number of types (bare solver) and returns (estimated total seconds, root, number of types)."""
import os, random, subprocess, sys, time
import ball
from encode_type import parse
from encode_loc import build
CAD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../f42-work/bin/cadical')
def best(m, n, Ds, Rs, tmp, k=4, lim=40, verbose=False):
    D, R = parse(Ds), parse(Rs); C = []; rng = random.Random(1)
    for s, A in (('r', R), ('c', D)):
        for d in sorted(set(A)):
            for L in (2, 3):
                try: T, sd, L_ = ball.types(D, R, '%s%dd%d' % (s, d, L), 1500)
                except ball.TooMany: continue
                C.append((len(T), '%s%dd%d' % (s, d, L), T, sd, L))
    C.sort(key=lambda c: c[0]); b = None
    for N, root, T, sd, L in C:
        tot = 0; q = min(k, N)
        for t in rng.sample(T, q):
            t0 = time.time(); nv, cl = build(m, n, D, 0, R, True, ball.units(m, n, D, R, t, sd, L)); enc = time.time() - t0
            f = os.path.join(tmp, 's%d.cnf' % os.getpid())
            with open(f, 'w') as o: o.write('p cnf %d %d\n' % (nv, len(cl))); o.writelines(' '.join(map(str, c)) + ' 0\n' for c in cl)
            t0 = time.time(); rc = subprocess.run([CAD, '-q', '-t', str(lim), f], stdout=subprocess.DEVNULL).returncode; dt = time.time() - t0; os.remove(f)
            tot += dt * (1 if rc == 20 else 10) + enc
            if b and tot / q * N > b[0]: break
        est = tot / q * N
        if verbose: print(m, n, Ds, Rs, root, N, 'est %.0f' % est, flush=True)
        if b is None or est < b[0]: b = (est, root, N)
    return b
if __name__ == '__main__': print('BEST', sys.argv[1:5], best(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5], verbose=True))
