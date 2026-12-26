#!/usr/bin/env python3
"""Second proof with g10-c's encode_multi.py: python3 multi.py WORKERS WORKDIR TIMELIMIT m,n,ex ...   (resumable, appends to multi.csv)
Needs: every column has degree >= 2 at E = ex+1 edges."""
import csv, os, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE+'/g10c')
import encode_multi as em
from pipe import *


def work(a):
    m, n, E, bigs, w0, t0, thru, wd, tl = a
    f = '%s/m%d.cnf' % (wd, os.getpid()); em.write_dimacs(em.build(m, n, E, bigs, w0, t0, thru)[0], f); c = sha(f)
    st, ps, nb, t = solve_check(f, tl, ('--unsat',), heap=1000); os.remove(f)
    return [m, n, E-1, ','.join(map(str, bigs)) or '0', w0, t0, ' '.join(map(str, thru)), c, ps, nb, st, t]


if __name__ == '__main__':
    W, wd, tl = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]); os.makedirs(wd, exist_ok=True); out = HERE+'/multi.csv'
    if not os.path.exists(out): open(out, 'w').write('m,n,ex,bigs,w0,t0,thru,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    done = {tuple(r[k] for k in 'm n ex bigs w0 t0 thru'.split()) for r in csv.DictReader(open(out)) if r['verdict'] == 's VERIFIED UNSAT'}
    jobs = []
    for c in sys.argv[4:]:
        m, n, ex = map(int, c.split(',')); A = list(em.all_cases(m, n, ex+1)); assert len(set(A)) == len(A)
        T = [(b, w, t, th) for b, w, t, th in A if (str(m), str(n), str(ex), ','.join(map(str, b)) or '0', str(w), str(t), ' '.join(map(str, th))) not in done]
        print(m, n, ex, 'cases', len(A), 'open', len(T), flush=True); jobs += [(m, n, ex+1, b, w, t, th, wd, tl) for b, w, t, th in T]
    with ProcessPoolExecutor(W) as ex, open(out, 'a') as f:
        w = csv.writer(f, lineterminator='\n'); bad = 0
        for q in as_completed([ex.submit(work, j) for j in jobs]):
            r = q.result(); w.writerow(r); f.flush(); bad += r[10] != 's VERIFIED UNSAT'; print(r[:7], r[10], r[11], flush=True)
    print('finished open', bad)
