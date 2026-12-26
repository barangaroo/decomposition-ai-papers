#!/usr/bin/env python3
"""runU.py OUT.csv JOBS TIMEOUT CELL [i/n]: cake_lpr certificates for all cases of confU.py;  runU.py OUT.csv --check CELL: all there, every CNF regenerates.
CELL = M,y,edges,top5,mark[,smin], e.g. 26,8,92,3,1 = (26,29) at 94 edges, columns 2x1,3x20,4x8, at most 3 rows of degree 5 and none larger."""
import csv, hashlib, os, sys, tempfile, confU, encU, run4
from concurrent.futures import ProcessPoolExecutor, as_completed
out = sys.argv[1]; cell = sys.argv[-1] if sys.argv[2] == '--check' else sys.argv[4]; M, Y, E, T5, MK, SM = map(int, (cell + ',0').split(',')[:6]); mk = lambda R, y, c: encU.build(M, Y, E, T5, c, mark=bool(MK))
def name(c): return ' '.join(''.join(map(str, s)) for s in c[0]) + ' | %d | ' % c[1] + ''.join(map(str, c[2]))
def sha(c):
    f = tempfile.mktemp('.cnf', dir=os.environ.get('WORK')); run4.enc4.write(f, *mk(0, 0, c)); h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return h
def go(c): return name(c), run4.certify(cell, Y, c, int(sys.argv[3]), mk)
if __name__ == '__main__':
    C = confU.cases(M, Y, mark=bool(MK), smin=SM); assert len({name(c) for c in C}) == len(C); ok = {r['case']: r for r in csv.DictReader(open(out)) if r['cell'] == cell and r['verdict'] == 's VERIFIED UNSAT'} if os.path.exists(out) else {}
    if sys.argv[2] == '--check':
        T = [c for c in C if name(c) in ok]
        with ProcessPoolExecutor(int(os.environ.get('JOBS', 2))) as p: n = sum(h == ok[name(c)]['cnf_sha'] for c, h in zip(T, p.map(sha, T, chunksize=8)))
        print(cell, '%d/%d cases verified, hashes %d' % (len(T), len(C), n), 'ALL OK' if n == len(C) else 'INCOMPLETE'); sys.exit(n != len(C))
    if not os.path.exists(out): open(out, 'w').write('cell,case,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    i, n = map(int, sys.argv[5].split('/')) if len(sys.argv) > 5 else (0, 1); T = [c for c in C[i::n] if name(c) not in ok]; print(len(C), 'cases,', len(T), 'to run', flush=True)
    with ProcessPoolExecutor(int(sys.argv[2])) as p:
        for f in as_completed([p.submit(go, c) for c in T]): a, r = f.result(); csv.writer(open(out, 'a'), lineterminator='\n').writerow([cell, a] + r); print(a, *r[2:], flush=True)
    print('ALL OVER')
