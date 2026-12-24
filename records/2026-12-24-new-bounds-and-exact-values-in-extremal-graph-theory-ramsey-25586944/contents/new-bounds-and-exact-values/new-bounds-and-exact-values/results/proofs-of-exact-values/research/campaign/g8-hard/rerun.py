#!/usr/bin/env python3
"""Run refutations of ledger rows again: rebuild the CNF exactly as audit.py does (stored caps), cadical --lrat | cake_lpr, compare cnf_sha and proof_sha.
Usage: rerun.py m n e jobs ROWS.csv [every k-th]     ROWS.csv has ledger columns, e.g. merged_m_n_e.csv.  Result: rerun_m_n_e.csv"""
import csv, os, sys, tempfile
from multiprocessing import Pool
import audit as U, bounds, caps, run_rooted as RR
m, n, e, J = map(int, sys.argv[1:5]); P = RR.pairs(m, n, e); rq = bounds.table(m, n, e); rt = [list(x) for x in zip(*rq)]
def go(a):
    r, tmp = a; R, C = P[int(r['pair'])]; side = r['side']; D = int(r['D']); opt = r.get('opt') or ''; cp = ()
    ty = tuple((int(x.split(':')[0]), tuple(map(int, x.split(':')[1].split('.')))) for x in r['type'].split())
    if 'r' in opt:
        q = (tuple(R), tuple(C), (side, D, r['type'])); d = U.RCAPS(m, n, e).get(q + (r['cnf_sha'],)) or U.RCAPS(m, n, e)[q + (None,)]; cp = [(x[0], x[1], tuple(x[2]), x[3]) for x in d['caps']]
    elif 'k' in opt: cp = caps.load(m, n, e)[int(r['pair'])]
    A = (R, C, D, ty, rq) if side == 'row' else (C, R, D, ty, rt)
    z = RR.prove(RR.dimacs(*RR.build(*A, cyc='c' in opt, blk='b' in opt, caps=caps.oriented(cp, side))), os.path.join(tmp, 'x%d_%s' % (os.getpid(), r['cnf_sha'][:8])), 20000)
    return [r['pair'], side, D, r['type'], z[0] == r['cnf_sha'], z[1] == r['proof_sha'], z[3], z[4]]
if __name__ == '__main__':
    rows = list(csv.DictReader(open(sys.argv[5])))[::int(sys.argv[6]) if len(sys.argv) > 6 else 1]; ok = 0
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, Pool(J) as p, open('%s/rerun_%d_%d_%d.csv' % (bounds.HERE, m, n, e), 'a', newline='') as o:
        for z in p.imap_unordered(go, [(r, tmp) for r in rows]):
            csv.writer(o, lineterminator='\n').writerow(z); o.flush(); good = z[4] and z[5] and z[6] == 's VERIFIED UNSAT'; ok += good
            if not good: print('PROBLEM', z, flush=True)
    print('re-run', len(rows), 'rows, identical and verified:', ok)
