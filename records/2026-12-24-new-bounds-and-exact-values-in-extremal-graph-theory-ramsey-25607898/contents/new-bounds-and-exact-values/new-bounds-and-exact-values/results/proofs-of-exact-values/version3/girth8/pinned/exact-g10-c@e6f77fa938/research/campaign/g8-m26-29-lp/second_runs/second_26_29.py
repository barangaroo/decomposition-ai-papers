#!/usr/bin/env python3
"""Second run of the SAT root types of pairs 4, 5, 6 of (26,29) at 94 edges (g8-b, assembly/26_29).
Usage: ZAR=<g8-hard folder of claude/exact-zar 516ea7f, with g8-b's four files and the unpacked rcaps copied in> G8BOUNDS=<assumes_26_29.csv> SCR=<tmp> second_26_29.py OUT.csv [JOBS]
Phase 1 rebuilds every CNF (stored root caps, options as in the opt column) and compares its hash with the ledger; nothing is solved if one differs.
Phase 2 solves again: cadical --lrat | cake_lpr, no proof on disk.  Heap 2600 MB when the first proof was over 900 MB, else 1800."""
import csv, hashlib, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
Z = os.environ['ZAR']; sys.path.insert(0, Z); import audit as U, bounds, caps, run_rooted as RR
OUT = sys.argv[1]; J = int(sys.argv[2]) if len(sys.argv) > 2 else 2; m, n, e = 26, 29, 94; TMP = os.environ['SCR']; BIN = RR.BIN
P = RR.pairs(m, n, e); rq = bounds.table(m, n, e); rt = [list(x) for x in zip(*rq)]
rows = [r for r in csv.DictReader(open(Z + '/ad_26_29_94.csv')) if r['pair'] in ('4', '5', '6')]
def text(r):
    R, C = P[int(r['pair'])]; D = int(r['D']); opt = r['opt']; assert set(opt) <= set('br'); cp = ()
    ty = tuple((int(x.split(':')[0]), tuple(map(int, x.split(':')[1].split('.')))) for x in r['type'].split())
    if 'r' in opt: q = (tuple(R), tuple(C), (r['side'], D, r['type'])); K = U.RCAPS(m, n, e); d = K.get(q + (r['cnf_sha'],)) or K[q + (None,)]; cp = [(x[0], x[1], tuple(x[2]), x[3]) for x in d['caps']]
    A = (R, C, D, ty, rq) if r['side'] == 'row' else (C, R, D, ty, rt)
    return RR.dimacs(*RR.build(*A, blk='b' in opt, caps=caps.oriented(cp, r['side'])))
def solve(k):
    r = rows[k]; b = '%s/s%d' % (TMP, k); cnf = b + '.cnf'; open(cnf, 'w').write(text(r)); f1, f2 = b + '.p1', b + '.p2'
    for f in (f1, f2):
        if os.path.exists(f): os.remove(f)
        os.mkfifo(f)
    heap = 2600 if int(r['proof_bytes']) > 9e8 else 1800; t0 = time.time()
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=%d' % heap, '--CML_STACK_SIZE=300', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    so = subprocess.Popen([BIN + '/cadical', '-q', '-t', '7200', '--lrat', '--binary=false', cnf, f1], stdout=subprocess.DEVNULL); h = hashlib.sha256(); nb = 0; pipe = ''
    with open(f1, 'rb') as x:
        try:
            with open(f2, 'wb') as y:
                while d := x.read(1 << 20): h.update(d); nb += len(d); y.write(d)
        except BrokenPipeError: pipe = ' pipe broken'; so.kill()
    rc = so.wait(); sec = '%.1f' % (time.time() - t0); o = ck.communicate()[0].strip().splitlines(); v = o[-1] if o else ''
    good = rc == 20 and ck.returncode == 0 and v == 's VERIFIED UNSAT' and not pipe
    for f in (cnf, f1, f2): os.remove(f)
    z = [r['pair'], r['side'], r['D'], r['type'], r['opt'], r['cnf_sha'], 'yes', h.hexdigest() if good else '', nb if good else '', 'yes' if h.hexdigest() == r['proof_sha'] else 'no', v if good else 'NOT CERTIFIED cadical rc=%d cake rc=%s%s %s' % (rc, ck.returncode, pipe, v[:60]), sec]
    csv.writer(open(OUT, 'a'), lineterminator='\n').writerow(z); print(z[0], z[3], z[9], z[10], sec, flush=True); return good
if __name__ == '__main__':
    bad = 0
    for r in rows:
        same = hashlib.sha256(text(r).encode()).hexdigest() == r['cnf_sha']; bad += not same; print('CNF', r['pair'], r['type'], 'equal' if same else 'DIFFERENT', flush=True)
    print(len(rows), 'CNFs rebuilt,', bad, 'different', flush=True)
    if bad: sys.exit(1)
    open(OUT, 'w').write('pair,side,D,type,opt,cnf_sha,cnf_equal,proof_sha,proof_bytes,proof_equal,verdict,seconds\n')
    order = sorted(range(len(rows)), key=lambda k: -float(rows[k]['seconds']))
    with ThreadPoolExecutor(J) as ex: g = list(ex.map(solve, order))
    print('SECOND RUN', len(rows), 'rows, verified', sum(g), flush=True)
