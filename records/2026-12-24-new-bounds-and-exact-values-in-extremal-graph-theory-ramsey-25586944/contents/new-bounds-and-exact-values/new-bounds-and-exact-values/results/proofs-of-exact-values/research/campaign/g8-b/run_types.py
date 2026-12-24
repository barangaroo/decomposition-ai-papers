#!/usr/bin/env python3
"""Certify ex(m,n) <= e-1 (girth >= 8): refute EVERY column-degree type of an m x n graph with exactly e edges.
Usage: run_types.py m n e colmin [--jobs 4] [--timeout 3600]
If a graph has >= e edges, delete edges until exactly e remain.  Every column of it has degree
>= colmin = max(0, e - ex(m,n-1)), so after sorting the columns its degree sequence is one of the non-increasing
sequences with entries in [colmin,m] and sum e.  All are enumerated here and each gets its own CNF (encode_type.py),
a CaDiCaL LRAT proof streamed through a FIFO, hashed on the way, and checked by cake_lpr.
Appends one line per type to types_m_n_e.csv; already verified types are skipped on restart."""
import argparse, csv, hashlib, os, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); BIN = os.path.join(HERE, '../../f42-work/bin')

def seqs(n, e, lo, hi):
    if n == 0:
        if e == 0: yield []
        return
    for d in range(min(hi, e - lo * (n - 1)), lo - 1, -1):
        if d * n < e: break
        for r in seqs(n - 1, e - d, lo, d): yield [d] + r

def name(D):
    out = []
    for d in sorted(set(D), reverse=True): out.append('%dx%d' % (d, D.count(d)))
    return ','.join(out)

def run(m, n, D, tmp, timeout, rowmin, rows=None, ball=None):
    base = os.path.join(tmp, '%d_%d_%s_%s' % (m, n, D.replace(',', '_'), (rows or '').replace(',', '_') + ('_%s_%d' % ball if ball else ''))); cnf = base + '.cnf'; f1, f2 = base + '.p1', base + '.p2'
    if ball: subprocess.run([sys.executable, os.path.join(HERE, 'ball.py'), 'cnf', str(m), str(n), D, rows, ball[0], str(ball[1]), cnf], check=True)
    else: subprocess.run([sys.executable, os.path.join(HERE, 'encode_loc.py' if rows else 'encode_type.py'), str(m), str(n), D, cnf] +
                   (['--rows', rows] if rows else ['--rowmin', str(rowmin)]), check=True)
    csha = hashlib.sha256(open(cnf, 'rb').read()).hexdigest()
    for f in (f1, f2): os.mkfifo(f)
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=1800', '--CML_STACK_SIZE=300', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    t0 = time.time()
    so = subprocess.Popen([BIN + '/cadical', '-q', '-t', str(timeout), '--lrat', '--binary=false', cnf, f1], stdout=open(base + '.out', 'w'))
    h = hashlib.sha256(); nb = 0; err = ''
    try:
        with open(f1, 'rb') as a, open(f2, 'wb') as b:
            while True:
                x = a.read(1 << 20)
                if not x: break
                h.update(x); nb += len(x); b.write(x)
    except BrokenPipeError: err = ' pipe'; so.kill()
    rc = so.wait(); sec = time.time() - t0; out = ck.communicate()[0].strip().splitlines()
    v = out[-1] if out else ''
    if rc == 20 and ck.returncode == 0 and v == 's VERIFIED UNSAT' and not err: verdict = v
    else: verdict = 'NOT CERTIFIED solver_rc=%d%s' % (rc, err)
    for f in (f1, f2, cnf): os.remove(f)
    return [D, csha, h.hexdigest(), nb, verdict, '%.1f' % sec]

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    for x in ('m', 'n', 'e', 'colmin'): ap.add_argument(x, type=int)
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=int, default=3600); ap.add_argument('--rowmin', type=int, default=0)
    a = ap.parse_args()
    L = [name(D) for D in seqs(a.n, a.e, a.colmin, a.m)]
    path = os.path.join(HERE, 'types_%d_%d_%d.csv' % (a.m, a.n, a.e)); done = set()
    if os.path.exists(path):
        done = {r['type'] for r in csv.DictReader(open(path)) if r['verdict'] == 's VERIFIED UNSAT'}
    else: open(path, 'w').write('type,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    lock = threading.Lock(); bad = []
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, ThreadPoolExecutor(a.jobs) as ex:
        def go(D):
            r = run(a.m, a.n, D, tmp, a.timeout, a.rowmin)
            with lock:
                csv.writer(open(path, 'a'), lineterminator='\n').writerow(r)
                if r[4] != 's VERIFIED UNSAT': bad.append((D, r[4])); print('BAD', D, r[4], flush=True)
        list(ex.map(go, [D for D in L if D not in done]))
    print('(%d,%d) e=%d colmin=%d rowmin=%d: %d types, %d not certified %s' % (a.m, a.n, a.e, a.colmin, a.rowmin, len(L), len(bad), bad))
