#!/usr/bin/env python3
"""Refute degree pairs with cake_lpr.  usage: run4.py OUT.csv JOBS TIMEOUT PAIR...   PAIR = rows@y, e.g. 4x13,3x11@4 (columns 3^* 4^y).
One line per root type of enc4.roots; a pair is refuted when all of them are verified (status printed by check4.py).  WORK = scratch folder."""
import csv, hashlib, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
import enc4
B = os.path.dirname(os.path.abspath(__file__)) + '/../../../f42-work/bin/'; W = os.environ.get('WORK', '/tmp')
def degs(s): return [int(a.split('x')[0]) for a in s.split(',') for _ in range(int(a.split('x')[1]))]
name = lambda t: ' '.join('%d.%d' % x for x in t)
def certify(R, y, t, to, make=enc4.build):
    b = '%s/r4_%d_%s' % (W, os.getpid(), hashlib.md5(repr((R, y, t)).encode()).hexdigest()[:12]); enc4.write(b + '.cnf', *make(R, y, t)); cs = hashlib.sha256(open(b + '.cnf', 'rb').read()).hexdigest()
    for x in '12': os.path.exists(b + x) and os.remove(b + x); os.mkfifo(b + x)
    h = hashlib.sha256(); nb = 0; t0 = time.time()
    ck = subprocess.Popen([B + 'cake_lpr', '--CML_HEAP_SIZE=' + os.environ.get('CAKE_HEAP', '2000'), b + '.cnf', b + '2'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    so = subprocess.Popen([B + 'cadical', '-q', '--unsat', '--lrat', '--binary=false', '-t', str(to), b + '.cnf', b + '1'], stdout=subprocess.PIPE, text=True)
    try:
        with open(b + '1', 'rb') as s, open(b + '2', 'wb') as d:
            while True:
                x = s.read(1 << 20)
                if not x: break
                h.update(x); nb += len(x); d.write(x)
    except BrokenPipeError: so.kill()
    so.communicate(); out = ck.communicate()[0].splitlines(); [os.remove(b + x) for x in ('1', '2', '.cnf')]
    v = 's VERIFIED UNSAT' if so.returncode == 20 and 's VERIFIED UNSAT' in out else {10: 'SAT', 0: 'TIMEOUT'}.get(so.returncode, 'FAIL rc=%s' % so.returncode)
    return [cs, h.hexdigest(), nb, v, round(time.time() - t0, 1)]
if __name__ == '__main__':
    out, J, to = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); lock = threading.Lock(); jobs = []; done = set()
    if os.path.exists(out): done = {(r['pair'], r['type']) for r in csv.DictReader(open(out)) if r['verdict'] == 's VERIFIED UNSAT'}
    else: open(out, 'w').write('pair,type,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    for q in sys.argv[4:]:
        r, y = q.split('@'); jobs += [(q, degs(r), int(y), t) for t in enc4.roots(degs(r), int(y)) if (q, name(t)) not in done]
    print(len(jobs), 'types to run', flush=True)
    def go(a):
        q, R, y, t = a; r = certify(R, y, t, to)
        with lock: csv.writer(open(out, 'a'), lineterminator='\n').writerow([q, name(t)] + r); print(q, name(t), *r[2:], flush=True)
    with ThreadPoolExecutor(J) as ex: list(ex.map(go, jobs))
    print('ALL OVER', flush=True)
