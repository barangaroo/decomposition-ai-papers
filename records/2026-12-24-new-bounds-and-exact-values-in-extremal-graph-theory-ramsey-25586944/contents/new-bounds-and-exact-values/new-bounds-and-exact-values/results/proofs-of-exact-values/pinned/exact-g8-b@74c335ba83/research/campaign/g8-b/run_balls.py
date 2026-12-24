#!/usr/bin/env python3
"""Refute one degree pair by all balls of one root, enumerating the types once.  Same CNF bytes as `ball.py cnf`, same ledger and
resume rule as run_pairs.py.  Usage: run_balls.py m n e D R ROOT [--jobs 4] [--timeout 900] [--only i,j,..]"""
import argparse, csv, hashlib, os, subprocess, tempfile, time
from multiprocessing import Pool
import ball
from encode_type import parse
from encode_loc import build
from run_types import BIN, HERE
from run_pairs import HEAD, verified
def text(m, n, Ds, Rs, root, i):
    D, R = parse(Ds), parse(Rs); t = T[i]; nv, cl = build(m, n, D, 0, R, True, ball.units(m, n, D, R, t, SD, L))
    return ('c girth8 ball m=%d n=%d D=%s R=%s root=%s idx=%s tree=%s\np cnf %d %d\n' % (m, n, Ds, Rs, root, i, str(t).replace(' ', ''), nv, len(cl))
            + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
def go(i):
    b = '%s/b%d' % (TMP, i); s = text(a.m, a.n, a.D, a.R, a.root, i); open(b, 'w').write(s); os.mkfifo(b + 'p'); os.mkfifo(b + 'q')
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=1800', '--CML_STACK_SIZE=300', b, b + 'q'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    t0 = time.time(); so = subprocess.Popen([BIN + '/cadical', '-q', '-t', str(a.timeout), '--lrat', '--binary=false', b, b + 'p'], stdout=subprocess.DEVNULL)
    h = hashlib.sha256(); nb = 0; err = ''
    try:
        with open(b + 'p', 'rb') as x, open(b + 'q', 'wb') as y:
            while True:
                z = x.read(1 << 20)
                if not z: break
                h.update(z); nb += len(z); y.write(z)
    except BrokenPipeError: err = ' pipe'; so.kill()
    rc = so.wait(); sec = time.time() - t0; o = ck.communicate()[0].strip().splitlines(); v = o[-1] if o else ''
    ok = rc == 20 and ck.returncode == 0 and v == 's VERIFIED UNSAT' and not err
    for f in (b, b + 'p', b + 'q'): os.remove(f)
    return [KEY % i, hashlib.sha256(s.encode()).hexdigest(), h.hexdigest(), nb, v if ok else 'NOT CERTIFIED solver_rc=%d%s' % (rc, err), '%.1f' % sec]
if __name__ == '__main__':
    ap = argparse.ArgumentParser(); [ap.add_argument(x, type=int) for x in 'mne']; [ap.add_argument(x) for x in ('D', 'R', 'root')]
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=int, default=900); ap.add_argument('--only'); ap.add_argument('--ledger', help='default conditional/balls_m_n_e.csv'); a = ap.parse_args()
    T, SD, L = ball.types(parse(a.D), parse(a.R), a.root); N = len(T); KEY = '%s|%s|%s|%%d|%d' % (a.D, a.R, a.root, N)
    p = a.ledger or HERE + '/conditional/balls_%d_%d_%d.csv' % (a.m, a.n, a.e); done = verified(p); I = [i for i in (map(int, a.only.split(',')) if a.only else range(N)) if KEY % i not in done]
    if not os.path.exists(p): open(p, 'w').write(HEAD)
    print(N, 'types,', len(I), 'to run', flush=True); bad = 0
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as TMP, Pool(a.jobs) as P, open(p, 'a') as o:
        for r in P.imap_unordered(go, I):
            csv.writer(o, lineterminator='\n').writerow(r); o.flush()
            if r[4] != 's VERIFIED UNSAT': bad += 1; print('NOT CERTIFIED', r[0], r[4], r[5], flush=True)
    print('BALLS END, not certified:', bad)
