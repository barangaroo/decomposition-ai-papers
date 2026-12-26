#!/usr/bin/env python3
"""Certify  S_m(L,W) impossible  (see PROOF.md) by the full pivot cover, one CNF per case.
usage: run_cert.py NAME m L W workers timeout [--amin RULES] [--Dmin d] [--Dmax d]
Every case: encode_pts.py -> cadical --lrat -> FIFO (hashed) -> FIFO -> cake_lpr.
Appends to cases/NAME.csv ; already verified cases are skipped.  Cases with D=m-1 .. ceil((2L+4W)/m)."""
import csv, hashlib, os, subprocess, sys, threading, time, argparse
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); BIN = os.path.join(H, '../../f42-work/bin')
WORK = os.environ.get('G8E_WORK', '/tmp/g8e'); os.makedirs(WORK, exist_ok=True); os.makedirs(H + '/cases', exist_ok=True)
FIELDS = 'D,parts,args,cnf_sha,proof_sha,proof_bytes,verdict,seconds'.split(',')
def partitions(n, mx):
    if n == 0: yield (); return
    for a in range(min(n, mx), 0, -1):
        for r in partitions(n - a, a): yield (a,) + r
def dlow(m, L, W): return -(-(2 * L + 4 * W) // m)
def cover(m, L, W, rules):
    """all (D,parts) that must be refuted; a pivot violating a rule is excluded by that rule."""
    for D in range(m - 1, dlow(m, L, W) - 1, -1):
        for p in partitions(D, D):
            big = sum(x > 1 for x in p); b = p.count(1)
            if all(big >= A or b >= B for A, B in rules): yield D, p
def certify(tag, args, timeout):
    base = os.path.join(WORK, tag); cnf = base + '.cnf'; f1 = base + '.f1'; f2 = base + '.f2'
    for f in (f1, f2):
        if os.path.exists(f): os.remove(f)
        os.mkfifo(f)
    subprocess.run([sys.executable, H + '/encode_pts.py'] + args[:5] + [cnf] + args[5:], check=True)
    csha = hashlib.sha256(open(cnf, 'rb').read()).hexdigest()
    h = hashlib.sha256(); nb = [0]; t0 = time.time()
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=2500', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    so = subprocess.Popen([BIN + '/cadical', '-q', '--unsat', '--lrat', '--binary=false', cnf, f1], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    def pump():
        try:
            with open(f1, 'rb') as s, open(f2, 'wb') as d:
                while True:
                    b = s.read(1 << 20)
                    if not b: break
                    h.update(b); nb[0] += len(b); d.write(b)
        except BrokenPipeError: so.kill()
    th = threading.Thread(target=pump, daemon=True); th.start()
    try: out = so.communicate(timeout=timeout)[0]
    except subprocess.TimeoutExpired: so.kill(); so.communicate(); out = 'TIMEOUT'
    if so.returncode != 20:
        ck.kill(); cake = ''
    else: cake = ck.communicate()[0]
    ck.wait(); th.join(5)
    v = 's VERIFIED UNSAT' if so.returncode == 20 and 's VERIFIED UNSAT' in cake.splitlines() else \
        ('SAT' if so.returncode == 10 else 'FAIL rc=%s %s' % (so.returncode, cake.strip()[-80:]))
    if so.returncode == 10: open(base + '.model', 'w').write(out)
    for f in (cnf, f1, f2): os.remove(f)
    return csha, h.hexdigest(), nb[0], v, round(time.time() - t0, 1)
def main():
    ap = argparse.ArgumentParser(); ap.add_argument('name')
    for x in ('m', 'L', 'W', 'workers', 'timeout'): ap.add_argument(x, type=int)
    ap.add_argument('--amin', default=''); ap.add_argument('--Dmin', type=int, default=0); ap.add_argument('--Dmax', type=int, default=99)
    a = ap.parse_args()
    rules = [tuple(map(int, r.split(':'))) for r in a.amin.replace('+', ',').split(',') if r]
    path = f'{H}/cases/{a.name}.csv'; done = set()
    if os.path.exists(path):
        done = {(int(r['D']), r['parts']) for r in csv.DictReader(open(path)) if r['verdict'] == 's VERIFIED UNSAT'
                and r['args'].split(' --amin ')[1:] == ([a.amin] if a.amin else []) and r['args'].split()[:3] == [str(a.m), str(a.L), str(a.W)]}
    else: open(path, 'w').write(','.join(FIELDS) + '\n')
    lock = threading.Lock()
    def one(c):
        D, p = c; ps = '-'.join(map(str, p))
        if (D, ps) in done: return
        args = [str(x) for x in (a.m, a.L, a.W, D)] + [ps, '--gamma'] + (['--amin', a.amin] if a.amin else [])
        try: r = certify(f'{a.name}_{D}_{ps}', args, a.timeout)
        except Exception as e: r = ('', '', 0, 'ERROR ' + repr(e)[:80].replace(',', ';'), 0)
        with lock:
            with open(path, 'a') as f: csv.writer(f, lineterminator='\n').writerow([D, ps, ' '.join(args)] + list(r))
    cs = [c for c in cover(a.m, a.L, a.W, rules) if a.Dmin <= c[0] <= a.Dmax]
    print(a.name, len(cs), 'cases', flush=True)
    with ThreadPoolExecutor(a.workers) as ex: list(ex.map(one, cs))
if __name__ == '__main__': main()
