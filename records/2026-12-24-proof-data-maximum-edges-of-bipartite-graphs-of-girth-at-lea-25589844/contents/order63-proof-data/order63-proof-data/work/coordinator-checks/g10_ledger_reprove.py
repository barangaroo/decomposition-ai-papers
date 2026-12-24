#!/usr/bin/env python3
"""Second run of the 111 rows of the old girth-10 ledger (results/bipartite-girth10-rect).  Regenerates each CNF with certify/encode.py, compares its sha256,
solves it with CaDiCaL and streams the LRAT proof into cake_lpr.  Nothing is stored except one line per row.
104 of the 111 rows were already repeated on another computer: results/bipartite-girth10-rect/certify/regen_2026-12-23.csv (published with version 1). Not in it: 19,25 19,26 19,27 20,25 20,26 20,27 20,29.
usage: python3 g10_ledger_reprove.py OUT.csv [JOBS]      SHARD=i/k takes every k-th row, ONLY='19,25 19,27' takes these rows, WORK=folder for scratch files.  Resumable.
Solver and checker: research/f42-work/bin (as for g10_theory_reprove.py).  About 2 hours of solver time in all; the longest row, (17,18), takes about 26 minutes and 9 GB of streamed proof."""
import csv, hashlib, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); P = H + '/../../results/bipartite-girth10-rect/'; B = os.environ.get('BIN', H + '/../../f42-work/bin') + '/'
W = os.environ.get('WORK', '/tmp'); I, K = map(int, os.environ.get('SHARD', '0/1').split('/')); OUT = sys.argv[1]; J = int(sys.argv[2]) if len(sys.argv) > 2 else 1
A = {(r['m'], r['n'], int(r['E'])): r['encode_args'].split() for r in csv.DictReader(open(P + 'certify/degree_bounds.csv'))}
R = [r for f in ('certified_upper.csv', 'certify/aux_certified.csv') for r in csv.DictReader(open(P + f))]; assert len(R) == 111 == len({(r['m'], r['n']) for r in R})
R.sort(key=lambda r: -float(r['solve_seconds'])); mine = R[I::K]; ONLY = os.environ.get('ONLY', '').split(); mine = [r for r in mine if not ONLY or r['m'] + ',' + r['n'] in ONLY]
done = {(r['m'], r['n']) for r in csv.DictReader(open(OUT)) if r['verdict'] == 's VERIFIED UNSAT' and r['cnf_equal'] == '1'} if os.path.exists(OUT) else set()
if not os.path.exists(OUT): open(OUT, 'w').write('m,n,ex,verdict,cnf_equal,proof_equal,proof_bytes,seconds\n')
lock = threading.Lock()
def go(r):
    m, n, e = r['m'], r['n'], int(r['ex']) + 1; b = '%s/led_%d_%s_%s' % (W, os.getpid(), m, n); t0 = time.time()
    subprocess.run([sys.executable, P + 'certify/encode.py', m, n, str(e), b + '.cnf'] + A.get((m, n, e), []), check=True, stdout=subprocess.DEVNULL)
    c = hashlib.sha256(open(b + '.cnf', 'rb').read()).hexdigest() == r['cnf_sha']; h = hashlib.sha256(); nb = 0
    for x in '12': os.path.exists(b + x) and os.remove(b + x); os.mkfifo(b + x)
    ck = subprocess.Popen([B + 'cake_lpr', '--CML_HEAP_SIZE=2500', b + '.cnf', b + '2'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    so = subprocess.Popen([B + 'cadical', '-q', '--unsat', '--lrat', '--binary=false', b + '.cnf', b + '1'], stdout=subprocess.DEVNULL)
    try:
        with open(b + '1', 'rb') as s, open(b + '2', 'wb') as d:
            while x := s.read(1 << 20): h.update(x); nb += len(x); d.write(x)
    except BrokenPipeError: so.kill()
    so.wait(); out = ck.communicate()[0].splitlines(); [os.remove(b + x) for x in ('1', '2', '.cnf')]
    v = 's VERIFIED UNSAT' if so.returncode == 20 and 's VERIFIED UNSAT' in out else 'FAIL solver rc=%s checker=%s' % (so.returncode, (out or [''])[-1][:80].replace(',', ';'))
    with lock: open(OUT, 'a').write('%s,%s,%s,%s,%d,%d,%d,%.1f\n' % (m, n, r['ex'], v, c, h.hexdigest() == r['proof_sha'], nb, time.time() - t0))
    return v == 's VERIFIED UNSAT' and c
with ThreadPoolExecutor(J) as ex: res = list(ex.map(go, [r for r in mine if (r['m'], r['n']) not in done]))
ok = sum(res) + sum((r['m'], r['n']) in done for r in mine); print('DONE rows', len(mine), 'verified with equal CNF hash', ok); sys.exit(ok != len(mine))
