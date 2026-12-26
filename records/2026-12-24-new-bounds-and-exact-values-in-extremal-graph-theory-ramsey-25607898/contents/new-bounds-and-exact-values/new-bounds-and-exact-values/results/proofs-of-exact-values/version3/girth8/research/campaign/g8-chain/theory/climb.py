#!/usr/bin/env python3
"""Certified climb by m+n.  Usage: climb.py N0 N1 WIDTH TIMEOUT LEDGER [CELLTIME]
For each cell (m,n), m<=n, n-m<=WIDTH: take the current proved bound k = U(m,n), cover all graphs with k edges by profiles
(prof.py), refute each residual CNF (penc.py) with CaDiCaL, check the LRAT proof with cake_lpr through a FIFO, and if every
profile is `s VERIFIED UNSAT` append (m,n,k-1) to LEDGER.  LEDGER is an ordered list: U at any line is a function of the
earlier lines only (class Bounds), so every CNF can be regenerated.  exact_table.csv is used only to decide when to stop."""
import csv, hashlib, json, os, re, subprocess, sys, tempfile, threading, time
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
import prof, penc, tenc
RR = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../..'))
CAD, CAKE = RR + '/f42-work/bin/cadical', RR + '/f42-work/bin/cake_lpr'
class Bounds:
    """proved upper bounds: star bound (Neuwirth 2001 Thm 1(ii)), deletion of a minimum-degree vertex, ledger lines"""
    def __init__(self, proved=()): self.p = {}; self.c = {}; [self.add(*x) for x in proved]
    def add(self, m, n, b): self.p[min(m, n), max(m, n)] = min(b, self.p.get((min(m, n), max(m, n)), 10 ** 9)); self.c = {}
    def __call__(self, m, n):
        if m > n: m, n = n, m
        if m <= 0: return 0
        if (m, n) in self.c: return self.c[m, n]
        b = min(n + m * m // 4, m + n * n // 4, self.p.get((m, n), 10 ** 9), m * n)
        A, B = self(m - 1, n), self(m, n - 1)
        while b - b // m > A or b - b // n > B: b -= 1
        self.c[m, n] = b; return b
def certify(top, cl, TO):
    """returns dict(status, cnf_sha, proof_sha, proof_bytes, verdict, seconds)"""
    d = tempfile.mkdtemp(dir=os.environ.get('TMP2')); f = d + '/f.cnf'; tenc.write(f, top, cl); t = time.time()
    r = dict(cnf_sha=hashlib.sha256(open(f, 'rb').read()).hexdigest()); os.mkfifo(d + '/a'); os.mkfifo(d + '/b')
    ck = subprocess.Popen([CAKE, '--CML_HEAP_SIZE=1500', '--CML_STACK_SIZE=300', f, d + '/b'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    sv = subprocess.Popen([CAD, '-q', '--lrat', '--binary=false', '-t', str(TO), f, d + '/a'], stdout=subprocess.PIPE, text=True)
    h = hashlib.sha256(); nb = 0
    try:
        with open(d + '/a', 'rb') as src, open(d + '/b', 'wb') as dst:
            while True:
                x = src.read(1 << 20)
                if not x: break
                h.update(x); nb += len(x); dst.write(x)
    except BrokenPipeError: pass
    out = sv.communicate()[0]
    if sv.returncode != 20: ck.kill()
    v = ck.communicate()[0].strip().splitlines()
    r['status'] = {10: 'SAT', 20: 'UNSAT'}.get(sv.returncode, 'TO')
    if sv.returncode == 20: r.update(proof_sha=h.hexdigest(), proof_bytes=nb, verdict=v[-1] if v and ck.returncode == 0 else 'FAILED')
    if sv.returncode == 10: r['model'] = [int(x) for l in out.splitlines() if l[0] == 'v' for x in l[1:].split() if int(x) > 0]
    r['seconds'] = round(time.time() - t, 2); subprocess.run(['rm', '-rf', d]); return r
def covers(m, n, K, U, limit=15):
    """profile lists for both rootings and both root rules, shortest first: (count, side, mode, args, w0, profiles)"""
    a, b = K - U(m - 1, n), K - U(m, n - 1); assert a >= 1 and b >= 1; res = []
    for mode in 'dw':
        for side, z in (('c', (n, m, K, b, a)), ('r', (m, n, K, a, b))):
            try: w, P = prof.profiles(*z, U, mode, time.time() + limit); res.append((len(P), side, mode, z, w, P))
            except prof.Late: pass
            if res and res[-1][0] == 0: return res[-1:]
    return sorted(res, key=lambda r: r[0] * (1 if r[2] == 'd' else 3) * (1 + r[3][1] - r[4]) ** 2)      # heuristic: short lists, few far columns
def job(a):
    z, p, proved, TO, mode, rows = a
    r = certify(*penc.build(*z, p, _B(proved), mode, rows), TO); r['profile'] = p
    if rows is not None: r['rows'] = rows
    return r
def covjob(a): m, n, k, pr = a; return covers(m, n, k, Bounds(pr))
_cache = {}
def _B(proved):
    if proved not in _cache: _cache.clear(); _cache[proved] = Bounds(proved)
    return _cache[proved]
def lower_bounds(S=36):
    LB = {(int(r['m']), int(r['n'])): int(r['ex']) for r in csv.DictReader(open(RR + '/results/bipartite-girth8-rect/exact_table.csv'))}
    g = lambda m, n: LB.get((min(m, n), max(m, n)), 0)
    for N in range(2, 2 * S + 1):
        for m in range(1, N // 2 + 1): LB[m, N - m] = max(g(m, N - m), g(m - 1, N - m) + 1 if m > 1 else N - m, g(m, N - m - 1) + 1)
    for N in range(2 * S, 3, -1):
        for m in range(1, N // 2 + 1):
            n = N - m; e = LB[m, n]
            for p, q, d in ((m - 1, n, e // m), (m, n - 1, e // n)):
                if p > 0 and q > 0: LB[min(p, q), max(p, q)] = max(g(p, q), e - d)
    return LB
if __name__ == '__main__':
    N0, N1, W, TO = map(int, sys.argv[1:5]); L = sys.argv[5]; CT = float(sys.argv[6]) if len(sys.argv) > 6 else 600
    T1 = int(os.environ.get('T1', 15)); proved = []; LB = lower_bounds()
    if os.path.exists(L): proved = [tuple(json.loads(l)[x] for x in ('m', 'n', 'ub')) for l in open(L)]
    U = Bounds(proved); ex = ProcessPoolExecutor(4); lock = threading.Lock(); NC = int(os.environ.get('CFG', 4))
    def one(N, m, n):                               # cells with the same m+n do not use each other
        while U(m, n) > LB[m, n]:
            k = U(m, n); pr = tuple(proved); cv = ex.submit(covjob, (m, n, k, pr)).result(); done = False
            if not cv: print(N, (m, n), k, 'LB', LB[m, n], 'too many profiles', flush=True)
            for _, side, mode, z, w, P in cv[:NC]:
                t = time.time(); res = []; bad = None; nsplit = 0
                todo = {ex.submit(job, (z, p, pr, T1, mode, None)) for p in P}
                while todo and not bad:
                    dn, todo = wait(todo, return_when=FIRST_COMPLETED)
                    for f in dn:
                        r = f.result()
                        if r['status'] == 'TO' and 'rows' not in r:        # split by the degrees of the outside rows, long limit
                            sp = prof.row_splits(*z, Bounds(pr), mode, r['profile']); nsplit += 1
                            todo |= {ex.submit(job, (z, r['profile'], pr, TO, mode, q)) for q in sp}; continue
                        res.append(r)
                        if r.get('verdict') != 's VERIFIED UNSAT': bad = r
                    if not bad and time.time() - t > CT: bad = dict(status='CELLTIME', profile='%d left' % len(todo))
                if bad: [g.cancel() for g in todo]
                print(N, (m, n), 'k=%d' % k, 'LB=%d' % LB[m, n], 'min', z[3:], side + mode, 'w>=%s' % w, len(P), 'profiles', '%d split' % nsplit, 'STOP %s %s' % (bad['status'], bad['profile']) if bad else 'REFUTED', '%.0fs cpu %.0fs' % (time.time() - t, sum(r['seconds'] for r in res)), flush=True)
                if not bad: done = True; break
                if bad['status'] == 'SAT': break
            if not done: return
            with lock:
                proved.append((m, n, k - 1)); U.add(m, n, k - 1)
                with open(L, 'a') as fo: fo.write(json.dumps(dict(m=m, n=n, ub=k - 1, side=side, mode=mode, w=w, amin=z[3], bmin=z[4], profiles=sorted(res, key=lambda r: (r['profile'], r.get('rows', ())), reverse=True))) + '\n')
    gate = threading.Semaphore(int(os.environ.get('PAR', 2)))
    def gated(*c):
        with gate: one(*c)
    for N in range(N0, N1 + 1):
        cells = [(m, N - m) for m in range(N // 2, 0, -1) if N - 2 * m <= W]
        th = [threading.Thread(target=gated, args=(N, *c)) for c in cells]
        [x.start() for x in th]; [x.join() for x in th]
        print('N=%d' % N, {(m, n): (LB[m, n], U(m, n)) for m, n in cells}, flush=True)
