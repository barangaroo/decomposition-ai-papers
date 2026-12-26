#!/usr/bin/env python3
"""Certify ex(m,n) <= k-1 with the rooted encoding.  See README.md.

driver.py auto WORK JOBS TIMEOUT MMAX NMAX SMAX     every cell with m<=MMAX, n<=NMAX, m+n<=SMAX,
   smallest first, top-down: refute e = current upper bound until it meets the lower
   bound (lb.json); a SAT cube raises the lower bound
driver.py queue WORK JOBS TIMEOUT m,n,bound[,T] ...   cells in dependency order
   (bound = ex to certify; 'T' = root on the n-side, i.e. transpose)
Every cube run is a line of cubes.jsonl; a cell goes to cells.jsonl only when all its
cubes are 's VERIFIED UNSAT'."""
import csv, fcntl, hashlib, itertools, json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
BIN = os.path.join(REPO, 'research/f42-work/bin')
G8 = os.path.join(REPO, 'research/results/bipartite-girth8-rect')
key = lambda a, b: (min(a, b), max(a, b))
MAXD = 40
lock = threading.Lock()


def ledger():
    """{(m,n): (bound, source)} : verified upper bounds only."""
    C = {}
    def put(m, n, v, src):
        if key(m, n) not in C or C[key(m, n)][0] > v: C[key(m, n)] = (v, src)
    for f, col in (('certified_upper.csv', 'ex'), ('certified_upper_readoff.csv', 'ex'), ('certified_upper_derived.csv', 'ex')):
        for r in csv.DictReader(open(os.path.join(G8, f))):
            if 'cake_lpr_verdict' in r: assert r['cake_lpr_verdict'].startswith('s VERIFIED UNSAT')
            put(int(r['m']), int(r['n']), int(r[col]), f)
    for m, n, v in ((4, 4, 8), (4, 5, 9), (5, 5, 10), (5, 6, 12), (6, 11, 20), (7, 10, 20)):
        put(m, n, v, 'certify/validation.txt')
    p = os.path.join(HERE, 'cells.jsonl')
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); put(r['m'], r['n'], r['bound'], 'g8-a/cells.jsonl')
    return C


def closure():
    """Verified bounds closed under one-vertex deletion:
    ex(a,b) <= max{e : e - floor(e/b) <= ex(a,b-1)} (delete a min-degree vertex)."""
    C = ledger()
    U = {}
    why = {}
    step = lambda u, b: max(e for e in range(u, 2 * u + b + 2) if e - e // b <= u)
    for a in range(1, MAXD):
        for b in range(a, MAXD):
            c = [(a * b, 'trivial')]
            if a == 1: c.append((b, 'trivial'))
            if a == 2: c.append((b + 1, 'C4-free: two rows share <= 1 column'))
            if (a, b) in C: c.append(C[a, b])
            if b > 1:
                q = key(a, b - 1); c.append((step(U[q], b), 'min-degree deletion from ex(%d,%d)<=%d' % (*q, U[q])))
            if a > 1:
                q = key(a - 1, b); c.append((step(U[q], a), 'min-degree deletion from ex(%d,%d)<=%d' % (*q, U[q])))
            U[a, b], why[a, b] = min(c, key=lambda t: t[0])
    return U, why


def partitions(s, mx, minpart, maxlen):
    """nonincreasing tuples of parts in [minpart, mx] with sum s and length <= maxlen"""
    if s == 0:
        yield ()
        if minpart == 0:
            for z in range(1, maxlen + 1): yield (0,) * z
        return
    if maxlen == 0: return
    for a in range(min(s, mx), max(minpart, 1) - 1, -1):
        for r in partitions(s - a, a, minpart, maxlen - 1): yield (a,) + r


def lower_root(m, n, k):
    """least possible max_i (number of rows at distance 2 from row i): total = sum_c deg(deg-1)"""
    q, r = divmod(k, n)
    tot = r * (q + 1) * q + (n - r) * q * (q - 1)
    return -(-tot // m)


def cubes(m, n, k, rowmin, colmin, U):
    """Counting lemma (README): a root with s rows at distance 2 and degree d forces
    e <= n + s + ex(m-1-s, n-d), so such P with n+s+U < k are skipped.
    Pendant lemma: z zero parts = z pendant columns, so e <= z + ex(m, n-z)."""
    L = lower_root(m, n, k)
    # degree-sum lemma: WLOG e = k, so the column degrees of the cube must fit into k
    fits = lambda P: sum(P) + len(P) + (n - len(P)) * colmin <= k
    ub = lambda a, b: 0 if min(a, b) <= 0 else U[key(a, b)]
    out = []
    for s in range(L, m):
        for P in partitions(s, m - 1, max(colmin, 1) - 1, n):
            if len(P) >= rowmin and fits(P) and (0 not in P or P.count(0) + ub(m, n - P.count(0)) >= k) and n + s + ub(m - 1 - s, n - len(P)) >= k: out.append(P)
    return L, out


def run_cube(work, m, n, k, P, rowmin, colmin, timeout, sub='', stop=None, opts=()):
    if stop and stop.is_set(): return dict(P=str(P), seconds=0, solver='SKIPPED', verdict='NONE', proof_bytes=0)
    ps = ','.join(map(str, P)) or 'x'
    tag = '%d_%d_%d_%s_%s' % (m, n, k, ps.replace(',', '-'), sub.replace(',', '-'))
    cnf = os.path.join(work, tag + '.cnf'); f1 = cnf + '.p1'; f2 = cnf + '.p2'
    args = [str(m), str(n), str(k), ps, '--rowmin', str(rowmin), '--colmin', str(colmin)] + (['--sub', sub] if sub else []) + list(opts)
    subprocess.run([sys.executable, os.path.join(HERE, 'encode_root.py')] + args + ['-o', cnf], check=True)
    res = dict(m=m, n=n, k=k, P=ps, sub=sub, rowmin=rowmin, colmin=colmin, encode_args=' '.join(args),
               cnf_sha=hashlib.sha256(open(cnf, 'rb').read()).hexdigest())
    for f in (f1, f2):
        if os.path.exists(f): os.remove(f)
        os.mkfifo(f)
    t0 = time.time()
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=1500', '--CML_STACK_SIZE=300', cnf, f2],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    so = open(cnf + '.out', 'w')
    sv = subprocess.Popen(['timeout', str(timeout), BIN + '/cadical', '-q', '--lrat', '--binary=false', cnf, f1], stdout=so)
    if stop:
        stop.procs.add(sv)
        if stop.is_set(): sv.terminate()
    h = hashlib.sha256(); nb = 0
    try:
        with open(f1, 'rb') as a, open(f2, 'wb') as b:
            while True:
                x = a.read(1 << 20)
                if not x: break
                h.update(x); nb += len(x); b.write(x)
    except BrokenPipeError:
        sv.kill(); res['pump'] = 'checker exited early'
    rc = sv.wait(); so.close()
    if stop:
        stop.procs.discard(sv)
        if rc == 10:
            stop.set()
            for q in list(stop.procs): q.terminate()
    out = ck.communicate()[0].decode().strip().splitlines()
    res.update(seconds=round(time.time() - t0, 1), solver={10: 'SAT', 20: 'UNSAT', 124: 'STOPPED' if stop and stop.is_set() else 'TIMEOUT'}.get(rc, 'RC%d' % rc),
               proof_sha=h.hexdigest(), proof_bytes=nb,
               verdict=out[-1] if out and rc == 20 and ck.returncode == 0 else 'NONE')
    if rc == 10:
        T = set()
        for l in open(cnf + '.out'):
            if l[0] == 'v': T |= {int(t) for t in l.split()[1:] if int(t) > 0}
        res['model'] = [[j for j in range(n) if i * n + j + 1 in T] for i in range(m)]
    for f in (cnf, f1, f2, cnf + '.out'): os.remove(f)
    with lock, open(os.path.join(HERE, 'cubes.jsonl'), 'a') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.write(json.dumps(res) + '\n')
    return res


def params(M, N, k):
    """degree bounds from the verified closure, with their justification"""
    U, why = closure()
    dep = []
    rm = max(0, k - U[key(M - 1, N)]); cm = max(0, k - U[key(M, N - 1)])
    if rm: dep.append(('rowmin', rm, key(M - 1, N), U[key(M - 1, N)], why[key(M - 1, N)]))
    if cm: dep.append(('colmin', cm, key(M, N - 1), U[key(M, N - 1)], why[key(M, N - 1)]))
    return rm, cm, dep, U, why


def extra(M, N, k, rm, cm, U):
    """README, 'Neighbourhood bounds': options that say more than rowmin/colmin"""
    ub = lambda a, b: 0 if min(a, b) <= 0 else U[key(a, b)]
    o = []
    e = k + 1 - ub(M - 1, N - 1)
    if e > max(rm, 1) + max(cm, 1): o += ['--edgesum', str(min(e, 9))]
    r = k + 2 - ub(M - 2, N - 1)
    if r > 2 * max(rm, 1) + max(cm, 2): o += ['--rcr', str(min(r, 11))]
    b = {t: k - t - ub(M - 1, N - t) for t in range(max(rm, 1), 9)}
    b = {t: v for t, v in b.items() if v > t * (max(cm, 1) - 1)}
    if b: o += ['--ball', ','.join('%d:%d' % z for z in b.items())]
    return o


def cell(ex, work, m, n, bound, T, timeout):
    k = bound + 1
    M, N = (n, m) if T else (m, n)
    rm, cm, dep, U, why = params(M, N, k)
    if U[key(m, n)] <= bound:
        print('(%d,%d)<=%d already: %s' % (m, n, bound, why[key(m, n)]), flush=True); return True
    L, cs = cubes(M, N, k, rm, cm, U); opts = extra(M, N, k, rm, cm, U)
    # reuse verified cubes from an interrupted run
    old = {}
    p = os.path.join(HERE, 'cubes.jsonl')
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l)
            if r['encode_args'] == ' '.join(map(str, [M, N, k, r['P'], '--rowmin', rm, '--colmin', cm] + opts)) and r['verdict'] == 's VERIFIED UNSAT': old[r['P']] = r
    t0 = time.time()
    stop = threading.Event(); stop.procs = set()
    fs = [ex.submit(run_cube, work, M, N, k, P, rm, cm, timeout, '', stop, opts) for P in cs if (','.join(map(str, P)) or 'x') not in old]
    rs = list(old.values()) + [f.result() for f in fs]
    bad = [r for r in rs if r['verdict'] != 's VERIFIED UNSAT']
    print('(%d,%d)<=%d rows=%d rowmin=%d colmin=%d root>=%d cubes=%d bad=%s cpu=%.0f wall=%.0f max=%.0f' % (
        m, n, bound, M, rm, cm, L, len(cs), [(r['P'], r['solver']) for r in bad if r['solver'] not in ('SKIPPED', 'STOPPED', 'RC-15')], sum(r['seconds'] for r in rs),
        time.time() - t0, max([r['seconds'] for r in rs] or [0])), flush=True)
    for r in bad:
        if r['solver'] == 'SAT': return r['model']
    if bad or len(rs) != len(cs): return False
    rec = dict(m=m, n=n, bound=bound, rows=M, cols=N, rowmin=rm, colmin=cm, opts=opts, root_min=L, ncubes=len(cs),
               deps=[dict(use=a, value=b, cell=list(c), bound=d, source=e) for a, b, c, d, e in dep],
               seconds=round(sum(r['seconds'] for r in rs), 1), proof_bytes=sum(r['proof_bytes'] for r in rs))
    with open(os.path.join(HERE, 'cells.jsonl'), 'a') as f: f.write(json.dumps(rec) + '\n')
    return True


def auto(ex, work, timeout, M, N, S):
    import lb
    P = os.path.join(HERE, 'lb.json')
    for m, n in sorted(((m, n) for m in range(3, M + 1) for n in range(m, N + 1) if m + n <= S), key=lambda c: (sum(c), -c[0])):
        while True:
            L = json.load(open(P)); b = sum(map(len, L['%d,%d' % (m, n)]))
            u = closure()[0][m, n]
            if u <= b: break
            r = cell(ex, work, m, n, u - 1, False, timeout)
            if r is True: continue
            if not isinstance(r, list): break
            R = [frozenset(x) for x in r]; assert lb.ok(R) and sum(map(len, R)) >= u
            L['%d,%d' % (m, n)] = [sorted(x) for x in R]; json.dump(L, open(P, 'w'))
            print('LB raised (%d,%d) to %d' % (m, n, sum(map(len, R))), flush=True)


if __name__ == '__main__':
    mode, work, jobs, timeout, *q = sys.argv[1:]
    os.makedirs(work, exist_ok=True)
    with ThreadPoolExecutor(int(jobs)) as ex:
        if mode == 'auto': auto(ex, work, int(timeout), *map(int, q))
        else:
            for c in q:
                f = c.split(','); cell(ex, work, int(f[0]), int(f[1]), int(f[2]), len(f) > 3, int(timeout))
