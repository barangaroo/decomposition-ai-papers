#!/usr/bin/env python3
"""Implication runs.  usage: implied.py LEDGER OUT T1 TO CT PAR CELL[,..]...   ("all" = every table cell that needs a proof)
For a table cell (m,n)=ex, U = Bounds(ledger lines + table values of smaller cells).  Every profile/CNF is built with U; every value of
U that was read is recorded.  An OUT line says: IF ex(m',n') <= v for all recorded (m',n',v), THEN ex(m,n) <= ub.
discharge.py turns these into unconditional bounds; an assumption is never counted as proved."""
import csv, hashlib, json, os, sys, threading, time
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
import climb, prof, penc
TABLE = {(int(r['m']), int(r['n'])): int(r['ex']) for r in csv.DictReader(open(climb.RR + '/results/bipartite-girth8-rect/exact_table.csv'))}
EXTRA = {(22, 26): 78, (23, 25): 78, (25, 34): 102, (26, 36): 109, (27, 35): 110, (28, 34): 110, (27, 36): 112, (28, 35): 112}          # further bounds that may be assumed (recorded like all others; need their own proof)
WANT = {**TABLE, **EXTRA}
if os.environ.get('WANTCSV'):               # other bounds in place of the table: columns m,n,ub (all recorded in `assumes` when read); cells may then be given as m,n,target
    WANT = {(int(r['m']), int(r['n'])): int(r['ub']) for r in csv.DictReader(open(os.environ['WANTCSV']))}
    for _c in sys.argv[7:]:
        if _c.count(',') == 2: _m, _n, _k = map(int, _c.split(',')); WANT[_m, _n] = _k
CACHE = os.environ.get('CACHE')              # solved CNFs by sha256, so that an interrupted run loses nothing
class Rec:
    """records every bound that is read"""
    def __init__(self, U): self.U = U; self.used = {}
    def __call__(self, m, n):
        v = self.U(m, n)
        if min(m, n) > 0: self.used[min(m, n), max(m, n)] = v
        return v
def bounds(led, m, n, k):
    """proved lines, plus table values for cells inside (m,n), plus the already refuted steps ub=k for (m,n) itself"""
    U = climb.Bounds(led)
    for (a, b), v in WANT.items():
        if a + b < m + n: U.add(a, b, v)
    if k is not None: U.add(m, n, k)
    return U
def plan(a):
    led, m, n, k = a; U = Rec(bounds(led, m, n, None)); cv = climb.covers(m, n, k, U); return cv, U.used
def job(a):
    led, m, n, z, p, TO, mode, rows = a; U = Rec(bounds(led, m, n, None))
    top, cl = penc.build(*z, p, U, mode, rows)
    sha = hashlib.sha256(('p cnf %d %d\n' % (top, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)).encode()).hexdigest()
    r = None
    if CACHE and os.path.exists(CACHE):
        for l in open(CACHE):
            if sha in l: r = json.loads(l)
    if r is None:
        r = climb.certify(top, cl, TO); assert r['cnf_sha'] == sha
        if CACHE and r.get('verdict') == 's VERIFIED UNSAT':
            with open(CACHE, 'a') as f: f.write(json.dumps(r) + '\n')
        if r['seconds'] > 60: print('   ', (m, n), mode, p, 'rows' if rows else '', r['status'], r['seconds'], flush=True)
    r['profile'] = p
    if rows is not None: r['rows'] = rows
    return r, U.used
def splits(a):
    led, m, n, z, mode, p = a; U = Rec(bounds(led, m, n, None)); return p, prof.row_splits(*z, U, mode, p), U.used
def key(u): return sorted([a, b, v] for (a, b), v in u.items())
if __name__ == '__main__':
    L, O = sys.argv[1:3]; T1, TO, CT, PAR = map(int, sys.argv[3:7]); lock = threading.Lock()
    led = tuple(tuple(json.loads(l)[x] for x in ('m', 'n', 'ub')) for l in open(L))
    done = {(r['m'], r['n']): r['ub'] for r in map(json.loads, open(O))} if os.path.exists(O) else {}
    Up = climb.Bounds(led)
    if sys.argv[7] == 'all': cells = [c for c in sorted(TABLE, key=lambda c: (sum(c), c[1] - c[0])) if Up(*c) > TABLE[c]]
    else: cells = [tuple(map(int, c.split(',')))[:2] for c in sys.argv[7:]]
    ex = ProcessPoolExecutor(4); gate = threading.Semaphore(PAR)
    def one(m, n):
        with gate:
            k = min(bounds(led, m, n, None)(m, n), done.get((m, n), 10 ** 9))
            if k <= WANT[m, n]: print((m, n), 'deletion only' if (m, n) not in done else 'done before', flush=True); return
            while k > WANT[m, n]:
                cv, used = ex.submit(plan, (led, m, n, k)).result(); good = False
                for _, side, mode, z, w, P in cv:
                    t = time.time(); bad = None; res = []; use = dict(used); ns = 0
                    todo = {ex.submit(job, (led, m, n, z, p, T1, mode, None)) for p in P}
                    while todo and not bad:
                        dn, todo = wait(todo, return_when=FIRST_COMPLETED)
                        for f in dn:
                            q = f.result()
                            if len(q) == 3:
                                use.update(q[2]); todo |= {ex.submit(job, (led, m, n, z, q[0], TO, mode, s)) for s in q[1]}; continue
                            r, u = q; use.update(u)
                            if r['status'] == 'TO' and 'rows' not in r: ns += 1; todo.add(ex.submit(splits, (led, m, n, z, mode, r['profile']))); continue
                            res.append(r)
                            if r.get('verdict') != 's VERIFIED UNSAT': bad = r
                        if not bad and time.time() - t > CT: bad = dict(status='CELLTIME', profile='%d left' % len(todo))
                    if bad: [g.cancel() for g in todo]
                    print((m, n), 'k=%d' % k, 'min', z[3:], side + mode, 'w>=%s' % w, len(P), 'profiles', ns, 'split', 'STOP %s %s' % (bad['status'], bad['profile']) if bad else 'REFUTED (implication)', '%.0fs cpu %.0fs' % (time.time() - t, sum(r['seconds'] for r in res)), flush=True)
                    if not bad: good = True; break
                    if bad['status'] == 'SAT': break
                if not good: return
                with lock:
                    open(O, 'a').write(json.dumps(dict(m=m, n=n, ub=k - 1, side=side, mode=mode, w=w, amin=z[3], bmin=z[4], assumes=key(use), profiles=sorted(res, key=lambda r: (r['profile'], r.get('rows', ())), reverse=True))) + '\n')
                k -= 1
    th = [threading.Thread(target=one, args=c) for c in cells]
    [x.start() for x in th]; [x.join() for x in th]
