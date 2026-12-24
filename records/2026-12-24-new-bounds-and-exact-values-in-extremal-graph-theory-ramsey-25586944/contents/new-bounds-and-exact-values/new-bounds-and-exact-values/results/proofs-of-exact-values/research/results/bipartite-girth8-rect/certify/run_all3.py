#!/usr/bin/env python3
"""Driver v3.  Same per-cell work as run_all.py (SAT sanity run at k=ex, then
UNSAT run at k=ex+1 with the LRAT proof streamed into cake_lpr), plus:

* Averaging lemma (unconditional): deleting each column in turn,
      (n-1) * e(G) = sum_j (e(G) - deg(j)) <= n * ex(m, n-1),
  so ex(m,n) <= floor(n * ex(m,n-1) / (n-1)); likewise for rows.  Before a cell
  is started, this lemma is applied to the upper bounds that are already
  certified (SAT+cake_lpr rows of ../certified_upper.csv and the cake_lpr
  validation cells in validation.txt).  If it gives ex(m,n) <= ex, the cell is
  recorded in ../certified_upper_derived.csv and no SAT run is needed.
* Minimum degrees (unconditional given certified neighbours): if ex(m-1,n) <= U
  is certified, every row of a graph with e >= k edges has degree >= k - U
  (deleting it leaves an (m-1,n) graph).  The UNSAT run then uses
  encode.py --rowmin/--colmin; such cells go to certified_upper_derived.csv with
  their cnf/proof hashes, so certified_upper.csv holds only plain encode.py m n ex+1.
* Scheduling: cells go in order of increasing m+n, but a cell that would become
  derivable if a currently running cell succeeds waits for that cell.
"""
import csv, json, os, subprocess, sys, time, shutil, threading
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
WORK = sys.argv[1]; os.makedirs(WORK, exist_ok=True)
DEADLINE = float(sys.argv[2])
JOBS = int(sys.argv[3]) if len(sys.argv) > 3 else 2
table = {}
for r in csv.DictReader(open(os.path.join(PKG, 'exact_table.csv'))):
    table[int(r['m']), int(r['n'])] = (int(r['ex']), r['new'])
rows = sorted([k for k, v in table.items() if v[1].startswith(('yes', 'new'))], key=lambda k: (sum(k), k))
out_csv = os.path.join(PKG, 'certified_upper.csv')
der_csv = os.path.join(PKG, 'certified_upper_derived.csv')
if not os.path.exists(der_csv):
    open(der_csv, 'w').write('m,n,ex,argument,depends_on\n')
# cake_lpr-verified UNSAT validation cells (validation.txt): ex(m,n) <= k-1
VALID = {(4, 4): 8, (4, 5): 9, (5, 5): 10, (5, 6): 12, (6, 11): 20, (7, 10): 20}
lock = threading.Lock()

def key(a, b): return (min(a, b), max(a, b))

def certified():
    C = dict(VALID)
    for r in csv.DictReader(open(out_csv)):
        if r['cake_lpr_verdict'].startswith('s VERIFIED UNSAT'):
            C[int(r['m']), int(r['n'])] = int(r['ex'])
    D = {}
    for r in csv.DictReader(open(der_csv)):
        D[int(r['m']), int(r['n'])] = int(r['ex'])
    return C, D

def derive(m, n, ex, U):
    """Return (argument, dep) if the averaging lemma applied to bounds in U gives <= ex."""
    for (a, b, mult, side) in ((m, n - 1, n, 'column'), (m - 1, n, m, 'row')):
        u = U.get(key(a, b))
        if u is not None and mult > 1 and (mult * u) // (mult - 1) <= ex:
            return ('delete a %s: ex(%d,%d) <= floor(%d*%d/%d) = %d'
                    % (side, m, n, mult, u, mult - 1, (mult * u) // (mult - 1)), '(%d,%d)' % key(a, b))
    return None

def log(d):
    with lock, open(os.path.join(HERE, 'runs.jsonl'), 'a') as f:
        f.write(json.dumps(d) + '\n')

def run(args, extra):
    r = subprocess.run([sys.executable, os.path.join(HERE, 'run_cell.py')] + args + extra,
                       capture_output=True, text=True)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception:
        return dict(error=r.stdout[-500:] + r.stderr[-500:], args=args)

running = set()
def cell(m, n):
    ex = table[m, n][0]
    w = os.path.join(WORK, 'm%d_n%d' % (m, n))
    d = run([str(m), str(n), str(ex), w], ['--noproof', '--timeout', '120']); d['phase'] = 'sat_at_ex'; log(d)
    with lock:
        C, D = certified(); U = dict(C); U.update(D)
    k = ex + 1
    ur, uc = U.get(key(m - 1, n)), U.get(key(m, n - 1))
    rmin = max(0, k - ur) if ur is not None else 0
    cmin = max(0, k - uc) if uc is not None else 0
    extra = ['--rowmin', str(rmin), '--colmin', str(cmin)] if (rmin or cmin) else []
    d = run([str(m), str(n), str(ex + 1), w], ['--timeout', '1200', '--stream'] + extra); d['phase'] = 'unsat_at_ex+1'; log(d)
    ok = d.get('status') == 'UNSAT' and d.get('cake_lpr', '').startswith('s VERIFIED UNSAT')
    if ok and extra:
        deps = []
        if rmin: deps.append('(%d,%d)' % key(m - 1, n))
        if cmin: deps.append('(%d,%d)' % key(m, n - 1))
        arg = ('SAT: encode.py %d %d %d --rowmin %d --colmin %d is UNSAT (cake_lpr: %s; cnf_sha %s; proof_sha %s; proof_bytes %d; solve_seconds %s); '
               'min degrees from deletion lemma: row >= %d-ex(%d,%d), col >= %d-ex(%d,%d)'
               % (m, n, k, rmin, cmin, d['cake_lpr'], d['cnf_sha'], d['proof_sha'], d['proof_bytes'], d['solve_seconds'],
                  k, m - 1, n, k, m, n - 1))
        with lock, open(der_csv, 'a') as f:
            f.write('%d,%d,%d,"%s",%s\n' % (m, n, ex, arg, ' '.join(deps)))
    elif ok:
        with lock, open(out_csv, 'a') as f:
            f.write('%d,%d,%d,%s,%s,%d,%s,%s\n' % (m, n, ex, d['cnf_sha'], d['proof_sha'], d['proof_bytes'],
                                                  d['cake_lpr'], d['solve_seconds']))
    shutil.rmtree(w, ignore_errors=True)
    with lock:
        running.discard((m, n))

pending = list(rows)
threads = []
while pending or running:
    with lock:
        C, D = certified()
        U = dict(C); U.update(D)
        # derive everything derivable now (fixpoint)
        changed = True
        while changed:
            changed = False
            for (m, n) in list(pending):
                ex = table[m, n][0]
                if (m, n) in C or (m, n) in D:
                    pending.remove((m, n)); continue
                r = derive(m, n, ex, U)
                if r:
                    open(der_csv, 'a').write('%d,%d,%d,"%s",%s\n' % (m, n, ex, r[0], r[1]))
                    D[m, n] = ex; U[m, n] = ex; pending.remove((m, n)); changed = True
        if time.time() > DEADLINE:
            pending = []
        nxt = None
        if len(running) < JOBS:
            hyp = dict(U)
            for (a, b) in running:
                hyp[a, b] = table[a, b][0]
            cands = [c for c in pending if derive(c[0], c[1], table[c][0], hyp) is None]
            # prefer a cell none of whose deletion-neighbours is still running
            nb = lambda c: {key(c[0] - 1, c[1]), key(c[0], c[1] - 1)}
            free = [c for c in cands if not (nb(c) & running)]
            nxt = (free or cands or [None])[0]
        if nxt and shutil.disk_usage(WORK).free > 7 * 10**9:
            pending.remove(nxt); running.add(nxt)
            t = threading.Thread(target=cell, args=nxt); t.start(); threads.append(t)
            continue
    time.sleep(5)
for t in threads:
    t.join()
