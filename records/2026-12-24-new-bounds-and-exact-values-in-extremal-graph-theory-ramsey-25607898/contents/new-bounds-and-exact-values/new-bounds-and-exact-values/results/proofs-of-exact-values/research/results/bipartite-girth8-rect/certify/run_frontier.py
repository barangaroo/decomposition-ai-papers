#!/usr/bin/env python3
"""Driver v5 ('frontier'): certify upper bounds level by level (increasing m+n)
in a band of near-balanced cells, so that every cell gets minimum-degree
constraints from certified bounds on its deletion-neighbours.

Certified upper bounds UB(m,n) (all unconditional):
  * trivial: ex(1,n) = n; ex(2,n) <= n+1 (two rows share <= 1 column: C4-free);
  * every cake_lpr-verified UNSAT in ../certified_upper*.csv and validation.txt;
  * closure under the averaging lemma ex(m,n) <= floor(n ex(m,n-1)/(n-1)) (and rows)
    and monotonicity ex(m,n) <= ex(m,n+1), ex(m+1,n).
Target for a cell = its exact_table value, else the Afzaly-McKay *conditional*
upper bound (used only as the number we try to prove; a cell whose UB already
reaches the target is skipped).  The SAT run is encode.py m n t+1 with
--rowmin t+1-UB(m-1,n) --colmin t+1-UB(m,n-1) (deletion lemma).
Outputs: new table cells -> ../certified_upper.csv (no min-degree) or
../certified_upper_derived.csv; read-off cells -> ../certified_upper_readoff.csv;
other cells -> ../certified_upper_frontier.csv.
Usage: run_frontier.py WORK DEADLINE NMIN NMAX BAND JOBS"""
import csv, json, os, subprocess, sys, time, shutil, threading
HERE = os.path.dirname(os.path.abspath(__file__)); PKG = os.path.dirname(HERE)
WORK = sys.argv[1]; os.makedirs(WORK, exist_ok=True)
DEADLINE = float(sys.argv[2]); NMIN, NMAX, BAND, JOBS = map(int, sys.argv[3:7])
key = lambda a, b: (min(a, b), max(a, b))
table = {}
for r in csv.DictReader(open(os.path.join(PKG, 'exact_table.csv'))):
    table[int(r['m']), int(r['n'])] = (int(r['ex']), r['new'])
# conditional targets (Afzaly-McKay), as in ../code/rect8.py
COND = {}
for l in open(os.path.join(PKG, 'code', 'b46parts.txt')):
    p = l.split(); N, E, tag = int(p[0]), int(p[1]), p[2]
    if tag == 'maybe': continue
    parts = set(int(x) for x in p[4:] if x.isdigit())
    for m in range(1, N // 2 + 1):
        COND[m, N - m] = E if (m in parts or tag != 'all') else E - 1
for it in range(60):
    ch = False
    for (m, n) in list(COND):
        for a, b in ((m + 1, n), (m, n + 1)):
            k2 = key(a, b)
            if k2 in COND and COND[k2] < COND[m, n]: COND[m, n] = COND[k2]; ch = True
    if not ch: break
def target(m, n):
    return table[m, n][0] if (m, n) in table else COND.get((m, n))
F = {'main': os.path.join(PKG, 'certified_upper.csv'), 'der': os.path.join(PKG, 'certified_upper_derived.csv'),
     'ro': os.path.join(PKG, 'certified_upper_readoff.csv'), 'fr': os.path.join(PKG, 'certified_upper_frontier.csv')}
if not os.path.exists(F['fr']):
    open(F['fr'], 'w').write('m,n,bound,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds,rowmin,colmin,note\n')
VALID = {(4, 4): 8, (4, 5): 9, (5, 5): 10, (5, 6): 12, (6, 11): 20, (7, 10): 20}
lock = threading.Lock()
MAXD = 64
def ub_closure():
    C = dict(VALID)
    for f, col in ((F['main'], 'ex'), (F['ro'], 'ex'), (F['der'], 'ex'), (F['fr'], 'bound')):
        for r in csv.DictReader(open(f)):
            if 'cake_lpr_verdict' in r and not r['cake_lpr_verdict'].startswith('s VERIFIED UNSAT'):
                continue
            k2 = key(int(r['m']), int(r['n'])); C[k2] = min(C.get(k2, 10**9), int(r[col]))
    UB = {}
    for a in range(1, MAXD):
        for b in range(a, MAXD):
            UB[a, b] = a * b
    for b in range(1, MAXD):
        UB[1, b] = b
    for b in range(2, MAXD):
        UB[2, b] = min(UB[2, b], b + 1)
    for k2, v in C.items():
        if k2 in UB: UB[k2] = min(UB[k2], v)
    ch = True
    while ch:
        ch = False
        for a in range(1, MAXD):
            for b in range(a, MAXD):
                best = UB[a, b]
                if b - 1 >= 1 and b > 1:
                    best = min(best, (b * UB[key(a, b - 1)]) // (b - 1))
                if a > 1:
                    best = min(best, (a * UB[key(a - 1, b)]) // (a - 1))
                if b + 1 < MAXD: best = min(best, UB[key(a, b + 1)])
                if a + 1 < MAXD: best = min(best, UB[key(a + 1, b)])
                if best < UB[a, b]: UB[a, b] = best; ch = True
    return C, UB
def log(d):
    with lock, open(os.path.join(HERE, 'runs.jsonl'), 'a') as f: f.write(json.dumps(d) + '\n')
def run(args, extra):
    r = subprocess.run([sys.executable, os.path.join(HERE, 'run_cell.py')] + args + extra, capture_output=True, text=True)
    try: return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception: return dict(error=r.stdout[-500:] + r.stderr[-500:], args=args)
cells = []
for N in range(NMIN, NMAX + 1):
    for m in range(1, N // 2 + 1):
        n = N - m
        if n - m <= BAND and target(m, n) is not None:
            cells.append((m, n))
cells.sort(key=lambda c: (sum(c), -c[0]))
running = set(); done = set()
def cell(m, n, t, rmin, cmin, note):
    w = os.path.join(WORK, 'f%d_%d' % (m, n)); k = t + 1
    kind = table.get((m, n), (None, 'cond'))[1]
    if kind != 'cond':
        d = run([str(m), str(n), str(t), w], ['--noproof', '--timeout', '120']); d['phase'] = 'sat_at_ex'; log(d)
    extra = ['--rowmin', str(rmin), '--colmin', str(cmin)] if (rmin or cmin) else []
    d = run([str(m), str(n), str(k), w], ['--timeout', '1200', '--stream'] + extra)
    d['phase'] = 'unsat_at_ex+1' if kind != 'cond' else 'frontier_unsat_at_bound+1'; d['note'] = note; log(d)
    shutil.rmtree(w, ignore_errors=True)
    if d.get('status') == 'UNSAT' and d.get('cake_lpr', '').startswith('s VERIFIED UNSAT'):
        with lock:
            if kind.startswith(('yes', 'new')) and not extra:
                open(F['main'], 'a').write('%d,%d,%d,%s,%s,%d,%s,%s\n' % (m, n, t, d['cnf_sha'], d['proof_sha'], d['proof_bytes'], d['cake_lpr'], d['solve_seconds']))
            elif kind.startswith(('yes', 'new')):
                arg = ('SAT: encode.py %d %d %d --rowmin %d --colmin %d is UNSAT (cake_lpr: %s; cnf_sha %s; proof_sha %s; proof_bytes %d; solve_seconds %s); %s'
                       % (m, n, k, rmin, cmin, d['cake_lpr'], d['cnf_sha'], d['proof_sha'], d['proof_bytes'], d['solve_seconds'], note))
                open(F['der'], 'a').write('%d,%d,%d,"%s",%s\n' % (m, n, t, arg, 'certified upper bounds on (%d,%d) and (%d,%d)' % (key(m - 1, n) + key(m, n - 1))))
            elif kind == 'cond':
                open(F['fr'], 'a').write('%d,%d,%d,%s,%s,%d,%s,%s,%d,%d,"%s"\n' % (m, n, t, d['cnf_sha'], d['proof_sha'], d['proof_bytes'], d['cake_lpr'], d['solve_seconds'], rmin, cmin, note))
            else:
                open(F['ro'], 'a').write('%d,%d,%d,%s,%s,%d,%s,%s,%d,%d,%s\n' % (m, n, t, d['cnf_sha'], d['proof_sha'], d['proof_bytes'], d['cake_lpr'], d['solve_seconds'], rmin, cmin, note))
    with lock:
        running.discard((m, n)); done.add((m, n))
pending = list(cells)
while (pending or running):
    if time.time() > DEADLINE and not running: break
    started = False
    with lock:
        C, UB = ub_closure()
        for c in list(pending):
            t = target(*c)
            if UB[key(*c)] <= t:
                pending.remove(c); done.add(c)
                if table.get(c, (0, ''))[1].startswith(('yes', 'new')) and c not in C:
                    # exact new cell certified by the averaging/monotonicity closure
                    open(F['der'], 'a').write('%d,%d,%d,"%s",%s\n' % (c[0], c[1], t, 'averaging/monotonicity closure of certified bounds gives <= %d' % UB[key(*c)], 'closure'))
        if len(running) < JOBS and time.time() < DEADLINE:
            for c in pending:
                deps = [d for d in (key(c[0] - 1, c[1]), key(c[0], c[1] - 1)) if d in pending or d in running]
                if deps: continue
                m, n = c; t = target(m, n); k = t + 1
                rmin = max(0, k - UB[key(m - 1, n)]) if m > 1 else 0
                cmin = max(0, k - UB[key(m, n - 1)]) if n > 1 else 0
                note = 'row>=%d-UB(%d,%d)=%d-%d, col>=%d-UB(%d,%d)=%d-%d' % (k, m - 1, n, k, UB[key(m - 1, n)], k, m, n - 1, k, UB[key(m, n - 1)])
                pending.remove(c); running.add(c)
                threading.Thread(target=cell, args=(m, n, t, rmin, cmin, note)).start(); started = True
                break
    if not started: time.sleep(5)
