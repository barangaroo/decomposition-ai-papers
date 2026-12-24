#!/usr/bin/env python3
"""Driver v4 (one slot per instance; run two instances with disjoint queues).
Usage: run_queue.py WORKDIR DEADLINE_UNIX 'MxN[:dep1+dep2],MxN,...'

Per cell, same work and bookkeeping as run_all3.py:
  * a 'new' cell already derivable by the averaging lemma from certified bounds
    is written to ../certified_upper_derived.csv and skipped;
  * otherwise SAT sanity run at k=ex, then UNSAT run at k=ex+1 (LRAT streamed
    into cake_lpr), with --rowmin/--colmin from certified deletion-neighbours.
  * plain runs of 'new' cells -> ../certified_upper.csv; min-degree runs of new
    cells -> ../certified_upper_derived.csv;
    runs of 'read off list' cells (stepping stones, also made unconditional)
    -> ../certified_upper_readoff.csv.
A cell first waits until each listed dependency is resolved (certified, derived,
or has a finished unsat_at_ex+1 line in runs.jsonl)."""
import csv, json, os, subprocess, sys, time, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
WORK = sys.argv[1]; os.makedirs(WORK, exist_ok=True)
DEADLINE = float(sys.argv[2])
QUEUE = []
for item in sys.argv[3].split(','):
    c, _, deps = item.partition(':')
    m, n = map(int, c.split('x'))
    QUEUE.append(((m, n), [tuple(map(int, d.split('x'))) for d in deps.split('+') if d]))
table = {}
for r in csv.DictReader(open(os.path.join(PKG, 'exact_table.csv'))):
    table[int(r['m']), int(r['n'])] = (int(r['ex']), r['new'])
out_csv = os.path.join(PKG, 'certified_upper.csv')
der_csv = os.path.join(PKG, 'certified_upper_derived.csv')
ro_csv = os.path.join(PKG, 'certified_upper_readoff.csv')
if not os.path.exists(ro_csv):
    open(ro_csv, 'w').write('m,n,ex,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds,rowmin,colmin,depends_on\n')
VALID = {(4, 4): 8, (4, 5): 9, (5, 5): 10, (5, 6): 12, (6, 11): 20, (7, 10): 20}
key = lambda a, b: (min(a, b), max(a, b))

def certified():
    U = dict(VALID)
    for f in (out_csv, ro_csv):
        for r in csv.DictReader(open(f)):
            if r['cake_lpr_verdict'].startswith('s VERIFIED UNSAT'):
                U[int(r['m']), int(r['n'])] = int(r['ex'])
    for r in csv.DictReader(open(der_csv)):
        U[int(r['m']), int(r['n'])] = int(r['ex'])
    return U

START_LINES = sum(1 for _ in open(os.path.join(HERE, 'runs.jsonl')))

def finished(c):
    if c in certified():
        return True
    for i, line in enumerate(open(os.path.join(HERE, 'runs.jsonl'))):
        if i < START_LINES:      # only runs finished after this driver started
            continue
        try:
            d = json.loads(line)
        except Exception:
            continue
        if (d.get('m'), d.get('n')) == c and d.get('phase') == 'unsat_at_ex+1':
            return True
    return False

def derive(m, n, ex, U):
    for (a, b, mult, side) in ((m, n - 1, n, 'column'), (m - 1, n, m, 'row')):
        u = U.get(key(a, b))
        if u is not None and mult > 1 and (mult * u) // (mult - 1) <= ex:
            return ('delete a %s: ex(%d,%d) <= floor(%d*%d/%d) = %d'
                    % (side, m, n, mult, u, mult - 1, (mult * u) // (mult - 1)), '(%d,%d)' % key(a, b))
    return None

def log(d):
    with open(os.path.join(HERE, 'runs.jsonl'), 'a') as f:
        f.write(json.dumps(d) + '\n')

def run(args, extra):
    r = subprocess.run([sys.executable, os.path.join(HERE, 'run_cell.py')] + args + extra,
                       capture_output=True, text=True)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception:
        return dict(error=r.stdout[-500:] + r.stderr[-500:], args=args)

for (m, n), deps in QUEUE:
    while not all(finished(d) for d in deps) and time.time() < DEADLINE:
        time.sleep(10)
    if time.time() > DEADLINE:
        break
    ex, kind = table[m, n]
    isnew = kind.startswith(('yes', 'new'))
    U = certified()
    if (m, n) in U:
        continue
    if isnew:
        r = derive(m, n, ex, U)
        if r:
            open(der_csv, 'a').write('%d,%d,%d,"%s",%s\n' % (m, n, ex, r[0], r[1]))
            continue
    while shutil.disk_usage(WORK).free < 7 * 10**9:
        time.sleep(30)
    w = os.path.join(WORK, 'm%d_n%d' % (m, n))
    d = run([str(m), str(n), str(ex), w], ['--noproof', '--timeout', '120']); d['phase'] = 'sat_at_ex'; log(d)
    k = ex + 1
    U = certified()
    ur, uc = U.get(key(m - 1, n)), U.get(key(m, n - 1))
    rmin = max(0, k - ur) if ur is not None else 0
    cmin = max(0, k - uc) if uc is not None else 0
    extra = ['--rowmin', str(rmin), '--colmin', str(cmin)] if (rmin or cmin) else []
    d = run([str(m), str(n), str(k), w], ['--timeout', '1200', '--stream'] + extra); d['phase'] = 'unsat_at_ex+1'; log(d)
    shutil.rmtree(w, ignore_errors=True)
    if not (d.get('status') == 'UNSAT' and d.get('cake_lpr', '').startswith('s VERIFIED UNSAT')):
        continue
    dep = ' '.join((['(%d,%d)' % key(m - 1, n)] if rmin else []) + (['(%d,%d)' % key(m, n - 1)] if cmin else []))
    if not isnew:
        open(ro_csv, 'a').write('%d,%d,%d,%s,%s,%d,%s,%s,%d,%d,%s\n' % (m, n, ex, d['cnf_sha'], d['proof_sha'],
                                d['proof_bytes'], d['cake_lpr'], d['solve_seconds'], rmin, cmin, dep))
    elif extra:
        arg = ('SAT: encode.py %d %d %d --rowmin %d --colmin %d is UNSAT (cake_lpr: %s; cnf_sha %s; proof_sha %s; proof_bytes %d; solve_seconds %s); '
               'min degrees from deletion lemma: row >= %d-ex(%d,%d), col >= %d-ex(%d,%d)'
               % (m, n, k, rmin, cmin, d['cake_lpr'], d['cnf_sha'], d['proof_sha'], d['proof_bytes'], d['solve_seconds'],
                  k, m - 1, n, k, m, n - 1))
        open(der_csv, 'a').write('%d,%d,%d,"%s",%s\n' % (m, n, ex, arg, dep))
    else:
        open(out_csv, 'a').write('%d,%d,%d,%s,%s,%d,%s,%s\n' % (m, n, ex, d['cnf_sha'], d['proof_sha'],
                                 d['proof_bytes'], d['cake_lpr'], d['solve_seconds']))
