#!/usr/bin/env python3
"""Driver: for every 'new' row of ../exact_table.csv in order of increasing m+n,
(1) sanity SAT run at k=ex (no proof, short timeout), (2) UNSAT run at k=ex+1
with LRAT proof streamed (FIFO) into cake_lpr. Two cells in parallel. Appends verified
cells to ../certified_upper.csv and every run to runs.jsonl."""
import csv, json, os, subprocess, sys, time, shutil
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
WORK = sys.argv[1]
os.makedirs(WORK, exist_ok=True)
DEADLINE = float(sys.argv[2])          # unix time after which no new cell starts
JOBS = int(sys.argv[3]) if len(sys.argv) > 3 else 2
rows = [r for r in csv.DictReader(open(os.path.join(PKG, 'exact_table.csv')))
        if r['new'].startswith(('yes', 'new'))]
rows.sort(key=lambda r: (int(r['m']) + int(r['n']), int(r['m'])))
out_csv = os.path.join(PKG, 'certified_upper.csv')
done = set()
if os.path.exists(out_csv):
    for r in csv.DictReader(open(out_csv)):
        done.add((int(r['m']), int(r['n'])))
else:
    open(out_csv, 'w').write('m,n,ex,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds\n')
import threading
lock = threading.Lock()
def run(args, extra):
    r = subprocess.run([sys.executable, os.path.join(HERE, 'run_cell.py')] + args + extra,
                       capture_output=True, text=True)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception:
        return dict(error=r.stdout[-500:] + r.stderr[-500:], args=args)
def log(d):
    with lock, open(os.path.join(HERE, 'runs.jsonl'), 'a') as f:
        f.write(json.dumps(d) + '\n')
def cell(r):
    m, n, ex = int(r['m']), int(r['n']), int(r['ex'])
    if (m, n) in done or time.time() > DEADLINE:
        return
    while shutil.disk_usage(WORK).free < 7 * 10**9:
        time.sleep(30)
    w = os.path.join(WORK, 'm%d_n%d' % (m, n))
    d = run([str(m), str(n), str(ex), w], ['--noproof', '--timeout', '120']); d['phase'] = 'sat_at_ex'; log(d)
    d = run([str(m), str(n), str(ex + 1), w], ['--timeout', '1200', '--stream']); d['phase'] = 'unsat_at_ex+1'; log(d)
    if d.get('status') == 'UNSAT' and d.get('cake_lpr', '').startswith('s VERIFIED UNSAT'):
        with lock, open(out_csv, 'a') as f:
            f.write('%d,%d,%d,%s,%s,%d,%s,%s\n' % (m, n, ex, d['cnf_sha'], d['proof_sha'], d['proof_bytes'],
                                                  d['cake_lpr'], d['solve_seconds']))
    shutil.rmtree(w, ignore_errors=True)
with ThreadPoolExecutor(JOBS) as ex:
    list(ex.map(cell, rows))
