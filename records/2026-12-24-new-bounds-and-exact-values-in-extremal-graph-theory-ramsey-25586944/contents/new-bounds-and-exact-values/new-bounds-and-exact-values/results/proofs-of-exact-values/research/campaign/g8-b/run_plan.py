#!/usr/bin/env python3
"""Run the SAT steps of conditional/plan_full.txt for chosen cells, all column types in one worker pool.
Usage: run_plan.py "20,21 20,22 ..." [--jobs 4] [--timeout 900]
Each cell proves an IMPLICATION: if the two input bounds in `assumes` hold, then ex(a,b) <= bound (see README, "Method").
The inputs are the plan's own bounds.  colmin/rowmin are recomputed here from those inputs, not copied from the plan line.
Per type: conditional/types_ROWS_COLS_E.csv.  Types already certified are skipped by name on restart; audit_conditional.py re-checks every CNF hash."""
import argparse, csv, hashlib, os, re, tempfile, threading, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from run_types import seqs, name, run, HERE
C = HERE + '/conditional'

def load():
    U, P = {}, {}
    for l in open(C + '/plan_full.txt'):
        a, b, g = map(int, re.match(r'\((\d+),(\d+)\)<=(\d+)', l).groups()); U[a, b] = g
        r = re.search(r'run_types.py (\d+) (\d+) (\d+) (\d+) --rowmin (\d+)', l)
        P[a, b] = tuple(map(int, r.groups())) if r else None
    return U, P

def job(a, b, U, P):
    m, n, e, cm, rm = P[a, b]; key = lambda x, y: (min(x, y), max(x, y))
    c, r = key(m, n - 1), key(m - 1, n)
    assert {m, n} == {a, b} and e == U[a, b] + 1 and cm == e - U[c] and rm == e - U[r]
    return m, n, e, cm, rm, c, r

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('cells'); ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=int, default=900)
    a = ap.parse_args(); U, P = load(); lock = threading.Lock(); tasks = []; left = {}
    for s in a.cells.split():
        m, n, e, cm, rm, c, r = job(*map(int, s.split(',')), U, P)
        path = C + '/types_%d_%d_%d.csv' % (m, n, e)
        if not os.path.exists(path): open(path, 'w').write('type,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
        done = {x['type'] for x in csv.DictReader(open(path)) if x['verdict'] == 's VERIFIED UNSAT'}
        L = [name(D) for D in seqs(n, e, cm, m)]; todo = [D for D in L if D not in done]; left[s] = [len(todo), 0]
        tasks += [(s, m, n, D, rm, path) for D in todo]
    print(len(tasks), 'types to run', flush=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, ThreadPoolExecutor(a.jobs) as ex:
        def go(t):
            s, m, n, D, rm, path = t; res = run(m, n, D, tmp, a.timeout, rm)
            with lock:
                csv.writer(open(path, 'a'), lineterminator='\n').writerow(res); left[s][0] -= 1
                if res[4] != 's VERIFIED UNSAT': left[s][1] += 1; print('NOT CERTIFIED', s, D, res[4], res[5], flush=True)
                if left[s][0] == 0: print('cell', s, 'finished, not certified:', left[s][1], flush=True)
        list(ex.map(go, tasks))
    print('ALL FINISHED')
