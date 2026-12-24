#!/usr/bin/env python3
"""Like run_plan.py, but splits each cell into the (column degrees, row degrees) pairs of pairs.py that survive the filters
F1-F3 and refutes each with encode_loc.py --rows.  Usage: run_pairs.py "a,b ..." [--jobs 4] [--timeout 900]
Ledger: conditional/pairs_ROWS_COLS_E.csv, key D|R.  A cell with no surviving pair is proved by the filters alone.
A pair not refuted within --first seconds is split by ball type (ball.py); one line per ball goes to conditional/balls_ROWS_COLS_E.csv with key
D|R|ROOT|IDX|NUMBER_OF_TYPES.  Such a pair is certified when every IDX from 0 to NUMBER-1 of one ROOT is verified."""
import argparse, csv, os, re, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
from run_types import name, run, HERE
from run_plan import load, job, C
from pairs import pairs
import ball
from encode_type import parse
HEAD = 'type,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n'
def verified(path): return {x['type'] for x in csv.DictReader(open(path)) if x['verdict'] == 's VERIFIED UNSAT'} if os.path.exists(path) else set()
def balls_done(path):   # set of 'D|R' certified by a complete set of balls
    S = {}
    for k in verified(path): D, R, root, i, N = k.split('|'); S.setdefault((D, R, root, int(N)), set()).add(int(i))
    return {k[0] + '|' + k[1] for k, v in S.items() if v == set(range(k[3]))}
if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('cells'); ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=int, default=900)
    ap.add_argument('--first', type=int, default=60); ap.add_argument('--root', help='force this ball root and skip the direct attempt')
    a = ap.parse_args(); U, P = load(); lock = threading.Lock(); tasks = []; left = {}
    for s in a.cells.split():
        m, n, e, cm, rm, _, _ = job(*map(int, s.split(',')), U, P); path = C + '/pairs_%d_%d_%d.csv' % (m, n, e); bp = path.replace('/pairs_', '/balls_')
        if not os.path.exists(path): open(path, 'w').write(HEAD)
        done = verified(path) | balls_done(bp)
        L = [(name(D), name(R)) for D, R in pairs(m, n, e, cm, rm, U)]; todo = [x for x in L if '%s|%s' % x not in done]; left[s] = [len(todo), 0]
        print('cell', s, 'pairs', len(L), 'to run', len(todo), flush=True); tasks += [(s, m, n, D, R, path, bp) for D, R in todo]
    def pick(t):      # root chosen by timing samples (sample_roots.py); any root is sound
        if a.root: return a.root
        o = subprocess.run([sys.executable, os.path.join(HERE, 'sample_roots.py'), str(t[1]), str(t[2]), t[3], t[4], tmp], capture_output=True, text=True).stdout
        x = o.strip().splitlines()[-1] if o.strip() else ''
        return re.search(r"'([rc]\d+d\d)', \d+\)$", x).group(1) if x.startswith('BEST') and not x.endswith('None') else ball.choose(parse(t[3]), parse(t[4]))[1]
    def save(path, key, res):
        with lock:
            if not os.path.exists(path): open(path, 'w').write(HEAD)
            csv.writer(open(path, 'a'), lineterminator='\n').writerow([key] + res[1:])
    def finish(s, good):
        with lock:
            left[s][0] -= 1; left[s][1] += not good
            if left[s][0] == 0: print('cell', s, 'finished, not certified:', left[s][1], flush=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp:
        hard = []
        def go(t):
            s, m, n, D, R, path, bp = t
            if a.root: hard.append(t); return
            res = run(m, n, D, tmp, a.first, 0, R)
            if res[4] == 's VERIFIED UNSAT': save(path, D + '|' + R, res); finish(s, True)
            else: hard.append(t)
        with ThreadPoolExecutor(a.jobs) as ex: list(ex.map(go, tasks))
        print('direct phase over,', len(hard), 'pairs to split', flush=True); B = []; rem = {}; bad = set()
        with ThreadPoolExecutor(a.jobs) as ex: roots = list(ex.map(pick, hard))
        for t, root in zip(hard, roots):
            s, m, n, D, R, path, bp = t; N = len(ball.types(parse(D), parse(R), root)[0]); old = verified(bp)
            keys = [(i, '%s|%s|%s|%d|%d' % (D, R, root, i, N)) for i in range(N)]; new = [(t, root, i, k) for i, k in keys if k not in old]; rem[t] = len(new); B += new
            print('split', s, D, R, root, N, 'balls,', len(new), 'to run', flush=True)
        def gb(x):
            t, root, i, k = x; s, m, n, D, R, path, bp = t; res = run(m, n, D, tmp, a.timeout, 0, R, (root, i)); save(bp, k, res)
            with lock:
                rem[t] -= 1
                if res[4] != 's VERIFIED UNSAT': bad.add(t); print('NOT CERTIFIED', s, k, res[4], res[5], flush=True)
                last = rem[t] == 0
            if last: finish(s, t not in bad)
        with ThreadPoolExecutor(a.jobs) as ex: list(ex.map(gb, B))
    print('ALL FINISHED')
