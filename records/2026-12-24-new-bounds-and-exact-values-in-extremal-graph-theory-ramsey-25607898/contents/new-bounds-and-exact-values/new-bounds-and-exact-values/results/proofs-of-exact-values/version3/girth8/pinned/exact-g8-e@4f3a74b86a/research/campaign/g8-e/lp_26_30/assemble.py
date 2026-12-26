#!/usr/bin/env python3
"""assemble.py AUDITDIR [jobs] : the whole of ex(26,30) <= 95, given the bounds in assumes_26_30.csv.
AUDITDIR = zar's g8-hard folder (88d2be5) with the files of this folder copied in (pairfar unzipped).  Runs its audit.py; the degree pairs it reports as missing must be exactly the three below,
each of which must have a complete table for the arrangement split (../col4/runC.py --check, every CNF regenerated)."""
import ast, filecmp, gzip, os, subprocess, sys
D = os.path.abspath(sys.argv[1]); J = sys.argv[2] if len(sys.argv) > 2 else '2'; H = os.path.dirname(os.path.abspath(__file__)); C = H + '/../col4'
PAIRS = {'5x2,4x14,3x10@6': 'run_26_30_C2.csv', '5x1,4x16,3x9@6': 'run_26_30_C.csv', '4x18,3x8@6': 'run_26_30_C.csv'}
for f in ('farkas_26_30_96.jsonl', 'ad_26_30_96.csv', 'pairs_26_30_96.txt', 'assumes_26_30.csv'): assert filecmp.cmp(D + '/' + f, H + '/' + f, False), f
assert open(D + '/pairfar_26_30_96.jsonl', 'rb').read() == gzip.open(H + '/pairfar_26_30_96.jsonl.gz').read()
def seq(s):
    r, y = s.split('@'); y = int(y); return tuple(sorted(int(a.split('x')[0]) for a in r.split(',') for _ in range(int(a.split('x')[1])))), (3,) * (30 - y) + (4,) * y
want = {seq(s) for s in PAIRS}; assert all(len(r) == 26 and len(c) == 30 and sum(r) == sum(c) == 96 for r, c in want)
o = subprocess.run([sys.executable, 'audit.py', '26', '30', '96', J], cwd=D, capture_output=True, text=True).stdout; print(o)
line = next(l for l in o.splitlines() if l.startswith('(26,30) e=96')); prob = [ast.literal_eval(l.split('PROBLEM', 1)[1].strip()) for l in o.splitlines() if 'PROBLEM' in l]
ok = ', 0 bad,' in line and '%d missing' % len(want) in line and {(tuple(p[0]), tuple(p[1])) for p in prob} == want; print('missing pairs are exactly the three split pairs, no bad certificate:', ok)
for s, f in PAIRS.items():
    r = subprocess.run([sys.executable, 'runC.py', f, '--check', s], cwd=C, capture_output=True, text=True, env=dict(os.environ, JOBS=J)); print(r.stdout.strip(), r.stderr[-300:]); ok &= r.returncode == 0
print('ASSEMBLY PASS (conditional on assumes_26_30.csv)' if ok else 'ASSEMBLY FAIL'); sys.exit(not ok)
