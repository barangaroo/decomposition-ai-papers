#!/usr/bin/env python3
"""Whole-cell check of (28,29) at 99 edges.  Usage: AUD=<lp-referee folder of claude/exact-audit 429df03> python3 check.py
1. ../audit.py with the bounds of bounds/minimal_28_29.csv: every degree pair is listed; the pairs without LP certificate are read from its PROBLEM lines, and no other problem is allowed.
2. These pairs must be exactly pairs 1 and 2 of the audit's gaps_28_29_99.json.
3. Pair 1 is replayed by the audit's maxtwo.py, pair 2 by g8-c's ../maxlive.py (steps S, P, Q; proof in g8-c's MAXLIVE.md); both must end with PASS.
The SAT verdicts are read from the ledgers; all CNF hashes are regenerated."""
import ast, glob, gzip, json, os, shutil, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); AUD = os.path.abspath(os.environ['AUD']); B = H + '/bounds'
o = subprocess.run([sys.executable, 'audit.py', '28', '29', '99', '3'], cwd=H + '/..', env=dict(os.environ, G8BOUNDS=B + '/minimal_28_29.csv'), stdout=subprocess.PIPE, text=True).stdout
line = next(l for l in o.splitlines() if l.startswith('(28,29) e=99')); print(line); assert ', 2 missing, 13550 certificates checked, 0 bad' in line and '13552 degree pairs' in line
gap = {tuple(map(tuple, ast.literal_eval(l.split('PROBLEM', 1)[1].strip()))) for l in o.splitlines() if 'PROBLEM' in l}
with tempfile.TemporaryDirectory(dir=AUD + '/..') as d:          # next to lp-referee, because its programs import from the parent folder
    for f in glob.glob(AUD + '/*.py') + [AUD + '/gaps_28_29_99.json', H + '/../maxlive.py'] + glob.glob(H + '/*.csv'): shutil.copy(f, d)
    for f in glob.glob(H + '/max*.json.gz'): open(d + '/' + os.path.basename(f)[:-3], 'wb').write(gzip.open(f).read())
    P = json.load(open(d + '/gaps_28_29_99.json')); assert gap == {(tuple(P[k][0]), tuple(P[k][1])) for k in (1, 2)}; print('uncovered pairs are exactly pairs 1 and 2')
    for c in (['maxtwo.py', B, '28', '29', '99', '1', 'check'], ['maxlive.py', d, B, '28', '29', '99', '2', 'check']):
        r = subprocess.run([sys.executable, *c], cwd=d, stdout=subprocess.PIPE, text=True); print(r.stdout.strip().splitlines()[-1]); assert r.returncode == 0 and r.stdout.strip().endswith('PASS')
print('(28,29) at 99 edges: all 13552 degree pairs refuted, given bounds/minimal_28_29.csv')
