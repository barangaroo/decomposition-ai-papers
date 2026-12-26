#!/usr/bin/env python3
"""Whole-cell check of (29,29) at 101 edges.  Usage, from this folder: AUD=<lp-referee folder of claude/exact-audit 89c5fd8f, inside a checkout that has research/f42-work/bin> python3 check.py
1. ../audit.py with bounds/minimal_29_29.csv: 18225 degree pairs, 18217 LP certificates, 0 bad; the uncovered pairs are read from its PROBLEM lines.
2. They must be exactly the 8 pairs of gaps_29_29_101.json.
3. Pairs 0, 1, 3 (g10-c) and 4 (g10-a, g10a/pair4) are replayed by ../livegen.py check; pair 7 by g10-a's final7.py check (g10a/pair7).
4. Pairs 2, 5, 6 are the transposes of 0, 1, 4: m = n and the table U of the bounds is symmetric, so the transpose of a graph of one is a graph of the other.
All CNF hashes are regenerated from the proof states; the verdicts `s VERIFIED UNSAT` are read from the ledgers."""
import ast, glob, json, os, shutil, subprocess, sys, tempfile, gzip
H = os.path.dirname(os.path.abspath(__file__)); AUD = os.path.abspath(os.environ['AUD']); B = H + '/bounds'; PY = sys.executable
o = subprocess.run([PY, 'audit.py', '29', '29', '101', '3'], cwd=H + '/..', env=dict(os.environ, G8BOUNDS=B + '/minimal_29_29.csv'), stdout=subprocess.PIPE, text=True).stdout
line = next(l for l in o.splitlines() if l.startswith('(29,29) e=101')); print(line); assert '18225 degree pairs, 8 missing, 18217 certificates checked, 0 bad' in line
# audit.py prints at most 5 uncovered pairs; with 0 bad certificates the uncovered pairs are all pairs minus those with a certificate, computed here with audit.py's own functions
gap = list((ast.literal_eval(subprocess.run([PY, '-c', "import sys, json, gzip; sys.argv = ['audit.py', '29', '29', '101']; import audit as A; P = {(tuple(r), tuple(c)) for r, c in A.all_pairs(29, 29, 101)}; "
    "C = {(tuple(z[0]), tuple(z[1])) for z in map(json.loads, gzip.open('pairfar_29_29_101.jsonl.gz', 'rt'))}; "
    "print(repr(sorted([list(map(list, q)) for q in P - C])))"], cwd=H + '/..', env=dict(os.environ, G8BOUNDS=B + '/minimal_29_29.csv'), stdout=subprocess.PIPE, text=True, check=True).stdout.strip().splitlines()[-1])))
gap = {tuple(map(tuple, q)) for q in gap}
P = [tuple(map(tuple, p)) for p in json.load(open(H + '/gaps_29_29_101.json'))]; assert gap == set(P) and len(P) == 8; print('uncovered pairs = the 8 of gaps_29_29_101.json')
for a, b in ((2, 0), (5, 1), (6, 4)): assert P[a] == (P[b][1], P[b][0]), (a, b)
print('pairs 2, 5, 6 are the transposes of 0, 1, 4')
def run(cmd, cwd):
    r = subprocess.run([PY, *cmd], cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); last = r.stdout.strip().splitlines()[-1]; print(last); assert r.returncode == 0 and last.endswith('PASS'), r.stdout[-2000:]
with tempfile.TemporaryDirectory() as d:
    shutil.copy(H + '/gaps_29_29_101.json', AUD)                  # livegen.py reads the pair list from AUD
    for k in (0, 1, 3):
        open(f'{d}/live_29_29_101_{k}.json', 'wb').write(gzip.open(f'{H}/live_29_29_101_{k}.json.gz').read()); shutil.copy(f'{H}/live_29_29_101_{k}.csv', d)
        run([H + '/../livegen.py', AUD, B, '29', '29', '101', str(k), 'check'], d)
    for f in glob.glob(H + '/g10a/pair4/*'): shutil.copy(f, d)
    run([H + '/../livegen.py', AUD, B, '29', '29', '101', '4', 'check'], d)
run(['final7.py', AUD, 'b', '29', '29', '101', '7', 'check'], H + '/g10a/pair7')
print('(29,29) at 101 edges: all 18225 degree pairs refuted, given bounds/minimal_29_29.csv')
