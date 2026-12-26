#!/usr/bin/env python3
"""Shows that no value of the paper needs the bound ex(26,26) <= 71 (girth 10), which is listed among the inputs of several cell
records. In a scratch copy of research/ that bound is replaced by 100, and the stored value of every other cell obtained by deletion
from other bounds (records with a field "by") is replaced by 1000, so the checker must recompute all of them from the remaining
proved bounds; then the independent checker is run on every girth-10 cell of values.csv that it checks (23 cells) and on the ten
auxiliary cells of Table 6 of the paper, which the cells of values.csv read.
The derived entries (26,27) <= 73 and (27,27) <= 75 of the auxiliary table do rest on ex(26,26) <= 71; no value of the paper uses them.
usage: g10_without_26_26.py PROOFS_DIR     (needs networkx and a GNU C++ compiler as g++)
last line: NOT NEEDED: all 33 cells pass"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, glob, importlib.util, json, os, shutil, subprocess, sys, tempfile
assert importlib.util.find_spec('networkx'), 'the girth-10 checker needs networkx'
D = os.path.abspath(sys.argv[1]); W = tempfile.mkdtemp(); shutil.copytree(os.path.join(D, 'research'), os.path.join(W, 'research'))
T = os.path.join(W, 'research', 'campaign', 'g10-theory'); dropped = []
cells = sorted({r['checker'].split()[-1] for r in csv.DictReader(open(os.path.join(D, 'values.csv'))) if r['checker'].startswith('g10-theory/referee_check.py cell ')})
AUX = ('cells/20_20.json', 'cells/20_22.json', 'cells/21_21.json', 'cells/21_31.json', 'cells/23_24.json', 'cells/23_29.json', 'cells/24_28.json', 'cells/25_25.json', 'cells/25_30.json', 'cells/26_30.json')   # the auxiliary cells of Table 6 of the paper
cells += [c for c in AUX if c not in cells]
keep = {os.path.basename(c) for c in cells}
for f in glob.glob(os.path.join(T, 'cells', '*.json')):
    j = json.load(open(f))
    if (j['m'], j['n']) == (26, 26): assert j['ex'] == 71; j['ex'] = 100
    elif 'by' in j and os.path.basename(f) not in keep: j['ex'] = 1000; dropped.append((j['m'], j['n']))
    else: continue
    json.dump(j, open(f, 'w'))
print('ex(26,26) set to 100; stored values of %d derived cells dropped' % len(dropped))
env = dict(os.environ, REFWORK=tempfile.mkdtemp()); env.pop('PYTHONOPTIMIZE', None); bad = []
for c in cells:
    r = subprocess.run([sys.executable, 'referee_check.py', 'cell', c], cwd=T, env=env, capture_output=True, text=True)
    out = r.stdout.strip().splitlines(); last = (out or [''])[-1].strip()
    good = r.returncode == 0 and (last.startswith('OK') or ('by bounds' in last and 'claimed' in last))   # by bounds: checker asserts U <= claimed
    print('%s: %s' % (c, last if good else 'FAIL ' + r.stderr[-300:]))
    if not good: bad.append(c)
shutil.rmtree(W, ignore_errors=True)
assert not bad, 'cells that fail without ex(26,26) <= 71: %s' % bad
print('NOT NEEDED: all %d cells pass' % len(cells))
