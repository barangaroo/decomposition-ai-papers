#!/usr/bin/env python3
"""cert.py LINE OUT.jsonl : run beside zar's g8-hard code.  From the SAT-refuted types of pair LINE in ad_26_30_96.csv (zar's encoder only) do exact LP steps until the LP is infeasible,
then append the certificate (steps included, format of adaptive.py) to OUT.  audit.py checks it.  Prints LIVE if the LP stays feasible."""
import sys, csv, json; sys.path.insert(0, '.')
import nbhd_lp as L
from run_rooted import pairs, fmt
line = int(sys.argv[1]); m, n, e = 26, 30, 96; R, C = pairs(m, n, e)[line]; V, K, h, A = L.model(R, C, m, n, e); A = A.tocsc(); zero = set(); steps = []
nm = {(('row', 'col')[v[0]], v[1], fmt(v[2])): i for i, v in enumerate(V) if v[0] != 'slack'}; pack = lambda y: [[list(k), int(v)] for k, v in zip(K, y) if v]
for r in csv.DictReader(open('ad_26_30_96.csv')):
    if int(r['pair']) == line and r['verdict'] == 's VERIFIED UNSAT': zero.add(nm[r['side'], int(r['D']), r['type']])
s = len(zero); order = sorted(nm.items(), key=lambda q: (q[0][0] != 'row', -q[0][1])); y = L.farkas(V, K, h, A, zero); ch = True      # rare classes first
while y is None and ch:
    ch = False
    for q, i in order:
        if i in zero: continue
        z = L.farkas(V, K, h - A[:, [i]].toarray().ravel(), A, zero)
        if z is not None: steps.append([*q, pack(z)]); zero.add(i); ch = True
    y = L.farkas(V, K, h, A, zero)
if y is None: print('pair', line, 'LIVE', len(nm) - len(zero), 'SAT types', s, 'steps', len(steps)); sys.exit(1)
open(sys.argv[2], 'a').write(json.dumps(dict(pair=line, R=list(R), C=list(C), steps=steps, y=pack(y)), separators=(',', ':')) + '\n'); print('pair', line, 'CERTIFICATE', 'SAT types', s, 'LP steps', len(steps))
