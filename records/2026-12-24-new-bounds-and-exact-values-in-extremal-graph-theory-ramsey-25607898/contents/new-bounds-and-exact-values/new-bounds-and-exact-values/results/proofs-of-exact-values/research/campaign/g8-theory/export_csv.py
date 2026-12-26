#!/usr/bin/env python3
"""export_csv.py : implications.jsonl -> certified.csv (one line per fired implication and per target cell that follows by deletion), deps.csv.
cnf_sha / proof_sha are the sha256 of the newline-joined list of the individual hashes, in stored order; the individual hashes, sizes
and verdicts are in implications.jsonl.  Only lines whose assumptions are all proved are exported."""
import csv, hashlib, json, sys
import climb
from implied import TABLE
from discharge import TARGETS
imp = [json.loads(l) for l in open('implications.jsonl')]; U = climb.Bounds(); done = set(); order = []
while True:
    new = [i for i, r in enumerate(imp) if i not in done and all(p.get('verdict') == 's VERIFIED UNSAT' for p in r['profiles']) and all(U(a, b) <= v for a, b, v in r['assumes'])]
    if not new: break
    for i in new: done.add(i); order.append(i); U.add(imp[i]['m'], imp[i]['n'], imp[i]['ub'])
h = lambda L: hashlib.sha256('\n'.join(L).encode()).hexdigest() if L else ''
C = csv.writer(open('certified.csv', 'w', newline='')); D = csv.writer(open('deps.csv', 'w', newline=''))
C.writerow('family m n ex cnf_sha proof_sha proof_bytes verdict seconds encode_args'.split()); D.writerow(['m', 'n', 'bound', 'method', 'assumes'])
seen = set()
for i in order:
    r = imp[i]; P = r['profiles']; m, n, ub = r['m'], r['n'], r['ub']
    D.writerow([m, n, ub, 'profile cover (%d CNFs)' % len(P) if P else 'counting only', ' '.join('(%d,%d)<=%d' % tuple(x) for x in r['assumes'])])
    if ub == TABLE.get((m, n)):
        seen.add((m, n)); C.writerow(['g8', m, n, ub, h([p['cnf_sha'] for p in P]), h([p['proof_sha'] for p in P]), sum(p['proof_bytes'] for p in P),
            's VERIFIED UNSAT x%d' % len(P) if P else 'COUNTING (written proof)', round(sum(p['seconds'] for p in P), 1), 'side=%s mode=%s a=%d b=%d' % (r['side'], r['mode'], r['amin'], r['bmin'])])
for m, n in sorted(TABLE, key=sum):
    if (m, n) not in seen and U(m, n) == TABLE[m, n]: C.writerow(['g8', m, n, TABLE[m, n], '', '', 0, 'DELETION', 0, '']); D.writerow([m, n, TABLE[m, n], 'deletion / star bound', '(%d,%d)<=%d (%d,%d)<=%d' % (m - 1, n, U(m - 1, n), m, n - 1, U(m, n - 1))])
print('exact cells', sum(U(*c) == TABLE[c] for c in TABLE), 'targets', [c for c in (tuple(map(int, x.split(','))) for x in TARGETS.split()) if U(*c) == TABLE[c]])
