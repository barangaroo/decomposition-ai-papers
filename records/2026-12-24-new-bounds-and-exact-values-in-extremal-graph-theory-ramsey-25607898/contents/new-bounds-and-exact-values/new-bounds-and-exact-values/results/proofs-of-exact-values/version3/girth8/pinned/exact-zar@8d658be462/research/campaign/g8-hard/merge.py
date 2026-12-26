#!/usr/bin/env python3
"""Append another thread's results to this ledger.  Usage: merge.py m n e their_ad.csv their_rcaps.jsonl
Only verified rows of types we do not have yet are taken, in their order.  A root cap record gets a new 'upto' = our ledger length just before its row; that is allowed only if every
earlier row it needs is already in our ledger.  'needs' is worked out here from the certificate (never trusted).  Everything is checked before anything is written.
audit.py re-checks all of it afterwards.  merged_m_n_e.csv records which rows came from outside, so that their refutations can be run again (rerun.py)."""
import csv, fcntl, json, sys
import bounds, caps
from run_rooted import pairs
m, n, e = map(int, sys.argv[1:4]); t = '%d_%d_%d' % (m, n, e); H = bounds.HERE; led = '%s/ad_%s.csv' % (H, t); key = lambda r: (int(r['pair']), r['side'], int(r['D']), r['type'])
P = pairs(m, n, e); rec = {}
for d in map(json.loads, open(sys.argv[5])): rec[(d['pair'], d['side'], d['D'], d['type']), d.get('cnf_sha')] = d
theirs = [r for r in csv.DictReader(open(sys.argv[4])) if r['verdict'] == 's VERIFIED UNSAT']
assert theirs and set(theirs[0]) >= {'pair', 'side', 'D', 'type', 'cnf_sha', 'verdict'}, 'no rows or no header line'
with open(led, 'r+', newline='') as f, open('%s/rcaps_%s.jsonl' % (H, t), 'a') as g:
    fcntl.flock(f, fcntl.LOCK_EX); fcntl.flock(g, fcntl.LOCK_EX); R = csv.DictReader(f); head = R.fieldnames; rows = list(R); have = {key(r) for r in rows if r['verdict'] == 's VERIFIED UNSAT'}; N = len(rows)
    every = have | {key(r) for r in theirs}; A = []; B = []
    for r in theirs:
        k = key(r)
        if k in have: continue
        if 'r' in (r.get('opt') or ''):
            d = rec.get((k, r['cnf_sha'])) or rec.get((k, None))
            if d is None: print('SKIPPED, no cap record', k); continue
            need = caps.check(*P[k[0]], m, n, e, d['caps'], (int(k[1] == 'col'), k[2], k[3]), [(int(q[1] == 'col'), q[2], q[3]) for q in every if q[0] == k[0] and q != k])
            if need is None: print('SKIPPED, wrong cap certificate', k); continue
            need = [(('row', 'col')[s], D, T) for s, D, T in need]; miss = [q for q in need if (k[0], *q) not in have]
            if miss: print('SKIPPED', k, 'needs', miss); continue
            B.append(dict(d, upto=N, needs=[list(q) for q in need], cnf_sha=r['cnf_sha']))
        A.append({x: r.get(x) or '' for x in head}); have.add(k); N += 1
    for d in B: g.write(json.dumps(d, separators=(',', ':')) + '\n')
    g.flush(); f.seek(0, 2); csv.DictWriter(f, head, lineterminator='\n').writerows(A)
with open('%s/merged_%s.csv' % (H, t), 'a', newline='') as o:
    w = csv.DictWriter(o, head, lineterminator='\n')
    if o.tell() == 0: w.writeheader()
    w.writerows(A)
print('added', len(A), 'rows,', len(B), 'cap records')
