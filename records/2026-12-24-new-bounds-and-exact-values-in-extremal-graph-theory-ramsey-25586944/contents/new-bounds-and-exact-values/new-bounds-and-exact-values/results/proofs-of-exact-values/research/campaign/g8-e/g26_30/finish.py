#!/usr/bin/env python3
"""finish.py TH : is the cover complete?  If so prints the implication with all its assumptions."""
import sys, json, glob; sys.argv = [sys.argv[0], sys.argv[1], '1', '1', '1']
import run as R
z, w, P, used = R.cover(); ok = {}; sat = 0
for f in glob.glob(R.H + '/runs*.jsonl'):
    for r in map(json.loads, open(f)):
        sat += r['status'] == 'SAT'
        if r.get('verdict') == 's VERIFIED UNSAT': ok[R.tup(r['profile']), R.tup(r['rows']) if r['rows'] else None] = r
use = dict(used); miss = []; n = 0
for p in P:
    if (p, None) in ok: L = [(p, None)]
    else:
        U = R.newU(); L = [(p, tuple(q)) for q in R.prof.row_splits(*z, U, 'd', p)]; use.update(U.used)
    for x in L:
        if x in ok: n += 1; use.update({(a, b): v for a, b, v in ok[x]['assumes']})
        else: miss.append(x)
print(len(P), 'profiles;', n, 'cases verified;', len(miss), 'missing; SAT', sat)
if not miss and not sat:
    base = R.climb.Bounds(R.led); print('IMPLICATION ex(26,30) <= 95. Unproved assumptions:', [(c, v) for c, v in sorted(use.items()) if base(*c) > v])
