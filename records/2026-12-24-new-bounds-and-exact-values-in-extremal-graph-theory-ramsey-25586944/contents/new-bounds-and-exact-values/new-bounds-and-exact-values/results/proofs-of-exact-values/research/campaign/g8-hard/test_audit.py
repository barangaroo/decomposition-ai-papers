#!/usr/bin/env python3
"""Permanent negative tests for audit.verify_rows on a real root-cap record.  Usage: test_audit.py m n e"""
import csv, json, sys
import bounds, audit as U, caps, nbhd_lp as L
from run_rooted import pairs, fmt
m, n, e = map(int, sys.argv[1:4]); t = '%d_%d_%d' % (m, n, e); P = pairs(m, n, e); led = {}
for i, r in enumerate(csv.DictReader(open('%s/ad_%s.csv' % (bounds.HERE, t)))):
    if r['verdict'] == 's VERIFIED UNSAT': led.setdefault(int(r['pair']), {}).setdefault((r['side'], int(r['D']), r['type']), (r['cnf_sha'], r.get('opt') or '', i))
res = []; T = lambda x: tuple(x)
def pick():
    for d in map(json.loads, open('%s/rcaps_%s.jsonl' % (bounds.HERE, t))):
        q = (d['side'], d['D'], d['type']); D = led[d['pair']]
        if q not in D or D[q][1] != 'br': continue
        R, C = P[d['pair']]; bf = [(int(p[0] == 'col'), p[1], p[2]) for p, z in D.items() if z[2] < d['upto']]
        need = caps.check(R, C, m, n, e, d['caps'], (int(q[0] == 'col'), q[1], q[2]), bf)
        if need: return R, C, D, q, [(('row', 'col')[p[0]], p[1], p[2]) for p in need], d
    raise SystemExit('no root-cap record that needs an earlier row')
R, C, dead, q, need, rec = pick(); V, *_ = L.model(R, C, m, n, e); types = {(('row', 'col')[v[0]], v[1], fmt(v[2])): v for v in V if v[0] != 'slack'}
go = lambda D, tp=types: U.verify_rows(m, n, e, T(R), T(C), tp, D, {q})
err, seen = go(dead); print('honest ledger:', err, '| rows followed:', len(seen), '| direct needs:', len(need)); ok = err is None and set(need) <= seen
def expect(name, D):
    global ok; x = go(D)[0]; print('%-45s -> %s' % (name, x)); ok &= x is not None
f = need[0]
expect('needed row has made-up hash 000..., option b', {**dead, f: ('0' * 64, 'b', dead[f][2])})
expect('needed row has made-up hash, own option', {**dead, f: ('0' * 64,) + dead[f][1:]})
expect('needed row missing', {k: v for k, v in dead.items() if k != f})
expect('needed row placed after the row that needs it', {**dead, f: dead[f][:2] + (dead[q][2] + 1,)})
expect('row itself placed before its cap record', {**dead, q: dead[q][:2] + (rec['upto'] - 1,)})
expect('row with an unknown option', {**dead, q: (dead[q][0], 'brq', dead[q][2])})
print('NEGATIVE TESTS PASS' if ok else 'NEGATIVE TESTS FAIL'); sys.exit(not ok)
