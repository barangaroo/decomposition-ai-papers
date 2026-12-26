"""Regenerate the CNF of every verified cube with the U table given by the ledgers and compare sha256; optionally re-solve every k-th one.
usage: hashes.py m n ex TMPDIR K ledger.csv...   (K=0: no re-solve)"""
import csv, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import bounds
from cell import cnf, getU, HERE
from pipe import solve_check
m, n, ex = map(int, sys.argv[1:4]); f = sys.argv[4]+'/ref_%d_%d.cnf' % (m, n); K = int(sys.argv[5]); T = bounds.table(sys.argv[6:]); U = getU(T); E = ex+1
assert T.get((m, n), (999,))[0] >= E, 'circular'
ok = bad = re = 0
for i, r in enumerate(csv.DictReader(open(HERE+'/cubes_%d_%d.csv' % (m, n)))):
    if r['verdict'] != 's VERIFIED UNSAT': print('unverified row', r['cube']); continue
    h = cnf(r['cube'], m, n, E, U, r['opts'], f)
    if h == r['cnf_sha']: ok += 1
    else: bad += 1; print('HASH DIFFERS', r['cube'])
    if K and i % K == 0:
        so = [()] + ([('--unsat',)] if r['opts'] == 'nolow' else []); st = [solve_check(f, 240, s) for s in so]
        re += 1; print('re-solve', i, [x[0] for x in st], 'proof hash equal', any(x[1] == r['proof_sha'] for x in st), flush=True)
os.remove(f); print('cubes', ok+bad, 'hash equal', ok, 'different', bad, 're-solved', re)
