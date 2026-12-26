#!/usr/bin/env python3
"""shareU.py LIST K N LO HI OUT.csv JOBS LIMIT LEDGER... : second runs of the cases of a list "index<TAB>case<TAB>ledger" with LO <= index <= HI and index % N == K; skipped if verified in OUT.csv.
Compares CNF and proof hash with the first run in the LEDGERs."""
import csv, sys
F, K, N, LO, HI = sys.argv[1], *map(int, sys.argv[2:6]); sys.argv = [sys.argv[0]] + sys.argv[6:9] + ['1'] + sys.argv[9:]
import passU, secondU
from passU import runU, confU, ProcessPoolExecutor, as_completed
if __name__ == '__main__':
    W = [l.rstrip('\n').split('\t') for l in open(F) if not l.startswith('#')]; W = [w[1] for w in W if LO <= int(w[0]) <= HI and int(w[0]) % N == K]; C = {runU.name(c): c for c in confU.cases(26, 8)}; assert all(w in C for w in W) and len(set(W)) == len(W)
    done = {r['case'] for r in csv.DictReader(open(passU.out)) if r['cell'] == passU.cell and r['verdict'] == 's VERIFIED UNSAT'}; D = secondU.read(); T = [w for w in W if w not in done]; print('# share', len(W), 'to run', len(T), flush=True)
    with ProcessPoolExecutor(passU.jobs) as p:
        for f in as_completed([p.submit(runU.go, C[w]) for w in T]):
            a, r = f.result(); csv.writer(open(passU.out, 'a'), lineterminator='\n').writerow([passU.cell, a] + r); o = list(D.get(a, {}).values()); print(a, *r[2:], 'no first run' if not o else '' if tuple(r[:2]) in o else 'cnf differs' if r[0] not in [x[0] for x in o] else 'proof hash differs', flush=True)
    print('SHARE OVER')
