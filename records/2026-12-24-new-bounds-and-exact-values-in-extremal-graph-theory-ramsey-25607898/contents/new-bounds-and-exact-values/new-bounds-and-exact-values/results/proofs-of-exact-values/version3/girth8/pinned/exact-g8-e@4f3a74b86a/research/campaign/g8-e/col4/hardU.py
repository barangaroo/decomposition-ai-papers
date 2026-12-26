#!/usr/bin/env python3
"""hardU.py SHARE OUT.csv JOBS LIMIT LEDGER... : second pass, whole cases, long limit: the cases of hard_26_29.csv with this share, and the cases that timed out in OUT.csv; skipped if verified in OUT.csv or in a pushed LEDGER."""
import csv, sys
share = sys.argv.pop(1); sys.argv.insert(4, '1'); import passU
from passU import runU, confU, ProcessPoolExecutor, as_completed
if __name__ == '__main__':
    R = [r for r in csv.DictReader(open(passU.out)) if r['cell'] == passU.cell]; D = passU.others() | {r['case'] for r in R if r['verdict'] == 's VERIFIED UNSAT'}
    want = ({r['case'] for r in csv.DictReader(open('hard_26_29.csv')) if r['share'] == share} | {r['case'] for r in R if r['verdict'] == 'TIMEOUT'}) - D; C = [c for c in confU.cases(26, 8) if runU.name(c) in want]; print('# second pass', len(C), flush=True)
    with ProcessPoolExecutor(passU.jobs) as p:
        for f in as_completed([p.submit(runU.go, c) for c in C]): a, r = f.result(); csv.writer(open(passU.out, 'a'), lineterminator='\n').writerow([passU.cell, a] + r); print(a, *r[2:], flush=True)
    print('SECOND PASS OVER')
