#!/usr/bin/env python3
"""secondU.py OUT.csv JOBS LIMIT CHUNK LEDGER... : second runs: cases without degree 2 at the root that are verified in exactly one LEDGER and not in OUT.csv; order: sorted names, index % 5 == 1, 2, 3, 4, 0.
A CNF or proof hash that differs from the first run is reported."""
import csv, gzip, io, subprocess, sys
import passU
from passU import runU, confU, ProcessPoolExecutor, as_completed
def read():
    D = {}
    for x in passU.L:
        b, p = x.split(':'); subprocess.run(['git', 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        for r in csv.DictReader(io.StringIO((gzip.decompress(o) if p.endswith('.gz') and o else o).decode())):
            if r['cell'] == passU.cell and r['verdict'] == 's VERIFIED UNSAT': D.setdefault(r['case'], {})[x] = (r['cnf_sha'], r['proof_sha'])
    return D
if __name__ == '__main__':
    C = {runU.name(c): c for c in confU.cases(26, 8) if 2 not in c[2]}; N = sorted(C); assert len(N) == 4941; order = [n for k in (1, 2, 3, 4, 0) for i, n in enumerate(N) if i % 5 == k]; tried = set()
    with ProcessPoolExecutor(passU.jobs) as p:
        while True:
            D = read(); mine = {r['case'] for r in csv.DictReader(open(passU.out)) if r['cell'] == passU.cell and r['verdict'] == 's VERIFIED UNSAT'} | tried; T = [n for n in order if n not in mine and len(D.get(n, ())) == 1]; print('# one run only, not mine:', len(T), flush=True)
            if not T: break
            for f in as_completed([p.submit(runU.go, C[n]) for n in T[:passU.chunk]]):
                a, r = f.result(); tried.add(a); csv.writer(open(passU.out, 'a'), lineterminator='\n').writerow([passU.cell, a] + r); o = next(iter(D[a].values())); print(a, *r[2:], '' if tuple(r[:2]) == o else 'cnf differs' if r[0] != o[0] else 'proof hash differs', flush=True)
    print('SECOND OVER')
