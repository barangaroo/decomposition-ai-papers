#!/usr/bin/env python3
"""classU.py K OUT.csv JOBS LIMIT CHUNK LEDGER... : the 4941 cases without degree 2 at the root (PROOF5.md, Lemma D0), shared by five machines: names sorted, index % 5 == K first, then the others' classes,
the known slow ones (last 11 lines of left_26_29.txt) last: numbers 2K, 2K+1 of them.  Skips what is verified in a pushed ledger; fetched again before every chunk."""
import csv, sys
K = int(sys.argv.pop(1)); import passU
from passU import runU, confU, ProcessPoolExecutor, as_completed
if __name__ == '__main__':
    C = {runU.name(c): c for c in confU.cases(26, 8) if 2 not in c[2]}; N = sorted(C); assert len(N) == 4941; slow = sorted([l.strip() for l in open('left_26_29.txt')][-11:]); assert all(s in C for s in slow)
    order = [n for i, n in enumerate(N) if i % 5 == K and n not in slow] + [n for i, n in enumerate(N) if i % 5 != K and n not in slow]; mine = slow[2 * K:2 * K + 2]
    with ProcessPoolExecutor(passU.jobs) as p:
        while True:
            D = passU.others() | {r['case'] for r in csv.DictReader(open(passU.out)) if r['cell'] == passU.cell and r['verdict'] == 's VERIFIED UNSAT'}; T = [n for n in order if n not in D]; a = [n for i, n in enumerate(N) if i % 5 == K and n in T]
            print('# open', len(T), 'mine', len(a), flush=True); last = not T; W = T[:passU.chunk] if T else [n for n in mine if n not in D]
            for f in as_completed([p.submit(runU.go, C[n]) for n in W]): q, r = f.result(); csv.writer(open(passU.out, 'a'), lineterminator='\n').writerow([passU.cell, q] + r); print(q, *r[2:], flush=True)
            if last: break
    print('LIST OVER')
