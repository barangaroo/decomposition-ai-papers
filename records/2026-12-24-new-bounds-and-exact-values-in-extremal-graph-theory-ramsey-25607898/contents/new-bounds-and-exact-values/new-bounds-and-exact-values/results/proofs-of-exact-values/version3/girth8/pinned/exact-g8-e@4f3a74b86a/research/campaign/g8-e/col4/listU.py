#!/usr/bin/env python3
"""listU.py OUT.csv JOBS LIMIT FILE : the cases named in FILE (cell 26,8,92,3,1), in that order, with runU.py's own functions; verified ones in OUT.csv are skipped."""
import csv, sys
F = sys.argv.pop(4); sys.argv.append('26,8,92,3,1'); import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
if __name__ == '__main__':
    out, cell = sys.argv[1], '26,8,92,3,1'; ok = {r['case'] for r in csv.DictReader(open(out)) if r['cell'] == cell and r['verdict'] == 's VERIFIED UNSAT'}; C = {runU.name(c): c for c in confU.cases(26, 8)}; W = [w for w in map(str.strip, open(F)) if w and w not in ok]; print('# to run', len(W), flush=True)
    with ProcessPoolExecutor(int(sys.argv[2])) as p:
        for f in as_completed([p.submit(runU.go, C[w]) for w in W]): a, r = f.result(); csv.writer(open(out, 'a'), lineterminator='\n').writerow([cell, a] + r); print(a, *r[2:], flush=True)
    print('LIST OVER')
