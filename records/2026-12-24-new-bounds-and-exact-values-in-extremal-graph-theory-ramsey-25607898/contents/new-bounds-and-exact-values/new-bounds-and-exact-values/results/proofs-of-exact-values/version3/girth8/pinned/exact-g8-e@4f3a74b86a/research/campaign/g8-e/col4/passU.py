#!/usr/bin/env python3
"""passU.py OUT.csv JOBS LIMIT CHUNK LEDGER... : first pass over cell 26,8,92,3,1 shared between machines, with runU.py's own functions (same CNFs, same rows).
Order: C[0::2] upwards, then C[1::2] downwards; the cases of hard_26_29.csv are left out (second pass).  Skipped: cases verified or timed out in OUT.csv, and verified ones in the LEDGERs (branch:path, fetched before every chunk; .gz allowed)."""
import csv, gzip, io, subprocess, sys
out, jobs, limit, chunk = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]); L = sys.argv[5:]; cell = '26,8,92,3,1'; sys.argv = ['runU.py', out, str(jobs), limit, cell]
import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
def others():
    D = set()
    for x in L:
        b, p = x.split(':'); subprocess.run(['git', 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        if p.endswith('.gz') and o: o = gzip.decompress(o)
        n = {r['case'] for r in csv.DictReader(io.StringIO(o.decode())) if r['cell'] == cell and r['verdict'] == 's VERIFIED UNSAT'}; print('#', x, len(n), flush=True); D |= n
    return D
if __name__ == '__main__':
    C = confU.cases(26, 8); hard = {r['case'] for r in csv.DictReader(open('hard_26_29.csv'))}; order = [c for c in C[0::2] + C[1::2][::-1] if runU.name(c) not in hard]; assert len(set(map(runU.name, C))) == 21897
    with ProcessPoolExecutor(jobs) as p:
        while True:
            D = others() | {r['case'] for r in csv.DictReader(open(out)) if r['cell'] == cell}; T = [c for c in order if runU.name(c) not in D]; print('# open', len(T), flush=True)
            if not T: break
            for f in as_completed([p.submit(runU.go, c) for c in T[:chunk]]): a, r = f.result(); csv.writer(open(out, 'a'), lineterminator='\n').writerow([cell, a] + r); print(a, *r[2:], flush=True)
    print('PASS OVER')
