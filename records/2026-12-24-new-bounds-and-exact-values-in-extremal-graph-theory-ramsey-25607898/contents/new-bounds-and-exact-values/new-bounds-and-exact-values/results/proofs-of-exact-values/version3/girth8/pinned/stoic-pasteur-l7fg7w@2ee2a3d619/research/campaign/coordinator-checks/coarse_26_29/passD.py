#!/usr/bin/env python3
"""passD.py OUT.csv JOBS LIMIT first|second : coordinator's part of cell 26,8,92,3,1, with runU.py's own functions (same CNFs, same rows).
Only the 4941 cases without a 2 in the root degrees (order of work: by g8-e's live types the others are void; not a proof here).
first: names sorted, those with index % 5 == 4, then 0, 3, 2, 1, without the 11 known slow ones.  second: slow ones 8, 9, 10, then my own other timeouts.
Before every chunk the pushed ledgers of the other machines are read; cases verified there or here are skipped.  In 'first' my own timeouts are skipped as well."""
import csv, gzip, io, subprocess, sys
out, jobs, limit, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; cell = '26,8,92,3,1'; sys.argv = ['runU.py', out, str(jobs), limit, cell]
import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
REPO = '/home/user/decomposition.ai'; OK = 's VERIFIED UNSAT'; P = 'research/campaign/'
L = ['claude/exact-g8-e:' + P + 'g8-e/col4/run_U_26_29.csv', 'claude/exact-zar:' + P + 'g8-hard/coarse_26_29/run_U_26_29_zar.csv', 'claude/exact-g8-b:' + P + 'g8-b/assembly/run_U_26_29_b_partial.csv.gz', 'claude/exact-c4star:' + P + 'c4star/coarse_26_29/run_U_26_29_c4star.csv']
def others():
    D = set()
    for x in L:
        b, p = x.split(':'); subprocess.run(['git', '-C', REPO, 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', '-C', REPO, 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        if p.endswith('.gz') and o: o = gzip.decompress(o)
        n = {r['case'] for r in csv.DictReader(io.StringIO(o.decode())) if r.get('cell') == cell and r.get('verdict') == OK}; print('#', x.split('/')[-1], len(n), flush=True); D |= n
    return D
if __name__ == '__main__':
    C = confU.cases(26, 8); by = {runU.name(c): c for c in C}; assert len(by) == len(C) == 21897; H = list(csv.DictReader(open('hard_26_29.csv'))); hard = {r['case'] for r in H}; assert hard <= set(by)
    mine = lambda: list(csv.DictReader(open(out)))
    A = sorted(n for n in by if '2' not in n.split('|')[-1]); assert len(A) == 4941; SLOW = open('slow11.txt').read().split('\n')[:11]; assert set(SLOW) <= set(A) and len(set(SLOW)) == 11
    if mode == 'first': order = [n for k in (4, 0, 3, 2, 1) for n in A[k::5] if n not in SLOW]
    else: order = SLOW[8:] + sorted({r['case'] for r in mine() if r['verdict'] != OK and r['case'] in A} - set(SLOW))
    chunk = 24 if mode == 'first' else jobs; tried = set()
    with ProcessPoolExecutor(jobs) as p:
        while True:
            R = mine(); D = others() | {r['case'] for r in R if r['verdict'] == OK or mode == 'first'} | tried; T = [n for n in order if n not in D]; print('# open', len(T), flush=True)
            if not T: break
            tried |= set(T[:chunk])
            for f in as_completed([p.submit(runU.go, by[n]) for n in T[:chunk]]):
                a, r = f.result(); g = open(out, 'a'); csv.writer(g, lineterminator='\n').writerow([cell, a] + r); g.close()
                if r[3] != OK: print('NOT VERIFIED', a, *r[2:], flush=True)
    print('PASS OVER', mode, flush=True)
