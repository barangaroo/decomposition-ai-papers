#!/usr/bin/env python3
"""passZ.py OUT.csv JOBS LIMIT first|second : zar's part of cell 26,8,92,3,1, with runU.py's own functions (same CNFs, same rows).
first: the 4941 cases without a root of degree 2 (last field; the others are void by g8-e's fact on the size-2 column), sorted, index % 5 == 2, then the other classes from their ends.
repeat: second run of cases verified in exactly one pushed ledger and not in mine; hashes are compared.
second: my own timed-out cases of these.  The 11 cases of slow11.txt are left out everywhere (g8-e replaces them by cases with another root).
Before every chunk the pushed ledgers of the other machines are read; cases verified there or here are skipped.  In 'first' my own timeouts are skipped as well; a killed run (FAIL) is not, it is run again."""
import csv, gzip, io, subprocess, sys
out, jobs, limit, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; cell = '26,8,92,3,1'; sys.argv = ['runU.py', out, str(jobs), limit, cell]
import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
REPO = '/home/user/decomposition.ai'; OK = 's VERIFIED UNSAT'
L = ['claude/exact-g8-e:research/campaign/g8-e/col4/run_U_26_29.csv', 'claude/exact-g8-b:research/campaign/g8-b/assembly/run_U_26_29_b_partial.csv.gz',
     'claude/exact-c4star:research/campaign/c4star/coarse_26_29/run_U_26_29_c4star.csv', 'claude/stoic-pasteur-l7fg7w:research/campaign/coordinator-checks/coarse_26_29/coord_U_26_29.csv']
SEEN = {}
def others():
    D = set(); SEEN.clear()
    for x in L:
        b, p = x.split(':'); subprocess.run(['git', '-C', REPO, 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', '-C', REPO, 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        if p.endswith('.gz') and o: o = gzip.decompress(o)
        for r in csv.DictReader(io.StringIO(o.decode())):
            if r.get('cell') == cell and r.get('verdict') == OK: SEEN.setdefault(r['case'], {})[b] = (r['cnf_sha'], r['proof_sha'])
        n = {r['case'] for r in csv.DictReader(io.StringIO(o.decode())) if r.get('cell') == cell and r.get('verdict') == OK}; print('#', x.split('/')[-1], len(n), flush=True); D |= n
    return D
if __name__ == '__main__':
    C = confU.cases(26, 8); assert len(set(map(runU.name, C))) == 21897; H = list(csv.DictReader(open('hard_26_29.csv'))); hard = {r['case'] for r in H}; assert hard <= set(map(runU.name, C)); by = {runU.name(c): c for c in C}
    mine = lambda: list(csv.DictReader(open(out)))
    N = sorted(n for n in by if '2' not in n.split('|')[-1]); assert len(N) == 4941; slow = open('slow11.txt').read().split('\n')[:11]; assert set(slow) <= set(N) and len(set(slow)) == 11
    if mode == 'first': order = [n for k in (2, 3, 4, 0, 1) for n in N[k::5][::1 if k == 2 else -1] if n not in slow]
    elif mode == 'repeat': order = [n for k in (2, 0, 4, 1, 3) for n in N[k::5] if n not in slow]
    else: order = sorted({r['case'] for r in mine() if r['verdict'] != OK} & set(N) - set(slow))
    chunk = {'first': 40, 'repeat': 60}.get(mode, jobs)
    with ProcessPoolExecutor(jobs) as p:
        tried = set()
        while True:
            R = mine(); D = others() | {r['case'] for r in R if r['verdict'] == OK or mode == 'first' and r['verdict'] == 'TIMEOUT'} | tried; T = [n for n in order if n not in D]
            if mode == 'repeat': T = [n for n in order if n not in tried and len(SEEN.get(n, {})) == 1 and n not in {r['case'] for r in R if r['verdict'] == OK}]
            print('# open', len(T), flush=True)
            if not T: break
            tried |= set(T[:chunk])
            for f in as_completed([p.submit(runU.go, by[n]) for n in T[:chunk]]):
                a, r = f.result(); csv.writer(open(out, 'a'), lineterminator='\n').writerow([cell, a] + r); print(a, *r[2:], flush=True)
                if mode == 'repeat' and (r[3] != OK or tuple(r[:2]) not in SEEN[a].values()): print('DIFFERENT', a, r, SEEN[a], flush=True)
    print('PASS OVER', mode)
