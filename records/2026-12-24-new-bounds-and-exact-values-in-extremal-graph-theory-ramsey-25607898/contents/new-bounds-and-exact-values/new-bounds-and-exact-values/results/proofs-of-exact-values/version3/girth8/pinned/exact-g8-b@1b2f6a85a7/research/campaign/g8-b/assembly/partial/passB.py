#!/usr/bin/env python3
"""passB.py OUT.csv JOBS LIMIT first|second : g8-b's part of cell 26,8,92,3,1, with runU.py's own functions (same CNFs, same rows).
first: my half C[1::2] from the front, then C[0::2] from the back, without the cases of hard_26_29.csv.  second: share 1 of hard_26_29.csv, then my own timed-out cases.
Before every chunk the pushed ledgers of the other machines are read; cases verified there or here are skipped.  In 'first' my own timeouts are skipped as well."""
import csv, gzip, io, subprocess, sys
out, jobs, limit, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; cell = '26,8,92,3,1'; sys.argv = ['runU.py', out, str(jobs), limit, cell]
import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
REPO = '/home/user/decomposition.ai'; OK = 's VERIFIED UNSAT'
L = ['claude/exact-g8-e:research/campaign/g8-e/col4/run_U_26_29.csv', 'claude/exact-zar:research/campaign/g8-hard/coarse_26_29/run_U_26_29_zar.csv',
     'claude/stoic-pasteur-l7fg7w:research/campaign/coordinator-checks/coarse_26_29/coord_U_26_29.csv',
     'claude/exact-c4star:research/campaign/c4star/coarse_26_29/run_U_26_29_c4star.csv']
def others(one=False):
    """cases verified in a pushed ledger of another machine; one=True: in exactly one of them"""
    D = set(); twice = set()
    for x in L:
        b, p = x.split(':'); subprocess.run(['git', '-C', REPO, 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', '-C', REPO, 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        if p.endswith('.gz') and o: o = gzip.decompress(o)
        n = {r['case'] for r in csv.DictReader(io.StringIO(o.decode())) if r.get('cell') == cell and r.get('verdict') == OK}; print('#', x.split('/')[-1], len(n), flush=True); twice |= D & n; D |= n
    return D - twice if one else D
if __name__ == '__main__':
    C = confU.cases(26, 8); assert len(set(map(runU.name, C))) == 21897; H = list(csv.DictReader(open('hard_26_29.csv'))); hard = {r['case'] for r in H}; assert hard <= set(map(runU.name, C)); by = {runU.name(c): c for c in C}
    mine = lambda: list(csv.DictReader(open(out)))
    if mode == 'first': order = [n for n in map(runU.name, C[1::2] + C[0::2][::-1]) if n not in hard]
    else: order = [r['case'] for r in H if r['share'] == '1']; order += sorted({r['case'] for r in mine() if r['verdict'] != OK} - hard)
    if mode.startswith('left'):      # only cases without a root point of H-degree 2 (PROOF5, Lemma D0); five machines: sorted names, index % 5 == 1 is mine, then the other classes from the back
        need = sorted(runU.name(c) for c in C if 2 not in c[2]); assert len(need) == 4941; slow = ['01 02 13 24 35 46 57 67 | 0 | 3333', '01 23 24 35 46 57 67 | 2 | 3333']; assert set(slow) <= set(need)
        me = [n for i, n in enumerate(need) if i % 5 == 1]; order = me + [n for n in need[::-1] if n not in set(me)]
        order = [n for n in order if n not in slow] if mode == 'left300' else slow
    if mode == 'second':             # second run on this machine of the needed cases that exactly one other ledger has, classes 2, 3, 4, 0, 1
        need = sorted(runU.name(c) for c in C if 2 not in c[2]); assert len(need) == 4941; order = [n for k in (2, 3, 4, 0, 1) for i, n in enumerate(need) if i % 5 == k]
    if mode != 'first': sp = {l.strip() for l in open('slow_patterns.txt') if l.strip()}; assert len(sp) == 11; order = [n for n in order if n.split(' |')[0] not in sp]     # these are done by runW.py (Lemma D6)
    chunk = 200 if mode == 'first' else 40 if mode in ('left300', 'second') else jobs
    with ProcessPoolExecutor(jobs) as p:
        tried = set()
        while True:
            R = mine(); D = others() | {r['case'] for r in R if r['verdict'] == OK or mode in ('first', 'left300')} | tried; T = [n for n in order if n not in D]
            if mode == 'second': D = {r['case'] for r in R if r['verdict'] == OK} | tried; one = others(True); T = [n for n in order if n in one and n not in D]
            print('# open', len(T), flush=True)
            if not T: break
            tried |= set(T[:chunk])
            for f in as_completed([p.submit(runU.go, by[n]) for n in T[:chunk]]): a, r = f.result(); csv.writer(open(out, 'a'), lineterminator='\n').writerow([cell, a] + r); print(a, *r[2:], flush=True)
    print('PASS OVER', mode)
