#!/usr/bin/env python3
"""c4star version (order C[1::2] from the end; no share of the hard list) of:
passC.py OUT.csv JOBS LIMIT first|second : coordinator's part of cell 26,8,92,3,1, with runU.py's own functions (same CNFs, same rows).
first: C[0::2] from the middle (5475) upwards, then C[1::2] downwards, without the cases of hard_26_29.csv.  second: share 3 of hard_26_29.csv, then my own timed-out cases.
Every 150 s the pushed ledgers of the other machines are read; cases verified there or here are skipped.  In 'first' my own timeouts are skipped as well."""
import csv, gzip, io, subprocess, sys
out, jobs, limit, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; cell = '26,8,92,3,1'; sys.argv = ['runU.py', out, str(jobs), limit, cell]
import runU, confU
from concurrent.futures import ProcessPoolExecutor, as_completed
REPO = '/home/user/decomposition.ai'; OK = 's VERIFIED UNSAT'; P = 'research/campaign/'
L = ['claude/exact-g8-e:' + P + 'g8-e/col4/run_U_26_29.csv', 'claude/exact-zar:' + P + 'g8-hard/coarse_26_29/run_U_26_29_zar.csv', 'claude/exact-g8-b:' + P + 'g8-b/assembly/run_U_26_29_b.csv', 'claude/stoic-pasteur-l7fg7w:' + P + 'coordinator-checks/coarse_26_29/coord_U_26_29.csv']
def others():
    D = set()
    for x in L:
        b, p = x.split(':'); subprocess.run(['git', '-C', REPO, 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', '-C', REPO, 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        if p.endswith('.gz') and o: o = gzip.decompress(o)
        n = {r['case'] for r in csv.DictReader(io.StringIO(o.decode())) if r.get('cell') == cell and r.get('verdict') == OK}; print('#', x.split('/')[-1], len(n), flush=True); D |= n
    return D
def again():
    """second run: name -> (cnf, proof) for the cases verified in exactly one of the pushed ledgers L"""
    D = {}
    for x in L:
        b, p = x.split(':'); subprocess.run(['git', '-C', REPO, 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', '-C', REPO, 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
        if p.endswith('.gz') and o: o = gzip.decompress(o)
        for r in csv.DictReader(io.StringIO(o.decode())):
            if r.get('cell') == cell and r.get('verdict') == OK: D.setdefault(r['case'], {})[x] = (r['cnf_sha'], r['proof_sha'])
    return {n: list(v.values())[0] for n, v in D.items() if len(v) == 1}
if __name__ == '__main__':
    C = confU.cases(26, 8); by = {runU.name(c): c for c in C}; assert len(by) == len(C) == 21897; H = list(csv.DictReader(open('hard_26_29.csv'))); hard = {r['case'] for r in H}; assert hard <= set(by)
    mine = lambda: list(csv.DictReader(open(out)))
    if mode in ('no2', 'again'):
        N = sorted(n for n in by if '2' not in n.split('|')[-1]); print('# without a 2:', len(N), 'of them in hard list', len(set(N) & hard), flush=True); order = [n for i, n in enumerate(N) if i % 5 == 3] + [n for i, n in enumerate(N) if i % 5 != 3][::-1]
        slow = {l.strip() for l in open('slow13.txt')}
        if mode == 'again':          # g8-b's list of cases with one run (88e7fd89): indices 0..1008, index % 4 == 3; then the other residues from the end
            Q = [l.rstrip('\n').split('\t') for l in open('single.txt') if l[0] != '#']; assert [int(q[0]) for q in Q] == list(range(len(Q))); Q = [q[1] for q in Q[:1009]]
            assert all(n in by and n.split(' |')[0] not in slow for n in Q); order = Q[3::4] + [n for i, n in enumerate(Q) if i % 4 != 3][::-1]; print('# share', len(Q[3::4]), flush=True)
    elif mode == 'first': order = [n for n in map(runU.name, C[1::2][::-1]) if n not in hard]
    else: order = sorted({r['case'] for r in mine() if r['verdict'] != OK} - hard)
    import time; from concurrent.futures import wait, FIRST_COMPLETED
    tried, run, last, D, want = set(), {}, 0, set(), {}   # queue always full; the pushed ledgers are read again every 150 s
    with ProcessPoolExecutor(jobs) as p:
        while True:
            if time.time() - last > 150:
                R = mine(); A = again() if mode == 'again' else {}; D = ({n for n in by if n not in A} if mode == 'again' else others()) | {r['case'] for r in R if r['verdict'] == OK or mode != 'second'}; last = time.time(); print('# open', sum(n not in D for n in order), flush=True)
            for n in order:
                if len(run) >= jobs: break
                if n not in D and n not in tried: tried.add(n); want[n] = A.get(n); run[p.submit(runU.go, by[n])] = n
            if not run: break
            for f in wait(run, return_when=FIRST_COMPLETED)[0]:
                del run[f]; a, r = f.result(); g = open(out, 'a'); csv.writer(g, lineterminator='\n').writerow([cell, a] + r); g.close()
                if mode == 'again' and r[3] == OK and tuple(r[:2]) != want[a]: print('HASH DIFFERS', a, r[:2], want[a], flush=True)
                if r[3] != OK: print('NOT VERIFIED', a, *r[2:], flush=True)
    print('PASS OVER', mode, flush=True)
