#!/usr/bin/env python3
"""passE.py OUT.csv JOBS LIMIT : second runs for cell 26,8,92,3,1.  Of the 4941 cases without a 2 in the root degrees, those verified in exactly one other machine's pushed ledger and not here;
classes index % 5 in the order 0,1,2,3,4; same functions and rows as runU.py.  At the end: how many have two machines, and whether any CNF hash differs."""
import sys
src = open('passC.py').read().split("if __name__ == '__main__':")[0]; sys.argv = sys.argv[:4] + ['x']; exec(src)
def led():
    W = {}; S = {}
    for x in [None] + L:
        if x is None: rows = list(csv.DictReader(open(out)))
        else:
            b, p = x.split(':'); subprocess.run(['git', '-C', REPO, 'fetch', '-q', 'origin', '+refs/heads/%s:refs/remotes/origin/%s' % (b, b)]); o = subprocess.run(['git', '-C', REPO, 'show', 'origin/%s:%s' % (b, p)], capture_output=True).stdout
            if p.endswith('.gz') and o: o = gzip.decompress(o)
            rows = [r for r in csv.DictReader(io.StringIO(o.decode())) if r.get('cell') == cell]
        for r in rows:
            if r['verdict'] == OK: W.setdefault(r['case'], set()).add(x); S.setdefault(r['case'], set()).add(r['cnf_sha'])
    return W, S
if __name__ == '__main__':
    by = {runU.name(c): c for c in confU.cases(26, 8)}; A = sorted(n for n in by if '2' not in n.split('|')[-1]); assert len(A) == 4941; tried = set()
    with ProcessPoolExecutor(jobs) as p:
        while True:
            W, S = led(); bad = [n for n in A if len(S.get(n, ())) > 1]; T = [n for k in range(5) for n in A[k::5] if len(W.get(n, ())) == 1 and None not in W[n] and n not in tried]
            print('# verified', sum(n in W for n in A), 'on two machines', sum(len(W.get(n, ())) > 1 for n in A), 'to repeat here', len(T), 'hash conflicts', bad, flush=True)
            if not T: break
            tried |= set(T[:40])
            for f in as_completed([p.submit(runU.go, by[n]) for n in T[:40]]):
                a, r = f.result(); g = open(out, 'a'); csv.writer(g, lineterminator='\n').writerow([cell, a] + r); g.close()
                if r[3] != OK: print('NOT VERIFIED', a, *r[2:], flush=True)
    print('PASS OVER second machine', flush=True)
