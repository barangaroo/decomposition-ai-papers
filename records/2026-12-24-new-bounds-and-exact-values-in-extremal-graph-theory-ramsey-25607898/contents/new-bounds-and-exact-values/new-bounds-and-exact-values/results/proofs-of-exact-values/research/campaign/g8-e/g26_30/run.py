#!/usr/bin/env python3
"""ex(26,30) <= 95 as an implication, profile cover of thread g8-theory (its README Lemmas 1-5, prover frozen at 29b493e) with the root
on the 26 side, mode d.  usage: run.py TH WORKERS T1 TO [SHARD NSHARDS]
TH = checkout of claude/exact-g8-theory (research/campaign/g8-theory of commit 8036589).  Each profile first gets T1 seconds; if that is not
enough it is replaced by its outside-row splits (prof.row_splits, a complete split), each with limit TO.  One JSON line per run in
runs*.jsonl, with every bound that was read ("assumes").  finish.py decides whether the cover is complete."""
import sys, json, os, time, subprocess
TH, WK, T1, TO = sys.argv[1], *map(int, sys.argv[2:5]); SH, NS = (map(int, sys.argv[5:7]) if len(sys.argv) > 5 else (0, 1))
sys.path.insert(0, TH); import implied as I, climb, prof, penc
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
H = os.path.dirname(os.path.abspath(__file__)); M, N, K = 26, 30, 96
led = tuple(tuple(json.loads(l)[x] for x in ('m', 'n', 'ub')) for l in open(H + '/ledger.jsonl'))
def newU(): return I.Rec(I.bounds(led, M, N, None))
def cover():
    U = newU(); z = (M, N, K, K - U(M - 1, N), K - U(M, N - 1)); w, P = prof.profiles(*z, U, 'd'); return z, w, P, U.used
def job(a):
    z, p, rows, lim = a; U = newU(); r = climb.certify(*penc.build(*z, p, U, 'd', rows), lim); r.pop('model', None)
    r.update(profile=p, rows=rows, limit=lim, assumes=I.key(U.used)); return r
def tup(x): return tuple(map(tup, x)) if isinstance(x, list) else x
if __name__ == '__main__':
    z, w, P, used = cover(); P = P[SH::NS]; out = H + '/runs%s.jsonl' % ('' if NS == 1 else '_%dof%d' % (SH, NS)); ok = set(); tried = set()
    if os.path.exists(out):
        for r in map(json.loads, open(out)):
            key = (tup(r['profile']), tup(r['rows']) if r['rows'] else None)
            if r.get('verdict') == 's VERIFIED UNSAT': ok.add(key)
            elif r['rows'] is None and r['status'] == 'TO': tried.add(key[0])
    def parts(p): return [(p, tuple(q)) for q in prof.row_splits(*z, newU(), 'd', p)]
    A = [p for p in P if (p, None) not in ok]; print(z, 'w>=', w, len(P), 'profiles,', len(A), 'open', flush=True)
    with ProcessPoolExecutor(WK) as ex:
        todo = {ex.submit(job, (z, p, None, T1)) for p in A if p not in tried}
        late = [x for p in A if p in tried for x in parts(p) if x not in ok]
        while todo or late:
            if not todo: todo = {ex.submit(job, (z, *x, TO)) for x in late}; late = []; print('splits:', len(todo), flush=True)
            dn, todo = wait(todo, return_when=FIRST_COMPLETED)
            for f in dn:
                r = f.result(); open(out, 'a').write(json.dumps(r) + '\n')
                if r['status'] == 'SAT': print('SAT', r['profile'], r['rows'], flush=True)
                if r['rows'] is None and r['status'] == 'TO': late += [x for x in parts(tup(json.loads(json.dumps(r['profile'])))) if x not in ok]
    print('ALL RUNS OVER', flush=True)
