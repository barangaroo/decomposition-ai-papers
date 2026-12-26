#!/usr/bin/env python3
"""Conditional proofs "if ex(a,b) <= u for the listed cells, then ex(m,n) <= ex", with g10-theory's prover.
usage: implications.py THEORYDIR OUTDIR m,n [m,n ...] [--tl=60] [--cellmax=900] [--procs=4]
THEORYDIR: research/campaign/g10-theory at commit 729ac59 (enc.cpp compiled to enc), inside a tree with results/ and f42-work/.
U = chain.bounds with ledger and proved values plus the TABLE value of every cell of smaller m+n. The bounds that were actually read
(Cell._nd holds every one) are written to the JSON as "assumes". Nothing here is unconditional until those are proved."""
import json, os, sys, time
sys.path.insert(0, sys.argv[1])
import chain, local
from multiprocessing import Pool


def main():
    pos = [a for a in sys.argv[2:] if not a.startswith('--')]; o = dict(a[2:].split('=') for a in sys.argv[2:] if a.startswith('--'))
    out = pos[0]; os.makedirs(out, exist_ok=True); t = chain.table()
    def log(s): print(time.strftime('%H:%M:%S'), s, flush=True)
    keep = []; mk0 = chain.mk
    with Pool(int(o.get('procs', 4))) as P:
        class Q:                              # records the Cell objects that prove() builds in the pool
            _processes = P._processes
            apply_async = staticmethod(P.apply_async)
            @staticmethod
            def map(f, a, k):
                r = P.map(f, a, k); keep.extend(r); return r
        for c in pos[1:]:
            m, n = map(int, c.split(',')); ex = t[m, n]
            cert = chain.ledger(); cert.update({k: v for k, v in t.items() if sum(k) < m+n})
            U = chain.bounds(cert, stop=m+n); u = U[m, n]; log('%d,%d: deletion gives <= %d, table %d' % (m, n, u, ex)); steps = []; ass = {}
            if u == ex:
                log('follows by deletion alone')
            while u > ex:
                keep.clear(); r = chain.prove(m, n, u, U, int(o.get('tl', 60)), float(o.get('cellmax', 900)), Q, log)
                if not r: break
                for x in keep:
                    if isinstance(x, str): continue
                    for (a, b) in x[0]._nd:
                        p, q = x[0].m-a, x[0].n-b
                        if p > 0 and q > 0: ass[min(p, q), max(p, q)] = U[p, q]
                assert (m, n) not in ass
                steps.append(r); u -= 1; U[m, n] = U[n, m] = u
            if u > ex: log('%d,%d OPEN at %d' % (m, n, u)); continue
            sides = [(U[m, n-1], m, n-1, n), (U[m-1, n], m-1, n, m)]
            e0 = steps[0]['e'] if steps else ex; start = [[min(a, b), max(a, b), v] for v, a, b, s in sides if (e0+1) - (e0+1)//s > v]
            for a, b, v in start[:1]: ass[a, b] = v      # the deletion step that excludes more than e0 edges
            json.dump(dict(m=m, n=n, ex=ex, conditional=True, start_bound=e0, assumes=[[a, b, v] for (a, b), v in sorted(ass.items())], steps=steps, code='g10-theory 729ac59'), open('%s/%d_%d.json' % (out, m, n), 'w'))
            log('%d,%d <= %d IMPLIED by %d bounds, %d SAT steps' % (m, n, ex, len(ass), sum(len(s['sat']) for s in steps)))


if __name__ == '__main__': main()
