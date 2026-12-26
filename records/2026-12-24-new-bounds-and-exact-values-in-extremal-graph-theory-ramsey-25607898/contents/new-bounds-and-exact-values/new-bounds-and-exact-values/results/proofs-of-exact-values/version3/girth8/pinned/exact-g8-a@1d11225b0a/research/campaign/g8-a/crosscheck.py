"""Independent second proofs, rooted on the OTHER side, of the bounds behind (14,18) and (14,19), plus a
direct run of (14,18) at k=47.  Each run uses only bounds of the ledger for smaller cells.
Results: crosscheck.jsonl (never cited)."""
import json, sys, driver as D
from concurrent.futures import ThreadPoolExecutor
work, jobs, timeout = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
LED = D.ledger
for spec in sys.argv[4:]:
    M, N, k = map(int, spec.split(','))
    D.ledger = lambda: {c: v for c, v in LED().items() if sum(c) < M + N}   # strictly smaller cells only
    rm, cm, dep, U, why = D.params(M, N, k)
    L, cs = D.cubes(M, N, k, rm, cm, U)
    with ThreadPoolExecutor(jobs) as ex:
        opts = D.extra(M, N, k, rm, cm, U)
        rs = list(ex.map(lambda P: D.run_cube(work, M, N, k, P, rm, cm, timeout, opts=opts), cs))
    bad = [r['P'] for r in rs if r['verdict'] != 's VERIFIED UNSAT']
    line = dict(rows=M, cols=N, k=k, rowmin=rm, colmin=cm, opts=opts, ncubes=len(cs), failed=bad, seconds=round(sum(r['seconds'] for r in rs), 1))
    print(json.dumps(line), flush=True); open('crosscheck.jsonl', 'a').write(json.dumps(line) + '\n')
