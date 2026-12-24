#!/usr/bin/env python3
"""Integer Farkas certificates (neighbourhood LP, no SAT) for all degree pairs that pass the prefix deletion test but are not in pairs_m_n_e.txt.
Usage: certify_pairs.py m n e jobs [step]     writes pairfar_m_n_e.jsonl ; prints pairs without certificate"""
import sys, json, time, gzip
from collections import Counter
from multiprocessing import Pool
import bounds, filter_pairs as F, nbhd_lp as L, star_lp as S1
from run_rooted import pairs
def go(a):
    r, c, m, n, e = a
    for name, M in (('star', S1), ('nbhd', L)):
        V, K, h, A = M.model(r, c, m, n, e); y = L.farkas(V, K, h, A, set())
        if y is not None: break
    return r, c, name, None if y is None else [[list(k), v] for k, v in zip(K, y) if v]
if __name__ == '__main__':
    m, n, e, j = map(int, sys.argv[1:5]); step = int(sys.argv[5]) if len(sys.argv) > 5 else 1; q = F.mk(m, n, e)
    keep = {(tuple(R), tuple(C)) for R, C in pairs(m, n, e)}
    P = [(r, c, m, n, e) for c in F.seqs(m, n, e) for r in F.seqs(n, m, e) if F.pairs_ok(r, c, q) and (r, c) not in keep][::step]
    t = time.time(); bad = 0; nc = []; mv = 0; o = gzip.open('%s/pairfar_%d_%d_%d.jsonl.gz' % (bounds.HERE, m, n, e), 'wt') if step == 1 else None
    with Pool(j) as p:
        for r, c, nv, y in p.imap(go, P, chunksize=4):
            mv += nv == 'nbhd'
            if y is None: bad += 1; nc.append((r, c)); print('NOCERT', dict(Counter(r)), dict(Counter(c)), nv, flush=True)
            elif o: o.write(json.dumps([r, c, y, nv], separators=(',', ':')) + '\n')
    if o: o.close()
    print(m, n, e, 'pairs', len(P), 'without certificate', bad, 'needing the big LP', mv, '%.0f s' % (time.time() - t))
    if step == 1:      # leave them to adaptive.py
        with open('%s/pairs_%d_%d_%d.txt' % (bounds.HERE, m, n, e), 'a') as f: f.writelines('%s | %s\n' % (dict(Counter(r)), dict(Counter(c))) for r, c in nc)
