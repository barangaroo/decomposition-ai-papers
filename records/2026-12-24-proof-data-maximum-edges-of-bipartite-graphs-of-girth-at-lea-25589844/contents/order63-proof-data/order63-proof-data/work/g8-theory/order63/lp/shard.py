#!/usr/bin/env python3
"""LP certificates for one shard of the degree pairs of a cell (same models and same exact certificates as certify_pairs.py).
shard.py m n e I K JOBS     shard I of K (I = 0..K-1): every K-th pair of the full list, starting at I.   G8BOUNDS = inputs.csv
Writes pairfar_m_n_e.shard_I_K.jsonl.gz (one exact integer certificate per closed pair) and left_m_n_e.shard_I_K.txt (pairs without one).
A finished shard ends with the line DONE in left_*.txt.   shard.py m n e count   prints only the number of pairs."""
import gzip, json, os, sys, time
from collections import Counter
from multiprocessing import Pool
import bounds, filter_pairs as F
from certify_pairs import go
if __name__ == '__main__':
    m, n, e = map(int, sys.argv[1:4]); q = F.mk(m, n, e); C = F.seqs(m, n, e); R = F.seqs(n, m, e); t = time.time()
    P = [(r, c, m, n, e) for c in C for r in R if F.pairs_ok(r, c, q)]
    print(m, n, e, 'column sequences', len(C), 'row sequences', len(R), 'pairs', len(P), '%.0f s' % (time.time() - t), flush=True)
    if sys.argv[4] == 'count': sys.exit()
    I, K, J = map(int, sys.argv[4:7]); P = P[I::K]; tag = '%d_%d_%d.shard_%d_%d' % (m, n, e, I, K); bad = 0; t = time.time()
    with Pool(J) as p, gzip.open('pairfar_%s.jsonl.gz' % tag, 'wt') as o, open('left_%s.txt' % tag, 'w') as f:
        for i, (r, c, nv, y) in enumerate(p.imap(go, P, chunksize=4), 1):
            if y is None: bad += 1; f.write('%s | %s\n' % (dict(Counter(r)), dict(Counter(c)))); f.flush()
            else: o.write(json.dumps([r, c, y, nv], separators=(',', ':')) + '\n')
            if i % 500 == 0: print(i, 'of', len(P), 'left', bad, '%.0f s' % (time.time() - t), flush=True)
        f.write('DONE %d pairs, %d left\n' % (len(P), bad))
    print('DONE shard', I, 'of', K, 'pairs', len(P), 'left', bad, '%.0f s' % (time.time() - t))
