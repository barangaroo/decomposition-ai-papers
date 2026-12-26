#!/usr/bin/env python3
"""check_nodeg2.py LEDGER.csv... : are all cases of cell 26,8,92,3,1 without a degree 2 among the root degrees verified in one of the ledgers (PROOF5.md, Lemma D0)?  Every CNF is regenerated.
Ledgers may be .gz.  JOBS = number of processes.  An argument w=FILE (v=FILE) is a ledger of runW.py (runV.py): patterns it closes completely (Lemma D6, D7) need no case here."""
import csv, gzip, hashlib, os, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
import confU, encU, enc4
cell = '26,8,92,3,1'
def name(c): return ' '.join(''.join(map(str, s)) for s in c[0]) + ' | %d | ' % c[1] + ''.join(map(str, c[2]))
def sha(c):
    f = tempfile.mktemp('.cnf', dir=os.environ.get('WORK')); enc4.write(f, *encU.build(26, 8, 92, 3, c)); h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return h
if __name__ == '__main__':
    C = confU.cases(26, 8); T = [c for c in C if 2 not in c[2]]; H = {}; sat = clash = 0; assert len(C) == 21897 and len({name(c) for c in C}) == len(C)
    closed = set()
    for x in [a for a in sys.argv[1:] if a[:2] in ('w=', 'v=')]: import runW, runV; w, t = (runW if x[0] == 'w' else runV).complete(x[2:], int(os.environ.get('JOBS', 2))); print(t); closed |= w
    T = [c for c in T if name(c).split(' |')[0] not in closed]
    for x in [a for a in sys.argv[1:] if a[:2] not in ('w=', 'v=')]:
        for r in csv.DictReader(gzip.open(x, 'rt') if x.endswith('.gz') else open(x)):
            assert r['cell'] != cell + ',V', 'label V ledger given as a label U ledger'
            if r['cell'] != cell: continue
            sat += r['verdict'] == 'SAT'
            if r['verdict'] == 's VERIFIED UNSAT': clash += H.setdefault(r['case'], r['cnf_sha']) != r['cnf_sha']
    have = [c for c in T if name(c) in H]
    with ProcessPoolExecutor(int(os.environ.get('JOBS', 2))) as p: good = sum(h == H[name(c)] for c, h in zip(have, p.map(sha, have, chunksize=16)))
    ok = len(have) == len(T) == good and not sat and not clash; print('cases without degree 2 at the root, patterns closed by the other route left out: %d, verified %d, hashes %d; SAT rows %d, hash clashes %d' % (len(T), len(have), good, sat, clash), 'ALL OK' if ok else 'INCOMPLETE'); sys.exit(not ok)
