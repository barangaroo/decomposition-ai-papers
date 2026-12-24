#!/usr/bin/env python3
"""check42.py run_X.csv PAIR... [--hash] : is every root type of each pair verified?  --hash also regenerates every CNF."""
import csv, hashlib, os, sys, tempfile, enc42
from run42 import degs, name
A = [a for a in sys.argv[1:] if a != '--hash']; ok = {(r['pair'], r['type']): r for r in csv.DictReader(open(A[0])) if r['verdict'] == 's VERIFIED UNSAT'}
sat = [r for r in csv.DictReader(open(A[0])) if r['verdict'] == 'SAT']; allok = not sat
for q in A[1:]:
    r, y = q.split('@'); y, z = map(int, y.split(',')); T = enc42.roots(degs(r), y, z); miss = [name(t) for t in T if (q, name(t)) not in ok]; h = ''
    if '--hash' in sys.argv:
        n = 0
        for t in T:
            if name(t) in miss: continue
            f = tempfile.mktemp('.cnf'); enc42.write(f, *enc42.build(degs(r), y, z, t)); n += hashlib.sha256(open(f, 'rb').read()).hexdigest() == ok[q, name(t)]['cnf_sha']; os.remove(f)
        h = '; hashes %d/%d' % (n, len(T) - len(miss)); allok &= n == len(T) - len(miss)
    allok &= not miss; print(q, 'REFUTED' if not miss else 'OPEN', '%d/%d types' % (len(T) - len(miss), len(T)), 'missing %s' % miss if miss else '', h)
print('SAT rows', len(sat), '| ALL OK' if allok else '| INCOMPLETE')
