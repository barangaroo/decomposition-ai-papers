#!/usr/bin/env python3
"""runA.py OUT.csv JOBS TIMEOUT: cake_lpr certificates for the arrangements of encA.py; runA.py OUT.csv --check: all there, and every CNF regenerates."""
import csv, hashlib, os, sys, tempfile, encA, run4
from concurrent.futures import ThreadPoolExecutor
out = sys.argv[1]; C = encA.confs(); ok = {r['conf']: r for r in csv.DictReader(open(out)) if r['verdict'] == 's VERIFIED UNSAT'} if os.path.exists(out) else {}
mk = lambda R, y, c: encA.build(c)
if sys.argv[2] == '--check':
    sat = sum(r['verdict'] == 'SAT' for r in csv.DictReader(open(out)))
    n = 0
    for c in C:
        if encA.name(c) not in ok: print('missing', encA.name(c)); continue
        f = tempfile.mktemp('.cnf'); run4.enc4.write(f, *encA.build(c)); n += hashlib.sha256(open(f, 'rb').read()).hexdigest() == ok[encA.name(c)]['cnf_sha']; os.remove(f)
    print('%d/%d arrangements verified, hashes %d' % (sum(encA.name(c) in ok for c in C), len(C), n), 'ALL OK' if n == len(C) and not sat else 'INCOMPLETE', '| SAT rows %d' % sat); sys.exit(n != len(C) or sat > 0)
if not os.path.exists(out): open(out, 'w').write('conf,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
def go(c):
    r = run4.certify(encA.R, encA.Y, c, int(sys.argv[3]), mk); csv.writer(open(out, 'a'), lineterminator='\n').writerow([encA.name(c)] + r); print(encA.name(c), *r[2:], flush=True)
with ThreadPoolExecutor(int(sys.argv[2])) as p: list(p.map(go, [c for c in C if encA.name(c) not in ok][::-1]))
print('ALL OVER')
