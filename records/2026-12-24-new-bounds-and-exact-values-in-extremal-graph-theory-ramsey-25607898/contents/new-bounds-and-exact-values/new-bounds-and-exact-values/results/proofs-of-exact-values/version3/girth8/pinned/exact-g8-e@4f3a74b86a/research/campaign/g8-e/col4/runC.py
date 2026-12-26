#!/usr/bin/env python3
"""runC.py OUT.csv JOBS TIMEOUT PAIR [i/n]: cake_lpr certificates for all arrangements of a pair;  runC.py OUT.csv --check PAIR: all there, every CNF regenerates."""
import csv, hashlib, os, sys, tempfile, encC, conf6, run4
from concurrent.futures import ProcessPoolExecutor
out = sys.argv[1]; pair = sys.argv[-1] if sys.argv[2] == '--check' else sys.argv[4]; R = run4.degs(pair.split('@')[0]); Y = int(pair.split('@')[1]); mk = lambda R, y, c: encC.build(R, y, c)
def name(c): return ' '.join(''.join(map(str, d)) for d in c[0]) + ' |' + ''.join(' %sd%d' % (''.join(map(str, s)), d) for s, d in c[1])
def sha(c):
    f = tempfile.mktemp('.cnf', dir=os.environ.get('WORK')); run4.enc4.write(f, *encC.build(R, Y, c)); h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return h
def go(c): return name(c), run4.certify(R, Y, c, int(sys.argv[3]), mk)
if __name__ == '__main__':
    C = conf6.configs(R, Y); assert len({name(c) for c in C}) == len(C); ok = {r['conf']: r for r in csv.DictReader(open(out)) if r['pair'] == pair and r['verdict'] == 's VERIFIED UNSAT'} if os.path.exists(out) else {}
    if sys.argv[2] == '--check':
        sat = sum(r['verdict'] == 'SAT' for r in csv.DictReader(open(out)))
        T = [c for c in C if name(c) in ok]
        with ProcessPoolExecutor(int(os.environ.get('JOBS', 2))) as p: n = sum(h == ok[name(c)]['cnf_sha'] for c, h in zip(T, p.map(sha, T, chunksize=8)))
        print(pair, '%d/%d arrangements verified, hashes %d' % (len(T), len(C), n), 'ALL OK' if n == len(C) and not sat else 'INCOMPLETE', '| SAT rows %d' % sat); sys.exit(n != len(C) or sat > 0)
    if not os.path.exists(out): open(out, 'w').write('pair,conf,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    i, n = map(int, sys.argv[5].split('/')) if len(sys.argv) > 5 else (0, 1); T = [c for c in C[i::n] if name(c) not in ok]; print(len(C), 'arrangements,', len(T), 'to run', flush=True)
    with ProcessPoolExecutor(int(sys.argv[2])) as p:
        for a, r in p.map(go, T): csv.writer(open(out, 'a'), lineterminator='\n').writerow([pair, a] + r); print(a, *r[2:], flush=True)
    print('ALL OVER')
