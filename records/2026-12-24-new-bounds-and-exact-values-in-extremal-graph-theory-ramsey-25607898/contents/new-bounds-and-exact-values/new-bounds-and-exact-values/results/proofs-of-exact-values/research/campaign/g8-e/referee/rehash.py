#!/usr/bin/env python3
"""rehash.py WORKDIR N K: regenerate N random finished production CNFs, compare sha256; re-prove K of them and compare proof hash + cake_lpr."""
import csv, glob, hashlib, random, subprocess, sys
B = '/home/user/decomposition.ai/research/f42-work/bin/'; w, N, K = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); random.seed(5)
rows = [r for f in glob.glob('../cases/*.csv') for r in csv.DictReader(open(f))]; S = random.sample(rows, N); ok = pk = 0; small = sorted(S, key=lambda r: int(r['proof_bytes']))[:K]
sh = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
for r in S:
    a = r['args'].split(); c = w + '/rh.cnf'; subprocess.run([sys.executable, '../encode_pts.py', *a[:5], c, *a[5:]], check=True); ok += sh(c) == r['cnf_sha']
    if r in small:
        subprocess.run([B + 'cadical', '-q', '--unsat', '--lrat', '--binary=false', c, w + '/rh.lrat'], stdout=subprocess.DEVNULL)
        o = subprocess.run([B + 'cake_lpr', '--CML_HEAP_SIZE=1000', c, w + '/rh.lrat'], capture_output=True, text=True).stdout
        pk += sh(w + '/rh.lrat') == r['proof_sha'] and o.strip() == 's VERIFIED UNSAT'
print('rows', len(rows), 'cnf hash ok', ok, '/', N, 'proofs reproduced and cake-verified', pk, '/', K)
