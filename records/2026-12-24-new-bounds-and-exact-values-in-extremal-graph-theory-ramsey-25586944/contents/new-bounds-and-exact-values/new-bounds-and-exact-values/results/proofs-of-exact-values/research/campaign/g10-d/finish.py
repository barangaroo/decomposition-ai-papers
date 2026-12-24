#!/usr/bin/env python3
"""Rebuild certified.csv, deps.csv and U_provenance_21_n.txt from cubes_21_n.csv: re-runs enum, with bound set A for (21,24) and B for the others,
checks that every cube of the list
has a verified row and nothing is missing.  usage: finish.py WORKDIR   (cells in dependency order below)"""
import csv, hashlib, os, subprocess, sys
import bounds
from cell import params, getU, HERE
CELLS = [(21, 24, 60), (21, 25, 61), (21, 27, 64)]
wd = sys.argv[1]; os.makedirs(wd, exist_ok=True); subprocess.run(['g++', '-O3', '-std=c++17', HERE+'/enum.cpp', '-o', wd+'/enum'], check=True)
HEAD = 'family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args'.split(',')
led = HERE + '/certified.csv'; rows = []; deps = []; os.environ.pop('NOCAP', None)
small = list(csv.DictReader(open(HERE+'/small_certified.csv')))


def flush():
    with open(led, 'w') as f: w = csv.writer(f, lineterminator='\n'); w.writerow(HEAD); w.writerows(rows)


flush()
for m, n, ex in CELLS:
    p = HERE + '/cubes_%d_%d.csv' % (m, n)
    if not os.path.exists(p): continue
    T = bounds.table([HERE+'/small_certified.csv', led] + ([HERE+'/cited.csv'] if n > 24 else [])); E = ex+1; rm, cm, s = params(m, n, E, getU(T)); bounds.write(T, wd+'/U.txt')
    L = subprocess.run([wd+'/enum', str(m), str(n), str(E), str(cm), str(rm), '1', '13', wd+'/U.txt', 'p'], check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout.splitlines()
    V = {r['cube']: r for r in csv.DictReader(open(p)) if r['verdict'] == 's VERIFIED UNSAT'}
    miss = [l for l in L if l not in V]
    print(m, n, ex, 'cubes', len(L), 'missing', len(miss))
    if miss or len(set(L)) != len(L): print('NOT CERTIFIED'); break
    hc = hashlib.sha256(''.join(V[l]['cnf_sha']+'\n' for l in L).encode()).hexdigest()
    hp = hashlib.sha256(''.join(V[l]['proof_sha']+'\n' for l in L).encode()).hexdigest()
    rows.append(['girth>=10', m, n, ex, hc, hp, sum(int(V[l]['proof_bytes']) for l in L), 's VERIFIED UNSAT',
                 round(sum(float(V[l]['seconds']) for l in L), 1), 'cubes:cubes_%d_%d.csv(%d) rowmin=%d colmin=%d edgesum=%d' % (m, n, len(L), rm, cm, s)])
    for (a, b), (u, why) in sorted(T.items()):
        if a <= m and b <= n and (a, b) != (m, n): deps.append([m, n, a, b, u, why])
    flush()
with open(HERE+'/deps.csv', 'w') as f:
    w = csv.writer(f, lineterminator='\n'); w.writerow('cell_m,cell_n,a,b,bound,provenance'.split(',')); w.writerows(deps)
