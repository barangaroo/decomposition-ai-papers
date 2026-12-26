#!/usr/bin/env python3
"""recheck.py m n ex WORKDIR [k] : regenerate the CNFs of the cubes in the certified list (or k random ones) and compare sha256 with cubes_m_n.csv.
Bounds in force: small_certified.csv + the rows of certified.csv for earlier cells (set A), plus cited.csv (set B)."""
import csv, os, random, sys, bounds
from concurrent.futures import ProcessPoolExecutor
from cell import cnf, getU, HERE


def one(a):
    r, m, n, ex, T, wd = a
    f = '%s/re%d.cnf' % (wd, os.getpid()); ok = cnf(r['cube'], m, n, ex+1, getU(T), r['opts'], f) == r['cnf_sha']; os.remove(f); return ok


if __name__ == '__main__':
    m, n, ex = map(int, sys.argv[1:4]); wd = sys.argv[4]; os.makedirs(wd, exist_ok=True)
    rows = [r for r in csv.DictReader(open(HERE+'/cubes_%d_%d.csv' % (m, n))) if r['verdict'] == 's VERIFIED UNSAT']
    led = list(csv.DictReader(open(HERE+'/certified.csv'))); f = wd+'/earlier.csv'
    with open(f, 'w') as h:
        w = csv.DictWriter(h, led[0].keys()); w.writeheader(); w.writerows(r for r in led if (int(r['m']), int(r['n'])) < (m, n))
    A = [HERE+'/small_certified.csv', f]; T = {'A': bounds.table(A), 'B': bounds.table(A + [HERE+'/cited.csv'])}
    if len(sys.argv) > 5: random.seed(1); rows = random.sample(rows, int(sys.argv[5]))
    with ProcessPoolExecutor(4) as x: res = list(x.map(one, [(r, m, n, ex, T[r['bounds']], wd) for r in rows], chunksize=8))
    print(m, n, ex, 'cubes regenerated', len(res), 'mismatches', res.count(False), {t: sum(r['bounds'] == t for r in rows) for t in 'AB'})
