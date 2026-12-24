#!/usr/bin/env python3
"""Certify ex(m,n) <= ex by cubes: python3 cell.py m n ex WORKERS WORKDIR TAG OUTDIR [ledger.csv ...]
TAG names the bound set (A: without cited.csv, B: with it) and is stored with every cube. A cube refuted with weaker bounds stays refuted.
1. bounds.table(ledgers) -> U;  2. enum -> cube list (depth-4 rooted trees);  3. each cube: treeenc CNF -> cadical -> cake_lpr.
Resumable: verified cubes are kept in cubes_m_n.csv (one line per cube)."""
import csv, gzip, os, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
import bounds, treeenc as te
from pipe import *
HERE = os.path.dirname(os.path.abspath(__file__))
PORT = [('', (), 8), ('nolow', ('--unsat',), 8), ('att,d4', (), 30), ('nolow', (), 40), ('', (), 240), ('nolow', ('--unsat',), 900), ('', (), 3000)]


def parse(line):
    """cube line -> (column degrees es, {D2 row: degree}, D3 column degrees), children sorted decreasingly"""
    toks = line.split('|')[1].split(); bl = []; i = 0
    while i < len(toks):
        e = int(toks[i]); i += 1; rows = []
        while toks[i] == '(':
            j = toks.index(')', i); v = list(map(int, toks[i+1:j])); i = j+1
            assert len(v) == v[0]; rows.append((v[0], tuple(v[1:])))
        assert toks[i] == ';' and len(rows) == e-1; i += 1
        rows.sort(reverse=True); bl.append((e, tuple(rows)))
    bl.sort(reverse=True); rows = [x for b in bl for x in b[1]]
    return [b[0] for b in bl], {k+1: x[0] for k, x in enumerate(rows)}, [c for x in rows for c in x[1]]


def params(m, n, E, U):
    r, c = E-U(m-1, n), E-U(m, n-1)
    assert r >= 1 and c >= 1, 'no proved minimum degree >= 1'
    return r, c, max(0, E+1-U(m-1, n-1))


def getU(T):
    return lambda a, b: T.get((min(a, b), max(a, b)), (999,))[0]


def cnf(line, m, n, E, U, opts, path):
    es, degs, leaf = parse(line); rm, cm, s = params(m, n, E, U)
    r = te.encode(m, n, E, U, len(es), es, degs, rm, cm, s, tuple(opts.split(',')), leaf)
    te.write(r[0], path); return sha(path)


def work(a):
    line, m, n, E, T, wd = a; U = getU(T); f = '%s/c%d.cnf' % (wd, os.getpid()); hist = []
    for opts, so, tl in PORT:
        c = cnf(line, m, n, E, U, opts, f)
        st, ps, nb, t = solve_check(f, tl, so); hist.append(t)
        if st == 's VERIFIED UNSAT' or st == 'SAT': break
        if not st.startswith('TIMEOUT'): break
    os.remove(f)
    return [line, opts, c, ps, nb, st, t, ' '.join(map(str, hist))]


def main():
    m, n, ex = map(int, sys.argv[1:4]); W = int(sys.argv[4]); wd = sys.argv[5]; E = ex+1
    os.makedirs(wd, exist_ok=True)
    subprocess.run(['g++', '-O3', '-std=c++17', HERE+'/enum.cpp', '-o', wd+'/enum'], check=True)
    os.environ.pop('NOCAP', None); T = bounds.table(sys.argv[8:]); tag, od = sys.argv[6:8]; U = getU(T); rm, cm, s = params(m, n, E, U)
    uf = '%s/U.txt' % wd; bounds.write(T, uf)
    L = subprocess.run([wd+'/enum', str(m), str(n), str(E), str(cm), str(rm), '1', '13', uf, 'p'], check=True,
                       stdout=subprocess.PIPE, text=True).stdout.splitlines()
    out = '%s/cubes_%d_%d.csv' % (od, m, n); done = {}
    if os.path.exists(out):
        done = {r['cube']: r for r in csv.DictReader(open(out)) if r['verdict'] == 's VERIFIED UNSAT'}
    if not os.path.exists(out): open(out, 'w').write('cube,opts,cnf_sha,proof_sha,proof_bytes,verdict,seconds,attempts,bounds\n')
    todo = [l for l in L if l not in done]; t0 = time.time()
    print('cell', m, n, 'E', E, 'mins', rm, cm, s, 'cubes', len(L), 'todo', len(todo), flush=True); bad = 0
    with ProcessPoolExecutor(W) as exr, open(out, 'a') as f:
        w = csv.writer(f, lineterminator='\n')
        for i, q in enumerate(as_completed([exr.submit(work, (l, m, n, E, T, wd)) for l in todo])):
            r = q.result(); w.writerow(r + [tag]); f.flush()
            if r[5] != 's VERIFIED UNSAT': bad += 1; print('BAD', r, flush=True)
            if i % 200 == 0: print(i+1, 'of', len(todo), '%.0fs' % (time.time()-t0), 'bad', bad, flush=True)
    print('finished', 'ALL VERIFIED' if not bad else 'NOT CERTIFIED: %d open' % bad, '%.0fs' % (time.time()-t0), flush=True)


if __name__ == '__main__': main()
