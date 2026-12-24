#!/usr/bin/env python3
"""validate.py WORKDIR NAUTYDIR : all-models validation (README "Validation"). Needs nauty (source dir with nauty1.a built with --enable-tls)."""
import os, struct, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
from pysat.solvers import Solver
import bounds, treeenc as te
from cell import parse, params, getU, HERE
# m, n, E, transposed, options; the list for (min,max,E) comes from gen.cpp along the row/column path below
CASES = [(11, 14, 29, 0, 'nolow'), (14, 11, 29, 1, 'att,d4'), (12, 15, 32, 0, 'att,d4'), (15, 12, 32, 1, 'nolow')]
PATHS = {(11, 14, 29): 'r'*10, (12, 15, 32): 'c'+'r'*11}


def gen(top, seq, wd):
    """complete list of graphs with >= e edges: delete a minimum-degree vertex along seq, then extend back"""
    m, n, e = top; L = [top]
    for ch in seq:
        s = m if ch == 'r' else n; e -= e//s
        if ch == 'r': m -= 1
        else: n -= 1
        L.append((m, n, e))
    L.reverse(); assert L[0][0] == 1; cur = wd+'/cur'
    with open(cur, 'wb') as f:
        for d in range(max(0, L[0][2]), L[0][1]+1): f.write(struct.pack('<I', (1 << d)-1))
    for (a, b, _), (c, d, e) in zip(L, L[1:]):
        print(subprocess.run([wd+'/gen', str(a), str(b), str(int(d == b)), str(e), cur, wd+'/nxt'], stdout=subprocess.PIPE, text=True, check=True).stdout.strip(), flush=True)
        os.replace(wd+'/nxt', cur)
    out = wd+'/list_%d_%d_%d' % top; os.replace(cur, out); return out


def work(a):
    line, m, n, E, T, opts = a; U = getU(T); es, degs, leaf = parse(line); rm, cm, s = params(m, n, E, U)
    e, x = te.encode(m, n, E, U, len(es), es, degs, rm, cm, s, tuple(opts.split(',')), leaf)
    fr = [l for r in x for l in r if abs(l) < te.T]; out = []
    with Solver('cd15', bootstrap_with=e.cl) as S:
        while S.solve():
            M = {l for l in S.get_model() if l > 0}; X = [[int(l == te.T or l in M) for l in r] for r in x]; assert sum(map(sum, X)) == E
            out.append(X)
            if not fr: break
            S.add_clause([-l if l in M else l for l in fr])
    return out


if __name__ == '__main__':
    wd, na = sys.argv[1:3]; os.makedirs(wd, exist_ok=True)
    for p in ('gen', 'canon'): subprocess.run(['g++', '-O3', '-std=c++17', '-pthread', '-I'+na, HERE+'/'+p+'.cpp', na+'/nauty1.a', '-o', wd+'/'+p], check=True)
    subprocess.run(['g++', '-O3', '-std=c++17', HERE+'/enum.cpp', '-o', wd+'/enum'], check=True)
    T = bounds.table([HERE+'/small_certified.csv']); bounds.write(T, wd+'/U.txt'); ls = {k: gen(k, p, wd) for k, p in PATHS.items()}
    for m, n, E, tr, opts in CASES:
        rm, cm, _ = params(m, n, E, getU(T))
        L = subprocess.run([wd+'/enum', str(m), str(n), str(E), str(cm), str(rm), '1', '13', wd+'/U.txt', 'p'], env=dict(os.environ, NOCAP='1'), check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout.splitlines()
        f = wd+'/models'; k = 0; a, b = (n, m) if tr else (m, n)
        with open(f, 'wb') as fh, ProcessPoolExecutor(2) as ex:
            for R in ex.map(work, [(l, m, n, E, T, opts) for l in L], chunksize=4):
                for X in R:
                    k += 1; X = [list(c) for c in zip(*X)] if tr else X
                    fh.write(struct.pack('<%dI' % a, *[sum(v << j for j, v in enumerate(r)) for r in X]))
        q = subprocess.run([wd+'/canon', str(a), str(b), f, ls[a, b, E]], stdout=subprocess.PIPE, text=True).stdout.split('\n')
        print((m, n, E), opts, 'cubes', len(L), 'models', k, '|', ' | '.join(z.split('/')[-1] for z in q if z), flush=True)
