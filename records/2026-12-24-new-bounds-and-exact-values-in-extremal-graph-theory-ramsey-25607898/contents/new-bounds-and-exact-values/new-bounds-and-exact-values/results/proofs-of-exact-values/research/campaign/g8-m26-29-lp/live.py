#!/usr/bin/env python3
"""List, per open pair, the types that survive LP steps, and write the smallest column class (degree != 3) as a job file for bulk.py.
Usage: live.py m n e jobs OUTFILE [pairs]    (planning only; proves nothing)"""
import sys, csv, json, os
from collections import defaultdict
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
import bounds, nbhd_lp as L
from run_rooted import pairs, fmt
m, n, e, J = map(int, sys.argv[1:5])
def go(a):
    line, R, C = a; V, K, h, A = L.model(R, C, m, n, e); nm = {(('row', 'col')[v[0]], v[1], fmt(v[2])): i for i, v in enumerate(V) if v[0] != 'slack'}
    zero = {nm[r['side'], int(r['D']), r['type']] for r in csv.DictReader(open('%s/ad_%d_%d_%d.csv' % (bounds.HERE, m, n, e))) if int(r['pair']) == line}
    G = {}
    for D in set(C):
        ids = [i for i, v in enumerate(V) if v[0] == 1 and v[1] == D and i not in zero]; ch = True
        while ch:
            ch = False
            for i in list(ids):
                c = np.zeros(len(V)); c[i] = -1; r = linprog(c, A_eq=A, b_eq=h, bounds=[(0, 0 if j in zero else None) for j in range(len(V))], method='highs')
                if r.status == 2: return line, {}, 'infeasible'
                if -r.fun < 1 - 1e-6: zero.add(i); ids.remove(i); ch = True
        G[D] = [fmt(V[i][2]) for i in ids]
    return line, G, len(V)
if __name__ == '__main__':
    f = '%s/farkas_%d_%d_%d.jsonl' % (bounds.HERE, m, n, e); done = {json.loads(l)['pair'] for l in open(f)} if os.path.exists(f) else set(); sel = set(map(int, sys.argv[6].split(','))) if len(sys.argv) > 6 else None
    out = open(sys.argv[5], 'w'); T = 0
    with Pool(J) as p:
        for line, G, nv in p.imap(go, [(i, R, C) for i, (R, C) in enumerate(pairs(m, n, e)) if i not in done and (sel is None or i in sel)]):
            print(line, nv, {D: len(g) for D, g in G.items()}, flush=True)
            if G:
                D = min(G, key=lambda D: len(G[D])); T += len(G[D]); out.writelines('%d col %d %s\n' % (line, D, t) for t in G[D])
    print('jobs', T)
