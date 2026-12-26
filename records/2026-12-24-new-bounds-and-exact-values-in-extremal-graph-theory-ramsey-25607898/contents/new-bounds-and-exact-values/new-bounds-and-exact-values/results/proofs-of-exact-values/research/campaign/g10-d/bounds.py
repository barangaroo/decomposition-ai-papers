#!/usr/bin/env python3
"""Table U(a,b) of proved upper bounds on ex(a,b;{C4,C6,C8}), each entry with its provenance.
Rules (README "Bounds"):
  V  verified by cake_lpr in a ledger (research/results/bipartite-girth10-rect or certified.csv here)
  F  a<=4: the graph is a forest, <= a+b-1;   a=0: 0
  S  Lemma S: ex(a,b0)<=u with u<=2*b0-1 implies ex(a,b)<=u+b-b0 for b>=b0 (base verified)
  D  one min-degree deletion from a V or S entry
  P  pendant vertex: ex(a,b)+1 <= ex(a,b+1), from any entry above
  X  (21,22)<=58, written out in README
usage: bounds.py out.txt cells.csv...   (cells.csv: extra ledgers with columns m,n,ex,verdict)"""
import csv, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
P = os.path.join(HERE, '../../results/bipartite-girth10-rect/')


def verified(extra=()):
    v = {}
    for f in [P+'certified_upper.csv', P+'certify/aux_certified.csv'] + list(extra):
        for r in csv.DictReader(open(f)):
            if (r.get('cake_lpr_verdict') or r.get('verdict')).strip() != 's VERIFIED UNSAT': continue
            v[int(r['m']), int(r['n'])] = (int(r['ex']), 'V:' + os.path.basename(f))
    return v


def onestep(k, w):
    a, b = k; best = None
    for s, nb in ((b, (a, b-1)), (a, (a-1, b))):
        nb = (min(nb), max(nb))
        if nb in w:
            u = w[nb][0]; e = u
            while (e+1) - (e+1)//s <= u: e += 1      # largest e with e-floor(e/s) <= u
            if best is None or e < best[0]: best = (e, 'D:ex(%d;%d)<=%d[%s]' % (nb + (u, w[nb][1])))
    return best


def table(extra=(), N=33):
    v = verified(extra); w = dict(v)
    for a in range(5, 25):
        for b0 in range(a, N):
            if (a, b0) in v and v[a, b0][0] <= 2*b0 - 1:
                for b in range(b0+1, N):
                    c = (v[a, b0][0] + b - b0, 'S:ex(%d;%d)<=%d' % (a, b0, v[a, b0][0]))
                    if (a, b) not in w or c[0] < w[a, b][0]: w[a, b] = c
    U = {}
    for a in range(0, 25):
        for b in range(a, N):
            if a == 0: U[a, b] = (0, 'F'); continue
            if a <= 4: U[a, b] = (a+b-1, 'F'); continue
            c = [x for x in (w.get((a, b)), onestep((a, b), w)) if x]
            if (a, b) == (21, 22): c.append((58, 'X'))
            if c: U[a, b] = min(c, key=lambda t: (t[0], t[1][0] != 'V'))
    # P (pendant vertex): ex(a,b) <= ex(a,b+1)-1 and ex(a,b) <= ex(a+1,b)-1 for a,b >= 1
    for t in range(60, 1, -1):
        for a in range(1, 25):
            b = t - a
            if not a <= b < N: continue
            for k in ((a, b+1), (min(a+1, b), max(a+1, b))):
                if k in U and ((a, b) not in U or U[k][0]-1 < U[a, b][0]): U[a, b] = (U[k][0]-1, 'P:ex(%d;%d)<=%d[%s]' % (k + U[k]))
    return U


def write(U, path):
    with open(path, 'w') as f:
        for a in range(0, 25):
            for b in range(a, 33): f.write('%d %d %d\n' % (a, b, U.get((a, b), (999,))[0]))   # 999: no bound claimed


if __name__ == '__main__':
    U = table(sys.argv[2:]); write(U, sys.argv[1])
    for k in sorted(U): print(*k, *U[k])
