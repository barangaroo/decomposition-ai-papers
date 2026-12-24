#!/usr/bin/env python3
"""Pair 4x18,3x8 with six size-4 columns, root type A = (4,0)(4,0)(4,0)(3,0), split by the arrangement of the other five size-4 lines (conf.py).  See PROOF3.md."""
import itertools, enc4, conf
A = ((4, 0), (4, 0), (4, 0), (3, 0)); R = [4] * 18 + [3] * 8; Y = 6
def confs(): return conf.configs(18, 8, Y)
def name(c): return 'k%d a%s m%s' % (c[0], ''.join(map(str, c[1])), '.'.join(''.join(map(str, s)) + 'd%d' % d for s, d in c[2]))
def hook_for(c, M, cover):
    k, a, S = c; na = k - 1
    def hook(rest, NL, X, _S, P, ge, cl, new, card):
        assert NL == na + len(a); want = [3] * na + list(a); by = {}
        for s, d in S:
            for q in itertools.combinations(s, 2): by[q] = d
        on4 = {}
        for l in range(NL):                                                    # number of points of degree 4 on line l
            for v in rest: z = on4[l, v] = new(); cl.extend([[-z, X[l, v]], [-z, ge[v, 4]], [z, -X[l, v], -ge[v, 4]]])
            card('equals', [on4[l, v] for v in rest], want[l])
        for l, h in itertools.combinations(range(NL), 2):                      # who meets whom, and the degree of the common point
            d = by.get((l - na, h - na)) if l >= na else None
            if d is None: cl.extend([-X[l, v], -X[h, v]] for v in rest)
            else:
                W = []
                for v in rest: w = new(); W.append(w); cl.extend([[-w, X[l, v]], [-w, X[h, v]], [-X[l, v], -X[h, v], ge[v, 4] if d == 4 else -ge[v, 4]]])
                cl.append(W)
        for s, d in S:                                                         # three or more lines through one point
            for l, h, g in itertools.combinations(s, 3): cl.extend([-X[l + na, v], -X[h + na, v], X[g + na, v]] for v in rest)
        if cover:                                                              # every point off a line of type A is joined to a point of it
            for l in range(na):
                for v in rest:
                    W = []
                    for u in rest:
                        if u != v: w = new(); W.append(w); cl.extend([[-w, X[l, u]], [-w, P[u, v]]])
                    cl.append(W + [X[l, v]])
                for r in range(4):
                    W = []
                    for u in rest: w = new(); W.append(w); cl.extend([[-w, X[l, u]], [-w, P[r, u]]])
                    cl.append(W)
    return hook
def build(c, R=R, y=Y, ty=A, units=None, sb=True, cover=True):
    na = c[0] - 1; lab = ['A'] * na + list(range(len(c[1])))
    return enc4.build(R, y, ty, sb, units, lab, hook_for(c, len(R), cover))
if __name__ == '__main__':
    import subprocess, sys, os, time
    from concurrent.futures import ThreadPoolExecutor
    W = os.environ.get('WORK', '/tmp'); CAD = os.path.dirname(os.path.abspath(__file__)) + '/../../../f42-work/bin/cadical'
    def go(c):
        f = '%s/A_%s.cnf' % (W, name(c).replace(' ', '_')); enc4.write(f, *build(c)); t = time.time()
        r = subprocess.run([CAD, '-q', '--unsat', '-t', sys.argv[1], f], capture_output=True).returncode; print(name(c), r, round(time.time() - t, 1), flush=True)
    with ThreadPoolExecutor(int(sys.argv[2])) as p: list(p.map(go, confs()[::-1]))
