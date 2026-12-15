#!/usr/bin/env python3
"""Packaging note: identical to the gate version except that the data directory is
relative and the CaDiCaL check is skipped when python-sat is missing.

Clean-room gate check (written without reading verify.py / verify42.py).

Witness A (68 points): triple (x,y,z) -> (x/30, (6y + z*sqrt11)/30).
  Unit distance <=> (dx)^2 + (6dy + dz sqrt11)^2 = 900
               <=> dx^2 + 36dy^2 + 11dz^2 = 900  and  dy*dz = 0   (sqrt11 irrational).
Witness B (101 points): triple (x,b,c) -> (x/42, (b sqrt3 + c sqrt5)/42).
  Unit distance <=> dx^2 + 3db^2 + 5dc^2 = 1764 and db*dc = 0 (sqrt15 irrational).

Checks: distinct points, edges regenerated over all pairs, supplied 4-colouring proper,
3-colourability decided twice: (i) own DSATUR-free plain backtracking with symmetry
fixing of one edge, (ii) CNF + CaDiCaL via pysat (different solver family).
Also: for A, each supplied 3-colouring of G - v is checked (vertex-criticality).
"""
import json, sys, itertools, os

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'rational-horizontal')


def edges_of(pts, test):
    E = []
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            d = [pts[i][k] - pts[j][k] for k in range(3)]
            if test(*d):
                E.append((i, j))
    return E


def testA(a, b, c):
    return b * c == 0 and a * a + 36 * b * b + 11 * c * c == 900


def testB(a, b, c):
    return b * c == 0 and a * a + 3 * b * b + 5 * c * c == 1764


def proper(E, col):
    return all(col[i] != col[j] for i, j in E)


def three_col_backtrack(n, E):
    adj = [set() for _ in range(n)]
    for i, j in E:
        adj[i].add(j); adj[j].add(i)
    # order: BFS from an edge endpoint, highest degree first
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    col = [-1] * n
    i0, j0 = E[0]
    col[i0], col[j0] = 0, 1  # WLOG by permuting colour names
    rest = [v for v in order if v not in (i0, j0)]
    nodes = [0]

    def pick():
        best, bc = None, None
        for v in rest:
            if col[v] < 0:
                avail = {0, 1, 2} - {col[u] for u in adj[v] if col[u] >= 0}
                if best is None or len(avail) < len(bc):
                    best, bc = v, avail
                    if not avail:
                        break
        return best, bc

    def rec():
        nodes[0] += 1
        v, av = pick()
        if v is None:
            return True
        for c in sorted(av):
            col[v] = c
            if rec():
                return True
        col[v] = -1
        return False

    ok = rec()
    return ok, nodes[0], (list(col) if ok else None)


def three_col_sat(n, E):
    try:
        from pysat.solvers import Cadical153
    except ImportError:
        return None  # optional second check; needs `pip install python-sat`
    var = lambda v, c: 3 * v + c + 1
    s = Cadical153()
    for v in range(n):
        s.add_clause([var(v, c) for c in range(3)])
    for i, j in E:
        for c in range(3):
            s.add_clause([-var(i, c), -var(j, c)])
    i0, j0 = E[0]
    s.add_clause([var(i0, 0)]); s.add_clause([var(j0, 1)])
    r = s.solve()
    s.delete()
    return r


def triangles(n, E):
    adj = [set() for _ in range(n)]
    for i, j in E:
        adj[i].add(j); adj[j].add(i)
    return sum(1 for i, j in E for k in adj[i] & adj[j] if k > j)


def run(name, pts, test, col4, crit=None):
    pts = [tuple(p) for p in pts]
    n = len(pts)
    assert len(set(pts)) == n, 'repeated point'
    E = edges_of(pts, test)
    print(f'[{name}] vertices={n} edges={len(E)} triangles={triangles(n, E)}')
    assert set(col4) <= {0, 1, 2, 3} and len(col4) == n
    assert proper(E, col4); print(f'[{name}] supplied 4-colouring proper: True')
    ok, nodes, _ = three_col_backtrack(n, E)
    print(f'[{name}] 3-colourable by own backtracking: {ok} (nodes {nodes})')
    sat = three_col_sat(n, E)
    print(f'[{name}] 3-colourable by CaDiCaL: {sat}' if sat is not None else f'[{name}] CaDiCaL check skipped (python-sat not installed)')
    assert not ok and sat is not True
    if crit is not None:
        good = 0
        for v in range(n):
            s = crit[v]
            assert len(s) == n and s[v] == '-'
            c = [int(ch) if ch != '-' else -1 for ch in s]
            assert all(x in (0, 1, 2) for k, x in enumerate(c) if k != v)
            assert all(c[i] != c[j] for i, j in E if v not in (i, j))
            good += 1
        print(f'[{name}] vertex-critical: {good}/{n} deletion 3-colourings proper')
        # also: independently confirm each G-v is 3-colourable by own search
        for v in range(n):
            keep = [u for u in range(n) if u != v]
            idx = {u: k for k, u in enumerate(keep)}
            E2 = [(idx[i], idx[j]) for i, j in E if v not in (i, j)]
            assert three_col_backtrack(n - 1, E2)[0]
        print(f'[{name}] own search also finds a 3-colouring of every G-v')
    return n, len(E)


if __name__ == '__main__':
    W = json.load(open(os.path.join(HERE, 'witness.json')))
    assert W['denominator'] == 30
    run('68-pt  L(1,11) d=30', W['points'], testA, W['four_colouring'], W['three_colours_after_deletion'])
    P = json.load(open(os.path.join(HERE, 'distance-42-points.json')))
    C = json.load(open(os.path.join(HERE, 'distance-42-colours.json')))
    run('101-pt Z x (sqrt3 Z + sqrt5 Z) d=42', P, testB, C)
    # also check the stated explicit 4-colouring rule of the whole lattice at d=42 on all possible steps
    steps = [(a, b, c) for a in range(-42, 43) for b in range(-25, 26) for c in range(-19, 20) if testB(a, b, c)]
    f = lambda x, b, c: (x % 2, ((x + b + c) // 2) % 2)
    bad = 0
    for (a, b, c) in steps:
        for x in range(4):
            for bb in range(4):
                for cc in range(4):
                    if f(x, bb, cc) == f(x + a, bb + b, cc + c):
                        bad += 1
    print(f'[lattice rule d=42] {len(steps)} unit steps; rule (x mod 2, floor((x+b+c)/2) mod 2) violations: {bad}')
    assert bad == 0
    print('ALL LATTICE-WITNESS CHECKS PASS')
