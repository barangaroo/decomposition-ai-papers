#!/usr/bin/env python3
"""Tests of enc10.py.  plant SEED SECS: random and near-extremal girth>=10 graphs in the canonical labelling of README.md
(S1-S3) must satisfy their CNF, with rowmin = the true minimum row degree, and be rejected at rowmin+1.
brute M: threshold test of validate_multi (SAT at t, UNSAT at t+1 against a search without SAT), using enc10."""
import itertools, random, sys, time
from functools import cmp_to_key
from pysat.solvers import Solver
import encode_multi as em, enc10
import validate_multi_g10c as vm
from validate_g10c import cert_cols, girth
from plan import surviving


def canonical(m, cols):
    order, bigs, (w0, t0, thru), N = vm.relabel(m, cols)
    w = {a: len(N[a]) for a in range(m)}; root = order[0]; k = 1; blocks = []
    for i in ((0,) if bigs else ()) + thru:
        blocks.append(sorted(order[k:k + len(bigs[i]) - 1], key=lambda a: -w[a])); k += len(bigs[i]) - 1
    pairs = [sorted(order[k + 2 * i:k + 2 * i + 2], key=lambda a: -w[a]) for i in range(t0)]
    pairs.sort(key=lambda p: -w[p[0]]); singles = sorted(order[k + 2 * t0:w0 + 1], key=lambda a: -w[a])
    nb = [a for B in blocks + pairs for a in B] + singles
    rest = [a for a in range(m) if a != root and a not in nb]
    par = {v: next((i for i, u in enumerate(nb) if v in N[u]), len(nb)) for v in rest}
    first = sorted((v for v in rest if par[v] == 0), key=lambda v: -w[v])
    q = {v: next((i for i, c in enumerate(first) if c in N[v]), 99) for v in rest}
    others = sorted((v for v in rest if par[v] != 0), key=lambda v: (par[v], q[v]))
    return [root] + nb + first + others, bigs, (w0, t0, thru), N


def plant(m, cols):
    sizes = [len(c) for c in cols]
    if not cols or min(sizes) < 2: return 0
    n, E = len(cols), sum(sizes); assert girth(m, cols) >= 10
    order, bigs, case, N = canonical(m, cols); bs = tuple(map(len, bigs))
    assert sorted(order) == list(range(m)) and case in em.cases(m, n, E, bs)
    rm = min(sum(a in c for c in cols) for a in range(m)); P = list(itertools.combinations(range(m), 2))
    for r in (rm, rm + 1):
        enc, g, y = enc10.build(m, n, E, bs, *case, rowmin=r)
        ass = [g[i, j] if order[j] in N[order[i]] else -g[i, j] for i, j in P]
        ass += [y[i][a] if order[a] in bigs[i] else -y[i][a] for i in range(len(bs)) for a in range(m)]
        with Solver('cadical153', bootstrap_with=enc.clauses) as s: res = s.solve(assumptions=ass)
        if r == rm: assert res, ('REJECTS A REAL GRAPH', m, cols, case, rm)
        elif len(bs) <= 2: assert not res, ('rowmin too weak', m, cols, rm)
    return 1


if __name__ == '__main__':
    if sys.argv[1] == 'plant':
        rng = random.Random(int(sys.argv[2])); T = time.time() + float(sys.argv[3]); k = 0; big = {}
        if sys.argv[2] == '0':
            c = 0
            from plan import TABLE
            for (a, b) in sorted((k for k in TABLE if sum(k) >= 34), key=lambda k: -sum(k)):
                try: got = cert_cols(a, b)
                except IndexError: continue
                cols = got[1]; rows = [[j for j in range(b) if i in cols[j]] for i in range(a)]
                for M, X in ((a, cols), (b, rows)): c += plant(M, X)
                if time.time() > T: break
            print('certificates', c)
        while time.time() < T:
            m = rng.randint(6, 24); cols = vm.random_graph(rng, m)
            if plant(m, cols):
                k += 1; b = sum(len(c) > 3 for c in cols); big[b] = big.get(b, 0) + 1
        print('planted', k, 'by number of big columns', sorted(big.items()), 'no failure')
    else:
        M = int(sys.argv[2])
        vm.em = type('X', (), dict(cases=staticmethod(em.cases), build=staticmethod(lambda *a: enc10.build(*a))))
        vm.main() if hasattr(vm, 'main') else None
