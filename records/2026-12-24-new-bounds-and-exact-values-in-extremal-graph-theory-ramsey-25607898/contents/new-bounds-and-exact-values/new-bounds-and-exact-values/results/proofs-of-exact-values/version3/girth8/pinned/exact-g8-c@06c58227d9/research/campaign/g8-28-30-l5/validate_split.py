#!/usr/bin/env python3
"""Tests of rooted_full.build with fixed column degrees and reach constraints.
A (planted): known girth-8 graphs (both orientations, small columns and rows deleted) whose column degrees are only 3 and 4 or a sub-range k,k+1: for random root rows, the CNF of the root's type and
  the true column degrees is SAT.   B (equivalence): on random small pairs, rooted.build is SAT iff some assignment of column degrees makes rooted_full.build SAT.
Usage: validate_split.py SEED SECONDS"""
import atexit, csv, importlib.util, itertools, os, random, sys, time
from collections import Counter
from pysat.solvers import Glucose4
import bounds, rooted, rooted_full
HERE = bounds.HERE; G8C = HERE + '/../g8-c'; BASE = HERE + '/../../results/bipartite-girth8-rect/'
sys.path.append(G8C); _s = importlib.util.spec_from_file_location('g8cval', G8C + '/validate.py'); gv = importlib.util.module_from_spec(_s); _s.loader.exec_module(gv)
TAB = [(int(r['m']), int(r['n']), r['cert']) for r in csv.DictReader(open(BASE + 'exact_table.csv')) if int(r['m']) >= 8 and int(r['n']) <= 30]
def sat(cl, budget=150000):
    """True / False, or None if undecided within the conflict budget"""
    with Glucose4(bootstrap_with=cl) as s: s.conf_budget(budget); return s.solve_limited()
def layout_deg(D, ty, rows, M, cd, root):
    """column degrees in the layout order for a graph M (row -> set of columns) and one consistent naming of the tree"""
    o = []
    for j, rs in rows:
        for i in rs: o += sorted((cd[c] for c in M[i] - {j}), reverse=True)
    seen = set(M[root]) | {c for _, rs in rows for i in rs for c in M[i]}
    return o + sorted((cd[c] for c in range(len(cd)) if c not in seen), reverse=True)
def grow(m, tries):
    """random girth-8 graph with column sizes 3 and 4: rows as sets of columns"""
    M = [set() for _ in range(m)]; n = 0; adj = [set() for _ in range(m)]
    for _ in range(tries):
        c = random.sample(range(m), random.choice((3, 3, 4)))
        if any(b in adj[a] for a, b in itertools.combinations(c, 2)) or any(adj[a] & adj[b] for a, b in itertools.combinations(c, 2)): continue
        for a in c: M[a].add(n); adj[a] |= set(c) - {a}
        n += 1
    keep = [r for r in M if r]; return keep, n
def main(seed, sec):
    random.seed(seed); t0 = time.time(); st = Counter(); atexit.register(lambda: print('counts', seed, dict(st)))
    while time.time() - t0 < sec * .6:
        if random.random() < .15:
            m, n, c = random.choice(TAB); E = gv.load(BASE + 'certs/' + os.path.basename(c), m, n)
            if random.random() < .5: E = {(b, a) for a, b in E}
            b = Counter(y for _, y in E); E = {(x, y) for x, y in E if b[y] in (3, 4)}
            if not E: continue
            Q = sorted({y for _, y in E}); M = [{Q.index(y) for x, y in E if x == p} for p in sorted({x for x, _ in E})]; n = len(Q); real = True
        else: M, n = grow(random.randint(10, 20), random.choice((30, 100, 400))); real = False
        m = len(M); cd = [sum(j in r for r in M) for j in range(n)]; R = [len(r) for r in M]; e = sum(R)
        if set(cd) != {3, 4} or m < 6 or n < 5: continue
        rq = bounds.table(m, n, e) if n + m < 70 else [[0] * n for _ in range(m)]
        for root in random.sample(range(m), min(4, m)):
            D = R[root]
            if D < 2: continue
            kd = lambda i, j: [-x for x in sorted((cd[c] for c in M[i] - {j}), reverse=True)]
            rows = [(j, sorted((i for i in range(m) if j in M[i] and i != root), key=lambda i: (R[i], kd(i, j)))) for j in M[root]]
            rows.sort(key=lambda t: (cd[t[0]], tuple(R[i] for i in t[1]), [kd(i, t[0]) for i in t[1]])); ty = tuple((cd[j], tuple(R[i] for i in rs)) for j, rs in rows)
            if len(rooted.types.__code__.co_varnames) and m < 24: assert ty in set(rooted.types(R, cd, D, m, n, rq)), 'type missing'
            o = layout_deg(D, ty, rows, M, cd, root)
            z = sat(rooted_full.build(sorted(R), sorted(cd), D, ty, rq, blk=True, cd={D + i: v for i, v in enumerate(o)})[1])
            assert z is not False, ('planted UNSAT', m, n, e, ty, o)
            if z is None: st['planted undecided'] += 1; continue
            st['planted SAT', 'table graph' if real else 'grown'] += 1; st['4-columns outside root >= 2'] += sum(v == 4 for v in o) >= 2
    while time.time() - t0 < sec:
        m, n = random.randint(9, 14), random.randint(4, 7); C = sorted(random.choice((3, 3, 3, 4)) for _ in range(n)); e = sum(C)
        if not m < e <= 3 * m: continue
        R = [1] * m
        for _ in range(e - m):
            i = random.choice([i for i in range(m) if R[i] < 4]); R[i] += 1
        R.sort(); D = random.choice([r for r in R if r >= 2]); rq = [[0] * (n + 2) for _ in range(m + 2)]; T = rooted.types(R, C, D, m, n, rq)
        if not T or min(C) == max(C) or max(R) > n - D: continue      # an outer row must fit into the non-root columns
        ty = random.choice(T); base = sat(rooted.build(R, C, D, ty, rq, blk=True)[1]); K = n - D; f = Counter(C)[4] - sum(k == 4 for k, _ in ty)
        kids = [d - 1 for _, t in ty for d in t]; blocks = kids + [K - sum(kids)]; any_ = False
        for v in itertools.product(*(range(b + 1) for b in blocks)):
            if sum(v) != f: continue
            o = [x for b, q in zip(blocks, v) for x in [4] * q + [3] * (b - q)]
            z = sat(rooted_full.build(R, C, D, ty, rq, blk=True, cd={D + i: x for i, x in enumerate(o)})[1])
            if z: any_ = True; break
            if z is None: any_ = None
        if base is None or any_ is None: st['equiv undecided'] += 1; continue
        assert base == any_, ('mismatch', R, C, D, ty, base, any_); st['equiv', base] += 1
    print('finished', dict(st))
if __name__ == '__main__': main(int(sys.argv[1]), float(sys.argv[2]))
