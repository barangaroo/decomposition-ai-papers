#!/usr/bin/env python3
"""Tests of shapes.py and encode_root.py.   validate.py MODE SEED

real SEED   : subgraphs of certificate graphs with the required minimum degrees (r2,c2 in {0,1}).  The root and the
              labelling are chosen as in Lemma 3; the case must be listed by cases(), and the CNF without the
              ordering clauses must accept exactly that labelled graph.  Then the swaps of Lemma 5 are applied
              until none improves the free part, and the CNF WITH the ordering clauses must accept the result,
              as must exactly one sub-case of Lemma 6.
exist SEED  : for small (M,N,E,r2,c2): some listed case is SAT  <=>  g8-b's encoder (encode_type.py) is SAT
              for some column type with the same degree conditions.  SAT models are checked by BFS.
"""
import glob
import itertools
import os
import random
import re
import sys
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
import encode_type
import shapes as sh
from encode_root import build, fix_first_leaf, girth_part, layout, show, split_rows, wt


def girth_ok(m, n, ones):
    """no 4- or 6-cycle, by BFS from every row"""
    adj = {v: set() for v in range(m + n)}
    for a, j in ones:
        adj[a].add(m + j)
        adj[m + j].add(a)
    for s in range(m):
        dist, par, todo = {s: 0}, {s: None}, [s]
        for v in todo:
            for w in adj[v]:
                if w not in dist:
                    dist[w], par[w] = dist[v] + 1, v
                    todo.append(w)
                elif par[v] != w and dist[v] + dist[w] + 1 < 8:
                    return False
    return True


def solver(m, n, enc):
    s = Solver('cadical153', bootstrap_with=girth_part(m, n)[0])
    s.append_formula(enc.cl)
    return s


def canonical(m, n, cols):
    """case and labelling of the graph as in Lemma 3: (shape, sizes, row order, column order)"""
    thru = [[j for j in range(n) if a in cols[j]] for a in range(m)]
    w = [sum(len(cols[k]) - 1 for a in cols[j] for k in thru[a] if k != j) for j in range(n)]
    root = min(range(n), key=lambda j: (-w[j], len(cols[j])))
    rows = []
    for a in cols[root]:
        kids = sorted((k for k in thru[a] if k != root), key=lambda k: -len(cols[k]))
        rows.append((tuple(len(cols[k]) for k in kids), a, kids))
    rows.sort(key=lambda t: t[0], reverse=True)
    order_r, order_c = [r[1] for r in rows], [root]
    for _, a, kids in rows:
        for k in kids:
            order_c.append(k)
            order_r += sorted(cols[k] - {a})
    assert len(set(order_r)) == len(order_r)
    order_r += [a for a in range(m) if a not in order_r]
    free = sorted((j for j in range(n) if j not in order_c), key=lambda j: -len(cols[j]))
    return tuple(r[0] for r in rows), tuple(len(cols[j]) for j in free), order_r, order_c + free


CERTS = sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                      '../../results/bipartite-girth8-rect/certs/*_m*_n*_e*.g6')))


def random_graph(rng):
    """a certificate graph, possibly transposed, minus random vertices and edges, then pruned"""
    f = rng.choice(CERTS)
    M0, N0 = map(int, re.search(r'_m(\d+)_n(\d+)_', f).groups())
    d = [ord(ch) - 63 for ch in open(f).read().split()[0]]
    bits = [(v >> (5 - i)) & 1 for v in d[1:] for i in range(6)]
    adj, k = [set() for _ in range(d[0])], 0
    for v in range(1, d[0]):
        for u in range(v):
            if bits[k]:
                adj[u].add(v)
                adj[v].add(u)
            k += 1
    side, comps = {}, []
    for s in range(d[0]):
        if s not in side:
            side[s], todo = 0, [s]
            for v in todo:
                for w in adj[v]:
                    if w not in side:
                        side[w] = 1 - side[v]
                        todo.append(w)
            comps.append(todo)
    for flip in itertools.product((0, 1), repeat=len(comps)):
        A = [v for c, z in zip(comps, flip) for v in c if side[v] == z]
        if len(A) == M0:
            break
    B = [v for v in range(d[0]) if v not in A]
    if rng.random() < .5:
        A, B = B, A
    A = rng.sample(A, len(A) - rng.choice((0, 0, 1, 2)))
    B = rng.sample(B, len(B) - rng.choice((0, 0, 1, 2)))
    m, n = len(A), len(B)
    cols = [{a for a in range(m) if A[a] in adj[b]} for b in B]
    for _ in range(rng.choice((0, 0, 1, 2, 4))):
        j = rng.randrange(n)
        if cols[j]:
            cols[j].discard(rng.choice(sorted(cols[j])))
    thru = [{j for j in range(n) if a in cols[j]} for a in range(m)]
    R, C = set(range(m)), set(range(n))
    while True:                                        # keep at most one degree-2 row and column
        lr = [a for a in R if len(thru[a] & C) < 3]
        lc = [j for j in C if len(cols[j] & R) < 3]
        if len(lr) <= 1 and len(lc) <= 1 and all(len(thru[a] & C) == 2 for a in lr) \
                and all(len(cols[j] & R) == 2 for j in lc):
            break
        if len(lr) > 1 or (lr and len(thru[lr[0]] & C) < 2):
            R.discard(min(lr, key=lambda a: len(thru[a] & C)))
        elif lc:
            C.discard(min(lc, key=lambda j: len(cols[j] & R)))
        if not R or not C:
            return 0, 0, [], 0, 0
    ri = {a: i for i, a in enumerate(sorted(R))}
    return len(R), len(C), [{ri[a] for a in cols[j] & R} for j in sorted(C)], len(lr), len(lc)


def check_real(m, n, cols, r2, c2):
    E = sum(map(len, cols))
    assert girth_ok(m, n, [(a, j) for j in range(n) for a in cols[j]])
    shape, sizes, ro, co = canonical(m, n, cols)
    # the listed cases are shapes() x size_types() filtered by shape_base and sizes_ok; test each part
    base = sh.shape_base(m, n, E, r2, c2, shape)
    assert base is not None and sh.sizes_ok(m, n, r2, c2, shape, base, sizes), ('case dropped', m, n, cols)
    lower, upper = sh.sum_bounds(m, n, r2, c2, shape, base, sizes)
    total = sum((len(c) - 1) * (sum(a in d for d in cols) - 1) for c in cols for a in c)
    assert lower <= total <= upper, ('Lemma 4(c) fails', lower, total, upper, m, n, cols)
    kc, kr = sh.max_degree(m, r2, c2), sh.max_degree(n, c2, r2)
    assert max(map(len, cols)) <= kc and max(sum(a in c for c in cols) for a in range(m)) <= kr
    if m <= 27:
        assert shape in set(sh.shapes(m, n, r2, c2)), ('shape missing', m, n, cols)
    if m <= 22:
        assert (shape, sizes) in set(sh.cases(m, n, E, r2, c2)), ('case missing', m, n, cols)
    enc, x = build(m, n, E, r2, c2, shape, sizes, order=False)
    with solver(m, n, enc) as s:
        fixed = [x[i][j] if ro[i] in cols[co[j]] else -x[i][j] for i in range(m) for j in range(n)]
        assert s.solve(assumptions=fixed), ('CNF rejects a real graph', m, n, cols)
    ro, co = improve(m, n, cols, shape, sizes, ro, co)
    enc, x = build(m, n, E, r2, c2, shape, sizes)
    with solver(m, n, enc) as s:
        fixed = [x[i][j] if ro[i] in cols[co[j]] else -x[i][j] for i in range(m) for j in range(n)]
        assert s.solve(assumptions=fixed), ('ordering clauses reject the maximal labelling', m, n, cols)
    # Lemma 6: this labelling lies in exactly one listed sub-case, and the CNF of that sub-case accepts it
    hits = 0
    for t in split_rows(n, r2, c2, shape, sizes):
        e2, x2 = build(m, n, E, r2, c2, shape, sizes)
        fix_first_leaf(e2, x2, shape, sizes, t)
        with solver(m, n, e2) as s:
            hits += s.solve(assumptions=fixed)
    assert hits == 1, ('sub-cases', hits, m, n, cols)


def improve(m, n, cols, shape, sizes, ro, co):
    """apply the admissible swaps of Lemma 5 until none makes the free part lexicographically larger"""
    _, leaves, used, free = layout(shape)
    moves = []                                        # (row blocks to swap, column pairs to swap)
    for cls in leaves + [list(range(used, m))]:
        moves += [(([a], [b]), []) for a, b in zip(cls, cls[1:])]
    moves += [(None, [(j, j + 1)]) for j in range(free, n - 1) if sizes[j - free] == sizes[j - free + 1]]
    c, blocks = 0, []
    for t in shape:
        blocks.append(list(range(c, c + len(t))))
        c += len(t)
    for t, bl in zip(shape, blocks):
        for p in range(len(t) - 1):
            if t[p] == t[p + 1]:
                moves.append(((leaves[bl[p]], leaves[bl[p + 1]]), [(bl[p] + 1, bl[p + 1] + 1)]))
    for i in range(len(shape) - 1):
        if shape[i] == shape[i + 1]:
            rows = [[k] + sum((leaves[c] for c in blocks[k]), []) for k in (i, i + 1)]
            moves.append((rows, [(p + 1, q + 1) for p, q in zip(blocks[i], blocks[i + 1])]))

    def key(ro, co):
        return [ro[a] in cols[co[j]] for a in range(m) for j in range(free, n)]
    best, again = key(ro, co), True
    while again:
        again = False
        for rows, cs in moves:
            r, c = list(ro), list(co)
            for p, q in zip(*rows) if rows else []:
                r[p], r[q] = r[q], r[p]
            for p, q in cs:
                c[p], c[q] = c[q], c[p]
            k = key(r, c)
            if k > best:
                ro, co, best, again = r, c, k, True
    return ro, co


def exists_new(m, n, E, r2, c2):
    for shape, sizes in sh.cases(m, n, E, r2, c2):
        enc, x = build(m, n, E, r2, c2, shape, sizes)
        with solver(m, n, enc) as s:
            if s.solve():
                pos = {v for v in s.get_model() if v > 0}
                ones = [(a, j) for a in range(m) for j in range(n) if x[a][j] in pos]
                assert len(ones) == E and girth_ok(m, n, ones)
                return True
    return False


def exists_old(m, n, E, r2, c2):
    for q in sh.size_types(n, E, 2 if c2 else 3, m):
        if q.count(2) > c2:
            continue
        top, cl = encode_type.build(m, n, list(q), rowmin=2 if r2 else 3)
        if r2:
            flags = []
            for i in range(m):
                top += 1
                flags.append(top)
                e = CardEnc.atleast(lits=[i * n + j + 1 for j in range(n)] + [top], bound=3, top_id=top,
                                    encoding=EncType.seqcounter)
                top = max(top, e.nv)
                cl += e.clauses
            cl += [[-f, -g] for f, g in itertools.combinations(flags, 2)]
        with Solver('cadical153', bootstrap_with=cl) as s:
            if s.solve():
                return True
    return False


if __name__ == '__main__':
    mode, seed = sys.argv[1], int(sys.argv[2])
    rng = random.Random(seed)
    if mode == 'real':
        seen = {}
        while sum(seen.values()) < 25:
            m, n, cols, lr, lc = random_graph(rng)
            if min(m, n) < 8:
                continue
            check_real(m, n, cols, lr, lc)
            seen[lr, lc] = seen.get((lr, lc), 0) + 1
            print((m, n, sum(map(len, cols))), 'r2,c2 =', (lr, lc), 'ok', flush=True)
        print('real seed=%d: %d graphs, by (degree-2 rows, columns): %s, all accepted' % (seed, sum(seen.values()), seen))
    else:
        jobs = [(m, n, E, r2, c2) for m in range(12, 18) for n in range(12, 18) for r2 in (0, 1) for c2 in (0, 1)
                for E in range(max(3 * m - r2, 3 * n - c2), max(3 * m - r2, 3 * n - c2) + 3)][seed::12]
        cnt = {True: 0, False: 0}
        for j in jobs:
            a, b = exists_new(*j), exists_old(*j)
            assert a == b, (j, a, b)
            cnt[a] += 1
            print(j, 'SAT' if a else 'UNSAT', flush=True)
        print('exist part %d: %d SAT, %d UNSAT, all agree' % (seed, cnt[True], cnt[False]))
