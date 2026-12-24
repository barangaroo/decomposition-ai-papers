#!/usr/bin/env python3
"""Validation of cases.py + encode_block.py (pysat answers).
A: for table cells with m<=9: at e=ex some case is SAT (model re-checked), at e=ex+1 every case is UNSAT (assuming smaller table values).
C: planted known graphs (extremal, and with 1 or 2 edges removed): every admissible root's type is listed, its full degree cube survives
   Lemmas E-G, and its CNF with that cube is SAT.   Usage: validate.py A | C | S | G | W"""
import sys, os, itertools, random
from collections import Counter
from pysat.solvers import Cadical153
from cases import Cell
from bounds import TABLE
import csv
import numpy as np
from encode_block import build, layout
G8C = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../g8-c")
CERTS = os.path.join(G8C, "../../results/bipartite-girth8-rect/")


def ok(M):
    for a, b in itertools.combinations(M, 2):
        if len(a & b) > 1: return False
    for a, b, c in itertools.combinations(M, 3):
        if a & b and b & c and a & c and not a & b & c: return False
    return True


def solve(cell, D, r, t):
    top, cl, x = build(cell.m, D, r, t, cell.low(D), (), cell.pair_cuts(D))
    with Cadical153(bootstrap_with=cl) as s:
        if not s.solve(): return None
        mod = set(v for v in s.get_model() if v > 0)
    M = [frozenset(j for j in range(cell.n) if x[a][j] in mod) for a in range(cell.m)]
    assert ok(M) and sorted((sum(j in a for a in M) for j in range(cell.n)), reverse=True) == list(D)
    return M


def types_of(M, n, root):
    cols = [[a for a in range(len(M)) if j in M[a]] for j in range(n)]
    out = set()
    for j in range(n):
        if len(cols[j]) == root:
            out.add(tuple(sorted((tuple(sorted((len(cols[i]) for i in M[a] if i != j), reverse=True)) for a in cols[j]), reverse=True)))
    return tuple(sorted(map(len, cols), reverse=True)), out


def A():
    for (m, n), ex in sorted(TABLE.items(), key=lambda t: sum(t[0])):
        if m > 9 or m < 5: continue
        for e in (ex, ex + 1):
            c = Cell(m, n, e); res = []; k = 0
            for case in c.all():
                k += 1; res.append(solve(c, *case) is not None)
                if res[-1]: break
            assert any(res) == (e == ex), (m, n, e)
            print("A", m, n, e, "cases tried", k, "SAT" if any(res) else "UNSAT", flush=True)


def load(m, n):
    sys.path.insert(1, G8C)
    import importlib.util
    sp = importlib.util.spec_from_file_location("g8cval", G8C + "/validate.py"); md = importlib.util.module_from_spec(sp); sp.loader.exec_module(md)
    row = [r for r in csv.DictReader(open(CERTS + "exact_table.csv")) if (int(r["m"]), int(r["n"])) == (m, n)][0]
    return md.load(CERTS + "certs/" + os.path.basename(row["cert"]), m, n)


def full_cubes(M, n, k):
    """from the definitions: for every admissible root block (size k, largest degree sum) its type and full degree cube"""
    m = len(M); cols = [[a for a in range(m) if j in M[a]] for j in range(n)]; d = [len(a) for a in M]
    R = [j for j in range(n) if len(cols[j]) == k]
    W = max(sum(d[a] for a in cols[j]) for j in R); R = [j for j in R if sum(d[a] for a in cols[j]) == W]
    for r in R:
        q = []
        for a in cols[r]:
            bl = [(len(cols[j]), tuple(sorted((d[b] for b in cols[j] if b != a), reverse=True))) for j in M[a] if j != r]
            bl.sort(reverse=True); q.append((tuple(s for s, _ in bl), tuple(v for _, v in bl)))
        q.sort(reverse=True)
        seen = set(cols[r]) | {b for a in cols[r] for j in M[a] for b in cols[j]}
        yield k, tuple(t for t, _ in q), tuple(x for _, v in q for w in v for x in w) + tuple(sorted((d[a] for a in range(m) if a not in seen), reverse=True))


def C():
    cnt = listed = 0; random.seed(5)
    for m, n in ((8, 13), (9, 14), (10, 14), (11, 14), (12, 14), (13, 15), (14, 18), (15, 20), (16, 20), (17, 24), (18, 24), (18, 27), (19, 26), (20, 26), (21, 28), (22, 30), (22, 31), (23, 31), (23, 32), (24, 32), (26, 32), (26, 34)):
        E0 = sorted(load(m, n))
        for drop in (0, 0, 1, 2):
            E = random.sample(E0, len(E0) - drop); M = [frozenset(j for a, j in E if a == i) for i in range(m)]
            sz = [sum(j in a for a in M) for j in range(n)]; D = tuple(sorted(sz, reverse=True))
            if min(D) < 2 or min(map(len, M)) < 1: continue
            c = Cell(m, n, len(E)); r = c.root(D); assert D in set(c.block_seqs())
            got = list(full_cubes(M, n, r)); random.shuffle(got)
            for k, t, q in got[:6]:
                assert t in set(c.types(D, r)), (m, n, t)
                z = layout(m, D, r, t)[2] - r
                assert q[:z] in set(c.cubes(D, r, t, q[:max(z - 2, 0)], z)) and list(c.cubes(D, r, t, (), 0)), (m, n, t, q)
                if z < len(q): assert q in set(c.zcubes(D, r, t, q[:z])), (m, n, t, q)
                listed += 1
                if m > 24: continue                   # finding the graph again takes too long; list membership only
                top, cl, x = build(m, D, r, t, c.low(D), q, c.pair_cuts(D))
                with Cadical153(bootstrap_with=cl) as s: assert s.solve(), (m, n, t, q)
                cnt += 1
        print("C", m, n, "ok; cubes listed", listed, "of these solved SAT", cnt, flush=True)
    print("C planted full cubes: listed", listed, "SAT", cnt)


def S(limit=70):
    """S6 and Lemma P: on random small symmetric cubes the answers without S6, with S6, and as a union over pair positions agree"""
    import time, encode_block as eb
    from collections import Counter as Ct
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); t0 = time.time(); stat = Ct(); real = eb.symmetric
    while time.time() - t0 < limit:
        k = random.choice((2, 2, 3)); t = random.choice((1, 2)) if k == 3 else random.choice((2, 2, 3)); s = 3
        l2 = k * t * (s - 1); z = random.randint(1, 4); m = k + l2 + z; q = random.choice((2, 2, 3))
        inc = l2 * (q - 1); zd = sorted((random.randint(1, 4) for _ in range(z)), reverse=True); tot = inc + sum(zd)
        pair = random.random() < .7; tr = tot - 2 * pair
        if tr < 0 or tr % 3: continue
        D = tuple(sorted([k] + [3] * (k * t) + [3] * (tr // 3) + [2] * pair, reverse=True)); types = ((3,) * t,) * k
        cube = (q,) * l2 + tuple(zd); low = {a: 0 for a in set(D) | {0}}
        if not real(m, D, k, types, cube): continue

        def ans(c):
            top, cl, _ = eb.build(m, D, k, types, low, c)
            with Cadical153(bootstrap_with=cl) as so: return so.solve()
        eb.symmetric = lambda *a: False
        a0 = ans(cube); eb.symmetric = real; a1 = ans(cube); assert a0 == a1, (m, D, k, types, cube, a0, a1)
        a2 = None
        if pair and k != 2 or pair and k == 2:
            zs = k + l2; own = {r: (r - k) // (t * 2) for r in range(k, zs)}
            W = k == 2 and 2 * (t + 1); P = [(u, v) for u in range(k, m) for v in range(u + 1, m) if not (u in own and own[u] == own.get(v)) and (k != 2 or cube[u - k] + cube[v - k] <= W)]
            a2 = any(ans(cube + p) for p in P); assert a2 == a0, (m, D, k, types, cube, a0, a2)
        stat[a0, a2] += 1
    print("S agree (answer, answer by positions):", dict(stat))


def G(limit=60):
    """S7 and C6: on random small full cubes the answers with and without the later options agree"""
    import time, encode_block as eb
    from collections import Counter as Ct
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); t0 = time.time(); stat = Ct()
    while time.time() - t0 < limit:
        k = random.choice((2, 3, 4)); types = tuple(sorted((tuple(sorted((random.choice((2, 3, 3, 3, 4)) for _ in range(random.randint(1, 2))), reverse=True)) for _ in range(k)), reverse=True))
        if random.random() < .5: types = (types[0],) * k
        l2 = sum(s - 1 for t in types for s in t); z = random.randint(0, 3); m = k + l2 + z
        if m > 16: continue
        D0 = [k] + [s for t in types for s in t]; big = random.random() < .3; pr = random.random() < .3
        low = {a: 0 for a in range(0, 9)}; q = []; r0 = random.choice((2, 3))
        for i, t in enumerate(types):
            vs = [tuple(sorted((random.choice((r0, r0, r0, r0 - 1, r0 + 1)) for _ in range(s - 1)), reverse=True)) for s in t]
            vs = [v for _, v in sorted(zip(t, vs), reverse=True)]; q.append(vs)
            if i and types[i] == types[i - 1] and q[i] > q[i - 1]: q[i] = q[i - 1]
        cube = tuple(x for vs in q for v in vs for x in v) + tuple(sorted((random.randint(1, 4) for _ in range(z)), reverse=True))
        tr = sum(cube) - l2 - 4 * big - 2 * pr
        if tr < 0 or tr % 3: continue
        D = tuple(sorted(D0 + [3] * (tr // 3) + [4] * big + [2] * pr, reverse=True))
        if k == 2: continue                              # root 2 adds C4, tested in S
        def ans(cuts):
            top, cl, _ = eb.build(m, D, k, types, low, cube, cuts)
            with Cadical153(bootstrap_with=cl) as so: return so.solve()
        a0, a1 = ans(()), ans(((99,),)); assert a0 == a1, (m, D, k, types, cube, a0, a1)
        stat[a0] += 1
    print("G agree:", dict(stat))


def W(limit=100):
    """Lemmas N, R, W on real graphs: known graphs in both orientations, blocks of size < 3 repeatedly deleted and a few points deleted so that all
    blocks have size >= 3 and one is larger; the true class and block counts must satisfy every row of lpcut.Counting, with the tree patterns of every
    maximal root, and the full cube must survive wcases.full."""
    import time
    from lpcut import Counting
    from wcases import full
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1); t0 = time.time(); st = Counter(); gap = Counter()
    keys = [k for k in TABLE if k[0] >= 8 and k[1] <= 45]
    if len(sys.argv) > 3: limit = float(sys.argv[3])
    while time.time() - t0 < limit:
        m, n = random.choice(keys); E = load(m, n)
        if random.random() < .5: E = {(j, a) for a, j in E}; m, n = n, m
        for _ in range(random.choice((0, 0, 0, 1, 2))): E.discard(random.choice(sorted(E)))
        while True:                                        # delete small blocks and isolated points
            sz = Counter(j for _, j in E); bad = [j for j in range(n) if 0 < sz[j] < 3]
            if not bad: break
            E = {x for x in E if x[1] not in bad}
        P = sorted({a for a, _ in E}); Q = sorted({j for _, j in E}); m, n = len(P), len(Q)
        if m < 5 or n < 5 or m > 40 or n > 45: continue
        M = [frozenset(Q.index(j) for a, j in E if a == p) for p in P]; cols = [[a for a in range(m) if j in M[a]] for j in range(n)]
        D = tuple(sorted(map(len, cols), reverse=True)); e = len(E)
        if D[0] <= 3: st["no big block"] += 1; continue
        try: c = Cell(m, n, e)
        except Exception: continue
        c.extra = True; d = [len(a) for a in M]; low = c.low(D)
        if D[0] > 5 or c.dmax(D) > 8: st['too wide'] += 1; continue
        if low[0] < 1 or min(d) < low[0]: assert min(d) >= low[0], "Lemma B"; continue
        assert D in set(c.block_seqs()) if n <= 34 else True
        K = Counting(c, D); big = [int(any(len(cols[j]) > 3 for j in M[a])) for a in range(m)]; cl = [(d[a], big[a]) for a in range(m)]
        v = Counter({("N", x): k for x, k in Counter(cl).items()}); v.update((len(b), tuple(sorted(cl[a] for a in b))) for b in cols)
        ix = {q: i for i, q in enumerate(K.V)}; assert all(q in ix for q in v), (m, n, e, [q for q in v if q not in ix])
        x = np.zeros(len(K.V), dtype=object)
        for q, k in v.items(): x[ix[q]] = k
        assert all(a <= b for a, b in zip(x, K.U)); val = K.A.dot(x)
        for k, t, q in itertools.islice(full_cubes(M, n, D[0]), 4):
            g, _, z = layout(m, D, k, t); dk = [len(a) + 1 for a in t]; kn = Counter({(k,) + tuple(sorted(dk, reverse=True)): 1})
            for i, gg in enumerate(g):
                for b in gg:
                    w = tuple(sorted((q[r - k] for r in b), reverse=True)); kn[(3, dk[i]) + w if len(b) == 2 else (len(b) + 1,) + tuple(sorted(w + (dk[i],), reverse=True))] += 1
            lb, ub = K.bounds(Counter(d), kn); assert all((l <= a <= u) for l, a, u in zip(lb, val, ub)), (m, n, e, "row violated")
            assert K.refuted(Counter(d), kn) is None and t in set(c.types(D, k)); st["roots"] += 1
            if m <= 26 and n <= 34:
                class One(Cell): pass
                R = tuple(sorted(d, reverse=True))
                # follow the walk only along this cube
                o = c.cubes; c.cubes = lambda D_, r_, t_, pre, ln: (x_ for x_ in (tuple(q[:ln]),) if any(y == x_ for y in o(D_, r_, t_, pre, ln)))
                assert q in set(full(c, K, D, k, t, R)), (m, n, e, t, q); c.cubes = o; st["walked"] += 1
        st["graphs"] += 1; gap[(TABLE.get((min(m, n), max(m, n)), e + 99) - e)] += 1
    print("W ok", dict(st), "ex-e:", dict(gap))


if __name__ == "__main__": {"A": A, "C": C, "S": S, "G": G, "W": W}[sys.argv[1]]()
