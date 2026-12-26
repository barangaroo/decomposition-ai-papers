#!/usr/bin/env python3
"""Tests of encode_multi.py.  Usage: validate_multi.py complete|certs|small|regress ARG

complete SEED : random girth>=10 graphs with 0-4 big columns, labelled as in Lemma 4', must
                satisfy their CNF; adding or removing one edge of G must violate it.
certs         : same for the repository's near-extremal certificates.
brute M       : for 2 and 3 big columns and t3 = 0,1,2 on M rows, a plain search (no SAT)
                finds the largest number t of size-2 columns; the cases must be SAT at t
                (model checked) and UNSAT at t+1.  Removing a size-2 column keeps the girth,
                so t is the exact threshold.
small M       : on M rows, for many profiles with 0-3 big columns: (some case SAT) <=>
                (OLD encoder with fixed column sizes SAT); models decoded and checked.
regress I     : profile I of the three certified g10-c cells: every case must be UNSAT.
"""
import itertools
import random
import sys

from pysat.solvers import Solver

import encode_multi as em
from profiles import profiles
from validate_g10c import cert_cols, girth, solve_old


def relabel(m, cols):
    bigs = sorted((c for c in map(set, cols) if len(c) > 3), key=len, reverse=True)
    N = {a: set().union(*[set(c) for c in cols if a in c]) - {a} for a in range(m)}
    root = max(bigs[0] if bigs else range(m), key=lambda a: len(N[a]))
    # among equal sizes, the columns through the root come first
    tail = sorted(bigs[1:], key=lambda c: (-len(c), root not in c))
    bigs = bigs[:1] + tail
    thru = tuple(i for i in range(1, len(bigs)) if root in bigs[i])
    small = [sorted(set(c) - {root}) for c in cols if root in c and len(c) <= 3]
    pairs = [p for p in small if len(p) == 2]
    nb = [v for i in ((0,) if bigs else ()) + thru for v in sorted(bigs[i] - {root})]
    nb += [v for p in pairs for v in p] + [p[0] for p in small if len(p) == 1]

    def parent(v):
        ps = [i for i, u in enumerate(nb) if v in N[u]]
        assert len(ps) <= 1
        return ps[0] if ps else len(nb)
    rest = sorted((v for v in range(m) if v != root and v not in nb), key=parent)
    return [root] + nb + rest, bigs, (len(nb), len(pairs), thru), N


def check(m, cols, rng):
    sizes = [len(c) for c in cols]
    if not cols or min(sizes) < 2:
        return None
    n, E = len(cols), sum(sizes)
    assert girth(m, cols) >= 10
    want = {k: sizes.count(k) for k in set(sizes)}
    assert any(p[0] == want for p in profiles(m, n, E)), ("profile excluded", m, cols)
    order, bigs, case, N = relabel(m, cols)
    bs = tuple(map(len, bigs))
    assert case in em.cases(m, n, E, bs), ("case missing", m, cols, case)
    enc, g, y = em.build(m, n, E, bs, *case)
    P = list(itertools.combinations(range(m), 2))
    ass = [g[i, j] if order[j] in N[order[i]] else -g[i, j] for i, j in P]
    ys = [y[i][a] if order[a] in bigs[i] else -y[i][a] for i in range(len(bs)) for a in range(m)]
    with Solver("cadical153", bootstrap_with=enc.clauses) as s:
        assert s.solve(assumptions=ass + ys), ("CNF rejects a real graph", m, cols)
        k = rng.randrange(len(ass))
        ass[k] = -ass[k]
        assert not s.solve(assumptions=ass), "CNF accepts a wrong graph"
    return len(bs), len(case[2])


def random_graph(rng, m):
    cols = []

    def ok(c):
        for a in c:
            reach = {a}
            for _ in range(3):
                reach = reach.union(*[d for d in cols if reach & set(d)])
            if any(b in reach for b in c if b != a):
                return False
        return True
    hub = rng.randrange(m)
    for size in sorted((rng.choice((4, 4, 5, 6)) for _ in range(rng.randint(0, 4))), reverse=True):
        for _ in range(200):
            c = rng.sample(range(m), size)
            if rng.random() < .4 and hub not in c:
                c[0] = hub
            if ok(c):
                cols.append(c)
                break
    for size, tries in ((3, rng.choice((0, 30, 200))), (2, 999)):
        cand = list(itertools.combinations(range(m), size))
        rng.shuffle(cand)
        keep = rng.choice((.6, 1, 1))
        for c in cand[:tries]:
            if rng.random() < keep and ok(c):
                cols.append(list(c))
    return cols


def solve_new(m, n, E, bigs):
    for case in em.cases(m, n, E, bigs):
        enc, g, y = em.build(m, n, E, bigs, *case)
        with Solver("cadical153", bootstrap_with=enc.clauses) as s:
            if s.solve():
                pos = {v for v in s.get_model() if v > 0}
                e = {p for p in itertools.combinations(range(m), 2) if g[p] in pos}
                cols = [[a for a in range(m) if yi[a] in pos] for yi in y]
                used = {p for c in cols for p in itertools.combinations(c, 2)}
                assert used <= e
                for t in itertools.combinations(range(m), 3):
                    ps = set(itertools.combinations(t, 2))
                    if ps <= e and not ps <= used:
                        assert not ps & used
                        used |= ps
                        cols.append(list(t))
                cols += [list(p) for p in e - used]
                assert len(cols) == n and sum(map(len, cols)) == E and girth(m, cols) >= 10
                return True
    return False


def brute(m, bigs, t3):
    """largest number of size-2 columns next to columns of sizes bigs and t3 of size 3;
    -1 if these do not fit.  Balls are kept as sets: near[k][a] = rows within k steps."""
    best = [-1]

    def ball3(cols, a):
        r = {a}
        for _ in range(3):
            r = r.union(*[c for c in cols if r & c])
        return r

    def fits(cols, c):
        return all(not (ball3(cols, a) & (c - {a})) for a in c)

    def twos(cols, cand, cnt):
        cand = [c for c in cand if fits(cols, c)]
        best[0] = max(best[0], cnt)
        while cand and cnt + len(cand) > best[0]:
            c = cand.pop()
            twos(cols + [c], cand, cnt + 1)

    seen = set()

    def place(cols, todo, last):
        if not todo:
            # skip configurations isomorphic by row relabelling: compare sorted row types
            key = tuple(sorted(tuple(i for i, c in enumerate(cols) if a in c) for a in range(m)))
            if key not in seen:
                seen.add(key)
                twos(cols, [frozenset(p) for p in itertools.combinations(range(m), 2)], 0)
            return
        for c in itertools.combinations(range(m), todo[0]):
            if (not cols and c != tuple(range(todo[0]))) or (last and last[0] == todo[0] and c < last[1]):
                continue
            c = frozenset(c)
            if fits(cols, c):
                place(cols + [c], todo[1:], (todo[0], tuple(sorted(c))))
    place([], list(bigs) + [3] * t3, None)
    return best[0]


def main():
    mode, arg = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 0
    rng = random.Random(arg)
    if mode == "complete":
        seen = {}
        for _ in range(60):
            m = rng.randint(6, 20)
            r = check(m, random_graph(rng, m), rng)
            if r:
                seen[r] = seen.get(r, 0) + 1
        print("complete seed=%d: %d graphs accepted, 0 rejected; {(big columns, further ones "
              "through row 0): count} = %s" % (arg, sum(seen.values()), dict(sorted(seen.items()))))
    elif mode == "certs":
        for m, n in ((16, 26), (17, 28), (18, 26), (18, 27), (19, 25), (19, 26), (20, 25),
                     (20, 26), (20, 29), (20, 30)):
            print((m, n), "accepted:", check(m, cert_cols(m, n)[1], rng) is not None, flush=True)
    elif mode == "small":
        cnt, multi = {True: 0, False: 0}, {True: 0, False: 0}
        for bigs in ((), (4,), (5,), (4, 4), (5, 4), (4, 4, 4)):
            for t3 in range(4):
                prev = True
                for t2 in range(12):
                    sizes = list(bigs) + [3] * t3 + [2] * t2
                    if not sizes or max(sizes) > arg:
                        continue
                    a = solve_new(arg, len(sizes), sum(sizes), bigs)
                    b = solve_old(arg, len(sizes), sizes)
                    assert a == b, (arg, sizes, a, b)
                    cnt[b] += 1
                    multi[b] += len(bigs) > 1
                    if not b and not prev:
                        break
                    prev = b
        print("small m=%d: SAT %d, UNSAT %d (with 2+ big columns: %d, %d), all agree"
              % (arg, cnt[True], cnt[False], multi[True], multi[False]))
    elif mode == "brute":
        for bigs in ((4, 4), (5, 4), (4, 4, 4), (5, 4, 4)):
            for t3 in range(3):
                t = brute(arg, bigs, t3)
                new = [solve_new(arg, len(bigs) + t3 + k, sum(bigs) + 3 * t3 + 2 * k, bigs)
                       for k in (max(t, 0), t + 1)]
                assert new == [t >= 0, False], (arg, bigs, t3, t, new)
                print("m=%d bigs=%s t3=%d: threshold %d, SAT/UNSAT as expected"
                      % (arg, bigs, t3, t), flush=True)
    elif mode == "regress":
        m, n, E, bigs = [(19, 28, 63, (4,)), (19, 28, 63, ()), (20, 28, 65, (4,)),
                         (20, 28, 65, ()), (20, 30, 68, ())][arg]
        assert not solve_new(m, n, E, bigs)
        print("regress", (m, n, E, bigs), "all", len(em.cases(m, n, E, bigs)), "cases UNSAT")


if __name__ == "__main__":
    main()
