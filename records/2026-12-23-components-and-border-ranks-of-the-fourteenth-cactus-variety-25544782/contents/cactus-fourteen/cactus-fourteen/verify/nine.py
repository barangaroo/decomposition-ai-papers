"""Symmetric border rank in nine variables and the upper construction in eight. No external dependencies."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement as words, product

from check import CUBIC, det, echelon

W = (10000, -202, -200, 100, 402, 101, -201, -9798, -10101)
F = {**CUBIC, (0, 1, 7): 1, (0, 5, 8): 1}
G = {(2, 5, 5): 1}
V = range(9)
AXES = [{(k,): 1} for k in V]
FRAME = ("--+0+0-+-", "++-0+-++-", "+00++-0--", "00--+0+--", "+00+-0+-+")


SMALL = ("----++-", "0+--0--", "+0-0+++", "-00+0--", "--+-+-+")


def weight(m):
    return sum(W[i] for i in m)


def times(q, r):
    z = defaultdict(int)
    for a, x in q.items():
        for b, y in r.items():
            z[tuple(sorted(a+b))] += x*y
    return dict(z)


def plus(q, a, r):
    for m, v in r.items():
        value = q.get(m, 0)+a*v
        if value:
            q[m] = value
        else:
            q.pop(m, None)


def append(basis, q, mark=None):
    """Reduce over Q. If dependent return the linear combination of labels."""
    x = {m: Fraction(v) for m, v in q.items() if v}
    y = dict(mark or {})
    while x:
        k = min(x)
        a = x[k]
        if k not in basis:
            basis[k] = ({m: v/a for m, v in x.items()},
                        {m: v/a for m, v in y.items()})
            return None
        plus(x, -a, basis[k][0])
        plus(y, -a, basis[k][1])
    return y


def mod_span(basis, q):
    x = {m: Fraction(v) for m, v in q.items() if v}
    z = {}
    while x:
        k = min(x)
        if k not in basis:
            z[k] = x.pop(k)
        else:
            plus(x, -x[k], basis[k][0])
    return z


def tangent_points(frame=FRAME):
    # The nine coordinate points already cover all monomials with repetitions.
    def row(x, i):
        return {m: x[a]*x[b] for m in combinations(V, 3) if i in m
                for a, b in [tuple(j for j in m if i != j)]}
    vectors = [[int(c == "+")-int(c == "-") for c in w] for w in frame]
    assert len(vectors) == 5 and all(len(x) == 9 for x in vectors)
    assert echelon(row(x, i) for x, i in product(vectors, V)) == 45


def make_blocks():
    """Compute Ann_2(F) by its weight spaces, in order of earliest pair."""
    assert len(set(W)) == 9 and all(weight(m) == 0 for m in F)
    assert weight((2, 5, 5)) == 2
    homogeneous = defaultdict(list)
    for m in words(V, 2):
        homogeneous[weight(m)].append(m)
    blocks = []
    for w, mon in homogeneous.items():
        if -w not in W:
            equations = [{m: 1} for m in mon]
        else:
            k = W.index(-w)
            coeff = [F.get(tuple(sorted(m+(k,))), 0) for m in mon]
            assert all(abs(c) == 1 for c in coeff)
            equations = [{m: 1, mon[0]: -coeff[0]*c}
                         for m, c in zip(mon[1:], coeff[1:])]
        if equations:
            blocks.append(equations)
    assert len(blocks) == 34 and sum(map(len, blocks)) == 36
    assert [i for i, e in enumerate(blocks) if len(e) > 1] == [5, 6]
    return blocks


def assignments():
    # Full omissions of two-dimensional blocks cost two each.
    for count in range(3):
        for drop in combinations((5, 6), count):
            for rest in combinations([i for i in range(34) if i not in drop], 5-2*count):
                yield tuple(sorted(drop+rest)), drop


def first_filter(blocks):
    """A lower bound on the rank of the compulsory products using F_2."""
    loc = {m: 1 << i for i, m in enumerate(words(V, 3))}
    rows = []
    for j, group in enumerate(blocks):
        for q, v in product(group, AXES):
            mask = sum(loc[m] for m, a in times(q, v).items() if a % 2)
            rows.append((1 << j, mask))
    tested = 0
    for missing, dropped in assignments():
        tested += 1
        skip = sum(1 << j for j in missing)
        pivots = {}
        for block, val in rows:
            if block & skip:
                continue
            while val:
                i = val.bit_length()
                if i not in pivots:
                    pivots[i] = val
                    break
                val ^= pivots[i]
            if len(pivots) > 151:
                break
        else:
            yield missing, dropped
    assert tested == 289200


def residual_cases(blocks, missing, dropped):
    core = [q for j, group in enumerate(blocks) if j not in missing for q in group]
    moving = [blocks[j] for j in missing if j not in dropped and j in (5, 6)]
    basis = {}
    for q, x in product(core, AXES):
        append(basis, times(q, x))
    if len(basis) > 151:
        return
    # In each remaining weight, one nonzero entry costs at least one dimension.
    # Enumerate each projective root and the complement of the root set.
    roots = [set() for _ in moving]
    costs = defaultdict(list)
    for i, (q, r) in enumerate(moving):
        for v in AXES:
            a = mod_span(basis, times(q, v))
            b = mod_span(basis, times(r, v))
            for m in a.keys() | b.keys():
                x, y = a.get(m, 0), b.get(m, 0)
                root = (1, -x/y) if y else (0, 1)
                roots[i].add(root)
                costs[weight(m)].append((i, root))
    for parameters in product(*[sorted(r)+[None] for r in roots]):
        lower = sum(any(parameters[i] != point for i, point in col)
                    for col in costs.values())
        if len(basis)+lower > 151:
            continue
        assert None not in parameters
        extra = []
        for (q, r), (a, b) in zip(moving, parameters):
            z = {}
            plus(z, a, q)
            plus(z, b, r)
            extra.append(z)
        yield (missing, dropped, parameters), core+extra


def complete_cases():
    blocks = make_blocks()
    tests = list(first_filter(blocks))
    assert len(tests) == 351
    remaining = dict(pair for t in tests for pair in residual_cases(blocks, *t))
    assert set(remaining) == {
        ((0, 1, 2, 3, 4), (), ()),
        ((0, 5, 6, 7, 12), (), ((1, 0), (0, 1))),
        ((0, 6, 7, 8, 10), (), ((1, 0),)),
        ((0, 6, 7, 9, 11), (), ((1, -1),))}
    for (missing, _, _), q in sorted(remaining.items()):
        assert len(q) == 31
        b = {}
        for x, y in product(q, AXES):
            append(b, times(x, y))
        if 5 in missing:
            assert len(b) == 152
        elif 6 not in missing:
            assert len(b) == 151
            assert echelon(times(x, y) for x, y in words(q, 2)) == 377 > 369
        else:
            assert len(b) == 151
            yield q


def linearized(qs, level, perturbation=G):
    """For the graph coefficients at this order, return the ranks of A and [A|b]."""
    basis, ideal = {}, {}
    syzygies = []
    for i, q in enumerate(qs):
        assert append(ideal, q) is None
        for j, x in enumerate(AXES):
            rel = append(basis, times(q, x), {(i, j): 1})
            if rel:
                syzygies.append(rel)
    assert len(ideal) == 31 and len(basis) == 151 and len(syzygies) == 128
    complement = [m for m in words(V, 2) if m not in ideal]
    unknowns = [(i, m) for i, q in enumerate(qs) for m in complement
                if weight(next(iter(q)))-weight(m) == level]
    coords = defaultdict(dict)
    if level == 2:
        for i, q in enumerate(qs):
            for k in V:
                rhs = sum(v*perturbation.get(tuple(sorted(u+(k,))), 0) for u, v in q.items())
                if rhs:
                    coords[0, i, k][-1] = rhs
    for col, (i, m) in enumerate(unknowns):
        for k in V:
            val = F.get(tuple(sorted(m+(k,))), 0)
            if val:
                coords[0, i, k][col] = val
        for h, rel in enumerate(syzygies):
            z = {}
            for (j, k), v in rel.items():
                if j == i:
                    plus(z, v, {tuple(sorted(m+(k,))): 1})
            for p, a in mod_span(basis, z).items():
                coords[1, h, p][col] = a
    a, b = {}, {}
    for r in coords.values():
        append(a, {i: x for i, x in r.items() if i != -1})
        append(b, r)
    return len(unknowns), len(a), len(b)


def tangent_seven(frame=SMALL):
    assert len(frame) == 5 and all(len(w) == 7 for w in frame)
    columns = []
    for word, i in product(frame, range(7)):
        x = [int(c == "+")-int(c == "-") for c in word]
        columns.append({tuple(sorted((i, j, k))): x[j]*x[k]
                        for j, k in combinations(range(7), 2) if i != j and i != k})
    assert det([[c.get(t, 0) for c in columns] for t in combinations(range(7), 3)]) == 127401984
    assert echelon(columns) == 35


def main():
    tangent_points()
    tangent_seven()
    print("Seven variables. The five additional tangent spaces give determinant 127401984.")
    qs = list(complete_cases())
    assert len(qs) == 2
    print("Nine variables. Of 289200 assignments, 351 pass the binary filter. Four cases remain after the weight test and two after rank checks.")
    for q, n in zip(qs, (12, 11)):
        assert linearized(q, 1) == (n, n, n)
        assert linearized(q, 2) == (10, 10, 11)
    print("The rational systems at order one have full column ranks 12 and 11. At order two both ranks rise from 10 to 11 on augmentation.")


if __name__ == "__main__":
    main()
