"""Dual and signed-graph audit of the nine-variable computation."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product, combinations, combinations_with_replacement as multisets
from stress import exact_det, rational_rank, refusal
import nine

P = 103
X = "012345678"
A = 100
B = A+1
WEIGHTS = [10000, -2*B, -2*A, A, 2*(A+B), B, -A-B, 2*B-10000, -B-10000]
PAIR = ["".join(z) for z in multisets(X, 2)]
TRIPLE = ["".join(z) for z in multisets(X, 3)]
F = dict.fromkeys(["017", "058", "124", "233", "356", "466"], 1)
F["155"] = -1
LINES = {"A": ({"24": 1, "07": -1}, {"55": 1, "07": 1}),
         "B": ({"15": 1, "08": 1}, {"36": 1, "08": -1})}
BINS = {"66": {"66": 1, "12": -1}, "33": {"33": 1, "14": -1},
        "58": {"58": 1, "17": -1}, "56": {"56": 1, "23": -1},
        "46": {"46": 1, "35": -1}}


def wt(m):
    return sum(WEIGHTS[int(i)] for i in m)


def mul(m, n):
    return "".join(sorted(m+n))


def point_test():
    assert tuple(WEIGHTS) == nine.W
    assert all(wt(m) == 0 for m in F) and wt("255") == 2
    assert F == {"".join(map(str, m)): v for m, v in nine.F.items()}
    points = []
    for i in range(9):
        points.append([int(j == i) for j in range(9)])
    points += [[int(c == "+")-int(c == "-") for c in w] for w in nine.FRAME]
    tangent = []
    for pt, i in product(points, range(9)):
        row = Counter()
        for u, v in product(range(9), repeat=2):
            row[tuple(sorted((i, u, v)))] += pt[u]*pt[v]
        tangent.append(row)
    assert rational_rank(tangent) == 126
    small = ["----++-", "0+--0--", "+0-0+++", "-00+0--", "--+-+-+"]
    assert tuple(small) == nine.SMALL
    pts = [[int(a == b) for b in range(7)] for a in range(7)]
    pts.extend([[{"+": 1, "-": -1, "0": 0}[c] for c in w] for w in small])
    full = []
    for v, i in product(pts, range(7)):
        coeff = Counter()
        for a, b in product(range(7), repeat=2):
            coeff[tuple(sorted((i, a, b)))] += v[a]*v[b]
        full.append(coeff)
    assert len(full) == rational_rank(full) == 84
    squarefree = [[r[t] for t in combinations(range(7), 3)] for r in full[49:]]
    assert exact_det(squarefree) == 127401984 * 2**35
    print("Twelve tangent spaces in seven variables give rank 84 and normalized determinant 127401984.")


def monomials():
    all_single = [m for m in PAIR if not any(mul(m, x) in F for x in X)]
    q = [{m: 1} for m in all_single]+list(BINS.values())+list(LINES["A"]+LINES["B"])
    assert len(all_single) == 27 and len(q) == rational_rank(q) == 36
    assert len({wt(next(iter(e))) for e in q}) == 34
    for e in q:
        assert len({wt(u) for u in e}) == 1
        for x in X:
            assert sum(v*F.get(mul(m, x), 0) for m, v in e.items()) == 0
    assert rational_rank({m: F.get(mul(m, x), 0) for m in PAIR} for x in X) == 9
    return all_single


def signed_graph(binomials):
    """Cubic coefficients in a connected component agree up to sign."""
    graph = defaultdict(list)
    for eq, x in product(binomials, X):
        ((a, r), (b, s)) = eq.items()
        j, k = mul(a, x), mul(b, x)
        graph[j].append((k, -r*s))
        graph[k].append((j, -r*s))
    left = set(TRIPLE)
    labels, signs = {}, {}
    alive = 0
    while left:
        seed = min(left)
        pending = [seed]
        signs[seed] = 1
        code = 1 << (len(TRIPLE)-len(left))
        good = True
        while pending:
            u = pending.pop()
            labels[u] = code
            left.remove(u)
            for v, k in graph[u]:
                if v not in signs:
                    signs[v] = k*signs[u]
                    pending.append(v)
                elif signs[v] != k*signs[u]:
                    good = False
        if good:
            alive |= code
    return labels, signs, alive


def line_cost(parameters, labels, signs, alive, budget):
    groups = defaultdict(list)
    possible = [set() for _ in parameters]
    for idx, name in enumerate(parameters):
        for x in X:
            entries = defaultdict(lambda: [0, 0])
            for i, eq in enumerate(LINES[name]):
                for q, value in eq.items():
                    m = mul(q, x)
                    if labels[m] & alive:
                        entries[labels[m]][i] += signs[m]*value
            for u, v in entries.values():
                if not (u or v):
                    continue
                root = (1, Fraction(-u, v)) if v else (0, 1)
                possible[idx].add(root)
                groups[wt(next(iter(LINES[name][0])))+wt(x)].append((idx, root))
    for z in product(*[list(r)+[None] for r in possible]):
        if sum(any(z[i] != r for i, r in g) for g in groups.values()) <= budget:
            assert None not in z
            yield z


def enumerate_candidates():
    # Choose how much is missing at the two double weights. Then choose the
    # absent binomials and lastly the absent singleton monomials.
    single = monomials()
    total = 0
    for a, b in product(range(3), repeat=2):
        moving = [x for x, n in zip(("A", "B"), (a, b)) if n == 1]
        for r in range(6-a-b):
            for absent in combinations(BINS, r):
                eq = [q for m, q in BINS.items() if m not in absent]
                if not a:
                    eq.extend(LINES["A"])
                if not b:
                    eq.extend(LINES["B"])
                labels, signs, init = signed_graph(eq)
                kill = {}
                for q in single:
                    z = 0
                    for x in X:
                        z |= labels[mul(q, x)]
                    kill[q] = z
                for omitted in combinations(single, 5-a-b-r):
                    total += 1
                    alive = init
                    for m in single:
                        if m not in omitted:
                            alive &= ~kill[m]
                    budget = bin(alive).count("1")-14
                    if budget < 0:
                        continue
                    for pars in line_cost(moving, labels, signs, alive, budget):
                        q = eq+[{m: 1} for m in single if m not in omitted]
                        for out, (s, t) in zip(moving, pars):
                            l, j = LINES[out]
                            v = {m: int(s*l.get(m, 0)+t*j.get(m, 0)) for m in l.keys() | j.keys()}
                            assert all(v[m] == s*l.get(m, 0)+t*j.get(m, 0) for m in v)
                            q.append({m: val for m, val in v.items() if val})
                        assert len(q) == 31 and rational_rank(q) == 31
                        yield (a, b, absent, omitted, pars), q
    assert total == 289200


def multiply(a, b):
    prod = Counter()
    for m, u in a.items():
        for n, v in b.items():
            prod[mul(m, n)] += u*v
    return prod


def elim(rows):
    basis = {}
    for row in rows:
        d = {m: x % P for m, x in row.items() if x % P}
        while d:
            m = max(d)
            t = d[m]
            if m not in basis:
                h = pow(t, -1, P)
                basis[m] = {a: v*h % P for a, v in d.items()}
                break
            p = basis[m]
            d = {a: v for a in p.keys() | d.keys()
                 if (v := (d.get(a, 0)-t*p.get(a, 0)) % P)}
    return basis


def characteristic_check(qs, shift, added="255"):
    """Lift each basis vector of the space of cubic solutions.

    Make a system in coefficients of deformed quadrics and independent cubic
    corrections. First eliminate the cubic corrections, then count conditions.
    """
    quadratic = elim(qs)
    cubic = elim(multiply(q, {x: 1}) for q, x in product(qs, X))
    assert len(quadratic) == 31 and len(cubic) == 151
    # Pivot ranks have also been checked over Q. An invertible pivot submatrix
    # permits these dual data to be chosen over the integers localized at P.
    sol = []
    for m in TRIPLE:
        if m in cubic:
            continue
        c = {m: 1}
        for a, row in sorted(cubic.items()):
            c[a] = -sum(s*c.get(q, 0) for q, s in row.items()) % P
        assert all(not v or wt(u) == wt(m) for u, v in c.items())
        sol.append((wt(m), c))
    assert len(sol) == 14
    cols = [(i, m) for i, q in enumerate(qs) for m in PAIR
            if m not in quadratic and wt(m)+shift == wt(next(iter(q)))]
    n = len(cols)
    bounds = []
    for idx, (r, d) in enumerate([(-shift, F)]+sol, start=-1):
        # For F use the fixed correction instead of introducing new variables.
        fixed = d is F
        for i, q in enumerate(qs):
            for x in X:
                row = {k: d.get(mul(m, x), 0) for k, (j, m) in enumerate(cols) if j == i}
                if fixed:
                    if shift == 2:
                        row[-1] = sum(s for m, s in q.items() if mul(m, x) == added)
                else:
                    for m, s in q.items():
                        v = mul(m, x)
                        if wt(v) == r+shift:
                            row[n+165*idx+TRIPLE.index(v)] = s
                if any(row.values()):
                    bounds.append(row)
    b = elim(bounds)
    return n, sum(0 <= k < n for k in b), -1 in b


def main():
    point_test()
    candidates = list(enumerate_candidates())
    assert len(candidates) == 4
    dims = []
    tests = []
    for (a, b, absent, omitted, pars), q in candidates:
        h = rational_rank(multiply(u, {x: 1}) for u, x in product(q, X))
        g = rational_rank(multiply(u, v) for u, v in multisets(q, 2))
        dims.append((h, g))
        if h > 151 or g > 369:
            continue
        assert omitted[0] == "00"
        tests.append((characteristic_check(q, 1), characteristic_check(q, 2)))
        assert not characteristic_check(q, 2, added="999")[2]
    assert sorted(dims) == [(151, 369), (151, 369), (151, 377), (152, 384)]
    print("Intermediate ranks", sorted(dims))
    assert sorted(tests) == [((11, 11, False), (10, 10, True)),
                             ((12, 12, False), (10, 10, True))]
    print("The signed graph gives four cases. Dual cubic lifting modulo 103 excludes both remaining cases.")
    for fn in (lambda: nine.tangent_points(nine.FRAME[:-1]), lambda: nine.tangent_points((nine.FRAME[0],)*5),
               lambda: nine.tangent_seven(nine.SMALL[:4]+nine.SMALL[:1])):
        try:
            fn()
        except AssertionError:
            continue
        raise AssertionError("Degenerate tangent configuration accepted")
    refusal(("nine", "stress_nine"))
    print("Tested the zero perturbation, three tangent mutations and refusal of optimized Python.")


if __name__ == "__main__":
    main()
