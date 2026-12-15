"""Standalone exact replay including equivalence and coverage of the entire box."""
import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok):
    if not ok:
        raise ValueError('invalid census or witness')


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def canonical(ds):
    # Coordinate numerators in an ordered signed pair of maximum area.
    # The pair may be nonunimodular. Generation implies that the rational
    # map between equal keys takes Z² onto Z².
    areas = [abs(det(a, b)) for a, b in combinations(ds, 2)]
    if gcd(*areas) != 1:
        return None
    norm = max(areas)
    return min(tuple(sorted(max((det(d, b), s*det(a, d)),
                                (-det(d, b), -s*det(a, d))) for d in ds))
               for a in ds for b in ds if abs(det(a, b)) == norm for s in (-1, 1))


def character(ds, p, q, N, m):
    n = N
    require(all(type(x) is int for x in (p, q, m, n)) and 0 < 2*m <= n and gcd(p, q, n) == 1)
    for x, y in ds:
        require(m <= (p*x+q*y) % n <= n-m)
    return Fraction(m, n)


def window(c):
    ds = c['D']
    if 'box' in c:
        w, h = c['box']
        require(w*h == len(c['weights']))
        data = [(i % w, i // w) for i in range(w*h)]
        lower = c['lower']
        rho = character(ds, **lower)
    else:
        data = list(map(tuple, c['points']))
        rho = character(ds, *c['coeff'], c['N'], c['m'])
    weights = c['weights']
    require(len(data) == len(weights) == len(set(data)) and sum(weights) > 0)
    require(all(len(d) == 2 and all(type(x) is int for x in d) for d in data + ds))
    require(all(type(w) is int and w >= 0 for w in weights))
    pos = [i for i, w in enumerate(weights) if w]
    limit = sum(weights)*rho
    require(limit.denominator == 1)
    check([data[i] for i in pos], [weights[i] for i in pos], ds, int(limit))
    return canonical(ds), rho


def short_proof(ds, row):
    if row[-1] == 'bip':
        require(any(all((p*x+q*y) % 2 for x, y in ds)
                    for p, q in product(range(2), repeat=2)))
        return Fraction(1, 2)
    size = int(row[1])
    require(size >= 3 and size % 2 == 1)
    steps = list(ds) + [(-x, -y) for x, y in ds]
    reached = {(0, 0)}
    for _ in range(size):
        reached = {(x+a, y+b) for a, b in steps for x, y in reached}
    require((0, 0) in reached)
    p, q, n = ast.literal_eval(row[5])
    g = gcd(p, q, n)
    p, q, n = p//g, q//g, n//g
    rho = Fraction(size-1, 2*size)
    require((n*rho).denominator == 1)
    return character(ds, p, q, n, int(n*rho))


def main():
    vecs = [d for d in product(range(-3, 4), repeat=2) if d > (0, 0)]
    expected = Counter(canonical(ds) for ds in combinations(vecs, 4))
    expected.pop(None)
    bounds = {}
    for path in ('certificates.jsonl', 'balanced_windows.jsonl'):
        for line in (HERE/path).read_text().splitlines():
            key, rho = window(json.loads(line))
            require(key in expected and bounds.setdefault(key, rho) == rho)
    seen = set()
    for line in (HERE/'census2_B3_N44.tsv').read_text().splitlines()[1:]:
        row = line.split('\t')
        ds = ast.literal_eval(row[0])
        require(len(ds) == 4 and len(set(ds)) == 4 and all(d in vecs for d in ds))
        key = canonical(ds)
        require(key in expected and key not in seen)
        seen.add(key)
        if key in bounds:
            val = bounds[key]
            # An odd walk of length j gives cap (j-1)/(2j). Exclude
            # every odd j for which the cap would be at most val.
            require(row[-1] == 'kappa=periodic<cap' and val < Fraction(1, 2))
            steps = list(ds) + [(-x, -y) for x, y in ds]
            reached = {(0, 0)}
            for j in range(1, int(1/(1-2*val))+1):
                reached = {(x+a, y+b) for a, b in steps for x, y in reached}
                require(j % 2 == 0 or (0, 0) not in reached)
        else:
            require(row[-1] in ('girth-tight', 'bip'))
            val = short_proof(ds, row)
        require(val == Fraction(row[3]))
    require(seen == expected.keys())
    print(len(seen), 'classes covering', sum(expected.values()), 'generating sets,',
          len(bounds), 'distinct weighted classes')


def check(pts, weights, ds, cap, enumerate_ties=False):
    """Branch on the first vertex outside a greedy weighted clique cover.

    Each unit spent on a singleton or edge pays for at most one selected
    vertex. Thus a set heavier than the cover must take a residual vertex.
    Spend one unit less to enumerate all ties exactly once.
    """
    edges = set(map(tuple, ds)) | {(-x, -y) for x, y in ds}
    neighbors = [{j for j, (a, b) in enumerate(pts) if (x-a, y-b) in edges}
                 for x, y in pts]
    ties = []

    def prove(pool, budget, chosen):
        require(budget >= 0)
        if budget == 0:
            require(not pool)
            if enumerate_ties:
                ties.append(chosen)
            return
        residual = {i: weights[i] for i in pool}
        left = budget - int(enumerate_ties)
        while residual and left:
            i = next(iter(residual))
            clique = [i]
            for j in neighbors[i]:
                if j in residual:
                    clique.append(j)
                    break
            cost = min(left, *(residual[j] for j in clique))
            left -= cost
            for j in clique:
                residual[j] -= cost
                if not residual[j]:
                    del residual[j]
        for j in residual:
            pool.remove(j)
            prove(pool-neighbors[j], budget-weights[j], chosen | (1 << j))

    prove(set(range(len(pts))), cap, 0)
    return ties


if __name__ == "__main__":
    main()
