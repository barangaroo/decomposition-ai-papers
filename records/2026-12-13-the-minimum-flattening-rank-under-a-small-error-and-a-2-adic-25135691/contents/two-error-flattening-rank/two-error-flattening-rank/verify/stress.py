"""Adversarial replay. Uses only the Python standard library. Run from any directory."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys

import check
import products
import simultaneous as sim


def ball(n, budget, prefix=()):
    if not n:
        yield prefix
        return
    bound = isqrt(budget)
    for i in range(-bound, bound + 1):
        yield from ball(n - 1, budget - i*i, prefix + (i,))


def residue_search():
    """All small integer residuals and all primitive lines modulo 64."""
    # b=q=3. Scale by 8. The upper endpoint eps=1/4 allows squared error 8.
    directions = [(1, j) for j in range(64)] + [(j, 1) for j in range(0, 64, 2)]
    masks = Counter()
    for k, (u, v) in enumerate(directions):
        for j in range(64):
            masks[j*u % 64, j*v % 64] |= 1 << k
    assert len(masks) == 64**2
    counts = Counter()
    for e in ball(8, 8):
        # binary indices 000 through 111
        A = [((8 if i in (0, 7) else 0) - x) % 64 for i, x in enumerate(e)]
        hits = []
        for bit in (1, 2, 4):
            possible = (1 << len(directions)) - 1
            for i in range(8):
                if not i & bit:
                    possible &= masks[A[i], A[i + bit]]
            if possible:
                hits.append(bit)
                # Test the support conclusion separately from line membership.
                for i in range(8):
                    if not i & bit and i != 0 and i + bit != 7:
                        assert A[i] == A[i + bit] == 0
        counts[tuple(hits)] += 1
    assert counts == {(): 21673, (1,): 8, (2,): 8, (4,): 8}, counts

    # Independent direction of search. Ignore the error window and minimize
    # over all rank-one tensors. Normalize the last two factors, keeping the
    # two entries of the leading factor completely free.
    distance = [[min((x-y) % 64, (y-x) % 64)**2 for x in range(64)]
                for y in (0, 8)]
    best = 129
    for (a, b), (c, d) in product(directions, repeat=2):
        radii = [129, 129]
        for u in range(64):
            i, j, k, l = (u*a*c % 64, u*a*d % 64, u*b*c % 64, u*b*d % 64)
            middle = distance[0][j] + distance[0][k]
            radii[0] = min(radii[0], distance[1][i] + middle + distance[0][l])
            radii[1] = min(radii[1], distance[0][i] + middle + distance[1][l])
        best = min(best, sum(radii))
    assert best == 64
    print('Binary residuals:', dict(counts), 'rank-one threshold squared:', Fraction(best, 128))


def gram_rank(A):
    """Exact rank via elementary symmetric functions of the Gram eigenvalues."""
    columns = list(zip(*A))
    G = [[sum(x*y for x, y in zip(u, v)) for v in columns] for u in columns]
    n = len(G)
    P = G
    e = [1]
    traces = [0]
    for k in range(1, n+1):
        traces.append(sum(P[i][i] for i in range(n)))
        numerator = sum((-1)**(j-1) * e[k-j] * traces[j] for j in range(1, k+1))
        assert numerator >= 0 and numerator % k == 0
        if not numerator:
            return k - 1
        e.append(numerator // k)
        P = [[sum(x*y for x, y in zip(row, col)) for col in G] for row in P]
    return n


def partial_transposes():
    # Independent unscaled matricization. No call to build(), cuts() or flatten_rank().
    examined = 0
    for p, radices, a_values in [(9, (3, 3), (2, 4, 5, 7)),
                                 (10, (2, 5), (3, 7)), (12, (2, 2, 3), (5, 7))]:
        assert prod(radices) == p
        words = list(product(*(range(n) for n in radices)))
        for a in a_values:
            if p != 12:
                B = products.blocks(p, a)
            else:
                g = [1, -1, 0, 0, 0, 0, 1, -1] if a == 5 else [1, 0, 1, -1, 0, -1]
                B = products.filter_matrix(g, p)
            for i, j in product(range(p), repeat=2):
                z = B[i][j]
                assert z in (-1, 0, 1)
                if i == j:
                    assert z == 1
                elif z:
                    assert i-j >= a or 1 <= j-i <= p-a
            for flip in product((0, 1), repeat=len(radices)):
                A = [[0]*p for _ in range(p)]
                for i, j in product(range(p), repeat=2):
                    row = tuple(words[j if swap else i][k] for k, swap in enumerate(flip))
                    col = tuple(words[i if swap else j][k] for k, swap in enumerate(flip))
                    A[words.index(row)][words.index(col)] = B[i][j]
                assert gram_rank(A) == a, (p, a, flip)
                examined += 1
    assert examined == 40
    print('Signed and circulant partial transposes:', examined)


def frontier():
    # Direct slices in lexicographic order, all zero rows/columns retained.
    cases = [(sim.cycle(4, 6), [3, 3, 3], Fraction(151031811, 274877906944))]
    for i in range(3):
        cases.append((sim.isolated(4, 3, 18, 18, (i,)),
                      [2 if j == i else 4 for j in range(3)], Fraction(1, 2**37)))
    for Z, ranks, expected in cases:
        error = 0
        for ix in product(range(4), repeat=3):
            z = Z.get(ix, 0)
            assert (2**18 * z).denominator == 1
            gap = int(len(set(ix)) == 1) - z
            nearest = round(Fraction(gap, 2**18))
            error += (gap - nearest * 2**18)**2
        assert error / 4 == expected <= Fraction(1, 1024)
        for j in range(3):
            A = [[Z.get(pair[:j]+(i,)+pair[j:], 0) * 2**18 for i in range(4)]
                 for pair in product(range(4), repeat=2)]
            assert gram_rank(A) == ranks[j]
    print('Four-symbol frontier witnesses:', len(cases))


def boundaries():
    # Rounding is essential. rho=2/5, n=3, empty common product.
    ranks, cost = sim.inspect(sim.cycle(3, 5), 3, 3, 15, 10)
    assert ranks == (2, 2, 2) and cost == Fraction(3148801, 1610612736)
    assert Fraction(1, 4**5-1) <= Fraction(1, 64) <= Fraction(1, 36)
    assert cost < Fraction(1, 64)
    # Dropping one of the two diagonal entries attains the threshold above.
    assert sim.inspect({(0, 0, 0): 1}, 2, 3, 3, 3) == ((1, 1, 1), Fraction(1, 2))
    # Distinct slots on identical supports, shared parties and a singleton.
    count = products.check_product(5, [(2, {0, 1, 2}), (2, {0, 1, 2})],
                                   {0, 3}, products.filter_matrix([1]*4, 4),
                                   1, 4, 10, [(2, {1}), (3, {2, 3, 4})])
    assert count == 4
    print('Rounding, error-budget and repeated-support controls passed')


def reject(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise AssertionError(f'bad input accepted by {fn.__name__}')


def mutations():
    A = check.witness(4, 18, 18)
    # Change rank without changing any residue. The other mutation changes a diagonal.
    assert gram_rank(A) == 2
    A[0][0] += 2**36
    assert gram_rank(A) == 3
    reject(check.check, A, 4, 18, 18)
    A = check.witness(4, 18, 18)
    A[0] = [2*x for x in A[0]]
    assert gram_rank(A) == 2
    reject(check.check, A, 4, 18, 18)
    reject(check.check, [[0]*4 for _ in range(4)], 4, 18, 18)
    reject(sim.inspect, {(0, 1, Fraction(1, 2)): 1}, 2, 3, 3, 3)
    reject(sim.inspect, {(0, 1, 1): Fraction(1, 3)}, 2, 3, 3, 3)
    reject(products.check_product, 4, [(2, {0, 1})], {0}, [[1, 1], [1, 1]],
           1, 2, 10, [(3, {7})])
    reject(products.filter_matrix, [1, -1, 1, -1], 10)
    for p, a, width in [(9, 2, 3), (9, 4, 3), (9, 5, 3),
                        (9, 7, 3), (10, 3, 5), (10, 7, 5)]:
        for i, j in ((0, 0), (1, 0)):
            B = products.blocks(p, a)
            B[i][j] = 1 - B[i][j]
            reject(products.build, 4, [(p//width, {0, 1}), (width, {2, 3})],
                   {0, 2}, B, a, p, 10)
    for name in ('check.py', 'simultaneous.py', 'products.py', 'stress.py'):
        r = subprocess.run([sys.executable, '-O', str(Path(__file__).with_name(name))],
                           capture_output=True, text=True, timeout=10)
        assert r.returncode != 0 and 'Verification requires assertions' in r.stderr
    print('19 invalid inputs and 4 optimized invocations rejected')


if __name__ == '__main__':
    mutations()
    frontier()
    partial_transposes()
    boundaries()
    residue_search()
