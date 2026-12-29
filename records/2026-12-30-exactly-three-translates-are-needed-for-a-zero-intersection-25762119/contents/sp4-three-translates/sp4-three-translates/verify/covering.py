"""Exact tensor checks of the codimension threshold and of the covering ratio."""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
import sys

if not __debug__:
    sys.exit("Run without -O.")

from flint import fmpz_mat

from flags import direct, step


def cyclic(v, roots):
    queue = [v]
    rows = {}
    while queue:
        x = queue.pop()
        if direct.insert(rows, x):
            queue.extend(direct.act(t, x) for t in roots)
    return list(rows.values())


def sample(short, m, b, mutate):
    a1, a2 = (m, b) if short else (b, m)
    highest = {tuple([(0,)]*a1 + [(0, 1)]*a2): 1}
    n = len(cyclic(highest, (direct.X, direct.T)))
    assert 6*n == (a1+1)*(a2+1)*(a1+a2+2)*(a1+2*a2+3)
    roots = (direct.X, direct.Y, direct.Z) if short else (direct.Z, direct.Y, direct.T)
    s0 = cyclic(direct.line(short, m, b), roots)
    s = len(s0)
    if short:
        gap = (b-1)*(m*m+(3*b+5)*m+b*(2*b+5))-6
        p = m+1+(m+2)**2//4 if b == 1 else 2*(m+1)+int(m % 2 == 0)
    else:
        gap = (b-1)*(2*m*m+(3*b+7)*m+(b+1)*(b+3))-3
        p = m+1
    assert 6*(n-2*s) == (m+1)*gap
    assert (n-1)//(n-s)+1 == (3 if b == 1 else 2)

    # A single nested flag of rational subspaces. Every attained bound is
    # checked in the original tensor coordinates, including both cutoffs.
    rng = Random(1381*m+29*b+short)
    change = fmpz_mat([[rng.randrange(-49, 50) for _ in s0] for _ in s0])
    assert change.det() != 0
    s1 = list(map(step, s0))
    s2 = list(map(step, s1))
    assert not direct.meet(direct.meet(s0, s1), s2)
    for translated, original in [(s1, p), (s2, m+1)]:
        keys = sorted(set().union(*s0, *translated))
        def mixed(vectors):
            return (change * fmpz_mat([[v.get(k, 0) for k in keys] for v in vectors])).tolist()
        left, right = mixed(s0), mixed(translated)
        for r in range(s):
            w = s-r
            common = 2*w-fmpz_mat(left[:w]+right[:w]).rank()
            expected = max(0, original-(1 if mutate else 2)*r)
            assert common == expected, (short, m, b, s, original, r, common, expected)
            if original == m+1:
                ceil = 1+(n-1)//(n-w)
                assert ceil == (3 if b == 1 and common else 2)
    return s


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    cases = [(True, 1, 1), (True, 2, 1), (True, 2, 2), (False, 2, 2),
             (True, 3, 1), (False, 3, 2)]
    dimensions = [sample(*case, args.mutate) for case in (cases[:1] if args.base else cases)]
    print(sum(dimensions), "subspaces checked at both steps. Full dimensions:", dimensions)
