"""Independent interpolation check of the three full-mode updates.

The algorithm uses only the input tensor. This checker uses the hidden
factors solely to predict the three matrices by cardinal polynomials.
All primary minima are also checked by entrywise differentiation.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys

import check
import direct
import short

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def cardinal(points, x):
    return [prod(Q(x-v, y-v) for j, v in enumerate(points) if j != i)
            for i, y in enumerate(points)]


def expected(a, b, c, start):
    """Closed forms for each selected column, including the last solve."""
    p = b[start.anchor]
    u, v = c[start.g], c[start.h]
    r = len(p)
    assert all(p) and all(u)
    d = [Q(y, x) for x, y in zip(u, v)]
    nodes = [Q(i, 2*r) for i in range(1, 2*r)]
    assert len(set(d)) == r and set(d).isdisjoint(nodes)
    left = [cardinal(nodes, pole) for pole in d]

    def expand(frame, w):
        return [sum(x*y for x, y in zip(row, w)) for row in frame]

    x, y, z = [], [], []
    for j, t in enumerate(nodes):
        ell = cardinal(d, t)
        x.append(expand(a, [u[i]*p[i]*left[i][j] for i in range(r)]))
        y.append(expand(b, [Q(ell[i], p[i]) for i in range(r)]))
        z.append(expand(c, [Q(ell[i], u[i]) for i in range(r)]))
    return x, y, z


def test(a, b, c, start):
    r, n = len(a[0]), len(a)
    tensor = check.tensor(a, b, c)
    out = short.fit(tensor, r, start)
    assert out.exact and not out.fallback and len(out.history) == 4
    assert out.factors == expected(a, b, c, start)
    assert check.nonzero_terms(out.factors) == 2*r-1
    old = out.history[0]
    cost = direct.squared_error(direct.residual(tensor, old))
    for mode, f in enumerate(out.history[1:]):
        assert all(len(block) == 2*r-1 for block in f)
        assert all(before == after for i, (before, after) in enumerate(zip(old, f)) if i != mode)
        loss = direct.stationary(tensor, f, mode)
        assert loss <= cost
        old, cost = f, loss
    assert cost == 0
    # The only accessible entries in the first two problems.
    for l, f in enumerate(out.history[1:3]):
        res = direct.residual(tensor, f)
        for k, i, j in product(range(n), repeat=3):
            seen = (k == start.g or (r > 1 and k == start.h)) and (l or j == start.anchor)
            assert res[k][i][j] == (0 if seen else tensor[k][i][j])
    return out


def powers(n, r):
    def frame(offset):
        return [[(offset+j)**i for j in range(r)] for i in range(n)]
    return frame(1), frame(2), frame(2*r+1)


def examples():
    count = 0
    tensors = set()

    def record(a, b, c, start):
        test(a, b, c, start)
        tensors.add(tuple(v for s in check.tensor(a, b, c) for row in s for v in row))

    for r, n in [(1, 1), (1, 3), (2, 2), (2, 4), (3, 3), (3, 5), (4, 4), (5, 6), (6, 7)]:
        a, b, c = powers(n, r)
        if (r, n) == (3, 3):
            for g, h in permutations(range(n), 2):
                for k in range(n):
                    record(a, b, c, short.Start(k, g, h))
                    count += 1
        elif (r, n) == (3, 5):
            for x, anchor, g in product((0, n-1), (0, n-1), (0, 1)):
                record(a, b, c, short.Start(anchor, g, 1-g, x))
                count += 1
        else:
            record(a, b, c, short.Start(n-1, 0, int(n > 1)))
            count += 1
    # Dense signed factors unrelated to the Vandermonde family.
    n, r = 7, 6
    rng = Random(101)
    a, b, c = [[[rng.randint(-17, 17) for _ in range(r)] for _ in range(n)] for _ in range(3)]
    record(a, b, c, short.Start(n-1, 0, 1))
    count += 1
    assert count == 34 and len(tensors) == 10
    print("Three-update fits matched by cardinal polynomials:", count)
    print("Distinct tensors:", len(tensors))
    print("Whole-mode gradients checked:", 3*count)


def distinctions():
    """Separate common interpolation from identical vectors and test the tie."""
    eye = [[1, 0], [0, 1]]
    b = [[1, 1], [1, -1]]
    c = [[1, 1], [5, 6]]
    t = check.tensor(eye, b, c)
    init = short.Start(0, 0, 1)
    three = short.fit(t, 2, init)
    four = short.als.fit(t, 2, short.als.coordinate(2, 2, (0, 0, 0)))
    assert three.exact and four.exact and not (three.fallback or four.fallback)

    def direction(y):
        u, v = y
        return u + v, u - v  # twice the coordinates in the B basis

    i, j = direction(three.factors[1][0])
    k, l = direction(four.factors[1][-3])
    assert -19*i == 23*j and 114*k == 115*l and i*l != j*k

    # The Gram matrices, cross-products and constant terms specify the
    # entire current objective. The two residuals carry different data.
    objectives = []
    for sign in (-1, 1):
        tensor = [eye, [[0, 3], [1, sign]]]
        run = short.fit(tensor, 2, init)
        assert run.exact and not run.fallback
        objectives.append((short.als.normal_data(tensor, run.history[0], 0),
                           direct.squared_error(tensor)))
        x = run.history[1][0]
        moment = [sum(j*j*col[a] for j, col in enumerate(x, 1))/16 for a in (0, 1)]
        assert moment == [3, sign]
        for mode, state in enumerate(run.history[1:]):
            direct.stationary(tensor, state, mode)
    assert objectives[0] == objectives[1]
    print("Nonparallel directions and distinct ties at equal objective confirmed.")


def stress():
    for filename in ("short.py", "short_check.py"):
        arg = str(Path(__file__).with_name(filename))
        p = subprocess.run([sys.executable, "-O", arg], text=True, capture_output=True)
        assert p.returncode != 0 and "Verification requires assertions" in p.stderr
    fallbacks = 0
    for n, r, expected_step in [(4, 4, 1), (6, 5, 2)]:
        t = check.sample(n, r, 101)
        run = short.fit(t, r, short.Start(n-1, 0, 1))
        assert not run.exact and run.fallback == expected_step
        fallbacks += 1
        for mode, state in enumerate(run.history[1:]):
            assert direct.stationary(t, state, mode) > 0
    # For n > r, the missing column must stay out of the residual
    # graph. Even a full-rank B can drop rank after the deletion.
    a, _, c = powers(3, 2)
    b = [[1, 1], [1, -1], [2, -2]]
    t = check.tensor(a, b, c)
    run = short.fit(t, 2, short.Start(0, 0, 1))
    assert not run.exact and run.fallback == 1
    assert direct.stationary(t, run.history[1], 0) == 126251
    fallbacks += 1
    # One or two matching nodes still give independent products. Matching
    # all poles yields zero product columns and an exact final fallback.
    a, b, c = powers(4, 3)
    for j in range(3):
        c[1][j] = Q(j+1, 6)
        t = check.tensor(a, b, c)
        run = short.fit(t, 3, short.Start(3, 0, 1))
        assert run.exact and run.fallback == (3 if j == 2 else 0)
        assert check.nonzero_terms(run.factors) == (3 if j == 2 else 5)
        if j == 2:
            fallbacks += 1
            # The interpolating solution may differ in slots invisible
            # to the final design. The independent-subset fallback zeroes them.
            interpolant = [[sum(row[i]*v for i, v in enumerate(cardinal(c[1], Q(k, 6))))
                            for row in c] for k in range(1, 6)]
            x, y, z = run.factors
            assert x[3:] == z[3:] == [[0]*4, [0]*4]
            assert [col[0] for col in interpolant[3:]] == [1, 1]
            assert z != interpolant and not direct.squared_error(direct.residual(t, (x, y, interpolant)))
        for mode, state in enumerate(run.history[1:]):
            direct.stationary(t, state, mode)
    rejected = 0
    for bad_rows, bad_rhs in [([[1, 2], [2, 4]], [0, 0]), ([[1], [2]], [1, 3])]:
        try:
            short.unique(bad_rows, bad_rhs, len(bad_rows[0]))
        except short.als.Singular:
            rejected += 1
        else:
            raise AssertionError("a broken system escaped")
    # Disturb an affine choice while leaving the entire first fit unchanged.
    a, b, c = powers(4, 3)
    t = check.tensor(a, b, c)
    init = short.Start(3, 0, 1)
    run = short.fit(t, 3, init)
    x, y, z = run.history[1]
    changed = [row[:] for row in x]
    for j, delta in enumerate((1, -2, 1)):
        changed[j][1] += delta
    assert direct.residual(t, (changed, y, z)) == direct.residual(t, (x, y, z))
    assert changed != expected(a, b, c, init)[0]
    assert fallbacks == 4 and rejected == 2
    print("Fallback cases:", fallbacks)
    print("Invalid systems rejected:", rejected)
    print("One kernel perturbation detected at equal residual.")


if __name__ == "__main__":
    examples()
    distinctions()
    stress()
