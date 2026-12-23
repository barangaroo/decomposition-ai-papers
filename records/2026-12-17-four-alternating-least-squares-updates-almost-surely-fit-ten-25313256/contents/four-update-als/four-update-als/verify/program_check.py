"""Independent checks on the total rule and the register cost bound."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import subprocess
import sys

import als
import check
import direct
import program

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def allowance(n, r):
    """Expand the upper count for m=2r-1 and k=8r-1."""
    return (28*r**4 + 32*r**3*n + 7777*r**3 + 800*r**2*n**2 + 452*r**2*n - 2725*r**2
            + 100*r*n**3 - 132*r*n**2 - 64*r*n + 413*r - 11*n**3 + 7*n**2 + n - 7)


def differences(c):
    """Coefficients of binom(d,i)*binom(e,j) in the slack polynomial.

    For r=1 set n=2+d. Otherwise set r=2+e and n=r+d. In both cases
    the degree in each variable is at most four. The nonnegative
    coefficients prove the inequality on the entire integer domain.
    """
    def slack(d, e, small):
        r = 1 if small else e+2
        n = 2+d if small else r+d
        return c*n**3*r - allowance(n, r)

    table = []
    for small in (True, False):
        for i in range(5):
            for j in range(1 if small else 5):
                table.append(sum((-1)**(i+j-p-q)*comb(i, p)*comb(j, q)*slack(p, q, small)
                                 for p in range(i+1) for q in range(j+1)))
    return table


def check_cost(p):
    n, r = p.n, p.r
    count = len(p.code) + sum(int(op == "/") for op, _, _ in p.code)
    # The first solve uses seven gates per row per frame column, since
    # the marks and the repeated block alias existing registers.
    assert count == p.cost() == allowance(n, r) - n*(9*r-2)
    assert count <= 4400*n**3*r


def solve(t, cols):
    """Ordinary Gauss-Jordan solve, with an all-zero return at dependence."""
    z = [[als.dot(row, v) for row in t] for v in cols]
    try:
        return als.linear(als.gram(cols), z)
    except als.Singular:
        return [[Q(0)] * len(t) for _ in cols]


def corrected(t, state, mode, proposal):
    """Solve a residual system on the earliest independent columns."""
    gram, rhs = als.normal_data(t, state, mode)
    pivots = als.independent(gram)
    err = [als.add(b, [als.dot(row, v) for v in als.transpose(proposal)], -1)
           for row, b in zip(gram, rhs)]
    adj = als.basic(gram, err, pivots)
    out = [als.add(v, u) for v, u in zip(proposal, adj)]
    assert als.normal(gram, rhs, out)
    return out


def first_mode(t, r, bits):
    frames = als.coordinate(len(t), r, bits)
    state, steps = als.schedule(r, frames)
    state, failed, _ = als.update(t, state, steps[0])
    assert not failed
    return state


def reference(t, r, bits):
    """Compute each proposal and each correction without the register program."""
    m, n = 2*r-1, len(t)
    first = first_mode(t, r, bits)
    x, y, z = first
    g, h = t[bits[2]], t[1-bits[2]]
    gt, ht = als.transpose(g), als.transpose(h)
    empty = [[Q(0)]*n for _ in range(r)]

    def block(w, j):
        return w[j*r:(j+1)*r]

    def weight(w, a):
        return [direct.times(v, a) for v in w]

    def choose(w, offset, data, a):
        left, right, marks = [row[:] for row in empty], [row[:] for row in empty], []
        for i in range(m):
            node = Q(i+1, m+1)
            cols = [w[6*r+i]]
            for j in range(1, r):
                u, v = block(w, offset)[j], block(w, offset+1)[j]
                cols.append(als.add(u, als.add(v, u, -1), node))
            coeff = solve(data, cols)
            for j in range(1, r):
                left[j] = als.add(left[j], coeff[j], a*(1-node))
                right[j] = als.add(right[j], coeff[j], a*node)
            marks.append(direct.times(coeff[0], a))
        return left, right, marks

    a = Q(1, m+2)
    u, v, marks = choose(x, 0, ht, a)
    diff = [als.add(hrow, grow, -1) for hrow, grow in zip(ht, gt)]
    yp = (u + v + weight(solve(ht, block(x, 2)), a) + weight(solve(diff, block(x, 3)), a)
          + weight(solve(gt, block(x, 4)), (m+1)*a) + weight(solve(gt, block(x, 5)), a) + marks)
    y = corrected(t, first, 1, yp)
    u, v, marks = choose(y, 2, h, Q(1, m))
    xp = empty*2 + u + v + solve(g, block(y, 4)) + empty + marks
    final_x = corrected(t, (x, y, z), 0, xp)
    products = [[a*b for a in col for b in row] for col, row in zip(final_x[-m:], y[-m:])]
    zp = empty*6 + solve(als.transpose(als.unfold(t, 2)), products)
    final_z = corrected(t, (final_x, y, z), 2, zp)
    return x, y, final_x, final_z, yp, xp, zp


def examples():
    a = [[1, 0], [0, 1], [0, 0]]
    b = [[1, 2], [3, 5], [0, 0]]
    c = [[1, 1], [2, 3], [1, 0]]
    yield check.tensor(a, b, c)
    yield check.tensor(a, [[1, 1], [100, 81], [0, 0]], c)
    yield check.tensor(a, b, [[0, 1], [2, 3], [1, 0]])
    yield check.tensor(a, [[1, 2], [3, 2], [0, 1]], [[1, 2], [2, 4], [1, 0]])
    yield [[[0]*3 for _ in range(3)] for _ in range(3)]
    yield [[[int(i == j == k) for j in range(3)] for i in range(3)] for k in range(3)]
    yield check.sample(3, 3, seed=13)
    yield [[[Q(i*j + 3*k + i + 1, 2*k+j+1) for j in range(3)] for i in range(3)] for k in range(3)]


def verify(p, t, ordinary):
    observed = p.evaluate(t, intermediate=True)
    ref = reference(t, p.r, p.tape)
    assert observed == ref
    frames = als.coordinate(p.n, p.r, p.tape)
    original = als.fit(t, p.r, frames, trace=True)
    state = original.history[0]
    err = direct.squared_error(direct.residual(t, state))
    for k, mode in enumerate((0, 1, 0, 2)):
        state = tuple(observed[k] if i == mode else state[i] for i in range(3))
        loss = direct.stationary(t, state, mode)
        assert loss <= err
        err = loss
        if ordinary:
            assert state == original.history[k+1]
    if ordinary:
        assert original.fallback == 0 and original.exact and err == 0
        assert observed[1:4] == observed[4:]
    return tuple(u != v for u, v in zip(observed[1:4], observed[4:])), err, original.fallback


def mutations(p):
    t = check.sample(p.n, p.r)
    changed = (("+", p.n**3, p.n**3),) + p.code[1:]
    damaged = replace(p, code=changed)
    malformed = replace(p, code=p.code[:-1])
    new = [list(row) for row in p.outputs[-1]]
    new[-1][1] = 0
    changed = replace(p, outputs=p.outputs[:-1] + (new,))
    # An invisible proposal address can be corrupted without changing any gradient.
    new = [list(row) for row in p.proposals[-1]]
    new[0][1] = 0
    hidden = replace(p, proposals=p.proposals[:-1] + (new,))
    assert hidden.evaluate(t) == p.evaluate(t)
    rejected = 0
    for run in (damaged.validate, lambda: check_cost(malformed),
                lambda: verify(changed, t, True), lambda: verify(hidden, t, True)):
        try:
            run()
        except AssertionError:
            rejected += 1
    assert rejected == 4


def main():
    assert len(differences(4400)) == 30 and min(differences(4400)) == 0
    assert min(differences(4358)) < 0
    assert allowance(2, 2) == 69741
    print("Cost bound by finite differences on two domains. Coefficients checked: 30")
    count = 0
    for n, r in ((2, 1), (2, 2), (3, 2), (4, 3)):
        tapes = product((0, 1), repeat=3) if (n, r) == (3, 2) else [(0, 0, 0)]
        for tape in tapes:
            p = program.build(n, r, tape)
            check_cost(p)
            verify(p, check.sample(n, r), True)
            count += 1
    assert count == 11
    p = program.build(3, 2, (0, 0, 0))
    results = [verify(p, t, False) for t in examples()]
    assert len(results) == 8
    assert [mark for mark, _, _ in results] == [
        (True, True, True), (False, True, True), (True, True, False), (False, False, True),
        (False, False, False), (True, True, True), (True, True, True), (False, True, True)]
    assert [loss for _, loss, _ in results] == [0, 0, 0, Q(37492, 5543), 0, 1, 0, 0]
    assert [stop for _, _, stop in results] == [2, 3, 2, 4, 2, 2, 2, 3]
    print(f"Register programs: {count} ordinary trajectories and {len(results)} boundary cases")
    print(f"Whole-mode gradients: {4*(count+len(results))}. Nonzero corrections: "
          f"{sum(sum(mark) for mark, _, _ in results)}")
    mutations(p)
    for name in ("program.py", "program_check.py"):
        run = subprocess.run([sys.executable, "-O", str(Path(__file__).with_name(name))],
                             capture_output=True, text=True, timeout=20)
        assert run.returncode and "Verification requires assertions" in run.stderr
    print("Four rejected mutations and two optimized-mode refusals")


if __name__ == "__main__":
    main()
