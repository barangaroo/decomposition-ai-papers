"""Finite checks for the leaper theorem (Theorem 1). Exact integer arithmetic only.

Part A checks, for every leaper (a, b) with 1 <= a < b <= MAXLEN, the local
facts used in the upper-bound proof:
  * no three moves t, t', t - t' all in D (no equilateral triangle of side R);
  * for every s in D, the 14 cells {0, s} u {t, s + t : t in D \\ {s, -s}} are distinct;
  * for every such t, the cells -s and t - s lie outside that 14-cell list.
Part B checks the periodic witness of the proof (Section 3) for every pair
1 <= a < b <= MAXLEN: the predicate is periodic (checked at every point of
[-P, P)^2 for the period P), the selected density on a period cell is 7/16, and,
counting the eight neighbours directly in Z^2, every selected vertex of the period
cell has 0 selected neighbours and every unselected one has 0 or 7.
The script checks finitely many leapers; the proof covers all of them.
"""
import sys
from itertools import product
from math import gcd

MAXLEN = int(sys.argv[1]) if len(sys.argv) > 1 else 12


def moves(a, b):
    return {(i * u, j * v) for i, j in product((-1, 1), repeat=2) for u, v in ((a, b), (b, a))}


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def check_local(a, b):
    D = moves(a, b)
    assert len(D) == 8
    for t in D:
        for u in D:
            assert sub(t, u) not in D, ("equilateral triangle", a, b, t, u)
    for s in D:
        ms = (-s[0], -s[1])
        trans = D - {s, ms}
        assert len(trans) == 6
        cells = [(0, 0), s] + list(trans) + [add(s, t) for t in trans]
        assert len(set(cells)) == 14, (a, b, s)
        for t in trans:
            assert ms not in cells and sub(t, s) not in cells, (a, b, s, t)


def pattern(a, b):
    """The selected set of Section 3 (Theorem 1), as a predicate on Z^2, and a period."""
    scale = 1
    while a % 2 == 0 and b % 2 == 0:
        a, b, scale = a // 2, b // 2, scale * 2
    rotate = a % 2 == 1 and b % 2 == 1
    if rotate:
        a, b = (a + b) // 2, abs(a - b) // 2
    if b % 2:
        a, b = b, a
    assert a % 2 == 1 and b % 2 == 0 and a > 0 and b > 0 and a != b

    def selected(x, y):
        # residue class modulo `scale` in both axes; quotient coordinates
        x, y = x // scale, y // scale
        if rotate:
            x -= (x + y) % 2           # move the odd class onto the even class
            x, y = (x + y) // 2, (x - y) // 2
        if (x + y) % 2:
            return False               # odd checkerboard class: never selected
        if x % 2:
            return True                # odd-odd cells are selected
        X, Y = x // 2, y // 2          # even-even cell (2X, 2Y)
        in_C = (X + Y) % 2 == 0 and (X // b + Y // b) % 2 == 0
        return not in_C

    period = 4 * b * scale * (2 if rotate else 1)
    return period, selected


def check_witness(a, b):
    period, selected = pattern(a, b)
    D = moves(a, b)
    chosen = {(x, y) for x, y in product(range(period), repeat=2) if selected(x, y)}
    # exhaustive periodicity of the predicate (it is defined on Z^2): every point of
    # [-period, period)^2 agrees with its residue class in the period cell
    for x, y in product(range(-period, period), repeat=2):
        assert selected(x, y) == ((x % period, y % period) in chosen)
    assert 16 * len(chosen) == 7 * period * period
    # neighbour counts taken directly in Z^2 (no reduction modulo the period)
    for x, y in product(range(period), repeat=2):
        c = sum(selected(x + dx, y + dy) for dx, dy in D)
        if selected(x, y):
            assert c == 0, (a, b, x, y, c)
        else:
            assert c in (0, 7), (a, b, x, y, c)
    return period


if __name__ == "__main__":
    pairs = [(a, b) for a in range(1, MAXLEN + 1) for b in range(a + 1, MAXLEN + 1)]
    for a, b in pairs:
        check_local(a, b)
    periods = [check_witness(a, b) for a, b in pairs]
    print(f"leapers: local lemma and periodic witness checked for all {len(pairs)} pairs "
          f"1 <= a < b <= {MAXLEN} (largest period {max(periods)})")
