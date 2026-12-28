"""Exact one-vertex extensions in the cyclic group of order three."""
import argparse
from itertools import product

if not __debug__:
    raise SystemExit("This check requires assertions.")


def multiply(x, y):
    out = 0
    for a, b in product(range(3), repeat=2):
        if (x >> a) & 1 and (y >> b) & 1:
            out |= 1 << ((a+b) % 3)
    return out


ALL = range(8)
MUL = [[multiply(a, b) for b in ALL] for a in ALL]
UNIT = 1  # the singleton containing residue 0
STAR = [UNIT if b <= 1 else 7 for b in ALL]


def compose(entries, n):
    # Least closed table containing all given arrows, by saturation.
    x = list(entries)
    for i in range(n):
        x[i*n+i] |= UNIT
    while True:
        before = x[:]
        for i, j, k in product(range(n), repeat=3):
            x[i*n+k] |= MUL[x[i*n+j]][x[j*n+k]]
        if x == before:
            return tuple(x)


def guard(old, proposed, mutate):
    a, b, c, d, loops = proposed
    h = UNIT if mutate else STAR[loops]
    for k, (x, y) in enumerate(product((a, b), (c, d))):
        if MUL[MUL[x][h]][y] & ~old[k]:
            return False
    return True


def check(old, proposed, mutate):
    x, y, z, t = old
    a, b, c, d, loops = proposed
    res = compose((x, y, a, z, t, b, c, d, loops), 3)
    conservative = (res[0], res[1], res[3], res[4]) == old
    assert guard(old, proposed, mutate) == conservative, (old, proposed, res)
    return conservative


def run(base, mutate):
    old = (UNIT, UNIT, 0, UNIT)
    assert compose(old, 2) == old
    assert check(old, (1, 0, 0, 1, 0), mutate)
    assert not check(old, (1, 0, 0, 1, 2), mutate)
    print("The single excursion is safe until a nontrivial loop is admitted.")
    if base:
        return
    examples = [old, (1, 2, 4, 1), (1, 3, 0, 1), (7, 7, 0, 1), (7, 7, 7, 7)]
    counts = []
    for table in examples:
        assert compose(table, 2) == table
        counts.append(sum(check(table, args, mutate) for args in product(ALL, repeat=5)))
    assert counts[-1] == 8**5 and 0 < min(counts) < max(counts)
    print(f"{len(examples)*8**5} saturation comparisons passed. Safe counts {counts}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    run(args.base, args.mutate)
