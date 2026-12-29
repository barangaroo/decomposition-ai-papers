"""Compare two fixed steps on fourteen small cases by two independent constructions."""
import argparse
from pathlib import Path
import sys

if not __debug__:
    sys.exit("Run without -O.")

import opposite as direct
import opposite_blocks as blocks


def step(v):
    # e1 -> e2 -> f1 -> f2 -> -e1
    return direct.switch(direct.exchange(v), (0,))


def intersections(short, m, b, mutate):
    pivots = {}
    queue = [direct.line(short, m, b)]
    roots = (direct.X, direct.Y, direct.Z) if short else (direct.Z, direct.Y, direct.T)
    while queue:
        v = queue.pop()
        if direct.insert(pivots, v):
            queue.extend(direct.act(root, v) for root in roots)
    s = list(pivots.values())
    g = [step(v) for v in s]
    gg = [step(v) for v in g]
    assert gg == [direct.switch(v, (0, 1)) for v in s]
    fourth = [step(step(v)) for v in gg]
    sign = (-1)**(m if short else b)
    assert fourth == [{k: sign*c for k,c in v.items()} for v in s]
    pair = direct.meet(s, g)
    opposite_pair = direct.meet(s, gg)
    trial = (opposite_pair, fourth) if mutate else (pair, gg)
    residual = len(direct.meet(*trial))
    control = len(direct.meet(opposite_pair, fourth))
    assert residual == 0, "the chosen step leaves a common vector through three flags"
    assert control == m+1
    return len(s), len(pair), residual, len(opposite_pair), control


def joint_rank(short, m, b):
    # Independent construction from the raising kernel, followed by a block matrix.
    s = [blocks.find_line(short, m, b)]
    for j in ((3, 2, 0) if short else (1, 2, 3)):
        lane = []
        for v in s:
            while v:
                lane.append(v)
                v = blocks.roots[j](v)
        s = blocks.compress(lane)
    r = len(s)
    sizes = []
    for signed in [(2, 3, 4, -1), (3, 4, -1, -2)]:
        move = blocks.change(signed)
        y = [move(v) for v in s]
        z = [move(v) for v in y]
        sizes.append(2*r - len(blocks.compress(s+y)))
        # Nullity of (u,v,w) -> (u-v,u-w). Negating columns preserves rank.
        joint = [{(i,k): c for k,c in v.items() for i in (0,1)} for v in s]
        joint.extend({(i,k): c for k,c in v.items()} for i,t in enumerate((y,z)) for v in t)
        sizes.append(3*r - len(blocks.compress(joint)))
    return r, *sizes


def check(base, mutate):
    cases = [(True, 1, 1)] if base else [
        (short, m, b) for short in (True, False)
        for b in ((1, 2, 3) if short else (2, 4))
        for m in sorted({b, b+1, 2*b})
    ]
    print("node M B | dim S | step g: pair triple | step g^2: pair triple")
    for short, m, b in cases:
        r, a, u, c, w = intersections(short, m, b, mutate)
        assert (r, a, u, c, w) == joint_rank(short, m, b)
        assert 0 < a < r and c == m+1
        assert (a > c if short else a == c)
        print(1 if short else 2, m, b, "|", r, "|", a, u, "|", c, w, flush=True)
    assert len(cases) == (1 if base else 14)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    check(args.base, args.mutate)
