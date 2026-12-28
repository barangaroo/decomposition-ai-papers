"""Symbolic tests for arbitrary multiplicities and at most four distinct sizes."""

from pathlib import Path
from itertools import accumulate
import argparse
import sys
import time
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify import Palette, blocks, valid


class Grouped(Palette):
    """Use a coordinate per ordinary group. A step excludes a single colour in that group."""

    def __init__(self, s, mass):
        self.mass = mass
        super().__init__([s[0] ** 0, *s])
        self.B = B = sum(mass)
        self.P = P = [B * x - y for x, y in zip(self.S, self.S[1:])]
        self.W = P[1]
        self.tn = P[1] * self.S[2] - B * P[2]
        self.td = P[2]
        self.w = tuple(w * (x - self.t) for x, w in zip(s, mass))

    def E(self, x):
        return sum(a * b for a, b in zip(self.mass, x))


def parameters(q, last, base=False):
    gaps = q - int(q == 4)
    ctx = fmpz_mpoly_ctx.get(
        tuple(f"x{i}" for i in range(gaps)) + tuple(f"y{i}" for i in range(q - 1))
    )
    xx = ctx.gens()
    s = list(accumulate((ctx.constant(1), *xx[:gaps])))[q != 4 :]
    low = [1] * (q - 1)
    if q == 2:
        low[0] = 4 - last
    w = [d * p + y for d, p, y in zip(low, s, xx[gaps:])] + [last * s[-1]]
    if base:
        values = [1] * (gaps) + [0] * (q - 1)
        if q != 4:
            values[0] = 0
        s = [int(t(*values)) for t in s]
        w = [int(t(*values)) for t in w]
    return Grouped(s, w)


REFERENCE = {
    (2, 1): [(5, 84), (18, 2772), (23, 2854), (36, 5573)],
    (2, 2): [(5, 85), (18, 2947), (23, 3201), (36, 6034)],
    (3, 1): [(6, 802), (72, 338146), (59, 346224), (144, 1371235)],
    (3, 2): [(6, 821), (72, 341466), (59, 355986), (144, 1390755)],
    (4, 1): [(7, 3282), (200, 6942949), (157, 18447467), (400, 37593137)],
    (4, 2): [(7, 3328), (200, 7003949), (157, 18768967), (400, 37912284)],
}


def verify(q, last, base=False, mutate=False):
    m = parameters(q, last, base)
    start = time.monotonic()
    result = []
    for kind in ("basic", "triple", "pair", "adj"):
        count = volume = degree = 0
        for ij, entries in blocks(m, kind):
            for name, v in entries:
                if mutate and name == "block" and ij == (1, 1):
                    v = -v
                assert valid(name, v), (
                    q,
                    last,
                    kind,
                    ij,
                    name,
                    "coefficient or strict sign",
                )
                count += 1
                if not base and v:
                    volume += len(v)
                    degree = max(degree, int(v.total_degree()))
        result.append((count, volume))
        if not base:
            print(
                q,
                last,
                kind,
                count,
                volume,
                degree,
                flush=True,
            )
    if not base:
        assert result == REFERENCE[q, last], (q, last, result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--groups", nargs="+", choices=[2, 3, 4], default=[2, 3, 4], type=int
    )
    p.add_argument("--base", action="store_true")
    p.add_argument("--mutate", action="store_true")
    a = p.parse_args()
    for n in a.groups:
        for l in [1, 2]:
            verify(n, l, True)
            if not a.base:
                verify(n, l, False, a.mutate)
    assert not a.mutate
    print("All grouped tests confirmed for", a.groups, "distinct ordinary weights:", "boundary points only" if a.base else "coefficients and boundary points")
