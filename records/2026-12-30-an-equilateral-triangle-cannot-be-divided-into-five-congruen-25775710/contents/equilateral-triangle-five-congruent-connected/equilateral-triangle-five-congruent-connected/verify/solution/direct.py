"""Direct positive-scale tests at selected points of the two small-turn trees.

This is supplementary. It uses polynomial enclosures of actual rotations,
without the rescaled displacements or per-cell derivatives of the main proofs.
"""

import argparse
import subprocess as sp
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("checks require assertions")
sys.dont_write_bytecode = True

from spot import strict

ROOT = Path(__file__).resolve().parents[1]
CORNERS = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))


def vectors(header, n):
    # Integer directions on the simplex. It suffices for the samples to
    # satisfy the initial inequalities even without the allowed slack.
    j, k, e, f, *_ = header
    d3 = e if j < 3 else -e
    d4 = f if k < 3 else -f
    for indices in combinations_with_replacement(range(9), n):
        v = tuple(indices.count(t) for t in range(9))
        x, y, a, u, w, b, g, h, c = v
        if all(
            x + y - i - l >= m and l - y + 2 * m >= 0
            for i, l, m in [(0, 0, a), (u, w, a + d3 * b), (g, h, a + d4 * c)]
        ):
            yield v


def samples(lines, points):
    # Following equality into the left branch is enough for a point test.
    w = next(lines).split()
    if w[0] == b"H":
        if not points:
            skip = 2
            while skip:
                skip += 1 if next(lines).startswith(b"H ") else -1
            return
        a = tuple(map(int, w[1:]))
        assert len(a) == 9
        left, right = [], []
        for v in points:
            (right if sum(x * y for x, y in zip(v, a)) > 0 else left).append(v)
        yield from samples(lines, left)
        yield from samples(lines, right)
    else:
        assert w[0][:1] in (b"W", b"T") and len(w) == 1
        for v in points:
            yield v, w[0].decode()


def coefficients(b, D):
    # Rot(sqrt(3) b) = cos(sqrt(3) b) I + sin(sqrt(3) b)/sqrt(3) J
    c = 1 - F(3, 2) * b**2 + F(3, 8) * b**4
    t = b - F(1, 2) * b**3 + F(3, 40) * b**5
    return round(D * c), round(D * t)


class Model:
    def __init__(self, header, v, small):
        j, k, e, f, cap, size = header
        n = sum(v)
        max_turn = max(v[2::3])
        scale = F(size, 1000)
        if max_turn:
            scale = min(scale, F(cap * n, 10**6 * max_turn))
        if small:
            scale = F(1, 10**6)
        unit = scale / n
        self.D = D = lcm(10**24, unit.denominator)
        assert (D * unit).denominator == 1
        assert 0 < scale <= F(size, 1000) and unit * max_turn <= F(cap, 10**6)
        # An error allowance in the operator norm for each actual turn.
        err = (F(7, 4) * unit * max_turn) ** 6 / 720 + F(3, D)
        assert err < F(1, 10**12)
        self.pad = 300 * err
        self.signed = []
        values = (0,) * 6 + v
        for i, (code, orient) in enumerate(zip((0, 1, 3, j, k), (0, 0, 1, e, f))):
            u, w, a = values[3 * i : 3 * i + 3]
            p = tuple((code + (1 if code < 3 else -1) * r) % 3 for r in range(3))
            t = tuple(int(D * unit * y) for y in (-u - w, u, w))
            offset = tuple(t[p.index(l)] for l in range(3))
            c, z = coefficients(orient * a * unit, D)
            self.signed.append((p, offset, c, z))

    def mapping(self, i, x, reverse=False):
        # Homogeneous barycentric coordinates. First permute, then turn
        # about the permuted corner and add its specified shift.
        p, t, c, z = self.signed[i]
        q = sum(x)
        D = self.D
        a = CORNERS[p[0]]
        if reverse:
            u = [D * (x[j] - q * a[j]) - q * t[j] for j in range(3)]
            y = tuple(
                D * D * q * a[j] + c * u[j] - z * (u[j - 1] - u[(j + 1) % 3])
                for j in range(3)
            )
            assert sum(y) == q * D * D
            return tuple(y[j] for j in p)
        u = [x[p.index(j)] - q * a[j] for j in range(3)]
        y = tuple(
            q * (D * a[j] + t[j]) + c * u[j] + z * (u[j - 1] - u[(j + 1) % 3])
            for j in range(3)
        )
        assert sum(y) == q * D
        return y

    def evaluate(self, word):
        def move(x, j, i):
            return tuple(self.mapping(j, self.mapping(i, t, True)) for t in x)

        def require(x, k, sign):
            q = sum(x[0])
            assert all(sum(t) == q for t in x) and q > 0
            off = self.pad.numerator * q
            row = tuple(sign * t[k] * self.pad.denominator - off for t in x)
            rows.append(row)

        def inside(x):
            for j in range(3):
                require(x, j, 1)

        def other(x, k, i, depth):
            nonlocal max_depth
            max_depth = max(max_depth, depth)
            assert depth <= 2
            c = next(stream)
            if c == "M":
                b, j = int(next(stream)), int(next(stream))
                assert b in [0, 1] and j != b
                u = move(x, j, i)
                w = (b + 1) % 3
                y = tuple(t[-w:] + t[:-w] for t in u)
                t0 = (self.transfer(k, j, i) + w) % 3
                for h in range(5):
                    if h != 1 - b:
                        other(y, t0, h, depth + 1)
            elif c == "X":
                j, l, r = (int(next(stream)) for _ in range(3))
                assert j != l
                y = move(move(x, j, i), r, l)
                inside(y)
                t0 = self.transfer(self.transfer(k, j, i), r, l)
                for h in range(5):
                    if h != r:
                        other(y, t0, h, depth + 1)
            else:
                assert c in "abcdefghij"
                j, l = divmod(ord(c) - 97, 2)
                require(move(x, j, i), self.transfer((k + 1 + l) % 3, j, i), -1)

        stream = iter(word)
        rows = []
        max_depth = 0
        mode = next(stream)
        h = int(next(stream))
        if mode == "W":
            inside(CORNERS)
            for i in range(5):
                other(CORNERS, h, i, 0)
            strict(rows)
        else:
            assert mode == "T" and h in (0, 2)
            other((CORNERS[h],), h, h, 0)
            assert all(r[0] > 0 for r in rows)
        assert next(stream, None) is None
        return max_depth

    def transfer(self, k, j, i):
        return self.signed[j][0][self.signed[i][0].index(k)]


def test(name, full, mutate):
    counts = Counter()
    trees = 0
    with sp.Popen(["zstd", "-qdc", ROOT / name / "corner.zst"], stdout=sp.PIPE) as proc:
        lines = iter(proc.stdout)
        for head in lines:
            assert head.startswith(b"R ")
            header = tuple(map(int, head.split()[1:]))
            points = list(vectors(header, 6))
            if full:
                # Skip shared directions, whose normalized entries have
                # denominator dividing both 6 and 8.
                points.extend(v for v in vectors(header, 8) if gcd(*v) < 4)
            # Add two directions with all nine components positive.
            points.extend(
                v
                for v in [(8, 1, 3, 1, 2, 1, 3, 1, 1), (10, 1, 3, 2, 2, 2, 3, 1, 2)]
                if v not in points
            )
            assert len({tuple(q // gcd(*v) for q in v) for v in points}) == len(points)
            selections = list(samples(lines, points))
            assert len(selections) == len(points) > 20
            if not full:
                selections = (
                    sorted(selections, key=lambda w: (-len(w[1]), w[1]))[:4]
                    + selections[:: max(1, len(selections) // 5)]
                )
            for v, w in dict.fromkeys(selections):
                for small in (False, True):
                    instance = Model(header, v, small)
                    d = instance.evaluate("T0a" if mutate else w)
                    counts[w[0], d] += 1
            trees += 1
        assert proc.wait() == 0
    assert trees == (1 if name == "coupled" else 12)
    assert any(k[1] == 2 for k in counts)
    if full:
        assert sum(counts.values()) == (23244 if name == "tangent" else 1802)
    print(
        name,
        trees,
        "trees",
        sum(counts.values()),
        "positive-scale tests",
        dict(sorted(counts.items())),
        flush=True,
    )


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--all", action="store_true")
    p.add_argument("--mutate", action="store_true")
    args = p.parse_args()
    for part in ["tangent", "coupled"]:
        test(part, args.all, args.mutate)


if __name__ == "__main__":
    main()
