#!/usr/bin/env python3
"""Independent small checks, witness replays, mutation tests and guard tests."""
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from check import HERE, MASKS, cancellation, canonical, check_planes, global_check, inputs, stars
from micro_test import independent


REJECTED = []


def refuses(label, run, error):
    try:
        run()
    except error:
        print(f"Rejected {label}")
        REJECTED.append(label)
        return
    raise AssertionError(f"accepted {label}")


def trace():
    # Count all labeled cyclic rows directly, using Python integers.
    support = [set(i for i in range(9) if r >> i & 1) for r in MASKS]
    arcs = [[j for j, b in enumerate(support)
             if all((x-y) % 9 not in (0, 1, 8) for x in a for y in b)] for a in support]
    count = 0
    for i in range(76):
        v = [int(i == j) for j in range(76)]
        for _ in range(9):
            v = [sum(v[j] for j in a) for a in arcs]
        count += v[i]
    assert count == 22909432780
    return count


def constructions():
    square = [(x, y) for x, y in product(range(9), repeat=2) if (x+4*y) % 9 in (0, 2)]
    cube = [(x, y, z) for x, y, z in product(range(9), repeat=3) if (x+2*y+4*z) % 9 == 0]
    assert len(cube) == 81 and len(square) == 18 and independent(cube) and independent(square)
    for n, tail, expected in [(5, square, 1458), (6, cube, 6561)]:
        words = [a + b for a, b in product(cube, tail)]
        assert len(set(words)) == expected
        # Two words conflict exactly when they belong to a common binary box.
        used = bytearray(9**n)
        for w in words:
            for t in product(*[(i, (i-1) % 9) for i in w]):
                pos = 0
                for j in t:
                    pos = pos*9 + j
                assert used[pos] == 0
                used[pos] = 1
        assert sum(used) == expected * 2**n
        print(f"C9 power {n} has a packing of {len(words)} words")


def local_boundary():
    assert len(set(MASKS)) == 76 and 0 in MASKS and 257 not in MASKS and 511 not in MASKS
    for m in range(512):
        points = [(j,) for j in range(9) if m >> j & 1]
        assert (m in MASKS) == independent(points)
        if m in MASKS:
            assert canonical(m) in MASKS and canonical(canonical(m)) == canonical(m)
            assert bool(canonical(m) & 3) == bool(m & 3)
    # Reconstruct all boundary translations of the square touching (0,0).
    positions = [(a, b) for a, b in product(range(9), repeat=2)
                 if (-a) % 9 < 2 and (-b) % 9 < 2]
    assert set(positions) == {(0, 0), (8, 0), (0, 8), (8, 8)}


def plane_value(d, points):
    """P(T) = a_0 |T| + sum_rho a_rho h_rho(T), computed directly from the pairs of T."""
    profiles = [(a, b) for a in range(5) for b in range(a, 5) if b >= 2]
    assert len(profiles) == len(d["plane"]) - 1 == 12
    dist = lambda a: min(a % 9, (-a) % 9)
    h = dict.fromkeys(profiles, 0)
    for i, x in enumerate(points):
        for y in points[i + 1:]:
            h[tuple(sorted((dist(x[0] - y[0]), dist(x[1] - y[1]))))] += 1
    return d["plane"][0] * len(points) + sum(c * h[p] for c, p in zip(d["plane"][1:], profiles))


def main():
    for script in ("check.py", "cross.py", "micro_test.py", "stress.py"):
        process = subprocess.run([sys.executable, "-O", str(HERE / script)],
                                 text=True, capture_output=True)
        assert process.returncode != 0 and "RuntimeError" in process.stderr, script
    local_boundary()
    constructions()
    cases = inputs(HERE)
    square = [(x, y) for x in range(9) for y in range(9) if (x + 4 * y) % 9 in (0, 2)]
    assert len(square) == 18 and independent(square)
    values = [plane_value(d, square) for d, _ in cases]
    assert values == [-730012709637, 368998903521], values   # an individual plane may be negative
    print(f"18-word plane: P = {values[0]} (n = 5), {values[1]} (n = 6)")
    for d, stamp in cases:
        n = d["power"]
        assert global_check(d)["floor"] == {5: 1545, 6: 6773}[n]
        assert sha256((HERE / f"dual-{n}.json").read_bytes()).hexdigest() == stamp
        broken = deepcopy(d)
        broken["fourier"] = []
        refuses(f"absent Fourier terms at {n}", lambda: global_check(broken), AssertionError)
        broken = deepcopy(d)
        broken["fourier"][0][-1] = -1
        refuses(f"negative weight at {n}", lambda: global_check(broken), AssertionError)
        broken = deepcopy(d)
        broken["occupied"][0] = 1
        refuses(f"positive repeated label at {n}", lambda: stars(broken), AssertionError)
        broken = deepcopy(d)
        broken["empty"][1] = 10**15
        refuses(f"positive mixed labels at {n}", lambda: stars(broken), AssertionError)
        broken = deepcopy(d)
        broken["plane"][1] = True
        refuses(f"Boolean coefficient at {n}", lambda: global_check(broken), AssertionError)
        if n == 6:
            broken = deepcopy(d)
            broken["point_debit"] -= 1
            refuses("one unit too little per word", lambda: cancellation(broken), AssertionError)
            broken = deepcopy(d)
            broken["threshold"] += 1
            refuses("gap before the threshold", lambda: global_check(broken), AssertionError)
            broken = deepcopy(d)
            broken["threshold"] -= 1
            refuses("unfunded credit", lambda: cancellation(broken), AssertionError)
    sample = [deepcopy(d) for d, _ in cases]
    sample[0]["plane"][0] = -10**15
    refuses("negative nonempty plane", lambda: check_planes(sample), subprocess.CalledProcessError)
    a, b = (json.loads((HERE / name).read_text()) for name in ("expected_check.json", "expected_cross.json"))
    assert len(cases) == len(a["exact"]) == len(b["exact"]) == 2
    for (d, stamp), left, right in zip(cases, a["exact"], b["exact"]):
        assert stamp == left["sha256"] == right["sha256"]
        for k in ("power", "upper", "floor"):
            assert left[k] == right[k]
        assert d["power"] == left["power"]
    assert a["local"]["minimum_nonempty"] == b["minimum_nonempty"]
    assert a["local"]["empty"] == b["empty"]
    assert trace() == b["labeled"]
    print(f"Both replays agree, the transfer-matrix count matches, {len(REJECTED)} mutants rejected")


if __name__ == "__main__":
    main()
