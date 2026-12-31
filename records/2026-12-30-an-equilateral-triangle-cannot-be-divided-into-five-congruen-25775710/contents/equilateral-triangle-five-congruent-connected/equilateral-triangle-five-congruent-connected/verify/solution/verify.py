"""Check the case split and, with --full, run both exact checks of every cover."""

import argparse
import gzip
import json
import re
import subprocess as sp
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
GROUPS = (*range(6), *range(36, 42))
ELEMS = tuple(permutations(range(3)))
E, R, S = (0, 1, 2), (1, 2, 0), (0, 2, 1)


def mul(x, y):
    return tuple(x[i] for i in y)


def inv(x):
    return tuple(x.index(i) for i in E)


def geometry():
    # The possibilities once the repeated tip has been identified.
    Fxy = mul(R, S)
    r2 = mul(R, R)
    mirror = mul(r2, S)
    assert {p for p in ELEMS if p[0] == 1} == {R, Fxy}
    assert {p for p in ELEMS if p[0] == 2} == {r2, mirror}
    assert mul(Fxy, R) == S and mul(Fxy, S) == R
    assert mul(mul(Fxy, mirror), S) == mirror
    assert mul(S, R) == mirror
    # Exchanging the first two placements under F restores the ordered pair.
    for h in (R, Fxy):
        assert mul(mul(Fxy, inv(h)), Fxy) == h
    # If D=1, every nonidentity symmetry occurs as a difference.
    for omit in ELEMS:
        m = set(ELEMS) - {omit}
        assert {mul(inv(q), p) for p, q in permutations(m, 2)} == set(ELEMS) - {E}
    normalize()
    print("Corner markings", dict(markings()), flush=True)


def markings():
    # After excluding three *used* tips, label possible preimages 0 and 1.
    # A unique holder gives a full tip. No full tip can occur at a split corner.
    patterns = Counter()
    for n in product((1, 2, 3), repeat=3):
        if sum(n) > 5:
            continue
        assert min(n) == 1
        for tips in product((0, 1), repeat=sum(n)):
            rows = [tips[sum(n[:k]) : sum(n[: k + 1])] for k in range(3)]
            full = {r[0] for r in rows if len(r) == 1}
            if any(not full.isdisjoint(r) for r in rows if len(r) > 1):
                continue
            assert all(len(set(r)) == 1 for r in rows)
            # For each parent vertex, record the two endpoint-ray labels
            # pulled back from the two parent sides there.
            for ray in product(tuple(product((0, 1), repeat=2)), repeat=3):
                if any(n[i] == 1 and ray[i][0] == ray[i][1] for i in range(3)):
                    continue
                matches = [
                    (i, j)
                    for i, j in combinations(range(3), 2)
                    if rows[i][0] == rows[j][0] and set(ray[i]) & set(ray[j])
                ]
                if matches:
                    patterns["pair"] += 1
                else:
                    assert sorted(n) == [1, 2, 2]
                    i, j = (k for k in range(3) if n[k] == 2)
                    assert len(full) == 1 and rows[i] == rows[j]
                    assert ray[i][0] == ray[i][1] != ray[j][0] == ray[j][1]
                    patterns["opposite"] += 1
    assert patterns == {"pair": 424, "opposite": 24}
    return patterns


def normalize():
    # All placements of a single full tip at the three different corners.
    rotation = mul(R, R)
    reflection = mul(rotation, S)
    for f in product(*[[p for p in ELEMS if p[0] == i] for i in range(3)]):
        possible = 0
        for order in ELEMS:
            g = tuple(
                mul(mul(inv(order), f[i]), mul(inv(f[order[0]]), order)) for i in order
            )
            assert g[0] == E and g[1][0] == 1 and g[2][0] == 2
            if g[1] == R:
                assert g[2] in (rotation, reflection)
                possible += 1
        assert possible >= 2

    # Angle in sixths of a turn and exponent of the reflection S.
    def compose(a, b):
        return (a[0] + (-1) ** a[1] * b[0]) % 6, a[1] ^ b[1]

    for e, k in product((0, 1), range(25)):
        x = F(k, 12)
        for second in ((2, 0), (2, 1)):
            reflect = (2, 1)
            new_prototype = compose(reflect, second)
            assert new_prototype == (0, 1 - second[1])
            assert compose(reflect, new_prototype) == second
            recovered = compose(compose(reflect, (x, e)), new_prototype)
            assert recovered == (2 - x, e ^ second[1])
            assert min(x, recovered[0]) <= 1


def base():
    # Positive control. A pair of congruent half triangles tiles T.
    f = mul(R, S)
    assert mul(f, f) == E
    for n in range(1, 11):
        for i in range(n + 1):
            for j in range(n - i + 1):
                x = (F(i, n), F(j, n), F(n - i - j, n))
                y = tuple(x[k] for k in f)
                r = [z[0] - z[1] for z in (x, y)]
                assert r[0] + r[1] == 0 and min(r) <= 0 <= max(r)
                assert sum(t > 0 for t in r) <= 1 and sum(t >= 0 for t in r) >= 1
    geometry()


def mirror_case():
    # Three representatives subdivide their first rotation interval once.
    with gzip.open(ROOT / "mirror/proof.txt.gz", "rt") as f:
        heads = [tuple(map(int, row.split()[1:])) for row in f if row.startswith("P ")]
    realized = Counter()

    def refl(x):
        parity, s = divmod(x, 60)
        sector, l = divmod(s, 10)
        return parity * 60 + ((1 - sector) % 6) * 10 + (9 - l)

    for i, h, j, k in heads:
        assert 0 <= i <= j < 120 and h in (1, 2, 3) and k == 1
        for a, b in {(i, j), (j, i), (refl(i), refl(j)), (refl(j), refl(i))}:
            realized[a, b, h] += 1
    halves = 0
    for q in product(range(120), repeat=2):
        values = tuple(realized[q + (d,)] for d in (1, 2, 3))
        assert values in ((1, 0, 0), (0, 1, 1))
        halves += values[1]
    assert len(heads) == 3663 and len({(i, j) for i, h, j, k in heads}) == 3660
    print(
        "Mirror case",
        len(heads),
        "boxes covering 14400 ordered angle pairs,",
        halves,
        "split",
        flush=True,
    )


def near_cases():
    def heads(name):
        with sp.Popen(
            ["zstd", "-qdc", ROOT / name / "corner.zst"], stdout=sp.PIPE
        ) as proc:
            a = [
                tuple(map(int, l.split()[1:]))
                for l in proc.stdout
                if l.startswith(b"R ")
            ]
            assert proc.wait() == 0
            return Counter(a)

    requested = []
    for x, y in combinations((2, 4, 5), 2):
        for i, j in product((-1, 1), repeat=2):
            a = (x, y, i, j)
            requested.append(a + (7000 if a == (2, 5, -1, 1) else 13500, 180))
    assert heads("tangent") == Counter(requested)
    assert heads("coupled") == Counter([(2, 5, -1, 1, 14000, 143)])

    def ids(p):
        lo = 36 * (p // 3) + 12 * (p % 3)
        return lo - 1, lo

    choices = {
        (36, ids(x)[(i + 1) // 2], ids(y)[(j + 1) // 2]): (x, y, i, j)
        for x, y, i, j, _, _ in requested
    }
    assert len(choices) == 12 and choices[36, 23, 60] == (2, 5, -1, 1)
    assert all(a in GROUPS and 0 <= b < c < 72 for a, b, c in choices)
    print("Twelve signed small-angle choices and one strengthened bound", flush=True)


def angles():
    # Multiplication by a+b*exp(i*pi/3). Sector reversal swaps a,b.
    def rot(r):
        d = 1 + r + r * r
        return (1 - r * r) / d, (2 * r + r * r) / d

    knots = [F(x, 1000) for x in (0, 107, 227, 367, 533, 738, 1000)]
    assert rot(knots[0]) == (1, 0) and rot(knots[-1]) == (0, 1)
    for r in knots:
        a, b = rot(r)
        assert a * a + a * b + b * b == 1 and min(a, b) >= 0
        assert rot((1 - r) / (1 + 2 * r)) == (b, a)
    for u, v in pairwise(knots):
        a, b = rot(u)
        c, d = rot(v)
        assert a * d > b * c
    assert {
        36 * parity + 6 * sector + j
        for parity, sector, j in product(range(2), range(6), range(6))
    } == set(range(72))
    assert set(GROUPS) == {36 * d + j for d in range(2) for j in range(6)}


def manifest(name, mutate=False):
    root = ROOT / name
    table = json.loads((root / "streams.json").read_text())
    if name == "cover":
        expected = {"cyclic": (0, (0,)), "swap": (3, GROUPS)}
    else:
        assert name == "turn"
        expected = {"turn-" + str(j): (2, (j,)) for j in GROUPS}
    assert set(table) == set(expected)
    total = Counter()
    for key, (kind, group) in expected.items():
        record = table[key]
        cli = ["turn", str(group[0])] if kind == 2 else [key]
        assert record["args"] == cli
        assert re.fullmatch("[a-f0-9]{64}", record["sha256"])
        z = record["counts"].split()
        assert z[:2] == ["group" if kind == 2 else "full", cli[0]]
        assert z[2::2] == [
            "roots",
            "leaves",
            "vertex_tests",
            "cuts",
            "restrictions",
            "angle_splits",
        ]
        counts = dict(zip(z[2::2], map(int, z[3::2]), strict=True))
        assert all(v > 0 for v in counts.values())
        assert counts["roots"] == len(group) * 72 * 73 // 2
        branch = (
            counts["leaves"] - counts["roots"] - counts["cuts"] - counts["angle_splits"]
        )
        assert branch == 0 if kind else branch >= 0 and branch % 2 == 0
        total.update(counts)
        keys = set()
        rows = (root / (key + ".plan")).read_text().splitlines()
        if mutate and key == "turn-36":
            # Missing one ordered pair must fail even before tree replay.
            rows = [r for r in rows if not r.startswith("2 36 23 60 ")]
        for row in rows:
            t, a, b, c, flags, plan = row.split()
            t, a, b, c = map(int, (t, a, b, c))
            assert t == kind and a in group and 0 <= b <= c < 72
            assert 0 <= int(flags) < 128
            assert not ({(a, b, c), (a, c, b)} & keys)
            keys.update(((a, b, c), (a, c, b)))
            waiting = 1
            for ch in plan:
                assert waiting > 0
                if ch == ".":
                    waiting -= 1
                elif ch in "012":
                    assert ch != "0" or kind != 0
                    waiting += 1
                else:
                    assert ch in "ABC" and kind == 0
                    waiting += 2
            assert waiting == 0
        assert keys == set(product(group, range(72), range(72))), key
        assert len(rows) == counts["roots"]
    print(name, dict(total), flush=True)
    return total


def run(path, *args):
    print("Running", path, *args, flush=True)
    sp.run([sys.executable, "-B", ROOT / path, *args], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    flags = p.add_mutually_exclusive_group()
    for mode in ("base", "mutate", "full", "short"):
        flags.add_argument("--" + mode, action="store_true")
    args = p.parse_args()
    base()
    run("solution/control.py")
    if args.base:
        print("Control and symmetry checks passed")
        return
    for path in (
        "angles/constants.py",
        "rotation/identities.py",
        "cyclic/verify.py",
        "solution/example.py",
    ):
        run(path)
    angles()
    mirror_case()
    near_cases()
    run("solution/direct.py", *(["--all"] if args.full else []))
    run("solution/bernstein.py", "--all")
    run("solution/shifts.py", "--sample")
    run("solution/spot.py", *(["--all"] if args.full else []))
    sizes = manifest("cover") + manifest("turn", args.mutate)
    assert sizes["roots"] == 25 * 2628
    print(
        "Case split and root lists checked. This does not replay the trees.", flush=True
    )
    if args.full or args.short:
        run("mirror/replay.py")
        run("mirror/replay.py", "--second")
        for folder in ("tangent", "coupled", "cover", "turn"):
            run(folder + "/verify.py", *(["--full"] if args.full else []))
        print(
            "All exact tree replays completed" if args.full else "Sample runs completed"
        )


if __name__ == "__main__":
    main()
