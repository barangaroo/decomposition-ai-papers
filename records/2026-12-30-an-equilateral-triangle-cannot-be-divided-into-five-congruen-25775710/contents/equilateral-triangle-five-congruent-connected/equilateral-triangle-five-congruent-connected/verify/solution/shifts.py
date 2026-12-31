"""Independent upper bound on the shift and angle sum for every use of L in group 36."""

import argparse
import io
import json
import subprocess as sp
import sys
import tempfile
from copy import copy
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required")
sys.dont_write_bytecode = True
from spot import I, Poly, R, S, actual, center, dot, inv, lam, mt, mul, scale, sub

ROOT = Path(__file__).resolve().parents[1] / "turn"
SYM = (I, R, mul(R, R), S, mul(R, S), mul(mul(R, R), S))


def retain(rows):
    """Read one complete subtree. Retain only the routes to an L terminal."""
    row = next(rows)
    c = row[:1]
    if c in (b"H", b"S"):
        left, right = retain(rows), retain(rows)
        return (row, left, right) if left or right else None
    if c in (b"A", b"D"):
        child = retain(rows)
        return (row, child) if child else None
    if row == b"L\n":
        return (row,)
    assert row[:1] in b"CEGTVWY"
    return None


def extreme(key, path, mutate):
    """An affine upper bound, obtained at three specific angular endpoints."""
    codes = (3, (key[1] + 1) // 12, (key[2] + 1) // 12)
    assert key[0] == 36 and codes[1:] in ((2, 4), (2, 5), (4, 5))
    hard = key == (36, 23, 60)
    sigma, gamma = (F(143, 1000), F(14, 1000)) if hard else (F(18, 100), F(135, 10000))
    if mutate:
        sigma = F(0)
    cs = sn = cap = F(0)
    turns = []
    for idx, h, g in zip(key, path, codes):
        theta0 = 12 * g
        assert idx in (theta0 - 1, theta0)
        eta = 1 if idx == theta0 else -1
        j = actual(idx, h, int(eta > 0))
        turns.append(j)
        a, b, c, d = mul(j, inv(SYM[g]))
        assert b == -c and d == a + c and a * d - b * c == 1 and eta * c > 0
        t = abs(c) / (2 + a + d)
        bound = 2 * t - 2 * t**3 + F(18, 5) * t**5
        assert 0 < bound <= gamma
        cap += bound
        cs += (a + d) / 2
        sn += (-1 if g >= 3 else 1) * c / 2

    def gap(v):
        m, n = v[:2]
        z = center(2, v)
        result = (
            sigma
            - cap
            - 3
            + sum(lam(z[i])[g % 3] for i, g in enumerate(codes, 2))
            + (m + n) * cs
            + (m - n) * sn
        )
        # Compare with direct application of all three endpoint matrices.
        assert result == sigma - cap - 3 + sum(
            lam(sub(z[i], mt(turns[i - 2], (m, n))))[g % 3]
            for i, g in enumerate(codes, 2)
        )
        return result

    start = gap((0,) * 6)
    f = (start, *(gap(tuple(int(i == j) for i in range(6))) - start for j in range(6)))
    denom = lcm(*(a.denominator for a in f))
    return tuple(int(a * denom) for a in f), denom


def evaluate(key, pruned, mutate=False, initial=(1, 1, 1)):
    count = vertices = 0
    closest = F(1)
    forms = {}

    def go(tree, path, p):
        nonlocal count, vertices, closest
        row, *kids = tree
        if row[:1] == b"S":
            k = int(row[1:])
            assert 0 <= k <= 2
            for s, kid in enumerate(kids):
                if kid:
                    h = list(path)
                    h[k] = 2 * h[k] + s
                    go(kid, tuple(h), p)
            return
        if row[:1] in (b"A", b"D", b"H"):
            f = tuple(map(int, row.split()[-7:]))
            assert len(f) == 7 and any(f)
            for i, kid in enumerate(kids):
                if kid:
                    a = copy(p)
                    a.faces = p.faces.copy()
                    a.cut(scale(-1, f) if i == 0 and row[:1] == b"H" else f)
                    go(kid, path, a)
            return
        assert row == b"L\n"
        if path not in forms:
            forms[path] = extreme(key, path, mutate)
        w, d = forms[path]
        count += 1
        assert p.v
        for v in p.v:
            num = dot(w, v)
            assert num > 0, (key, path, num)
            if num * closest.denominator < closest.numerator * d * v[0]:
                closest = F(num, d * v[0])
        vertices += len(p.v)

    go(pruned, initial, Poly(2))
    return count, vertices, (10**12 * closest) // 1


def consume(rows, mutate=False):
    results = {}
    for header in rows:
        p, typ, a, x, b, y, c, z = header.split()
        assert p == b"P" and typ == b"2" and a == b"36" and x == y == z == b"1"
        k = tuple(map(int, (a, b, c)))
        assert k not in results
        tree = retain(rows)
        if tree:
            results[k] = evaluate(k, tree, mutate)
            print(*k, *results[k], flush=True)
        else:
            results[k] = None
    return results


def hashed_lines(stream, sha):
    remain = b""
    while chunk := stream.read(1 << 20):
        sha.update(chunk)
        data = (remain + chunk).splitlines(keepends=True)
        remain = data.pop() if not data[-1].endswith(b"\n") else b""
        yield from data
    assert not remain


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mutate", action="store_true")
    cli.add_argument("--sample", action="store_true")
    args = cli.parse_args()
    if args.sample:
        data = sp.check_output(["zstd", "-qdc", Path(__file__).with_name("window.zst")])
        assert (
            sha256(data).hexdigest()
            == "e51d0ba8516a68b53b069162341c88fb547a9891f79003e0c4b2c1522b025d05"
        )
        lines = io.BytesIO(data)
        assert next(lines) == b"P 2 36 35 23 59 60 35\n"
        tree = retain(lines)
        assert next(lines, None) is None and tree is not None
        info = evaluate((36, 23, 60), tree, args.mutate, (35, 59, 35))
        assert info[0] == 383 and info[2] > 0
        print("Sample", *info, flush=True)
        return
    cache = ROOT / "certificates/turn-36.zst"
    sha = sha256()
    with (
        tempfile.TemporaryDirectory() as work,
        (ROOT / "turn-36.plan").open("rb") as plan,
    ):
        if cache.exists():
            cmd = ["zstd", "-qdc", cache]
        else:
            from arcs import build, install

            install(work)
            cmd = [build(Path(work) / "generate.cpp", work)]
        with sp.Popen(cmd, stdin=plan, stdout=sp.PIPE) as p:
            table = consume(hashed_lines(p.stdout, sha), args.mutate)
            assert p.wait() == 0
    record = json.loads((ROOT / "streams.json").read_text())["turn-36"]
    assert sha.hexdigest() == record["sha256"]
    assert list(table) == [(36, b, c) for b in range(72) for c in range(b, 72)]
    out = [x for x in table.values() if x]
    assert out
    print(
        len(out),
        "roots with L,",
        sum(v[0] for v in out),
        "uses,",
        sum(v[1] for v in out),
        "vertices, minimum slack at least",
        min(v[2] for v in out),
        "/ 10^12",
    )


if __name__ == "__main__":
    main()
