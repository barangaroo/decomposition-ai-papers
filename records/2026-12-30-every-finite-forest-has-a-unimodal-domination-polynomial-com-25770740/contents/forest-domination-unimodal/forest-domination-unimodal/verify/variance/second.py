"""Derive the transitions from raw moments and submit the polynomial tests to second.cpp."""

from moments import expand
import subprocess
import sys, json
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")


def verify(row, binary):
    k, l, r, d, tail, cut, c = row
    with subprocess.Popen(
        [binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as child:
        f = child.stdin
        print(l, r, tail, cut, file=f)
        for leaf in (1, 0):
            for x in [0, 1] if leaf else [1]:
                for y in (0, 1):
                    forms, _ = expand(k, d, c, leaf, x, y)
                    ids = [0]
                    if x:
                        ids += [1, 2] + ([] if k else [3])
                    if y:
                        ids += [4] + ([] if leaf else [5] if k else [5, 6])
                    print(leaf, x, y, len(ids), len(forms), file=f)
                    for p in reversed(forms):
                        print(len(p), file=f)
                        for ex, coeff in p.terms():
                            i, j = (
                                ids.index(t) for t in range(7) for _ in range(ex[t + 7])
                            )
                            q, u, v, b, w, rho, n = ex[:7]
                            print(coeff, i, j, n, rho, q, v, u, w, b, file=f)
        child.stdin.close()
        out = child.stdout.read().splitlines()
        assert child.wait() == 0
        assert [int(line.split()[0]) for line in out] == list(range(6))
    n, exact, subdivisions = map(int, out[-1].split()[1:])
    assert n > 0
    print(k, l, r, d, n, exact, subdivisions, flush=True)
    return n


def main(binary):
    data = json.loads(Path(__file__).with_name("potentials.json").read_text())
    assert len(data) == 24
    total = 0
    for z in (1, 0):
        rows = [b for b in data if b[0] == z]
        assert rows[0][1] == (250 if z else 375)
        assert rows[-1][2] == (750 if z else 625)
        assert all(t[2] == w[1] for t, w in zip(rows, rows[1:]))
        for rec in rows:
            total += verify(rec, binary)
    print(total, "integer PSD tests including recursive subdivisions")


if __name__ == "__main__":
    main(sys.argv[1])
