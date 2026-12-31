"""Run every first-pass exact PSD check. No SDP solver or saved intermediate tensors."""

from itertools import combinations_with_replacement
from pathlib import Path
import json
import subprocess
import sys
from residual import residual, S

if not __debug__:
    raise SystemExit("Run without -O")

EXPECT = [
    (
        0,
        [375, 400, 440, 470, 490, 510, 530, 560, 600, 625],
        [1000, 820, 620, 540, 520, 520, 600, 780, 1000],
    ),
    (
        1,
        [
            250,
            280,
            300,
            330,
            375,
            400,
            440,
            470,
            490,
            510,
            530,
            560,
            600,
            625,
            680,
            750,
        ],
        [
            1750,
            1550,
            1230,
            1140,
            960,
            940,
            840,
            785,
            785,
            785,
            860,
            940,
            960,
            1140,
            1180,
        ],
    ),
]
KINDS = [(0, 1, 1), (0, 1, 0), (1, 1, 1), (1, 1, 0), (1, 0, 1), (1, 0, 0)]


def emit(f, k, low, high, price, co, kind):
    ps, _ = residual(k, price * (S // 1000), co, *kind)
    sup, left, right = kind
    assert len(ps) == 5 + (sup and not right)
    print(k, *kind, f"0.{low:03d}", f"0.{high:03d}", len(ps), file=f)
    axes = [0]
    if left:
        axes += list(range(1, 4 - k))
    if right:
        axes += list(range(4, 5 if sup else 7 - k))
    triangle = {
        pair: i for i, pair in enumerate(combinations_with_replacement(axes, 2))
    }
    for poly in ps:
        print(len(poly), file=f)
        for ex, c in poly.terms():
            i, j = (h for h, j in enumerate(ex[7:]) for _ in range(int(j)))
            print(*ex[:7], triangle[i, j], int(c) * (2 if i == j else 1), file=f)


def main(binary):
    rows = json.loads(Path(__file__).with_name("potentials.json").read_text())
    want = [[k, l, r, p] for k, X, T in EXPECT for l, r, p in zip(X, X[1:], T)]
    assert [rec[:4] for rec in rows] == want
    count = 0
    for k, l, r, p, limit, cut, co in rows:
        assert all(type(i) is int for i in co)
        assert cut in (0, 1) and 7 <= limit <= 20
        with subprocess.Popen(
            [binary, str(limit), str(cut)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        ) as child:
            for kind in KINDS:
                emit(child.stdin, k, l, r, p, co, kind)
            child.stdin.close()
            out = child.stdout.read().splitlines()
            assert child.wait() == 0 and len(out) == 6, out
        for line, kind in zip(out, KINDS):
            data = line.split()
            assert data[:6] == [
                f"0.{l:03d}",
                f"0.{r:03d}",
                str(k),
                "".join(map(str, kind)),
                "ok",
                "tested",
            ]
            assert int(data[6]) > 0 and data[9:11] == ["faults", "0"]
        count += int(data[6])
        print(k, l, r, p, "checks", data[6], flush=True)
    print(
        "All 24 bands and 144 transitions passed.",
        count,
        "PSD calls including subdivisions.",
    )


if __name__ == "__main__":
    main(sys.argv[1])
