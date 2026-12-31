"""Centred losses at the terminal support node. The other five transitions are unchanged."""

from itertools import combinations_with_replacement
from pathlib import Path
import json
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "variance"))
from check import KINDS, emit
from residual import S, m, q, residual


def terminal(file, k, low, high, price, co):
    forms, factor = residual(k, price * (S // 1000), co, 1, 1, 0)
    assert len(forms) == 6
    # The final inequality tests h_P, scaled by S and the positive multiplier.
    if k:
        credit = 12 * S // 100
    else:
        credit = (90 * S // 100) * (1 - q)**2
    if "--mutate" in sys.argv:
        credit *= 100
    forms[-1] -= credit * factor * m**2
    print(k, 1, 1, 0, f"0.{low:03d}", f"0.{high:03d}", 6, file=file)
    pairs = list(combinations_with_replacement(range(4 - k), 2))
    for f in forms:
        print(len(f), file=file)
        for ex, coeff in f.terms():
            i, j = (idx for idx, deg in enumerate(ex[7:]) for _ in range(deg))
            print(*ex[:7], pairs.index((i, j)), int(coeff) * (1 + (i == j)), file=file)


def main(binary):
    old = json.loads((here.parent / "variance/potentials.json").read_text())
    rows = json.loads((here / "extra.json").read_text()) + [
        row for row in old if 470 <= row[1] < 530
    ]
    expected = [
        (i, lo, hi, p[i]) for i in (0, 1)
        for lo, hi, p in [
            (455, 470, (560, 800)), (470, 490, (540, 785)), (490, 510, (520, 785)),
            (510, 530, (520, 785)), (530, 545, (560, 800)),
        ]
    ]
    assert sorted(tuple(row[:4]) for row in rows) == expected
    total = 0
    for k, l, r, p, L, cut, c in rows:
        assert 7 <= L <= 20 and cut in (0, 1) and all(type(x) is int for x in c)
        # On previously verified rows only the terminal step changes.
        kinds = KINDS if l in (455, 530) else [(1, 1, 0)]
        with subprocess.Popen([binary, str(L), str(cut)], text=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            for kind in kinds:
                if kind == (1, 1, 0):
                    terminal(proc.stdin, k, l, r, p, c)
                else:
                    emit(proc.stdin, k, l, r, p, c, kind)
            proc.stdin.close()
            output = proc.stdout.read().splitlines()
            assert proc.wait() == 0 and len(output) == len(kinds), output
        for line, kind in zip(output, kinds):
            result = line.split()
            assert result[:6] == [f"0.{l:03d}", f"0.{r:03d}", str(k),
                                  "".join(map(str, kind)), "ok", "tested"]
            assert int(result[6]) > 0 and result[9:11] == ["faults", "0"]
        total += int(result[6])
        print(k, l, r, p, result[6], flush=True)
    print(total, "integer PSD calls, 4 new rows and 6 terminal rechecks")


if __name__ == "__main__":
    main(sys.argv[1])
