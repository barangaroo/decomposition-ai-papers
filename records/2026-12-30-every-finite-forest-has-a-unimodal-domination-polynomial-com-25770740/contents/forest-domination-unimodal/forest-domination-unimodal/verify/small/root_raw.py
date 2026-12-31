"""Independent replay of all ten potential rows with the stronger last step."""

import json
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent / "variance"))
from moments import O, a, m, expand


def verify(row, binary):
    mode, left, right, price, limit, split, coeff = row
    assert all(isinstance(x, int) for x in coeff)
    with subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        stream = proc.stdin
        print(left, right, limit, split, file=stream)
        for support, x, y in ((1, 1, 0), (1, 0, 0), (1, 0, 1),
                              (1, 1, 1), (0, 1, 0), (0, 1, 1)):
            forms, mult = expand(mode, price, coeff, support, x, y)
            if support and x and not y:
                assert len(forms) == 6
                unit = (O // 25) * 3 if mode else (O // 10) * 9 * a * a
                forms[5] = forms[5] - m * mult * m * unit
            axes = [0]
            if x:
                axes.extend(range(1, 4 - mode))
            if y:
                axes.extend(range(4, 5 if support else 7 - mode))
            print(support, x, y, len(axes), len(forms), file=stream)
            for form in reversed(forms):
                print(len(form), file=stream)
                for powers, value in form.terms():
                    q, u, v, b, w, rho, el = powers[:7]
                    i, j = (axes.index(z) for z in range(7) for _ in range(powers[z + 7]))
                    print(value, i, j, el, rho, q, v, u, w, b, file=stream)
        stream.close()
        lines = proc.stdout.read().splitlines()
        assert proc.wait() == 0
        assert [int(row.split()[0]) for row in lines] == list(range(6))
        count = int(lines[-1].split()[1])
        assert count > 0
    print(mode, left, right, price, count, flush=True)
    return count


def main(binary):
    data = json.loads((root / "extra.json").read_bytes())
    data.extend(json.loads((root.parent / "variance/potentials.json").read_bytes()))
    total = 0
    for mode in (1, 0):
        selected = sorted(r for r in data if r[0] == mode and 455 <= r[1] and r[2] <= 545)
        assert [r[1] for r in selected] == [455, 470, 490, 510, 530]
        assert [r[2] for r in selected] == [470, 490, 510, 530, 545]
        prices = [800, 785, 785, 785, 800] if mode else [560, 540, 520, 520, 560]
        assert [r[3] for r in selected] == prices
        for row in selected:
            total += verify(row, binary)
    print(total, "raw moment PSD calls over ten rows")


if __name__ == "__main__":
    main(sys.argv[1])
