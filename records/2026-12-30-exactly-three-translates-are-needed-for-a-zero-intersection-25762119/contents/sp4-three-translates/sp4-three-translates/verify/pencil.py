"""Finite checks of the two top coefficients of the varying binary pencil."""
import argparse
from math import comb, gcd
import sys

if not __debug__:
    sys.exit("Run without -O.")


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            a = pivots[j]
            row = [a[j]*v - row[j]*w for v, w in zip(row, a, strict=True)]
            g = gcd(*row)
            if g > 1:
                row = [v//g for v in row]
    return len(pivots)


def pencil(m, d, n, single):
    # F and G have binary degree k, multiplied by (X+cY)^n. Omit invisible terms.
    k = m+d-n
    count = min(m, k)+1
    rows = []
    for c in range(1, 2 if single else n+2):
        out = [[0]*(2*count) for _ in range(m+1)]
        for j in range(n+1):
            coeff = comb(n, j)*c**j
            for i in range(count):
                # X^i Y^(k-i) on the left, X^(k-i) Y^i on the right.
                if k-i+j >= d:
                    out[i+n-j][i] += coeff*comb(k-i+j, d)
                if k-i+n-j >= d:
                    out[m-i-j][i+count] -= coeff*comb(k-i+n-j, d)
        rows.extend(out)
    return 2*count - rank(rows)


def check(base, mutate):
    trials = 0
    for m in range(1, 2 if base else 13):
        for d in range(1, 2 if base else 9):
            for n in range(m+d+1):
                common = pencil(m, d, n, mutate)
                expected = m+1 if n == 0 else 0
                assert common == expected, (m, d, n, common, expected)
                trials += 1
        # With order zero every transverse degree is allowed.
        for n in range(m+1):
            assert pencil(m, 0, n, False) == m+1-n
    print(f"{trials} pencils passed, including both boundary degrees. Order-zero controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    check(args.base, args.mutate)
