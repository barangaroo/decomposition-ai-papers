"""Check B for the twenty-one-direction bound, sharing no code with check21.py and hole21.c.

1. Covering cutoff by a different facet computation: for every five rows that are linearly independent,
   solve n.r = 1 exactly (Fraction Gauss-Jordan); the plane is a supporting facet when n.r <= 1 for all
   rows, at squared distance 1/(B^2 |n|^2) from 0 after scaling.  Five rows that are affinely independent
   but span a plane through 0 must not support the hull (this proves 0 is interior, so every facet plane
   misses 0 and is found by the first case).
2. Hole bounds from hole21b.c (16-way refinement, exact Jacobian maximum with isqrt, pi > 314159/100000).
3. Cap areas from the exact formula for a spherical cap on S^4: a cap of angular radius theta has
   normalised area (3/4)(2/3 - cos(theta) + cos(theta)^3/3), with cos(theta)^2 = 8(1-a)/5 at the
   gnomonic radius of Lemma 7; cos(theta) is rounded up (the area decreases in cos(theta)).

Run from verify/:  python3 -B check21b.py
"""
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; run without -O")

HERE = Path(__file__).resolve().parent
ROWS = HERE.parent / "data" / "D21_rows.txt"
LEVEL = 9


def solve(m, rhs):
    """Exact Gauss-Jordan; returns the solution, or None if m is singular."""
    n = len(m)
    a = [[F(x) for x in row] + [F(y)] for row, y in zip(m, rhs)]
    for c in range(n):
        p = next((i for i in range(c, n) if a[i][c] != 0), None)
        if p is None:
            return None
        a[c], a[p] = a[p], a[c]
        piv = a[c][c]
        a[c] = [x / piv for x in a[c]]
        for i in range(n):
            if i != c and a[i][c] != 0:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    return [a[i][n] for i in range(n)]


def rank(vectors):
    a = [[F(x) for x in v] for v in vectors]
    r = 0
    for c in range(len(a[0]) if a else 0):
        p = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                f = a[i][c] / a[r][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def null_vector(m):
    """A nonzero n with m n = 0 for a 5x5 integer matrix of rank 4."""
    for drop in range(5):
        sub = [row for row in m]
        # fix coordinate `drop` = 1 and solve the remaining 4 unknowns from 4 independent rows
        for rows4 in combinations(range(5), 4):
            mm = [[sub[i][j] for j in range(5) if j != drop] for i in rows4]
            rhs = [-sub[i][drop] for i in rows4]
            x = solve(mm, rhs)
            if x is not None:
                n = x[:drop] + [F(1)] + x[drop:]
                if all(sum(F(a) * b for a, b in zip(row, n)) == 0 for row in m):
                    return n
    raise AssertionError("no null vector")


def covering_cutoff(scale, rows):
    best = None
    facets = 0
    for idx in combinations(range(len(rows)), 5):
        m = [rows[i] for i in idx]
        n = solve(m, [1] * 5)
        if n is None:
            if rank([tuple(a - b for a, b in zip(rows[i], rows[idx[0]])) for i in idx[1:]]) == 4:
                v = null_vector(m)
                vals = [sum(F(a) * b for a, b in zip(r, v)) for r in rows]
                assert min(vals) < 0 < max(vals), ("a plane through 0 supports the hull", idx)
            continue
        vals = [sum(F(a) * b for a, b in zip(r, n)) for r in rows]
        if max(vals) <= 1:
            facets += 1
            d2 = 1 / (scale * scale * sum(x * x for x in n))
            best = d2 if best is None or d2 < best else best
        else:
            assert min(vals) < 1, ("0 outside the hull", idx)
    assert facets > 0
    return best, facets


def cap_area_lower(a):
    """Normalised area of the spherical cap of Lemma 7 at s = a, rounded down."""
    c2 = F(8) * (1 - a) / 5
    k = 10 ** 12
    c_hi = F(isqrt((c2 * k * k).numerator // (c2 * k * k).denominator) + 1, k)
    assert c_hi * c_hi >= c2 and 0 < c_hi < 1
    return F(3, 4) * (F(2, 3) - c_hi + c_hi ** 3 / 3)


BANDS = ((F(189, 500), F(191, 500)), (F(191, 500), F(97, 250)), (F(97, 250), F(197, 500)), (F(197, 500), F(2, 5)))


def main():
    lines = ROWS.read_text().split("\n")
    scale = int(lines[0])
    rows = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
    assert len(rows) == 21

    s_a, facets = covering_cutoff(scale, rows)
    assert s_a > F(189, 500)
    print(f"1. cutoff by n.r = 1 facets: {facets} supporting facet subsets; s_a = {float(s_a):.9f} > 189/500")

    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "hole21b"
        subprocess.run(["cc", "-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", str(HERE / "hole21b.c"), "-o", str(exe)], check=True)
        worst = F(0)
        for a, b in BANDS:
            out = subprocess.run([str(exe), str(ROWS), str(b.numerator), str(b.denominator), str(LEVEL)],
                                 capture_output=True, text=True)
            assert out.returncode == 0, out.stderr
            num, den = map(int, out.stdout.split("hole <=")[1].split("/"))
            hole = F(num, den)
            cap = cap_area_lower(a)
            ratio = hole / cap
            assert ratio < F(4, 5)
            worst = max(worst, ratio)
            print(f"2. band [{a}, {b}]: hole <= {float(hole):.6e}, cap >= {float(cap):.6e}, ratio <= {float(ratio):.4f} < 4/5")
    print(f"3. largest ratio {float(worst):.4f} < 4/5; Haar success probability >= 3/5 "
          f"(with this check alone: >= {float(1 - worst / 2):.4f})")
    print("all assertions held: I(W) <= 21 for every body of constant width in R^5 (given Lemmas 6-8 of the paper)")


if __name__ == "__main__":
    sys.exit(main())
