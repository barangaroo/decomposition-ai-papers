"""Check A for the twenty-one-direction bound I(W) <= 21 in R^5 (Theorem 5 of the paper).

1. Facet enumeration (exact integers): the convex hull of the 21 scaled rows of data/D21_rows.txt
   contains the centred ball of squared radius s_a > 189/500, so every unit vector c has some scaled
   row p with p.c > sqrt(189/500).
2. For each of the four bands [a, b] of Table 2, the C99 certifier hole21.c bounds the normalised
   measure of the hole {c : p.c <= sqrt(b) for all scaled rows p} (integer arithmetic only), and the
   cap-area lower bound 3T^4/(16(1+T^2)^3) at the left endpoint a is compared with it: the ratio is < 4/5.
3. Hence every normal cone fails with probability < (4/5) * its normalised area, and a Haar rotation of
   the 21 directions illuminates the body with probability >= 1 - (4/5)(1/2) = 3/5.

Run from verify/:  python3 -B check21.py
"""
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; run without -O")

HERE = Path(__file__).resolve().parent
ROWS = HERE.parent / "data" / "D21_rows.txt"


def read_rows(path):
    lines = path.read_text().split("\n")
    scale = int(lines[0])
    rows = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
    return scale, rows


def det(m):
    # Fraction-free Bareiss elimination with row swaps.
    m = [list(r) for r in m]
    n, prev, sign = len(m), 1, 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if m[i][k]), None)
        if p is None:
            return 0
        if p != k:
            m[k], m[p] = m[p], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, r = divmod(m[k][k] * m[i][j] - m[i][k] * m[k][j], prev)
                assert r == 0
                m[i][j] = q
            m[i][k] = 0
        prev = m[k][k]
    return sign * m[-1][-1]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def facet_cutoff(rows, d):
    """Least squared distance from 0 to a supporting hyperplane through d affinely independent rows."""
    tested = supporting = 0
    best = None
    spans = False
    for idx in combinations(range(len(rows)), d):
        base = rows[idx[0]]
        diffs = [tuple(a - b for a, b in zip(rows[i], base)) for i in idx[1:]]
        normal = tuple((-1) ** i * det([r[:i] + r[i + 1:] for r in diffs]) for i in range(d))
        tested += 1
        if not any(normal):
            continue
        off = dot(base, normal)
        pos = neg = False
        for r in rows:
            t = dot(r, normal) - off
            pos |= t > 0
            neg |= t < 0
        spans |= pos or neg
        if pos and neg:
            continue
        if pos:
            off = -off
        assert off > 0, ("the origin must be interior", idx)
        supporting += 1
        ratio = F(off * off, dot(normal, normal))
        best = ratio if best is None or ratio < best else best
    assert spans and supporting > 0
    assert tested == comb(len(rows), d)
    return best, tested, supporting


BANDS = (  # (a, b, rational tangent radius T, cap area > 1/cap_den, hole < 1/hole_den, chart depth)
    (F(189, 500), F(191, 500), F(69, 1000), 240000, 900000, 32),
    (F(191, 500), F(97, 250), F(53, 500), 45000, 90000, 32),
    (F(97, 250), F(197, 500), F(29, 200), 13000, 19000, 32),
    (F(197, 500), F(2, 5), F(177, 1000), 6000, 7600, 34),
)


def check_bands(exe, bands, rows_path=ROWS):
    """Step 2 for a band table; returns the largest ratio (hole bound)/(cap area). Raises AssertionError."""
    # Band structure: consecutive, starting at the cutoff 189/500, ending at the universal bound 2/5.
    assert bands[0][0] == F(189, 500) and bands[-1][1] == F(2, 5)
    assert all(x[1] == y[0] for x, y in zip(bands, bands[1:]))
    worst = F(0)
    for a, b, t, cap_den, hole_den, depth in bands:
        assert F(3, 8) < a < b <= F(2, 5)
        # Lemma 7: a cone with s >= a > 3/8 contains a cap of gnomonic radius sqrt((a-3/8)/(1-a)) > T.
        assert (a - F(3, 8)) / (1 - a) > t * t
        cap = 3 * t ** 4 / (16 * (1 + t * t) ** 3)
        assert cap > F(1, cap_den)
        out = subprocess.run([str(exe), str(rows_path), "0", str(depth), str(hole_den), "weighted",
                              str(b.numerator), str(b.denominator)], capture_output=True, text=True)
        assert out.returncode == 0, out.stderr
        line = [l for l in out.stdout.splitlines() if l.startswith("density-weighted")][0]
        num, den = map(int, line.split("<=")[1].strip().split("/"))
        hole = F(num, den)
        assert hole < F(1, hole_den)
        ratio = hole / cap
        assert ratio < F(cap_den, hole_den) < F(4, 5)
        worst = max(worst, ratio)
        print(f"2. band [{a}, {b}]: hole <= {num}/{den} < 1/{hole_den}; cap > {float(cap):.6e} > 1/{cap_den}; ratio < {cap_den}/{hole_den}")
    return worst


def main():
    scale, rows = read_rows(ROWS)
    assert scale == 100002 and len(rows) == 21 and len(set(rows)) == 21
    assert all(len(r) == 5 and 0 < dot(r, r) <= scale * scale for r in rows)

    best, tested, supporting = facet_cutoff(rows, 5)
    s_a = best / (scale * scale)
    assert s_a > F(189, 500) > F(3, 8)
    print(f"1. facets: {tested} five-row subsets, {supporting} supporting; squared cutoff s_a = {float(s_a):.9f} > 189/500")

    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "hole21"
        subprocess.run(["cc", "-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", str(HERE / "hole21.c"), "-o", str(exe)], check=True)
        worst = check_bands(exe, BANDS)
    assert worst < F(4, 5)
    print(f"3. every band: failure probability < (4/5) * cone area (largest ratio {float(worst):.4f}); "
          f"Haar success probability >= 1 - (4/5)(1/2) = {1 - F(4, 5) * F(1, 2)}")
    print("all assertions held: I(W) <= 21 for every body of constant width in R^5 (given Lemmas 6-8 of the paper)")


if __name__ == "__main__":
    sys.exit(main())
