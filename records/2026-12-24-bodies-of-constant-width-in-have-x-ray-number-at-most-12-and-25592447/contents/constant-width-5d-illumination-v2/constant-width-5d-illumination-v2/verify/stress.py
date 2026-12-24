"""Attempts to break the twenty-one-direction certificate (Theorem 5): independent recomputation,
boundary cases, a numerical sanity check and mutation tests.  Every expectation is an assertion.

Run from verify/:  python3 -B stress.py
"""
import math
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; run without -O")

import check21
import check21b

HERE = Path(__file__).resolve().parent
ROWS = HERE.parent / "data" / "D21_rows.txt"


def rejected(fn):
    """True when fn raises AssertionError (a refused claim)."""
    try:
        fn()
    except AssertionError:
        return True
    return False


def main():
    scale, rows = check21.read_rows(ROWS)
    results = []

    # 1. The two facet computations agree exactly.
    a_best, _, a_sup = check21.facet_cutoff(rows, 5)
    b_best, b_sup = check21b.covering_cutoff(scale, rows)
    assert a_best / (scale * scale) == b_best and a_sup == b_sup == 156
    print(f"1. facet methods A and B agree: s_a = {b_best.numerator}/{b_best.denominator} (156 facets)")

    # 2. Base case: the 10 directions +-e_i have squared covering cosine exactly 1/5 (min max |c_i| = 1/sqrt 5).
    cross = [tuple(s * (1 if i == j else 0) for j in range(5)) for i in range(5) for s in (1, -1)]
    assert check21.facet_cutoff(cross, 5)[0] == F(1, 5)
    assert check21b.covering_cutoff(1, cross)[0] == F(1, 5)
    print("2. base case: +-e_i give squared cutoff exactly 1/5 in both facet methods")

    # 3. Boundary: removing any one of the 21 rows drops the cutoff below 3/8, so no 20-row subset passes step 1.
    drops = []
    for k in range(21):
        sub = rows[:k] + rows[k + 1:]
        try:
            s = check21.facet_cutoff(sub, 5)[0] / (scale * scale)
        except AssertionError:
            s = F(0)
        assert s <= F(3, 8)
        drops.append(s)
    print(f"3. boundary: every 20-row subset has squared cutoff <= {float(max(drops)):.4f} < 3/8")

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        e1, e2 = tmp / "hole21", tmp / "hole21b"
        for src, exe in (("hole21.c", e1), ("hole21b.c", e2)):
            subprocess.run(["cc", "-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", str(HERE / src), "-o", str(exe)], check=True)

        def hole_b(path, num, den, level):
            out = subprocess.run([str(e2), str(path), str(num), str(den), str(level)], capture_output=True, text=True)
            assert out.returncode == 0, out.stderr
            n, d = map(int, out.stdout.split("hole <=")[1].split("/"))
            return F(n, d)

        def hole_a(path, depth, budget, num, den):
            out = subprocess.run([str(e1), str(path), "0", str(depth), str(budget), "weighted", str(num), str(den)],
                                 capture_output=True, text=True)
            assert out.returncode == 0, out.stderr
            line = [l for l in out.stdout.splitlines() if l.startswith("density-weighted")][0]
            n, d = map(int, line.split("<=")[1].strip().split("/"))
            return F(n, d)

        # 4. Base case for the hole programs: for +-e_i the hole at b < 1/5 is empty; both programs give 0.
        cpath = tmp / "cross.txt"
        cpath.write_text("1\n" + "\n".join(" ".join(map(str, r)) for r in cross) + "\n")
        assert hole_b(cpath, 1, 6, 6) == 0
        assert hole_a(cpath, 24, 1000000000, 1, 6) == 0
        print("4. base case: both hole programs return 0 for +-e_i at b = 1/6 < 1/5")

        # 4b. Base cases with a nonzero exact hole.  On S^4 the coordinate t = c_1 has density (3/4)(1 - t^2), so
        #     sigma~{c_1 <= 1/2} = 27/32 and sigma~{|c_1| <= 1/2} = 11/16.  Both programs must return upper bounds
        #     (>= the exact value) that are not absurdly loose (< 3/2 times it).
        e1row = tmp / "e1.txt"
        e1row.write_text("1\n1 0 0 0 0\n")
        pm = tmp / "pm_e1.txt"
        pm.write_text("1\n1 0 0 0 0\n-1 0 0 0 0\n")
        dens = lambda x: F(3, 4) * (x - x ** 3 / 3)  # integral of the density from 0 to x
        ex1 = F(1, 2) + dens(F(1, 2))
        ex2 = 2 * dens(F(1, 2))
        assert ex1 == F(27, 32) and ex2 == F(11, 16)
        b1 = hole_b(e1row, 1, 4, 5)
        b2b = hole_b(pm, 1, 4, 5)
        b2a = hole_a(pm, 20, 1, 1, 4)  # budget 1: the program itself asserts that its bound is below 1
        for exact, got in ((ex1, b1), (ex2, b2b), (ex2, b2a)):
            assert exact <= got < F(3, 2) * exact, (exact, got)
        print(f"4b. nonzero base cases: e_1 at b = 1/4, exact 27/32, second program {float(b1):.4f}; "
              f"+-e_1 at b = 1/4, exact 11/16, second program {float(b2b):.4f}, first program {float(b2a):.4f}")

        # 5. Numerical sanity check (floating point, not part of the proof): Monte Carlo estimate of the hole
        #    at b = 2/5 lies below both certified upper bounds.
        hb = hole_b(ROWS, 2, 5, 9)
        ha = hole_a(ROWS, 34, 7600, 2, 5)
        p = [[x / scale for x in r] for r in rows]
        rng = random.Random(20261224)
        n_mc, hits, t = 600000, 0, math.sqrt(0.4)
        for _ in range(n_mc):
            g = [rng.gauss(0.0, 1.0) for _ in range(5)]
            nn = math.sqrt(sum(x * x for x in g))
            if max(sum(a * b for a, b in zip(q, g)) for q in p) <= t * nn:
                hits += 1
        est = hits / n_mc
        sd = math.sqrt(max(est, 1e-9) * (1 - est) / n_mc)
        assert est - 4 * sd <= float(hb) <= float(ha), (est, float(hb), float(ha))
        print(f"5. Monte Carlo (numerical only): hole(2/5) ~ {est:.2e} +- {sd:.1e}; certified bounds {float(hb):.3e} (B), {float(ha):.3e} (A)")

        # 6. Mutation tests: each changed claim or input must be refused.
        def m_threshold():  # claim a cutoff above the true one (s_a = 0.378192...)
            assert check21.facet_cutoff(rows, 5)[0] / (scale * scale) > F(3782, 10000)

        def m_twenty():  # drop a row: step 1 must fail
            s = check21.facet_cutoff(rows[1:], 5)[0] / (scale * scale)
            assert s > F(189, 500)

        def m_budget():  # ask the first hole program for half the hole bound of band 4
            hole_a(ROWS, 34, 15200, 2, 5)

        def m_coarse():  # a coarse second hole bound on band 4 no longer beats 4/5 of the cap
            assert hole_b(ROWS, 2, 5, 3) / check21b.cap_area_lower(F(197, 500)) < F(4, 5)

        def m_tangent():  # the first check's band table with band 4 given a tangent radius too large (18/100)
            bands = list(check21.BANDS)
            a, b, _, cd, hd, dep = bands[3]
            bands[3] = (a, b, F(18, 100), cd, hd, dep)
            check21.check_bands(e1, bands)

        def m_band():  # the first check's band table with the last band ending past the universal bound 2/5
            bands = list(check21.BANDS)
            a, _, t, cd, hd, dep = bands[3]
            bands[3] = (a, F(41, 100), t, cd, hd, dep)
            check21.check_bands(e1, bands)

        def m_cap_b():  # the second check's cap-area function asked to certify the hole at 2/5 against the cap at 191/500
            assert hole_b(ROWS, 2, 5, 9) / check21b.cap_area_lower(F(191, 500)) < F(4, 5)

        def m_cap_left():  # use the cap at s = 3/8 (area 0) against the hole at 2/5
            assert hole_b(ROWS, 2, 5, 9) / max(check21b.cap_area_lower(F(3, 8) + F(1, 10 ** 9)), F(1, 10 ** 40)) < F(4, 5)

        bad = tmp / "bad.txt"
        lines = ROWS.read_text().split("\n")
        r0 = lines[1].split()
        r0[1] = str(int(r0[1]) - 20000)  # first row now has norm above the scale
        bad.write_text("\n".join([lines[0], " ".join(r0)] + lines[2:]))

        def m_norm_b():
            hole_b(bad, 2, 5, 3)

        def m_norm_a():
            hole_a(bad, 20, 7600, 2, 5)

        def m_norm_facet():
            sc, rr = check21.read_rows(bad)
            assert all(check21.dot(r, r) <= sc * sc for r in rr)

        def m_sign():  # flip all signs of half the rows: the claimed cutoff fails
            rr = [tuple(-x for x in r) if i % 2 else r for i, r in enumerate(rows)]
            try:
                s = check21.facet_cutoff(rr, 5)[0] / (scale * scale)
            except AssertionError:
                raise
            assert s > F(189, 500)

        muts = [("cutoff claimed above its value", m_threshold), ("20 rows", m_twenty),
                ("first hole program, halved budget", m_budget), ("second hole program, level 3", m_coarse),
                ("check21 band table: tangent radius 18/100 in band 4", m_tangent),
                ("check21 band table: band end 41/100 > 2/5", m_band),
                ("check21b: hole at 2/5 against the cap at 191/500", m_cap_b),
                ("cap taken at s = 3/8", m_cap_left), ("row norm above scale (second program)", m_norm_b),
                ("row norm above scale (first program)", m_norm_a), ("row norm above scale (input check)", m_norm_facet),
                ("signs of half the rows flipped", m_sign)]
        for name, fn in muts:
            ok = rejected(fn)
            results.append((name, ok))
            print(f"6. mutation '{name}': {'rejected' if ok else 'NOT REJECTED'}")
        assert all(ok for _, ok in results), [n for n, ok in results if not ok]
    print(f"all assertions held: {len(results)}/{len(results)} mutations rejected")


if __name__ == "__main__":
    sys.exit(main())
