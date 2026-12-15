#!/usr/bin/env python3
"""Consistency tests for the quadrature rule and the representation widening (version 2).

Standard library only.  What this script does and does not do:
 (1) exact rational check of the constants of the cell rule used in the programs:
     mean(u^2) = h^2/3 and mean(|u||w|) = hs*hv/4 over a cell of half-widths hs, hv;
 (2) exact rational check, on polynomial test functions with exactly known cell integrals, that the corrected rule
     (midpoint + c20 int u^2 + c02 int w^2 + c11 [-hs^2 hv^2, hs^2 hv^2]) encloses the integral;
 (3) source scans: the mixed-term enclosure is present in the C certifier, in the Python recomputation and in the
     second checker, with the constant hs*hv/4;
 (4) the hard-wired widening values agree: C REP_WIDEN_UNITS * 2^-SHIFT >= 1e-13, Python OMEGA_REP = 1e-13, the
     stability script's omega = 1e-13, and every base representation is widened in C and in Python.
It is NOT a test that discriminates the old rule from the corrected one: on every smooth test function we tried the old
rule also encloses the integral (its interval slack in c20, c02 exceeds the omitted term), so the rule is justified by
the derivation in the paper (Section 4.1), and (3) only checks that the code still contains it, not that it is used
correctly.  Mutating the code in a way that these scans do not recognise is not caught by any run-time test."""
import os, re, sys
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
def read(p): return open(os.path.join(HERE, p), encoding="utf8").read()

# (1)+(2) exact checks with polynomials in (u, w) about the cell midpoint m = (s0, v0)
def mono_int(a, b, hs, hv):            # integral of u^a w^b over the cell
    def one(n, h): return F(0) if n % 2 else F(2) * h ** (n + 1) / (n + 1)
    return one(a, hs) * one(b, hv)
for hs, hv in [(F(1, 7), F(1, 7)), (F(1, 3), F(1, 11)), (F(1, 2), F(2, 3))]:
    area = 4 * hs * hv
    assert mono_int(2, 0, hs, hv) / area == hs ** 2 / 3 and mono_int(0, 2, hs, hv) / area == hv ** 2 / 3
    mean_abs = (hs / 2) * (hv / 2)     # mean of |u||w| over the cell
    assert mean_abs == hs * hv / 4
    # test function f = sum coef[(a,b)] u^a w^b with s0 = v0 = 0 shifted by (s0, v0) in the second derivatives
    for coef in [{(2, 2): 3, (3, 1): -2, (1, 3): 5, (2, 0): 1}, {(3, 3): -4, (2, 1): 7, (1, 2): -3, (0, 2): 2}, {(4, 0): 1, (0, 4): 1, (2, 2): -6}]:
        true = sum(c * mono_int(a, b, hs, hv) for (a, b), c in coef.items())
        def hull(da, db):
            vals = []
            for x, y in [(x, y) for x in (-hs, -hs/2, 0, hs/2, hs) for y in (-hv, -hv/2, 0, hv/2, hv)]:
                tot = F(0)
                for (a, b), c in coef.items():
                    if a >= da and b >= db:
                        import math
                        tot += c * math.perm(a, da) * math.perm(b, db) * x ** (a - da) * y ** (b - db)
                vals.append(tot)
            return min(vals), max(vals)
        c20 = tuple(v / 2 for v in hull(2, 0)); c02 = tuple(v / 2 for v in hull(0, 2)); c11 = hull(1, 1)
        mix = max(abs(c11[0]), abs(c11[1])) * hs * hv / 4
        lo = area * (hs ** 2 / 3 * c20[0] + hv ** 2 / 3 * c02[0] - mix)
        hi = area * (hs ** 2 / 3 * c20[1] + hv ** 2 / 3 * c02[1] + mix)
        assert lo <= true <= hi, (coef, float(lo), float(true), float(hi))
print("rule constants and corrected-rule enclosure on exact polynomial tests: OK")

# (3) source scans
c = read("certify_macbeath_core.c"); py = read("verify_macbeath_local_max.py"); cpp = read("cleanroom/cleanroom_part2.cpp")
assert re.search(r"err_uv_half\s*=\s*iv_div_int\(iv_mul\(hs,\s*hv\),\s*4\)", c), "C: mixed-term half-width hs*hv/4 missing"
assert re.search(r"iv_make\(-err_uv_half\.hi,\s*err_uv_half\.hi\)", c), "C: symmetric mixed-term interval missing"
assert re.search(r"iv_mul\(ib\[k\]\.c11,\s*err_uv\)", c), "C: c11 * mixed-term not added to the cell value"
assert re.search(r"err_uv\s*=\s*iv\.mpf\(\[-\(hs \* hv / 4\)\.b,\s*\(hs \* hv / 4\)\.b\]\)", py), "Python: mixed-term interval missing"
assert re.search(r"\+\s*err_uv \* ib\[k\]\.c11\)", py), "Python: c11 * mixed-term not added"
assert re.search(r"euh\s*=\s*div_i\(hs \* hv,\s*4\)", cpp) and re.search(r"\+\s*eu\*ib\[k\]\.c11", cpp), "C++: mixed term missing"
print("mixed-term source scan (C, Python, C++): OK")

# (4) widening constants
shift = int(re.search(r"#define SHIFT (\d+)", c).group(1))
units = int(re.search(r"#define REP_WIDEN_UNITS \(\(i128\)(\d+)\)", c).group(1))
assert F(units, 2 ** shift) >= F(1, 10 ** 13) and F(units, 2 ** shift) < F(101, 100) * F(1, 10 ** 13), "C widening not ~1e-13"
assert re.search(r"OMEGA_REP\s*=\s*mp\.mpf\(10\)\s*\*\*\s*-13", py), "Python widening is not 1e-13"
assert re.search(r"OMEGA\s*=\s*Fraction\(1,\s*10\*\*13\)", read("certify_reps_macbeath.py")), "stability omega is not 1e-13"
for nm in ("R3_71m", "R3_91p", "R3_92p", "R3_93p"):
    assert re.search(r"G\.%s\[wi\]\[wj\]\s*=\s*iv_widen_rep\(" % nm, c), "C: %s not widened" % nm
for nm in ("R_71m", "R_91p", "R_92p", "R_93p"):
    assert re.search(r"%s\s*=\s*tuple\(iv_widen_mat\(M\)" % nm, py), "Python: %s not widened" % nm
assert "reps_iv = build_exact_reps_iv(geom, widen=True)" in py
print("widening constants consistent (C %d*2^-%d = %.6ge-13, Python 1e-13, stability 1e-13), all base representations widened: OK" % (units, shift, float(F(units, 2 ** shift)) * 1e13))
