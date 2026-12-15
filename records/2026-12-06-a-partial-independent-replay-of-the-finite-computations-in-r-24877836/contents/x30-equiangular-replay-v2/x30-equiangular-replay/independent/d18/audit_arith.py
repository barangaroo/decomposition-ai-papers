#!/usr/bin/env python3
"""Re-evaluation of numeric statements quoted in the dimension-18 part of arXiv:2611.34855.
Exact rationals / sympy only.  Each line prints PASS/FAIL; exit code nonzero on failure.

WHAT THIS SCRIPT DOES
  It re-evaluates, in exact arithmetic, numbers and closed-form inequalities that the manuscript states:
    * Lemma 2.2 (q^2 <= 336/13, r >= 475/27), the trace identities (1), the constants of (3) and (4),
      the expansion behind the multiplicity bound of Sec. 2.2.2;
    * the q = 5 numbers of Lemma 1.3 and the A24 example of Sec. 2.5;
    * the numeric inequalities quoted in the proof of Prop. 2.8 (types A1^r), in the form in which the
      manuscript prints them: r >= 13 via 4B >= 60r - 84 + (2+2r)^2/18, 2 <= r <= 7, the r = 8 and r = 12
      no-quintet lines, the one-quintet s-block completion 872 - 68r - 4a^2, the two-quintet bound
      864 - 68r and the three-quintet bound 180 - 4n.

WHAT THIS SCRIPT DOES NOT DO
  The formulas were typed in from the manuscript; they are evaluated, not derived.  In particular the script
    * does not derive the energy inequality (5) or the support contribution table that all Prop. 2.8
      inequalities start from, and does not check the combinatorial premises (B <= 232, numbers of quintets,
      the r = 13 clique count, ...);
    * does not touch Lemmas 2.5, 2.6, 2.7;
    * does not touch r = 1, the r = 9, 10, 11 cases without a five-point support (Secs. 2.3.1-2.3.3), nor the
      r = 11, 12 one-quintet and r = 12 two-quintet arguments;
    * does not touch Section 2.4 at all (every root type other than A1^r: ranks <= 5, the 1794 types of
      ranks 6-15, the 815 / 1137 / 1599 types of ranks 16 / 17 / 18, the 21 rank-16 records, the 562 code
      orbits).
  Theorem 2.4 (no dual unit vector), on which Sections 2.5-2.7 depend, is therefore NOT verified here."""
import sys
from fractions import Fraction as Fr
import sympy as sp

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)

# ---- Lemma 2.2: 57 unit vectors, cosine 1/q, rank r <= 18
q, r = sp.symbols('q r', positive=True)
# tr G = 57, tr G^2 = 57 + 57*56/q^2 ; Cauchy: 57^2 <= r * trG^2
trG2 = 57 * (1 + sp.Rational(56) / q**2)
# r <= 18 => 57 <= 18 (1+56/q^2) => q^2 <= 336/13
qsq_max = sp.solve(sp.Eq(57, 18 * (1 + 56 / sp.Symbol('Q'))), sp.Symbol('Q'))[0]
check(qsq_max == sp.Rational(336, 13), f"Lemma 2.2: q^2 <= {qsq_max} (paper 336/13)")
check(sp.Rational(336, 13) < 49 and sp.Rational(336, 13) >= 25, "Lemma 2.2: 25 <= 336/13 < 49, so odd q in {3,5}")
rmin = sp.Rational(57) / (1 + sp.Rational(56, 25))
check(rmin == sp.Rational(475, 27) and rmin > 17, f"Lemma 2.2: r >= {rmin} > 17 at q=5")
# 57 > 2*18 needed for Lemmens-Seidel Thm 3.4 ; N_{1/3}(18) = 2*(18-1) = 34 (Lemmens-Seidel Thm 4.5, d>=15)
check(57 > 36 and 2 * (18 - 1) == 34 and 34 < 57, "Lemma 2.2: 57 > 2d and N_{1/3}(18)=34 < 57")

# ---- Section 2.2 eq (1): 58 vectors norm 5, pairings +-1, in R^18
n, d = 58, 18
trF = 5 * n; trF2 = 25 * n + n * (n - 1)
fro = trF2 - 2 * 16 * trF + 16**2 * d
check((trF, trF2, fro) == (290, 4756, 84), f"(1): trF={trF}, trF^2={trF2}, ||F-16I||^2={fro}")
check(16 + sp.sqrt(84) < 26 and 26 < 58, "Lemma 2.5: lambda_max(F) <= 16+sqrt84 < 26 < 58")
# eq (4): ||F - (290/18) I||^2 = 754/9 and constant 1508
c = Fr(290, 18)
fro2 = trF2 - 2 * c * trF + c * c * d
check(fro2 == Fr(754, 9), f"(4): ||F-(290/18)I||^2 = {fro2}")
check(Fr(18 * 18) * fro2 / 18 == 1508, "(4): 18^2*(754/9)/18 = 1508")
# symbolic check of (4) as Cauchy-Schwarz identity:  (18 tr DF - 290 trD)^2 = 18^2 <D0,F0>^2 and 18^2||D0||^2 ||F0||^2 = 1508 (18 trD^2 - trD^2)
tD, tD2 = sp.symbols('tD tD2')
lhs_scale = 18**2 * sp.Rational(754, 9) * (tD2 - tD**2 / 18)
check(sp.simplify(lhs_scale - 1508 * (18 * tD2 - tD**2)) == 0, "(4): Cauchy-Schwarz constant algebra")

# ---- eq (3): trace inequality and B(d)
nn, dd, h = sp.symbols('n d h', positive=True)
check(sp.expand((5 * nn)**2 - dd * (25 * nn + nn * (nn - 1))) == sp.expand(25 * nn**2 - dd * (nn**2 + 24 * nn)), "(3): (5n)^2 <= d(n^2+24n) is the Gram trace inequality")
B = lambda dim: (24 * dim) // (25 - dim)
check([B(x) for x in (15, 16, 17, 18)] == [36, 42, 51, 61], f"(3): B(15..18) = {[B(x) for x in (15,16,17,18)]}")
# multiplicity bound with common residual of square h: trP^2 <= 24n + n^2(1-h^2)
S = sp.Symbol('S')  # S = sum_{i!=j} eps_ij >= n^2 h - 5n
trP2 = nn * (5 - h)**2 + nn * (nn - 1) * (1 + h**2) - 2 * h * S
trP2_bound = trP2.subs(S, nn**2 * h - 5 * nn)
check(sp.expand(trP2_bound - (24 * nn + nn**2 * (1 - h**2))) == 0, "Sec 2.2.2: tr(P^2) <= 24n + n^2(1-h^2) (expansion)")

# ---- Lemma 1.3 / Section 2.5 with q=5: x = w/2 +- v/sqrt2, w^2 = 6, v^2 = 5, (v,v') = +-1
qq = 5
w2 = 2 * (qq - 2)
x2 = Fr(w2, 4) + Fr(qq, 2)
xw = Fr(w2, 2)
pair_vals = sorted({Fr(w2, 4) + s * t * Fr(1, 2) for s in (1, -1) for t in (1, -1)})
same_pair = Fr(w2, 4) - Fr(qq, 2)
check((w2, x2, xw) == (6, 4, 3), f"Lemma 1.3, q=5: w^2={w2}, x^2={x2}, (x,w)={xw}")
check(pair_vals == [1, 2] and same_pair == -1, f"Lemma 1.3: nonpartner pairings {pair_vals}, partner pairing {same_pair}")
# general odd q: integrality
for qv in (3, 5, 7, 9, 11):
    vals = [Fr(qv - 2 + e, 2) for e in (1, -1)]
    check(all(v.denominator == 1 for v in vals) and (qv - 1) % 2 == 0, f"Lemma 1.3 integrality/evenness for q={qv}")
# Lemma 1.2: dimension count for Meyer step: complement dim before k-th direction is 24-(k-1) >= 4 for k <= 21
check(min(24 - (k - 1) for k in range(1, 22)) == 4, "Lemma 1.2: complement dimension >= 4, so form of dim >= 5 for Meyer")

# ---- Section 2.5 A24 example: m in {0,5,10,15,20}, sum z^2 = 4 + m^2/25 >= m
for m in (0, 5, 10, 15, 20):
    s = 4 + Fr(m * m, 25)
    feasible = s >= m
    expect = m in (0, 5, 20)
    check(feasible == expect, f"Sec 2.5 A24 example m={m}: sum z^2 = {s}, feasible={feasible}")
from math import comb
check(comb(10, 4) // 5 == 42 and comb(10, 4) % 5 == 0, "Sec 2.5 A24 example: C(10,4)/5 = 42")

# ---- Prop 2.8 opening (A1^r), eq (5)
def need4B(rr):
    return 60 * rr - 84 + Fr((2 + 2 * rr)**2, 18)
check(need4B(16) > 4 * 232, f"Prop 2.8 r=16: 4B >= {need4B(16)} > 928")
check(all(need4B(rr) > 4 * 232 for rr in range(16, 19)), "Prop 2.8 r=16..18 excluded by B <= 232")
check(need4B(14) / 4 == Fr(403, 2) and 194 < Fr(403, 2), "Prop 2.8 r=14: B >= 403/2 > 194")
check(need4B(15) / 4 == Fr(1964, 9) and 210 < Fr(1964, 9), "Prop 2.8 r=15: B >= 1964/9 > 210")
check(5 * 5 - comb(5, 2) == 15 > 14 and 3 * 58 + 4 * 5 == 194, "Prop 2.8 r=14: at most four quintets, B <= 194")
check(B(15) == 36 and 3 * 58 + 36 == 210, "Prop 2.8 r=15: B <= 3*58+36 = 210")
check(need4B(13) / 4 <= 186 and need4B(13) / 4 > 185 - 1, f"Prop 2.8 r=13: B >= {need4B(13)/4} (paper: 185)")
check(36 + Fr(28**2, 18) + 6 * Fr(13, 9)**2 > 84, f"Prop 2.8 r=13: 36+28^2/18+6(13/9)^2 = {36 + Fr(28**2,18) + 6*Fr(13,9)**2} > 84")
# r=1: (t-12)^2 + 112 > 84 always ; 2<=r<=7: r(68-8r) + (2+2r)^2/18 > 84
check(all(rr * (68 - 8 * rr) + Fr((2 + 2 * rr)**2, 18) > 84 for rr in range(2, 8)), "Prop 2.8 2<=r<=7: r(68-8r)+(2+2r)^2/18 > 84")
check(sp.expand((sp.Symbol('t') - 14)**2 - 8 * sp.Symbol('t') - ((sp.Symbol('t') - 18)**2 - 128)) == 0, "Prop 2.8: (t-14)^2-8t = (t-18)^2-128")
check(720 - 12 * 58 + Fr(20**2, 6) > 84, "Prop 2.8 r=12 no quintet: E >= 720-696+400/6 > 84")
check(64 + Fr(18**2, 10) > 84, "Prop 2.8 r=8: 64+18^2/10 > 84")
# r=8 inequality 480+4o-4d-12t+18 >= 82+4o+6(32-t) uses d <= 56-3t/2 : 480 -4(56-3t/2) -12t + 18 = 274 - 6t = 82 + 6(32-t)
tt = sp.Symbol('t')
check(sp.expand(480 - 4 * (56 - sp.Rational(3, 2) * tt) - 12 * tt + 18 - (82 + 6 * (32 - tt))) == 0, "Prop 2.8 r=8 algebra with d/2+3t/4<=28")
# one quintet: E >= 872 - 68 r - 4a^2 >= 92 for r<=10
check(all(872 - 68 * rr - 4 * 25 >= 92 for rr in range(6, 11)), "Prop 2.8 one quintet: 872-68r-100 >= 92 for r<=10")
a_, U_ = sp.symbols('a U')
for rr in (6, 7, 8, 9, 10, 11, 12):
    s_ = rr - 5
    # only the s-block completion is checked: L_r(a,U) with its two other (nonnegative) squares dropped,
    # minimised over U, equals 872-68r-4a^2
    Lmin_s = 60 * rr + 232 - 4 * a_**2 - 8 * U_ + (U_ - 14 * s_)**2 / s_
    Umin = sp.solve(sp.diff(Lmin_s, U_), U_)[0]
    val = sp.simplify(Lmin_s.subs(U_, Umin))
    check(sp.simplify(val - (872 - 68 * rr - 4 * a_**2)) == 0, f"Prop 2.8 one quintet r={rr}: s-block completion = 872-68r-4a^2")
# two quintets: E >= 864 - 68 r > 84 iff r <= 11
check(864 - 68 * 11 > 84 and 864 - 68 * 12 <= 84, "Prop 2.8 two quintets: 864-68r > 84 exactly for r <= 11")
Uu = sp.Symbol('U')
check(sp.expand((Uu - 18)**2 - (128 - 8 * Uu)) == sp.expand((Uu - 14)**2), "Prop 2.8: (U-18)^2 - (128-8U) = (U-14)^2 >= 0")
check(sp.expand((Uu + 14)**2 / 2 - 28 * Uu) == sp.expand((Uu - 14)**2 / 2), "Prop 2.8: (U+14)^2/2 - 28U = (U-14)^2/2 >= 0")
# three quintets r=12: E >= 180 - 4n >= 120 for n <= 15
check(180 - 4 * 15 == 120 > 84, "Prop 2.8 three quintets: 180-4n >= 120")

print("audit_arith:", "ALL PASS (numeric re-evaluation only; see the module docstring for what is not covered)"
      if ok else "FAILURES")
sys.exit(0 if ok else 1)
