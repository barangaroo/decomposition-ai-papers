"""Data for Figure 1. Standard library only. Exact values are asserted with Fractions.

Writes fig1_data.tex (TikZ coordinates and macros) and fig1_values.txt.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as F
from math import log


def star(n, lam):          # K of the equal star, conductances (n-1)^(-lam)
    return (n - 1) ** (lam + 2)


def ring(n, lam):          # K of the equal ring, conductances n^(-lam)
    return n ** (1 + lam) * (n * n - 1) / 12


# Exact values at lam = 2 (alpha = 1/2), quoted in the paper.
exact = {n: (F((n - 1) ** 4), F(n ** 3 * (n * n - 1), 12)) for n in range(3, 9)}
assert exact[4] == (81, 80) and exact[5] == (256, 250) and exact[6] == (625, 630)
assert exact[3] == (16, 18)
# Crossings L_n = log(n^2-1)/12 ... solved: ring = star  <=>  (n/(n-1))^lam = 12 (n-1)^2 / (n (n^2-1))
L = {n: log(F(12 * (n - 1) ** 2, n * (n * n - 1))) / log(F(n, n - 1)) for n in (4, 5, 6)}
assert abs(L[4] - log(9 / 5) / log(4 / 3)) < 1e-12 and abs(L[5] - log(8 / 5) / log(5 / 4)) < 1e-12
assert abs(L[6] - log(10 / 7) / log(6 / 5)) < 1e-12
assert 2 < L[4] < L[5] < 17 / 8
# lambda_0 = 88/45 < L_6 < 2, by integer powers: (6/5)^88 < (10/7)^45 and (10/7) < (6/5)^2
assert 6 ** 88 * 7 ** 45 < 5 ** 88 * 10 ** 45 and 10 * 25 < 7 * 36
assert 88 / 45 < L[6] < 2
for n in (3, 6, 7, 8):     # ring loses to the star at lam = 2 at these sizes
    assert exact[n][1] > exact[n][0]

lams = [1.9 + k / 100 for k in range(0, 51)]
lines = []
for n in (4, 5, 6, 7):
    # plotted in centimetres: x = 22 (lam - 1.9), y = 30 (ratio - 0.95)
    pts = " ".join(f"({22 * (l - 1.9):.3f},{30 * (ring(n, l) / star(n, l) - 0.95):.3f})" for l in lams)
    lines.append(f"\\def\\figcurve{'abcd'[n - 4]}{{{pts}}}")
lines.append(f"\\def\\figLfour{{{22 * (L[4] - 1.9):.3f}}}")
lines.append(f"\\def\\figLfive{{{22 * (L[5] - 1.9):.3f}}}")
lines.append(f"\\def\\figLsix{{{22 * (L[6] - 1.9):.3f}}}")
open("fig1_data.tex", "w").write("\n".join(lines) + "\n")
with open("fig1_values.txt", "w") as fh:
    for n in range(3, 9):
        fh.write(f"n={n} star={exact[n][0]} ring={exact[n][1]}\n")
    fh.write(f"L4={L[4]:.6f} L5={L[5]:.6f} L6={L[6]:.6f} lambda0={88 / 45:.6f}\n")
print(open("fig1_values.txt").read(), end="")
