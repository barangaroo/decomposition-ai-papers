"""Draw Figure 1 (TikZ) from fig1_data.json.

fig1_data.json holds the integer sequences printed by verify/check.py on its FIGDATA line:
n = 4..16, h1 = 9n - 14 (hafnian, characteristic not 2), h2 = the characteristic-2 bound,
mr_ceiling = ceil(N/2) with N = C(2n, 2), perm_mr = ceil(n^2/2). This script recomputes each
sequence from its formula, asserts equality, and writes fig1.tex.
usage: python3 make_fig1.py
"""
import sys

if not __debug__:
    print("Verification requires assertions; do not run with -O.")
    sys.exit(2)

import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())
ns = D["n"]
assert ns == list(range(4, 17))
for i, n in enumerate(ns):
    N = comb(2 * n, 2)
    assert D["h1"][i] == 9 * n - 14
    assert D["h2"][i] == min(comb(n + 2, 2) + 3 * n - 8, comb(n + 3, 2) + 1, 9 * n - 14)
    assert D["mr_ceiling"][i] == -(-N // 2)
    assert D["perm_mr"][i] == -(-n * n // 2)
HOF = {4: 19, 5: 28, 6: 38, 7: 49}      # regular hafnian bounds stated in Hofmann's repository
H16 = (8, 61)                            # Theorem 4 (size-16 hafnian)

SX, SY = 0.78, 0.034                     # cm per unit of n, cm per unit of bound
YMAX = 140


def X(n):
    return (n - 4) * SX


def Y(v):
    return min(v, YMAX) * SY


out = []
out.append(r"\draw[->] (0,0) -- (%.2f,0) node[below right] {$n$};" % (X(16) + 0.5))
out.append(r"\draw[->] (0,0) -- (0,%.2f) node[above] {size};" % (Y(YMAX) + 0.3))
for n in range(4, 17, 2):
    out.append(r"\draw (%.2f,0) -- (%.2f,-0.08) node[below] {%d};" % (X(n), X(n), n))
for v in range(0, YMAX + 1, 20):
    out.append(r"\draw (0,%.3f) -- (-0.08,%.3f) node[left] {%d};" % (Y(v), Y(v), v))


def poly(key, style, upto=16):
    pts = [(X(n), Y(v)) for n, v in zip(ns, D[key]) if n <= upto and v <= YMAX]
    out.append(r"\draw[%s] " % style + " -- ".join("(%.3f,%.3f)" % p for p in pts) + ";")


poly("mr_ceiling", "dashed,gray", upto=13)
poly("perm_mr", "dotted,thick")
poly("h1", "black")
for n, v in zip(ns, D["h1"]):
    out.append(r"\fill (%.3f,%.3f) circle (1.15pt);" % (X(n), Y(v)))
for n, v, v1 in zip(ns, D["h2"], D["h1"]):
    dx = -0.17                                           # squares drawn left of the circles
    out.append(r"\draw (%.3f,%.3f) rectangle ++(0.09,0.09);" % (X(n) - 0.045 + dx, Y(v) - 0.045))
for n, v in HOF.items():
    dx = 0.17                                            # crosses drawn right of the circles
    out.append(r"\draw[thick] (%.3f,%.3f) -- ++(0.1,0.1) ++(-0.1,0) -- ++(0.1,-0.1);" % (X(n) - 0.05 + dx, Y(v) - 0.05))
out.append(r"\fill (%.3f,%.3f) circle (1.15pt) node[above left] {$61$};" % (X(H16[0]), Y(H16[1])))
lx, ly = X(4) + 0.2, -0.95
legend = [
    (r"\fill (%.2f,%.2f) circle (1.15pt);", "$9n-14$ (Theorem~2), $61$ at $n=8$ (Theorem~4, characteristic $0$ or $>59$)"),
    (r"\draw (%.2f,%.2f) ++(-0.045,-0.045) rectangle ++(0.09,0.09);", "characteristic $2$ (Theorem~3)"),
    (r"\draw[thick] (%.2f,%.2f) ++(-0.05,-0.05) -- ++(0.1,0.1) ++(-0.1,0) -- ++(0.1,-0.1);", "regular bounds of Hofmann's repository"),
    (r"\draw[dashed,gray] (%.2f,%.2f) ++(-0.2,0) -- ++(0.4,0);", r"$\lceil N/2\rceil$, ceiling of the Hessian rank method"),
    (r"\draw[dotted,thick] (%.2f,%.2f) ++(-0.2,0) -- ++(0.4,0);", r"$\lceil n^2/2\rceil$, permanent bound over $\mathbb{C}$"),
]
for i, (mark, text) in enumerate(legend):
    y = ly - 0.42 * i
    out.append(mark % (lx, y))
    out.append(r"\node[right] at (%.2f,%.2f) {%s};" % (lx + 0.3, y, text))
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print("fig1.tex written: %d lines" % len(out))
