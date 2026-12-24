#!/usr/bin/env python3
"""Draw Figure 1 as TikZ code (fig1.tex).

Top: the seven layers L_0..L_6 of the first independent set S_1 of C_7^{x3} stored in
verify/certs/cert_theorem6_c7_4_3d_slices.json, sliced along the first coordinate; the pair (L_0, L_1) is one
colored two-layer box (A, B), drawn with filled discs (A) and open squares (B).
Bottom: for each instance, the relaxation value certified here and the best published upper bound, both
divided by the threshold T. Values are read from the certificates or computed exactly; published bounds are
the ones listed in Table 1.
"""
import json
import os
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
import sys
# certificate folder: verify/certs of the unpacked archive, or the folder given as the first argument
CD = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "..", "verify", "certs")
c3 = json.load(open(os.path.join(CD, "cert_theorem6_c7_4_3d_slices.json")))
c2a = json.load(open(os.path.join(CD, "cert_theorem4_c7_barriers.json")))
c2b = json.load(open(os.path.join(CD, "cert_theorem5_c9_barriers.json")))
c1 = json.load(open(os.path.join(CD, "cert_theorem3_c7_3_h5_dual.json")))

S1 = [tuple(v) for v in c3["sets_3d_c7"][0]["points"]]
assert len(S1) == 33
layers = [[(y, z) for x, y, z in S1 if x == t] for t in range(7)]
assert sum(len(L) for L in layers) == 33

out = []
w = out.append
cell = 0.16
for t, L in enumerate(layers):
    x0 = t * 1.35
    w(r"\draw[gray!60] (%.3f,0) grid[step=%.3f] (%.3f,%.3f);" % (x0, cell, x0 + 7 * cell, 7 * cell))
    for (y, z) in L:
        cx, cy = x0 + (y + 0.5) * cell, (z + 0.5) * cell
        if t == 0:
            w(r"\fill (%.3f,%.3f) circle (0.055);" % (cx, cy))
        elif t == 1:
            w(r"\draw[thick] (%.3f,%.3f) rectangle +(0.11,0.11);" % (cx - 0.055, cy - 0.055))
        else:
            w(r"\fill[gray] (%.3f,%.3f) circle (0.04);" % (cx, cy))
    w(r"\node[font=\scriptsize] at (%.3f,%.3f) {$L_%d$ ($%d$)};" % (x0 + 3.5 * cell, -0.25, t, len(L)))
w(r"\draw[decorate,decoration={brace,amplitude=4pt}] (0,%.3f) -- (%.3f,%.3f) node[midway,above=4pt,font=\scriptsize] {box $(A,B)=(L_0,L_1)$};" % (7 * cell + 0.08, 1.35 + 7 * cell, 7 * cell + 0.08))

# bottom panel
rows = []
for inst in c2a["instances"]:
    rows.append((inst["p"], inst["n"], inst["target_cap"], Fraction(*inst["certified_lower_bound"])))
for inst in c2b["instances"]:
    rows.append((inst["p"], inst["n"], inst["target_cap"], Fraction(*inst["certified_lower_bound"])))
published = {(7, 3): 33, (7, 4): 112, (7, 5): 392, (9, 4): 361, (9, 5): 1575, (9, 6): 6870}
thm3 = Fraction(*c3["certified_lower_bound"])
thm1 = Fraction(*c1["two_layer_h5_dual"]["certified_upper_bound"])
assert [(p, n, T) for p, n, T, _ in rows] == [(7, 3, 34), (7, 4, 115), (7, 5, 401), (9, 4, 348), (9, 5, 1547), (9, 6, 6784)]
lo, hi, xw = 0.96, 1.06, 8.0
def X(r):
    return (float(r) - lo) / (hi - lo) * xw
y0 = -1.2
for i, (p, n, T, val) in enumerate(rows):
    y = y0 - 0.42 * i
    w(r"\draw[gray!50] (0,%.3f) -- (%.3f,%.3f);" % (y, xw, y))
    w(r"\node[anchor=east,font=\scriptsize] at (-0.1,%.3f) {$C_%d^{\boxtimes %d}$, $T=%d$};" % (y, p, n, T))
    w(r"\fill (%.3f,%.3f) circle (0.06);" % (X(val / T), y))
    w(r"\draw[thick] (%.3f,%.3f) rectangle +(0.12,0.12);" % (X(Fraction(published[(p, n)], T)) - 0.06, y - 0.06))
    if (p, n) == (7, 4):
        w(r"\draw[thick] (%.3f,%.3f) -- +(0.14,0.14) (%.3f,%.3f) -- +(0.14,-0.14);" % (X(thm3 / T) - 0.07, y - 0.07, X(thm3 / T) - 0.07, y + 0.07))
    if (p, n) == (7, 3):
        w(r"\draw[thick] (%.3f,%.3f) -- +(0,0.16) (%.3f,%.3f) -- +(0.16,0);" % (X(thm1 / T), y - 0.08, X(thm1 / T) - 0.08, y))
yb = y0 - 0.42 * len(rows)
w(r"\draw[dashed] (%.3f,%.3f) -- (%.3f,%.3f);" % (X(1), y0 + 0.2, X(1), yb + 0.2))
w(r"\draw (0,%.3f) -- (%.3f,%.3f);" % (yb, xw, yb))
for t in (0.96, 0.98, 1.00, 1.02, 1.04, 1.06):
    w(r"\draw (%.3f,%.3f) -- +(0,-0.08) node[below,font=\scriptsize] {$%.2f$};" % (X(t), yb, t))
w(r"\node[font=\scriptsize] at (%.3f,%.3f) {value divided by the threshold $T$};" % (xw / 2, yb - 0.6))
w(r"\node[anchor=north,font=\scriptsize,align=center] at (%.3f,%.3f) {$\bullet$ relaxation lower bound (Thms.~4, 5; $C_9$: test thresholds) \quad $\square$ best published upper bound (Table 1)\\ $\times$ 3D-slice bound (Thm.~6) \quad $+$ upper bound, two-layer with $H_5$ (Thm.~3)};" % (xw / 2, yb - 0.85))
open(os.path.join(HERE, "fig1.tex"), "w").write("\n".join(out) + "\n")
print("fig1.tex written:", [(p, n, T, round(float(v / T), 5)) for p, n, T, v in rows])
