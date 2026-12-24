"""Draw Figure 1 as TikZ code (fig1.tex) from the exact parameters of Section 4.

Panel (a): the seven-vertex complete graph grouped 3+3+1 into parties A, B, D, with the
edge counts 3, 3 (inside A and B, contracted), 9 (A-B), 3 (A-D) and 3 (B-D).
Panel (b): the four planar directions of the price argument for the equal-ranks line
(p, b, lambda) = (11, 9, 489/100), and the two weighted cut sums (rho + z) v_+ and
(rho + z) v_-. Exact values are rational; floats are used only for drawing positions.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

# ---- exact data (Section 4, equal-ranks line) ----
p, b, lam = 11, 9, Q(489, 100)
x, y, z = 3 * lam, Q(b), 1 + lam
vertex = "AAABBBD"
counts = {}
for i, j in combinations(range(7), 2):
    key = "".join(sorted(vertex[i] + vertex[j]))
    counts[key] = counts.get(key, 0) + 1
assert counts == {"AA": 3, "BB": 3, "AB": 9, "AD": 3, "BD": 3}
rho = sqrt(float(x * x + y * y))
assert rho + float(z) > 2 * p + 1

out = []
w = out.append
# ---- panel (a) ----
pos = [(0.0, 2.2), (-0.7, 1.1), (0.0, 0.0), (3.2, 2.2), (3.9, 1.1), (3.2, 0.0), (1.6, -1.6)]
style = {"AA": "densely dashed, gray", "BB": "densely dashed, gray",
         "AB": "thick", "AD": "densely dotted, thick", "BD": "densely dotted, thick"}
w(r"\begin{scope}")
for i, j in combinations(range(7), 2):
    key = "".join(sorted(vertex[i] + vertex[j]))
    (a1, b1), (a2, b2) = pos[i], pos[j]
    w(rf"\draw[{style[key]}] ({a1:.2f},{b1:.2f}) -- ({a2:.2f},{b2:.2f});")
shape = {"A": "circle", "B": "rectangle", "D": "diamond"}
for k, (a1, b1) in enumerate(pos):
    s = shape[vertex[k]]
    w(rf"\node[draw, fill=white, {s}, inner sep=2.2pt] at ({a1:.2f},{b1:.2f}) {{}};")
w(r"\node[align=center] at (-0.4,3.0) {party $A$ (3 vertices)};")
w(r"\node[align=center] at (3.6,3.0) {party $B$ (3 vertices)};")
w(r"\node[align=center] at (1.6,-2.2) {party $D$ (1 vertex)};")
w(rf"\node[align=left, anchor=west] at (-1.2,-3.1) {{solid: {counts['AB']} edges $A$--$B$;\ dotted: {counts['AD']}+{counts['BD']} edges at $D$;}};")
w(rf"\node[align=left, anchor=west] at (-1.2,-3.6) {{dashed: {counts['AA']}+{counts['BB']} edges inside a party (contracted).}};")
w(r"\node at (1.6,-4.3) {(a)};")
w(r"\end{scope}")

# ---- panel (b) ----
sc = 1.9
vp = (float(x) / rho, float(y) / rho)
vm = (-float(x) / rho, float(y) / rho)
cx, cy = 9.6, 0.0
w(r"\begin{scope}")
w(rf"\draw[->, gray] ({cx - 2.4:.2f},{cy:.2f}) -- ({cx + 2.4:.2f},{cy:.2f});")
w(rf"\draw[->, gray] ({cx:.2f},{cy - 0.4:.2f}) -- ({cx:.2f},{cy + 2.6:.2f});")
legs = [((1.0, 0.0), r"$AB$: $(1,0)$, weight $3\lambda$", "thick", "below right"),
        ((0.0, 1.0), r"$DC$: $(0,1)$, weight $b$", "thick", "above"),
        (vp, r"$DB$: $v_+$, weight $1+\lambda$", "densely dotted, very thick", "right"),
        (vm, r"$DA$: $v_-$, weight $1+\lambda$", "densely dashed, very thick", "left")]
for (u, v), label, st, anc in legs:
    w(rf"\draw[->, {st}] ({cx:.2f},{cy:.2f}) -- ({cx + sc * u:.2f},{cy + sc * v:.2f}) node[{anc}, font=\footnotesize] {{{label}}};")
w(rf"\node[font=\footnotesize, align=center] at ({cx:.2f},{cy - 1.2:.2f}) "
  rf"{{$v_\pm=(\pm 3\lambda,b)/\rho$, $\rho=\sqrt{{9\lambda^2+b^2}}$;\\ "
  rf"each cut sum has length $\rho+1+\lambda>2p+1={2 * p + 1}$}};")
w(rf"\node at ({cx:.2f},-4.3) {{(b)}};")
w(r"\end{scope}")

open("fig1.tex", "w").write("\n".join(out) + "\n")
print(f"fig1.tex: {len(out)} lines; edge counts {counts}; rho+z={rho + float(z):.4f} > {2 * p + 1}")
