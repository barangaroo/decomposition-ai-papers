#!/usr/bin/env python3
"""Write fig1.tex: the feasible region of the four inequalities of the staggered criterion (exact lines),
with the chosen point (67/625, 711/10000) and the odd-gap line for D_odd^2 = 12 (best |q|^2 = 22)."""
import math
D = 22 - 8 * math.sqrt(7)          # lower bound for the Leech odd gap (drawn as a line; exact values in check.py)
x0, x1, y0, y1 = 0.1066, 0.1080, 0.0695, 0.0765
W, H = 10.0, 6.0
X = lambda x: (x - x0) / (x1 - x0) * W
Y = lambda y: (y - y0) / (y1 - y0) * H
out = [r"\begin{tikzpicture}[scale=0.9]"]
out.append(r"\draw[->] (0,0) -- (%.3f,0) node[right] {$x$};" % (W + 0.3))
out.append(r"\draw[->] (0,0) -- (0,%.3f) node[above] {$y$};" % (H + 0.3))
for t in (0.1066, 0.1070, 0.1074, 0.1078):
    out.append(r"\draw (%.3f,0) -- (%.3f,-0.1) node[below] {\scriptsize %.4f};" % (X(t), X(t), t))
for t in (0.0700, 0.0720, 0.0740, 0.0760):
    out.append(r"\draw (0,%.3f) -- (-0.1,%.3f) node[left] {\scriptsize %.4f};" % (Y(t), Y(t), t))
c2 = 3 / 28
f1 = lambda x: (1 - 8 * x) / 2                  # 8x + 2y = 1
f3 = lambda x, d=13: (1 - D * x) / d            # D x + d y = 1
xs = 11 / (104 - 2 * D)                         # intersection of the c1 and c3 lines
pts = [(c2, f3(c2)), (c2, f1(c2)), (xs, f1(xs))]
out.append(r"\fill[gray!35] " + " -- ".join("(%.3f,%.3f)" % (X(a), Y(b)) for a, b in pts) + " -- cycle;")
xe = min(x1, (1 - 2 * y0) / 8)                  # clip the line 8x+2y=1 at the bottom edge of the window
out.append(r"\draw[thick] (%.3f,%.3f) -- (%.3f,%.3f) node[pos=0.08,right] {\scriptsize $8x+2y=1$};" % (X(x0), Y(f1(x0)), X(xe), Y(f1(xe))))
out.append(r"\draw[thick] (%.3f,0) -- (%.3f,%.3f) node[pos=0.72,left] {\scriptsize $x=3/28$};" % (X(c2), X(c2), H))
out.append(r"\draw[thick] (%.3f,%.3f) -- (%.3f,%.3f) node[pos=0.97,above] {\scriptsize $\Delta x+13y=1$};" % (X(x0), Y(f3(x0)), X(x1), Y(f3(x1))))
yy0, yy1 = f3(x0, 12), f3(x1, 12)
out.append(r"\draw[dashed] (%.3f,%.3f) -- (%.3f,%.3f) node[pos=0.8,above] {\scriptsize $\Delta x+12y=1$ (index 484)};" % (X(x0), Y(min(yy0, y1)), X(x1), Y(yy1)) if yy0 <= y1 else "")
xp, yp = 67 / 625, 711 / 10000
out.append(r"\fill (%.3f,%.3f) circle (2pt);" % (X(xp), Y(yp)))
out.append(r"\draw[->] (%.3f,%.3f) -- (%.3f,%.3f);" % (X(xp) + 1.3, Y(yp) + 1.0, X(xp) + 0.12, Y(yp) + 0.08))
out.append(r"\node[right] at (%.3f,%.3f) {\scriptsize $(67/625,\ 711/10000)$};" % (X(xp) + 1.3, Y(yp) + 1.0))
out.append(r"\end{tikzpicture}")
open("fig1.tex", "w").write("\n".join(l for l in out if l) + "\n")
print("fig1.tex written; c1/c3 corner at x = %.6f" % xs)
