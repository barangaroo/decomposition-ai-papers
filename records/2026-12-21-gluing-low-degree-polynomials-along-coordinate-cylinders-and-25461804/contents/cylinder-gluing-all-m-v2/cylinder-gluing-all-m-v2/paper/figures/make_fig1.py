"""Draw Figure 1 (TikZ) from fig1_data.json.

Panel (a): the configuration in the proof of Theorem 2 for m = 3, i = 1, |S_j| = 4 and three cylinders
through coordinate 1 with bounds w = 1: a plane {x_1 = a_1}, a line {x_1 = a_2, x_2 = b_2} and a point
(a_3, b_2, b_3). Every grid point is drawn; the coordinates are exact.
Panel (b): log10 of the constants K'_r (manuscript), K''_r (version 1) and kappa_r (Corollary 3 of this
version) for P = 2, copied from fig1_data.json (values computed by verify/check.py).
usage: python3 make_fig1.py   (writes fig1.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from math import log10
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())

N = 4                       # |S_1| = |S_2| = |S_3|
A = [0, 1, 2]               # a_1, a_2, a_3 are the first three elements of S_1
B2, B3 = 0, 0               # base points b_2, b_3


def P3(x, y, z):
    """Oblique projection of grid point (x, y, z), 0 <= x, y, z < N."""
    return (1.25 * x + 0.5 * y, 0.85 * z + 0.32 * y)


def pt(x, y, z):
    u, v = P3(x, y, z)
    return f"({u:.3f},{v:.3f})"


out = ["% body of the tikzpicture of Figure 1 (the environment is opened in the paper source)"]
# panel (a)
out.append(r"\begin{scope}")
# plane x1 = a1: shaded quadrilateral
corners = [pt(A[0], 0, 0), pt(A[0], N - 1, 0), pt(A[0], N - 1, N - 1), pt(A[0], 0, N - 1)]
out.append(r"\fill[black!12] " + " -- ".join(corners) + " -- cycle;")
out.append(r"\draw[black!45] " + " -- ".join(corners) + " -- cycle;")
for x in range(N):
    for y in range(N):
        for z in range(N):
            out.append(rf"\fill[black!55] {pt(x, y, z)} circle (0.9pt);")
# line x1 = a2, x2 = b2 (free direction 3): thick solid
out.append(rf"\draw[line width=1.6pt] {pt(A[1], B2, 0)} -- {pt(A[1], B2, N - 1)};")
# point (a3, b2, b3): open square
u, v = P3(A[2], B2, B3)
out.append(rf"\draw[line width=1pt,fill=white] ({u - 0.09:.3f},{v - 0.09:.3f}) rectangle ({u + 0.09:.3f},{v + 0.09:.3f});")
# test line x2 = b2, x3 = b3 (direction 1): dashed
out.append(rf"\draw[dashed,line width=0.8pt] {pt(-0.4, B2, B3)} -- {pt(N - 0.6, B2, B3)};")
for t, x in enumerate(A):
    u, v = P3(x, B2, B3)
    out.append(rf"\fill {pt(x, B2, B3)} circle (1.5pt);")
    out.append(rf"\node[below] at ({u:.3f},{v - 0.08:.3f}) {{$a_{t + 1}$}};")
    out.append(rf"\node[above left,inner sep=1pt] at ({u - 0.10:.3f},{v + 0.10:.3f}) {{\scriptsize $c_{t + 1}$}};")
# labels (short tags; the caption gives the full description)
u, v = P3(A[0], N - 1, N - 1)
out.append(rf"\node[above] at ({u:.3f},{v + 0.05:.3f}) {{plane}};")
u, v = P3(A[1], B2, N - 1)
out.append(rf"\node[above] at ({u:.3f},{v + 0.05:.3f}) {{line}};")
u, v = P3(A[2], B2, B3)
out.append(rf"\node[above right] at ({u + 0.05:.3f},{v + 0.05:.3f}) {{point}};")
u, v = P3(N - 0.6, B2, B3)
out.append(rf"\node[right] at ({u:.3f},{v:.3f}) {{test line}};")
# axes
o = (-1.3, -0.9)
out.append(rf"\draw[->] ({o[0]:.2f},{o[1]:.2f}) -- ++(0.8,0) node[right] {{$x_1$}};")
out.append(rf"\draw[->] ({o[0]:.2f},{o[1]:.2f}) -- ++(0.5,0.32) node[right] {{$x_2$}};")
out.append(rf"\draw[->] ({o[0]:.2f},{o[1]:.2f}) -- ++(0,0.76) node[above] {{$x_3$}};")
out.append(r"\node at (2.2,-1.35) {(a) $m=3$, $i=1$};")
out.append(r"\end{scope}")

# panel (b): log10 K_r for P = 2
x0, W, H = 7.9, 4.4, 3.6
rs = [int(r) for r in D["r"]]
old = [int(v) for v in D["K_manuscript"]]
v1 = [int(v) for v in D["K_v1"]]
new = [int(v) for v in D["K_new"]]
assert len(rs) == len(old) == len(v1) == len(new)
ymax = 14.0
X = lambda r: x0 + W * (r - rs[0]) / (rs[-1] - rs[0])
Y = lambda k: H * log10(k) / ymax
out.append(rf"\draw[->] ({x0:.3f},0) -- ({x0 + W + 0.3:.3f},0) node[right] {{$r$}};")
out.append(rf"\draw[->] ({x0:.3f},0) -- ({x0:.3f},{H + 0.3:.3f}) node[above] {{$\log_{{10}} K$}};")
for e in range(0, 15, 2):
    out.append(rf"\draw ({x0:.3f},{Y(10 ** e):.3f}) -- ({x0 - 0.08:.3f},{Y(10 ** e):.3f}) node[left] {{${e}$}};")
for r in rs:
    out.append(rf"\draw ({X(r):.3f},0) -- ({X(r):.3f},-0.08) node[below] {{${r}$}};")
out.append(r"\draw[line width=0.9pt] " + " -- ".join(f"({X(r):.3f},{Y(k):.3f})" for r, k in zip(rs, old)) + ";")
for r, k in zip(rs, old):
    out.append(rf"\fill ({X(r):.3f},{Y(k):.3f}) circle (1.8pt);")
out.append(r"\draw[line width=0.9pt,dashed] " + " -- ".join(f"({X(r):.3f},{Y(k):.3f})" for r, k in zip(rs, v1)) + ";")
for r, k in zip(rs, v1):
    u, v = X(r), Y(k)
    out.append(rf"\draw[fill=white] ({u - 0.07:.3f},{v - 0.07:.3f}) rectangle ({u + 0.07:.3f},{v + 0.07:.3f});")


def tri(u, v, sz=0.09):
    return (rf"\draw[fill=black!35] ({u:.3f},{v + sz:.3f}) -- ({u - sz:.3f},{v - 0.7 * sz:.3f}) -- "
            rf"({u + sz:.3f},{v - 0.7 * sz:.3f}) -- cycle;")


out.append(r"\draw[line width=0.9pt,dotted] " + " -- ".join(f"({X(r):.3f},{Y(k):.3f})" for r, k in zip(rs, new)) + ";")
for r, k in zip(rs, new):
    out.append(tri(X(r), Y(k)))
out.append(rf"\fill ({x0 + 0.25:.3f},{H + 0.05:.3f}) circle (1.8pt); \node[right] at ({x0 + 0.35:.3f},{H + 0.05:.3f}) {{$K'_r$ (manuscript)}};")
out.append(rf"\draw[fill=white] ({x0 + 0.18:.3f},{H - 0.42:.3f}) rectangle ({x0 + 0.32:.3f},{H - 0.28:.3f}); \node[right] at ({x0 + 0.35:.3f},{H - 0.35:.3f}) {{$K''_r$ (version 1)}};")
out.append(tri(x0 + 0.25, H - 0.75) + rf" \node[right] at ({x0 + 0.35:.3f},{H - 0.75:.3f}) {{$\kappa_r$ (Corollary~\ref{{cor:constants}})}};")
out.append(rf"\node at ({x0 + W / 2:.3f},-0.95) {{(b) $P=2$}};")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print("fig1.tex written")
