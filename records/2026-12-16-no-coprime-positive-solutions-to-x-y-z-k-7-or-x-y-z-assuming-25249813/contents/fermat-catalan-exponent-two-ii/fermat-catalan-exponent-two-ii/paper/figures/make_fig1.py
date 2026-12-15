#!/usr/bin/env python3
"""Write paper/figures/fig1.tex (TikZ): certified log2 height bound (dark) vs searched height (light).
Bounds: extensions/covers_ext/certified_ext.json (Target_1_k11.H_pos_bound, Target_2_25k.*.H_bound) and
[Pul26] Theorem B(1) (94.940). Searched heights: H arguments of the commands in Table 3; for Theorem D,
11*log2(5055)."""
import math
import sys
if not __debug__:
    raise SystemExit("REFUSED: run without -O")
rows = [
    (r"D, $x^2+y^3=z^{11}$", 135.333, 11 * math.log2(5055)),
    (r"E, $k\ge 11$", 88.311, 89),
    (r"E, $k\in\{9,10\}$", 96.208, 97),
    (r"E, $k\in\{7,8\}$", 124.953, 125),
    (r"F, $(2,7,7)$-full", 94.940, 95),
]
x0, scale = 80.0, 0.12
out = [r"\begin{tikzpicture}[font=\small]"]
for i, (lab, req, srch) in enumerate(rows):
    assert srch > req
    y = -0.62 * i
    out.append(rf"\node[anchor=east] at (-0.1,{y:.2f}) {{{lab}}};")
    out.append(rf"\fill[gray!25] (0,{y-0.22:.2f}) rectangle ({(srch-x0)*scale:.3f},{y+0.22:.2f});")
    out.append(rf"\fill[black!70] (0,{y-0.10:.2f}) rectangle ({(req-x0)*scale:.3f},{y+0.10:.2f});")
    out.append(rf"\node[anchor=west,font=\scriptsize] at ({(srch-x0)*scale+0.05:.3f},{y:.2f}) {{{req:.3f} / {srch:.3f}}};".replace(".000}", "}"))
ybot = -0.62 * (len(rows) - 1) - 0.45
out.append(rf"\draw (0,{ybot:.2f}) -- ({(140-x0)*scale:.3f},{ybot:.2f});")
for b in range(80, 141, 20):
    out.append(rf"\draw ({(b-x0)*scale:.3f},{ybot:.2f}) -- ({(b-x0)*scale:.3f},{ybot-0.08:.2f}) node[below,font=\scriptsize] {{{b}}};")
out.append(rf"\node at ({(110-x0)*scale:.3f},{ybot-0.75:.2f}) {{$\log_2$ of the largest term (bits)}};")
out.append(r"\end{tikzpicture}")
open(__file__.replace("make_fig1.py", "fig1.tex"), "w").write("\n".join(out) + "\n")
print("ok")
