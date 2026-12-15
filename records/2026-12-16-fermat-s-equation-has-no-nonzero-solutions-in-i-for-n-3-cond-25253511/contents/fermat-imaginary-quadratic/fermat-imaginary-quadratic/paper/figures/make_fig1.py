#!/usr/bin/env python3
"""Write paper/figures/fig1.tex (TikZ): for each height bound, the two certified values of 2*H2 = log2 of the
largest norm (dark: certify_nf.py, verify/certified_nf.json; middle: the independent certifier verify/local_nf.py,
logs/local_nf.log) and the bound up to which the exhaustive search ran (light: H_N in logs/searches.log)."""
import sys
if not __debug__:
    raise SystemExit("REFUSED: run without -O")
rows = [  # label, certify_nf 2*H2, local_nf 2*H2, searched H_N
    (r"$\mathbb{Q}(i)$, exponents $\ge 6$", 54.592, 61.001, 62),
    (r"$\mathbb{Q}(\sqrt{-2})$, exponents $\ge 6$", 61.700, 68.116, 69),
    (r"$\mathbb{Q}(\sqrt{-7})$, exponents $\ge 6$", 61.635, 66.746, 67),
    (r"$\mathbb{Q}(i)$, Catalan, exponents $\ge 5$", 82.033, 90.073, 91),
    (r"$\mathbb{Q}(\sqrt{-2})$, Catalan, exponents $\ge 5$", 92.332, 100.439, 101),
    (r"$\mathbb{Q}(\sqrt{-7})$, Catalan, exponents $\ge 5$", 96.883, 105.021, 106),
    (r"$\mathbb{Q}(\zeta_3)$, exponents $\ge 6$", 109.526, 114.693, 115),
]
x0, scale = 40.0, 0.075
out = [r"\begin{tikzpicture}[font=\small]"]
for i, (lab, a, b, s) in enumerate(rows):
    assert a < b < s
    y = -0.62 * i
    out.append(rf"\node[anchor=east] at (-0.1,{y:.2f}) {{{lab}}};")
    out.append(rf"\fill[gray!20] (0,{y-0.24:.2f}) rectangle ({(s-x0)*scale:.3f},{y+0.24:.2f});")
    out.append(rf"\fill[gray!55] (0,{y-0.15:.2f}) rectangle ({(b-x0)*scale:.3f},{y+0.15:.2f});")
    out.append(rf"\fill[black!85] (0,{y-0.07:.2f}) rectangle ({(a-x0)*scale:.3f},{y+0.07:.2f});")
    out.append(rf"\node[anchor=west,font=\scriptsize] at ({(s-x0)*scale+0.05:.3f},{y:.2f}) {{{a:.3f} / {b:.3f} / {s}}};")
ybot = -0.62 * (len(rows) - 1) - 0.45
out.append(rf"\draw (0,{ybot:.2f}) -- ({(120-x0)*scale:.3f},{ybot:.2f});")
for t in range(40, 121, 20):
    out.append(rf"\draw ({(t-x0)*scale:.3f},{ybot:.2f}) -- ({(t-x0)*scale:.3f},{ybot-0.08:.2f}) node[below,font=\scriptsize] {{{t}}};")
out.append(rf"\node at ({(80-x0)*scale:.3f},{ybot-0.75:.2f}) {{$\log_2$ of the largest norm $N(A)$ (bits)}};")
out.append(r"\end{tikzpicture}")
open(__file__.replace("make_fig1.py", "fig1.tex"), "w").write("\n".join(out) + "\n")
print("ok")
