#!/usr/bin/env python3
"""Write paper/figures/fig1.tex (TikZ) from the certified bounds and the search heights.
Required bounds are read from covers/certified_cutoffs.json values quoted in Sections 3-5;
search heights are the H arguments of the commands in Table 3."""
rows = [  # label, required log2 bound, exhausted height (bits)
    (r"A, same side ($|\alpha|^k$)", 46.883, 80),
    (r"A, opposite sign ($M'$)", 68.534, 90),
    (r"B, $j,k\ge 6$", 97.312, 100),
    (r"C, $k\ge 19$", 91.568, 92),
    (r"C, $k=17$", 95.902, 96),
    (r"C, $k=15$", 102.664, 103),
    (r"C, $k\in\{14,16,18\}$", 107.690, 108),
    (r"C, $k=13$", 114.664, 115),
]
x0, scale = 40.0, 0.11  # cm per bit
out = [r"\begin{tikzpicture}[font=\small]"]
for i, (lab, req, srch) in enumerate(rows):
    y = -0.62 * i
    out.append(rf"\node[anchor=east] at (-0.1,{y:.2f}) {{{lab}}};")
    out.append(rf"\fill[gray!25] (0,{y-0.22:.2f}) rectangle ({(srch-x0)*scale:.3f},{y+0.22:.2f});")
    out.append(rf"\fill[black!70] (0,{y-0.10:.2f}) rectangle ({(req-x0)*scale:.3f},{y+0.10:.2f});")
    out.append(rf"\node[anchor=west,font=\scriptsize] at ({(srch-x0)*scale+0.05:.3f},{y:.2f}) {{{req:.3f} / {srch}}};")
ybot = -0.62 * (len(rows) - 1) - 0.45
out.append(rf"\draw (0,{ybot:.2f}) -- ({(120-x0)*scale:.3f},{ybot:.2f});")
for b in range(40, 121, 20):
    out.append(rf"\draw ({(b-x0)*scale:.3f},{ybot:.2f}) -- ({(b-x0)*scale:.3f},{ybot-0.08:.2f}) node[below,font=\scriptsize] {{{b}}};")
out.append(rf"\node at ({(80-x0)*scale:.3f},{ybot-0.75:.2f}) {{$\log_2$ of the largest term (bits)}};")
out.append(r"\end{tikzpicture}")
open(__file__.replace("make_fig1.py", "fig1.tex"), "w").write("\n".join(out) + "\n")
