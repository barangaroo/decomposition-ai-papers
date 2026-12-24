"""Draw Figure 1 (TikZ) from the closed forms of Theorems 4 and 5 (p = 3).

log_3 N(|N>^n) = n log_3 2, log_3 N(|S>^n) = n log_3 2 - floor(n/2), log_3 N(|CCZ_3>^m) = m on 3m qutrits.
The values for n <= 3 (and |CCZ_3>, m = 1) are also computed by verify/check_lattice.gp.
usage: python3 make_fig1.py   (writes fig1.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NMAX = 9
XS, YS = 1.05, 1.0   # cm per qutrit, cm per unit of log_3

L32 = math.log(2) / math.log(3)
N_vals = [(n, n * L32) for n in range(1, NMAX + 1)]
S_vals = [(n, n * L32 - n // 2) for n in range(1, NMAX + 1)]
C_vals = [(3 * m, float(m)) for m in range(1, NMAX // 3 + 1)]
# exact spot checks of the closed forms
assert Fraction(2 ** 2, 3 ** 1) == Fraction(4, 3) and abs(S_vals[1][1] - math.log(4 / 3, 3)) < 1e-12
assert abs(N_vals[2][1] - math.log(8, 3)) < 1e-12 and C_vals[0] == (3, 1.0)

out = []
o = out.append
ymax = 6.0
o(rf"\draw[->] (0,0) -- ({XS * (NMAX + 0.6):.2f},0) node[right,font=\scriptsize] {{$n$}};")
o(rf"\node[font=\scriptsize] at ({XS * (NMAX + 1) / 2:.2f},-0.65) {{number of qutrits}};")
o(rf"\draw[->] (0,0) -- (0,{YS * (ymax + 0.4):.2f}) node[above,font=\scriptsize] {{$\log_3\mathcal N^{{(3)}}$}};")
for n in range(1, NMAX + 1):
    o(rf"\draw ({XS * n:.2f},0) -- ({XS * n:.2f},-0.08) node[below,font=\scriptsize] {{{n}}};")
for k in range(0, int(ymax) + 1):
    o(rf"\draw (0,{YS * k:.2f}) -- (-0.08,{YS * k:.2f}) node[left,font=\scriptsize] {{{k}}};")
    if k:
        o(rf"\draw[gray!30] (0,{YS * k:.2f}) -- ({XS * (NMAX + 0.3):.2f},{YS * k:.2f});")


def path(vals, style):
    pts = " -- ".join(f"({XS * x:.3f},{YS * y:.3f})" for x, y in vals)
    o(rf"\draw[{style}] {pts};")


path(N_vals, "thick")
path(S_vals, "thick,dashed")
for x, y in N_vals:
    o(rf"\fill ({XS * x:.3f},{YS * y:.3f}) circle (2.2pt);")
for x, y in S_vals:
    o(rf"\filldraw[fill=white] ({XS * x - 0.07:.3f},{YS * y - 0.07:.3f}) rectangle ({XS * x + 0.07:.3f},{YS * y + 0.07:.3f});")
for x, y in C_vals:
    o(rf"\filldraw[fill=gray!60] ({XS * x:.3f},{YS * y + 0.11:.3f}) -- ({XS * x - 0.1:.3f},{YS * y - 0.07:.3f}) -- ({XS * x + 0.1:.3f},{YS * y - 0.07:.3f}) -- cycle;")
# legend
lx, ly = 0.4, YS * (ymax - 0.2)
o(rf"\draw[thick] ({lx:.2f},{ly:.2f}) -- ({lx + 0.6:.2f},{ly:.2f}); \fill ({lx + 0.3:.2f},{ly:.2f}) circle (2.2pt); \node[right,font=\scriptsize] at ({lx + 0.7:.2f},{ly:.2f}) {{$|N\rangle^{{\otimes n}}$: $n\log_3 2$}};")
ly -= 0.5
o(rf"\draw[thick,dashed] ({lx:.2f},{ly:.2f}) -- ({lx + 0.6:.2f},{ly:.2f}); \filldraw[fill=white] ({lx + 0.23:.2f},{ly - 0.07:.2f}) rectangle ({lx + 0.37:.2f},{ly + 0.07:.2f}); \node[right,font=\scriptsize] at ({lx + 0.7:.2f},{ly:.2f}) {{$|S\rangle^{{\otimes n}}$: $n\log_3 2-\lfloor n/2\rfloor$}};")
ly -= 0.5
o(rf"\filldraw[fill=gray!60] ({lx + 0.3:.2f},{ly + 0.11:.2f}) -- ({lx + 0.2:.2f},{ly - 0.07:.2f}) -- ({lx + 0.4:.2f},{ly - 0.07:.2f}) -- cycle; \node[right,font=\scriptsize] at ({lx + 0.7:.2f},{ly:.2f}) {{$|\mathrm{{CCZ}}_3\rangle^{{\otimes m}}$ on $3m$ qutrits: $m$}};")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print(f"fig1.tex written: {len(N_vals)} + {len(S_vals)} + {len(C_vals)} points")
