"""Draw Figure 1 (TikZ) from fig1_data.json.

Panel (a): the configuration of Theorem 7(b) for p = 2, a = 1: the grid Omega_1 x Omega_2 with
|Omega_1| = 3, |Omega_2| = 9. Columns are indexed by the powers g^0, ..., g^8 of a generator g of
Omega_2 and rows by Omega_1 = {g^0, g^3, g^6}; the closed set T = {(z, z) : z in Omega_1} consists of the
three points (g^{3i}, g^{3i}). Every grid point is drawn; the incidences are exact.
Panel (b): log10(log10 C) for the constants of [GJ26, Theorem 12.2], Theorem 2(a) and Theorem 2(b) at
p = 2, tau = 2^{t-1}, t = 4..8, copied from fig1_data.json (values computed by verify/check.py).
usage: python3 make_fig1.py   (writes fig1.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from math import log10
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())

out = ["% body of the tikzpicture of Figure 1 (the environment is opened in the paper source)"]

# panel (a)
N1, N2 = 3, 9
dx, dy = 0.52, 0.62
out.append(r"\begin{scope}")
for i in range(N1):
    for k in range(N2):
        out.append(rf"\fill[black!45] ({k * dx:.3f},{i * dy:.3f}) circle (1.1pt);")
T = [(i, 3 * i) for i in range(N1)]
assert all(0 <= k < N2 for _, k in T) and len(T) == N1
for i, k in T:
    out.append(rf"\draw[line width=0.9pt,fill=white] ({k * dx:.3f},{i * dy:.3f}) circle (3.2pt);")
    out.append(rf"\fill ({k * dx:.3f},{i * dy:.3f}) circle (1.6pt);")
for k in range(N2):
    out.append(rf"\node[below] at ({k * dx:.3f},-0.12) {{\scriptsize $g^{{{k}}}$}};")
for i in range(N1):
    out.append(rf"\node[left] at (-0.15,{i * dy:.3f}) {{\scriptsize $g^{{{3 * i}}}$}};")
out.append(rf"\node at ({(N2 - 1) * dx / 2:.3f},-0.75) {{$x_2\in\Omega_2$}};")
out.append(rf"\node[rotate=90] at (-0.95,{(N1 - 1) * dy / 2:.3f}) {{$x_1\in\Omega_1$}};")
out.append(rf"\node at ({(N2 - 1) * dx / 2:.3f},-1.3) {{(a) $p=2$, $a=1$: $T=\{{x_1=x_2\}}$}};")
out.append(r"\end{scope}")

# panel (b)
x0, W, H = 6.4, 4.6, 2.6
ts = [int(t) for t in D["t"]]
series = [("C_gj26_log10", "solid", "dot"), ("C_new_log10", "dashed", "square"), ("C_pascal_log10", "dotted", "triangle")]
ymin, ymax = 0.5, 5.0
X = lambda t: x0 + W * (t - ts[0]) / (ts[-1] - ts[0])
Y = lambda v: H * (log10(v) - ymin) / (ymax - ymin)
out.append(rf"\draw[->] ({x0:.3f},0) -- ({x0 + W + 0.3:.3f},0) node[right] {{$t$}};")
out.append(rf"\draw[->] ({x0:.3f},0) -- ({x0:.3f},{H + 0.3:.3f}) node[above] {{$\log_{{10}}\log_{{10}}C$}};")
for e in [1, 2, 3, 4, 5]:
    out.append(rf"\draw ({x0:.3f},{H * (e - ymin) / (ymax - ymin):.3f}) -- ({x0 - 0.08:.3f},{H * (e - ymin) / (ymax - ymin):.3f}) node[left] {{${e}$}};")
for t in ts:
    out.append(rf"\draw ({X(t):.3f},0) -- ({X(t):.3f},-0.08) node[below] {{${t}$}};")
for key, style, mark in series:
    vals = [float(v) for v in D[key]]
    assert len(vals) == len(ts) and all(v > 1 for v in vals)
    out.append(rf"\draw[line width=0.9pt,{style}] " + " -- ".join(f"({X(t):.3f},{Y(v):.3f})" for t, v in zip(ts, vals)) + ";")
    for t, v in zip(ts, vals):
        u, w = X(t), Y(v)
        if mark == "dot":
            out.append(rf"\fill ({u:.3f},{w:.3f}) circle (1.8pt);")
        elif mark == "square":
            out.append(rf"\draw[fill=white] ({u - 0.07:.3f},{w - 0.07:.3f}) rectangle ({u + 0.07:.3f},{w + 0.07:.3f});")
        else:
            out.append(rf"\draw[fill=black!30] ({u:.3f},{w + 0.09:.3f}) -- ({u - 0.08:.3f},{w - 0.06:.3f}) -- ({u + 0.08:.3f},{w - 0.06:.3f}) -- cycle;")
ly = H + 0.05
out.append(rf"\fill ({x0 + 0.25:.3f},{ly:.3f}) circle (1.8pt); \node[right] at ({x0 + 0.35:.3f},{ly:.3f}) {{\scriptsize [GJ26, Thm.~12.2]}};")
out.append(rf"\draw[fill=white] ({x0 + 0.18:.3f},{ly - 0.42:.3f}) rectangle ({x0 + 0.32:.3f},{ly - 0.28:.3f}); \node[right] at ({x0 + 0.35:.3f},{ly - 0.35:.3f}) {{\scriptsize Theorem~\ref{{thm:interior}}(a)}};")
out.append(rf"\draw[fill=black!30] ({x0 + 0.25:.3f},{ly - 0.61:.3f}) -- ({x0 + 0.17:.3f},{ly - 0.76:.3f}) -- ({x0 + 0.33:.3f},{ly - 0.76:.3f}) -- cycle; \node[right] at ({x0 + 0.35:.3f},{ly - 0.70:.3f}) {{\scriptsize Theorem~\ref{{thm:interior}}(b)}};")
out.append(rf"\node at ({x0 + W / 2:.3f},-0.95) {{(b) $p=2$, $\tau=2^{{t-1}}$}};")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print("fig1.tex written")
