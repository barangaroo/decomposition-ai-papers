"""Draw Figure 1 (TikZ) from fig1_data.json.

Panel (a): on the product H9 x H9 x H9 of Hermitian curves over GF(9) (genus 3, |S_0| = 27, sigma = 4),
s pairwise disjoint 9-point bases with interpolation pole order 4 through coordinate 0. Required degree
in coordinate 0: Corollary 2 asks |T_0| + 2g - 1 = 9s + 5, Theorem 4 asks s(4 + 4) - 4 = 8s - 4.
Both are exact formulas; check.py runs Theorem 4's construction at s = 2 and s = 3.
Panel (b): rank of evaluation at T on L(d P) on H9, for T = two fibres of x (|T| = 6), d = 0..14,
copied from fig1_data.json (computed by verify/check.py).
usage: python3 make_fig1.py   (writes fig1.tex)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = json.loads((HERE / "fig1_data.json").read_text())

g, n0 = D["g"], D["S0"]
ss = D["s"]
cor = D["cor2"]
thm = D["thm4"]
assert cor == [9 * s + 2 * g - 1 for s in ss] and thm == [8 * s - 4 for s in ss]

out = ["% body of the tikzpicture of Figure 1 (the environment is opened in the paper source)"]
# panel (a): grouped bars
W, H, ymax = 4.6, 3.4, 35.0
sy = H / ymax
out.append(r"\begin{scope}")
out.append(rf"\draw[->] (0,0) -- ({W:.2f},0);")
out.append(rf"\draw[->] (0,0) -- (0,{H + 0.2:.2f}) node[above] {{degree in coordinate 0}};")
for t in range(0, 36, 5):
    out.append(rf"\draw (0,{t * sy:.3f}) -- (-0.08,{t * sy:.3f}) node[left] {{\scriptsize {t}}};")
out.append(rf"\draw[dashed] (0,{n0 * sy:.3f}) -- ({W:.2f},{n0 * sy:.3f}) node[right] {{\scriptsize $|S_0|={n0}$}};")
bw = 0.42
for k, s in enumerate(ss):
    xc = 0.9 + 1.4 * k
    out.append(rf"\draw[fill=black!15] ({xc - bw:.3f},0) rectangle ({xc:.3f},{cor[k] * sy:.3f});")
    out.append(rf"\node[above] at ({xc - bw / 2:.3f},{cor[k] * sy:.3f}) {{\scriptsize {cor[k]}}};")
    out.append(rf"\draw[pattern=north east lines] ({xc:.3f},0) rectangle ({xc + bw:.3f},{thm[k] * sy:.3f});")
    out.append(rf"\node[above] at ({xc + bw / 2:.3f},{thm[k] * sy:.3f}) {{\scriptsize {thm[k]}}};")
    out.append(rf"\node[below] at ({xc:.3f},0) {{\scriptsize $s={s}$}};")
out.append(rf"\draw[fill=black!15] (0.25,{H + 0.75:.2f}) rectangle (0.5,{H + 0.95:.2f}); \node[right] at (0.5,{H + 0.85:.2f}) {{\scriptsize Corollary 2}};")
out.append(rf"\draw[pattern=north east lines] (2.55,{H + 0.75:.2f}) rectangle (2.8,{H + 0.95:.2f}); \node[right] at (2.8,{H + 0.85:.2f}) {{\scriptsize Theorem 4}};")
out.append(rf"\node at ({W / 2:.2f},-0.75) {{(a) $s$ bases on $H_9^3$}};")
out.append(r"\end{scope}")

# panel (b): rank curve
pts = D["rank_curve"]          # [d, dim L(dP), rank]
T = D["T"]
x0 = 7.0
Wb, Hb = 4.6, 3.4
dmax = pts[-1][0]
sx, syb = Wb / (dmax + 1), Hb / 13.0
out.append(r"\begin{scope}" + rf"[shift={{({x0},0)}}]")
out.append(rf"\draw[->] (0,0) -- ({Wb + 0.1:.2f},0) node[right] {{$d$}};")
out.append(rf"\draw[->] (0,0) -- (0,{Hb + 0.2:.2f});")
for t in range(0, 13, 2):
    out.append(rf"\draw (0,{t * syb:.3f}) -- (-0.08,{t * syb:.3f}) node[left] {{\scriptsize {t}}};")
for d in range(0, dmax + 1, 2):
    out.append(rf"\draw ({d * sx:.3f},0) -- ({d * sx:.3f},-0.08) node[below] {{\scriptsize {d}}};")
out.append(r"\draw[densely dotted] " + " -- ".join(f"({d * sx:.3f},{dl * syb:.3f})" for d, dl, r in pts) + ";")
out.append(r"\draw[line width=1pt] " + " -- ".join(f"({d * sx:.3f},{r * syb:.3f})" for d, dl, r in pts) + ";")
for d, dl, r in pts:
    out.append(rf"\fill ({d * sx:.3f},{r * syb:.3f}) circle (1.3pt);")
    out.append(rf"\draw ({d * sx:.3f},{dl * syb:.3f}) circle (1.3pt);")
out.append(rf"\draw[dashed] (0,{T * syb:.3f}) -- ({Wb:.2f},{T * syb:.3f});")
out.append(rf"\node[right] at ({Wb:.2f},{T * syb:.3f}) {{\scriptsize $|T|$}};")
dbad, dgood = T + 2 * g - 2, T + 2 * g - 1
rb = [r for d, dl, r in pts if d == dbad][0]
rg = [r for d, dl, r in pts if d == dgood][0]
assert rb == T - 1 and rg == T
out.append(rf"\draw[->] ({dbad * sx:.3f},{rb * syb - 0.55:.3f}) -- ({dbad * sx:.3f},{rb * syb - 0.1:.3f});")
out.append(rf"\node[below] at ({dbad * sx:.3f},{rb * syb - 0.5:.3f}) {{\scriptsize $|T|{{+}}2g{{-}}2$}};")
out.append(rf"\fill[black] (0.25,{Hb + 0.85:.2f}) circle (1.3pt); \node[right] at (0.3,{Hb + 0.85:.2f}) {{\scriptsize rank on $T$}};")
out.append(rf"\draw (2.65,{Hb + 0.85:.2f}) circle (1.3pt); \node[right] at (2.7,{Hb + 0.85:.2f}) {{\scriptsize $\dim L(dP_\infty)$}};")
out.append(rf"\node at ({Wb / 2:.2f},-0.75) {{(b) $H_9$, $|T|={T}$}};")
out.append(r"\end{scope}")
(HERE / "fig1.tex").write_text("\n".join(out) + "\n")
print("fig1.tex written")
