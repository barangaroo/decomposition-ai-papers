#!/usr/bin/env python3
"""Draw Figure 1 (TikZ) from fig1_data.json (written by make_values.py from verify/check.py output).

(a) The family of Theorem 6 for m = 2, w = 2: the grid S_1 x S_2 with S_i = A cup {x_{i,1}, ..., x_{i,4}},
    the hyperplane cylinders X_1 in A and X_2 in A, and the four points p_k = (x_{1,k}, x_{2,k}) of W,
    all mapped by tau_V to (u_k, u_k). Membership is exact; positions are labels, not field values.
(b) The lower bound (1 + (m!)^{1/m})/2 of Corollary 7 on the factor h_i / sigma_i that a degree bound
    for linearized polynomials must allow, for m = 2..10, against the factor 1 that suffices for
    Reed-Solomon codes.
"""
import json

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

d = json.load(open("fig1_data.json"))
L = []
# ---------- panel (a) ----------
n = 6
s = 0.62
L.append(r"\begin{scope}")
L.append(r"\node[font=\small\bfseries] at (-0.9, 4.35) {(a)};")
labels = ["a_1", "a_2", "x_{i,1}", "x_{i,2}", "x_{i,3}", "x_{i,4}"]
for j in range(n):
    for k in range(n):
        x, y = j * s, k * s
        inA = j < 2 or k < 2
        if inA:
            L.append(rf"\fill[gray!55] ({x - 0.2:.2f},{y - 0.2:.2f}) rectangle ({x + 0.2:.2f},{y + 0.2:.2f});")
        if j >= 2 and j == k:
            L.append(rf"\draw[very thick] ({x:.2f},{y:.2f}) circle (0.17);")
            L.append(rf"\fill ({x:.2f},{y:.2f}) circle (0.07);")
        elif not inA:
            L.append(rf"\fill[gray!70] ({x:.2f},{y:.2f}) circle (0.035);")
for j, lab in enumerate(labels):
    lab1 = lab.replace("{i,", "{1,")
    lab2 = lab.replace("{i,", "{2,")
    L.append(rf"\node[font=\scriptsize, rotate=60, anchor=east] at ({j * s:.2f},-0.32) {{${lab1}$}};")
    L.append(rf"\node[font=\scriptsize, anchor=east] at (-0.28,{j * s:.2f}) {{${lab2}$}};")
L.append(rf"\node[font=\scriptsize] at ({2.5 * s:.2f},-1.25) {{$X_1\in S_1$}};")
L.append(rf"\node[font=\scriptsize, rotate=90] at (-1.25,{2.5 * s:.2f}) {{$X_2\in S_2$}};")
L.append(rf"\node[font=\scriptsize, align=left, anchor=west] at ({(n - 0.4) * s:.2f},{3.6 * s:.2f}) {{shaded: $X_1\in A$\\or $X_2\in A$\\(4 hyperplane\\cylinders, $w=2$)\\[2pt]ringed: $W$, $|W|=4$,\\$\tau_V(p_k)=(u_k,u_k)$}};")
L.append(r"\end{scope}")
# ---------- panel (b) ----------
ms, al = d["m"], d["alpha"]
x0, sx, sy, ymin = 7.9, 0.55, 2.4, 0.8
def px(m):
    return x0 + (m - 2) * sx
def py(v):
    return (v - ymin) * sy * 0.62
L.append(r"\begin{scope}")
L.append(rf"\node[font=\small\bfseries] at ({x0 - 0.9:.2f}, 4.35) {{(b)}};")
ymax = 3.0
L.append(rf"\draw[->] ({px(2) - 0.2:.2f},0) -- ({px(10) + 0.4:.2f},0) node[right, font=\scriptsize] {{$m$}};")
L.append(rf"\draw[->] ({px(2) - 0.2:.2f},0) -- ({px(2) - 0.2:.2f},{py(ymax) + 0.2:.2f});")
for t in [1.0, 1.5, 2.0, 2.5, 3.0]:
    L.append(rf"\draw ({px(2) - 0.27:.2f},{py(t):.2f}) -- ({px(2) - 0.13:.2f},{py(t):.2f}) node[left=3pt, font=\scriptsize] {{{t:.1f}}};")
for m in ms:
    L.append(rf"\draw ({px(m):.2f},0.07) -- ({px(m):.2f},-0.07) node[below, font=\scriptsize] {{{m}}};")
pts = " -- ".join(f"({px(m):.3f},{py(a):.3f})" for m, a in zip(ms, al))
L.append(rf"\draw[thick] {pts};")
for m, a in zip(ms, al):
    L.append(rf"\fill ({px(m):.3f},{py(a):.3f}) circle (0.06);")
L.append(rf"\draw[thick, dashed] ({px(2):.2f},{py(1.0):.3f}) -- ({px(10):.2f},{py(1.0):.3f});")
L.append(rf"\node[font=\scriptsize, anchor=south west] at ({px(2):.2f},{py(1.0) + 0.02:.3f}) {{Reed--Solomon: factor $1$ suffices}};")
L.append(rf"\node[font=\scriptsize, anchor=east, align=right] at ({px(9.6):.2f},{py(2.95):.3f}) {{Gabidulin: factor $<\frac{{1+(m!)^{{1/m}}}}{{2}}$\\fails for large $w$}};")
L.append(rf"\node[font=\scriptsize, rotate=90] at ({px(2) - 1.15:.2f},{py(2.0):.2f}) {{factor $h_i/\sigma_i$}};")
L.append(r"\end{scope}")
assert len(ms) == len(al) == 9 and all(a2 > a1 for a1, a2 in zip(al, al[1:]))
open("fig1.tex", "w").write("\n".join(L) + "\n")
print(f"fig1.tex: {len(L)} lines")
