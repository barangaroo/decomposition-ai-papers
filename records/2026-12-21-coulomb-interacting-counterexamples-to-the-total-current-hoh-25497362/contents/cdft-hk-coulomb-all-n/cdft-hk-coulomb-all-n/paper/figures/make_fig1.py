#!/usr/bin/env python3
"""Write fig1.tex: a schematic (not to scale) of the scalar potential along a ray from the origin in the plane z = 0.

Figure 1 of the paper. No numerical content: the drawing only shows the order of the pieces
(core well, torus wall, plateau, shell wells at L, 2L, ..., KL). Shapes are illustrative.
"""
import sys

if not __debug__:
    sys.exit("Verification requires assertions; do not run with python -O")

# x positions (schematic units) and labels
core = [(0.0, -1.6), (0.3, -1.6), (0.35, 0.4), (0.55, 0.4), (0.6, 3.2), (0.8, 3.2), (0.85, -1.2), (1.15, -1.2), (1.2, 3.2), (1.4, 3.2), (1.45, 0.4)]
shells = [3.0, 5.0, 8.0]
labels = ["$L$", "$2L$", "$KL$"]
assert all(a < b for a, b in zip(shells, shells[1:]))
lines = [r"\begin{tikzpicture}[x=1.25cm,y=0.75cm,font=\footnotesize]"]
lines.append(r"\draw[->] (0,0) -- (10.3,0) node[right] {$|x|$};")
lines.append(r"\draw[->] (0,-2.0) -- (0,3.6);")
lines.append(r"\draw[dashed,gray] (0,0.4) -- (10,0.4) node[right,black] {$\Vinf$};")
path = " -- ".join(f"({x},{y})" for x, y in core)
pts = []
x0 = 1.55
for s in shells:
    pts += [(s - 0.12, 0.4), (s - 0.06, -0.7), (s + 0.06, -0.7), (s + 0.12, 0.4)]
path += " -- " + " -- ".join(f"({x},{y})" for x, y in pts) + " -- (10,0.4)"
lines.append(r"\draw[thick] " + path + ";")
for s, lab in zip(shells, labels):
    lines.append(rf"\node[below] at ({s},-0.75) {{{lab}}};")
    lines.append(rf"\draw[densely dotted] ({s-0.5},0.12) -- ({s+0.5},0.12);")
lines.append(r"\node at (6.5,-0.4) {$\cdots$};")
lines.append(r"\node[above] at (1.0,3.2) {walls};")
lines.append(r"\node[below] at (1.0,-1.25) {torus};")
lines.append(r"\node[left] at (-0.05,-1.6) {core};")
lines.append(r"\draw[densely dotted] (8.5,0.12) -- (8.9,0.75) node[right] {$\epsilon_k$};")
lines.append(r"\end{tikzpicture}")
open("fig1.tex", "w").write("\n".join(lines) + "\n")
print("fig1.tex written (schematic)")
