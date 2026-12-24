#!/usr/bin/env python3
"""Write figures/matrix.tex: TikZ picture of the entry pattern of H = I + w K - T (order 15), drawn from the definition."""
import itertools
import os

if not __debug__:
    raise SystemExit("Keep assertions enabled.")

HERE = os.path.dirname(os.path.abspath(__file__))
pairs = list(itertools.combinations(range(6), 2))
s = 0.42  # cm per cell
lines = [r"\begin{tikzpicture}[x=%.2fcm,y=%.2fcm,every node/.style={font=\scriptsize}]" % (s, s)]
for i, p in enumerate(pairs):
    lines.append(r"\node[anchor=east] at (-0.1,%.2f) {%d%d};" % (-i - 0.5, p[0] + 1, p[1] + 1))
    lines.append(r"\node[anchor=south,rotate=90,anchor=west] at (%.2f,0.15) {%d%d};" % (i + 0.5, p[0] + 1, p[1] + 1))
    for j, q in enumerate(pairs):
        k = len(set(p) & set(q))
        style = {2: "fill=black", 1: "fill=white", 0: "pattern=north east lines,pattern color=black!70"}[k]
        lines.append(r"\path[%s,draw=black!60,line width=0.2pt] (%d,%d) rectangle (%d,%d);" % (style, j, -i, j + 1, -i - 1))
# legend
lx = 16.6
items = [("fill=black", r"$1$ \ (diagonal, $e=f$)"),
         ("fill=white", r"$-1$ \ ($|e\cap f|=1$, triangular graph $T(6)$)"),
         ("pattern=north east lines,pattern color=black!70", r"$w=\tfrac{5+\sqrt{-11}}{6}$ \ ($e\cap f=\emptyset$, Kneser graph $KG(6,2)$)")]
for n, (style, text) in enumerate(items):
    y = -3 - 2.2 * n
    lines.append(r"\path[%s,draw=black!60] (%.1f,%.1f) rectangle (%.1f,%.1f);" % (style, lx, y, lx + 1, y - 1))
    lines.append(r"\node[anchor=west,font=\footnotesize] at (%.1f,%.1f) {%s};" % (lx + 1.4, y - 0.5, text))
lines.append(r"\end{tikzpicture}")
os.makedirs(HERE, exist_ok=True)
with open(os.path.join(HERE, "matrix.tex"), "w") as f:
    f.write("\n".join(lines) + "\n")
assert sum(1 for p in pairs for q in pairs if not set(p) & set(q)) == 15 * 6
print("wrote figures/matrix.tex")
