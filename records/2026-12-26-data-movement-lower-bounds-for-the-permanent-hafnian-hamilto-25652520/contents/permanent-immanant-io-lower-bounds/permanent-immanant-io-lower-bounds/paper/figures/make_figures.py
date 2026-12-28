#!/usr/bin/env python3
"""Draw Figure 1 (vector PDF) from the exact definitions of Lemma 2.1(1) and 2.1(5).

(a) The matrix X^(3)(A,B,C) of Lemma 2.1(1) for (n1,n2,n3) = (2,2,2): identity diagonal,
    blocks A, B, C; the entries of the unique (1,1,1)-permutation for (i,j,k) = (0,1,0),
    a 3-cycle, are marked.
(b) Part of the directed graph of X^HC of Lemma 2.1(5) for (n1,n2,n3) = (2,2,2), N = 6: the base
    cycle r -> r+1 and the three chords A_{12}, B_{21}, C_{11} (indices from 1), i.e. (i,j,k) = (0,1,0)
    counted from 0; the unique Hamiltonian cycle using these three chords is drawn solid.
    The other nine chords of X^HC are not drawn.
Run: python3 make_figures.py   (writes fig1_pullbacks.pdf next to this file)
"""
import math
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "font.family": "DejaVu Sans"})

n1 = n2 = n3 = 2
N = n1 + n2 + n3
i, j, k = 0, 1, 0  # chosen A_{ij}, B_{jk}, C_{ki}

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.4), gridspec_kw={"width_ratios": [1, 1.1]})

# ---------------- panel (a): block matrix
off = [0, n1, n1 + n2]
names = {(0, 1): "A", (1, 2): "B", (2, 0): "C"}
shade = {"A": "#d9d9d9", "B": "#bdbdbd", "C": "#969696"}
for (br, bc), nm in names.items():
    ax1.add_patch(Rectangle((off[bc], off[br]), 2, 2, facecolor=shade[nm], edgecolor="black", lw=0.8))
    ax1.text(off[bc] + 1, off[br] + 1, nm, ha="center", va="center", fontsize=14, alpha=0.35)
cycle_cells = {(i, n1 + j), (n1 + j, n1 + n2 + k), (n1 + n2 + k, i)}
for r in range(N):
    for c in range(N):
        txt = ""
        if r == c:
            txt = "1"
        elif (r, c) in cycle_cells:
            txt = ""
        if txt:
            ax1.text(c + 0.5, r + 0.5, txt, ha="center", va="center", fontsize=9)
for (r, c) in cycle_cells:
    ax1.plot(c + 0.5, r + 0.5, marker="o", ms=17, mfc="white", mec="black", mew=1.4)
labels = {(i, n1 + j): f"$A_{{{i+1}{j+1}}}$", (n1 + j, n1 + n2 + k): f"$B_{{{j+1}{k+1}}}$",
          (n1 + n2 + k, i): f"$C_{{{k+1}{i+1}}}$"}
for (r, c), s in labels.items():
    ax1.text(c + 0.5, r + 0.5, s, ha="center", va="center", fontsize=7.5)
for r in range(N):
    if r not in (i, n1 + j, n1 + n2 + k):
        ax1.plot(r + 0.5, r + 0.5, marker="s", ms=10, mfc="none", mec="black", mew=0.6, ls="none")
ax1.set_xlim(0, N)
ax1.set_ylim(N, 0)
ax1.set_xticks([x + 0.5 for x in range(N)])
ax1.set_yticks([x + 0.5 for x in range(N)])
ax1.set_xticklabels(range(1, N + 1))
ax1.set_yticklabels(range(1, N + 1))
ax1.set_xlabel("column")
ax1.set_ylabel("row")
for t in (2, 4):
    ax1.axhline(t, color="black", lw=0.6)
    ax1.axvline(t, color="black", lw=0.6)
ax1.set_aspect("equal")
ax1.set_title("(a) $X^{(3)}$, $(n_1,n_2,n_3)=(2,2,2)$", fontsize=9)

# ---------------- panel (b): HC 3-opt surgery
R = 1.0
pos = {r: (R * math.cos(math.pi / 2 - 2 * math.pi * r / N), R * math.sin(math.pi / 2 - 2 * math.pi * r / N)) for r in range(N)}
a, b, c = i, n1 + j, n1 + n2 + k
chords = [(a, (b + 1) % N, f"$A_{{{i+1}{j+1}}}$"), (b, (c + 1) % N, f"$B_{{{j+1}{k+1}}}$"),
          (c, (a + 1) % N, f"$C_{{{k+1}{i+1}}}$")]
removed = {(a, (a + 1) % N), (b, (b + 1) % N), (c, (c + 1) % N)}


def arrow(u, v, style, lw, color="black", rad=0.0):
    p = FancyArrowPatch(pos[u], pos[v], arrowstyle="-|>", mutation_scale=10, lw=lw, color=color,
                        linestyle=style, shrinkA=9, shrinkB=9, connectionstyle=f"arc3,rad={rad}")
    ax2.add_patch(p)


for r in range(N):
    e = (r, (r + 1) % N)
    if e in removed:
        arrow(*e, (0, (2, 2)), 0.8, color="#7f7f7f", rad=-0.15)
    else:
        arrow(*e, "-", 2.2, rad=-0.15)
for u, v, s in chords:
    arrow(u, v, "-", 2.2, rad=0.12)
    mx, my = 0.72 * pos[u][0] + 0.28 * pos[v][0], 0.72 * pos[u][1] + 0.28 * pos[v][1]
    ax2.text(mx, my, s, ha="center", va="center", fontsize=8,
             bbox=dict(facecolor="white", edgecolor="none", pad=0.5))
for r, (x, y) in pos.items():
    ax2.plot(x, y, "o", ms=15, mfc="white", mec="black", mew=1.0)
    ax2.text(x, y, str(r), ha="center", va="center", fontsize=8)
ax2.set_xlim(-1.35, 1.35)
ax2.set_ylim(-1.35, 1.35)
ax2.set_aspect("equal")
ax2.axis("off")
ax2.set_title("(b) $X^{\\mathrm{HC}}$, $N=6$: one Hamiltonian cycle", fontsize=9)
ax2.text(0, -1.33, "solid: tour (3 chords + 3 base paths); dashed: base arcs it skips", ha="center", fontsize=7)

fig.tight_layout()
fig.savefig(os.path.join(HERE, "fig1_pullbacks.pdf"))
print("wrote fig1_pullbacks.pdf")
