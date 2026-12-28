"""Figure 1: wiring diagram of the doubled regular 9-gon (n = 18) with each crossing drawn in its colour.
Needs matplotlib. Run from paper/figures/ inside the archive (it imports ../../verify/common.py).
The script asserts that the drawn colouring is an odd colouring of the arrangement graph."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "verify"))
from common import doubled_word, crossings, graph, label, colour, is_odd_colouring
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

m = 9; n, w, wire = doubled_word(m)
cr, adj = graph(n, w)
col = [colour(m, label(m, wire, p)) for (p, r) in cr]
assert is_odd_colouring(adj, dict(enumerate(col)))
# layered layout: each letter in the earliest column after the last letters on rows r-1, r, r+1
last = [-1] * (n + 2); colx = []
for r in w:
    x = max(last[r - 1], last[r], last[r + 1]) + 1
    colx.append(x); last[r] = x
X = max(colx) + 2
pos = list(range(n)); paths = {wi: [(-1, wi)] for wi in range(n)}
events = sorted(range(len(w)), key=lambda i: colx[i])
assert all(colx[events[i]] <= colx[events[i + 1]] for i in range(len(events) - 1))
# replay in column order (valid: letters in the same column commute)
pos = list(range(n)); paths = {wi: [(-0.5, wi)] for wi in range(n)}
order = sorted(range(len(w)), key=lambda i: (colx[i], i))
for i in order:
    r = w[i]; a, b = pos[r - 1], pos[r]; x = colx[i]
    paths[a] += [(x - 0.35, r - 1), (x + 0.35, r)]
    paths[b] += [(x - 0.35, r), (x + 0.35, r - 1)]
    pos[r - 1], pos[r] = b, a
for t, wi in enumerate(pos): paths[wi].append((X - 0.5, t))
palette = ["#1f77b4", "#d62728", "#2ca02c"]
fig, ax = plt.subplots(figsize=(10, 4.2))
for wi, pts in paths.items():
    xs, ys = zip(*pts); ax.plot(xs, ys, color="0.55", lw=0.8, zorder=1)
for i, (p, r) in enumerate(cr):
    ax.scatter([colx[i]], [r - 0.5], s=22, color=palette[col[i]], zorder=3, edgecolors="black", linewidths=0.3)
ax.set_xlim(-1, X); ax.set_ylim(-0.8, n - 0.2); ax.axis("off")
fig.tight_layout(); fig.savefig("fig1_wiring.pdf"); print("wrote fig1_wiring.pdf", len(cr), "crossings,", X, "columns")
