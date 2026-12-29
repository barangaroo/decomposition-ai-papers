#!/usr/bin/env python3
"""Draw Figure 1: the base-2q line family in Z/NZ for q = 5 (exact construction of Definition 2.2).

Panel (a) shows the q + 1 = 6 lines through the origin of the plane F_5^2 in the digit box {0,...,4}^2.
Panel (b) shows the same sets after the digit map (x, y) -> x + 2q*y, as integers in
[0, 2q^2 - q - 1] = [0, 44]; read modulo any N >= 4q^2 - 2q - 1 = 89 they are subsets of Z/NZ.
The script asserts the two facts the caption states (q^2 distinct cross differences for every
pair of distinct directions, and no wrap-around) before drawing.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt  # noqa: E402

Q = 5
N_MIN = 4 * Q * Q - 2 * Q - 1  # 89

lines = {}
for s in range(Q):
    lines[str(s)] = [(x, (s * x) % Q) for x in range(Q)]
lines["inf"] = [(0, y) for y in range(Q)]


def emb(pt):
    return pt[0] + 2 * Q * pt[1]


# Checks behind the caption (Lemma 1.2 at q = 5, N = 89).
for a in lines:
    for b in lines:
        if a != b:
            diffs = {(emb(u) - emb(v)) % N_MIN for u in lines[a] for v in lines[b]}
            assert len(diffs) == Q * Q
assert max(emb(p) for L in lines.values() for p in L) == 2 * Q * Q - Q - 1 == 44
assert len({((dx + 2 * Q * dy) % N_MIN) for dx in range(-(Q - 1), Q) for dy in range(-(Q - 1), Q)}) == (2 * Q - 1) ** 2

styles = {
    "0": ("o", "-", "#1b9e77"),
    "1": ("s", "--", "#d95f02"),
    "2": ("^", "-.", "#7570b3"),
    "3": ("D", ":", "#e7298a"),
    "4": ("v", (0, (5, 1, 1, 1)), "#66a61e"),
    "inf": ("x", (0, (1, 1)), "#000000"),
}
labels = {k: (r"$A_{\infty}$" if k == "inf" else rf"$A_{{{k}}}$: $y={k}x\ \mathrm{{mod}}\ 5$") for k in lines}
labels["inf"] = r"$A_{\infty}$: $x=0$"

plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "font.family": "serif"})
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.4, 2.9), gridspec_kw={"width_ratios": [1, 1.55]})

offs = {"0": (-0.12, -0.12), "1": (0.12, -0.12), "2": (-0.12, 0.12), "3": (0.12, 0.12), "4": (0.0, 0.17), "inf": (0.0, -0.17)}
for k, pts in lines.items():
    m, ls, c = styles[k]
    dx, dy = offs[k]
    xs = [p[0] + dx for p in pts]
    ys = [p[1] + dy for p in pts]
    ax1.plot(xs, ys, marker=m, linestyle="none", color=c, markersize=4.5, label=labels[k])
ax1.set_xticks(range(Q))
ax1.set_yticks(range(Q))
ax1.set_xlim(-0.6, Q - 0.4)
ax1.set_ylim(-0.6, Q - 0.4)
ax1.set_xlabel(r"digit $x$")
ax1.set_ylabel(r"digit $y$")
ax1.set_title(r"(a) the 6 lines through $0$ of $\mathbb{F}_5^2$", fontsize=9)
ax1.grid(True, linewidth=0.3)
ax1.set_aspect("equal")

order = ["0", "1", "2", "3", "4", "inf"]
for row, k in enumerate(order):
    m, ls, c = styles[k]
    zs = sorted(emb(p) for p in lines[k])
    yv = len(order) - 1 - row
    ax2.plot([0, 44], [yv, yv], color="0.8", linewidth=0.5)
    ax2.plot(zs, [yv] * len(zs), marker=m, linestyle="none", color=c, markersize=4.5)
ax2.set_yticks(range(len(order)))
ax2.set_yticklabels([r"$A_{\infty}$" if k == "inf" else rf"$A_{{{k}}}$" for k in reversed(order)])
ax2.set_xticks([0, 10, 20, 30, 40, 44])
ax2.set_xlim(-1.5, 45.5)
ax2.set_ylim(-0.7, len(order) - 0.3)
ax2.set_xlabel(r"$z = x + 10y \in \{0,\dots,44\} \subset \mathbb{Z}/N\mathbb{Z}$, any $N \geq 89$")
ax2.set_title(r"(b) after the digit map, in $\mathbb{Z}/N\mathbb{Z}$", fontsize=9)
ax2.grid(True, axis="x", linewidth=0.3)

fig.legend(loc="lower center", ncol=3, fontsize=7.5, frameon=False, bbox_to_anchor=(0.5, -0.02))
fig.tight_layout(rect=(0, 0.14, 1, 1))
fig.savefig("figure1_freiman_lines.pdf", metadata={"CreationDate": None, "ModDate": None, "Creator": None, "Producer": None})
print("figure1_freiman_lines.pdf written")
