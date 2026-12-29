#!/usr/bin/env python3
"""Figure 1: exact barcodes of five consecutive translates S, tS, ..., t^4 S at node 1, (M,B)=(6,3), for t = g and t = g^2.
Usage: python3 make_figure1.py VERIFY_DIR   (VERIFY_DIR holds barcode.py). Writes figure1.pdf and prints the bars."""
import sys
if not __debug__: sys.exit("Run without -O.")
sys.path.insert(0, sys.argv[1])
from fractions import Fraction
import barcode
import matplotlib
matplotlib.use("pdf")
matplotlib.rcParams.update({"pdf.fonttype": 42, "font.size": 9, "svg.hashsalt": "1", "path.simplify": False})
import matplotlib.pyplot as plt

NODE, M, B, K = 1, 6, 3, 5
G = [list(map(Fraction, r)) for r in barcode.G]
def mul(P, Q): return [[sum(P[i][k]*Q[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def apply(P, x): return [sum(P[i][k]*x[k] for k in range(4)) for i in range(4)]
steps = {"$t=g$": G, "$t=g^2$": mul(G, G)}
fig, axes = plt.subplots(1, 2, figsize=(6.6, 2.5), sharey=False)
out = {}
for ax, (name, T) in zip(axes, steps.items()):
    x, labels = [0, 0, 1, 0], []
    for _ in range(K):
        labels.append(x); x = apply(T, x)
    dims, bars = barcode.intervals(NODE, M, B, labels)
    out[name] = ([dims[1, j] for j in range(1, K+1)], sorted(bars.items()))
    long = [(i, j, n) for (i, j), n in sorted(bars.items()) if j > i]
    for row, (i, j, n) in enumerate(long):
        ax.plot([i-0.35, j+0.35], [row, row], color="black", lw=2.2, ls="-", solid_capstyle="butt")
        ax.text(j+0.45, row, f"{n}", va="center", fontsize=8)
    single = sum(1 for (i, j) in bars if i == j)
    ax.set_xticks(range(1, K+1)); ax.set_xticklabels(["$S$", "$tS$", "$t^2S$", "$t^3S$", "$t^4S$"])
    ax.set_yticks([]); ax.set_xlim(0.4, K+1.0); ax.set_ylim(-0.8, max(len(long), 1)-0.2)
    ax.set_title(f"{name}: common dimensions " + ", ".join(map(str, out[name][0][:3])) + ", ...", fontsize=9)
    for s in ("top", "right", "left"): ax.spines[s].set_visible(False)
    ax.set_xlabel("translate (band)")
fig.tight_layout()
fig.savefig("figure1.pdf", metadata={"CreationDate": None, "ModDate": None})
for k, (d, b) in out.items(): print(k, "dims", d, "bars", b)
