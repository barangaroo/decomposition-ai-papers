#!/usr/bin/env python3
"""Figure 1: exact slice of the certified partition of [0,4096]^4 through the plane h_2 = h_2^A, h_3 = 3/2."""
import json, os, sys
from fractions import Fraction as Fr
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = sys.argv[1]
OUT = os.path.join(HERE, "figure1.pdf")
bulk = json.load(open(os.path.join(CERT, "obsf_n4_compact_cover.json")))
inner = json.load(open(os.path.join(CERT, "theorem_a_interior_boxes.json")))
H2, H3 = Fr(3005144052529, 10**12), Fr(3, 2)          # h_2^A to 12 digits (inside every leaf boundary test below)
HA = (1.601231825852, 1.414213562373)
RHO = 5 / 64
cols = {"quad": "#4C72B0", "sym_huber": "#DD8452", "asym_huber": "#55A868", "ab_huber": "#8172B3",
        "rank5": "#C44E52", "collar": "#FFD92F"}
names = {"quad": "quadratic", "sym_huber": "Huber", "asym_huber": "overshoot", "ab_huber": "two-threshold Huber",
         "rank5": "rank-5 Gram box", "collar": "collar box"}
boxes = []
for L in bulk["certified_leaves"]:
    lo = [Fr(x, 8) for x in L["lo8"]]; hi = [Fr(x, 8) for x in L["hi8"]]
    boxes.append((lo, hi, L["w"]["type"]))
for key, kind in (("rank5_boxes", "rank5"), ("collar_A_boxes", "collar"), ("collar_B_boxes", "collar")):
    for B in inner[key]:
        boxes.append(([Fr(x, 256) for x in B["lo256"]], [Fr(x, 256) for x in B["hi256"]], kind))
sl = [(lo, hi, k) for lo, hi, k in boxes if lo[2] <= H2 <= hi[2] and lo[3] <= H3 <= hi[3]]
fig, axes = plt.subplots(1, 2, figsize=(10.4, 5.0))
for ax, (x0, x1) in zip(axes, ((0, 4), (1.2, 1.85))):
    used = set()
    for lo, hi, k in sl:
        if hi[0] < x0 or lo[0] > x1 or hi[1] < x0 or lo[1] > x1:
            continue
        ax.add_patch(Rectangle((float(lo[0]), float(lo[1])), float(hi[0] - lo[0]), float(hi[1] - lo[1]),
                               facecolor=cols[k], edgecolor="k", linewidth=0.15, label=None if k in used else names[k]))
        used.add(k)
    for (a, b), lab in ((HA, "$h_A$"), (HA[::-1], "$h_B$")):
        ax.add_patch(Rectangle((a - RHO, b - RHO), 2 * RHO, 2 * RHO, fill=False, edgecolor="k", linewidth=1.0, linestyle="--"))
        ax.plot([a], [b], "k*", markersize=9)
        if x1 - x0 < 1:
            ax.annotate(lab, (a, b), xytext=(4, 4), textcoords="offset points", fontsize=10)
    ax.set_xlim(x0, x1); ax.set_ylim(x0, x1); ax.set_aspect("equal")
    ax.set_xlabel("$h_0$"); ax.set_ylabel("$h_1$")
axes[0].set_title("slice $h_2=h_2^A\\approx3.00514,\\ h_3=3/2$ of $[0,4]^4$", fontsize=10)
axes[1].set_title("zoom near the two schedules (dashed: collar balls, radius 5/64)", fontsize=10)
h, l = [], []
for k in ("quad", "sym_huber", "asym_huber", "ab_huber", "rank5", "collar"):
    h.append(Rectangle((0, 0), 1, 1, facecolor=cols[k], edgecolor="k", linewidth=0.3)); l.append(names[k])
fig.legend(h, l, loc="lower center", ncol=6, fontsize=8.5, frameon=False)
fig.tight_layout(rect=(0, 0.06, 1, 1))
fig.savefig(OUT, metadata={"CreationDate": None, "ModDate": None})
print("slice boxes:", len(sl), "->", OUT)
