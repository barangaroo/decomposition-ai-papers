#!/usr/bin/env python3
"""Figure 1: exact slice of the subdivision of [0,4096]^5 through the plane h_1 = 2, h_2 = sqrt2, h_4 = 3/2. Usage: make_figure1.py VERIFY_DIR"""
import glob, json, os, sys
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Rectangle
sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1])
from core import CERT, QS, SC
from cover_exact import AB, RS, pick, t_huber, t_over, t_quad, t_two
HERE = os.path.dirname(os.path.abspath(__file__)); K = SC; q = QS[5]; S2 = 2**0.5; HS = (S2, 2, S2, (7+4*S2)**0.5, 1.5); RHO = 5/64
stored = {}
for fn in glob.glob(os.path.join(CERT, "boxes_N5_*of12.json")):
    d = json.load(open(fn))
    for c in d["boxes"]: stored[tuple(c["lo"]+c["hi"])] = 4
    for lo, hi in d["collar"]: stored[tuple(lo+hi)] = 5
inside = lambda b: all(b[m] <= HS[m]*K < b[5+m] for m in (1, 2, 4))     # half-open, so each point of the plane is met once
st = [[0]*5+[4096*K]*5]; leaves = []
while st:                                                  # the walk of Lemma 10, level by level, restricted to nodes that meet the plane
    leaves += [(b, stored[tuple(b)]) for b in st if tuple(b) in stored]; st = [b for b in st if tuple(b) not in stored]; nxt = []
    if not st: break
    B = np.array(st); ks, js = pick(B[:, :5]/K, B[:, 5:]/K, float(q))
    for b, k, i in zip(st, map(int, ks), map(int, js)):
        l, u = b[:5], b[5:]
        if k >= 0:
            assert (t_huber(l, u, q) if k == 0 else t_over(l, u, q, i) if k == 1 else t_quad(l, u, q, RS[i]) if k == 2 else t_two(l, u, q, *AB[i])); leaves.append((b, k)); continue
        w = [y-x for x, y in zip(l, u)]; m = w.index(max(w)); mid = (l[m]+u[m])//2; c = list(b); d = list(b); d[5+m] = mid; c[m] = mid
        nxt += [x for x in (d, c) if inside(x)]
    st = nxt
leaves.sort()
cols = ["#DD8452", "#55A868", "#4C72B0", "#8172B3", "#E9A3A6", "#FFD92F"]; hat = ["..", "", "", "//", "", ""]
names = ["Huber", "overshoot", "quadratic", "two-threshold", "Gram box (Lemma 7)", "box inside the ball"]
fig, axes = plt.subplots(1, 2, figsize=(10.4, 5.1))
for ax, (x0, x1, y0, y1) in zip(axes, ((0, 6, 0, 8), (1.15, 1.7, 3.2, 3.95))):
    for b, k in leaves:
        X, Y, X2, Y2 = b[0]/K, b[3]/K, b[5]/K, b[8]/K
        if X2 > x0 and X < x1 and Y2 > y0 and Y < y1: ax.add_patch(Rectangle((X, Y), X2-X, Y2-Y, facecolor=cols[k], hatch=hat[k], edgecolor="k", linewidth=0.25))
    ax.add_patch(Rectangle((HS[0]-RHO, HS[3]-RHO), 2*RHO, 2*RHO, fill=False, edgecolor="k", linewidth=1.3, linestyle="--")); ax.plot([HS[0]], [HS[3]], "k*", markersize=9)
    ax.set_xlim(x0, x1); ax.set_ylim(y0, y1); ax.set_xlabel("$h_0$", fontsize=11); ax.set_ylabel("$h_3$", fontsize=11)
axes[0].set_title("part of the slice", fontsize=11); axes[1].set_title("near $h^*$ (star); dashed: ball of radius 5/64", fontsize=11)
seen = sorted({k for _, k in leaves})
fig.legend([Rectangle((0, 0), 1, 1, facecolor=cols[k], hatch=hat[k], edgecolor="k", linewidth=0.3) for k in seen], [names[k] for k in seen], loc="lower center", ncol=6, fontsize=10, frameon=False)
fig.tight_layout(rect=(0, 0.06, 1, 1)); fig.savefig(os.path.join(HERE, "figure1.pdf"), metadata={"CreationDate": None, "ModDate": None}); fig.savefig(sys.argv[2]) if len(sys.argv) > 2 else None
print("boxes met by the plane:", len(leaves))
