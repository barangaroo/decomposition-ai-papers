#!/usr/bin/env python3
"""Figure 1: exact slices of the subdivision of Lemma 10. Left: N = 3, plane h_0 = 3/2. Right: N = 4, plane h_0 = 3/2, h_1 = c, which contains both optimal schedules.
Usage: make_figure1.py VERIFY_DIR"""
import glob, json, os, sys
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
plt.rcParams.update({"xtick.labelsize": 8.5, "ytick.labelsize": 8.5})
import numpy as np
from matplotlib.patches import Rectangle
sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1])
from exact import QS, SC, HERE as DATA
from cover import holds, pick
from pointwise import OPT
HERE = os.path.dirname(os.path.abspath(__file__)); K = SC; RHO = 5/64
def leaves(N, fixed):
    """The walk of Lemma 10, restricted to boxes that meet the plane h_m = fixed[m]; half-open, so each point of the plane is met once."""
    q = QS[N]; stored = {}; out = []; st = [[0]*N+[4096*K]*N]; inside = lambda b: all(b[m] <= x*K < b[N+m] for m, x in fixed.items())
    for fn in glob.glob(os.path.join(DATA, "certificates", f"boxes_N{N}_*.json")):
        d = json.load(open(fn))
        for c in d["boxes"]: stored[tuple(c["lo"]+c["hi"])] = 4
        for lo, hi in d["ball"]: stored[tuple(lo+hi)] = 5
    while st:
        out += [(b, stored[tuple(b)]) for b in st if tuple(b) in stored]; st = [b for b in st if tuple(b) not in stored]; nxt = []
        if not st: break
        B = np.array(st); ks, js = pick(B[:, :N]/K, B[:, N:]/K, float(q))
        for b, k, i in zip(st, map(int, ks), map(int, js)):
            if k >= 0: assert holds(k, i, b[:N], b[N:], q); out.append((b, k)); continue
            w = [y-x for x, y in zip(b[:N], b[N:])]; m = w.index(max(w)); mid = (b[m]+b[N+m])//2; c = list(b); d = list(b); d[N+m] = mid; c[m] = mid
            nxt += [x for x in (d, c) if inside(x)]
        st = nxt
    return sorted(out)
cols = ["#DD8452", "#55A868", "#4C72B0", "#8172B3", "#E9A3A6", "#FFD92F"]; hat = ["..", "", "", "//", "", ""]
names = ["Huber", "overshoot", "quadratic", "two-threshold", "Gram box (Lemma 7)", "box inside a ball"]
fig, axes = plt.subplots(1, 2, figsize=(6.6, 3.05)); seen = set()
for ax, N, fixed, (p, r), (x0, x1, y0, y1), title in ((axes[0], 3, {0: 1.5}, (1, 2), (0, 5, 0, 3.5), "three steps, $h_0=3/2$"), (axes[1], 4, {0: 1.5, 1: float(OPT[4][0][1])}, (2, 3), (1.1, 1.9, 1.1, 1.9), "four steps, $h_0=3/2$, $h_1=c$")):
    L = leaves(N, fixed); print(f"N = {N}: {len(L)} boxes met by the plane")
    for b, k in L:
        X, Y, X2, Y2 = b[p]/K, b[r]/K, b[N+p]/K, b[N+r]/K
        if X2 > x0 and X < x1 and Y2 > y0 and Y < y1: ax.add_patch(Rectangle((X, Y), X2-X, Y2-Y, facecolor=cols[k], hatch=hat[k], edgecolor="k", linewidth=0.25)); seen.add(k)
    for h in OPT[N]: ax.add_patch(Rectangle((h[p]-RHO, h[r]-RHO), 2*RHO, 2*RHO, fill=False, edgecolor="k", linewidth=1.3, linestyle="--")); ax.plot([h[p]], [h[r]], "k*", markersize=9)
    ax.set_xlim(x0, x1); ax.set_ylim(y0, y1); ax.set_xlabel(f"$h_{p}$", fontsize=9.5); ax.set_ylabel(f"$h_{r}$", fontsize=9.5); ax.set_title(title, fontsize=9.5)
seen = sorted(seen)
fig.legend([Rectangle((0, 0), 1, 1, facecolor=cols[k], hatch=hat[k], edgecolor="k", linewidth=0.3) for k in seen], [names[k] for k in seen], loc="lower center", ncol=3, fontsize=9, frameon=False, handlelength=1.6)
fig.tight_layout(rect=(0, 0.14, 1, 1)); fig.savefig(os.path.join(HERE, "figure1.pdf"), metadata={"CreationDate": None, "ModDate": None})
