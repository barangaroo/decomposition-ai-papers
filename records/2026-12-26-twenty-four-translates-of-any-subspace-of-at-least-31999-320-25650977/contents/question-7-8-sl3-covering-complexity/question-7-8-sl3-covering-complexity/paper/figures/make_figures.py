"""Draw Figure 1: the weights of V(20,8) and V(20,18) and the regions used in Sections 5-7.

Weights are computed exactly as the integer vectors alpha - beta for monomials x^alpha y^beta
of bidegree (a, b); the regions are drawn from the inequalities lambda_i >= a/20 (Section 5)
and |lambda_i| <= 4a/20 (inequality (7), Section 7). Usage: python3 make_figures.py
(needs matplotlib; writes fig1_weights.pdf next to this file).
"""
from itertools import product
from math import atan2, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

HERE = Path(__file__).resolve().parent


def compositions(n):
    return [(i, j, n - i - j) for i in range(n + 1) for j in range(n + 1 - i)]


def weights(a, b):
    return sorted({tuple(x - y for x, y in zip(al, be))
                   for al in compositions(a) for be in compositions(b)})


def xy(l):
    # Orthonormal coordinates on the plane lambda_1 + lambda_2 + lambda_3 = const.
    return ((l[0] - l[1]) / sqrt(2), (2 * l[2] - l[0] - l[1]) / sqrt(6))


def clip(s, bounds):
    """Points (l1,l2,l3) with sum s and lo_i <= l_i <= hi_i: vertices of the polygon, by brute force
    over pairs of active constraints (exact for these small polytopes)."""
    pts = []
    cons = []
    for i, (lo, hi) in enumerate(bounds):
        cons.append((i, lo, 1))
        cons.append((i, hi, -1))
    for (i, v, _), (j, w, _) in product(cons, cons):
        if i >= j:
            continue
        k = 3 - i - j
        l = [0.0, 0.0, 0.0]
        l[i], l[j] = v, w
        l[k] = s - v - w
        if all(lo - 1e-9 <= l[m] <= hi + 1e-9 for m, (lo, hi) in enumerate(bounds)):
            pts.append(tuple(l))
    pts = list(set(pts))
    if len(pts) < 2:
        return []
    c = [sum(p[m] for p in pts) / len(pts) for m in range(3)]
    cx, cy = xy(c)
    return sorted((xy(p) for p in pts), key=lambda q: atan2(q[1] - cy, q[0] - cx))


def panel(ax, a, b, title):
    s = a - b
    thr = a / 20
    hull = clip(s, [(-b, a)] * 3)
    ax.add_patch(Polygon(hull, closed=True, fill=False, lw=0.8, ec="0.35"))
    ws = weights(a, b)
    box = 4 * a / 20
    close = 20 * s < 3 * a
    inside = [l for l in ws if close and max(abs(x) for x in l) <= box]
    rest = [l for l in ws if l not in inside]
    ax.scatter(*zip(*[xy(l) for l in rest]), s=7, c="0.55", marker="o", lw=0, label="weights of $V(a,b)$")
    if inside:
        ax.scatter(*zip(*[xy(l) for l in inside]), s=9, c="black", marker="s", lw=0,
                   label="weights with all $|\\lambda_i| \\leq 4a/20$")
        boxp = clip(s, [(-box, box)] * 3)
        ax.add_patch(Polygon(boxp, closed=True, fill=False, ec="black", lw=1.6))
    for i, ls in zip(range(3), ["--", "-.", ":"]):
        seg = clip(s, [(-b, a) if m != i else (thr, thr) for m in range(3)])
        # seg has two end points (a degenerate polygon); draw it as a line
        pts = [p for p in seg]
        if len(pts) >= 2:
            xs, ys = zip(*pts)
            ax.plot(xs, ys, ls=ls, c="black", lw=1.1, label=f"$\\lambda_{i+1} = a/20$")
    ax.set_aspect("equal")
    ax.set_title(title, fontsize=10)
    ax.set_xlabel("$(\\lambda_1-\\lambda_2)/\\sqrt{2}$", fontsize=9)
    ax.set_ylabel("$(2\\lambda_3-\\lambda_1-\\lambda_2)/\\sqrt{6}$", fontsize=9)
    ax.tick_params(labelsize=8)


def main():
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 4.3))
    panel(axes[0], 20, 8, "$V(20,8)$: $a-b \\geq 3a/20$ (Section 6)")
    panel(axes[1], 20, 18, "$V(20,18)$: $a-b < 3a/20$ (Section 7)")
    h, l = axes[1].get_legend_handles_labels()
    fig.legend(h, l, loc="lower center", ncol=3, fontsize=8, frameon=False)
    fig.tight_layout(rect=(0, 0.1, 1, 1))
    fig.savefig(HERE / "fig1_weights.pdf")


if __name__ == "__main__":
    main()
