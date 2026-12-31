#!/usr/bin/env python3
"""Figure 1 (schematic): the parent triangle, the corner holders and the four
placement families G, E, H, I of the corner reduction.

The prototype drawn here is an arbitrary illustrative shape with a full 60-degree
tip at A. It is not a piece of any dissection (none exists). Only the corner
placements are drawn; the two free placements are omitted.

Usage: python3 fig1.py     (writes fig1.pdf and fig1.png next to this script)
"""
import math
import os
import sys

if not __debug__:
    sys.exit("Run without -O.")

import matplotlib

matplotlib.use("Agg")
matplotlib.rcParams.update({"pdf.fonttype": 42, "font.size": 9})
import matplotlib.pyplot as plt  # noqa: E402

SQ3 = math.sqrt(3.0)
A, B, C = (0.0, 0.0), (1.0, 0.0), (0.5, SQ3 / 2)
O = (0.5, SQ3 / 6)


def rot(p, ang, c=(0.0, 0.0)):
    x, y = p[0] - c[0], p[1] - c[1]
    ca, sa = math.cos(ang), math.sin(ang)
    return (c[0] + ca * x - sa * y, c[1] + sa * x + ca * y)


def refl(p, a, b):
    """Reflect p in the line through a and b."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    px, py = p[0] - a[0], p[1] - a[1]
    t = px * ux + py * uy
    fx, fy = a[0] + t * ux, a[1] + t * uy
    return (2 * fx - p[0], 2 * fy - p[1])


def R(p):  # cycles A -> B -> C -> A
    return rot(p, 2 * math.pi / 3, O)


def S(p):  # exchanges B and C, fixes A
    return refl(p, A, ((B[0] + C[0]) / 2, (B[1] + C[1]) / 2))


def F(p):  # exchanges A and B, fixes C
    return refl(p, C, ((A[0] + B[0]) / 2, (A[1] + B[1]) / 2))


def prototype():
    """Illustrative closed shape with a full 60-degree tip at A."""
    pts = [A]
    for i in range(0, 61):
        phi = math.radians(i)
        r = 0.27 + 0.035 * math.sin(5 * phi) - 0.02 * math.cos(9 * phi)
        if i < 6:
            r = 0.16 + (r - 0.16) * i / 6
        if i > 55:
            r = 0.16 + (r - 0.16) * (60 - i) / 5
        pts.append((r * math.cos(phi), r * math.sin(phi)))
    return pts


Q = prototype()
Y = max(Q, key=lambda p: math.hypot(*p) if abs(math.degrees(math.atan2(p[1], p[0])) - 32) < 4 else 0)


def f2_free(p):
    """Schematic third holder sending Y to C: z -> C + Rot(60 deg)(z - Y)."""
    q = rot(p, math.radians(60), Y)
    return (q[0] - Y[0] + C[0], q[1] - Y[1] + C[1])


def comp(*maps):
    def g(p):
        for m in reversed(maps):
            p = m(p)
        return p
    return g


I = comp()
FAMILIES = [
    ("G:  $(I,\\ R,\\ R^2)$\nsame tip at all corners", [I, R, comp(R, R)], None),
    ("E:  $(I,\\ R,\\ R^2S)$\nsame tip at all corners", [I, R, comp(R, R, S)], "E"),
    ("H:  $(I,\\ F,\\ f_2)$\n$f_2(Y)=C$, $Y\\neq A$", [I, F, f2_free], "H"),
    ("I:  $(I,\\ R,\\ f_2)$\n$f_2(Y)=C$, $Y\\neq A$", [I, R, f2_free], "I"),
]
STYLES = [
    dict(fc="0.80", ec="black", ls="-", hatch=None),
    dict(fc="white", ec="black", ls="--", hatch="////"),
    dict(fc="white", ec="black", ls=":", hatch="...."),
]
LABELS = ["$f_0Q=Q$ (holder of $A$)", "$f_1Q$ (holder of $B$)", "$f_2Q$ (holder of $C$)"]


def draw(ax, title, maps, kind):
    ax.plot([A[0], B[0], C[0], A[0]], [A[1], B[1], C[1], A[1]], color="black", lw=1.2)
    for m, st, lab in zip(maps, STYLES, LABELS):
        P = [m(p) for p in Q]
        ax.fill([p[0] for p in P], [p[1] for p in P], facecolor=st["fc"], edgecolor=st["ec"],
                ls=st["ls"], lw=1.0, hatch=st["hatch"], label=lab)
    if kind == "E":
        # Q lies in the kite 2x+y<=1, x+2y<=1 (the two mirror separations)
        M_AB = (0.5, 0.0)
        M_AC = (C[0] / 2, C[1] / 2)
        ax.plot([M_AB[0], O[0], M_AC[0]], [M_AB[1], O[1], M_AC[1]], color="0.35", lw=0.9, ls="-.")
        ax.text(0.17, 0.21, "kite $V$", fontsize=8, color="0.25")
    if kind == "H":
        # Q lies in the half-triangle 2x+y<=1 (median from C)
        ax.plot([0.5, C[0]], [0.0, C[1]], color="0.35", lw=0.9, ls="-.")
    if kind in ("H", "I"):
        ax.plot([Y[0]], [Y[1]], marker="o", ms=4, color="black")
        ax.annotate("$Y$", Y, xytext=(4, 2), textcoords="offset points", fontsize=9)
        ax.annotate("", xy=(C[0] - 0.01, C[1] - 0.04), xytext=(Y[0] + 0.02, Y[1] + 0.02),
                    arrowprops=dict(arrowstyle="->", lw=0.8, color="0.3", connectionstyle="arc3,rad=-0.25"))
        ax.text(0.10, 0.50, "$f_2$", fontsize=9, color="0.25")
    for p, n, off in ((A, "$A$", (-10, -4)), (B, "$B$", (3, -4)), (C, "$C$", (4, 0))):
        ax.annotate(n, p, xytext=off, textcoords="offset points", fontsize=10)
    ax.plot([O[0]], [O[1]], marker="+", ms=6, color="black")
    ax.annotate("$O$", O, xytext=(3, -9), textcoords="offset points", fontsize=8)
    ax.set_title(title, fontsize=9)
    ax.set_aspect("equal")
    ax.set_xlim(-0.08, 1.08)
    ax.set_ylim(-0.08, 0.95)
    ax.axis("off")


def main():
    fig, axes = plt.subplots(1, 4, figsize=(7.0, 2.5))
    for ax, (title, maps, kind) in zip(axes, FAMILIES):
        draw(ax, title, maps, kind)
    h, l = axes[0].get_legend_handles_labels()
    fig.legend(h, l, loc="lower center", ncol=3, frameon=False, fontsize=8)
    fig.tight_layout(rect=(0, 0.09, 1, 1))
    here = os.path.dirname(os.path.abspath(__file__))
    fig.savefig(os.path.join(here, "fig1.pdf"), metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(os.path.join(here, "fig1.png"), dpi=200)
    # sanity: the drawn corner placements send A to A, B, C (G, E) or Y to C (H, I)
    for title, maps, kind in FAMILIES:
        a0, a1 = maps[0](A), maps[1](A)
        assert math.dist(a0, A) < 1e-12 and math.dist(a1, B) < 1e-12, title
        target = maps[2](A) if kind in (None, "E") else maps[2](Y)
        assert math.dist(target, C) < 1e-12, title
    print("wrote fig1.pdf and fig1.png")


if __name__ == "__main__":
    main()
