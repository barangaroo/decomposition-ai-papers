"""Draw Figures 1 and 2 (vector PDF) from verify/tilings.txt. Needs matplotlib; not needed for verification."""
if not __debug__:
    raise SystemExit("Run without -O.")
from itertools import product
from math import gcd
from pathlib import Path
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Rectangle

plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm", "pdf.fonttype": 42})
HERE = Path(__file__).resolve().parent
# Usage: python3 make_figures.py [path/to/tilings.txt]; the default is the archive's verify/tilings.txt.
CERT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent.parent / "verify" / "tilings.txt"
PAL = ["#e6194b", "#3cb44b", "#ffe119", "#4363d8", "#f58231", "#911eb4", "#46f0f0", "#f032e6",
       "#bcf60c", "#fabebe", "#008080", "#e6beff", "#9a6324", "#fffac8", "#aaffc3", "#808000"]


def motion(p, e):
    x, y = p
    if e & 4:
        x, y = y, x
    return (-x if e & 1 else x, -y if e & 2 else y)


def normalize(c):
    u, v = min(x for x, _ in c), min(y for _, y in c)
    return sorted((x - u, y - v) for x, y in c)


def row(X):
    for line in CERT.read_text().splitlines():
        if line.startswith("#"):
            continue
        cells, lat, cps = (f.split() for f in line.split("|"))
        if [tuple(map(int, c.split(","))) for c in cells] == X:
            return [int(t) for t in lat], [(int(c.split("@")[0]), *map(int, c.split("@")[1].split(","))) for c in cps]
    raise KeyError(X)


def reduce_shape(X):
    x0, y0 = X[0]
    d = 0
    for x, y in X:
        d = gcd(d, x - x0, y - y0)
    Z = [((x - x0) // d, (y - y0) // d) for x, y in X]
    half = all((a + b) % 2 == 0 for a, b in Z)
    if half:
        Z = [((a + b) // 2, (a - b) // 2) for a, b in Z]
    return d, half, normalize(Z)


def lift(p, d, half):
    x, y = p
    return (d * (x + y), d * (x - y)) if half else (d * x, d * y)


def tiles(X, W):
    """All tiles meeting the window [0,W)^2: list of (cells, colour index)."""
    (a, b, c), cps = row(X)
    d, half, Y = reduce_shape(X)
    k = 2 if half else 1
    base = [[lift((q[0] + u, q[1] + v), d, half) for q in (motion(p, e) for p in Y)] for e, u, v in cps]
    out = []
    R = 4 * W
    for i, j in product(range(-R, R), repeat=2):
        ox, oy = lift((i * a + j * b, j * c), d, half)
        if abs(ox) > 3 * W or abs(oy) > 3 * W:
            continue
        for s, (dx, dy) in enumerate((dx, dy) for dx in range(k * d) for dy in range(d)):
            for n, cp in enumerate(base):
                t = [(x + ox + dx, y + oy + dy) for x, y in cp]
                if any(0 <= x < W and 0 <= y < W for x, y in t):
                    out.append((t, n + len(base) * s))
    return out, (a, b, c), d, half


def grid(ax, cells, n, colour="#444444", label=None):
    for x, y in product(range(n), repeat=2):
        ax.add_patch(Rectangle((x, y), 1, 1, facecolor="white", edgecolor="#bbbbbb", lw=0.4))
    for x, y in cells:
        ax.add_patch(Rectangle((x, y), 1, 1, facecolor=colour, edgecolor="black", lw=0.6))
    ax.set_xlim(-0.2, n + 0.2), ax.set_ylim(-0.2, n + 0.2), ax.set_aspect("equal"), ax.axis("off")
    if label:
        ax.set_title(label, fontsize=9)


def window(ax, X, W, Hh, label, mark):
    """Cells of [0,W) x [0,Hh) labelled by the copy (modulo the period lattice) whose tile covers them."""
    ts, abc, d, half = tiles(X, max(W, Hh))
    cover = {}
    for t, col in ts:
        for p in t:
            assert p not in cover  # the drawn patch has no overlap
            cover[p] = col
    assert all((x, y) in cover for x, y in product(range(W), range(Hh)))  # and no gap in the window
    hit = set(next(t for t, _ in ts if mark in t))
    for x, y in product(range(W), range(Hh)):
        col = cover[(x, y)]
        dark = (x, y) in hit
        ax.add_patch(Rectangle((x, y), 1, 1, facecolor="black" if dark else PAL[col % len(PAL)],
                               edgecolor="white", lw=0.5, alpha=1 if dark else 0.45))
        ax.text(x + 0.5, y + 0.5, str(col + 1), ha="center", va="center", fontsize=8,
                color="white" if dark else "black")
    ax.set_xlim(0, W), ax.set_ylim(0, Hh), ax.set_aspect("equal"), ax.axis("off")
    ax.set_title(label, fontsize=9)


def fig1():
    X = [(0, 0), (2, 1), (2, 3), (2, 6), (4, 0)]
    fig, axs = plt.subplots(1, 2, figsize=(6.4, 2.9), gridspec_kw={"width_ratios": [1, 2.6]})
    grid(axs[0], X, 7, label="(a) the shape $X$")
    window(axs[1], X, 20, 10, "(b) part of its tiling: cell labels name the copy", (2, 2))
    fig.tight_layout()
    fig.savefig(HERE / "fig1_largest.pdf")


def fig2():
    X = [(0, 0), (0, 4), (2, 2), (2, 6), (4, 0)]
    d, half, Y = reduce_shape(X)
    fig, axs = plt.subplots(1, 3, figsize=(6.4, 2.7), gridspec_kw={"width_ratios": [1, 0.55, 1.75]})
    grid(axs[0], X, 7, label="(a) $X$, with $X=z+2HY$")
    grid(axs[1], Y, 3, colour="#888888", label="(b) $Y$")
    window(axs[2], X, 14, 10, "(c) part of the lifted tiling of $X$", (4, 2))
    fig.tight_layout()
    fig.savefig(HERE / "fig2_lift.pdf")


if __name__ == "__main__":
    fig1()
    fig2()
