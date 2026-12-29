#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Figure script requires assertions. Disable Python optimization (-O).")

"""Figure 1: (a) a 3-partite linear hyperforest (schematic); (b) the range of p allowed by
Theorem 2 against the cubic condition of Note 000108, Theorem 3.1 (exact formulas)."""

import math

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Polygon  # noqa: E402

COL = {0: "#1f77b4", 1: "#d62728", 2: "#2ca02c"}
NAMES = {0: r"$\pi_1$", 1: r"$\pi_2$", 2: r"$\pi_3$"}

fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.0, 4.0), gridspec_kw={"width_ratios": [1.15, 1]})

# (a) components: a 3-edge star, a path of two 3-edges, a single 3-edge, an isolated unknown
pos = {}
cls = {}
def polar(deg, r=1.15, cx=1.15, cy=1.9):
    return cx + r * math.cos(math.radians(deg)), cy + r * math.sin(math.radians(deg))


pts = [("a0", 1.15, 1.9, 0)]  # (name, x, y, class): a star of three equations around a0
for k, (d1, d2) in enumerate(((70, 110), (190, 230), (310, 350))):
    pts += [("a%d" % (2 * k + 1),) + polar(d1) + (1,), ("a%d" % (2 * k + 2),) + polar(d2) + (2,)]
pts += [
    ("b0", 3.0, 3.1, 0), ("b1", 3.8, 3.1, 1), ("b2", 3.4, 2.4, 2), ("b3", 4.1, 1.8, 0), ("b4", 3.0, 1.7, 1),
    ("c0", 4.7, 3.1, 0), ("c1", 5.4, 3.1, 1), ("c2", 5.05, 2.45, 2),
    ("d0", 5.05, 1.2, 1),
]
for nm, x, y, c in pts:
    pos[nm], cls[nm] = (x, y), c
edges = [("a0", "a1", "a2"), ("a0", "a3", "a4"), ("a0", "a5", "a6"), ("b0", "b1", "b2"), ("b2", "b3", "b4"),
         ("c0", "c1", "c2")]
for ed in edges:
    for v in ed:
        assert len({cls[w] for w in ed}) == 3
    ax.add_patch(Polygon([pos[v] for v in ed], closed=True, facecolor="#dddddd", edgecolor="#555555",
                         alpha=0.6, lw=1.0))
for nm, (x, y) in pos.items():
    ax.plot(x, y, "o", ms=10, color=COL[cls[nm]], mec="black", mew=0.6, zorder=3)
for c in range(3):
    ax.plot([], [], "o", ms=9, color=COL[c], mec="black", mew=0.6, label="value of " + NAMES[c])
ax.legend(loc="upper center", bbox_to_anchor=(0.5, 0.02), ncol=3, fontsize=8, frameon=False)
ax.text(1.15, 0.45, r"$n_1=7$", ha="center", fontsize=9)
ax.text(3.55, 0.95, r"$n_2=5$", ha="center", fontsize=9)
ax.text(5.05, 1.95, r"$n_3=3$", ha="center", fontsize=9)
ax.text(5.05, 0.75, r"$n_4=1$", ha="center", fontsize=9)
ax.set_xlim(-0.2, 5.8)
ax.set_ylim(-0.1, 3.6)
ax.set_aspect("equal")
ax.axis("off")
ax.set_title("(a) equations $P_aQ_bR_c=\\lambda$: each triangle is one equation", fontsize=10)

# (b) largest p/N allowed for components of equal size xi (exact formulas, log-log)
xis = [3 + k for k in range(0, 400)]
ours = [1.0 / (17 * x) for x in xis]          # p * xi <= N / 17  (sum n_j^2 = p xi)
cubic = [1.0 / (8 * x * x) for x in xis]      # p * xi^2 <= N / 8 (sum n_j^3 = p xi^2)
assert all(o > c for o, c in zip(ours, cubic))  # 8 xi > 17 for xi >= 3
bx.loglog(xis, ours, "-", color="#1f77b4", lw=2, label=r"Theorem 2 ($t\geq3$): $\xi p\leq N/17$")
bx.loglog(xis, cubic, "--", color="#7f7f7f", lw=2,
          label=r"cubic condition [Cl26, Thm. 3.1]: $\xi^2 p\leq N/8$")
bx.set_xlabel(r"component size $\xi$ (all components equal)")
bx.set_ylabel(r"largest allowed $p/N$")
bx.set_title("(b) number of unknowns covered", fontsize=10)
bx.legend(fontsize=8, frameon=False, loc="lower left")
bx.grid(True, which="both", lw=0.3, alpha=0.5)

fig.tight_layout()
fig.savefig("figure1_hyperforest.pdf")
print("figure1_hyperforest.pdf written")
