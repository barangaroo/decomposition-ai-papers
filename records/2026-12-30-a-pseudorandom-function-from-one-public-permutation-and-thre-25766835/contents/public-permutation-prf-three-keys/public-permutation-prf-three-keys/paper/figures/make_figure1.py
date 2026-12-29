#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Figure script requires assertions. Disable Python optimization (-O).")

"""Figure 1: (a) the three-key construction (schematic); (b) schematic exponent regions (log_N q_pi, log_N q_c),
constants ignored, for which the advantage bounds are small: Theorem 1(2) (q_pi^2 q_c < N^2, q_c < N) against bounds of the form
(q_pi^2 q_c + q_pi q_c^2 + q_c^3)/N^2 (exact inequalities between exponents, constants ignored)."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, Rectangle  # noqa: E402

fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.0, 4.2), gridspec_kw={"width_ratios": [1.2, 1]})

# (a) schematic
ax.set_xlim(0, 10)
ax.set_ylim(0, 6)
ax.axis("off")


def box(x, y, w, h, text, fc="#eef3fb"):
    ax.add_patch(Rectangle((x, y), w, h, facecolor=fc, edgecolor="#333333", lw=1.0))
    ax.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=9)


def arrow(x1, y1, x2, y2):
    ax.add_patch(FancyArrowPatch((x1, y1), (x2, y2), arrowstyle="->", mutation_scale=10, lw=1.0, color="#333333"))


box(0.2, 2.6, 1.4, 0.8, r"$x$")
box(2.4, 4.0, 1.8, 0.8, r"$K_0 d_x$")
box(2.4, 1.2, 1.8, 0.8, r"$K_1 d_x$")
box(5.0, 4.0, 1.6, 0.8, r"$\pi$", fc="#fdecea")
box(5.0, 1.2, 1.6, 0.8, r"$\pi$", fc="#fdecea")
box(7.3, 2.6, 2.5, 0.8, r"$K_2\,\pi(\cdot)^{-1}\pi(\cdot)$")
arrow(1.6, 3.0, 2.4, 4.4)
arrow(1.6, 3.0, 2.4, 1.6)
arrow(4.2, 4.4, 5.0, 4.4)
arrow(4.2, 1.6, 5.0, 1.6)
arrow(6.6, 4.4, 7.3, 3.2)
arrow(6.6, 1.6, 7.3, 2.8)
ax.text(3.3, 3.0, r"$K_0D\cap K_1D=\emptyset$", ha="center", fontsize=8.5, color="#444444")
ax.text(5.8, 5.2, "public, forward and inverse queries", ha="center", fontsize=8.5, color="#a23")
ax.set_title("(a) the three-key construction (schematic)", fontsize=10)

# (b) exponent regions: x = log_N q_pi, y = log_N q_c in [0, 1]
xs = [i / 400 for i in range(401)]
ours = [min(1.0, 2 - 2 * x) for x in xs]                       # 2x + y < 2 and y <= 1
prior = [min(1.0, 2 - 2 * x, (2 - x) / 2, 2 / 3) for x in xs]   # 2x+y<2, x+2y<2, 3y<2
for a, b in zip(ours, prior):
    assert a >= b
bx.fill_between(xs, 0, ours, color="#1f77b4", alpha=0.25, label=r"Theorem 1(2): $q_\pi^2q_c\ll N^2$, $q_c\ll N$")
bx.plot(xs, ours, color="#1f77b4", lw=2)
bx.plot(xs, prior, "--", color="#555555", lw=2,
        label=r"bounds $(q_\pi^2q_c+q_\pi q_c^2+q_c^3)/N^2$ [Men25, Tab. 1]")
bx.plot([2 / 3], [2 / 3], "o", color="#333333", ms=4)
bx.annotate(r"$q_\pi=q_c=N^{2/3}$", (2 / 3, 2 / 3), textcoords="offset points", xytext=(6, 6), fontsize=8)
bx.set_xlim(0, 1)
bx.set_ylim(0, 1.05)
bx.set_xlabel(r"$\log_N q_\pi$ (primitive queries)")
bx.set_ylabel(r"$\log_N q_c$ (construction queries)")
bx.set_title("(b) query exponents with small bound (schematic)", fontsize=10)
bx.legend(fontsize=7.5, frameon=False, loc="lower left")
bx.grid(True, lw=0.3, alpha=0.5)

fig.tight_layout()
fig.savefig("figure1_three_key.pdf")
print("figure1_three_key.pdf written")
