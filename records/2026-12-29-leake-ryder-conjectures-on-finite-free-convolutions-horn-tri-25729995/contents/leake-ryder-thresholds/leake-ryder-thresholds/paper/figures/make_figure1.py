#!/usr/bin/env python3
"""Generate reproducible vector Figure 1 (PDF) for the Leake-Ryder thresholds paper.

Panel (a): Quadratic kernel factor u_n(y) = y^2 + (8/n)y + 12/(n(n-1)) for degrees n in {3, 4, 5, 8},
           showing the exact discriminant transition Delta_n = 16(n - 4)/(n^2(n - 1)) from n = 3 (< 0)
           to n >= 4 (>= 0, with both roots in [-1, 0]) underlying Theorem 1 (Conjecture 2.4).
Panel (b): Symmetric slice x_1 = x_3 = s of the 3-variable multiaffine sets in (2s, x_2)-coordinates
           with separating hyperplane x_1 + 4 x_2 + x_3 = c underlying Theorem 2 (Conjecture 3.5).
"""
import os
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main() -> None:
    out_dir = os.path.dirname(os.path.abspath(__file__))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10.0,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.3,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "axes.linewidth": 0.8,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.35), constrained_layout=True)

    # ------------------------------------------------------------------
    # Panel (a): Quadratic kernel factor u_n(y) across threshold n = 4
    # ------------------------------------------------------------------
    y = np.linspace(-1.62, 0.22, 600)
    ax1.axvspan(-1.0, 0.0, color="#E6F2F8", alpha=0.7, zorder=0, label="Domination window $[-1, 0]$")
    ax1.axhline(0.0, color="#444444", lw=0.8, zorder=1)
    ax1.axvline(-1.0, color="#888888", lw=0.7, ls=":", zorder=1)
    ax1.axvline(0.0, color="#888888", lw=0.7, ls=":", zorder=1)

    configs = [
        (3, "#D55E00", ":", 2.0, "$n = 3$ ($\\Delta_3 = -8/9 < 0$, no real roots)"),
        (4, "#0072B2", "-", 2.2, "$n = 4$ ($u_4(y) = (y+1)^2$, root $-1$)"),
        (5, "#009E73", "--", 1.9, "$n = 5$ (roots $-1,\\; -3/5$)"),
        (8, "#CC79A7", "-.", 1.9, "$n = 8$ (roots in $(-1, 0)$)"),
    ]

    for n_val, col, ls, lw, lbl in configs:
        un = y**2 + (8.0 / n_val) * y + 12.0 / (n_val * (n_val - 1.0))
        ax1.plot(y, un, color=col, linestyle=ls, linewidth=lw, label=lbl, zorder=3)

    # Plot exact real roots for n = 4, 5, 8
    ax1.scatter([-1.0], [0.0], color="#0072B2", marker="o", s=46, zorder=5)
    ax1.scatter([-1.0, -0.6], [0.0, 0.0], color="#009E73", marker="s", s=36, zorder=5)
    r8_minus = (-4.0 - 2.0 * np.sqrt(4.0 / 7.0)) / 8.0
    r8_plus = (-4.0 + 2.0 * np.sqrt(4.0 / 7.0)) / 8.0
    ax1.scatter([r8_minus, r8_plus], [0.0, 0.0], color="#CC79A7", marker="^", s=40, zorder=5)

    ax1.set_xlim(-1.62, 0.22)
    ax1.set_ylim(-0.18, 1.05)
    ax1.set_xlabel("Variable $y = x - 1$")
    ax1.set_ylabel("Quadratic factor $u_n(y)$ of kernel $q_n(y)$")
    ax1.set_title("(a) Theorem 1: Kernel transition at degree $n = 4$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")
    ax1.grid(True, linestyle=":", linewidth=0.5, alpha=0.55)

    # ------------------------------------------------------------------
    # Panel (b): Hahn-Banach separation in symmetric slice (S = x_1 + x_3, x_2)
    # ------------------------------------------------------------------
    # On symmetric plane x_1 = x_3 = s > 1 (so S = 2s > 2):
    # - Boundary of Ab(r): x_2 >= 2 / (s - 1)
    # - Boundary of Ab(p boxplus q boxplus r): x_2 >= (10 s + 2) / (s^2 - 1)
    # Exact Minkowski sum boundary on symmetric slice:
    # Given total S_tot = 2(s_c + s_d), minimize x_{2,c} + x_{2,d} = (10 s_c + 2)/(s_c^2 - 1) + 2/(s_d - 1)
    # over s_c > 1, s_d > 1 with 2(s_c + s_d) = S_tot.
    s_tot_vals = np.linspace(12.2, 22.0, 260)
    min_x2_sum = []
    for St in s_tot_vals:
        half_S = 0.5 * St  # s_c + s_d
        sc_grid = np.linspace(1.35, half_S - 1.15, 800)
        sd_grid = half_S - sc_grid
        vals = (10.0 * sc_grid + 2.0) / (sc_grid**2 - 1.0) + 2.0 / (sd_grid - 1.0)
        min_x2_sum.append(float(np.min(vals)))
    min_x2_sum = np.array(min_x2_sum)

    ax2.fill_between(
        s_tot_vals,
        min_x2_sum,
        5.5,
        color="#D8EAF6",
        alpha=0.75,
        zorder=1,
        label="$(\\mathrm{Ab}(p \\boxplus q \\boxplus r) + \\mathrm{Ab}(r)) \\cap \\{x_1 = x_3\\}$",
    )
    ax2.plot(
        s_tot_vals,
        min_x2_sum,
        color="#0072B2",
        lw=2.1,
        ls="-",
        zorder=3,
        label="Boundary of $\\mathrm{Ab}(p \\boxplus q \\boxplus r) + \\mathrm{Ab}(r)$",
    )

    # Certified lower-bound hyperplane: S + 4 x_2 = 143/5 = 28.60  =>  x_2 = (28.60 - S)/4
    S_line = np.linspace(12.2, 22.0, 200)
    x2_sos = (28.6 - S_line) / 4.0
    x2_wit = (28.5 - S_line) / 4.0

    ax2.plot(
        S_line,
        x2_sos,
        color="#009E73",
        lw=1.8,
        ls="--",
        zorder=4,
        label="certified lower bound $x_1 + 4x_2 + x_3 = 143/5 = 28.6$",
    )
    ax2.plot(
        S_line,
        x2_wit,
        color="#D55E00",
        lw=1.6,
        ls=":",
        zorder=4,
        label="Witness hyperplane $x_1 + 4x_2 + x_3 = 57/2 = 28.5$",
    )

    # Rational witness a + b: a = (8/3, 19/12, 21/4), b = (21/4, 19/12, 8/3)
    # a + b = (95/12, 19/6, 95/12) -> S = x_1 + x_3 = 95/6 = 15.8333..., x_2 = 19/6 = 3.1666...
    S_ab = 95.0 / 6.0
    x2_ab = 19.0 / 6.0
    ax2.scatter(
        [S_ab],
        [x2_ab],
        color="#D55E00",
        marker="D",
        s=54,
        edgecolor="black",
        linewidth=0.7,
        zorder=6,
        label="Witness $a + b = (95/12,\\; 19/6,\\; 95/12)$",
    )

    ax2.annotate(
        "$a + b \\notin \\mathrm{Ab}(p \\boxplus q \\boxplus r) + \\mathrm{Ab}(r)$\n(certified gap $143/5 - 57/2 = 1/10$)",
        xy=(S_ab, x2_ab),
        xytext=(12.55, 2.18),
        fontsize=8.3,
        arrowprops={"arrowstyle": "->", "color": "#D55E00", "lw": 1.1},
        bbox={"boxstyle": "round,pad=0.25", "fc": "white", "ec": "#D55E00", "alpha": 0.95},
        zorder=7,
    )

    ax2.set_xlim(12.2, 21.6)
    ax2.set_ylim(1.85, 4.45)
    ax2.set_xlabel("Symmetric coordinate sum $x_1 + x_3$ (slice $x_1 = x_3$)")
    ax2.set_ylabel("Middle coordinate $x_2$")
    ax2.set_title("(b) Theorem 2: Hahn–Banach separation at $n = 3$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")
    ax2.grid(True, linestyle=":", linewidth=0.5, alpha=0.55)

    pdf_path = os.path.join(out_dir, "figure1_thresholds.pdf")
    fig.savefig(pdf_path, format="pdf")
    plt.close(fig)
    print(f"Wrote {pdf_path}")


if __name__ == "__main__":
    main()
