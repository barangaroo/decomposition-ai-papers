#!/usr/bin/env python3
"""Generate publication-quality Figure 1 for prime-p modular counting correlation bounds.

Panel A: Per-bit correlation envelope rho_m(theta) vs exhaustive exact maximum (n=4, d=2, p=3, m=9)
         across one full period [0, 2pi/3], showing the near-grid regime (exact symmetric optimality,
         including MOD_4 at theta=pi/2) and the away-grid regime (including the Parity point (exact quadratic maxima)
         at theta=pi/3 = pi mod 2pi/3, strictly below our cos(pi/9)/cos(pi/18) bound).
Panel B: Universal per-bit decay rate -ln(rho_m(theta)) * m^2 as a function of scaled angle m*delta/(2*pi)
         for p=2 (Hosseini-Viola, near-grid only), p=3 (one away-grid half-arch), and p=5 (one full arch plus
         a final half-arch), contrasted with the near-grid limit (m*delta)^2/8 and the uniform floor 3*pi^2/8.
"""

import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from math import cos, sin, pi, floor, log

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_PNG = os.path.join(HERE, "fig1_fp_correlation.png")
OUT_PDF = os.path.join(HERE, "fig1_fp_correlation.pdf")


def rho_m(p: int, m: int, theta: float) -> float:
    L = m // p
    per = 2.0 * pi / L
    delta = abs(theta - round(theta / per) * per)
    if delta <= 2.0 * pi / m + 1e-13:
        return cos(delta / 2.0)
    r = int(floor(m * delta / (2.0 * pi)))
    alpha = delta - 2.0 * pi * r / m
    return cos(pi / (2.0 * m) - alpha / 2.0) * cos(pi / m) / cos(pi / (2.0 * m))


def compute_exact_f3_d2_n4(thetas):
    n = 4
    N = 1 << n
    X = np.array([[(i >> b) & 1 for b in range(n)] for i in range(N)])
    wt = X.sum(axis=1)
    cols = [X[:, i] for i in range(n)] + [X[:, i] * X[:, j] for i in range(n) for j in range(i + 1, n)]
    M = np.stack(cols, axis=1)
    grid = np.indices((3,) * M.shape[1]).reshape(M.shape[1], -1)
    Pvals = (M @ grid) % 3
    W3 = np.exp(2j * pi / 3.0) ** Pvals
    # Symmetric only: coefficients on linear all equal, quadratic all equal
    sym_mask = (
        (grid[0] == grid[1]) & (grid[1] == grid[2]) & (grid[2] == grid[3])
        & (grid[4] == grid[5]) & (grid[5] == grid[6]) & (grid[6] == grid[7])
        & (grid[7] == grid[8]) & (grid[8] == grid[9])
    )
    W3_sym = W3[:, sym_mask]
    all_max, sym_max = [], []
    for th in thetas:
        phase = np.exp(1j * th * wt)
        all_max.append((float(np.max(np.abs(phase @ W3)) / N)) ** (1.0 / n))
        sym_max.append((float(np.max(np.abs(phase @ W3_sym)) / N)) ** (1.0 / n))
    return np.array(all_max), np.array(sym_max)


def main():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 11,
        "axes.titlesize": 11.5,
        "legend.fontsize": 8.6,
        "figure.dpi": 220,
    })

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(7.4, 6.8))

    # --- Panel A: p=3, d=2, m=9, n=4 across one full period [0, 2pi/3] ---
    th_dense = np.linspace(0.0, 2.0 * pi / 3.0, 241)
    th_sample = np.linspace(0.0, 2.0 * pi / 3.0, 37)
    exact_all, exact_sym = compute_exact_f3_d2_n4(th_sample)
    ub_dense = np.array([rho_m(3, 9, float(t)) for t in th_dense])
    sym_env = np.array([cos(min(t, 2.0 * pi / 3.0 - t) / 2.0) for t in th_dense])

    # Shade away-grid region (2pi/9, 4pi/9)
    ax1.axvspan(2.0 / 9.0, 4.0 / 9.0, color="#fdebd0", alpha=0.65, label="Away-grid regime ($\\delta > 2\\pi/m$)")
    ax1.plot(th_dense / pi, ub_dense, color="#1f4e79", lw=2.3, ls="-", label="Theorem 2 upper bound $\\rho_9(\\theta)$")
    ax1.plot(th_dense / pi, sym_env, color="#5d6d7e", lw=1.5, ls="--", label="Symmetric baseline $\\cos(\\delta/2)$")
    ax1.scatter(th_sample / pi, exact_all, s=24, marker="o", color="#c0392b", zorder=5, label="Exact $\\max_{\\deg P \\leq 2} |\\mathbb{E}[\\omega_3^P e^{i\\theta|x|}]|^{1/4}$ ($n=4$)")
    ax1.scatter(th_sample / pi, exact_sym, s=22, marker="x", color="#1e8449", zorder=4, label="Exact symmetric max ($n=4$)")

    # Annotate key points: MOD_4 (theta = pi/2) and Parity (theta = pi/3 = pi mod 2pi/3)
    ax1.annotate(
        "Parity ($\\theta=\\pi\\equiv\\pi/3$ mod $2\\pi/3$)\nExact per-bit $(3/4)^{1/4}=0.9306$\nBound $\\cos(\\frac{\\pi}{9})/\\cos(\\frac{\\pi}{18})=0.9542$",
        xy=(1.0 / 3.0, 0.75 ** 0.25),
        xytext=(0.355, 0.865),
        fontsize=8.6,
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#c0392b", alpha=0.92),
    )
    ax1.annotate(
        "$\\mathrm{MOD}_4$ ($\\theta=\\pi/2$)\nNear-grid exact $=\\cos(\\frac{\\pi}{12})=0.9659$",
        xy=(0.5, cos(pi / 12.0)),
        xytext=(0.24, 0.990),
        fontsize=8.6,
        arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#1f4e79", alpha=0.92),
    )

    ax1.set_xlim(0.0, 2.0 / 3.0)
    ax1.set_ylim(0.855, 1.018)
    ax1.set_xticks([0, 1 / 9, 2 / 9, 1 / 3, 4 / 9, 5 / 9, 2 / 3])
    ax1.set_xticklabels(["$0$", "$\\frac{\\pi}{9}$", "$\\frac{2\\pi}{9}$", "$\\frac{\\pi}{3}$", "$\\frac{4\\pi}{9}$", "$\\frac{5\\pi}{9}$", "$\\frac{2\\pi}{3}$"])
    ax1.set_xlabel("Phase angle $\\theta$ (one shift period $[0, 2\\pi/3]$)")
    ax1.set_ylabel("Per-bit correlation factor")
    ax1.set_title("A. Two-Regime Dichotomy for $\\mathbb{F}_3$ ($d=2, m=9$)")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower left", framealpha=0.94, fontsize=8.6)

    # --- Panel B: Rescaled decay exponent -m^2 * ln(rho_m(delta)) vs u = m*delta/(2*pi) ---
    for p, m, col, ls, mk in [
        (2, 16, "#1b2631", "-", "o"),
        (3, 27, "#c0392b", "-.", "^"),
        (5, 25, "#1f618d", "--", "s"),
    ]:
        u_vals = np.linspace(0.0, p / 2.0, 401)
        rates = np.array([-m * m * log(rho_m(p, m, float(u * 2.0 * pi / m))) for u in u_vals])
        ax2.plot(
            u_vals, rates, color=col, lw=2.0, ls=ls, marker=mk, markevery=50, ms=4.5,
            label=f"$p={p}, m={m}$ (Theorem 2)",
        )

    u_ref = np.linspace(0.0, 2.5, 300)
    ax2.plot(u_ref, 0.5 * (pi * u_ref) ** 2, color="#7f8c8d", lw=1.3, ls=":", label="Near-grid limit $\\frac{1}{2}(\\pi u)^2 = \\frac{1}{8}(m\\delta)^2$")
    ax2.axhline(3.0 * pi * pi / 8.0, color="#d35400", lw=1.6, ls=(0, (5, 2, 1, 2)), label="Uniform away-grid floor $3\\pi^2/8 \\approx 3.701$")
    ax2.axvline(1.0, color="#7f8c8d", lw=1.0, ls="-.")
    ax2.text(
        0.50, 4.55, "Near-grid\n($u \\leq 1$)",
        ha="center", va="center", fontsize=8.6, color="#34495e",
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85),
    )
    ax2.text(
        1.88, 7.1, "Away-grid arches ($1 < u \\leq p/2$, $p \\geq 3$)\nInteger $u$: $\\delta = 2\\pi r/m$, $\\gcd(r,p)=1$",
        ha="center", va="center", fontsize=8.6, color="#6c3483",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.88),
    )

    ax2.set_xlim(0.0, 2.5)
    ax2.set_ylim(0.0, 9.2)
    ax2.set_xlabel("Rescaled distance $u = m\\delta / (2\\pi) \\in [0, p/2]$")
    ax2.set_ylabel("Rescaled decay rate $-m^2 \\ln \\rho_m(\\delta)$")
    ax2.set_title("B. Universal Per-Bit Decay Rate Across Primes $p=2,3,5$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", framealpha=0.94, fontsize=8.6)

    fig.tight_layout()
    fig.savefig(OUT_PNG, dpi=220)
    fig.savefig(OUT_PDF)
    print(f"Saved {OUT_PNG} and {OUT_PDF}")


if __name__ == "__main__":
    main()
