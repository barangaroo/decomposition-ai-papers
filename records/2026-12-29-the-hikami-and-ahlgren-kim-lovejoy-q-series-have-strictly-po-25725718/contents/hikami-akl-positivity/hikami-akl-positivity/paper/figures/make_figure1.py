#!/usr/bin/env python3
"""Generate vector Figure 1 (figure1_euler_attenuation.pdf, written next to this script) from exact
rational Taylor moments of the Hikami and Ahlgren-Kim-Lovejoy q-series.
"""

import os
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import matplotlib  # requires matplotlib (tested with 3.11.2)

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction
import math


def cos_even_series(alpha, num_terms):
    return [
        Fraction((-1) ** j) * (alpha ** (2 * j)) / math.factorial(2 * j)
        for j in range(num_terms)
    ]


def sinc_even_series(alpha, num_terms):
    return [
        Fraction((-1) ** j) * (alpha ** (2 * j)) / math.factorial(2 * j + 1)
        for j in range(num_terms)
    ]


def series_div(num, den, num_terms):
    out = [Fraction(0)] * num_terms
    for i in range(num_terms):
        acc = num[i]
        for k in range(1, i + 1):
            acc -= den[k] * out[i - k]
        out[i] = acc / den[0]
    return out


def hikami_data(m, ell, num_terms=12):
    c_coeffs = series_div(
        sinc_even_series(Fraction(2 * (ell + 1)), num_terms),
        cos_even_series(Fraction(2 * m + 1), num_terms),
        num_terms,
    )
    a = (2 * m - 2 * ell - 1) ** 2
    b = 8 * (2 * m + 1)
    lam = Fraction(a, b)
    delta = lam - (a // b)
    D = [Fraction(math.factorial(2 * j + 1), b ** j) * c_coeffs[j] for j in range(num_terms)]
    return lam, delta, c_coeffs, D


def akl_data(k, num_terms=12):
    c_coeffs = series_div(
        cos_even_series(Fraction(1, 2), num_terms),
        cos_even_series(Fraction(2 * k + 1, 2), num_terms),
        num_terms,
    )
    b = 2 * k + 1
    lam = Fraction(k * k, b)
    delta = lam - ((k * k) // b)
    D = [Fraction(math.factorial(2 * j), b ** j) * c_coeffs[j] for j in range(num_terms)]
    return lam, delta, c_coeffs, D


def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_pdf = os.path.join(out_dir, "figure1_euler_attenuation.pdf")

    plt.rcParams.update({
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.3,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Panel (a): Exact 1/3 dichotomy and attenuated ratio floor across all 78 Hikami pairs 1 <= m <= 12
    pi_sq = math.pi ** 2
    rho_unatt, min_ratio_unatt = [], []
    rho_att, min_ratio_att = [], []

    for m in range(1, 13):
        M = 2 * m + 1
        for ell in range(m):
            L = ell + 1
            rho = L / M
            _, _, c_coeffs, _ = hikami_data(m, ell, 12)
            # Normalized pole-scaled ratios tilde_c_j / tilde_c_{j-1} = (c_j / c_{j-1}) * pi^2 / (4 * M^2)
            scaled_ratios = [
                float(c_coeffs[j] / c_coeffs[j - 1]) * pi_sq / (4.0 * M * M)
                for j in range(1, 12)
            ]
            min_r = min(scaled_ratios)
            if 3 * L <= M:
                rho_unatt.append(rho)
                min_ratio_unatt.append(min_r)
            else:
                rho_att.append(rho)
                min_ratio_att.append(min_r)

    rho_grid = [i / 400.0 for i in range(1, 200)]
    alpha_curve = [1.0 - r * r for r in rho_grid]

    ax1.axvline(1.0 / 3.0, color="#555555", linestyle=":", linewidth=1.3, label=r"Dichotomy $\rho = 1/3$ (Prop. 1)")
    ax1.axhline(1.0, color="#222222", linestyle="--", linewidth=1.1, label="Unattenuated threshold $1$")
    ax1.plot(rho_grid, alpha_curve, color="#0072B2", linestyle="-", linewidth=1.8, label=r"Lemma 2(b) bound $1 - \rho^2$")
    ax1.axhline(0.75, color="#D55E00", linestyle="-.", linewidth=1.2, label=r"Universal floor $3/4$")

    assert len(rho_unatt) == 52 and len(rho_att) == 26
    ax1.scatter(
        rho_unatt, min_ratio_unatt,
        marker="o", s=28, facecolors="#009E73", edgecolors="#004D38", linewidths=0.7,
        zorder=4, label=f"$\\rho \\leq 1/3$ ($1 \\leq m \\leq 12$, {len(rho_unatt)} pairs)"
    )
    ax1.scatter(
        rho_att, min_ratio_att,
        marker="s", s=30, facecolors="#E69F00", edgecolors="#664400", linewidths=0.7,
        zorder=5, label=f"$1/3 < \\rho < 1/2$ ($2 \\leq m \\leq 12$, {len(rho_att)} pairs)"
    )

    # Annotate key pairs (2, 1) and (5, 3)
    _, _, c21, _ = hikami_data(2, 1, 12)
    r21 = min(float(c21[j] / c21[j - 1]) * pi_sq / 100.0 for j in range(1, 12))
    ax1.annotate(
        r"$X_2^{(1)}$ ($\beta_1 < 0$)",
        xy=(0.4, r21), xytext=(0.355, 0.90),
        fontsize=8.3,
        arrowprops={"arrowstyle": "->", "lw": 0.8, "color": "#333333"},
    )
    _, _, c53, _ = hikami_data(5, 3, 12)
    r53 = min(float(c53[j] / c53[j - 1]) * pi_sq / 484.0 for j in range(1, 12))
    ax1.annotate(
        r"$X_5^{(3)}$ ($\beta_1 > 0, \beta_2 < 0$)",
        xy=(4.0 / 11.0, r53), xytext=(0.135, 1.048),
        fontsize=8.3,
        arrowprops={"arrowstyle": "->", "lw": 0.8, "color": "#333333"},
    )

    ax1.set_xlim(0.0, 0.505)
    ax1.set_ylim(0.72, 1.11)
    ax1.set_xlabel(r"Root-spacing parameter $\rho_{m,\ell} = (\ell + 1)/(2m + 1)$ (dimensionless)")
    ax1.set_ylabel(r"$\min_{1 \leq j \leq 11}\, \tilde{c}_j / \tilde{c}_{j-1}$ (dimensionless)")
    ax1.set_title("(a) Hikami Euler-product phase diagram & attenuation")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower left", framealpha=0.93)

    # Panel (b): Exact moment-ratio surplus D_j / D_{j-1} - S_j across 1 <= j <= 7
    j_vals = list(range(1, 8))
    series_specs = [
        (r"$X_1^{(0)} = F$ (equality at $j=1$)", hikami_data(1, 0, 9), "o", "-", "#000000"),
        (r"$X_2^{(1)}$ ($\rho = 2/5 > 1/3$)", hikami_data(2, 1, 9), "s", "--", "#D55E00"),
        (r"$X_5^{(3)}$ ($\rho = 4/11 > 1/3$)", hikami_data(5, 3, 9), "^", "-.", "#0072B2"),
        (r"$\mathcal{G}_1$ (Ramanujan Entry 9.5.2)", akl_data(1, 9), "D", "-", "#009E73"),
        (r"$\mathcal{G}_3$ (surplus $+1$ at $j=1$)", akl_data(3, 9), "v", ":", "#CC79A7"),
    ]

    ax2.axhline(0.0, color="#444444", linestyle="--", linewidth=1.0)
    for label, (_, delta, _, D), marker, ls, col in series_specs:
        surpluses = [
            float(D[j] / D[j - 1] - (Fraction(j * (j + 1), 2) - j * delta))
            for j in j_vals
        ]
        ax2.plot(
            j_vals, surpluses,
            marker=marker, linestyle=ls, color=col, linewidth=1.5, markersize=5.5,
            label=label,
        )

    ax2.set_xticks(j_vals)
    ax2.set_xlabel(r"Moment index $j$ (integer order)")
    ax2.set_ylabel(r"Moment-ratio surplus $D_j / D_{j-1} - S_j$ (dimensionless)")
    ax2.set_title(r"(b) Moment-ratio surplus $D_j / D_{j-1} - S_j \geq 0$ (Lemma 3)")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", framealpha=0.93)

    fig.tight_layout()
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"FIGURE1_GENERATED: {os.path.basename(out_pdf)}")


if __name__ == "__main__":
    main()
