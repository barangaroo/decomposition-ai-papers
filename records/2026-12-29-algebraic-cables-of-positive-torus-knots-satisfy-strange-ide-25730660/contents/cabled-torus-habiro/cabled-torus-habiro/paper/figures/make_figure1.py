#!/usr/bin/env python3
"""Generate vector Figure 1 (figures/figure1_cabled_habiro.pdf) illustrating
Theorem 1 (all-roots radial convergence of Theta_{2,3;2,13} to H_{C_{2,13}(T(2,3))}),
Lemma 3 & Theorem 2 (2D trinomial moment dominance across Regimes I-III), and
Proposition 1(b) (positive r and the negative example r = -5 at Seifert genus g_top).
Panel (a) is a floating-point numerical illustration; panels (b) and (c) plot exact rationals.
"""

import cmath
import math
import os
import shutil
import sys
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import matplotlib  # requires matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# verify/ of the archive: paper/figures/ -> paper/ -> archive root -> verify/
CAMP_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "verify")
sys.path.insert(0, CAMP_DIR)
import micro_test as mt  # noqa: E402


def eval_theta_23_213(zeta_c, eps_val, max_q_exp=180000):
    """Evaluate Theta_{2, 3; 2, 13}(zeta_c * exp(-eps_val)) directly from the 2D lattice sum."""
    s, t, p, r = 2, 3, 2, 13
    A = 6
    alpha_t = Fraction(23, 24) + Fraction(39, 8)  # 140/24 = 35/6
    total = 0j
    max_m = int(math.sqrt(max_q_exp * 8)) + 3
    for sigma in (1, -1):
        for eps_s in (1, -1):
            se = sigma * eps_s
            for m in range(max_m):
                u = 2 * p * m + p + sigma
                c1_u2 = Fraction(1, 8) * (u * u)
                if alpha_t + c1_u2 > max_q_exp:
                    break
                for tau in (1, -1):
                    wt = -0.5 * eps_s * tau
                    n = 0
                    while True:
                        v = (2 * A * n + A - s + tau * t) if se == 1 else (2 * A * n + A + s + tau * t)
                        q_exp_f = alpha_t + c1_u2 + Fraction((v + A * u) ** 2, 24)
                        q_exp = int(q_exp_f)
                        if q_exp > max_q_exp:
                            break
                        lin = r * u + p * v
                        total += wt * lin * (zeta_c ** q_exp) * math.exp(-eps_val * q_exp)
                        n += 1
    return total


def cyclo_to_complex(vec, M, b=1):
    z = cmath.exp(2j * math.pi * b / M)
    return sum(float(c) * (z ** k) for k, c in enumerate(vec))


def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_pdf = os.path.join(out_dir, "figure1_cabled_habiro.pdf")

    plt.rcParams.update({
        "font.size": 9.0,
        "axes.labelsize": 9.5,
        "axes.titlesize": 9.8,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(14.4, 4.3))

    # ------------------------------------------------------------------
    # Panel (a): All-roots radial asymptotic convergence for C_{2,13}(T(2,3))
    # ------------------------------------------------------------------
    eps_grid = [0.0020, 0.0014, 0.0010, 0.0007, 0.0005, 0.00035]
    root_configs = [
        (2, 1, r"$\zeta_2 = -1$ ($J=1$, $O(\varepsilon^2)$)", "#0072B2", "o", "-", 1),
        (3, 1, r"$\zeta_3 = e^{2\pi i/3}$ ($J=1$, $O(\varepsilon^2)$)", "#D55E00", "s", "--", 1),
        (4, 1, r"$\zeta_4 = i$ ($J=1$, $O(\varepsilon^2)$)", "#009E73", "^", "-.", 1),
        (3, 1, r"$\zeta_3 = e^{2\pi i/3}$ ($J=2$, $O(\varepsilon^3)$)", "#CC79A7", "D", ":", 2),
    ]
    for M, b, lbl, col, mk, ls, J_ord in root_configs:
        hc0, hc1, hc2 = mt.habiro_at_root_from_JN(2, 3, 2, 13, M, b)
        c0 = cyclo_to_complex(hc0, M, b)
        c1 = cyclo_to_complex(hc1, M, b)
        c2 = cyclo_to_complex(hc2, M, b)
        z_root = cmath.exp(2j * math.pi * b / M)
        xs, ys = [], []
        for ep in eps_grid:
            th_val = eval_theta_23_213(z_root, ep, max_q_exp=180000)
            approx = c0 + c1 * ep + (c2 * (ep ** 2) if J_ord >= 2 else 0j)
            err = abs(th_val - approx)
            xs.append(math.log10(ep))
            ys.append(math.log10(max(err, 1e-16)))
        ax1.plot(xs, ys, color=col, marker=mk, linestyle=ls, linewidth=1.6, markersize=5.0, label=lbl)

    ax1.set_xlabel(r"$\log_{10}(\varepsilon)$ as $q = \zeta_M e^{-\varepsilon} \to \zeta_M$")
    ax1.set_ylabel(r"$\log_{10}\left|\Theta_{2,3;2,13}(\zeta_M e^{-\varepsilon}) - \sum_{k=0}^J c_k \varepsilon^k\right|$")
    ax1.set_title(r"(a) Numerical illustration for $C_{2,13}(T(2,3))$ (floating point)")
    ax1.grid(True, alpha=0.28, linestyle="--")
    ax1.legend(loc="lower right", frameon=True)

    # ------------------------------------------------------------------
    # Panel (b): 2D trinomial moment ratios D_j / (D_{j-1} * j(j+1)/2)
    # ------------------------------------------------------------------
    j_vals = list(range(2, 11))
    knot_curves = [
        (2, 3, 2, 13, r"$C_{2,13}(T(2,3))$ (Reg. I, alg.)", "#0072B2", "o", "-"),
        (2, 3, 2, 5,  r"$C_{2,5}(T(2,3))$ (Reg. I, non-alg.)", "#56B4E9", "v", "--"),
        (2, 3, 3, 2,  r"$C_{3,2}(T(2,3))$ (Reg. II)", "#009E73", "s", "-."),
        (2, 3, 2, 1,  r"$C_{2,1}(T(2,3))$ (Reg. II)", "#E69F00", "^", ":"),
        (2, 3, 2, 3,  r"$C_{2,3}(T(2,3))$ (Reg. III)", "#D55E00", "D", "-"),
    ]
    for s, t, p, r, lbl, col, mk, ls in knot_curves:
        _, _, _, _, d_list = mt.cabled_moments(s, t, p, r, 10)
        ratios = [
            float(d_list[j] / (d_list[j - 1] * Fraction(j * (j + 1), 2)))
            for j in j_vals
        ]
        ax2.plot(j_vals, ratios, color=col, marker=mk, linestyle=ls, linewidth=1.6, markersize=5.0, label=lbl)

    floor_val = 10.0 / (math.pi ** 2)
    ax2.axhline(floor_val, color="#222222", linestyle="--", linewidth=1.3, label=r"Certified floor $10/\pi^2 \approx 1.0132$")
    ax2.axhline(1.0, color="#888888", linestyle=":", linewidth=1.1, label=r"Criterion threshold $1 \geq 2 S_j / (j(j+1))$")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Moment order $j$")
    ax2.set_ylabel(r"Normalized ratio $\frac{D_j / D_{j-1}}{j(j+1)/2}$ (log scale)")
    ax2.set_title(r"(b) 2D trinomial moment dominance ($r \geq 1$)")
    ax2.set_xticks(j_vals)
    ax2.grid(True, alpha=0.28, linestyle="--")
    # legend below the axes so that it covers no data
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.16), ncol=2, frameon=True, fontsize=7.2)

    # ------------------------------------------------------------------
    # Panel (c): Positive vs negative winding under reciprocal substitution
    # ------------------------------------------------------------------
    degs = list(range(0, 9))
    sign_curves = [
        (2, 13, 8, r"$C_{2,13}(T(2,3))$ ($r=+13, g=8$)", "#0072B2", "o", "-"),
        (2, 5,  4, r"$C_{2,5}(T(2,3))$ ($r=+5, g=4$)", "#009E73", "s", "--"),
        (2, 1,  2, r"$C_{2,1}(T(2,3))$ ($r=+1, g=2$)", "#E69F00", "^", "-."),
        (2, -5, 4, r"$C_{2,-5}(T(2,3))$ ($r=-5, g_{\mathrm{top}}=4$)", "#D55E00", "X", "-"),
    ]

    def signed_log10(val_frac):
        v = int(val_frac)
        if v >= 0:
            return math.log10(1.0 + v)
        return -math.log10(1.0 + abs(v))

    for p, r, g_sh, lbl, col, mk, ls in sign_curves:
        _, alpha_t, _, _, d_list = mt.cabled_moments(2, 3, p, r, 8)
        _, c_inv, _ = mt.fishburn_from_moments(Fraction(g_sh) - alpha_t, d_list, 8)
        y_vals = [signed_log10(c_inv[d]) for d in degs]
        ax3.plot(degs, y_vals, color=col, marker=mk, linestyle=ls, linewidth=1.6, markersize=5.2, label=lbl)

    ax3.axhline(0.0, color="#222222", linestyle="-", linewidth=1.0)
    ax3.annotate(
        r"$[X^5] = -337$",
        xy=(5, signed_log10(Fraction(-337))),
        xytext=(3.2, -4.4),
        arrowprops={"arrowstyle": "->", "color": "#D55E00", "lw": 1.1},
        fontsize=8.2,
        color="#D55E00",
    )
    ax3.set_xlabel(r"Degree $n$ in $q^{-g_{\mathrm{top}}} H_K(1/(1+X))$")
    ax3.set_ylabel(r"$\mathrm{sgn}(a_n)\,\log_{10}(1 + |a_n|)$")
    ax3.set_title(r"(c) Positive $r$ and the negative example $r = -5$")
    ax3.set_xticks(degs)
    ax3.grid(True, alpha=0.28, linestyle="--")
    ax3.legend(loc="upper left", frameon=True)

    fig.tight_layout()
    fig.savefig(out_pdf, bbox_inches="tight")
    print(f"Wrote {out_pdf}")


if __name__ == "__main__":
    main()
