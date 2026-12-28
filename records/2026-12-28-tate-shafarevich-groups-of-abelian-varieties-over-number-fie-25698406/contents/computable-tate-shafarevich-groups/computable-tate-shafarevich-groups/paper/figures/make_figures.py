"""Draw the two figures of the paper as vector PDFs (matplotlib). Not needed for verification."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyBboxPatch

plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})


def box(ax, x, y, w, h, text, shaded=False):
    ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h, boxstyle="round,pad=0.02",
                                fc="0.85" if shaded else "white", ec="black", lw=0.8))
    ax.text(x, y, text, ha="center", va="center", fontsize=8)


def arrow(ax, a, b, style="-"):
    ax.annotate("", xy=b, xytext=a, arrowprops=dict(arrowstyle="->", lw=0.8, ls=style))


def proof_map():
    fig, ax = plt.subplots(figsize=(7.2, 4.6))
    ax.set_xlim(0, 12.6); ax.set_ylim(0, 7.2); ax.axis("off")
    W, H = 3.9, 0.95
    box(ax, 2.0, 6.5, W, H, "Input: K, equations for A\n(Theorem 1)")
    box(ax, 6.3, 6.5, W, H, "Fixed data, exceptional set,\nmajorants (App. A.1, D.1)", True)
    box(ax, 10.6, 6.5, 3.4, H, "Finiteness of Ш\n([OF], main theorem)", True)
    box(ax, 2.0, 4.95, W, H, "Simple principally polarized\nfactors X_i over F (Sec. 3.2)")
    box(ax, 6.3, 4.95, W, H, "Class of prime order M:\nsplit p, P = log p (App. A)", True)
    box(ax, 4.15, 3.35, W, H, "Upper bound |Δ| ≤ P^(-4)\n(App. B; constants App. C)", True)
    box(ax, 8.45, 3.35, W, H, "Lower bound |Δ| > 1/(cP)\non the same Δ (App. D)", True)
    box(ax, 6.3, 1.8, W, H, "Contradiction for P^3 > c:\nbound B_i (Sec. 3.3, App. E)")
    box(ax, 2.0, 1.8, W, H, "B(A/K) = max([F:K]d, B_i)\n(Sec. 3.2)")
    box(ax, 2.0, 0.45, W, 0.8, "Selmer towers for ℓ ≤ B(A/K):\ninvariant factors (Sec. 3.4)")
    arrow(ax, (2.0, 6.0), (2.0, 5.45))
    arrow(ax, (3.8, 4.95), (4.5, 4.95))
    arrow(ax, (6.3, 6.0), (6.3, 5.45))
    arrow(ax, (5.8, 4.45), (4.6, 3.85))
    arrow(ax, (6.8, 4.45), (8.0, 3.85))
    arrow(ax, (4.6, 2.85), (5.8, 2.3))
    arrow(ax, (8.0, 2.85), (6.8, 2.3))
    arrow(ax, (4.5, 1.8), (3.8, 1.8))
    arrow(ax, (2.0, 1.3), (2.0, 0.87))
    ax.plot([10.6, 10.6, 4.0], [6.0, 0.45, 0.45], "k--", lw=0.8)
    arrow(ax, (4.0, 0.45), (3.85, 0.45))
    ax.text(10.7, 3.0, "used in\nSec. 3.4", fontsize=7, va="center")
    fig.savefig("fig1_proof_map.pdf", bbox_inches="tight")


def squeeze():
    c = 10.0
    P = np.linspace(1.2, 4.0, 400)
    fig, ax = plt.subplots(figsize=(4.6, 2.9))
    ax.semilogy(P, P ** -4, "k-", label=r"upper bound $P^{-4}$ (App. B)")
    ax.semilogy(P, 1 / (c * P), "k--", label=r"lower bound $1/(cP)$ (App. D)")
    x = c ** (1 / 3)
    ax.axvline(x, color="0.5", lw=0.8, ls=":")
    ax.text(x + 0.05, 0.006, r"$P^3=c$", fontsize=8)
    ax.fill_between(P, 1 / (c * P), P ** -4, where=P < x, color="0.85")
    ax.set_xlabel(r"$P=\log p$ (schematic, $c=10$)")
    ax.set_ylabel(r"bound on $|\Delta|$ (log scale)")
    ax.legend(fontsize=8, frameon=False)
    fig.savefig("fig2_squeeze.pdf", bbox_inches="tight")


if __name__ == "__main__":
    proof_map()
    squeeze()
