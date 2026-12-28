#!/usr/bin/env python3
"""Draw Figure 1 (computed quantitative regimes) and Figure 2 (schematic proof dependency map).

Figure 1 (fig1_attention_regimes.pdf) reads verify/exact_metrics.json (written by
verify/micro_test.py) and draws two computed panels; no plotted quantity is clipped
except the extremal lower bound of panel (b), whose max(0, .) is stated in its legend:
  (a) Part II constant-beta exponents of N = 2^d (Table 4): single-write monotone I/O
      h_2(p) + alpha_hyp(beta), Split-K 1 + eta(q) at the listed q, the signed-rank exponent
      1 - h_2(p) (Shannon coding, every fixed beta > 0), and the two nonnegative-rank exponents
      alpha_hyp(beta) (this paper) and the Wyner common-information exponent
      C_W(p) = 1 + h_2(p) - 2 h_2((1 - sqrt(tanh beta))/2), which exceeds alpha_hyp in every row.
  (b) Part IV polynomial degrees (Table 6) at relative error eps = 1e-4 on [-R, R]:
      exact Taylor p_Tay, Chebyshev-Bessel p_Cheb, and the extremal lower bound
      max(0, ceil(c_low R - 3)) with c_low >= 0.58258285 (value at theta = 1.268).

Figure 2 (fig2_proof_map.pdf) draws a schematic dependency map of the 21 numbered
statements across Parts I-IV, distinguishing statements with complete proofs in the
paper, statements that assume Hypothesis (A_{9/4}), and statements that assume other
upstream results.

Usage: python3 make_figures.py [path/to/exact_metrics.json]
Writes fig1_attention_regimes.pdf and fig2_proof_map.pdf next to this script.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("REFUSED: make_figures.py requires assertions (do not run with -O).")

import matplotlib

matplotlib.use("Agg")
import matplotlib.patches as mpatches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent.parent / "verify" / "exact_metrics.json"


def make_fig1(data: dict, out_path: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.45))

    # Panel (a): Part II constant-beta exponents (Table 4); every curve is plotted unclipped
    rows_b = data["part2_conic_rank_monotone_io"]["table_beta"]
    betas = [float(r["beta"]) for r in rows_b]
    sw = [float(r["single_write_exp"]) for r in rows_b]
    sk = [1.0 + float(r["splitk_eta"]) for r in rows_b]
    sgn = [float(r["signed_exp_shannon"]) for r in rows_b]
    ah = [float(r["alpha_hyp"]) for r in rows_b]
    cw = [float(r["wyner_CW"]) for r in rows_b]
    assert all(c > a for c, a in zip(cw, ah))

    ax1.axhline(1.0, color="0.72", lw=0.9, ls=":", zorder=1)
    ax1.plot(betas, sw, "o-", color="0.05", lw=1.6, ms=4.6, label=r"Single-write $h_2(p)+\alpha_{\mathrm{hyp}}$ (numerator; bound $/M$)")
    ax1.plot(betas, sk, "s--", color="0.30", lw=1.4, ms=4.2, label=r"Split-K $1+\eta(q)$ (numerator; bound $/M^{(1-1/q)/(2-1/q)}$)")
    ax1.plot(betas, cw, "D-", color="0.45", lw=1.3, ms=4.0, label=r"Wyner $C_W(p)$ (nonneg. rank)")
    ax1.plot(betas, sgn, "^-.", color="0.55", lw=1.4, ms=4.8, label=r"Signed rank $1-h_2(p)$ (Shannon coding)")
    ax1.plot(betas, ah, "v:", color="0.62", lw=1.5, ms=4.8, label=r"$\alpha_{\mathrm{hyp}}(\beta)$ (nonneg. rank)")
    ax1.set_xlabel(r"Inverse temperature $\beta$", fontsize=8.5)
    ax1.set_ylabel(r"Exponent of $N = 2^d$", fontsize=8.5)
    ax1.set_xlim(0.14, 1.58)
    ax1.set_ylim(-0.02, 2.05)
    ax1.tick_params(labelsize=8)
    ax1.grid(True, color="0.88", lw=0.5)
    ax1.legend(fontsize=6.0, loc="upper left", ncol=1, handlelength=2.2,
               frameon=True, framealpha=0.96)
    ax1.set_title("(a) Computed: Part II constant-$\\beta$ exponents", fontsize=8.8)

    # Panel (b): Part IV exact polynomial degrees at eps = 1e-4 (Table 6)
    rows_d = data["part4_streaming_kv"]["deg_table_eps1e_4"]
    Rs = [int(r["R"]) for r in rows_d]
    p_tay = [int(r["p_tay_exact"]) for r in rows_d]
    p_cheb = [int(r["p_cheb"]) for r in rows_d]
    p_low = [int(r["extremal_lb"]) for r in rows_d]
    c_low = float(data["part4_streaming_kv"]["c_low_theta1268_floor8"])
    assert p_low == [max(0, math.ceil(c_low * R - 3)) for R in Rs]

    ax2.plot(Rs, p_tay, "o-", color="0.05", lw=1.6, ms=5, label=r"Taylor $p_{\mathrm{Tay}}$ ($c_{\mathrm{Tay}}\approx 3.591$)")
    ax2.plot(Rs, p_cheb, "s--", color="0.35", lw=1.6, ms=4.8, label=r"Chebyshev–Bessel $p_{\mathrm{Cheb}}$ ($2.233$)")
    ax2.plot(Rs, p_low, "^:", color="0.55", lw=1.5, ms=5.2, label=r"Extremal LB $\max(0,\lceil cR-3\rceil)$, $c=c(1.268)$")
    ax2.annotate(
        r"$1.608\times$ slope ratio" + "\n" + r"($93$ vs $147$ at $R=40$)",
        xy=(40, 93),
        xytext=(17.5, 42),
        fontsize=7.8,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.75", lw=0.6),
        arrowprops=dict(arrowstyle="->", lw=0.85, color="0.25"),
    )
    ax2.set_xlabel(r"Logit-range parameter $R = r^2$", fontsize=8.5)
    ax2.set_ylabel(r"Polynomial degree $p$ ($\varepsilon = 10^{-4}$)", fontsize=8.5)
    ax2.set_xlim(-1, 43)
    ax2.set_ylim(-6, 232)
    ax2.tick_params(labelsize=8)
    ax2.grid(True, color="0.88", lw=0.5)
    ax2.legend(fontsize=6.6, loc="upper left", frameon=True, framealpha=0.96, handlelength=2.0)
    ax2.set_title(r"(b) Computed: Part IV polynomial degrees", fontsize=8.8)

    fig.tight_layout(w_pad=1.6)
    fig.savefig(
        out_path,
        metadata={"CreationDate": None, "ModDate": None, "Creator": None, "Producer": None},
    )
    plt.close(fig)


def _draw_box(ax, x, y, w, h, text, style="self", fs=7.3):
    cfg = {
        "self": dict(fc="#ffffff", ec="#111111", lw=1.1, ls="-"),
        "atlas": dict(fc="#e0e0e0", ec="#111111", lw=1.4, ls="--"),
        "upstream": dict(fc="#f4f4f4", ec="#333333", lw=1.1, ls="-."),
    }[style]
    box = mpatches.FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle="round,pad=0.006,rounding_size=0.012",
        facecolor=cfg["fc"],
        edgecolor=cfg["ec"],
        linewidth=cfg["lw"],
        linestyle=cfg["ls"],
        zorder=3,
    )
    ax.add_patch(box)
    ax.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=fs, color="#111111", zorder=4)


def _arrow(ax, x1, y1, x2, y2, ls="-", rad=0.0):
    props = dict(arrowstyle="-|>", lw=0.85, ls=ls, color="#333333", shrinkA=2, shrinkB=2)
    if rad != 0.0:
        props["connectionstyle"] = f"arc3,rad={rad}"
    ax.annotate("", xy=(x2, y2), xytext=(x1, y1), arrowprops=props, zorder=5)


def make_fig2(out_path: Path) -> None:
    fig, ax = plt.subplots(figsize=(7.2, 4.75))
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    # Four horizontal lanes with generous vertical space for headers + arcs
    lane_specs = [
        (0.73, 0.215, "Part I: Exact Softmax & 2-Simplicial Attention I/O"),
        (0.495, 0.21, "Part II: Conic-Rank Barriers & Monotone Attention I/O"),
        (0.26, 0.21, "Part III: SETH-Free Approximate & Quantized Attention"),
        (0.025, 0.21, "Part IV: Streaming KV-Cache Memory & Polynomial-Moment Sketches"),
    ]
    for y0, h, title in lane_specs:
        rect = mpatches.Rectangle((0.005, y0), 0.99, h, fc="none", ec="#bbbbbb", lw=0.75, ls=":", zorder=1)
        ax.add_patch(rect)
        ax.text(0.018, y0 + h - 0.014, title, fontsize=7.9, fontweight="bold", va="top", color="#222222", zorder=2)

    # Part I boxes (lane 0.73..0.945, title around 0.92)
    _draw_box(ax, 0.02, 0.755, 0.145, 0.125, "Lem. I.1\n$C^2$ jet closure", "self")
    _draw_box(ax, 0.195, 0.755, 0.155, 0.125, "Lem. I.2\nAcyclic segs.", "self")
    _draw_box(ax, 0.38, 0.825, 0.155, 0.068, "Lem. I.3(2)\nTripod border", "atlas", fs=7.0)
    _draw_box(ax, 0.38, 0.742, 0.155, 0.062, "Lem. I.3(1)\nBaire limit", "self", fs=7.0)
    _draw_box(ax, 0.57, 0.825, 0.20, 0.068, "Thm. I.1(1)-(3), Prop. I.4\n$M^{-1/8}$ I/O", "atlas", fs=6.6)
    _draw_box(ax, 0.57, 0.742, 0.20, 0.062, "Prop. I.3\nJet barriers", "self", fs=6.6)
    _draw_box(ax, 0.805, 0.825, 0.175, 0.068, "Thm. I.2\n2-simplicial I/O", "self", fs=6.6)
    _draw_box(ax, 0.805, 0.742, 0.175, 0.062, "Thm. I.1(4)\nstd. backward $dV$ I/O", "self", fs=6.6)
    _arrow(ax, 0.171, 0.818, 0.189, 0.818)
    # Lem. I.2 (acyclic segmentation) is used by Thm. I.1(1)-(3) and Prop. I.4, not by Lem. I.3(2)
    # routed through the gap between the two Lem. I.3 boxes (padded edges at y = 0.810 and 0.819), so it crosses neither;
    # it turns up at x = 0.548, left of the point where the Lem. I.3(1) arrow below crosses y = 0.8145, so the two never meet
    ax.plot([0.357, 0.548], [0.8145, 0.8145], color="#333333", lw=0.85, solid_capstyle="butt", zorder=5)
    ax.annotate("", xy=(0.567, 0.853), xytext=(0.548, 0.8145), zorder=5,
                arrowprops=dict(arrowstyle="-|>", lw=0.85, color="#333333", shrinkA=0, shrinkB=2))
    _arrow(ax, 0.541, 0.862, 0.564, 0.876)
    # Lem. I.3(1) (Baire limit) is used in Step 2 of Theorem I.1
    _arrow(ax, 0.541, 0.790, 0.566, 0.830)
    # Thm. I.1(4) applies Step 3 of the proof of Thm. I.2
    _arrow(ax, 0.8925, 0.823, 0.8925, 0.806)
    # (Prop. I.3 uses no other numbered statement; no arrow)

    # Part II boxes (lane 0.495..0.705, title around 0.68)
    _draw_box(ax, 0.02, 0.515, 0.155, 0.115, "Lem. II.0\nDiag. invar.", "self")
    _draw_box(ax, 0.205, 0.515, 0.185, 0.115, "Thm. II.1\nReLU / Diff / Quad", "upstream")
    _draw_box(ax, 0.42, 0.515, 0.175, 0.115, "Thm. II.2\nSoftmax sep.", "self")
    _draw_box(ax, 0.625, 0.515, 0.155, 0.115, "Lem. II.3\nRank–mass", "self")
    _draw_box(ax, 0.81, 0.587, 0.17, 0.043, "Thm. II.4D", "upstream", fs=6.8)
    _draw_box(ax, 0.81, 0.515, 0.17, 0.065, "Thm. II.4A-C\nMonotone I/O", "self", fs=6.8)
    _arrow(ax, 0.181, 0.572, 0.199, 0.572)
    # Thm. II.4A-C uses Thm. II.2A (rank input) and Lem. II.3 (phase decomposition); Lem. II.3 does not use Thm. II.2
    _arrow(ax, 0.786, 0.548, 0.804, 0.548)
    _arrow(ax, 0.5075, 0.515, 0.86, 0.515, rad=0.09)
    # Clean arc from Thm II.1 to Thm II.4D staying strictly below title
    _arrow(ax, 0.30, 0.636, 0.895, 0.636, ls="--", rad=-0.065)

    # Part III boxes (lane 0.26..0.47, title around 0.445); Theorem III.5 is withdrawn
    _draw_box(ax, 0.02, 0.28, 0.165, 0.115, "Thm. III.1\nCode+$\\Omega(N^2/S)$", "self", fs=6.9)
    _draw_box(ax, 0.215, 0.28, 0.165, 0.115, "Thm. III.2\nCircuits/DAM", "upstream", fs=6.9)
    _draw_box(ax, 0.41, 0.28, 0.165, 0.115, "Lem. III.3\n$\\ell_1$ rigidity", "upstream", fs=6.9)
    _draw_box(ax, 0.605, 0.33, 0.165, 0.065, "Thm. III.4A\nForster / MHA", "self", fs=6.6)
    _draw_box(ax, 0.605, 0.28, 0.165, 0.045, "Thm. III.4B-C", "upstream", fs=6.6)
    _draw_box(ax, 0.80, 0.28, 0.18, 0.115, "Thm. III.6\nTwo-error rank", "upstream", fs=6.9)
    _arrow(ax, 0.191, 0.337, 0.209, 0.337)
    _arrow(ax, 0.581, 0.310, 0.599, 0.304)
    # Clean arc from Thm III.1 to Thm III.6 staying strictly below title
    _arrow(ax, 0.105, 0.401, 0.89, 0.401, ls="--", rad=-0.045)

    # Part IV boxes (lane 0.025..0.235, title around 0.21)
    _draw_box(ax, 0.02, 0.05, 0.215, 0.115, "Thm. IV.1: prefix queries,\nbit wall at $T=16d$ when\n$\\log(1/(d^4\\varepsilon))$ is large", "upstream", fs=6.6)
    _draw_box(ax, 0.265, 0.05, 0.215, 0.115, "Thm. IV.2\nHigh-$d$ INDEX LB", "self")
    _draw_box(ax, 0.51, 0.05, 0.215, 0.115, "Thm. IV.3\n$n=1$ for-all KDE LB", "self")
    _draw_box(ax, 0.755, 0.05, 0.225, 0.115, "Thm. IV.4\nCheb.–Bessel sketches", "self")

    # Legend centered cleanly inside width
    h_self = mpatches.Patch(fc="#ffffff", ec="#111111", lw=1.1, ls="-", label="Complete proof in this paper")
    h_atlas = mpatches.Patch(fc="#e0e0e0", ec="#111111", lw=1.4, ls="--", label="Assumes Hypothesis (A$_{9/4}$)")
    h_up = mpatches.Patch(fc="#f4f4f4", ec="#333333", lw=1.1, ls="-.", label="Assumes other unrefereed upstream results")
    ax.legend(
        handles=[h_self, h_atlas, h_up],
        loc="upper center",
        bbox_to_anchor=(0.5, 1.005),
        ncol=3,
        fontsize=7.0,
        columnspacing=1.0,
        handletextpad=0.5,
        frameon=False,
    )

    fig.subplots_adjust(left=0.01, right=0.99, top=0.955, bottom=0.01)
    fig.savefig(
        out_path,
        metadata={"CreationDate": None, "ModDate": None, "Creator": None, "Producer": None},
    )
    plt.close(fig)


def main() -> None:
    src = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    data = json.loads(src.read_text(encoding="utf-8"))
    make_fig1(data, HERE / "fig1_attention_regimes.pdf")
    make_fig2(HERE / "fig2_proof_map.pdf")
    print("wrote fig1_attention_regimes.pdf and fig2_proof_map.pdf")


if __name__ == "__main__":
    main()
