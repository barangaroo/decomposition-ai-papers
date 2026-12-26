"""Figure 1: upper bounds on log Y for coprime x^2 + D = Y (D > 0), as functions of log rad(D).

Usage: python make_figures.py [path/to/q4_optimization_data.json]
Reads the constants of Theorem 3 from q4_optimization_data.json (outward-rounded values, as printed
in the paper) and draws straight lines; the prior bounds are copied from the cited sources.
For the plot, D is taken squarefree and coprime to 6, so rad_odd(D) = rad_>3(D) = |D| = rad(D).
"""
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

data_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / "pkgsrc" / \
    "explicit-superelliptic-bounds-from-spectral-inequality" / "verify" / "q4_optimization_data.json"
T3 = json.loads(data_path.read_text(encoding="utf-8"))["theorem3_coprime_LN"]

lines = [
    ("This paper, $r_0 = 4$ (Thm. 3, square cover)", float(T3["Q4"]["4"]["const_Dpos_hi"]), float(T3["Q4"]["4"]["rad_odd_exp_hi"]), "-", "o"),
    ("This paper, $r_0 = 8$ (Thm. 3, hexagonal cover)", float(T3["H6"]["8"]["const_Dpos_hi"]), float(T3["H6"]["8"]["rad_odd_exp_hi"]), "--", "s"),
    ("This paper, $r_0 = 13$ (Thm. 3, hexagonal cover)", float(T3["H6"]["13"]["const_Dpos_hi"]), float(T3["H6"]["13"]["rad_odd_exp_hi"]), "-.", "^"),
    ("Goel, Thm. 1.4: $160 + 21.44\\log|D|$ (prime $p \\geq 13$, no coprimality)", 160.0, 21.44, ":", "D"),
    ("Pham, Cor. 4.1(ii): $6093 + 912\\log\\mathrm{rad}_{>3}(D)$ ($p \\geq 8$)", 6093.0, 912.0, (0, (5, 1, 1, 1)), "v"),
]

xs = [i * 0.5 for i in range(0, 41)]  # log rad(D) from 0 to 20
fig, ax = plt.subplots(figsize=(6.4, 4.8))
for label, c, e, ls, mk in lines:
    ys = [c + e * x for x in xs]
    ax.plot(xs, ys, linestyle=ls, color="black", linewidth=1.3, marker=mk, markevery=8, markersize=4.5, label=label)
ax.set_yscale("log")
ax.set_xlim(0, 20)
ax.set_xlabel("$\\log \\mathrm{rad}(D)$  ($D > 0$ squarefree, coprime to 6)", fontsize=9)
ax.set_ylabel("upper bound on $\\log Y$ (log scale)", fontsize=9)
ax.tick_params(labelsize=8)
ax.grid(True, which="both", linewidth=0.3, color="0.8")
ax.legend(fontsize=7.5, loc="upper center", bbox_to_anchor=(0.5, -0.16), ncol=1, frameon=False)
fig.tight_layout()
out = Path(__file__).resolve().parent / "fig1_lebesgue_nagell_bounds.pdf"
fig.savefig(out)
print(f"wrote {out.name}")
