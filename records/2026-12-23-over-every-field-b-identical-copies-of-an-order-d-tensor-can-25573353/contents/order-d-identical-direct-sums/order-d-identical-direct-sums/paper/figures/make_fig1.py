#!/usr/bin/env python3
"""Draw Figure 1: the upper bounds b^(-(d-2)/(d-1)) of Theorem 1 and the floor 1/b (exact formulas)."""

import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({"font.size": 8.7})

os.makedirs(os.path.dirname(os.path.abspath(__file__)), exist_ok=True)

ds = np.arange(3, 13)
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 3.4))

# Panel A: Normalized identical-copy ratio upper bound b^{-(d-2)/(d-1)} vs projection floor 1/b
colors = {2: "#1f5aa6", 3: "#c94c24", 4: "#2a7b4f"}
markers = {2: "o", 3: "s", 4: "^"}
for b in (2, 3, 4):
    ub = b ** (-(ds - 2.0) / (ds - 1.0))
    ax1.plot(ds, ub, color=colors[b], marker=markers[b], linewidth=1.4, markersize=4,
             label=f"$b={b}$: $b^{{-(d-2)/(d-1)}}$")
    ax1.axhline(1.0 / b, color=colors[b], linestyle="--", linewidth=1.1, alpha=0.65,
                label=("dashed: floors $1/b$" if b == 2 else None))

ax1.set_xlabel("Tensor order $d$", fontsize=8.7)
ax1.set_ylabel(r"Upper bound on $\inf_T\, R(T^{\oplus b}) / (b\,R(T))$", fontsize=8.7)
ax1.set_title("(a) Bound of Theorem 1 and floor $1/b$", fontsize=8.7)
ax1.set_xticks(ds)
ax1.set_ylim(0.2, 0.9)
ax1.grid(True, linestyle=":", alpha=0.5)
ax1.legend(fontsize=8.7, loc="upper right", ncol=1, framealpha=0.92)

# Panel B: Two-copy saving fraction 1 - 2^{-(d-2)/(d-1)} approaching maximum possible 1/2
save_frac = 1.0 - 2.0 ** (-(ds - 2.0) / (ds - 1.0))
ax2.bar(ds, save_frac, color="#2e6f9e", alpha=0.85, edgecolor="#163954", linewidth=0.9,
        label=r"$1 - 2^{-(d-2)/(d-1)}$ (up to $\varepsilon$)")
ax2.axhline(0.5, color="#b82929", linestyle="--", linewidth=1.5,
            label=r"Ceiling $1/2$")
ax2.axhline(1.0 - 2.0**(-0.5), color="#777777", linestyle=":", linewidth=1.2,
            label=r"Order 3: $1 - 1/\sqrt{2}$")
for d_val, sf in zip(ds[:4], save_frac[:4]):
    ax2.text(d_val, sf + 0.008, f"{sf:.2f}", ha="center", va="bottom", fontsize=8.7)
ax2.set_xlabel("Tensor order $d$", fontsize=8.7)
ax2.set_ylabel(r"Fractional saving $1 - R(T\oplus T)/(2R(T))$", fontsize=8.7)
ax2.set_title("(b) Two-copy saving from Theorem 1", fontsize=8.7)
ax2.set_xticks(ds)
ax2.set_ylim(0.0, 0.8)
ax2.grid(True, axis="y", linestyle=":", alpha=0.5)
ax2.legend(fontsize=8.7, loc="upper left", framealpha=0.92)

plt.tight_layout()
out_dir = os.path.dirname(os.path.abspath(__file__))
plt.savefig(os.path.join(out_dir, "fig1_order_d_ratios.pdf"))
print("wrote fig1_order_d_ratios.pdf")
