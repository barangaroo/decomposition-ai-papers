"""Figure 2: the three upper bounds for p_c divided by q*log2(h), as functions of log2(h).
Curves are the formulas (1), (17) and Theorem 2; (1) is drawn at h = 2^k for whole k and between them with its floor."""
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from math import sqrt, floor
xs = [1 + i / 200 for i in range(200 * 99)]
plt.rcParams.update({"font.size": 10})
fig, ax = plt.subplots(figsize=(6.2, 2.9))
ax.plot(xs, [60 * floor(x) / x for x in xs], color="#777777", lw=1.0, label="(1): $60\\,\\lfloor\\log_2 h\\rfloor$")
ax.plot(xs, [(57.6 * x + 8 * sqrt(7.75 * x + 5.7) + 8.48) / x for x in xs], "--", color="#c0504d", lw=1.5, label="(17), leading coefficient 57.6")
ax.plot(xs, [(49 * x + sqrt(363.3 * x + 87) + 11.72) / x for x in xs], "-", color="#1c4f8f", lw=1.8, label="Theorem 2, leading coefficient 49")
ax.axhline(49, color="#1c4f8f", ls=":", lw=0.9)
ax.set_xscale("log"); ax.set_xticks([1, 2, 5, 10, 20, 50, 100]); ax.set_xticklabels(["1", "2", "5", "10", "20", "50", "100"])
ax.set_ylim(28, 100); ax.set_xlim(1, 100)
ax.set_xlabel("$\\log_2 h$"); ax.set_ylabel("bound divided by $q\\log_2 h$")
ax.legend(fontsize=8, frameon=False); ax.grid(True, alpha=0.3)
fig.tight_layout(); fig.savefig("fig2.pdf")
