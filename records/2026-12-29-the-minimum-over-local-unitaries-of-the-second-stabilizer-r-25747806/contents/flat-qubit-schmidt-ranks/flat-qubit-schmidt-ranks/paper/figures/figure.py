"""Draw Figure 1: the minimum stabilizer entropy -log2(f(R)/R^4) for flat Schmidt rank R.

f and g are computed exactly from recursion (1) with Python integers.
Requires matplotlib; fonts are embedded as TrueType. Writes minimum.pdf next to this file.
"""
import math
import os
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Figure generation requires assertions. Run without -O.")

os.environ.setdefault("SOURCE_DATE_EPOCH", "1798502400")
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt


def fg(R):
    """Return (f(R), g(R)) from (1): f(a+b)=a^4+14a g(b)+f(b), g(a+b)=a^3+6ab^2+g(b)."""
    if R == 0:
        return 0, 0
    a = 1 << (R.bit_length() - 1)
    b = R - a
    if b == 0:
        return a**4, a**3
    fb, gb = fg(b)
    return a**4 + 14*a*gb + fb, a**3 + 6*a*b*b + gb


assert fg(3) == (45, 21)  # f(3)=16+28+1, g(3)=8+12+1
assert all(fg(1 << k) == (1 << 4*k, 1 << 3*k) for k in range(8))
RMAX = 128
ranks = list(range(1, RMAX + 1))
vals = [-math.log2(fg(R)[0] / R**4) for R in ranks]
assert all(abs(vals[(1 << k) - 1]) < 1e-15 for k in range(8))

matplotlib.rcParams.update({"pdf.fonttype": 42, "font.family": "DejaVu Sans", "font.size": 9})
NAVY, RUST, GRAY = "#174865", "#AF4E27", "#506273"
fig, ax = plt.subplots(figsize=(6.0, 2.6))
ax.plot(ranks, vals, color=NAVY, lw=0.9, marker="o", ms=2.2, zorder=2)
pw = [1 << k for k in range(8)]
ax.plot(pw, [0]*len(pw), ls="none", marker="o", ms=4, mfc="white", mec=RUST, mew=1.2, zorder=3,
        label="powers of two (stabilizer states, entropy 0)")
peak = max(range(RMAX), key=lambda i: vals[i])
ax.set_xscale("log", base=2)
ax.set_xticks(pw)
ax.set_xticklabels([str(p) for p in pw])
ax.set_xlabel("flat Schmidt rank $R$")
ax.set_ylabel(r"minimum $\mathcal{M}_2$ (bits)")
ax.set_ylim(-0.03, max(vals) * 1.12)
ax.grid(True, which="major", color="#DDE5E8", lw=0.6)
ax.spines[["top", "right"]].set_visible(False)
ax.legend(frameon=False, loc="upper left", fontsize=8)
fig.tight_layout()
fig.savefig(Path(__file__).resolve().parent/"minimum.pdf",
            metadata={"Creator": None, "Producer": None, "CreationDate": None})
print(f"wrote minimum.pdf; ranks 1..{RMAX}; largest value {vals[peak]:.6f} at R={peak+1}")
