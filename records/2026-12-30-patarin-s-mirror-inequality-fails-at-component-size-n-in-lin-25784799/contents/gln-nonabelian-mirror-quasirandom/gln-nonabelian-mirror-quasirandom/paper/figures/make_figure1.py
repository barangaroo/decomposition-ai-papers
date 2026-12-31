#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Figure script requires assertions. Disable Python optimization (-O).")

"""Figure 1. Exponents only (constants ignored), each read off a theorem of the paper; the hatched GL/SL/Sp bars
and the Sp solid bar are limits as n, m -> infinity (for fixed m the Sp exponents are (m+1)/(4(2m+1)) and (m+1)/(2(2m+1))).
(a) Theorem 1 and Proposition 1.1: largest component size xi ~ N^e at which abelian subgroups can carry a
    mirror-inequality failure (abelian ceiling) against the size reached by the ring-affine construction.
(b) Theorem 3: symmetric query budget q ~ N^e at which the single-permutation advantage bound stays o(1),
    e = t/(t+1), against e = 2/3 for earlier single-permutation constructions."""

from fractions import Fraction as Fr

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})

# (a) exponents e with xi ~ N^e
fams = [r"$\mathrm{GL}_{2m}(\mathbb{F}_q)$", r"$\mathrm{SL}_{2m},\ \mathrm{PSL}_{2m}$", r"$\mathrm{Sp}_{2m}(\mathbb{F}_{2^r})$, $m\to\infty$",
        r"$\mathrm{SL}_2,\ \mathrm{PSL}_2$"]
abel = [Fr(1, 8), Fr(1, 8), Fr(1, 8), Fr(1, 6)]
ours = [Fr(1, 4), Fr(1, 4), Fr(1, 4), Fr(1, 3)]
assert all(o == 2 * a for a, o in zip(abel, ours))  # "doubling the abelian exponent"

# (b) exponents e with q ~ N^e
ts = list(range(3, 9))
sec = [Fr(t, t + 1) for t in ts]
prior = Fr(2, 3)
assert all(s > prior for s in sec) and sec[0] == Fr(3, 4)

fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.0, 3.6), gridspec_kw={"width_ratios": [1.15, 1]})
y = list(range(len(fams)))[::-1]
h = 0.36
ax.barh([v + h / 2 for v in y], [float(a) for a in abel], height=h, color="#bbbbbb", edgecolor="#333333",
        hatch="///", label=r"abelian-subgroup ceiling (Prop. 1.1; limit $n, m\to\infty$)")
ax.barh([v - h / 2 for v in y], [float(o) for o in ours], height=h, color="#3a6fb0", edgecolor="#333333",
        label="ring-affine construction (Thm. 1)")
for v, a, o in zip(y, abel, ours):
    ax.text(float(a) + 0.006, v + h / 2, f"{a.numerator}/{a.denominator}", va="center", fontsize=8)
    ax.text(float(o) + 0.006, v - h / 2, f"{o.numerator}/{o.denominator}", va="center", fontsize=8)
ax.set_yticks(y)
ax.set_yticklabels(fams)
ax.set_xlim(0, 0.56)
ax.set_xlabel(r"exponent $e$ in component size $\xi \asymp N^{e}$")
ax.set_title("(a) Mirror-inequality failures", fontsize=9)
ax.legend(loc="upper right", fontsize=7.5, frameon=False)

bx.axhline(float(prior), color="#555555", ls="--", lw=1.2, label="earlier keyed single-permutation PRFs: $2/3$")
bx.plot(ts, [float(s) for s in sec], marker="o", color="#3a6fb0", lw=1.4, label=r"Thm. 3, one permutation: $t/(t+1)$ (optimal for $t$ calls)")
for t, s in zip(ts, sec):
    bx.annotate(f"{s.numerator}/{s.denominator}", (t, float(s)), textcoords="offset points", xytext=(0, 6),
                ha="center", fontsize=8)
bx.set_xticks(ts)
bx.set_xlabel(r"number $t$ of calls to the permutation")
bx.set_ylabel(r"exponent $e$ in budget $q_\pi=q_c\asymp N^{e}$")
bx.set_ylim(0.6, 0.97)
bx.set_title("(b) Symmetric PRF security from one public permutation", fontsize=9)
bx.legend(loc="lower right", fontsize=7.5, frameon=False)

fig.tight_layout()
fig.savefig("figure1_exponents.pdf")
print("figure1_exponents.pdf written")
