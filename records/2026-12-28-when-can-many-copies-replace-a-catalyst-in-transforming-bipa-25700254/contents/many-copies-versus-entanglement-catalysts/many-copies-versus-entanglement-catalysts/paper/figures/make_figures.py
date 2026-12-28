"""Figure 1 of the paper, drawn from exact definitions. Needs matplotlib (not needed for verification).

Panel (a): G(t) = C_v(t) - C_u(t) for the blocks u = (39,39,12,11), v = (50,25,25,1) of Proposition 6,
with C_z(t) = sum_i (z_i - t)_+, and the threshold windows [2500/a, 50] of Lemma 4 for a = 89 and a = 90.
Panel (b): the exact parameter ranges of Corollary 5 and Proposition 6 for 50 <= a <= 100.
The script asserts the knot values and sign pattern of G, its peaks, the window starts 2500/89 and 2500/90
and their position relative to (22, 28), and the defining equations of the cutoffs."""
from fractions import Fraction as Q
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

u, v = (39, 39, 12, 11), (50, 25, 25, 1)


def C(z, t):
    return sum(max(Q(a) - t, 0) for a in z)


def G(t):
    return C(v, t) - C(u, t)


knots = sorted({0, 1, 11, 12, 22, 25, 28, 39, 50, 52})
vals = {t: G(Q(t)) for t in knots}
# G is piecewise linear with these knots; negative exactly on (22, 28), minimum -3 at 25.
assert vals[22] == 0 and vals[28] == 0 and vals[25] == -3 and vals[50] == 0 and vals[1] == 0
assert all(G(Q(t, 10)) >= 0 for t in range(0, 521) if not 220 < t < 280)
assert all(G(Q(t, 10)) < 0 for t in range(221, 280))
A, b0 = v[0], 50  # first changed entry of y_a and its runner-up; window start A*b0/a (Lemma 4)
lo89, lo90 = Q(A*b0, 89), Q(A*b0, 90)
assert lo89 == Q(2500, 89) and lo90 == Q(2500, 90)
assert lo89 > 28 > lo90 > 22  # window for a = 89 misses the negative part; for a = 90 it meets it

two_lo, two_hi, many_hi = Q(1167, 22), Q(2500, 31), Q(625, 7)
# Each cutoff is the root of its defining equation in the proof of Proposition 6:
# 44a - 2334 = 0 (two copies, lower), 31a = 2500 (two copies, upper), 2500/a = 28 (window meets (22, 28)).
assert 44*two_lo - 2334 == 0 and 31*two_hi == 2500 and Q(2500)/many_hi == 28
assert all(G(Q(t)) > 0 for t in (11, 39)) and G(Q(39)) == 11 and G(Q(11)) == 10

fig, (ax, bx) = plt.subplots(1, 2, figsize=(10, 3.4), gridspec_kw={"width_ratios": [1.15, 1]})
ts = [Q(k, 4) for k in range(0, 209)]
ax.plot([float(t) for t in ts], [float(G(t)) for t in ts], color="black", lw=1.4)
ax.axhline(0, color="grey", lw=0.6)
ax.fill_between([22 + k / 20 for k in range(121)], [float(G(Q(22) + Q(k, 20))) for k in range(121)], 0,
                color="0.55", hatch="///", edgecolor="black", lw=0)
ax.annotate("negative on $(22,28)$", xy=(25, -3), xytext=(30, -6.5), fontsize=9,
            arrowprops=dict(arrowstyle="->", lw=0.8))
for y0, lo, lab, ls in ((-9.5, lo89, "$a=89$: $[2500/89,\\,50]$", "-"), (-12.0, lo90, "$a=90$: $[2500/90,\\,50]$", "--")):
    ax.plot([float(lo), 50], [y0, y0], color="black", lw=2.2, ls=ls)
    ax.plot([float(lo)], [y0], marker="|", color="black", ms=9)
    ax.text(0.5, y0, lab, va="center", fontsize=9)
ins = ax.inset_axes([0.31, 0.70, 0.30, 0.26])
zs = [Q(27) + Q(k, 100) for k in range(201)]
ins.plot([float(t) for t in zs], [float(G(t)) for t in zs], color="black", lw=1.2)
ins.axhline(0, color="grey", lw=0.6)
ins.axvline(float(lo89), color="black", lw=1.1, ls="-")
ins.axvline(float(lo90), color="black", lw=1.1, ls="--")
ins.set_xlim(27, 29); ins.set_ylim(-1.2, 1.2)
ins.set_xticks([27, 28, 29]); ins.set_yticks([-1, 0, 1]); ins.tick_params(labelsize=7)
ins.text(0.03, 0.80, "zoom", transform=ins.transAxes, fontsize=7.5)
ax.set_xlim(0, 52)
ax.set_ylim(-13.5, 26)
ax.set_xlabel("threshold $t$ (unnormalized weights)")
ax.set_ylabel("$G(t)=C_v(t)-C_u(t)$")
ax.set_title("(a) one-copy deficit and the window of Lemma 4", fontsize=10)

rows = [
    ("catalyst $(3,2)/5$", [(50, 100)], "-", None),
    ("two copies", [(float(two_lo), float(two_hi))], "-", None),
    ("$n\\geq3$ copies", [(50, float(many_hi))], "-", None),
]
for k, (lab, segs, ls, _) in enumerate(rows):
    y = 3 - k
    for a, b in segs:
        bx.plot([a, b], [y, y], color="black", lw=3, ls=ls, solid_capstyle="butt")
    bx.text(49, y, lab, ha="right", va="center", fontsize=9)
ints = range(50, 101)
bx.plot([a for a in ints if a <= 71], [0] * 22, "o", color="black", ms=3.2)
bx.plot([a for a in ints if a >= 72], [0] * 29, "o", mfc="white", color="black", ms=3.2)
bx.text(49, 0, "$T(y_a)=M(y_a)$", ha="right", va="center", fontsize=9)
for xv, lab in ((float(two_lo), "1167/22"), (71.5, "71|72"), (float(two_hi), "2500/31"), (float(many_hi), "625/7")):
    bx.axvline(xv, color="grey", lw=0.6, ls=":")
    bx.text(xv, 3.55, lab, ha="center", fontsize=7.5)
bx.set_xlim(49, 101)
bx.set_ylim(-0.6, 3.9)
bx.set_yticks([])
bx.set_xlabel("parameter $a$")
bx.set_title("(b) exact ranges in the parameter $a$", fontsize=10, pad=14)
for s in ("left", "right", "top"):
    bx.spines[s].set_visible(False)
fig.tight_layout()
fig.savefig("fig1_mechanism.pdf")
print("Figure 1 written: values asserted (negative set (22,28), windows 2500/89 > 28 > 2500/90).")
