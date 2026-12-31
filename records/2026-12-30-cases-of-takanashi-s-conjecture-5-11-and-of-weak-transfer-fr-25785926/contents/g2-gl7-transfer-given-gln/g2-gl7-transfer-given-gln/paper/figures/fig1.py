"""Figure 1: exponent multisets of (1 + Std_7)(s q^{h/2}) for the five unipotent orbits of G_2(C).

The exponents are computed exactly from the weights of the sl_2-triple of each orbit on Std_7
(restriction of Std_7 to SO_4 = (SL_2,long x SL_2,short)/mu_2 is [1]x[3] + [2]x[2]), plus the trivial summand.
"""
from fractions import Fraction as Fr
if not __debug__:
    raise RuntimeError("fig1.py requires assertions (refusing to run under python -O).")
from collections import Counter
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

def sl2(n):  # weights /2 of the n-dim irreducible of SL_2: exponents (n-1)/2, ..., -(n-1)/2
    return [Fr(n - 1 - 2 * i, 2) for i in range(n)]

orbits = {
    "0": [Fr(0)] * 8,
    "$A_1$": [Fr(0)] + [Fr(0)] * 3 + sl2(2) * 2,                  # long-root SL_2: [1]x[3] -> 0^3, [2]x[2] -> (+-1/2)^2
    r"$\widetilde{A}_1$": [Fr(0)] + sl2(3) + sl2(2) * 2,          # short-root SL_2: [1]x[3] -> 1,0,-1; [2]x[2] -> (+-1/2)^2
    "$G_2(a_1)$": [Fr(0)] + [Fr(0)] + sl2(3) * 2,                  # subregular: Std_7 = [3]+[3]+[1]
    "$G_2$": [Fr(0)] + sl2(7),                                     # principal: Std_7 = [7]
}
for k, v in orbits.items():
    assert len(v) == 8 and sum(v) == 0, k
keys = [tuple(sorted(Counter(v).items())) for v in orbits.values()]
assert len(set(keys)) == 5  # pairwise distinct, as used in Regime (3a)

plt.rcParams.update({"font.size": 13})
fig, axes = plt.subplots(1, 5, figsize=(11, 2.9), sharey=True)
for ax, (name, ex) in zip(axes, orbits.items()):
    c = Counter(ex)
    xs = sorted(c)
    ax.bar([float(x) for x in xs], [c[x] for x in xs], width=0.35,
           color=["#1c4f8f" if x == 0 else "#9db7d6" for x in xs])
    ax.set_title(name)
    ax.set_xticks([-3, -2, -1, 0, 1, 2, 3])
    ax.set_xlim(-3.6, 3.6)
    ax.set_xlabel("exponent")
axes[0].set_ylabel("multiplicity")
axes[0].set_yticks(range(0, 9, 2))
fig.tight_layout()
fig.savefig("fig1.pdf")
for name, ex in orbits.items():
    print(name, sorted(ex, reverse=True))
