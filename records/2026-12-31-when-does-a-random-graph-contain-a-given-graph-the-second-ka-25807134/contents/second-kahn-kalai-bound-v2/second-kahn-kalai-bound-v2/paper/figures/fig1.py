"""Figure 1: the two waiting-time laws of one round and the probability of finishing in time.

Panel (a) plots the failure bounds f_i = v_1(i/4) (round starting at index 1) and
f_i = v_2(i/4) (round starting at index >= 2) from verify/checkpoints.txt.
Panel (b) plots, for s = 1..99, a lower bound on P(S_s <= 30 s) computed by the
recurrence (16) of the paper in integer arithmetic at scale 10^30 with rounding down.
Run from paper/figures/:  python3 -B fig1.py
"""
from fractions import Fraction as Fr
from decimal import Decimal
from pathlib import Path
from math import gcd
if not __debug__:
    raise SystemExit("Refusing -O. Assertions are required.")
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

table = Path(__file__).resolve().parents[2] / "verify" / "checkpoints.txt"
rows = [[Fr(Decimal(x)) for x in line.split()] for line in table.read_text().split("\n") if line.strip()]
assert len(rows) == 26
ck = [int(r[0]) for r in rows]
R = ck[-1]
assert R == 94

def law(col):
    d, prev = {}, Fr(1)
    for r in rows:
        d[int(r[0])] = prev - r[col]
        prev = r[col]
    return d, prev

SCALE = 10 ** 30
def as_ints(d, r):
    den = 1
    for x in list(d.values()) + [r]:
        den = den * x.denominator // gcd(den, x.denominator)
    return {i: int(x * den) for i, x in d.items()}, int(r * den), den

A, B = as_ints(*law(2)), as_ints(*law(3))
LMAX = 30 * 99
prev = [SCALE] * (LMAX + 1)
probs = []
for j in range(1, 100):
    di, ri, den = A if j % 2 else B
    cur = [0] * (LMAX + 1)
    for l in range(LMAX + 1):
        acc = sum(c * prev[l - i] for i, c in di.items() if l >= i)
        if l >= R:
            acc += ri * cur[l - R]
        cur[l] = acc // den
    probs.append(cur[30 * j] / SCALE)
    prev = cur
assert min(probs) > 0.5
print("min lower bound %.6f at s=%d" % (min(probs), probs.index(min(probs)) + 1))

plt.rcParams.update({"font.size": 10})
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 2.9))
ax1.semilogy(ck, [float(r[2]) for r in rows], "o-", color="#1c4f8f", ms=3.5, label="round starts at index 1")
ax1.semilogy(ck, [float(r[3]) for r in rows], "s--", color="#c0504d", ms=3.5, label="round starts at index $\\geq 2$")
ax1.set_xlabel("samples drawn in the block, $i$")
ax1.set_ylabel("bound on failure by $i$")
ax1.set_title("(a) one block of a round", fontsize=10)
ax1.legend(fontsize=8, frameon=False)
ax1.grid(True, which="major", alpha=0.3)
s = list(range(1, 100))
ax2.plot(s, probs, "k-", lw=1.2, label="lower bound, recurrence (16)")
ax2.axhline(0.5, color="#777777", ls=":", lw=1.2, label="required value 1/2")
ax2.set_xlabel("number of reductions $s$")
ax2.set_ylabel("$P(S_s\\leq 30s)$")
ax2.set_ylim(0.45, 1.0)
ax2.set_title("(b) finishing within $30s$ samples", fontsize=10)
ax2.legend(fontsize=8, frameon=False, loc="upper right")
ax2.grid(True, alpha=0.3)
fig.tight_layout()
fig.savefig("fig1.pdf")
