"""Draw Figure 1 of the paper.

Panel (a) is exact. For the generators 2 and 7 (H = 7), Lemma 2 puts left mass t^g at
offset 1 - g (g = 0, 2, 7), i.e. offsets +1, -1, -6 relative to the right letter H. A left
word of n letters can contribute at the threshold nH exactly when its offsets sum to at
most zero, and its mass is t to the power of the sum of its g's. The script computes, for
n = 1..14, the least exponent of a contributing word minus n by enumerating all letter
counts, and asserts that it is 0 exactly when n is a sum of 2s and 7s and at least 1
otherwise (inequality (2)). Words using the atom at 0 (mass t^K = t^64) do contribute,
but with exponent at least 64, so they never attain the minimum; the atom at the far
location w never contributes. Both are omitted.

Panel (b) is a schematic of the choice (3)-(5): the missing sizes 1, 3, 5 are listed so
that each recurs, and each bound at scale r_i is chosen using the scale of the next
occurrence of the same size; the segments for each size start at its first occurrence. The scales drawn (r_i = 2^-i) are simplified; in the
construction they decrease much faster. Needs matplotlib.
"""
if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OFFS = {0: 1, 2: -1, 7: -6}          # g -> offset 1 - g; mass t^g
GEN = (2, 7)


def in_S(n):
    return any((n - 7 * b) >= 0 and (n - 7 * b) % 2 == 0 for b in range(n // 7 + 1)) and n > 0


def least_excess(n):
    best = None
    for a in range(n + 1):            # letters with g = 2
        for b in range(n + 1 - a):    # letters with g = 7
            c = n - a - b             # letters with g = 0
            if c * OFFS[0] + a * OFFS[2] + b * OFFS[7] <= 0:
                e = 2 * a + 7 * b - n
                best = e if best is None else min(best, e)
    return best


NS = list(range(1, 15))
EX = {n: least_excess(n) for n in NS}
for n in NS:
    assert EX[n] >= 0, n
    assert (EX[n] == 0) == in_S(n), n
    if not in_S(n):
        assert EX[n] >= 1, n
assert [n for n in NS if not in_S(n)] == [1, 3, 5]

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 3.4), gridspec_kw={"width_ratios": [1, 1.25]})
cols = ["#2b6cb0" if EX[n] == 0 else "#c53030" for n in NS]
hatch = ["" if EX[n] == 0 else "//" for n in NS]
for n, c, h in zip(NS, cols, hatch):
    ax1.bar(n, EX[n] if EX[n] else 0.06, color=c, hatch=h, edgecolor="black", lw=0.6)
ax1.set_xticks(NS)
ax1.set_xlabel("number of draws $n$")
ax1.set_ylabel("extra powers of $t$")
ax1.set_title("(a) offsets $+1,-1,-6$ with masses $1,t^2,t^7$", fontsize=10)
ax1.text(0.98, 0.95, "solid: $n=2a+7b$ (no extra power)\nhatched: $n=1,3,5$ (at least one)",
         transform=ax1.transAxes, ha="right", va="top", fontsize=8)
ax1.set_ylim(0, max(EX.values()) + 1.6)

# panel (b): schematic look-ahead
seq = [1, 1, 3, 1, 3, 5, 1, 3, 5, 1, 3, 5]  # growing initial segments, then repeats
r = [2.0 ** -(i + 1) for i in range(len(seq))]
styles = {1: ("#c53030", "-", "o"), 3: ("#2b6cb0", "--", "s"), 5: ("#2f855a", ":", "^")}
level = {1: 1.0, 3: 2.0, 5: 3.0}
for i, n in enumerate(seq):
    col, ls, mk = styles[n]
    ax2.plot([r[i]], [level[n]], marker=mk, color=col, ms=5)
    nxt = [j for j in range(i + 1, len(seq)) if seq[j] == n]
    if nxt:
        j = nxt[0]
        ax2.plot([r[j], r[i]], [level[n], level[n]], ls=ls, color=col, lw=2)
for n in (1, 3, 5):
    col, ls, mk = styles[n]
    ax2.plot([], [], ls=ls, marker=mk, color=col, label=f"missing size $n={n}$")
ax2.set_xscale("log")
ax2.invert_xaxis()
ax2.set_yticks([1, 2, 3])
ax2.set_yticklabels(["$n=1$", "$n=3$", "$n=5$"])
ax2.set_ylim(0.4, 3.9)
ax2.set_xlabel("shortfall scale $r$ (log scale, decreasing to the right)")
ax2.set_title("(b) schematic: bound at $r_i$ uses $b(r_{j(i)})$; each row tiles down to 0", fontsize=10)
ax2.legend(frameon=False, fontsize=8, loc="upper left")
fig.tight_layout()
fig.savefig("fig1_mechanism.pdf")
print("Figure 1 drawn; least extra powers", [EX[n] for n in NS])
