"""Draw Figure 1 from exact integer arithmetic (Proposition 9 of the paper).

For P with first-row weights 8, 32, 5 at locations 0, 2, 4 and Q with 24, 21 at 1, 3
(units of log 2), A(z) = 8 + 32 z^2 + 5 z^4 and B(z) = 24 z + 21 z^3. At knot k the
lower hinge difference times 45^n is h_n(k) = sum_{j<k} (2^k - 2^j) [z^j](A^n - B^n).
The script asserts the seven interior minima of the paper's table (over support knots of A^n and B^n), that the minimum is
negative exactly at n = 1, 3, 5 among n = 1..12, that the knot k = 2n witnesses each
failure, and that both outermost knots give zero. Needs matplotlib.
"""
if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

A = {0: 8, 2: 32, 4: 5}
B = {1: 24, 3: 21}


def power(p, n):
    out = {0: 1}
    for _ in range(n):
        new = {}
        for i, a in out.items():
            for j, b in p.items():
                new[i + j] = new.get(i + j, 0) + a * b
        out = new
    return out


def hinge(n):
    a, b = power(A, n), power(B, n)
    top = 4 * n
    c = [a.get(j, 0) - b.get(j, 0) for j in range(top + 1)]
    return {k: sum((2**k - 2**j) * c[j] for j in range(k)) for k in range(top + 1)}


TABLE = [-24, 192, -308736, 12288, -2670034944, 786432, 6291456]
mins = {}
for n in range(1, 13):
    h = hinge(n)
    knots = sorted(set(power(A, n)) | set(power(B, n)))
    lo, hi = knots[0], knots[-1]
    assert (lo, hi) == (0, 4 * n) and h[lo] == 0 and h[hi] == 0, n
    interior = [h[k] for k in knots[1:-1]]
    mins[n] = min(interior)
    if mins[n] < 0:
        assert h[2 * n] < 0, n
assert [mins[n] for n in range(1, 8)] == TABLE
assert [n for n in mins if mins[n] < 0] == [1, 3, 5]

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 3.6))
ns = list(mins)
heights = [(1 if mins[n] > 0 else -1) * len(str(abs(mins[n]))) for n in ns]
ax1.bar(ns, heights, color=["#2b6cb0" if mins[n] > 0 else "#c53030" for n in ns])
ax1.axhline(0, color="black", lw=0.8)
ax1.set_xticks(ns)
ax1.set_xlabel("sample size $n$")
ax1.set_ylabel("sign $\\times$ number of digits")
ax1.set_title("(a) least interior hinge difference $\\times 45^n$")

for n, style in ((3, "o-"), (4, "s--")):
    h = hinge(n)
    ks = sorted(set(power(A, n)) | set(power(B, n)))
    vals = [h[k] / 45**n for k in ks]
    ax2.plot(ks, vals, style, ms=3, label=f"$n={n}$")
ax2.axhline(0, color="black", lw=0.8)
ax2.axvline(6, color="#c53030", lw=0.6, ls=":")
ax2.set_xlabel("knot $k$ (threshold $2^k$, units of $\\log 2$)")
ax2.set_ylabel("hinge difference (normalized)")
ax2.set_yscale("symlog", linthresh=1e-2)
ax2.set_title("(b) hinge difference at every knot")
ax2.legend(frameon=False)
fig.tight_layout()
fig.savefig("fig1_example.pdf")
print("Figure 1 drawn; minima", [mins[n] for n in ns])
