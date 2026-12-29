#!/usr/bin/env python3
"""Figure 1: share of V common to j translates, for GL_5, (m,d)=(1,1), k=1,2,3.
Usage: python3 make_figure1.py VERIFY_DIR   (VERIFY_DIR holds spaces.py). Writes figure1.pdf and prints the dimensions."""
import sys
if not __debug__: sys.exit("Run without -O.")
sys.path.insert(0, sys.argv[1])
import spaces as s
import matplotlib
matplotlib.use("pdf")
matplotlib.rcParams.update({"pdf.fonttype": 42, "font.size": 9})
import matplotlib.pyplot as plt
def lists(n, k, rng):
    B = rng.integers(0, s.P, (k+1, n))
    yield "independent", [rng.integers(0, s.P, n) for _ in range(k+2)]
    yield "span k+1", [rng.integers(1, s.P, k+1) @ B % s.P for _ in range(6)]
fig, axes = plt.subplots(1, 3, figsize=(6.6, 2.5), sharey=True)
for ax, k in zip(axes, (1, 2, 3)):
    N, r = s.run("A", 5, k, 1, 1, lists)
    a, b = r["independent"], r["span k+1"]
    assert a[k] == b[-1] == k+1 and a[k+1] == 0
    ax.plot(range(k+1, 7), [100*x/N for x in b[k:]], "s--", color="0.55", ms=4, lw=1.2, mfc="white", label="labels in $k+1$ dimensions")
    ax.plot(range(1, k+3), [100*x/N for x in a], "o-", color="black", ms=4, lw=1.6, label="independent labels")
    for j, x in enumerate(a, 1): ax.annotate(str(x), (j, 100*x/N), xytext=(4, 5) if x else (0, -11), textcoords="offset points", fontsize=8, ha="left" if x else "center")
    ax.set_title(f"$k={k}$, dim $V={N}$", fontsize=9); ax.set_xticks(range(1, 7)); ax.set_xlim(0.6, 6.4); ax.set_ylim(-11, 90)
    ax.set_xlabel("number of translates")
    for t in ("top", "right"): ax.spines[t].set_visible(False)
    print("k", k, "dim V", N, "independent", a, "span k+1", b)
axes[0].set_ylabel("common part of $V$ (%)"); axes[0].legend(frameon=False, fontsize=8, handlelength=1.5, borderaxespad=0, loc="upper right")
fig.tight_layout(); fig.savefig("figure1.pdf", metadata={"CreationDate": None, "ModDate": None})
