"""Figure 1, computed by second.py: h_100 and the correlations in the matrix for N = 50.   make_figure1.py VERIFY_DIR"""
import sys
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
sys.path.insert(0, sys.argv[1]); sys.dont_write_bytecode = True; sys.argv = sys.argv[:1]
import second as S, numpy as np, matplotlib; matplotlib.use("pdf"); import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator, FuncFormatter
plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
pre = S.best(100); keep = []; S.test = lambda t, P, N: (keep.append((t, P)), {})[1]
c100, _ = S.run(100, pre); c50, _ = S.run(50, pre); assert c100 == [1, 2, 8, 25, 64] and c50 == [1, 4, 13, 32]
h = [float(x) for x in S.gchain(keep[0][0])[0]]; P = np.array([[float(x) for x in r] for r in keep[1][1]]); d = np.sqrt(np.diag(P)); R = P/np.outer(d, d); assert len(h) == 100 and abs(R).max() < 1+1e-12
f, (a, b) = plt.subplots(1, 2, figsize=(6.6, 2.9), width_ratios=[1.35, 1])
a.vlines(range(100), 1, h, color="#2b5c8a", lw=.8); a.plot(range(100), h, "o", ms=2.2, color="#2b5c8a"); a.set_yscale("log"); a.set_ylim(1, 1.35*max(h)); a.set_xlim(-2, 101)
a.yaxis.set_major_locator(FixedLocator([1, 2, 5, 10, 20, 50, 100])); a.yaxis.set_minor_locator(NullLocator()); a.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}")); a.spines[["top", "right"]].set_visible(False)
for x in np.cumsum(c100)[:-1]: a.axvline(x, color="#777777", lw=.7, ls="--", zorder=0)
a.set_xlabel("step number $k$"); a.set_ylabel("step size $h_k$"); a.set_title("$h_{100}$", fontsize=9)
m = b.imshow(R, cmap="cividis", vmin=-1, vmax=1, interpolation="nearest"); b.set_title("Correlations of gradients, $N=50$", fontsize=9); b.set_xlabel("$j$"); b.set_ylabel("$i$"); f.colorbar(m, ax=b, shrink=.85, ticks=[-1, -.5, 0, .5, 1])
f.tight_layout(); f.savefig("figure1.pdf", metadata={"CreationDate": None}); print("figure", max(h), R.min())
