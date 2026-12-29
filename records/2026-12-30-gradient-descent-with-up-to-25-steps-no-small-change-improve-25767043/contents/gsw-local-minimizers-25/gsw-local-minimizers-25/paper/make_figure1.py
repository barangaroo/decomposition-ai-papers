"""Figure 1 from the programs' output: best 25-step schedule (second.py) and certified t (logs/first.log).   make_figure1.py VERIFY_DIR FIRST_LOG"""
import re, sys
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
sys.path.insert(0, sys.argv[1]); sys.dont_write_bytecode = True
import second as S, matplotlib; matplotlib.use("pdf"); import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator, FuncFormatter
plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False})
h = [float(x.mid()) for x in S.grec(S.best(25)[0])[0]]; T = {int(n): float(t) for n, t in re.findall(r"^N=(\d+):.*t >= ([\d.]+)", open(sys.argv[2]).read(), re.M)}; assert sorted(T) == list(range(1, 26)) and len(h) == 25
f, (a, b) = plt.subplots(1, 2, figsize=(6.6, 2.55)); fmt = FuncFormatter(lambda v, _: f"{v:g}")
a.vlines(range(25), 1, h, color="#2b5c8a", lw=1.4); a.plot(range(25), h, "o", ms=3.6, color="#2b5c8a"); a.set_yscale("log"); a.set_ylim(1, 1.35*max(h)); a.yaxis.set_major_locator(FixedLocator([1, 2, 5, 10, 20, 50])); a.yaxis.set_minor_locator(NullLocator()); a.yaxis.set_major_formatter(fmt)
a.set_xlabel("step number $k$"); a.set_ylabel("step size $h_k$"); a.set_title("A best basic schedule, $N=25$", fontsize=9)
b.plot(list(T), list(T.values()), "s", ms=3.6, color="#a4502a"); b.set_yscale("log"); b.set_ylim(.004, 1); b.yaxis.set_major_locator(FixedLocator([.005, .01, .02, .05, .1, .2, .5])); b.yaxis.set_minor_locator(NullLocator()); b.yaxis.set_major_formatter(fmt)
b.set_xlabel("number of steps $N$"); b.set_ylabel("smallest certified $t$"); b.set_title("Certified $t$ for every length", fontsize=9)
f.tight_layout(); f.savefig("figure1.pdf", metadata={"CreationDate": None}); print("figure", max(h), min(T.values()))
