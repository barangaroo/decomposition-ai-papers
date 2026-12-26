# New bounds and exact values: data and checkers

Data package for version 3 of the paper in `paper/`. Run the fast checks (under a minute on a laptop):

    bash verify_all.sh

It needs Python 3 (standard library only), and a C compiler for the covering-code check. The longer checks of the exact values
new since version 1 and of the results on 63 and 64 vertices (Sec. 3.3-3.5; seconds to about an hour each, with python-sat, networkx and a GNU C++ compiler) are described in
`results/proofs-of-exact-values/README.md`.

`logs/` holds the output of every check, run from a fresh unzip of this archive; each
check can also be run alone with its line in `verify_all.sh`. Every Python checker that `verify_all.sh` runs refuses to run under `python -O`, which would skip its assertions.
`PRIOR_WORK_SWEEP_2026-12-23.md`, `PRIOR_WORK_SWEEP_2026-12-24.md` and `PRIOR_WORK_SWEEP_2026-12-24_V3.md` are the dated logs of the
search for earlier work (versions 1, 2 and 3), each with the hits read by hand. `LICENSE` gives the licences
and lists the third-party files included as snapshots for comparison.

| Paper | Folder |
|---|---|
| Sec. 2.1, R(C4,K_{1,101}) = 112 | `results/exact-c4-star-101` |
| Sec. 2.2, R(C4,K_{1,102}) = 113 | `results/exact-c4-star-102` |
| Sec. 2.3, second proof of R(K_{2,5},K_{2,8}) = 22 | `results/exact-k25-k28` |
| Sec. 3.1-3.2, exact values with prescribed part sizes, single refutations | `results/bipartite-girth8-rect`, `bipartite-girth10-rect`, `zarankiewicz-rect`, `elementary-bounds`; certified upper bounds in `sat-certification` and `bipartite-girth10-rect/certify` |
| Sec. 3.3-3.4, the further methods (versions 2 and 3) | `results/proofs-of-exact-values` |
| Sec. 3.5, bipartite graphs with 63 and 64 vertices, girth at least 8 and 10 (upper bounds; the graphs are due to Afzaly and McKay) | `results/proofs-of-exact-values` (`replay/order63.py`, `version3/order63_graphs`) |
| Sec. 3.6, z(20,37;2,2) = 137 | `results/zarankiewicz-rect/check_z_20_37.py` |
| Sec. 4 and 5.1-5.2 | `results/girth5`, `higher-girth`, `synthesis-graphs`, `bipartite-girth8` |
| Sec. 5.3-5.7 | `results/biregular-cages`, `rectilinear-crossing`, `nonaveraging-3ap`, `latin-intercalates`, `covering-codes` |
| Sec. 6 | `results/independent-certifications` |
| Sec. 7 | `negative-results` |
| Sec. 8, changes from versions 1 and 2 | `results/zarankiewicz-rect`, `results/proofs-of-exact-values/research/campaign/zar` |

**What `verify_all.sh` does not check.** It does not re-check the 2874 LRAT proofs of Sec. 2.3 (about 24 GB with
their formulas; hashes and generators are included), the LRAT proofs of Sec. 3.2 (it checks the recorded verdicts and
every dependency between them, `check_certified.py`), the methods of Sec. 3.3-3.5 (see `results/proofs-of-exact-values`),
the completeness of the Afzaly-McKay lists (Sec. 3.7), or the claims about earlier work.

**The paper takes precedence.** The package READMEs are working notes written before the final search for earlier
work. In particular the tables of Sec. 3 mark as new 22 values that have elementary proofs (Sec. 3.1; some are in Neuwirth
2001) and 8 that follow from the Afzaly-McKay totals. They are not new; `paper/elementary.py` lists them. NEW-STRONG and NEW-WEAK there are class A and class B in the paper. "Referee" means a separate AI agent, not a
human reviewer. Paths and branch names in the notes refer to the machines on which the work was done.
