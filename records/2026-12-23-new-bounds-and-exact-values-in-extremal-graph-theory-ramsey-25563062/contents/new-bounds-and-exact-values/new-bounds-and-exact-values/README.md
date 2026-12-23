# New bounds and exact values: data and checkers

Data package for the paper in `paper/`. Run every check (under a minute on a laptop):

    bash verify_all.sh

It needs Python 3 (standard library only), and a C compiler for the covering-code check.

`logs/` holds the output of every check, run from a fresh unzip of this archive on 23 December 2026; each
check can also be run alone with its line in `verify_all.sh`. Every Python checker that `verify_all.sh` runs refuses to run under `python -O`, which would skip its assertions.
`PRIOR_WORK_SWEEP_2026-12-23.md` is the dated log of the search for earlier work. `LICENSE` gives the licences
and lists the third-party files included as snapshots for comparison.

| Paper | Folder |
|---|---|
| Sec. 2.1, R(C4,K_{1,102}) = 113 | `results/exact-c4-star-102` |
| Sec. 2.2, second proof of R(K_{2,5},K_{2,8}) = 22 | `results/exact-k25-k28` |
| Sec. 3, exact values with prescribed part sizes | `results/bipartite-girth8-rect`, `bipartite-girth10-rect`, `zarankiewicz-rect`; certified upper bounds in `sat-certification` and `bipartite-girth10-rect/certify` |
| Sec. 4 and 5.1-5.2 | `results/girth5`, `higher-girth`, `synthesis-graphs`, `bipartite-girth8` |
| Sec. 5.3-5.7 | `results/biregular-cages`, `rectilinear-crossing`, `nonaveraging-3ap`, `latin-intercalates`, `covering-codes` |
| Sec. 6 | `results/independent-certifications` |
| Sec. 7 | `negative-results` |

**What `verify_all.sh` does not check.** It does not re-check the 2874 LRAT proofs of Sec. 2.2 (about 24 GB with
their formulas; hashes and generators are included), the LRAT proofs of Sec. 3.2 (it checks the recorded verdicts and
every dependency between them, `check_certified.py`), the completeness of the Afzaly-McKay lists (Sec. 3.3), or the
claims about earlier work.

**The paper takes precedence.** The package READMEs are working notes written before the final search for earlier
work. In particular the tables of Sec. 3 mark as new 25 values that have elementary proofs (Sec. 3.1; some are in Neuwirth
2001) and 8 that follow from the Afzaly-McKay totals. They are not new; `paper/elementary.py` lists them. NEW-STRONG and NEW-WEAK there are class A and class B in the paper. "Referee" means a separate AI agent, not a
human reviewer. Paths and branch names in the notes refer to the machines on which the work was done.
