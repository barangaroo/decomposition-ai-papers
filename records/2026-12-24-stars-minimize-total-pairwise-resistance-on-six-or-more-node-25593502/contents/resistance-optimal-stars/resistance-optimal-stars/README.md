# Stars minimize total pairwise resistance on six or more nodes for cost exponents up to log(6/5)/log(10/7), a sharp uniform bound

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-24. Version 2. doi:10.5281/zenodo.25593502 (version 1: doi:10.5281/zenodo.25234163). Preprint, not peer reviewed.

## What this archive contains

Give each pair of $n$ nodes a conductance $w\ge0$ at cost $w^\alpha$, with total cost one, and let $K$ be the sum of the effective resistances over all pairs of nodes. The preprint proves:

- **Theorem 1.** Let $\alpha_6=\log(6/5)/\log(10/7)$. Then $K\ge(n-1)^{2+1/\alpha}$, with equality exactly at the stars with equal conductances, for $n\ge7$ and $0<\alpha\le\alpha_6$, for $n=6$ and $0<\alpha<\alpha_6$, and for $n=3$ and $0<\alpha\le45/88$. At $n=6$ and $\alpha=\alpha_6$ the equal six-node ring also attains equality, and for $\alpha>\alpha_6$ it beats the star.
- **Theorem 2.** For $n=4,5,6$ and $0<\alpha\le45/88$ the cycle with equal conductances is the unique minimizer when $1/\alpha<L_n$, the equal star when $1/\alpha>L_n$, and both at $1/\alpha=L_n$, where $L_4=\log(9/5)/\log(4/3)$, $L_5=\log(8/5)/\log(5/4)$ and $L_6=1/\alpha_6$.

Version 1 proved these for $\alpha\le\frac12$; version 2 adds Section 6 of the paper for larger $\alpha$. Four finite steps of the proof are computer-assisted. This archive replays all of them from source in exact arithmetic.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF. `paper/figures/make_figs.py` writes the data of Figure 1 (`fig1_data.tex`, `fig1_values.txt`). |
| `verify/small_sizes.sh` | Proposition 8: the two polynomial inequalities for networks with 4, 5 and 6 nodes, two independent implementations each, then `flow/stress.py`. |
| `verify/paths.sh` | Proposition 16: the path inequality on 13,477 cells, two independent readers, corruption tests, and the restricted control. |
| `verify/threshold.sh` | Section 6 (new in version 2): Proposition 24, the path inequality with amplitudes on 13,801 cells (two readers); Proposition 18, the polynomial inequalities for shares above 1/10 (two programs); the unit-amplitude control; 656 exact checks of the elementary constants of Section 6; and the stress file. |
| `verify/flow/` | The programs. `order.py`, `cone_screen.py` and `independent.cpp` check the first inequality; `stability.py` and `minors.py` the second; `check_witness.py` the values of stars and rings; `path/cover.cpp` searches the partition, `path/vertices.cpp` and `path/rational.py` read it. `threshold/` holds the programs of Section 6: `cover.cpp` (search), `vertices.cpp` and `rational.py` (readers), `shares.py` and `check_shares.py` (the two programs for Proposition 18), `control.py`, `constants.py`, `stress.py`. |
| `logs/` | Fresh-unzip replay logs with local paths removed. |
| `PRIOR_WORK_SEARCH_2026-12-24.md` | Dated search for earlier work (24 December 2026), with a summary of the search of 15 December 2026 for version 1. |
| `SHA256SUMS`, `LICENSE` | Checksums; MIT licence for code, CC BY 4.0 for text. |

## How to verify

Requirements: Python with `numpy`, `networkx`, `joblib`, `python-flint` and `sympy` (for `threshold/control.py`), and a C++17 compiler (`clang++`) supporting `__int128`. Tested with Python 3.12.13, python-flint 0.9.0, numpy 2.5.5, networkx 3.7, joblib 1.6.0, sympy 1.14.0 and Apple clang 21.0.0. Older python-flint (0.6.0, which pip installs on Python 3.9) lacks an API used by `flow/minors.py`, and `small_sizes.sh` then stops with an error. Keep assertions enabled (do not pass `-O`). Set `PY` to the Python interpreter if it is not `python3`.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
bash small_sizes.sh
bash paths.sh
bash threshold.sh
```

All three scripts stop at the first failed assertion or nonzero exit. They write only under `verify/logs` and `verify/scratch`. On Apple M5 Max (18 CPU cores, arm64), `small_sizes.sh` takes about three minutes (logged run on two reserved cores of a shared machine), `paths.sh` a few seconds and `threshold.sh` about twenty seconds.

Last lines of `small_sizes.sh`:

```text
orders=390267 stability=1467 rational_inputs=396 rejected=16 opt_refusals=6
SMALL SIZES: ALL CHECKS SUCCEEDED
```

Last lines of `paths.sh`:

```text
explicit vertices: tables 36 leaves 13477 vertices 17250496
PATHS: ALL CHECKS SUCCEEDED
```

Last lines of `threshold.sh`:

```text
supports 59 unreduced ring orders 720 other cones 213 elapsed <t>
unit-trial upper bound -23032820819/7219615057200
section 6 constants: 656 exact checks
exact exponent comparisons and terminal discriminants checked
trace recomputations 197 rejected paths 65
rejected graph mutations 5
optimization refusals 6
THRESHOLD: ALL CHECKS SUCCEEDED
```

## What the programs check and what they do not

- `small_sizes.sh` expands, over the integers, the polynomials $A$ and $B$ of Proposition 8 for every ordering of the links of every connected support with $n\in\{4,5,6\}$ nodes and $n\le m\le2n-4$ links (390,267 orderings for $A$, 1,467 for $B$), and checks that no coefficient is negative and the coefficients needed for strictness are positive. Coverage of all labelled supports is checked by orbit counting.
- `paths.sh` checks Proposition 16: on each of 13,477 cells the supplied trial data give a strictly positive value at all vertices of the cell, in 128-bit integer arithmetic and again in exact rational arithmetic with exact square-root signs. The search program that proposes the cells is not trusted; only the two readers are.
- The stress files recompute values by exact matrix inversion, reject deliberate corruptions (16 for the small sizes, 24 for the paths, and for Section 6 65 altered partitions and 5 broken polynomial certificates), and confirm that every Python entry point refuses to run under `python -O`.
- `threshold.sh` checks Proposition 24 on 13,801 cells (21,717,056 vertices) in the same two ways, and Proposition 18 for 213 cones and the six-node ring (60 orderings in one program, all 720 in the other). `constants.py` checks the stated rational inequalities and identities of Section 6 exactly; for statements about intervals it checks spot values only.
- Everything else in the proof (Sections 2 to 6) is on paper. In particular the concavity argument that reduces Proposition 16 to the vertices of each cell, and the reductions that make these two finite statements sufficient, are not checked by the programs.

## Citation

Aditya Reddy Pullagurla, *Stars minimize total pairwise resistance on six or more nodes for cost exponents up to log(6/5)/log(10/7), a sharp uniform bound*, version 2, Zenodo, 2026-12-24, doi:10.5281/zenodo.25593502.
