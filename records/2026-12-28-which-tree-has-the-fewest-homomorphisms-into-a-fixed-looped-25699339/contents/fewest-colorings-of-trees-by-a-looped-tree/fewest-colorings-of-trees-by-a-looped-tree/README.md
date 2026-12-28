# Which tree has the fewest homomorphisms into a fixed looped tree of depth three? An exact answer at every order

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25699339. Preprint, not peer reviewed.

Let H = T̂(400,3,800) be the target graph of Galvin, McMillon, Nir and Redlich (arXiv:2510.18770v1): a rooted
tree whose root has 400 children, each of those 3 children and each of those 800 children, with a loop at the
root. For every number of vertices n the paper determines the tree with the fewest homomorphisms into H
(H-colorings), every tree with fewer H-colorings than the path, and the largest integer d_H(n) ≤ n − 1 such that every
tree of diameter at most d_H(n) has at least as many H-colorings as the path (Problem 4.2 of that paper).

| Order n | Unique minimizer | d_H(n) |
|---|---|---|
| 1 ≤ n ≤ 6 | path | n − 1 |
| 7 | E₇ (one fork) | 4 |
| odd n ≥ 9 | D_n (two forks) | n − 4 |
| even 8 ≤ n ≤ 10864 | path | n − 1 |
| even n ≥ 10866 | D_n (two forks) | n − 4 |

A fork is a vertex with arms of lengths 1 and 2; D_n joins two forks by a path of length n − 7, and E_n (n ≥ 5) is a fork
with a third arm of length n − 4. Every tree other than P_n, E_n and D_n has at least 402065063319533201/401900468261728001 times as
many H-colorings as the path, with equality only for the nine-vertex tree with arms 1, 1, 2, 2, 2.

The reduction is proved in the paper. The finite part is a certificate of 338 rational vectors
(`verify/points.txt`) and 37,011 cover witnesses (`verify/weights.txt`), together with 6,904,327 strict
inequalities, checked by two separately written exact programs.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF), its LaTeX source and `make_figures.py`, which writes that source from the verified tree edges.
- `verify/`: the programs and the certificate.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later (standard library only), a C++17 compiler and GMP with its C++ interface `gmpxx`.
`run_independent.sh` uses `c++` and looks for GMP under `/opt/homebrew`; set `CXX` or `GMP_PREFIX` to override.
`stress.py` needs a POSIX system with the Python `resource` module.

## How to verify

Run in `verify/`. Total time: under two minutes in total on an Apple M5 Max (observed over several runs: verify.py 2.7–6.4 s, run_independent.sh 4.1–13 s including compilation, stress.py 14–35 s; the archived logs are one such run); allow several minutes on a slower machine.

| Command | Last line of output |
|---|---|
| `python3 -B verify.py` | `Strict separation at three, four and at least five leaves: 1750 1912680 4989897` |
| `sh run_independent.sh` | `1750, 1912680, 4989897 strict comparisons.` |
| `python3 -B stress.py` | `Five corruptions rejected by both programs and two false mathematical bounds rejected.` |

`verify.py` checks the eigenvalue enclosures, the path estimate, all small trees (89,053 trees with a marked
centroid through order 17), every row of the certificate, every strict comparison and the three special families
through order 11000. `independent.cpp` repeats the certificate check with different arithmetic, enumerates the
5,447 unrooted trees through order 14 and checks the three switch orders by a separate spectral argument.
`stress.py` computes the small seed counts from explicit edge lists, spot-checks the prescribed orderings at 23 orders by polynomial reduction, checks the equality case, and requires corrupted
certificates and two false bounds to be rejected. All programs refuse to run with assertions disabled.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
