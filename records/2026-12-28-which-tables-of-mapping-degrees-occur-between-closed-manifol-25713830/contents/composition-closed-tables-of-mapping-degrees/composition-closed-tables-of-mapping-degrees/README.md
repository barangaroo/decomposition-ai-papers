# Which tables of mapping degrees occur between closed manifolds? Program-listed tables occur exactly when they obey the constant-map, identity and composition conditions

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25713830. Preprint, not peer reviewed.

Theorem. For closed connected oriented manifolds M, N of the same positive dimension let D(M,N) be the set of degrees of all continuous maps M → N. A finite table (S_ij) of computably enumerable sets of integers equals the table (D(M_i, M_j)) for some smooth closed connected oriented manifolds M_i of dimension 17 (or any n ≥ 17 with n ≡ 1 mod 4), simultaneously for all ordered pairs, if and only if 0 ∈ S_ij, 1 ∈ S_ii and S_ij·S_jk ⊆ S_ik for all i, j, k. The manifolds can share their fundamental group and integral homology groups. The same holds for countable tables listed by one program. For arbitrary countable tables the paper gives the exact criterion (0 in every entry together with a condition on enumerable families of regular languages, valid over any computable monoid) and shows by a halting-problem example that decidability of each entry is not enough when the diagonal sets differ. Special cases answer Questions 11.4, 11.7 and the first part of 11.6 of D. Ganz (Hexagon 2612.04005v1) in these dimensions: one source manifold realizes every computably enumerable set containing 0, one list of targets admits every finite tuple of such sets from one source, and every computably enumerable multiplicative submonoid of the integers containing 0 is the set of self-map degrees of a closed manifold.

## Contents

- `paper/`: the paper (PDF and Markdown source), the script that writes the TikZ source of Figure 1 (standard library; the TikZ file is compiled with tectonic), and a Pandoc filter.
- `verify/`: the programs. Python 3.10 or later, standard library only.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under 30 seconds on an Apple Silicon Mac (single thread each; observed times are in the logs).

| Command | Last line printed after its checks pass |
|---|---|
| `python3 -B check.py --base` | `Identities, both cancellations and distinct inverse letters passed.` |
| `python3 -B check.py` | `42129 path comparisons including 582 integral rows passed.` |
| `python3 -B verify.py` | `Cancelling-pair insertion and rational rows agree on all 42129 choices, with 582 accepted.` |
| `python3 -B guard.py --base` | `The single excursion is safe until a nontrivial loop is admitted.` |
| `python3 -B guard.py` | `163840 saturation comparisons passed. Safe counts [1046, 1070, 1088, 4592, 32768].` |
| `python3 -B guard_verify.py` | `Graph reachability in all 163840 cases gave counts [1046, 1070, 1088, 4592, 32768].` |
| `python3 -B stress.py` | `Stopping-time cutoffs and dimension inequalities passed.` |

`check.py` implements the path encoding of Theorem 5 with integer matrices and powers of five and compares the integrality test with free cancellation and directed traversal on 42,129 cases (582 accepted) for a four-arrow test graph. `verify.py`, written separately, repeats this with rational row vectors and generated witnesses, and checks the exact denominators (6) for 39,365 reduced words. `guard.py` and `guard_verify.py` check the one-vertex extension test (2) of Theorem 2 in a finite model (value sets in the cyclic group of order 3) on 163,840 proposals by two different methods. `stress.py` reruns the six ordinary commands and requires their final lines, requires every program to refuse `python3 -O`, requires four deliberately wrong versions (`--mutate`) to fail their assertions, and checks letter transitions modulo 5, finite character sums, the dimension inequalities and bounded stopping times. The programs check finite instances only; the theorems, including every infinite construction and all of the topology, rest on the proofs in the paper.

## Licence

Text and figures: CC BY 4.0. Code (`verify/`, `paper/figures/make_figures.py`, `paper/wrap_code.lua`): MIT (see `LICENSE`).
