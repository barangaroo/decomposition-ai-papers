# Among trees of the same order, paths minimize homomorphisms into complete multipartite graphs with at most four distinct part sizes

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25716452. Preprint, not peer reviewed.

Galvin, Marmorino, McMillon, Nir and Redlich (arXiv:2512.23828v1, Problem 6.4, p. 31) ask whether every complete
multipartite graph H with at least three parts is Hoffman–London: for every n, does the path P_n have the fewest
homomorphisms into H among all trees on n vertices? The paper proves this when the part sizes take at most four
distinct values, with any number r ≥ 3 of parts, and also for three, four, five or six parts of arbitrary sizes and for
any number r ≥ 3 of parts when the largest part has at most a third of the vertices. In each case every non-path tree
has strictly more homomorphisms unless all parts have the same size. The results are proved for weighted proper
colourings with arbitrary positive real weights. The question remains open in general for seven or more parts
with at least five distinct sizes and a part with more than a third of the vertices, apart from lists covered by the
spectral condition of Theorem 5 or by the finite test of Theorem 6.

The reductions are proved in the paper. The finite part consists of polynomial inequalities whose nonzero
coefficients are all checked to be positive: 2,254 polynomials with 130,844,348 nonzero coefficients for the main theorem
and 5,436 more for three to six colours, each table by two separately written exact programs.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF), its LaTeX source and `make_figures.py`, which writes that source.
- `verify/`: the programs (listed in Section 10 of the paper).
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.12 with python-flint 0.9.0, SymPy 1.14.0 and NetworkX 3.7 (`pip install python-flint==0.9.0 sympy==1.14.0 networkx==3.7`).
No network access is needed. SageMath is optional (`direct.py` and `paths.py` can use it instead of python-flint; the archived logs use python-flint).

## How to verify

Run in `verify/`. Total time: under 35 minutes on one core of an Apple M5 Max (observed 16–26 minutes in five full runs, including the archived one; paths.py 6.5–12 minutes, groups.py 5.5–9.5 minutes, direct.py 1.5–3 minutes, the six-colour run of certify.py 1–2 minutes, every other program under 15 seconds); allow an hour or more on a slower machine.

| Command | Last line of output | Time |
|:---|:---|---:|
| `python3 -B three_signs.py` | `polynomial comparisons passed 137` | under 15 s |
| `python3 -B three_reconstruct.py` | `additional gluing checks 9` | under 15 s |
| `python3 -B four_signs.py` | `All 2910 signs, 2712060 nonzero coefficients, every nonzero coefficient positive.` | under 15 s |
| `python3 -B four_matrix.py` | `All 2910 signs confirmed by direct matrix recomputation.` | under 15 s |
| `python3 -B certify.py --parts 5` | `Sign tests passed 5 764 3482643` | under 15 s |
| `python3 -B certify.py --parts 6` | `Sign tests passed 6 1625 68584755` | 1–2 min |
| `python3 -B direct.py --flint 5 6` | `Direct recomputation confirmed every table for 5 and 6 colours.` | 1.5–3 min |
| `python3 -B variance.py` | `Discriminant identity: -4 disc(g) - 7164 has 17 positive coefficients in x, y.` | under 15 s |
| `python3 -B certify.py 1 2 3 4 5 6 7 8 9 100 150 10000` | `Sufficient conditions passed for all tree orders.` | under 15 s |
| `python3 -B fixed.py 1 2 3 4 5 6 7 8 9 100 150 10000` | `base order or spectral condition 4` | under 15 s |
| `python3 -B groups.py` | `All grouped tests confirmed for [2, 3, 4] distinct ordinary weights: coefficients and boundary points` | 5.5–9.5 min |
| `python3 -B paths.py` | `Path-series recomputation confirmed all tests for [2, 3, 4] distinct ordinary weights.` | 6.5–12 min |
| `python3 -B stress_three.py` | `three optimization refusals, two middle-coefficient mutants and two duplicated-endpoint mutants rejected` | under 15 s |
| `python3 -B stress_four.py` | `trees, independent-set checks, brute counts 436 3488 112` | under 15 s |
| `python3 -B stress_uniform.py` | `shapes, split sums, exhaustive colouring counts 436 4360 80` | under 15 s |
| `python3 -B stress_grouped.py` | `tree comparisons 1128 12` | under 15 s |
| `python3 -B stress.py` | `Stress checks passed.` | under 15 s |

| Program | What it checks |
|:---|:---|
| `three_signs.py`, `three_reconstruct.py` | the 137 polynomial tests for three colours (Theorem 3), two ways |
| `four_signs.py`, `four_matrix.py` | the 2,910 tests for four colours (Theorem 4), two ways |
| `certify.py --parts 5/6`, `direct.py --flint 5 6` | the tests for five and six colours (Theorem 2), two ways |
| `groups.py`, `paths.py` | the six calculations for at most four distinct weights (Theorem 1), two ways |
| `variance.py` | the discriminant identity of Lemma 17 |
| `certify.py`, `fixed.py` with twelve weights | Computational result 8, two ways |
| `stress_*.py`, `stress.py` | independent recomputation on all small trees, boundary cases, mutations and refusal of `python -O` |

The programs check the finite inequalities; they do not check the arguments on paper. All programs refuse to run with assertions disabled.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
