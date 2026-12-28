# The Hikami and Ahlgren–Kim–Lovejoy q-series have strictly positive integer coefficients under the substitutions 1−q, 1/(1+q) and (1−q)/(1+q)

Aditya Reddy Pullagurla (decomposition.ai), 29 December 2026, doi:10.5281/zenodo.25725718. Preprint, not peer reviewed.

Goswami, Jha, Kim and Osburn (Math. Z. 304 (2023), Paper No. 57; arXiv:2204.02628v2, Conjecture 4.1, p. 15)
conjectured that, after the substitutions q → 1−q, q → 1/(1+q) and q → (1−q)/(1+q), two families of q-series
(torus knots, and Hikami's family) have strictly positive coefficients under all three, and the Ahlgren–Kim–Lovejoy
family under the last two (eight cases; they had proved the first substitution for that family). Chicharro Gordo (arXiv:2612.41011v1, Theorem 2.4) proved part (1),
for torus knots. This paper proves part (2), for Hikami's family X_m^(ℓ) (all m ≥ 1, 0 ≤ ℓ ≤ m−1, all three
substitutions), and part (3), for the Ahlgren–Kim–Lovejoy family G_k (all k ≥ 1, the substitutions 1/(1+q) and
(1−q)/(1+q)), with G_k as defined by Ahlgren, Kim and Lovejoy (the series behind Corollary 3.6 and Table 8 of
Goswami–Jha–Kim–Osburn; their Eq. (3.18) prints a different exponent). The 1−q case of part (2) also follows from
their Corollary 3.3 (see Section 1 of the paper). The proof extends the moment criterion of Chicharro Gordo and rests on the expansions at q = 1
proved by Hikami (2006) and by Ahlgren, Kim and Lovejoy (2019).

The general proofs are written on paper. The programs check the finite inequalities and coefficient tables listed
below in exact rational arithmetic (moment and ratio checks for j ≤ 10); they do not check the arguments on paper.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF) and `make_figure1.py`, which draws it.
- `verify/`: the two programs.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-29.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later, standard library only (the archived logs use Python 3.12.13). Redrawing Figure 1 needs matplotlib
(tested with 3.11.2). No network access is needed.

## How to verify

Run in `verify/`. Total time: under 2 seconds on one core of an Apple M5 Max.

| Command | Last line of output | Time |
|:---|:---|---:|
| `python3 -B micro_test.py --base` | `BASE_CASE_VERIFIED: X_1^(0) matches A022493/A138265/A289312 and G_1(1-q) (Ramanujan Entry 9.5.2) matches its direct q-multisum through degree 8` | under 1 s |
| `python3 -B micro_test.py` | `THEOREM2_VERIFIED: 162 exact AKL G_k coefficients (1 <= k <= 6, degrees 0..8, 3 substitutions) strictly positive; the 41 entries of Table 8 (k <= 5) agree` | under 1 s |
| `python3 -B verify_independent.py` | `INDEPENDENT_MULTISUM_VERIFIED: 567 Hikami and 162 AKL integer multisum coefficients match Bernoulli-Hurwitz L-values; 14/14 mutations rejected` | under 1 s |

| Program | What it checks |
|:---|:---|
| `micro_test.py --base` | the base cases X_1^(0) = F and G_1(1−q) through degree 8 |
| `micro_test.py` | a rational enclosure of π (width below 10⁻³³), Lemma 2(b) and the 1/3 dichotomy of Proposition 1(a) for 120 pairs (coefficients n ≤ 10), Proposition 1(b) for k ≤ 25, 1,200 + 250 moment inequalities of Lemma 3, and 729 coefficients (positive integers; the 121 of them listed in Tables 5, 6 and 8 of Goswami–Jha–Kim–Osburn agree with those tables) |
| `verify_independent.py` | the same 729 coefficients recomputed directly from the defining q-multisums, without trigonometric series or π, against Bernoulli-polynomial L-values; 14 mutations (including false hypotheses of Lemma 1 and an invalid parameter), all rejected |

`python3 -O` is refused by every program, and `python3 -B micro_test.py --mutate` must fail.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
