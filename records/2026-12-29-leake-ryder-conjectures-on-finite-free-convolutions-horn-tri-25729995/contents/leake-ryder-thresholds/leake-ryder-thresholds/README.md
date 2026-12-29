# Leake–Ryder conjectures on finite free convolutions: Horn triples are necessary exactly up to degree three, multiaffine inclusion exactly up to two variables

Aditya Reddy Pullagurla (decomposition.ai), 29 December 2026, doi:10.5281/zenodo.25729995. Preprint, not peer reviewed.

Leake and Ryder (arXiv:1811.06382v1) posed conjectures about root inequalities for finite free convolutions.
Conjecture 2.4 says that every valid 4-tuple of root indices for three real-rooted polynomials comes from a Horn
triple. This paper proves it in degrees 1, 2 and 3 and refutes it in every degree n ≥ 4 with an explicit 4-tuple, whose
validity follows quickly from Leake and Ryder's own majorization corollary (Corollary 1.8); the point is that it is
not a Horn triple.
For Conjecture 3.5 (a Minkowski-sum inclusion of "above the roots" sets) for real-stable multiaffine polynomials, it proves the
inclusion in one and two variables and gives a counterexample with a rational certificate in every number n ≥ 3 of
variables. A three-variable counterexample to Conjecture 3.5 was given earlier by Z. He (doi:10.5281/zenodo.24859650,
5 December 2026; the Zenodo page now returns HTTP 410); our three-variable example is different and certified in
exact rational arithmetic.

The proofs are written in the paper. The programs check the polynomial identities, certificates and finite
instances in exact rational arithmetic; they do not check the arguments on paper.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF) and `make_figure1.py`, which draws it.
- `verify/`: the two programs.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-29.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later, standard library only. Redrawing Figure 1 needs NumPy and matplotlib. No network access is needed.

## How to verify

Run in `verify/`. Total time: under 2 seconds on one core of an Apple M5 Max.

| Command | Last line of output | Time |
|:---|:---|---:|
| `python3 -B micro_test.py --base` | `BASE_CASE_OK: ...` (Conjecture 2.4 for n ≤ 3; Conjecture 3.5 for γ = (1), (1,1)) | under 1 s |
| `python3 -B micro_test.py` | `CANDIDATE_OK: ...` (n ≥ 4 and n ≥ 3 certificates) | under 1 s |
| `python3 -B verify_independent.py` | `INDEPENDENT_VERIFICATION_COMPLETE: ...` (17/17 mutations killed) | under 1 s |

`python3 -O` is refused by every program, and `python3 -B micro_test.py --mutate` must fail.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
