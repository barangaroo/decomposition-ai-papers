# Near-minimizers of the even functional Mahler inequality are linearly L¹-close to extremizers, with sharp exponent

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026 · doi:10.5281/zenodo.25707626. Preprint, not peer reviewed.

Let f be an even convex function on R^n, possibly taking the value +∞, with 0 < ∫e^(−f) < ∞, let f* be its
Legendre transform, M = ∫e^(−f) ∫e^(−f*) and δ = 1 − (4^n/M)^(1/2). For a potential f write ρ_f = e^(−f)/∫e^(−f)
and Δ(f) for the mean of f(x) − 2f(x/2) + f(0) under ρ_f (the mean midpoint gap). The paper proves (Theorem 1):
for every n there is a finite constant C_n such that, for some extremizer h (in suitable linear coordinates
h(u,v) = ‖u‖_H + ι_K(v), where H and K are Hanner bodies, i.e. invertible linear images of polytopes built from
symmetric intervals by direct products and polars, and either factor may be absent),

    Δ(f) + Δ(f*) + ‖ρ_f − ρ_h‖₁ + ‖ρ_f* − ρ_h*‖₁ ≤ C_n δ.

The power of δ cannot be increased (Proposition 8). Corollary 7 bounds the sum of the two logarithmic inclusion
distances of the lifted bodies {(x,s): f(x) − f(0) + |s| ≤ 1} of f and f* from those of h and h* above by C_n δ, and,
for every extremizer, below by c_n δ; the lower bound is for the sum, and neither distance alone controls δ.
Potentials are replaced by their lower semicontinuous closures (a change on a null set that leaves f* unchanged);
adding a constant to f changes none of these quantities. This answers the question after Theorem 2 of W. Aquila's manuscript of 25 December 2026, which proved the
same bound for the gaps with δ^(1/2) in place of δ. The constant C_n is not evaluated.

The proof is written on paper. The programs in `verify/` check, in exact rational arithmetic, identities and
examples used in the proof (Computational result 9 and Section 4 of the paper); they do not check the proof.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws the figures (needs matplotlib; not needed for verification).
- `verify/`: the three programs.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later with its standard library only (tested with Python 3.15.3).

## How to verify

Run in `verify/`. Total time: under 5 s in total on one core of an Apple M5 Max with Python 3.15.3 (observed in our runs, depending on machine load: at most 0.1 s each for `check.py` and `verify.py`, and 0.46–1.2 s for `stress.py`).

| Command | Last line of output |
|---|---|
| `python3 -B check.py` | `Centered kernels and gamma mixtures for 90 splits. 720 exact lift products.` |
| `python3 -B verify.py` | `Polynomial integration and gamma ratios checked for 90 splits and 720 lifts.` |
| `python3 -B stress.py` | `Checked 10 paired inclusions with sharp dilation for the selected models.` |

`check.py` and `verify.py` are two separately written exact checks of Computational result 9 (normalizing
constants of the lifted bodies, the cancellation of first-order terms in the paired kernels, and the gamma
mixtures) for all 90 ordered splits k + l = n with 1 ≤ n ≤ 12 and 720 lifted products with 1 ≤ m ≤ 8.
`stress.py` requires 8 deliberately corrupted runs of the two programs to fail by assertion, requires both to
refuse `python -O`, and checks exactly a two-dimensional polygon example (147 evaluations), a shrinking layer
(7 cases), 270 tail integrals by two substitutions, and the lifted-body fit of the one-dimensional example
of Proposition 8 (10 values, 120 vertices checked against the defining inequalities). It also imports both programs
and checks that they ran exactly the 90 splits and 720 cases with m = 1, …, 8 and the expected 156 and 234
inverse-moment tests, whose 390 values it recomputes (78 by factorials, 312 by closed-form rationals). Corrupting
these cases or values makes it fail; suppressing an assertion while the value stays correct is not detected. Every program stops with an error under `python -O`.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
