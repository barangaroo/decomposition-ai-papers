# Eight least-squares updates from a structured start with prescribed ties fit perturbed rank-r tensors exactly at the least exact width 2r−1, r≥16

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25598124. Preprint, not peer reviewed.

## What this archive contains

Alternating least squares (ALS) fits k rank-one terms to a three-way tensor by replacing one whole factor matrix at a time with a least-squares minimizer. For tensors whose r factors are arbitrary real n×r matrices plus independent Gaussian perturbations, no exact decomposition with entries computed from the tensor by field operations has fewer than 2r−1 terms. The paper proves:

- **Theorem 1.** For r = 8, 11, 13, 14 and every r ≥ 16 (n ≥ r), eight whole-mode least-squares updates at width 2r−1, in the order X, Y, X, Y, X, Y, X, Z, from a structured rank-deficient start and with a prescribed tie rule, fit the tensor exactly, almost surely over the perturbation, with conditional success probability one for independent atomless tape entries and at least 3/4 for polynomially many fair bits (a very large polynomial number).
- **Theorem 2.** For every r ≥ 6, at most ten such updates suffice.

Every update minimizes the squared residual over its whole factor matrix; ties are broken using only the current affine set of minimizers, the step number and a random tape drawn before the input. The cost is polynomial in field operations and comparisons, and in bit operations on rational input.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper. Figure 1 is TikZ code inside the LaTeX file. |
| `verify/alg_eight.py`, `verify/alg_current.py` | Exact rational implementation of both schedules (python-flint). |
| `verify/instances.py`, `verify/exact.py` | Small deterministic instances; exact Fraction linear algebra. |
| `verify/check_trajectory.py` | Independent full-tensor checks of five runs (r = 8, 11, 13 eight updates; ten-update schedule at r = 6, shortened to eight updates, and at r = 7, all ten): whole-mode normal equations, exact final fit, displacement ranks, and (except r = 7) invariance of each choice under data invisible to the affine set. |
| `verify/check_algebra.py` | Every integer side condition for r ≤ 100000, the exact range of the eight-update schedule, completion identities, chain ranks. |
| `verify/stress.py` | 8 mutations that must be rejected, and boundary cases. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 with python-flint. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_trajectory.py
python3 check_algebra.py
python3 stress.py
```

On the development machine these take about 130, 25 and 1 seconds. Their last lines, printed only after all assertions hold, are

```
trajectory checks passed: 5 instances (r = 8, 11, 13, 6, 7)
algebra checks passed: schedule conditions to r = 100000, 8 completion cases, 33 chain-rank cases
stress: 8 mutations rejected, boundary cases pass
```

## What is not checked by code

The theorems are proved in the paper. The programs run the schedules on fixed small integer instances with a small tape (not draws from the smoothed model) and check finitely many identities and side conditions; they do not check the genericity arguments or the probability bound.
