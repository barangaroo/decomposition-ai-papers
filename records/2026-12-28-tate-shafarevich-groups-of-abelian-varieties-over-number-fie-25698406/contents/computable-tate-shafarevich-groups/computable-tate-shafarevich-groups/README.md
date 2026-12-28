# Tate–Shafarevich groups of abelian varieties over number fields are computable, assuming OpenAI's finiteness preprint, its inputs and an audit of its constants

Aditya Reddy Pullagurla (decomposition.ai), 28 December 2026, doi:10.5281/zenodo.25698406. Preprint, not peer reviewed.

For an abelian variety A over a number field K, the paper gives an algorithm that computes an integer B(A/K) such that
Ш(A/K)[ℓ] = 0 for every prime ℓ > B(A/K), and then the invariant factors of Ш(A/K). It assumes Hypothesis H: the
statements of two OpenAI preprints of 19 December 2026 ([OF] on finiteness of Ш, [OS] on symmetric powers), at commit
0364b3e of github.com/openai/math and at the source lines listed in Appendix F of the paper, together with the three
further OpenAI preprints on which [OF] relies. None of these is peer reviewed, and the paper does not prove them.
It also assumes Hypothesis E: the effectivity audit of Appendices A–D, which bounds every outer threshold that the
proof uses from those preprints by explicit expressions. Hypothesis E has not been independently verified; if the thresholds are computable
but not bounded as there, the argument shows only that such an algorithm exists. The bound is doubly exponential and of no
practical use. As a check at an exceptional prime the paper computes Ш of three genus-two Jacobians: trivial,
(ℤ/4)², (ℤ/10)², the last two under the Birch and Swinnerton-Dyer formula for two elliptic curves of rank two.

The programs check selected finite steps and the final arithmetic; they do not implement the general algorithm.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws the figures (needs matplotlib; not needed for verification).
- `verify/`: the programs.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-28.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3 with the package `z3-solver` (tested with Python 3.15.3), and SageMath (tested with 10.10). Set `SAGE_PYTHON`
to a Python interpreter that imports `sage.all`, or put `sage` on the path. Everything runs offline.

## How to verify

Run in `verify/`. Total time: about half a minute on one core of an Apple M5 Max (observed 30 to 33 s for `stress.py --elliptic` from a fresh copy of the archive, see `logs/stress.log`, and under 1 s for `test_floors.py`; the first run on a machine can take longer while SageMath starts; allow 10 minutes on a slower machine).

| Command | Last line of output |
|---|---|
| `python3 -B stress.py --elliptic` | `STRESS OK: all direct and independent checks passed, every mutation was rejected, elliptic inputs reproduced` |
| `python3 -B test_floors.py` | `All floor certificates accepted. Growing terms and corrupt floor rejected.` |

`stress.py` runs each direct check (`split.py`, `ramification.py`, `endpoint.py`) with its base case and a mutation that
must fail, the independent checks (`check_split.py`, `check_ramification.py` in Sage, `check_endpoint.py` with Z3) and
damaged copies of them, `test_schedule.py` (which pins the constants of `bound.py` to the paper's formulas) and a
damaged copy of `bound.py`, the elliptic inputs (`pilot.py` in Sage, `check_twists.py` with `check_bases.py` in exact
rationals) and the `python -O` refusals: 8 mutations rejected, 7 refusals. `test_floors.py` tests the
threshold certificates of `floors.py`. `bound.py` computes the final bound from certified inputs and is not run by
itself. Section 5 of the paper says what each program checks and what it does not.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
