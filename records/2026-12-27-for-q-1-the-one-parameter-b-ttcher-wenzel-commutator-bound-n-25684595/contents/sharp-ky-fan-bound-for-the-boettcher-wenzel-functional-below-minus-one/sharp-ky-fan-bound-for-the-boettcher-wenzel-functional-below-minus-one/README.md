# For q < −1, the one-parameter Böttcher–Wenzel commutator bound needs only the two largest singular values of either matrix

Aditya Reddy Pullagurla (decomposition.ai), 27 December 2026, doi:10.5281/zenodo.25684595. Preprint, not peer reviewed.

For complex n × n matrices A, B and real q let f_q(A,B) = Re⟨BA − AB, BA − qAB⟩ (Hilbert–Schmidt inner product)
and c(q) = (1 + q + √(2(1 + q²)))/2. The paper proves that for every q < −1, every n ≥ 2 and all A, B,

    f_q(A,B) ≤ c(q) · min{ S(A)‖B‖_F², ‖A‖_F² S(B) },   S(X) = s₁(X)² + s₂(X)²,

and that c(q) cannot be lowered. This answers Open question 2 of J. Nicolas, Hexagon preprint 2612.00073v1, (10.19).
The reduction to one 6 × 6 determinant is proved on paper; the sign of that determinant is proved by the exact integer
certificate in `verify/certificate.txt` (3,680 roots, 4,790 nodes). Cases of equality are not classified.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws the figures (needs matplotlib; not needed for verification).
- `verify/`: the programs and the certificate.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-27.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later with `python-flint` (`pip install python-flint`; tested with 0.9.0 under Python 3.12.13), a C++20
compiler (tested with Apple clang 21.0.0), GMP with its C++ interface `gmpxx` (tested with 6.3.0), and a 64-bit `long`
(checked at compile time). `run.sh` looks for
GMP headers in `/opt/homebrew` and `/usr/local`; otherwise put them on the compiler's search path. Set `PYTHON` to an
interpreter with `python-flint` if `python3` does not have it.

## How to verify

Run in `verify/` (for example `PYTHON=python3 bash run.sh check`). Total time: 7 to 17 minutes in total on one core of an Apple M5 Max, depending on machine load (observed: `run.sh check` 192 s to 523 s, `run.sh generate` 227 s to 438 s, `stress.py` 15 s to 33 s over several runs; the archived logs are runs of the final verifier sources from a fresh copy of the archive; allow up to half an hour on a slower machine).

| Command | Last line of output |
|---|---|
| `bash run.sh check` | `CHECK OK: certificate.txt accepted by the standalone checker on the second derivation` |
| `bash run.sh generate` | `GENERATE OK: both derivations agree and the generator reproduces certificate.txt byte for byte` |
| `"${PYTHON:-python3}" stress.py` | `STRESS OK: bound confirmed exactly for every partner in 30 cases (27 explicit matrices), equality pair exact in 24 cases, 12 mutations rejected, 4 -O refusals` |

`run.sh check` is the proof of Computational result 5 of the paper: a second, separately written expansion of the
determinant (`independent.py`) feeds the standalone checker (`witness_check.cpp`), which rebuilds every coefficient array
itself and checks every instruction of the certificate in integer arithmetic. `run.sh generate` runs the first expansion
(`polynomial.py`), checks that both expansions give the same 47,438 terms, and regenerates the certificate byte for byte
with `positive.cpp`. `stress.py` checks the first inequality of the theorem, for every partner B, at 30 fixed pairs (A, t) (27 distinct
matrices A) in exact arithmetic, checks the
boundary cases, and requires 12 deliberate corruptions to be rejected. The programs check the finite computation;
the reduction to it (Lemmas 2–4 of the paper) is proved on paper.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
