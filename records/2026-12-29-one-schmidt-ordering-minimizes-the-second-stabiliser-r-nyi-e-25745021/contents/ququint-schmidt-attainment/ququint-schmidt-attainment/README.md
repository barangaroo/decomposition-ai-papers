# One Schmidt ordering minimizes the second stabiliser Rényi entropy for two five-level systems

Aditya Reddy Pullagurla, decomposition.ai, 29 December 2026. Archive [doi:10.5281/zenodo.25745021](https://doi.org/10.5281/zenodo.25745021).

For every pure state of two five-level systems this archive determines the minimum second stabiliser Rényi entropy over arbitrary local unitaries and describes every minimizer. The paper is `paper/ququint-schmidt-attainment.pdf`, with its source `paper/ququint-schmidt-attainment.md`. This file explains how to replay the computer-assisted parts. The checks cover the finite parts of Lemmas 4 and 5, the endpoint comparison and the ordering ties in Theorem 6. The passage from a general complex state to those checks is in the written proof.

## Setup

Start in the extracted directory containing this file. Confirm the manifest before running the checks.

```sh
shasum -a 256 -c SHA256SUMS
```

Linux systems can also use `sha256sum -c SHA256SUMS`. A tested environment uses CPython 3.12, NumPy 2.5.5 and python-flint 0.9.0. For example, use a virtual environment.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
```

The independent check and stress tests use only the Python standard library, a C++17 compiler supporting 128-bit integers and `-ftrapv`, and the Boost.Multiprecision headers. The compiler defaults to `c++`. To choose another, set the environment variable `CXX` to its executable path. On Debian or Ubuntu the packages are `g++` and `libboost-dev`. On macOS, Apple clang and Homebrew Boost work. No check requires a GPU, solver, internet connection or numerical optimization once dependencies are installed.

## Verification

```sh
python -B checks/verify.py --base
python -B checks/verify.py
python -B independent/recheck.py
python -B stress.py
```

Run without `-O` and with `PYTHONOPTIMIZE` unset. Any failed assertion, compiler error or nonzero exit means that run did not verify the result. There is no need to decompress the data by hand. No program reads a previous log as evidence.

* The base check uses amplitudes $(2,1,0,0,0)$, for which the normalized aligned purity is $353/625$. It also checks the spectral comparisons.
* The Python verifier compares the quadratic forms at all 495 gap monomials. It verifies each matrix and expands the octic by Weyl multiplication and reflection. It checks the 2045 coefficient orbits of all 420732 neutral monomials, including those with zero coefficient. The sign tests use arbitrary-precision integers. A fixed-width integer computation proposes triangular factors whose residuals are then checked exactly.
* The second verifier compiles a separate C++ program into a temporary directory. It uses simplex interpolation, polarization, principal determinants, the original 625 paired Weyl traces, all 230400 ordered pairs of projection indices and Schur complements with rigorous lower rounding. It imports no code from the Python verifier. Its driver converts the same three certificate files into an integer stream.
* The stress program checks 243 gap vectors, all 1545 bijections between nonempty subsets of equal size, six direct quantum examples and refusal of optimized Python. It also corrupts copies of the ordering, projection, Gram sign and identity data. Each corruption must be rejected at the intended assertion. To see one failure directly, run `python -B checks/verify.py --mutate`. Expect a nonzero exit with an ordering mismatch.

## Files

| File | Contents |
|---|---|
| `certificates/ordering.json` | 396 nonzero gap coefficients in equation (5) |
| `certificates/projection.json.gz` | Rank-360 projection on 480 coordinates, in the fifth cyclotomic field |
| `certificates/squares.json.gz` | Polynomial columns and six real Gram matrices in equation (9) |
| `checks/` | Exact Python verification |
| `independent/` | Independent C++ verification and Python decoder |
| `logs/` | Outputs recorded from fresh extraction |
| `paper/` | Paper (PDF and Markdown source), TeX template and build script |
| `paper/figures/` | Figure 1 and its drawing source |
| `PRIOR_WORK_SWEEP_2026-12-29.md` | Dated literature comparison |
| `LICENSE` | MIT for code, CC BY 4.0 for text |

Section 10 of the paper specifies the coefficient and matrix encodings. To rebuild the paper, use `bash paper/build.sh` with Pandoc 3.14 and Tectonic. The vector figure is included. Redrawing it with `python paper/figures/figure.py` requires matplotlib. Typesetting is optional and independent of certificate verification.
