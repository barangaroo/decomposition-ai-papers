# An order-7 flag-algebra upper bound on the Turán density of K₅⁽⁴⁾: π(K₅⁽⁴⁾) < 0.69888 (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-04. DOI: 10.5281/zenodo.24832680. Preprint, not peer reviewed.

## What this is

Data and verification code for the paper in `paper/` (Markdown source and PDF). The paper proves

    pi(K_5^(4)) <= 880588589950229/1260000000000000 < 2184/3125 = 0.69888,

so t(5,4) = 1 - pi(K_5^(4)) >= 941/3125. This is an upper bound only; Giraud's construction gives the lower bound 11/16 = 0.6875. The strongest earlier upper bound we found is 751/1020 ~ 0.736275 (Sidorenko, arXiv:2009.12955v2, Section 2, from Markström's T(17,5,4) >= 627). The difference is 23839/637500 ~ 0.037395.

The proof has two parts: an averaging lemma proved on paper (paper, Section 3; not formalised) and a finite check over all 3,908,438 isomorphism classes of K_5^(4)-free 4-graphs on 7 vertices, done by the code here in exact integer arithmetic.

## Contents

- `data/K54_turan_order7_certificate.json`: the order-7 flag-algebra certificate. Integers only: 162 factor vectors over 7 blocks (dimensions 2, 23, 1024, 960, 904, 854, 809), `factor_scale = 1000000`, `comb_denom = 2520`, bound 698880/1000000.
- `verify/verify_k54_exact.cpp`: C++17 program (128-bit integers, no floating point). Enumerates the K_5^(4)-free 4-graphs on 6 and 7 vertices up to isomorphism, checks the orbit count 19,199,206,747, and evaluates the certificate's functional on every class.
- `verify/independent_cleanroom_verifier.py`: the author's harness for the program above (the file name is historical). Static check for floating-point code, `-Wall -Wextra -Werror` build, `nm -u` check for `libm`, integer-only JSON parsing, the full scan, exact `fractions.Fraction` cross-check over all 5040 vertex orderings on 8 graphs, and 6 corrupted certificates that must be rejected.
- `verify/cleanroom_verify_k54.cpp`: a second verifier written separately with no shared code. Counts labelled K_5^(4)-free 4-graphs on [7] by brute force over all 2^35 edge sets, uses a different enumeration and canonical form, recomputes flag indices and group actions, evaluates all classes, and does literal 5040-ordering checks on 120 graphs.
- `verify/cleanroom_tamper_k54.py`: 10 corrupted certificates (including the exact maximum with numerator minus 1); both C++ programs must reject each. Packaging change: absolute paths replaced by paths relative to the script.
- `run_all.sh`: runs the three stages and writes `logs/`.
- `logs/`: output of a run from an unpacked copy of this archive.
- `LICENSE`: CC BY 4.0 for text, MIT for code and data.

## How to verify

Requirements: `clang++` with C++17 and `__int128` support, `nm`, `python3` (3.9 or later, standard library only). No other dependencies.

    bash run_all.sh            # THREADS=12 by default; set THREADS=N to change

Expected: both C++ programs print `n_violators=0` and `max_phi_int=1761177179900458`; all 6 and all 10 corrupted certificates are rejected; the last line is

    ALL THREE STAGES EXITED WITH STATUS 0

which is printed only if every stage exits with status 0 (`set -euo pipefail`). Each stage's own success line (for example `ALL VERIFICATION CHECKS PASSED ...` from the harness) is printed only after its assertions hold.

Runtime on Apple M5 Max (18 cores, 128 GiB RAM, Apple clang 21.0.0, Python 3.9.6), 12 threads: stage 1 about 21 s, stage 2 about 15 s (8.9 s for the 2^35 brute-force count), stage 3 about 54 s; total about 91 s.

## What is not checked by the code

The averaging lemma (paper, Section 3) that turns the finite inequality into a bound on the Turán density, and the existence of the limit. The numerical search that produced the certificate is not included; only the integer certificate is checked.

Note: the Python checks rely on `assert`; do not run them with `python -O`.
