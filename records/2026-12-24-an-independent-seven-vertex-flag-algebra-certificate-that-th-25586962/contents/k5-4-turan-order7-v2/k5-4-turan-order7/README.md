# An independent seven-vertex flag-algebra certificate that the Turán density of the complete 4-graph on five vertices is below 0.69888 (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). Version 2, 24 December 2026. Zenodo DOI 10.5281/zenodo.25586962
(version 1: 10.5281/zenodo.24832680). Preprint, not peer reviewed.

## What this is

Data and verification code for the paper in `paper/` (Markdown source and PDF). The paper proves

    pi(K_5^(4)) <= 880588589950229/1260000000000000 < 2184/3125 = 0.69888,

so t(5,4) = 1 - pi(K_5^(4)) >= 941/3125. Giraud's construction gives the lower bound 11/16 = 0.6875.

This is not the best known upper bound. B. Mérola Corrêa's Zenodo record of 8 October 2026
(doi:10.5281/zenodo.23245169) gives a seven-vertex flag-algebra certificate with exact rational
entries and separately written checking programs for pi(K_5^(4)) < 0.691600, smaller than ours
by 0.00728; the preprint in that record also shows that no plain seven-vertex certificate (a class that contains
ours) proves a bound below 0.6915987. We have not run the record's checking programs. Section 2 and
Tables 1 and 2 of the paper give the sources and dates. This record is kept as a second, weaker
certificate of the same kind, found and checked separately.

Version 2 corrects version 1, which said that the strongest earlier bound we had found was
751/1020 ~ 0.736275 and called 0.69888 an improvement; its search missed Mérola Corrêa's record.
Version 2 adds Figure 1, Tables 1 and 2, the stress file `verify/stress.py`, a fresh replay, and
a two-line guard in each Python verifier that refuses to run under `python3 -O`. Theorem 1, its
proof, the certificate and the C++ programs are unchanged.

The proof has two parts: an averaging lemma proved on paper (paper, Section 3; not formalised) and
a finite check over all 3,908,438 isomorphism classes of K_5^(4)-free 4-graphs on 7 vertices, done
by the code here in exact integer arithmetic.

## Contents

- `data/K54_turan_order7_certificate.json`: the order-7 flag-algebra certificate. Integers only: 162
  factor vectors over 7 blocks (dimensions 2, 23, 1024, 960, 904, 854, 809), `factor_scale = 1000000`,
  `comb_denom = 2520`, bound 698880/1000000.
- `verify/verify_k54_exact.cpp`: C++17 program (128-bit integers, no floating point). Enumerates the
  K_5^(4)-free 4-graphs on 6 and 7 vertices up to isomorphism, checks the orbit count 19,199,206,747,
  and evaluates the certificate's function on every class.
- `verify/independent_cleanroom_verifier.py`: the author's harness for the program above (the file
  name is historical). Static check for floating-point code, `-Wall -Wextra -Werror` build, `nm -u`
  check for `libm`, integer-only JSON parsing, the full scan, exact `fractions.Fraction` cross-check
  over all 5040 vertex orderings on 8 graphs, and 6 corrupted certificates that must be rejected.
- `verify/cleanroom_verify_k54.cpp`: a second verifier written separately with no shared code.
  Counts labelled K_5^(4)-free 4-graphs on [7] by brute force over all 2^35 edge sets, uses a
  different enumeration and canonical form, recomputes flag indices and group actions, evaluates
  all classes, and does literal 5040-ordering checks on 120 graphs.
- `verify/cleanroom_tamper_k54.py`: 10 corrupted certificates (including the exact maximum with
  numerator minus 1); both C++ programs must reject each. It also prints the difference from
  751/1020, which is arithmetic only, not a comparison with the best known bound.
- Note on printed messages: the harness and the tamper script are unchanged from version 1, and some
  of their messages still frame version 1's comparison with 751/1020 (the harness heading
  "INDEPENDENT CLEAN-ROOM VERIFIER", "< 751/1020" in its Stage 2 line, and its assertion message
  "Bound does not improve Sidorenko/Markstrom 751/1020!"). The arithmetic is correct, but 751/1020 is
  not the best known bound: see Section 2 of the paper. These messages appear in `logs/`.
- `verify/stress.py`: tries to break the result by other routes (block structure and flag counts by
  brute force, six-vertex counts by Burnside's lemma, integer-overflow bound, exact position among
  the bounds of Tables 1 and 2, the identities of the averaging lemma on small random host graphs),
  rejects 12 mutations, and compiles and runs both C++ programs again to assert that they report
  the same maximum 1761177179900458 (exact-bound test: the exact maximum passes, one less fails).
  Python standard library and clang++.
- `run_all.sh`: runs the four stages and writes `logs/`.
- `paper/`: the paper (Markdown source, PDF, and `figures/make_fig1.py`, which draws Figure 1).
- `PRIOR_WORK_SWEEP_2026-12-24.md`: the dated literature search of version 2.
- `logs/`: output of a run from an unpacked copy of this archive (see below).
- `SHA256SUMS`: checksums of every other file.
- `LICENSE`: CC BY 4.0 for text, MIT for code and data.

## How to verify

Requirements: `clang++` with C++17 and `__int128` support, `nm`, `python3` (3.9 or later,
standard library only, assertions enabled; the Python scripts refuse `python3 -O`).

    shasum -a 256 -c SHA256SUMS
    bash run_all.sh            # THREADS=12 by default; set THREADS=N to change

Expected: both C++ programs print `n_violators=0` and `max_phi_int=1761177179900458`; all 6 and
all 10 corrupted certificates are rejected; the stress file ends with
`stress checks done: 12 mutations rejected`; the last line is

    ALL FOUR STAGES EXITED WITH STATUS 0

which is printed only if every stage exits with status 0 (`set -euo pipefail`). Each stage's own
success line (for example `ALL VERIFICATION CHECKS PASSED ...` from the harness) is printed only
after its assertions hold.

On an Apple M5 Max (macOS 27.2.1) with 12 threads (Apple clang 21.0.0, Python 3.15.3), from a fresh unpack on
24 December 2026: stage 1 16.6 s, stage 2 12.5 s (including compilation), stage 3 42.0 s,
stage 4 27.7 s. In the archived logs the millisecond timings printed by the C++ programs
are replaced by `<ms>`, so that a rerun can be compared with them line by line.

## What is not checked by the code

The averaging lemma (paper, Section 3) that turns the finite inequality into a bound on the Turán
density, and the existence of the limit; the stress file tests the identities used in that proof
on small host graphs only. The numerical search that produced the certificate is not included;
only the integer certificate is checked.

## Notes

Text and code were produced with substantial help from AI systems; the author directed the work.
