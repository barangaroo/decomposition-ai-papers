# Five-part Borsuk partitions in R^4 for squared circumradius at most 773/2500, and further five-part criteria (computer-assisted)

Aditya Reddy Pullagurla (Independent researcher, Sydney, Australia; ORCID 0009-0005-2870-4637), 2026-12-05.
Zenodo record 24829824. Preprint, not peer reviewed. Start with `paper/borsuk-4d-low-radius.pdf`.

## What is claimed

Part I. Theorem 1. Every bounded set K in R^4 of diameter 1 that lies in a closed ball of squared radius
r <= 773/2500 = 0.3092 can be partitioned into 5 sets of diameter strictly less than 1.
Computer-assisted: the geometric reductions are proved in the paper (not formalised); a finite inequality
over a 12-dimensional parameter box is certified by `data/cert_r3092.txt` and accepted by three verifiers.

Part II (each with its own hypothesis; K has diameter 1; "five parts" = partition into 5 sets of diameter < 1):

- Theorem 4 (proof): (k+1)R^2 + dist(c,L)^2 <= rho^2 + k D^2/2 for a compact set within distance rho of a
  k-flat L; so a diameter-1 set in a radius-1/2 cylinder has R^2 <= 3/8 (sharp), with an equality description.
- Theorem 5 (two programs): such a set in R^4 with R^2 = 3/8 is covered by five balls of squared radius <= 24999/100000.
  Corollary 6: the same with five balls of radius < 1/2 for R^2 >= 3/8 - eps (eps not explicit).
- Theorem 7 (two programs): sets containing the ten edge midpoints of a regular 4-simplex (diameter 1),
  or meeting their 1/100-neighbourhoods, have five parts.
- Corollary 8 (follows from Theorem 11; a second proof uses Lemma 9, two programs per step): five
  regular-simplex contacts on the circumsphere and squared circumradius >= 8/25 give five parts.
- Theorem 10 (one archived program): five points of the closed convex hull with all ten distances in one
  of twelve tabulated intervals (e.g. all >= 0.947) give five parts.
- Theorem 11 (inner region two programs, outer region one): a regular 4-simplex of edge >= 12649*sqrt(2)/20000
  in the closed convex hull gives five parts.
- Theorem 12 (proof): every placement in R^4, with all mutual distances <= 1, of a graph with no equivariant
  map from its box complex to S^4 (e.g. topologically 6-chromatic) has an edge of length <= sqrt(2/3); sharp.
- Proposition 13 (proof; attainment checked exactly for n <= 8): sharp bound on the third-largest smallest-enclosing-ball radius
  after deleting one of n points.

Not claimed: anything for 773/2500 < r <= 2/5 without the extra hypotheses above; whether b_4 = 5.
Strongest published bound for all sets: b_4 <= 6 (Chalmers, arXiv:2611.17375v1; Tolmachev, arXiv:2611.16775v1).

## Contents

| Path | What it is |
|---|---|
| `paper/` | paper (Markdown source and PDF) |
| `data/cert_r3092.txt` | Part I certificate at r = 773/2500 (61,003 tree nodes) |
| `data/cert_r3090.txt` | certificate at r = 309/1000 (not needed for Theorem 1) |
| `verify/verify_3phase_exact.c` | C99 integer verifier (no floating point, no libm) |
| `verify/verify_independent_exact.py` | standard-library Python verifier; Bareiss minors; ignores the stored Cholesky factor |
| `verify/cleanroom/cleanroom_verify_cert_c99.c` | separately written C99 verifier |
| `verify/cleanroom/cleanroom_tamper_test.py` | eight file-level tampers that must be rejected |
| `verify/cleanroom/cleanroom_verify_borsuk_math.py` | SymPy/mpmath re-derivation of the identities in Section 3.1 (needs `sympy`, `mpmath`) |
| `verify/run_all.sh` | runs all Part I checks |
| `supplement/cylinder/` | Theorem 5: `cylinder_join.py`, `join_referee.py` (separately written), `JOIN-CENTERS.txt` (the centres) |
| `supplement/midpoints/` | Theorem 7 and the second proof of Corollary 8: `check.py`, `replay.cpp` (separately written), `missing_anchor.py`, `replay_missing.py` (separately written) |
| `supplement/regular_contact/` | Lemma 9: `threshold_check.py`, `threshold_replay.py` (separately written, r >= 321/1000) |
| `supplement/five_anchors/` | Theorems 10, 11: `check.py`, `spikes.py`, `replay_low.py`, `missing_anchor_360.py`, `example.py` (illustrative) |
| `supplement/graph_width/check.py` | Theorem 12: exact constants and the extremal Gram matrix |
| `supplement/deletion_radius/attainment_check.py` | Proposition 13: exact attainment for n = 4..8 |
| `supplement/run_supplement.sh` | runs all Part II checks and four mutation tests |
| `generator/` | the untrusted program that produced the Part I certificates (needs numpy, cvxpy, Clarabel); not needed to check them |
| `logs/` | output of both runners on a fresh unzip of this archive |

## How to verify

From the archive root:

```
bash verify/run_all.sh              # Part I: clang + Python 3 standard library only
bash verify/run_all.sh --symbolic   # also the SymPy/mpmath step (PYTHON_SYMBOLIC=<python with sympy>)
bash supplement/run_supplement.sh   # Part II: Python 3 standard library + clang++ (C++17)
```

Expected last lines: `ALL STEPS EXITED 0` and `SUPPLEMENT: ALL STEPS EXITED 0`. Each step stops the script on
failure. Runtimes on an Apple M5 Max are in the logs and in Section 9 of the paper (Part I about 7 minutes,
Part II under one minute).

The Part I verifiers check the finite inequalities; the prose arguments (cone partition, active-support
analysis, Lemmas 1 and 2, Haar-measure step) are in Section 3 of the paper. The Part II programs check the finite
covering and polytope statements; the reductions to them are in Sections 4 to 8. Python programs in
`supplement/` must be run with assertions enabled (no `-O`). Two of them (`midpoints/check.py`,
`five_anchors/spikes.py`) use floating point only to propose a supporting normal, which is then checked and
used in exact integer arithmetic.

Program output lines such as "PASS" or "CERTIFIED" are printed after their assertions succeed; they are not
claims beyond the theorems of the paper.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`.

## AI disclosure

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI
ChatGPT); the author directed the work.
