# Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 15 and 20 (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai). Version 3 (prior-work correction), 24 December 2026.
Zenodo DOI: 10.5281/zenodo.25597824 (version 1: 10.5281/zenodo.24763658; version 2: 10.5281/zenodo.24768593). Preprint, not peer reviewed.

## Correction (version 3)

Several bounds of this note are not the best known bounds.

- All convex bodies, d = 5..8: T. Tanaka's GitHub repository
  https://github.com/truth-mines/hadwiger-covering-bounds (first commit c6531a0, 3 December 2026 at 09:51 UTC, about
  eleven hours after version 1 of this note appeared on Zenodo) states H_5 <= 496,
  H_6 <= 1,319, H_7 <= 3,329, H_8 <= 8,073. A. Uyar's Zenodo preprint (doi:10.5281/zenodo.24852143,
  5 December 2026 at 03:13 UTC) states H_5 <= 403, H_6 <= 1,091, H_7 <= 2,760, H_8 <= 6,780.
  This note: 614, 1,570, 3,849, 9,156.
- Centrally symmetric bodies, n = 5..8: Uyar states H_5^s <= 233, H_6^s <= 724,
  H_7^s <= 2,182, H_8^s <= 6,130. This note: 240, 726, 2,184, 6,558.
- Asymptotically, Tanaka's repository states H_d <= 2^(d-1) d (log d + log log d + O(1)), half the
  leading term of this note's corollaries.

Neither source is peer reviewed and we have not checked their proofs. For the explicit dimensions
9..15 and 20 we found no smaller explicit bound (search of 24 December 2026, log in
`PRIOR_WORK_SEARCH_2026-12-24.md`). Section "Correction (version 3)" of the paper, its Table 1 and
Figure 1 give the details. The bound 3^n - 3 of Theorem 1 follows from known facts (Zong's
comparison with the blocking number, Hadwiger's bound 3^n - 1 and Groemer's equality case) plus a
parity step; it improves 3^n - 1 by 2.

The theorems, proofs, Lean files and all 24 explicit values are unchanged from version 2. Version 3
adds the correction section, Table 1, Figure 1, a proof map, the stress file `verify/stress.py`, a
guard that makes both Python scripts refuse to run under `python3 -O`, and new labels for CHECK 4 of
`verify/verify_high_dim.py` (its baselines are older bounds, not the best known ones).

## What is proved here

Hand proofs, formally verified in Lean 4 (v4.33.1, Mathlib v4.33.1), of:

- Theorem 1: for every n >= 2 and every centrally symmetric convex body K in R^n,
  c(K) <= c_pm(K) <= 3^n - 3 (n = 5..8: 240, 726, 2,184, 6,558).
- Theorem 2 (centrally symmetric bodies): H_n^s <= 15,762 / 36,632 / 83,756 / 188,998 / 421,880 /
  933,202 / 2,048,398 for n = 9..15 and 95,933,710 for n = 20; asymptotically
  2^n (n ln n + n ln ln n + (1 - ln 2) n + O(n ln ln n / ln n)). Method: Rogers-style random covering
  with opposite pairs of light sources, plus a packing of the uncovered thin shell.
- Theorem 3 (all convex bodies): H_d <= 614 / 1,570 / 3,849 / 9,156 / 21,302 / 48,714 / 109,892 /
  245,151 / 541,853 / 1,188,317 / 2,588,662 for d = 5..15 and 117,919,709 for d = 20; asymptotically
  2^d (d ln d + d ln ln d + d + O(d ln ln d / ln d)). This is a sharpened constant in Gorodzha's
  method (arXiv:2609.23913). The formal proof uses a finite-set version of his overlap-energy lemma,
  proved in the Lean files.

In Lean, the asymptotic corollaries are stated with an existentially quantified constant C
(n >= 4, resp. d >= 3); the constants 35 and 170 are chosen in the proofs. The bounds for n = 5..8
are instances of Theorem 1; the other 20 explicit bounds are checked by kernel evaluation (`rfl`, no
`native_decide`) of natural-number checkers with proved soundness theorems.

## Contents

- `paper/hadwiger-high-dim-bounds.pdf`, `paper/hadwiger-high-dim-bounds.md` (source; built with
  `pandoc hadwiger-high-dim-bounds.md -o hadwiger-high-dim-bounds.pdf --pdf-engine=tectonic` from
  `paper/`), `paper/figures/make_fig1.py` (draws Figure 1 as `fig1.tex` from the verifier's values
  and the quoted bounds).
- `lean/`: Lean sources only (no build directories), `lakefile.lean`, `lean-toolchain`,
  `lake-manifest.json`, `scripts/` (check_clean.py, audit.sh, mutation.sh), `README.md`. Identical
  to version 2.
- `verify/verify_high_dim.py`: exact evaluation of the theorem formulas (standard library only).
- `verify/stress.py`: independent recomputation, boundary cases, mutation tests (new in version 3).
- `PRIOR_WORK_SEARCH_2026-12-24.md`: the dated search behind the correction.
- `logs/`: runs from a fresh folder unzipped from this package (Python and Lean), with local paths
  replaced by `<work>`, `<local>`, `<tmp>` or `<scratch>`.
- `SHA256SUMS`, `LICENSE` (paper CC BY 4.0; code MIT).

## How to verify

Python (from `verify/`):

    python3 verify_high_dim.py
    python3 stress.py

Expected: `verify_high_dim.py` prints CHECK 1 to CHECK 5 and ends with `All assertions in CHECKS 1-4
held.` (0.28 s, Python 3.15.3, Apple M5 Max (18 cores, 128 GB, macOS 27.2.1)). It evaluates the right-hand sides of Theorems 2'
and 3' at the stated rational parameters in exact integer arithmetic with outward rounding (scale
10^60) and asserts they are below B + 2 (Theorem 2') or B + 1 (Theorem 3'). `stress.py` recomputes
both by other routes (binary fixed point; secant and chord bounds from the log-concavity of
Lemma 4.2), asserts that the stated parameters certify B and not a smaller bound, checks boundary
cases, and ends with `stress checks done: 24 mutations rejected` (1.39 s). Both refuse
to run under `python3 -O`. Neither checks proofs or values quoted from other papers.

Lean (from `lean/`):

    lake exe cache get
    lake build HighDimHadwigerChallenge Solution HighDimHadwigerSolution
    python3 scripts/check_clean.py .
    bash scripts/audit.sh
    bash scripts/mutation.sh

Expected: `Build completed successfully (2718 jobs)` (the only warnings are the 29 `sorry`
placeholders of the challenge file); `CLEAN: 8 files, 7392 total lines, 6825 non-comment lines.`; `AUDIT OK: 29 challenge theorems, all statements identical, axioms within [propext, Classical.choice, Quot.sound]`; `MUTATION TEST OK`.
`logs/axioms.log` has the `#print axioms` output for all 29 statements. Version 3 run, Lean
4.33.1 on an Apple M5 Max (18 cores, 128 GB, macOS 27.2.1), Mathlib build files reused from a local checkout of the same revision:
build 89.88 s, audit 74.03 s, mutation 4.54 s (other jobs were running on the machine).

## What is not checked by the code

That the Lean definitions express the notions in the paper must be read off
`lean/HighDimHadwigerChallenge.lean` (Section 6 of the paper gives the reading). Internal lemma
statements in `lean/Solution/` are not audited against the prose. Comparison columns, Gorodzha's
constant 1 + 2 ln 2 and the bounds quoted from Tanaka and Uyar are not formalized or checked.

## Limits

Specialists have not reviewed the note. Dimensions 16-19 and above 20 were not evaluated. Text and
code were produced with substantial help from AI systems; the author directed the work.

Paper: CC BY 4.0. Code: MIT (see LICENSE).
