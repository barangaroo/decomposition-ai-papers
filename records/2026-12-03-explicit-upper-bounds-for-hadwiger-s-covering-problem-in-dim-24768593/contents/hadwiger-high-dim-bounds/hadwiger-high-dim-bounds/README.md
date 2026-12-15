# Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 15 and 20 (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai), 3 December 2026, version 2. Preprint, not peer reviewed.

## What this is

A note with hand proofs, formally verified in Lean 4 (v4.33.1, Mathlib v4.33.1), of:

- Theorem 1: for every n >= 2 and every centrally symmetric convex body K in R^n, c(K) <= c_pm(K) <= 3^n - 3 (n = 5..8: 240, 726, 2,184, 6,558). This is only 2 below the known bound 3^n - 1. The formal proof does not use Groemer's theorem.
- Theorem 2 (centrally symmetric bodies): H_n^s <= 15,762 / 36,632 / 83,756 / 188,998 / 421,880 / 933,202 / 2,048,398 for n = 9..15 and 95,933,710 for n = 20; asymptotically 2^n (n ln n + n ln ln n + (1 - ln 2) n + O(n ln ln n / ln n)). Method: Rogers-style random covering with opposite pairs of light sources, plus a packing of the uncovered thin shell.
- Theorem 3 (general bodies): H_d <= 614 / 1,570 / 3,849 / 9,156 / 21,302 / 48,714 / 109,892 / 245,151 / 541,853 / 1,188,317 / 2,588,662 for d = 5..15 and 117,919,709 for d = 20; asymptotically 2^d (d ln d + d ln ln d + d + O(d ln ln d / ln d)). This is a sharpened constant in Gorodzha's method (arXiv:2609.23913). The formal proof uses a finite-set version of his overlap-energy lemma, proved in the Lean files.

In Lean, the asymptotic corollaries are stated with an existentially quantified constant C (n >= 4, resp. d >= 3); the constants 35 and 170 are chosen in the proofs. The bounds for n = 5..8 are instances of Theorem 1; the other 20 explicit bounds are checked by kernel evaluation (`rfl`, no `native_decide`) of natural-number checkers with proved soundness theorems.

Version 2 adds the Lean formalization; Remark 1 of version 1 (non-parallelotopes only) is now Theorem 1 (all centrally symmetric bodies). The numerical bounds are unchanged (version 1: doi:10.5281/zenodo.24763658).

## Contents

- `paper/hadwiger-high-dim-bounds.pdf`, `paper/hadwiger-high-dim-bounds.md` (source; `pandoc hadwiger-high-dim-bounds.md -o hadwiger-high-dim-bounds.pdf --pdf-engine=tectonic`).
- `lean/`: Lean sources only (no build directories), `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `scripts/` (check_clean.py, audit.sh, mutation.sh), `README.md`.
- `verify/verify_high_dim.py`: Python 3, standard library only (unchanged from version 1).
- `logs/`: lean_build.log, lean_check_clean.log, lean_audit.log, lean_mutation.log, verify_high_dim.log, from runs in a fresh folder unzipped from this package. Local paths are replaced by `<fresh>` / `<home>`.

## How to verify

Lean (from `lean/`):

    lake exe cache get
    lake build HighDimHadwigerChallenge Solution HighDimHadwigerSolution
    python3 scripts/check_clean.py .
    bash scripts/audit.sh
    bash scripts/mutation.sh

Expected: `Build completed successfully (2718 jobs)` (the only warnings are the 29 `sorry` placeholders of the challenge file); `CLEAN: 8 files, 7392 total lines, 6825 non-comment lines.`; `AUDIT OK: 29 challenge theorems, all statements identical, axioms within [propext, Classical.choice, Quot.sound]`; `MUTATION TEST OK`. The audit enumerates every theorem of the challenge file, checks kernel identity of each statement with the solution, and checks the axioms; as a negative control it confirms that the challenge statements themselves report `sorryAx`. Runtime on an Apple M5 Max (18 cores, 128 GB): build 45 s, audit 39 s, mutation 3.4 s. For our run the Mathlib build files were reused from a local checkout of the same Mathlib revision (linked as `.lake/packages`); all files of this package were compiled from source.

Python:

    python3 verify/verify_high_dim.py

Expected output: tables CHECK 1 to CHECK 5, ending with `All assertions in CHECKS 1-4 held. Finished in ...s.` (about 0.3 s). It evaluates the right-hand sides of Theorems 2' and 3' at the stated rational parameters in exact integer arithmetic with outward rounding (scale 10^60) and asserts they are below B + 2 (Theorem 2') or B + 1 (Theorem 3'). It does not check proofs. Its output calls Theorem 1 "Remark 1" (version 1 name). Baseline columns for Gorodzha's Proposition 3 and for Arman-Bondarenko-Prymak's Proposition 7 at n = 15, 20 are our decimal evaluations, not certified values. CHECK 5 is an illustrative printout and asserts nothing.

## What is not checked by the code

That the Lean definitions express the notions in the paper must be read off `lean/HighDimHadwigerChallenge.lean` (Section 6 of the paper gives the reading). Internal lemma statements in `lean/Solution/` are not audited against the prose. Comparison columns and Gorodzha's constant 1 + 2 ln 2 are not formalized.

## Limits

Specialists have not reviewed the note. Dimensions 16-19 and above 20 were not evaluated. Text and code were produced with substantial help from AI systems; the author directed the work.

Paper: CC BY 4.0. Code: MIT (see LICENSE).
