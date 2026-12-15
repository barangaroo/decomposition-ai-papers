# Centrally symmetric convex bodies in R^4 are illuminated by 23 pairs of opposite directions (Lean 4 verified)

Companion archive to the Zenodo preprint DOI 10.5281/zenodo.24763572
(A. R. Pullagurla, decomposition.ai; version 2, 3 December 2026; not peer reviewed).
Version 2 adds a Lean 4 formalisation of the whole proof (folder `lean/`).

## What is here

Theorem: every centrally symmetric convex body K in R^4 is illuminated by 23 pairs
of opposite directions, so c(K) <= c_pm(K) <= 46. After an affine normalisation
(John position plus a rotation, Lemma 1 of the paper) one fixed I_h-symmetric set
U_46 of 46 unit vectors works for every K.

The paper's proof is analytic except for one finite inequality on the parameter
box [1,2] x [0,1]^3 (the "reduced statement", Section 7.1 of the paper).

There are two independent checks:

1. `lean/` - a Lean 4 (v4.33.1, Mathlib v4.33.1) formalisation of the whole
   theorem, including John's theorem for symmetric bodies, Lemma 3, the I_h
   folding, and the finite step (a separate 231-leaf box certificate checked by
   the Lean kernel with `decide`). See `lean/README.md` and Section 8 of the paper.
2. `verify/verify_hadwiger_4d.py` - the Python certificate of the reduced
   statement (63,750 boxes). It checks only that finite step; the reduction to it
   is proved in the paper and in Lean, not by this script.

- `paper/` - the paper (Markdown source and PDF).
- `verify/verify_hadwiger_4d.py` - exact certificate. Python 3 standard library
  only; integer interval arithmetic at scale 10^15 with outward rounding, no
  floating point. Check 1: I_h (order 120), V_ico, V_dod, U_46 and the reduction
  triangle in exact Q(sqrt 5) arithmetic. Check 2: exact numbers behind the split
  at R = 37/20. Check 3a/3b: box certification at targets 0.990 and 0.985.
- `verify/test_polytopes_4d.py` - optional floating-point sanity audit (numpy,
  scipy). Not part of the proof.
- `lean/` - Lean 4 source (no build directories): Challenge and Solution files,
  `Solution/`, lakefile, toolchain, manifest, `scripts/check_clean.py`,
  `scripts/audit.sh` (kernel type identity and `#print axioms`).
- `logs/` - logs of runs from a fresh unpack of this archive (Python verifier,
  Lean build, check_clean, audit, mutation tests).

## How to verify

Lean (needs elan; Mathlib is fetched by lake):

    cd hadwiger_symmetric_4d_46/lean
    lake exe cache get        # optional: prebuilt Mathlib
    lake build Hadwiger4DChallenge Solution Hadwiger4DSolution
    python3 scripts/check_clean.py .
    bash scripts/audit.sh

Expected: build succeeds (the only warnings are `sorry` in the four Challenge
statements); `CLEAN: 12 files, 6646 total lines, 6202 non-comment lines.`;
four `MATCH:` lines; axioms `[propext, Classical.choice, Quot.sound]` for the four
theorems and `[propext]` for the two certificate lemmas. Runtime 44 s for the
project build with Mathlib already built (Apple M5 Max). In our fresh run Mathlib
was taken from an existing local build of the same revision, not rebuilt.

Python:

    cd hadwiger_symmetric_4d_46
    python3 verify/verify_hadwiger_4d.py
    python3 verify/test_polytopes_4d.py      # optional

Expected output of the first command (timings vary):

    [PASS Check 1] Exact Q(sqrt(5)) I_h (order 120), U_46 (c0=161/289, s0=240/289), and Delta_{I_h} (...)
    [PASS Check 2] Exact integer Lemma 3 identities and R_split = 37/20 = 1.85 (...)
    [PASS Check 3a] ... boxes=38869, max_mu=0.989999791731059 < 1, witnesses={0: 1151, 1: 11909, 2: 23682, 3: 2127}, vol==S^4, ...
    [PASS Check 3b] ... boxes=63750, max_mu=0.984999963193163 < 1, witnesses={0: 1897, 1: 18890, 2: 40234, 3: 2729}, vol==S^4, ...
    ALL EXACT CHECKS PASSED in ...s (ZERO floats used in certification).

(The label "Lemma 3 identities" in Check 2 refers to an auxiliary polynomial
identity and the split values; Lemma 3 itself is not checked by the Python code.
Lemma 3 is proved in Lean as `quadratic_john_cone_bound_nd`.)

Runtime: 4.9 to 8.8 s for the Python certificate and under 2 s for the audit on an Apple
Silicon Mac (Apple M5 Max, macOS 27.2.1, Python 3.9.6; numpy 2.0.2, scipy 1.13.1
for the audit).

## Notes

Text and code were produced with substantial help from AI systems; the author
directed the work. Specialists in convex geometry have not reviewed the result.

License: paper CC BY 4.0; code (verify/, lean/) MIT (see LICENSE).
