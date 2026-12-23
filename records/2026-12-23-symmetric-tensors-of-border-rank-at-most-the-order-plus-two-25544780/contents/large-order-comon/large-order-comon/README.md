# Symmetric tensors of border rank at most the order plus two

Aditya Reddy Pullagurla (decomposition.ai). 13 December 2026. DOI 10.5281/zenodo.25544780. Preprint, not peer reviewed.

Theorem 1 compares ordinary and symmetric border rank for symmetric complex tensors of order d at least three through ordinary border rank d + 2. It also covers real tensors through d, using real coefficients on powers. Theorem 2 gives a criterion for either ordinary rank or ordinary border rank, using mixed contractions. Read paper/large-order-comon.pdf or its Markdown source. The proof is mathematical. Section 8 gives the scope of the software checks.

## Finite verification

Use Python 3.8 or later with its standard library and assertions enabled, from this directory.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The programs check the three gradient ranks modulo 101 and 103 by two methods. The second also checks 7 corruptions, boundary matrices and refusal to run without assertions. The checks use a single Python process for the matrix arithmetic. Each recorded run took under one second on an Apple M5 Max. See the timing logs in logs/.

## Lean replay

Use Lean 4.34.1 with mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. With that revision built, set PACKAGE to the absolute path of this unpacked directory, change to the mathlib project and run

    lake env sh "$PACKAGE/lean/check.sh"

The script checks the four source files using a temporary directory and three worker threads. See lean/axioms.log for the recorded axiom lists. Profile.lean proves coverage and connectivity from the generic rank hypotheses. Transfer.lean proves iterated substitution. Powers.lean derives the pointwise closure statement from the model. Challenge.lean checks their statements. Construction of the model for ordinary border rank, interpolation, polarization, and the boundary arguments are on paper.

The work used substantial AI assistance from OpenAI Codex. The checks are aids to assessment. No public priority or independent human review is claimed.

## Expected output

    The gradient ranks modulo 101 are 10, 20 and 21.
    The tangent ranks modulo 103 are 10, 20 and 21.
    Rejected 7 mutations and checked optimized execution and import refusal.

SHA256SUMS covers every other file in this archive, including the replay logs. Use it for the integrity check. The transcript in logs/checksums.log comes from the extraction used to produce the logs. The text is licensed CC BY 4.0 and the original code is MIT licensed. Text and code were produced with substantial help from AI systems. The author directed the work.
