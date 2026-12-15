# A 25-variable counterexample to Comon’s conjecture

Aditya Reddy Pullagurla (decomposition.ai). 13 December 2026. DOI 10.5281/zenodo.25157615. Preprint, not peer reviewed.

The paper gives a symmetric cubic in 25 variables with ordinary rank 52 and weighted symmetric rank 53 over every field of characteristic different from two. Theorem 2 gives a minimum for the two-grid model over algebraically closed fields of characteristic different from two and three. It does not assert global minimality. Theorem 1 also gives both ranks of every nonempty mixture with Lovitz's 27-variable tensor, and the least irredundant length in weighted cubes with any prescribed nonnegative number of extra spanning dimensions.

Read paper/smaller-comon.pdf or the Markdown source beside it. For the local obstruction see Section 3 and lean/Challenge.lean. For the minimum under changes to the grids see Section 5. For additivity when terms can mix summands see Sections 6–9. All general rank arguments are proofs on paper.

## Finite verification

From this directory run the following with Python 3.8 or later, using only its standard library and with assertions enabled.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The first program checks every tensor coordinate. The second uses independent symmetric entries, rational and finite-field elimination, exhaustive tests of the stated local equations in two small fields and 13 mutations. Details of the scope are in the paper. In the recorded runs each program took under two seconds on an Apple M5 Max with single-process arithmetic. The stress tests also launch subprocesses to test refusal of disabled assertions. See logs/ for individual times.

## Lean replay

Use Lean 4.34.1 and mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The sources are original to this package. Mathlib and the Lean toolchain are external dependencies. With that revision built, set the variable below to the absolute path of this unpacked directory, change to the mathlib project and run

    lake env sh "$PACKAGE/lean/check.sh"

The script checks all five files in a temporary directory, using three Lean worker threads. The embedded statements in Challenge.lean are type-checked against the three proved declarations, with no separate unverified challenge file. The proof covers the two **local exclusions** for the 17 listed grid directions. Equations.lean proves the elimination, Grids.lean checks the explicit coordinates and corrections, Obstruction.lean and Plane.lean prove the exclusions. The remaining helper declarations are internal. See lean/axioms.log for the dependency lists. No full rank theorem is claimed to be formalized.

The programs and internal reviews are aids to mathematical assessment. The work used substantial AI assistance from OpenAI Codex. There is no claim of public priority or independent human review.

## Expected output

    Both decompositions agree at all 25^3 entries, including 774 nonzero entries.
    Tested 53, 56 and 62 cubes over Q, F3 and F5, with quotient dimension 13.
    Coefficient triples attained by the nine tests over F3 and F5: 19 109
    Rejected 13 mutations and checked optimized execution and import refusal.

SHA256SUMS covers every other file in this archive, including the replay logs. Use it for the integrity check. The transcript in logs/checksums.log comes from the extraction used to produce the logs. The text is licensed CC BY 4.0 and the original code is MIT licensed. Text and code were produced with substantial help from AI systems. The author directed the work.
