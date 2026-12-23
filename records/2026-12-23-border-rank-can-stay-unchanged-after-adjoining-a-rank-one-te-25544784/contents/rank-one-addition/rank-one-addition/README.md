# Border rank can stay unchanged after adjoining a rank-one tensor (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai). 14 December 2026. DOI 10.5281/zenodo.25544784. Preprint, not peer reviewed.

The tensor of format 27 × 12 × 12 in (2) and its direct sum with a rank-one tensor both have complex border rank 28. Corollary 2 gives strict subadditivity with every nonzero complex three-tensor. Theorem 8 gives border rank 27k + 1 for k positive copies of the same tensor. Proposition 11 gives ordinary rank 29k. Lean checks Theorem 1 and Corollary 2. Theorem 8 and Propositions 11 and 12 have proofs on paper. The finite formula for copies without a partner is separate from the normalized limit. See paper/rank-one-addition.pdf or the Markdown source beside it.

The Fourier sum is in Lemma 3. For the lower bound read the point and tangent classification in Lemma 4, the restriction calculation in Lemma 6 and the argument about unequal rates in Lemma 7. No symmetry restriction is made on a possible shorter approximation.

## How to verify

From the unpacked directory run the following. Use Python 3.8 or later, with assertions enabled. The Python checks require only the standard library.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The expected program output is

    All 4732 coordinates agree, with 87 nonzero entries.
    The relation determinant has absolute value 28 and 18 coefficients are linked.
    Checked the cyclotomic sums, 510 proper nonempty supports and all 56 puncture systems.
    Rejected 11 mutations and checked optimized execution and import refusal.

The checks took less than one second each on an Apple M5 Max using one process for arithmetic. The logs record individual timings. SHA256SUMS covers every other file in this archive, including the logs. The transcript in logs/checksums.log comes from the extraction used to produce the logs.

The programs independently recompute the entries by character selection and cyclotomic polynomial remainders. They test the finite relations, all proper nonempty supports and a multiplication condition over two finite fields. The Python checks do not certify the limiting arguments. The Lean proof works over the complex numbers with the ordinary topology on all entries.

## Formal proof

Use Lean 4.34.1 and an already built mathlib checkout at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. In that checkout set `PACKAGE` to the absolute path of the unpacked directory. Run

    lake env sh "$PACKAGE/lean/check.sh"

The script compiles in a new temporary directory and removes it on exit. Each invocation uses three threads. A local build took about 38 seconds. Compare the output with `lean/axioms.log`. The only axioms listed are `propext`, `Classical.choice` and `Quot.sound`. To include a fresh replay of the imported declarations by Lean's own kernel, run

    CHECK_FRESH=1 lake env sh "$PACKAGE/lean/check.sh"

This optional command takes several more minutes. It uses the same Lean kernel.

Start with `lean/Challenge.lean` for the exact types, which are checked against the solution declarations. The package has the following scope.

- `Example.lean` defines the label lists. `Literal.lean` restates the tensor directly as the pair-sum masks of (2) and the rank test as ordinary closure of sums of unrestricted products. `Statement.lean` defines the scalar direct sum and the restricted universal assertion that already fails. `Result.lean` proves the two ranks and failure of that assertion.
- `Upper.lean` gives the Fourier degeneration. `Limits.lean` and `Moving.lean` set up ultrafilter limits and the linear systems. `Border.lean` passes from closure to matrices over the field of germs. `Rigidity.lean` and `Separation.lean` exclude multiplicities. `Characters.lean`, `Dual.lean` and `Multipliers.lean` give the punctured Fourier calculation. `Adjust.lean` and `Obstruction.lean` treat unrelated scales in the two factors.
- `Rectangular.lean`, `Partner.lean`, `Flattening.lean`, `LimitLaw.lean` and `Conclusions.lean` prove the arbitrary-partner, equality, diagonal and limit statements of Corollary 2. Copies are grouped to the right, with a zero-dimensional partner for the normalized limit. The formal proof uses specific lemmas for this example. It does not purport to formalize every general intermediate statement in the paper.

The text is licensed CC BY 4.0. The original Python and Lean sources are MIT licensed. Lean and mathlib are separate dependencies. Text and code were produced with substantial help from AI systems. The author directed the work.
