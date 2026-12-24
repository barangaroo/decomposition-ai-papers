# A disjoint power can leave both border ranks unchanged in every order at least four (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai) · 14 December 2026 · DOI 10.5281/zenodo.25573116 · Preprint, not peer reviewed.

In every order d ≥ 4, formula (1) of the paper has 2^(d+1) − 2 variables and zero-one tensor entries. Both border ranks are 2^(d+1) − 1 and both keep this value on adding a disjoint power. This holds over the real numbers with scalar weights and over the complex numbers. Theorem 1 is proved on paper and in Lean. The paper also gives a rational cubic, integer examples of quadratic size, statements for partners and sums, and a classification of two-grid parameters up to scaling.

## How to verify

From the unpacked directory, with Python 3.8 or later, standard library only, use

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The expected output of the Python commands is

    Old words 2379 and 780. Constant entries with value one 508 and 501.
    Integer grid moments vanish. All tabulated ranks agree modulo 1009.
    Independent counts agree. Tangent ranks 12 at 53 labels and 4 at 31 labels modulo 103.
    Polynomial remainders confirm the grid ranks modulo 103.
    Rejected 17 mutations and refused optimized execution and import.

These scripts illustrate the constructions and check Computational results 11 and 12. Each took under two seconds on an Apple M5 Max using one process for the arithmetic. They reconstruct their inputs from the parameters, check the finite word and grid calculations in two ways, and test the linearized equations. The stress program also rejects 17 mutations and checks refusal of optimized execution and import. See logs/ for timings. The Python programs do not check proofs about closures or the general formulas.

## Lean

Use Lean 4.34.1 with a built mathlib checkout at commit

    d13f23b723b8a846827a245b89c10fc7d3f11612

Set PACKAGE to the absolute path of the unpacked directory. From the mathlib checkout run

    lake env sh "$PACKAGE/lean/check.sh"

The script uses a temporary build directory and three threads per compilation. The local compile took about 26 seconds. Compare stdout with lean/axioms.log. All 13 reports use only propext, Classical.choice and Quot.sound. Set CHECK_FRESH=1 for an additional kernel replay with imported dependencies, taking several more minutes.

- Challenge.lean checks the precise statements for every d ≥ 4, including literal closures with separate factors for ordinary rank, actual powers over the complex numbers and real weights over the real numbers. It also checks the number of coordinates, symmetry, zero-one entries and the direct sum with a scalar.
- Tensor.lean and Subsets.lean specify the array and the transform on labels. Limits.lean, Moving.lean and Slices.lean treat limits along a free ultrafilter. Products.lean, Locus.lean and Tangents.lean analyze all possible product limits and collisions. Lower.lean gives the contradiction from the old entries. Border.lean, Path.lean and Result.lean give the closure arguments, common degeneration and ranks over both fields.
- The remaining results in the paper are outside the formal claim. In particular, the formula for sums without a partner assumes the stated restriction for grid blocks.

## Files and license

Read paper/disjoint-powers.pdf or its Markdown source. Figure 1 is drawn by paper/figures/make_fig1.py, which asserts the counts it shows; running it in paper/figures regenerates fig1.tex. PRIOR_WORK_SWEEP_2026-12-23.md records the dated literature comparison. The manuscript is CC BY 4.0 and the supplied code is MIT licensed. Parts of the three files on limits adapt the author's earlier code (doi:10.5281/zenodo.25544784; and the cube paper, doi:10.5281/zenodo.25573112). Lean and mathlib are separate dependencies.

Text and code were produced with substantial help from AI systems. The author directed the work.
