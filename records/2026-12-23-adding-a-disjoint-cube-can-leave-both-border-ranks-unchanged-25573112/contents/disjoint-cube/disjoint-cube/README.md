# Adding a disjoint cube can leave both border ranks unchanged (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). 14 December 2026. DOI 10.5281/zenodo.25573112. Preprint, not peer reviewed.

There is a cubic on 28 variables with ordinary and symmetric border rank 29 that keeps both ranks upon adding the cube of a new variable. The zero-one tensor (1) works over the complex numbers. Section 7 gives a separate family over the real numbers that works over both fields. Pairing either cubic with any nonzero partner gives strict subadditivity for border rank, using symmetric partners for symmetric border rank. For k positive copies the two border ranks are 28k + 1 and the two exact ranks are 63k.

Read paper/disjoint-cube.pdf or its Markdown source. Lemmas 6–8 give the one-block argument. Theorem 1 is proved in Lean as well. Theorem 2 requires Computational result 10 and the deformation argument. Section 8 proves Theorem 4 for sums without a partner on paper. Figure 1 is drawn by paper/figures/make_fig1.py, which asserts the counts it shows; running it in paper/figures regenerates fig1.tex. PRIOR_WORK_SWEEP_2026-12-23.md records the dated literature comparison.

## How to verify

From the unpacked directory use Python 3.8 or later with assertions enabled. The programs need only the standard library.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The expected program output is

    The 24389 entries agree, with 148 nonzero and exponent index 29.
    Opposite determinant signs at 0 and 1. Degree 16, irreducible modulo 79.
    The ranks at 9167 modulo 10007 are 119, 120, 7, 21, 29 and 433.
    Cyclotomic traces and 126 excluded supports agree.
    Irreducible modulo 79 and 107. The ranks agree at 7684 modulo 10009.
    Rejected 19 mutations and checked optimized execution and import refusal.

Each program took under five seconds on an Apple M5 Max with one process for the arithmetic. The logs give timings. SHA256SUMS covers every other file in the archive. The checksum transcript in logs/ comes from the fresh extraction used to make the logs.

The programs read the same integer array in verify/rows.txt. They check the cyclic identity and the determinant, irreducibility and matrix ranks used for the real example. The second uses different polynomial and elimination methods, a second specialization and 19 negative controls. Neither program checks the arguments about limits or all values on a real analytic branch.

## Lean

In an already built mathlib checkout use Lean 4.34.1 and mathlib at commit

    d13f23b723b8a846827a245b89c10fc7d3f11612

Set PACKAGE to the absolute path of the unpacked directory and run

    lake env sh "$PACKAGE/lean/check.sh"

The script builds in a fresh temporary directory and removes it on exit. It uses three threads per invocation. A local run took about 66 seconds. Compare with lean/axioms.log. The only reported axioms are propext, Classical.choice and Quot.sound. The additional command

    CHECK_FRESH=1 lake env sh "$PACKAGE/lean/check.sh"

uses Lean's kernel to replay imported declarations as well, taking several more minutes.

Start at lean/Challenge.lean for the statements checked against the proofs.

- Example.lean defines the tensor. Literal.lean tests closure of sums of actual cubes and closure of sums of unrestricted products. Statement.lean and Result.lean give the rank-one assertions, the equalities and their consequences.
- Upper.lean gives the Fourier formula. Limits.lean, Moving.lean and Border.lean turn approximation into a problem on limiting matrices. Rigidity.lean and Separation.lean treat the projective points. Dual.lean through Bridge.lean address varying scales. Support.lean through Obstruction.lean exclude the last possible nonzero linear map.
- Partner.lean, Conclusions.lean and Waring.lean include inequalities for arbitrary nonzero partners and equalities for diagonal partners. The symmetric inequality takes the partner's symmetric border rank as a hypothesis. The finite formula of Theorem 4, the real example, the real obstruction for the cyclic enlargement and Proposition 5 are outside the formalization.

The text is CC BY 4.0 and the Python and Lean files are MIT licensed. Parts of the Lean files adapt the author's earlier work (doi:10.5281/zenodo.25544784). Lean and mathlib are separate dependencies. Text and code were produced with substantial help from AI systems. The author directed the work.
