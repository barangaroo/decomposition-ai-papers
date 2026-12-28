# Discrete convexity of logistic matroid indirect utility and rank bounds for rounded matrices with modular errors

Aditya Reddy Pullagurla (decomposition.ai). 28 December 2026. DOI reserved at deposit. Preprint, not peer reviewed.

The paper is in paper/ (Markdown source and PDF). It proves four groups of results about economic models.

1. Matroid demand with a rotationally invariant logistic shock: invariance under duplicating a good as a parallel element with identical characteristics and surplus, welfare at zero surplus equal to ln 2 times a mean width, a closed form in one dimension, L-natural convexity of aggregate indirect utility as a function of prices, and, under a separation hypothesis, continuous expected demand with gross substitutes, every relative-interior supply being the expected demand at some price. For unit demand, a cut-entropy sandwich, the limit approximately 2.26397985357628642 at uniform shares on the standard-basis simplex. Across matroidal demand families, the Fano and Vámos matroids witness two strict inclusions among three classes.
2. For integers L ≥ 1 and M ≥ 2, lower bounds on the rank of a matrix with entries in (1/L)Z that differs from a given real matrix by a multiple of M and a small error, with examples on an option grid (253 and 354; a theorem of Nilsson gives the stronger 257 and 356), disjoint-bundle auction matrices (38, 140 and 522) and a panel mixture (6 and 8).
3. Matrix multiplication tensors inside mixed derivatives of Bellman, Leontief, network and Gibbs computations, and the resulting segment decompositions of fixed real executions that meet the stated regularity conditions.
4. Lower bounds on cosines for near-efficient coarse correlated equilibria of a coordination game and for market-clearing verification rules with positive clearing completeness.

Theorems 1D(2), 3B and 4B are conditional on outside hypotheses stated in the paper (Section 7); Theorem 3B uses two separate sets of hypotheses for its two kinds of bound, and the wire bounds of 4B hold without outside spectral hypotheses for a single branch with no broadcast. The other parts are proved in the paper without them. The proofs were checked by independent AI referees, not by human peer review, and are not formalized in Lean.

## Verification

From this directory run

    shasum -a 256 -c SHA256SUMS
    python3 verify/micro_test.py --verify-mutants --check-metrics
    python3 verify/micro_test.py --base --check-metrics
    python3 verify/micro_test.py --mutate        # expected exit status 1
    python3 verify/verify_independent.py --no-write
    python3 verify/stress.py
    python3 verify/repair_checks.py

micro_test.py, stress.py and repair_checks.py need Python 3.10 or later and no third-party packages. verify_independent.py also needs NumPy, SciPy, mpmath and SymPy. Each command finished in under 120 seconds; times observed over repeated builds were between 0.02 and 35 seconds per command (logs/ records one run) on an Apple M5 Max, with other jobs sharing the machine. All programs refuse python -O.

The programs check finite instances: matroid examples, arithmetic minors, the butterfly identity, Kneser and panel bounds, jet coefficients, the equilibrium and clearing examples, and an interval enclosure [2.263111, 2.264849] of the simplex limit. They reject 14, 7 and 8 deliberately altered cases. Quadrature, numerical singular values, linear programming and BFGS are numerical diagnostics. The programs do not prove the general statements and do not test the outside hypotheses. Section 6 of the paper lists what each program checks.

## Expected output

    MUTATION AUDIT: 14/14 lethal mathematical mutations killed.
    PRIMARY VERIFIER (ALL 4 SUITES): 4/4 suites verified, payload_sha256=0d6e6b0b7cf9fd11...
    PRIMARY VERIFIER (BASE CONTROLS): 4/4 suites verified, payload_sha256=0d6e6b0b7cf9fd11...
    MUTANT INJECTED AND KILLED (14/14 false variants rejected).
    INDEPENDENT VERIFIER: 4/4 suites verified, 18 exact witness deviations checked, 7/7 independent mutants killed.
    STRESS & BOUNDARY VERIFIER: all 6 boundary/counterexample checks verified, 8/8 stress mutants killed, 3/3 scripts refused python -O.
    REPAIR CHECKS: 216 profile inequalities, two-point optimum, clearing cuts, old and new panel, option and Nilsson ceilings

logs/ holds the output of a run from a fresh extraction of this archive. PRIOR_WORK_SWEEP_2026-12-27.md is the dated record of the literature search; no priority is claimed.

SHA256SUMS covers every other file in this archive. The code in verify/ and paper/figures/ is MIT licensed and the text is CC BY 4.0 (see LICENSE). Text and code were produced with substantial help from AI systems. The author directed the work.
