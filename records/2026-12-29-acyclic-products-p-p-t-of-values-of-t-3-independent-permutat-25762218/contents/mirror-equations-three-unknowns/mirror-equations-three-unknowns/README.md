# Acyclic products P₁⋯P_t = λ of values of t ≥ 3 independent permutations: distinct-value solutions number at least (1 − o(1)) times the average when Σⱼnⱼ² = o(N)

Aditya Reddy Pullagurla (decomposition.ai), 29 December 2026, Zenodo DOI assigned at upload. Preprint, not peer reviewed. Proofs on paper; finite cases checked by computer.

Let G be a finite group of order N and π_1, …, π_t independent uniform permutations of G. Consider e equations
P_1·P_2·…·P_t = λ_m in which the a-th unknown of each equation is a value of π_a, an unknown may occur in several
equations, and no cycle of equations closes. The paper proves:

- Theorem 1: in such a system with every equation in at least three unknowns, under the uniform distribution on all
  solutions (no distinctness required) any two unknowns of a component are independent and uniform on G×G (for two
  unknowns per equation they are not). This is known (Kothari, Mori, O'Donnell and Witmer, arXiv:1701.04521; for
  linear equations over finite fields Cogliati, Jha, Naccache, Nandi and Saha, ASIACRYPT 2025); the paper gives a
  direct proof.
- Theorem 2: for t ≥ 3, if q = (Σ_j n_j²)/N ≤ 1/17 (n_j the sizes of the components with at least one equation),
  the number of solutions whose values of each permutation are pairwise distinct is at least
  exp(−3.6 q²)·Π_a (N)_{p_a}/N^e (a one-sided bound). Hence the factor tends to 1 whenever ξ_max·p = o(N); for two
  unknowns per equation this fails (Note 000108 of anthropics/crypto-notes, and Proposition 2.2 for two permutations).
- Theorem 3: a version with arbitrary forbidden sets of values and no symmetry, under the two load conditions
  Σ_j n_j²/(α_j N) ≤ 1/16 and σ_{i−1}·û_i ≤ 1/16 over the components with at least one equation, with an exact
  factor for each unknown that occurs in no equation.
- Propositions 4–6 and Corollary 7: a bound 1 − (t−2)p³/N² for components of every size (each equation with its
  unknowns in distinct classes, at most N/(2(t−1)) unknowns per class), exact counts for two equations (the factor
  cannot be 1), a one-permutation example where the exact bound fails, and the total-variation bound 3.6q² (for
  q ≤ 1/17) for products of t independent permutations evaluated on a fixed hypertree of distinct inputs.

The proofs are written in the paper. The programs check finite cases in exact arithmetic; they do not check the
proofs.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF) and `make_figure1.py`, which draws it.
- `verify/`: `micro_test.py` and `verify_independent.py` (two separately written exact programs) and `stress.py`
  (comparison of the two, boundary cases, mutations, refusal of `python3 -O`).
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-29.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements and replay

Python 3.10 or later, standard library only (redrawing Figure 1 needs matplotlib). No network access is needed.

    cd verify
    python3 micro_test.py --base
    python3 micro_test.py
    python3 verify_independent.py
    python3 stress.py

Expected last lines:

    BASE_CASE_OK: 5/5 base-case controls verified in exact integer/rational arithmetic.
    MICRO_TEST_OK: hypertrees=49 pairs=602 forbidden=25 prop5=21 prop4=60+6 prop6=0,0,0,20160,20160,20160 cor7=4 thm2=10 thm3=3 singletons=4
    VERIFY_INDEPENDENT_OK: hypertrees=32 pairs=312 prop5=21 thm2=10 thm3=3 prop6=0,0,0,20160,20160,20160 cor7=4
    STRESS_OK: 66 exact cross-checks (Method A = Method B; Theorem 1(4) 6 of 7 cyclic cases, Proposition 4 12 of 28 cyclic cases, 4 singleton counts), 5 boundary cases, 12 mutations rejected, -O refused by 4 scripts.

Running time: under one minute for all programs together (each under 30 seconds).

## Licence

Paper: CC BY 4.0. Code: MIT (see `LICENSE`).
