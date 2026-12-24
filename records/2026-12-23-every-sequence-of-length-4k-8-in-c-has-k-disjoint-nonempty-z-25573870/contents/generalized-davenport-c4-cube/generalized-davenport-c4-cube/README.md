# Every sequence of length 4k+8 in C₄³ has k disjoint nonempty zero-sum subsequences, sharp for all k ≥ 2 (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI: 10.5281/zenodo.25573870. Preprint, not peer reviewed.

The paper proves that the generalized Davenport constant of C₄³ = (ℤ/4ℤ)³ is D_k(C₄³) = 4k + 8 for every k ≥ 2: every sequence of 4k + 8 elements contains k pairwise disjoint nonempty zero-sum subsequences, and some sequence of 4k + 7 elements does not. It also proves D_k(C₄ ⊕ C₄ₙ ⊕ C₄ₙ) = 4(k+1)n + 4 for all n ≥ 1 and k ≥ 2, and gives a general lower bound for C_m ⊕ C_mn ⊕ C_mn. The lower bound for C₄³ is due to Freeze and Schmid (Discrete Math. 310 (2010), Theorem 4.1).

Contents: `paper/` (Markdown source, PDF and figure script), `lean/` (standalone Lean 4 proof and its check script), `verify/` (exact checks of the finite lemmas), `logs/` (fresh-unzip run logs, including the axiom output), `PRIOR_WORK_SWEEP_2026-12-23.md` (the prior-work search), `LICENSE`, `SHA256SUMS`.

## How to verify

From the unpacked directory, with Python 3.8 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

Expected output of `verify/check.py` (about 1 second on an Apple M5 Max):

    1. Lemma 6: 25620 zero-sum sequences over C_2^3 of length <= 13 checked.
    2. Lemma 7: no admissible map among all 8192 candidate maps (u, h in C_2^3).
    3. Lemma 9: all 204 admissible maps f have a pair of lines as required.
    4. Proposition 4: 12 cases (m <= 4, n <= 2, k <= 3) have exactly k - 1 disjoint zero-sums.
    5. Arithmetic of Theorems 1 and 3 checked.
    All finite checks succeeded.

Expected output of `verify/stress.py` (about 30 seconds):

    A. Lemma 6 closed form equals exact subset search on 9558 zero-sum sequences of length <= 11.
    B. Lemma 9: incidence rank 4, 512 solutions, 204 with nonzero values, all with the required pair.
    C. S_(4,1,2) has no two disjoint zero-sums; with each of the 64 elements appended it has two.
    D. Mutations: 4/4 corrupted inputs rejected.
    All stress checks succeeded.

The two programs share no code and refuse to run under `python3 -O`. They check the finite lemmas of the paper (Lemmas 6, 7 and 9), small cases of Proposition 4, and the boundary case k = 2 of Theorem 1 for the extremal sequence. They do not check the general arguments.

## Formal proof

With elan installed (it fetches Lean 4.36.0 if needed), run

    sh lean/check.sh

It compiles `lean/DavenportC4CubeSolution.lean` and `lean/Audit.lean` in a temporary directory (about 10 seconds on an Apple M5 Max) and checks that each of the eight main declarations depends only on the standard axioms. Expected output:

    Lean (version 4.36.0
    'DavenportC4Cube.davenport_1_c4_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.eta_c4_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.davenport_k_c4_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.davenport_k_lower_general' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.davenport_k_c4_general_n' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.davenport_k_c4_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.davenport_k_c4_pow_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DavenportC4Cube.davenport_k_c2_c4_pow_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
    Lean check finished: 8 declarations, standard axioms only.

`Audit.lean` restates the exact types of the main declarations. Theorem 1 of the paper is `davenport_k_c4_cube`; Theorem 3 is `davenport_k_c4_pow2` (n a power of 2, no hypothesis) and `davenport_k_c4_general_n` (all n ≥ 1, with the rank-two upper bound D_k(C_n ⊕ C_n) ≤ (k+1)n − 1 of Girard and Schmid, J. Number Theory 197 (2019), Theorem 2.3, as the hypothesis `hrank2`); Proposition 4 is `davenport_k_lower_general`. The declarations `davenport_1_c4_cube` (D(C₄³) = 10), `eta_c4_cube` (η(C₄³) = 22), `davenport_k_c4_pow_upper` and `davenport_k_c2_c4_pow_upper` (upper bounds for C_{4^a}³ and C_{2·4^a}³) are also proved but are not claims of the paper. The sources contain no `sorry`, `admit`, `axiom` or `native_decide`.

The paper text is licensed CC BY 4.0 and the code MIT (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
