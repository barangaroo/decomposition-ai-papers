# A pseudorandom function from one public permutation and three keys over any finite group, with advantage O((q_π²q_c/α + q_c²)/N²)

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026, Zenodo DOI assigned at upload. Preprint, not peer reviewed. Proofs on paper; finite cases checked by computer.

Let G be a finite group of order N, π a uniformly random permutation of G that anyone can evaluate forwards and
backwards, D ⊆ G a set of size M listed as d_1, …, d_M, and K = (K_0, K_1, K_2) a key with K_0D ∩ K_1D = ∅. The
construction is F_K(x) = K_2 · π(K_0 d_x)^(−1) · π(K_1 d_x). The paper proves:

- Theorem 1: with q_π ≤ N/6 permutation queries and q_c ≤ min(M, N/192) construction queries (N ≥ 192), every
  adaptive distinguisher has advantage at most 36 q_π² q_c/(α N²) + 175 q_c²/N², where α ≥ 1/2 for the domains of
  Proposition 3; one construction query gives advantage 0, one permutation query does not help; and for N ≥ 1024,
  9 ≤ q_π ≤ N/2, 4 ≤ q_c ≤ M a distinguisher with 9N² ≤ q_π² q_c ≤ 10N² has advantage at least 1/12.
- Proposition 3: separated domains (a subgroup of any index r ≥ 2, an interval in Z/N, cosets of a normal subgroup of prime
  index; every solvable group).
- Proposition 4: a baseline construction with secret injections, whose advantage does not depend on permutation
  queries (exact value for two queries, at most 65 q_c²/N²).
- Lemma 5: a lower bound for placing pairs of points with prescribed quotients outside a forbidden set of size up to
  33N/192, the main tool of the proof.

The programs check finite cases in exact arithmetic; they do not check the proofs.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 and `make_figure1.py`, which draws it.
- `verify/`: `micro_test.py` and `verify_independent.py` (two separately written exact programs) and `stress.py`
  (comparison, boundary cases, mutations, refusal of `python3 -O`).
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-30.md`: the literature search.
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
    MICRO_TEST_OK: baseline=10 threekey=2 lemma5=65 consistency=9 primes=2260 identity2=1880 constants=ok
    VERIFY_INDEPENDENT_OK: baseline=10 threekey=2 lemma5_counts=65 consistency=9 prime_cases=9998
    STRESS_OK: 90 exact cross-checks (Method A = Method B), 6 boundary cases, 12 mutations rejected, -O refused by 4 scripts.

Running time: under 10 seconds for all programs together.

## Licence

Paper: CC BY 4.0. Code: MIT (see `LICENSE`).
