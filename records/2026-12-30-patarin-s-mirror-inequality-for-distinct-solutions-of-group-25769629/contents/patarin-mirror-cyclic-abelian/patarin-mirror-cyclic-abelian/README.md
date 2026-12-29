# Patarin's mirror inequality for distinct solutions of group equations: where it fails in cyclic and abelian groups, and many forbidden values

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026, Zenodo DOI assigned at upload. Version 2. Preprint, not peer reviewed; computer-assisted.

A system of e equations P_a = P_b·λ in p unknowns over a finite group G of order N, whose graph is a forest and
which forces no two unknowns to be equal, satisfies Patarin's mirror inequality if it has at least (N)_p/N^e
solutions with pairwise distinct entries. Write p*(G, ξ) for the least p ≤ N at which some such system whose
components have at most ξ unknowns (ξ an integer) violates it (N+1 if there is none), and p*_0.99(G, ξ) for the least p ≤ N at which the count
drops below 0.99·(N)_p/N^e for some such system (N+1 if there is none). The paper proves:

- Theorem 1 (cyclic groups): for every N ≥ 6·10^10 and integer ξ with 1198 ≤ ξ ≤ N,
  (1/8)·max(N/ξ², √N) < p*(Z/NZ, ξ) ≤ 193·max(N/ξ², √N), and the same two constants bound p*_0.99(Z/NZ, ξ) in
  terms of max(N/ξ², (N²/ξ)^(1/3), √N). Explicit violating systems with all components of size ξ = q are given in Z/2^22Z and Z/4194319Z
  (ratio at most 0.985078; with ξ = q, ξp/N < 0.22) and in Z/2^23Z and Z/8388617Z (ratio at most 0.972828).
- Theorem 2 (abelian groups): p* ≤ 774·max(N/ξ², √N) in rank 2 (exact version only) (N ≥ 4·10^13, 1198 ≤ ξ ≤ N); p* and p*_0.99
  at most 601·9^r times the corresponding maximum in rank r (N ≥ 10^10·(5·9^r)^10, 6250·81^r ≤ ξ ≤ N); and
  p* ≤ (20ℓ²+1)·max(N/ξ², √N) in (Z/ℓZ)^r for ℓ prime (N ≥ (576ℓ)², 64ℓ ≤ ξ ≤ N; exact version only).
- Corollary 2.4 (version 2): the same bound (20ℓ²+1)·max(N/ξ², √N) in every group of order N ≥ (64ℓ)^4 with an
  elementary abelian ℓ-subgroup of order at least √N, for 64ℓ ≤ ξ ≤ N; this includes (Z/ℓ²Z)^r of every rank.
- Proposition 2.5 (version 2): k random lines of a subgroup V ≅ F_Q² (h = N/Q² cosets) are pairwise disjoint with
  probability k!·[y^k]((Q+1)(1+y)^Q − Q)^h / (h(Q+1)Q)^k; comparing this with (N)_{kQ}/N^{kQ} gives explicit violating
  systems in (Z/4Z)^6, (Z/4Z)^8, (Z/9Z)^4, (Z/9Z)^6 and (Z/25Z)^4 (least numbers of lines 33, 63, 37, 105, 97).
- Theorem 3 and Corollary 3.6 (forbidden values): let F be an arbitrary forbidden set (one per class of unknowns),
  let n_1 ≥ ... ≥ n_k be the sizes of the components with at least two unknowns, and let M_j count the roots g for
  which the translate of the j-th of them by g avoids F (translates counted with multiplicity). If each class c has at most N − |F_c| unknowns (singletons included), M_j > 0 for j ≤ k and
  n_1³ + ... + n_k³ ≤ (1/8)·min_{j≤k} M_j, the number of solutions in G \ F with distinct entries (within each
  class) is bounded below relative to the F-conditioned main term M_1···M_k·b_1^#(F)···b_k^#(F), times an exact
  factor N − |F_c(i)| − σ_{i−1,c(i)} for each component i of size one. Only the cubic condition ignores the components
  of size one (the capacity condition counts them), so |F| and p may be of order N when the hypotheses hold. The Lean formalization of the greedy
  process in Note 000108 of anthropics/crypto-notes gives a version with a common cap for all components; the paper
  proves it with individual caps and adds an exact identity and closed-form lower bounds for the main term.
- Theorem 4: coset examples with fewer solutions than (N−|F|)_p/N^e and fewer than M_1···M_k·(N−|F|)_p/(N−|F|)^p,
  which is M_1···M_k times the probability that p independent uniform vertices in G \ F are distinct; so neither
  expression is a lower bound in general.
- Theorem 5 (version 2): the bound of Theorem 3 and Corollary 3.6 with non-equations between components and
  excluded values, at the cost of the factor exp(−Σ_{j≤k} d_j(2.2 + 2.64·n_j·H) − 2.2·Σ_{j>k} d_j), where d_j ≤ 1/2 is the
  fraction of valid roots of component j that they exclude, provided at most a quarter of the allowed values of a
  class are used before each component of size one; without forbidden values and under the hypotheses of
  Corollary 6.4 of Note 000108, at least exp(−2.4v/N)·(N)_p/N^e solutions satisfy v non-equations (the note states 3.2;
  2.4 comes from not rounding the constants in its proof). The method is that of Note 000108, Theorem 6.3.

The proofs are written in the paper. The programs check finite instances and selected numerical constants used in
the proofs in exact arithmetic; they do not check the arguments on paper. The second program recomputes only part of
the quantities by separate methods; it also reruns the theorem checks of `micro_test.py` (not its base cases or
mutations), and its rank-3 plane and two-step rod calculations have no counterpart in `micro_test.py`.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 (PDF) and `make_figure1.py`, which draws it.
- `verify/`: the three programs of version 1 and the three programs `micro_test_v2.py`, `verify_independent_v2.py`,
  `stress_v2.py` for the statements added in version 2.
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-29.md`, `PRIOR_WORK_SWEEP_2026-12-30.md`: the literature searches.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements

Python 3.10 or later, standard library only, on a machine of either byte order; `micro_test.py` requires the
`array` type code `H` to have 16-bit items (it asserts this), as on all common platforms. Redrawing Figure 1 needs matplotlib.
No network access is needed.

## How to verify

Run in `verify/`. Time: under 6 minutes for all programs together, each program under 2 minutes in the archived logs (one core of an Apple M5 Max).

| Command | Last line of output |
|:---|:---|
| `python3 -B micro_test.py --base` | `BASE_CASE_OK: 5/5 base-case controls verified in exact integer/rational arithmetic.` |
| `python3 -B micro_test.py` | `PATARIN_MIRROR_MICRO_TEST_OK: planes=18 z101_k6=7564331067 q97_wedges=258819168144 thm3_instances=329 thm3_multiorbit=42` |
| `python3 -B verify_independent.py` | `VERIFY_INDEPENDENT_OK: backtrack_cross_checks=43 markov_tilt_checks=32 chain_evals=32 identity_all_steps=21 omega3_max=922 lem35_thm3_4=34 lem35_nonzero_R2=17 thm3_r1=614 thm3_r2=53 q113_wedges=648632381056` |
| `python3 -B stress.py` | `STRESS_OK: independent recomputation, boundary cases, -O refusal on all 3 scripts, and 19 mutations rejected.` |
| `python3 -B micro_test_v2.py` | `MICRO_TEST_V2_OK: prop25_enum=30 violations=5 cor24_grid=5558 thm5_instances=240 special_case=45` |
| `python3 -B verify_independent_v2.py` | `VERIFY_INDEPENDENT_V2_OK: prop25_enum=12 violations=5 cor24_grid=4242 thm5_exact_chain=184 d_half=38 special_case=24` |
| `python3 -B stress_v2.py` | `STRESS_V2_OK: 81 counts equal between Method A and Method B, 8 series equal, 9 boundary cases, 8 mutations rejected, -O refused by 6 scripts.` |

`python3 -O` is refused by every program, and `python3 -B micro_test.py --mutate` and `python3 -B micro_test_v2.py --mutate` must fail.
`python3 -B verify_independent.py --json out.json` also writes a partial JSON summary (computed values together with some fixed constants and counts) to `out.json`.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
