# Patarin's mirror inequality fails at component size N^(1/4) in linear groups; one public permutation gives N^(t/(t+1)) PRF security given large cyclic quotients

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026, Zenodo DOI assigned at upload. Preprint, not peer reviewed. Proofs on paper;
finite cases checked by computer; 34 supporting statements checked in Lean 4.

G is a finite group of order N. The paper proves:

- Theorem 1: systems of equations P_a = P_b·λ whose components are cosets of non-abelian ring-affine subgroups violate
  Patarin's mirror inequality at component size ξ ≍ N^(1/4) in GL_2m(F_q), SL_2m(F_q), PSL_2m(F_q) (m ≥ 2),
  at ξ = N^((m+1)/(2(2m+1)) + o(1)) in Sp_2m(F_(2^r)) (m ≥ 2, 2^r ≥ max(2m+1, 2048)), and at ξ ≍ N^(1/3) in SL_2(F_q)
  and PSL_2(F_q); in each family this is twice the exponent that abelian subgroups allow (known bounds, reproved).
- Theorem 2: for sets D_1, D_2 and the fraction α_2 of key pairs that separate them,
  α_2 (|D_1|/N)(|D_2|/N) ≤ 1/D(G), where D(G) is the least degree of a nontrivial irreducible representation; a t-way
  version; D(SL_n(F_q)) ≥ q^(n−1) − 1 for n ≥ 3; and exact separated domains from cyclic quotients such as det on GL_n(F_q).
- Theorem 3: with one public permutation π called t ≥ 3 times and t + 1 keys, F_K(x) = K_out·π(K_1 ι_1(x))···π(K_t ι_t(x))
  has adaptive advantage O(q_π^t q_c/(α_t N^t) + q_c^(t+1)/(α_t N^t) + (q_c² + q_π q_c)/(α_t N²)), with explicit
  constants for t = 3, 4, 5, and a t-permutation version for every finite group. The exponent t/(t+1) is optimal for t calls
  (in their generalized key-alternating model) by the generic attack of Guo, Guo, Li and Nan (IACR ePrint 2026/286); the paper's matching attack is an instance of it.
- Theorem 4: the product π_1(x)···π_k(x) of k ≥ 2 independent random permutations of any finite group has advantage at
  most min(2q²/(N(N−1)^(k−1)), 2q/(N−1)^(k−1/2)) for q ≤ N/4, and at q = N the advantage tends to 1 − 1/|G^ab| as k → ∞.

The programs check finite cases and constants in exact arithmetic; the Lean file checks the statements listed in Section
7.1 of the paper. Neither checks the analytic estimates, which are proved on paper.

## Contents

- `paper/`: the paper (PDF and Markdown source) and `figures/` with Figure 1 and `make_figure1.py`, which draws it.
- `verify/`: `micro_test.py` and `verify_independent.py` (two separately written exact programs), `stress.py`
  (comparison, boundary cases, 25 mutations, refusal of `python3 -O`), `verifier_results.json` (saved outputs),
  `theorem3_constants.py` (recomputes every constant of Theorem 3 from the formulas of Appendix A) and `expansions_check.py`
  (exact checks for the expanded proofs of Theorem 1(3) and Lemma 4.3).
- `lean/`: `GLnMirrorQuasirandomCore.lean` with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`.
- `logs/`: output of the programs and of Lean, run from a fresh copy of this archive (`axioms.log`: `#print axioms`).
- `PRIOR_WORK_SWEEP_2026-12-30.md`: the literature search; `ARXIV_RECHECK_2026-12-30.md`: four arXiv queries of that search
  that timed out, rerun.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## Requirements and replay

Python 3.10 or later, standard library only (redrawing Figure 1 needs matplotlib). No network access is needed.

    cd verify
    python3 micro_test.py --base
    python3 micro_test.py
    python3 verify_independent.py
    python3 stress.py
    python3 theorem3_constants.py
    python3 expansions_check.py

Expected last lines:

    METHOD_A_VERIFIED: T1(rings=6,der=7,quad=1,certs=1) T2(groups=5,det=2) T3(dp_t3=12,dp_t2=3) T4(pop=24,w4=8,lin=5)
    METHOD_A_VERIFIED: T1(rings=13,der=14,quad=4,certs=5) T2(groups=5,det=4) T3(dp_t3=26,dp_t2=3) T4(pop=36,w4=8,lin=13)
    METHOD_B_VERIFIED: T1(rings=13,der=14,quad=4,certs=5) T2(groups=5,det=4) T3(dp_t3=26,dp_t2=3) T4(pop=36,w4=8,lin=13)
    STRESS_VERIFIED: ast_zero_float=3/3 opt_refusals=3/3 live_method_a_eq_b=4/4 kfq_egf_cosets=5/5 mutations_killed=25/25
    RECOMPUTE_OK: all 18 Table 5 integers and all 18 exact values reproduced from Appendix A formulas
    CHECK_VERIFIED: 22 groups passed

Lean: install elan, then in `lean/` run `lake exe cache get` and `lake env lean GLnMirrorQuasirandomCore.lean`;
the output ends with 34 `#print axioms` lines, each listing a subset of propext, Classical.choice and Quot.sound.

Running time: about one minute for the six Python runs together; under a minute for the Lean file once Mathlib is built.

## Licence

Paper: CC BY 4.0. Code and Lean source: MIT (see `LICENSE`).
