# Over ℂ, a decomposition of n×n matrix multiplication with a transitive finite cyclic group of sandwich symmetries has at least n³ terms

Preprint, not peer reviewed (2026-12-24; DOI 10.5281/zenodo.25587923).
Author: Aditya Reddy Pullagurla (decomposition.ai).

## What this is

A decomposition of the matrix multiplication tensor ⟨n,n,n⟩ into rank-one terms may be mapped to itself by the sandwich symmetries T(a,b,c): X⊗Y⊗Z ↦ aXb⁻¹⊗bYc⁻¹⊗cZa⁻¹. The paper proves, over every field K:

- Theorem 1: if a finite abelian group of triples (a,b,c) of invertible matrices, of order not divisible by char K, permutes the terms of a decomposition transitively, the decomposition has at least n³ terms. The bound is attained for every n (the standard decomposition with C_n³; one orbit of a cyclic group of order n³). The eigencharacters of the group satisfy the injectivity condition of Cohn and Umans for abelian groups.
- Theorem 2: if a cyclic symmetry that also permutes the three tensor factors acts transitively, the length is divisible by 3 (cyclic permutation of factors) or by 2 (exchange of two factors).
- Lemma 3 and Theorem 4 (extending an argument of Burichenko): a decomposition with a non-identity symmetry T(a,I,I), of infinite order or of finite order not divisible by char K, has length at least min over 1 ≤ d < n of R(⟨d,n,n⟩) + R(⟨n−d,n,n⟩) (ranks over the algebraic closure), with equality over algebraically closed fields.
- Corollary 5: for ⟨3,3,3⟩ the bound is 24 over every field, attained when K has at least 3 elements (using Burichenko's theorem that ⟨2,3,3⟩ has rank 15 over every commutative ring). Over ℂ the bound 24 also follows from Burichenko's published results; see the remark in the paper.

The proofs are on paper. The programs check the constructions, the identities used and the arithmetic, in exact arithmetic; they do not check the proofs.

## Contents

- `paper/` — the paper (Markdown source with the TikZ source of Figure 1, and PDF).
- `verify/check.py` — Checks 1–6 (equality cases of Theorem 1, identities of Theorem 2, Lemma 3, construction of Theorem 4, arithmetic of Corollary 5).
- `verify/stress.py` — recomputation by other routes (characteristic 0, rationals, a non-eigenbasis), boundary cases and 7 mutation tests.
- `logs/` — logs of a run from a fresh unzip, the `python3 -O` refusals and the checksum check.
- `PRIOR_WORK_SEARCH_2026-12-24.md` — dated search log. `LICENSE` — MIT for code, CC BY 4.0 for text.

## How to verify

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py     # under 5 s, last line: ALL CHECKS PASSED
python3 stress.py    # under 1 s, last line: STRESS PASSED
python3 -O check.py  # must refuse: "Verification requires assertions"
```

Times on an Apple M5 Max, one thread, Python 3.15. Standard library only; all arithmetic is exact.

Text and code were produced with substantial help from AI systems; the author directed the work.
