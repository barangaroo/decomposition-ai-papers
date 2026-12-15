# Shared reduction lemmas (arXiv:2611.34855v1, Section 1): hand audit

Checked by hand on 2026-11-28 against the v1 text (`reference/arxiv_2611.34855v1.txt`, lines 157–174). Not machine-checked.

## Lemma 1.2 (positive definite even lattice of rank ≤ 21 embeds in an even unimodular lattice of rank 24)

**Verdict: correct as written.** Steps:

1. *Rational embedding of E ⊗ ℚ into U ⊗ ℚ, U = E₈³.* Diagonalise E ⊗ ℚ as ⟨a₁,…,a_n⟩, n ≤ 21. At step k the orthogonal complement W in U ⊗ ℚ has dimension 25 − k ≥ 4 because k ≤ 21. W is positive definite, so W ⊕ ⟨−a_k⟩ is indefinite of dimension ≥ 5 and is isotropic by Meyer's theorem. An isotropic vector (w, t) has t ≠ 0 (otherwise w ≠ 0 would be isotropic in the definite W), and w/t has norm a_k. Correct; the bound "rank ≤ 21" is exactly what makes dim W ≥ 4 at every step.
2. *D = U + E, A = D\* = {u ∈ U : (u, E) ⊆ ℤ}.* D is finitely generated of full rank, so a lattice; D\* = U\* ∩ E^# and U\* = U. Correct.
3. *P = A + E is even.* A ⊆ U is even, E is even, (A, E) ⊆ ℤ by definition, so (a + e)² = a² + 2(a, e) + e² is even. Correct.
4. *P\* = P.* A ⊆ P gives P\* ⊆ A\* = D, so y ∈ P\* is u + e with u ∈ U, e ∈ E; (y, E) ⊆ ℤ and (e, E) ⊆ ℤ give (u, E) ⊆ ℤ, so u ∈ A and y ∈ P. Integrality gives P ⊆ P\*. Correct.
5. Rank 24 and positive definiteness: P ⊂ U ⊗ ℚ contains the full lattice A. Correct. The embedding need not be primitive, as the paper says; nothing later needs primitivity as far as Section 1 goes (each dimension's section must be checked for this separately).

The statement is classical in spirit (Nikulin-type embedding results give more), but the proof given is self-contained and complete.

## Lemma 1.3 (paired lattice sections)

**Verdict: correct as written.** With v_i² = q, (v_i, v_j) = ±1, w ⊥ span(v_i) ⊕ T, w² = 2(q − 2), x_i^± = w/2 ± v_i/√2:

- (x^±)² = (q − 2)/2 + q/2 = q − 1 (even, since q is odd); (x, w) = w²/2 = q − 2; x⁺ + x⁻ = w; (x_i⁺, x_i⁻) = (q − 2)/2 − q/2 = −1.
- Distinct pairs: (x_i^±, x_j^±) = (q − 2)/2 ± (v_i, v_j)/2 = (q − 2 ± 1)/2 ∈ ℤ because q is odd.
- The ℤ-span of w, the x_i⁺ and a basis of T has integral Gram matrix and even generators, so it is even; it is discrete because every element pairs integrally with a fixed basis of the real span. Rank r + 1 + rank T. All x_i^± lie in w/2 + span_ℝ{v_i}.
- Last assertion: Lemma 1.2 applies when r + 1 + rank T ≤ 21.

For q = 5: w² = 6, x² = 4, (x, w) = 3. With r = d spanning, r + 1 + rank T ≤ 21 gives rank T ≤ 2, 1, 0 for d = 18, 19, 20, so T = A₂, A₁, 0 as stated. Correct.

## Lemma 2.2 (dimension 18: ≥ 57 lines force cosine 1/5 and full span)

Arithmetic re-done: 57 > 2·18, so the cosine is 1/q with q odd (Lemmens–Seidel Thm 3.4, cited). At q = 3, at most 2·18 − 2 = 34 lines (cited, Lemmens–Seidel Thm 4.5). Cauchy–Schwarz on the nonzero eigenvalues of the Gram matrix: 57² ≤ r · 57 (1 + 56/q²), r ≤ 18 ⇒ q² ≤ 336/13 ≈ 25.85 < 49 ⇒ q = 5 (given q ≠ 3), and then r ≥ 57·25/81 = 475/27 ≈ 17.59 > 17 ⇒ r = 18. **Correct.**

## What this does not show

These three lemmas are the shared front end. They reduce each dimension to finite lattice problems; the upper bounds rest on the dimension-specific sections (2.3–2.7, 3.2–3.6, 4.2–4.6) and their computations, audited separately in `independent/d18`, `d19`, `d20`.
