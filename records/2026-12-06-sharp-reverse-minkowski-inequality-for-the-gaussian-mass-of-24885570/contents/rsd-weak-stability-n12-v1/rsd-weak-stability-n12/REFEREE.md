# Referee report: rsd-weak-stability-n12 (2026-12-06)

**Verdict: PUBLISHABLE WITH CHANGES.** I found no mathematical error. The edits below concern packaging, citations and wording.

## What I checked
- **Theorem 1 as stated** matches the title and abstract: weakly stable, 1<=n<=12, equality iff L is isometric to Z^n.
- **Reductions I re-derived by hand:**
  - Lemma 3.2 (weakly stable to stable, equality case).
  - Lemma 3.3 (boundary exclusion, duality, the T_I/T_H/T_D constants).
  - Lemma 3.4 (the Laguerre generating-function proof).
  - Prop 3.5 (all four lower-bound pieces, signs, the S_Ind min, the D-side substitution).
  - Section 3.5 (domain: t<(n+2)/(2*pi) with pi_lo, a,b<G_n from Blichfeldt, t>=1 by duality).
  - Equality case: any L with Theta_L=Theta_Z^n is a global maximizer, so it is on the boundary, so it is Z^n.
- **Numerical checks I wrote:**
  - The Lemma 3.4 identity, using the verifier's own P/Q basis, on a random non-orthogonal 5-d lattice. Difference 1.7e-14.
  - Finite-difference h'(0) and h''(0) against the T_I and T_H formulas. They agree to 1e-7.
- **Cover of the domain.** Leaves tile [1,t_max]x[1,G]^2 by construction. Every split is asserted strictly inside the parent interval and each child inherits the remaining bounds.
- **Theorem 3.** The proof uses the LRR converse. Its dilation is correct: alpha=2*pi*t*beta gives det N >= (t*beta)^{j/2}.
- **Theorems 2 and 3 and Prop 4 check out on paper.** Prop 4 is correct but elementary.

## Verifier replays (Python 3.9.6, `python3 -I`, in a scratch copy)
- `verify_axisym_proof.py --test-mutations`: all 406 leaves verified, 5/5 built-in mutations rejected, 4.19 s.
- `verify_axisym_independent.py`: 406 leaves verified, 3.10 s. The paper reports 4.21 s and 3.26 s.
- I read both. Arithmetic is Fraction/integer only, with outward rounding and assertions behind every check.
- I ran three of my own mutations on cert_n12. Both verifiers rejected all three:
  - atom weight +1e-9 (identity failure)
  - lT +1e-9 (identity failure)
  - an SOS leaf replaced by a fake RSD_triv (rejected with an AssertionError)
- Atom degree is asserted <= d, so the truncating polynomial multiply cannot hide high-degree terms.

## Issues
1. `verify_axisym_proof.py:612-629` and the independent verifier's `main()`:
   - They do not assert that the certs cover exactly n=5..12 or that the leaf total is 406. A missing or duplicated file would still print "ALL ... VERIFIED".
   - The file name is not checked against `data["n"]`.
2. Paper line 4 and section 4.1 call the two verifiers "independent".
   - They have one author, one JSON schema and one transcription of Prop 3.5 (tH, tD, the leaf conditions).
   - The arithmetic layers differ (pi, exp, sqrt, Laguerre, minimum). The mathematics is not independently re-derived.
   - Say "two independent implementations of the same checker".
3. Paper line 173 (Lemma 3.3(2)):
   - Openness of int(S_n) under g near I is asserted ("only finitely many primitive sublattices of determinant <= 2") without argument.
   - Give a short proof, e.g. via a lower bound on lambda_1 and Minkowski's second theorem.
4. Paper line 29:
   - Bollauf–Lin (arXiv:2507.03178v2, Example 5) is a 6-dimensional isodual Construction A_4 lattice from a Z4 code, and it is not stable.
   - Their Fig. 3 shows ratio > 1 for all tau, not "on a parameter interval". Correct the wording.
   - Missing related work: Bollauf–Lin, arXiv:2403.16932v3 (maximum flatness over unimodular lattices, the same conjecture) and arXiv:2606.03482 (Construction A).
5. Paper line 38: "Theorem 3 directly applies Lemmas 3.1–3.3" is stale.
   - Theorem 3 uses only the variation argument of 3.3(3) and LRR.
6. Paper section 4.3 and the README:
   - They cite `sanity_check_identities.py`, `logs/`, SELF_CHECK and referee files.
   - None of these are in the package. Ship them or remove the references.
   - `generate_certificates.py` needs numpy and scipy. State that it is not part of the proof.
7. Paper lines 78-80:
   - "No purely radial inequality can certify" and "two-sided structural barrier" are informal.
   - Prop 4 is a one-line variant of the isodual counterexamples. State it as such and drop "barrier" or hedge it.
8. Theorems 2 and 3 are labelled as results without a novelty check.
   - Theorem 2 is a differentiated-Poisson identity and Theorem 3 is LRR applied at critical points.
   - Add "we do not claim priority", or search for prior statements.

## Citation audit (fetched sources)
- **RSD, arXiv:1611.05979v6.**
  - Theorem 1.6 is the extreme-parameter theorem.
  - Claim 7.1, Prop 7.2, Prop 7.3, Cor 7.4 and the end-of-section-7 equality remark are correct.
  - The tight inequality appears in Section 1.5, Eq. (4), in the LaTeX source.
- **LRR, arXiv:2610.29238v2.**
  - Thm 1.1 contains the converse.
  - Thm 1.7 is the C log n reverse Minkowski.
  - Lemmas 3.2 and 3.3 are the covariance and Hessian lemmas.
- **ERS Thm 1.3.** Correct, for s>n/2.
- **Kominers, arXiv:2606.01347.** Thm 1.1 and Props 4.1 and 5.1 are correct.
- **Kominers, arXiv:2605.26803.** Thm 1.1, Cor 1.2/1.3 (n>=8), Cor 5.1 and Thm 5.2 are correct.
- **Heimendahl et al. Section 5.4.** Dimension 32 is correct.
- **Uygun zenodo.24602692 and zenodo.22252047.** Both exist.
- **Shi–Dai–Solé, arXiv:2611.19749.** Exists, authors match.

## Prior art
No claim for general stable or weakly stable lattices with n>=5 across the middle window turned up in:
- the arXiv API
- Zenodo (several queries)
- about 65 Semantic Scholar citers of 1611.05979

OpenAlex was rate-limited (HTTP 429) today, so I did not use it. Citers I saw: Kominers x2, Shi–Dai–Solé, LRR, Bollauf–Lin x2, ERS, Heimendahl et al. All are integral, unimodular, Construction A, or asymptotic. RSD's n<=4 remains the strongest published general result. The claim is not known or beaten as far as I can find.

## Required changes
1. Add n-set and leaf-count assertions to both verifiers.
2. Reword "independent".
3. Prove the openness step in Lemma 3.3(2).
4. Fix the Bollauf–Lin statement and add the two missing references.
5. Fix the stale cross-reference.
6. Ship or drop the missing files.
7. Hedge Prop 4 and Theorems 2 and 3.
8. Record the prior-art queries and the OpenAlex gap in SELF_CHECK.
