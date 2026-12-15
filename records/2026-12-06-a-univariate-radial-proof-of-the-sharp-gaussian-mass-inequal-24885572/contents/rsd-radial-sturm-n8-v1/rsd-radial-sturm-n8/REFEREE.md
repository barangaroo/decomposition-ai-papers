# Referee report: rsd-radial-sturm-n8 (2026-12-06)

**Verdict: PUBLISHABLE WITH CHANGES.** I found no mathematical error and no verifier defect. The changes below concern a sibling record, overstated wording, citation attributions and packaging.

## What I checked
- **Statements.** Theorem 1 (weakly stable, n<=8, equality iff Z^n) matches the abstract. The title says "stable"; the theorem covers weakly stable lattices.
- **Hand re-derivations, all correct.** Lemma 3.1 (eq. 3-5), Lemma 3.2 (identity 8, eq. 6-7), Lemma 3.3 (Laguerre generating function), Prop 3.4 (a) and (b) with all signs, Sec 4.1 (t>=1 by duality, Omega_n, bound 13), Sec 4.2 (unimodality of x^2 e^-x, s-interval), and Sec 4.6 (induction, equality case, weakly stable step via a contracting map).
- **Numerics I wrote.**
  - Finite differences confirm (3), (4), (5), and n*g'' = quad - sum(u e^-u) + n*c*g'(0) on a random 4-d lattice (agreement ~1e-7).
  - Delta_X Theta_{Z^8}(1) = -0.3579, and Delta_X Theta_{Z^n} > 0 for n=5,6,7 on t in [0.3,3].
  - Random search over lattices with lambda1, lambda1* >= 1 in n=5,6,8 found no ratio Theta_L/Theta_{Z^n} above 0.96.
- **Independent replay (mpmath 40 digits, Laguerre via mpmath, not the package code).** All 39 leaves: F_p>0 and F_d>0 on a dense grid, and the leaf gap (10) evaluated on a (U,V) grid at both s-endpoints. No failure; minimum gap 0.030516, equal to the verifier's. Runtime 89 s.
- **Paper's n=5 polynomials (4.3)** match the JSON and sympy exactly. Real roots 3.104 < 3.14 and 2.781 < 2.81.

## Verifier replays (`python3 -I`, Python 3.9.6, scratch copy)
- verify_sturm_n5_n8: 0.18 s. verify_sos_n5_n8: 0.22 s. verify_sturm: 0.19 s. verify_sos: 0.14 s. All pass and match the paper's numbers.
- Arithmetic is Fraction only. Sturm uses a square-free check plus p(a)>0 plus leading coefficient. SOS checks the exact identity x*A+B with gcd(B)=1.
- Both assert coverage (children inherit parent bounds, split strictly inside), root box >= Omega_n, and U1>2.
- PASS lines come after assertions; no saved flags are read.
- **My mutations, all rejected.** (a) n=8 leaf weights replaced: Sturm "poly_eval(Fp,U1)>0" failed and SOS "EXACT SOS equality FAILED". (b) n=8 root U_top lowered to 49/10: "U_top < (n+2)/2".

## Issues
1. **Sibling record (blocking for consistency).** `rsd-weak-stability-n12` (same author, same day) claims n<=12. This paper's Sec 6 (paper l.262-263) says n>=9 is out of reach and that a theorem would need bivariate exact SOS. That is stale or contradictory if both ship. l.37 "no earlier proof" is true only while the sibling is unpublished. Either cite the sibling and justify this as the lighter proof, or hold this one back. Registry has no entry for either yet.
2. **"Bypass" wording is loose (l.16, l.47).** The method is a proof by contradiction from stationarity and g''<=0. It is not a Poisson certificate of Theta_L<=Theta_{Z^n}, so Kominers' no-go (arXiv:2605.26803 concerns scalar Poisson certificates) does not apply. That justification is sound and should be stated. But "staying strictly positive past the n=8 sign change of Delta_X" is wrong: 31 of 39 leaves use lambda_iso=0 or small, and no directional quantity is shown positive. Only the combination contradicts <=0. Reword.
3. **Cites.** l.210 cites Prop 2.5(i) for lambda1>=1. In RSD (i) is duality; lambda1>=1 follows from the definition (and (ii)'s proof). Fix. I confirmed in the sources: RSD Thm 1.6, Claim 7.1, Props 7.2-7.3, Cor 7.4, Lemma 2.3, Prop 2.5(i)-(iv); ERS-D Thm 1.3, Prop 2.2 item 4, Eq (1); Kominers 2605.26803 Thm 1.1, Cors 1.2-1.3, Cor 5.1, Thm 5.2; Kominers 2606.01347 Thm 1.1 (rank <=32, rank 40); Uygun zenodo.24602692 (2026-11-27). Heimendahl et al. exists (abstract only checked).
4. **l.226 overclaim.** "Every verifier contains negative mutation self-tests... splits, coefficients, SOS weights." verify_sos_n5_n8 has only one test (negated weight). Either add tests or soften.
5. **Independence is partial.** The two verifiers share one author, tree logic and gap formula; only positivity and exp/pi bounds differ. Say so. The step from (10) to the verifier gap is paper-only (I re-derived it).
6. **Sec 4.4/4.3 inconsistency.** n=5 Theorem 2 is described via 4.3 but verify_*.py n=5 checks a different t-interval certificate (l.250). 4.3 also omits the U>=(n+2)/2 case.
7. **Packaging.** README refers to `logs/` and included referee files that are absent from the reviewed copy. Zenodo metadata title differs from the paper title.

## Required changes
1. Resolve the n12 overlap (cite it or merge), and update Sec 6 and l.37.
2. Fix l.16 and l.47 wording as in issue 2.
3. Fix the Prop 2.5(i) attribution (l.210).
4. Correct l.226, and state the limited independence.
5. Reconcile 4.3/4.4 with the n=5 certificate.
6. Fix README, logs and title.

## Prior art (searched 2026-12-06)
- arXiv: 1611.05979, 2201.05201, 2605.26803, 2606.01347, 2606.03482, 2611.19749 (Shi-Dai-Sole: families only, conjecture still open), 2605.25126. None proves n=5..8 for general stable lattices.
- Zenodo API (several queries): no competing record. Uygun 24602692 is integral unimodular only.
- OpenAlex citer list was rate-limited (33 citers, titles unavailable). Residual risk; rerun.
