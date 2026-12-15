# Referee report: rsd-unimodular-rank51 (2026-12-06)

**Verdict: PUBLISHABLE WITH CHANGES.** I found no mathematical error and no new result presented as known. The required changes concern verifier hygiene and citations. Items 1 and 2 below must be fixed before release.

## 1. Statements and gaps against title and abstract
- Title, abstract and Theorems 1-4 agree. The claimed range is exactly 1<=n<=51 plus even ranks 48 and 56. Rank 52 and above is honestly excluded (§7).
- My own LP (built from scratch, not reusing the authors' code) gives min f at u=1/64 of +0.1073 for n=51 and -5.04 for n=52. So the stopping point is a genuine limit of the method. A one-line remark to that effect would help.
- Theorem 1 (D_r-gluing) is correct as proved (UNIMODULAR_PROOF.md:64-98). I re-derived each step:
  - the subgroup analysis of D_r^*/D_r;
  - the primitive case, with the graph isomorphism φ and the lattice M' = M ∪ (M+v_2) being integral and unimodular;
  - the coset regrouping identity;
  - the use of Lemma 2.1 (translate inequality);
  - strictness from a^{r/4}+(1-a)^{r/4}<1.
  
  The norm-1-free hypothesis is used only to exclude Z^r. The theorem is therefore valid.
- Lemma 2.2 (E_8 splitting) is standard and correct.
- Induction (§4):
  - Norm-1 splitting is correct; Kominers Lemma 6.1 exists and says this.
  - Even n=40 and n=48 are handled. Odd norm-1-free lattices with E_8 or D_r (r>=5) are eliminated.
  - The remaining root systems are A_r, D_4, E_6, E_7. This gives N_2<=n(n+1), which is valid.
  - The IH is applied to all ranks <n, including M' of rank n-r. Rank 0 is handled.
  - Every lattice of rank 33..51 falls into one of these cases.
- Thm 2 (§3) and Thm 4 (§5): the ADE case splits are exhaustive.
  - Disjointness of the norm-6 shells of orthogonal components is correct.
  - The N_6(D_r)>=64C(r,6) and N_8(A_r)>=C(r+1,4)C(r-3,4) counts are right.
  - Thm 4 Case 2 has at most one A_r with r>=38, and the ρ_max formula is right.
  - M_24 and M_28 have dimension 3 with the stated bases.
- I checked the modular relations N_6 = 52416000+195660 N_2-48 N_4 and N_8 = 36957286800+61032448 N_2-8280 N_4 independently with SymPy and q-series. They also hold on explicit rank-48 and rank-56 lattices (D_48^+, D_24^+⊕D_32^+).
- Shadow formula: Θ_S = Σ(-1)^j 16^{-j} a_j ϑ_2^{n-8j} ϑ_4(q^2)^{8j}. I re-derived it via τ→1-1/τ with ϑ_4(q^2)^8 = ϑ_3^4 ϑ_4^4. It also agrees with Kominers Lemma 3.3.
- **Weakest step (dependency):** everything above rank 32 rests on unrefereed Kominers (AI-assisted, v1 only):
  - the n<=32 base case (Thm 1.1);
  - rank 40 (Prop 5.1, which covers 1<=m<=5);
  - the Hecke/shadow lemmas.
  
  Thm 2 is independent of it. §7 states this honestly. I recommend also citing primary sources for the Hecke and shadow facts (Rains-Sloane, *The shadow theory of modular and unimodular lattices*, J. Number Theory 71 (1998), which I did not open; Elkies 1995).

## 2. Verifier audit
- `verify_unimodular_proof.py` uses SymPy `QQ`/`Poly.count_roots`, with no floats in assertions. Every PASS follows asserts: the algebraic identity is checked by `expand(lhs-rhs)==0`, the pivot ratio is asserted rational and negative, and endpoints plus Sturm are asserted. I reran it with SymPy 1.14 in 1.15 s; the output ends "ALL ASSERTIONS PASSED" and the table values match the paper.
- `referee/independent_verify.py` (present only in pkgsrc; my scratch copy omitted `referee/`): stdlib `Fraction`, 168 asserts, 3 built-in mutations. I reran it in 0.28 s and it passes. It reads the same `odd_33_51_certificates.json` and parses the paper table. It is independent in the exact arithmetic but not in the choice of bases. Say so.
- My mutation tests of `verify_unimodular_proof.py` all fail as they should:
  - N2_max+25 gives n=51 Q0^R(1/64)<0;
  - ratio 61→62 gives the Thm 2 Case A endpoint -0.53;
  - ratio 38→39 gives Thm 4 Case 1 endpoint -1.01.
- My own float LP (own series code, row-scaled, 400-point grid) reproduces the paper's Q0^R(1/64) column for n=33..51, e.g. 38.1515 at n=33, 11.768 at n=48, 0.1073 at n=51. This is an independent confirmation of the certificates.
- `test_explicit_lattices.py` passes. It checks the Thm 1 identity and the Hecke/shadow series numerically (mpmath) on 13 explicit lattices; this is a sanity check, not proof.
- **Broken shipped scripts** (the paper's claim that all scripts exit 0 only if every assertion holds is false for these):
  - `verify_all_theorems_pure_rational.py` crashes with IndexError at n=41 ("NOT a single pivot!"). It is a stale multi-piece variant that imports numpy/scipy and `build_exact_certificates_33_51`.
  - `verify_r48_r56_and_odd45.py` fails with `ModuleNotFoundError: test_even_56_64`.
  - README says "stdlib only", yet `build_exact_certificates_33_51.py` and `certify_odd_33_51_clean.py` need numpy/scipy. They are certificate generators and are not needed to verify.

## 3. Prior art (searched 2026-12-06)
- Kominers arXiv:2606.01347v1 is the only version. Theorem 1.1 (n<=32, even rank 40) and Prop 5.1 are as quoted. §7 ("Boundary of the Coefficient Method") names rank 33 and rank 48 as boundaries.
- Uygun Zenodo 24602692 and 24602654 have conceptrecids 22250351 and 22252046. Both hold the same 80-page PDF "33v44.pdf", whose cover page reads "Ranks 33-39" (Sept 2). The bundle includes rank 40-44 certificates, and 24600803 (rank 40) and 24601913 (rank 44) exist. Nothing beyond 44. Searches for other records found nothing claiming rank 45 or above.
- Shi-Dai-Solé arXiv:2611.19749v3: Thm 3 covers extremal Type II, Thm 4 is the Type II genus average (Θ_G ≤ Θ_{E8^k}), Thm 5 is extremal Type I. No rank 48 or general result.
- arXiv API searches on "Gaussian mass"/"reverse Minkowski" and unimodular returned only Kominers, Shi-Dai-Solé, Kominers 2606.03482 (Construction A) and 2605.26803 (Poisson no-go). Nothing claims 45..51, 48 or 56. I did not query OpenAlex (rate-limited, HTTP 429), so the OpenAlex citer search in the paper's claim is unverified by me.

## 4. Citation checks
- Micciancio-Regev Lemma 2.9 (ρ_{s,c}(Λ)≤ρ_s(Λ)): confirmed in the author version. I did not check the SICOMP numbering.
- RSD Thm 1.6 (s^2 bound (n+2)/(2π), and the "all t for n<=4" consequence) is correct. Eq. (4) is in §1.5, but there it is posed as a "more ambitious goal". Replace "Formulated the general conjecture" with "posed as open".
- Kominers: Lemmas 2.1, 2.2, 2.3, 3.1, 3.3, Prop 5.1, Lemma 6.1 and Thm 1.1 all exist as cited.
  - **Mis-citation:** the bound 3/4<=e<1 is Kominers eq. (12) in §5, not "Lemmas 2.1-2.2" (paper line 21).
  - Kominers uses q=e^{-t}; the paper's q=e^{-πt} conversion is fine.

## Required changes
1. Delete or fix the two crashing scripts and the numpy/scipy imports. Correct the README "stdlib only" line and the §6 "all scripts exit 0" claim. Ship `referee/` and `logs/` in the zip, since the README and abstract cite them.
2. Soften "two independent verifiers" (abstract, line 9). They share `odd_33_51_certificates.json`. Say the second is an independent exact re-check of the same certificates.
3. Fix the line-21 citation (e bound is Kominers (12)). Rephrase the RSD conjecture wording. Add primary citations for the Hecke and shadow facts.
4. State explicitly in the abstract that Thm 3 and Thm 4 are conditional on unrefereed Kominers Thm 1.1 and Prop 5.1.
5. Optionally note that the method fails at n=52, and clarify that the Uygun records are one bundled PDF.

## Replays run
`verify_unimodular_proof.py` (pass, 1.15 s), `referee/independent_verify.py` (pass, 0.28 s), `test_explicit_lattices.py` (pass), the two stale scripts (crash), 3 mutation tests (all fail as required), my own LP for n=33..55, and my own modular-coefficient checks.
