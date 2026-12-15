# Self-check: bost-tensor-semistability v1 (WRITING_STANDARD.md)

Date: 2026-12-06. Status: Internal campaign package ready for owner review (not uploaded or published).

## Gates
- [x] `claim_check.py` on `notes/paper.md`: `0 BANNED`, `12 REVIEW` (every REVIEW hit justified below).
- [x] `cite_check.py` on `notes/paper.md`: `0 NOT FOUND`, `0 UNCHECKED`; all 7 arXiv IDs and 4 DOIs verified `OK` with matching titles.
- [x] Independent referee Pass 1 saved in `notes/REFEREE.md`; verdict: `PUBLISHABLE WITH CHANGES`.
- [x] Every Pass 1 change applied (Theorem 3 Step 2–3 replaced with unified $d_r \ge 1$ proof; all precision, citation, and verifier items fixed).
- [x] Independent referee Pass 2 re-refereed all changed proofs and scripts; final verdict: `PUBLISHABLE`.
- [ ] Release zip packaging and Zenodo upload (held pending owner authorization).

## Key values and scope match their source (§3, §4)
- Title matches Theorems 1–5 literally: polystability of rank-two tensor products (Theorem 3) and all-rank exterior-power slope bounds (Theorems 4–5).
- Numbers in Section 4 (`85` terms, `gcd=1`, `det(Psi)=-1`, `det(Psi4)=1`, `det(kappa_3)=-12`, Jacobian rank `30/30`, `606` distinct profiles, runtimes `2.73s`/`0.18s` SymPy and `0.06s`/`0.01s` pure Python) copied verbatim from fresh verifier outputs.

## Citations (§7) and prior work (§8)
- Every arXiv ID (`1008.1553v1`, `1109.2812v1`, `1203.0216v1`, `1211.3454v1`, `2206.00331v1`, `2611.28474v1`, `math/0010054v1`) and DOI (`10.2748/tmj/1325886284`, `10.1016/j.matpur.2012.09.009`, `10.5281/zenodo.24705596`, `10.5281/zenodo.24708330`) verified on 2026-12-06 via arXiv API, OpenAlex API, Zenodo API, and `cite_check.py`.
- Theorem/section numbers read directly in primary sources:
  - Chen–Yuan (`arXiv:2611.28474v1`): Theorem 1.2, Theorem 2.5, Lemma 7.2, Corollary 7.3.
  - André (`arXiv:1008.1553v1`): §3.3, §3.5 Questions 1–2, §4.1, §4.3.
  - Bost–Chen (`arXiv:1203.0216v1`): §1.2–1.3, Proposition 1.2.
  - Coulangeon (`arXiv:2206.00331v1`): Corollary 4.3.
  - Pei (`doi:10.5281/zenodo.24705596`): Theorem 1, Corollary 2, Theorem 4, Lemma 9, Proposition 11(c).
  - Pei (`doi:10.5281/zenodo.24708330`): Theorem 1, Corollary 2, Proposition 4, Lemmas 13–16, Proposition 17, Lemma 18, Section 7, Remark 21, Appendix A Certificates C1 & C3.
  - Anthropic (November 2026): Section 25, Remark 25.18, Remark 25.20.
- Unread sources labelled explicitly in Section 5: Hitchin (`arXiv:math/0010054v1`, terminology only; all properties proved in Lemma 4.1), Stuhler (1976) and Grayson (1984) (historical context as cited in André and Bost–Chen).
- Dated prior-work search statement (2026-12-06 across arXiv, OpenAlex incl. citers of André 2011 and Bost–Chen 2013, Zenodo, and web) included in Section 1.
- Borrowed methods credited explicitly in Section 1 ("Methods borrowed and credited").

## Verifiers (§10)
- Every verified output comes from assertions that can fail; zero saved flags; zero floating-point arithmetic.
- Dual independent implementations: `verify/verify_sympy.py` (SymPy 1.14.0) and `verify/verify_pure.py` (Python 3 stdlib only).
- Mutation tests (`--mutate`): 4/4 injected corruptions caught in both scripts.
- What the verifiers do not check is stated explicitly in Section 4.

## `claim_check.py` REVIEW hits (all 12 justified)
- `notes/paper.md:27` (`equivalently`): standard two-way equivalence between semistability of $\overline{E} \otimes \overline{F}$ for semistable bundles and $\mu_{\max}(\overline{E} \otimes \overline{F}) = \mu_{\max}(\overline{E}) + \mu_{\max}(\overline{F})$ (via Harder–Narasimhan filtration; Chen–Yuan `arXiv:2611.28474v1`, Theorem 1.2).
- `notes/paper.md:83,150,194,376,388,406,454,489,491,498,503` (`first`): ordinal/structural usage ("first equality", "first Harder–Narasimhan term", "First, ...", "We first prove ..."), not priority claims.

## Referee changes applied
1. Replaced Theorem 3 Steps 2–3 with unified $d_r \ge 1$ weighted-discriminant proof and extended Check D in both verifiers to all 606 distinct unordered profiles ($1 \le n \le 10$, $d_r \ge 1$).
2. Applied all Pass 1 precision, citation (Bost–Chen §1.2–1.3 / Prop. 1.2, Coulangeon Cor. 4.3, Pei Lemma 14 / Prop. 17), and verifier (`M_iso` computed from `c4`, docstring/path cleanup) fixes.
3. Applied all 3 Pass 2 micro-fixes ($\mathcal{O}'$ as semilocal Dedekind domain, Lemma 4.1(2) sign, `gen_profiles` deduplication to 606 multisets and comment/runtime sync).

## Not done / open (also in paper Section 5)
- Polystability of $\overline{E} \otimes \overline{F}$ for $\operatorname{rk}(E), \operatorname{rk}(F) \ge 3$ (André 2011, §3.5 Question 2).
- Full semistability of $\bigwedge^c \overline{U}$ for $\delta \ge 6$ and $2 \le c \le \delta - 2$ (André 2011, §3.5 Question 1; Anthropic Remark 25.20).
- Lean 4 formalization of Theorems 1–5.
