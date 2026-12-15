> Note for readers of this archive: the referee reviewed the working copy in which the paper was `PROOF.md`, the certificate was `certs/alg4_certificates.json` and the verifiers sat beside it. In this archive the paper is `paper/paper.md`, the certificate is `data/alg4_certificates.json`, the verifiers are in `verify/`, and one identifier was renamed (the source bundle of rational schemes is `data/source_schemes.json`). The reports are otherwise unedited. `REFEREE_ROUND2.md` is the second pass.

# Independent Referee Report — `alg4_class_group_rank`

**Date:** 2026-12-06  
**Verdict:** **PUBLISHABLE WITH CHANGES**

The core results (Theorems 1A–1C, 2A–2B, 3, 4B–4C) and certificates in `certs/alg4_certificates.json` are mathematically sound (including the zero-SAT exhaustive lower-bound engine), but formalization, attribution, self-containment, citation, and verifier gaps block release as written.

## Issues Found (`file:line`)

1. **Lean 4 statement weaker than prose (`lean/Alg4Lean.lean:160-174`; `PROOF.md:67,177`):** `hcf_p2_principal_in_OH` claims to prove $\mathfrak{p}_2\mathcal{O}_H = (1+i)\mathcal{O}_H$, but its 4th conjunct `ohMul ⟨1,-1,0,0⟩ ⟨1,0,-1,1⟩ = onePlusSqrtM5` merely re-proves $(1-i)\mid(1+\sqrt{-5})$ (redundant with conjunct 3 since $1-i=-i(1+i)$) and omits the Bézout inclusion $(1+i)\in\mathfrak{p}_2\mathcal{O}_H$ (e.g. $2(-1-i)+(1+\sqrt{-5})(i+\phi-i\phi)=1+i$). Unfinished scratch comments remain on lines 169–171.
2. **Known lemma presented as main theorem (`PROOF.md:16,147-153`):** Theorem 4A ($R_F(A)\ge 2\dim_F(I)+R_F(A/I)$ and complement restriction $\mu_{S,S'}:S\times S'\to A$) is the classical Alder–Strassen (1981) radical-removal lemma (Bürgisser–Clausen–Shokrollahi 1997, Ch. 17.2; $d$-fold generalization in Bläser–Mayer–Shringi, STACS 2023, Lemma 5). Also `PROOF.md:153` writes $1+J=A^\times$ instead of $1+J\subseteq A^\times$, and `148` omits "unital".
3. **Unproved claims & proof gaps:** `PROOF.md:52,104` cite unpublished internal draft `MSY_OPEN_PROBLEM_1_THEOREM.md` (violating `WRITING_STANDARD.md` §7.8); `58,73,76-78` state Theorems 1B–1C for all $m\ge 2$ without proving $m\ge 3$ or Part 1; `43` mixes $\mathcal{O}_{K,\mathfrak{p}}$ with $\mathrm{GL}(K_\mathfrak{p})$; `95-105` omits the localized $\mathcal{H}[T^{-1}]$ statement used in Theorem 2B and omits LLL $\delta>3/4$ (needed for $\|b_1\|^2 < 2\operatorname{Nrd}(a)$ on $D_4^*$); `14,114` state `(2, 1+i, 1)` while `alg4_certificates.json` stores `(2i, 1+i, 1)`.
4. **Citations & release format (`PROOF.md:28-33,183-207`):** `PROOF.md:28` credits rank-7 $M_2(F)$ uniqueness to de Groote (1978, *TCS* **7**(1), 1–24); uniqueness is in Part II (*TCS* **7**(2), 127–148). Omits Lysikov (2012, `arXiv:1206.5501v2`), references internal lab paths, and lacks References and AI-disclosure sections.
5. **Verifier assertion holes (`verifier_v1_py.py:188-198,361-391,595-631`; `verifier_v2_cpp.cpp:477-527,556-618,829-842`):** Neither V1 nor V2 checks that `bd["T"]`/`bq["T"]` equal $\mathbb{F}_2[G]/J^3$, that `Q8_mul_table` is non-abelian ($C_8$ also has `ord2==1`), or that Theorem 1B's matrices generate $M_2(\mathcal{O}_K)$, $\mathfrak{p}_2$, and $\mathfrak{p}_2^{-1}$. V2 omits `source` cross-checks, spurious-prime checks on `constructive_transform`, Farkas-vs-`irreducible_primes` matching, and Theorem 1C algebra generation. V1 omits checking uncertified odd primes when `constructive_transform` is `null`.

## Required Changes

1. Fix `Alg4Lean.hcf_p2_principal_in_OH` to prove an explicit Bézout witness for $(1+i)\in\mathfrak{p}_2\mathcal{O}_H$, and remove scratch comments.
2. Reframe Theorem 4A as a cited classical lemma (Alder–Strassen 1981; Bläser–Mayer–Shringi 2023, Lemma 5), add "unital", and fix $1+J\subseteq A^\times$.
3. Make Theorems 1A/2A self-contained (or cite a published DOI), prove general $m\ge 2$ in Theorems 1B–1C (or narrow to $m=2$), state $\mathcal{H}[T^{-1}]$ and $\delta>3/4$ in Theorem 2A, fix $\mathcal{O}_{K,\mathfrak{p}}$/$K_\mathfrak{p}$, and reconcile `(2i, 1+i, 1)` with the JSON.
4. Fix de Groote (1978 Part II), cite Lysikov (`arXiv:1206.5501v2`) and Makarov (1977), strip internal paths, and add References + AI disclosure.
5. Close all verifier holes above in V1 and V2 (and add regression tests matching M1–M3 below).

## Prior-Art Findings (2026-12-06)

Searched arXiv API, DROPS/LIPIcs, web, and Zenodo (unauthenticated OpenAlex hit IP rate limit). Verified: Moran–Schwartz–Yuan (`https://arxiv.org/abs/2602.13171v1`, Prop. 3 & §5 Open Problem 1 match verbatim); Howell–Lafon (1975, TR 75-245, `https://www.theworld.com/~sweetser/quaternions/ps/cornellcstr75-245.pdf`, uses $1/2,1/4$ denominators, not $\mathbb{Z}$-integral); Lysikov (`https://arxiv.org/abs/1206.5501v2`, $R_F(\mathbb{H}_F)=8$ and $\infty$ orbits); Bläser–Mayer–Shringi (STACS 2023, `https://doi.org/10.4230/LIPIcs.STACS.2023.12`, Lemma 5 covers Theorem 4A). No prior work found for Theorems 1A–1C, 2A–2B, 3, or 4B–4C.

## Replays and Adversarial Mutations (`a scratch directory`)

- **Full `run_all.sh` (clean Lean rebuild):** `PASS`, `15.25s` wall (`V1: 6.86s`, `V2: 1.282s`, `Lean 7/7` clean).
- **`claim_check.py`:** `0 BANNED, 1 REVIEW` (`PROOF.md:104`). **`cite_check.py`:** `0 NOT FOUND, 1 UNCHECKED` (`2602.13171`, local SSL error; verified via `curl`).
- **Referee mutations:** **M1** (zero `B_D["T"]` & witness) → `V1=0, V2=0` (missed); **M2** (trivialize Thm 1B to integral matrices) → `V1=0, V2=0` (missed); **M3** (inject prime `101` in `seed_4`) → `V1=1, V2=0` (V2 missed); **M4** (corrupt `Z[D4]` witness) → `V1=1, V2=1` (rejected). Independent check confirmed `alg4_certificates.json` itself satisfies every omitted invariant.
