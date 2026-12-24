# Prior-work search, 2026-12-23

Question: is any of the results of the paper already known? In particular, has anyone answered Burichenko's question (arXiv:2211.03404v1, Remark after Theorem 1) whether a decomposition of ⟨3,3,3⟩ shorter than 27, "say, 26", can be invariant under his group S₄×S₃; and are there 2024–2026 results on symmetric decompositions of ⟨3,3,3⟩ over ℂ or 𝔽₃, or on the symmetry group of a decomposition of length at most 23?

## Channels and queries

Queries (in words): "symmetric decompositions of 3x3 matrix multiplication tensor"; "invariant decomposition matrix multiplication S4 x S3"; "automorphism group of a short algorithm for 3x3 matrix multiplication"; "matrix multiplication tensor decompositions with symmetries"; "cyclic invariant rank decomposition matrix multiplication lower bound".

| Channel | What was searched | Result |
|---|---|---|
| arXiv (API) | the queries above; abstract searches for "matrix multiplication" with symmetric / invariant / automorphism / "symmetry group" / Laderman; author Burichenko; sorted by date | no answer to the question; relevant hits listed below |
| OpenAlex, Semantic Scholar, Crossref | the queries; works citing arXiv:2211.03404, 2211.06485, 1801.00843, 2402.01011; later works of their first authors | citers of 2211.03404: only Burichenko's own Part II and his 2026 journal paper; citers of 2211.06485: Li, Bao, Zhang (Linear Algebra Appl., arXiv:2303.09754) |
| Math-Net.ru | pages and forward citations of Tr. Inst. Mat. 30 (2022) 99–116 and 31 (2023) 101–111; Burichenko's later papers | both cited only by Burichenko, Mat. Zametki 119 (2026) |
| zbMATH Open, TheoremSearch | the queries | nothing on invariant decompositions of ⟨3,3,3⟩ |
| Zenodo (REST API) | the queries; "matrix multiplication" with symmetric / invariant / automorphism / "symmetry group" / "3x3"; Burichenko; Laderman | relevant hits listed below |
| Hexagon (hexagonmath.org, works API, all pages) | matrix multiplication; tensor rank; symmetric; invariant; automorphism; decomposition; Strassen; rank | no work on invariant decompositions of ⟨3,3,3⟩ |
| GitHub (repositories, code, pull requests, forks) | the queries | no relevant repository |

No channel failed. The OpenAlex queries were answered through the Semantic Scholar and Crossref fallbacks.

## Relevant hits, read

- Burichenko, arXiv:2211.03404v1 and arXiv:2211.04032v1 (Tr. Inst. Mat. 2022, 2023), source read: Theorem 1 excludes S₄×S₃-invariant decompositions of length ≤ 23 over ℂ; the Remark after Theorem 1 asks about shorter invariant decompositions than the standard one. Our Corollary 1 answers this question.
- Burichenko, arXiv:2211.06485v1, source read: Theorem 2 (the symmetry group of a decomposition of length ≤ 22 embeds in S_l×S₃), Proposition 5, Theorem 8, Proposition 9 (no element T(a,E,E) for l ≤ 22), Section 6 (asks for further restrictions). Journal version Mat. Zametki 119 (2026) 168–180 / Math. Notes 119 (2026) 203–213, abstract read: the embedding for l ≤ 23. Over ℂ the embedding excludes every prime p > l, so Theorem 4 is new over ℂ only for p = 17, 19 and for p = 23 at length 23; neither paper treats other fields or primitive groups (Theorem 5). Theorems 4 and 5 use his argument for elements fixing every term, with credit.
- Burichenko, Diskr. Mat. 36 (2024) 15–45, full text read: Theorem 1, the bilinear complexity of 3×2 by 2×3 matrix multiplication is 15 over every commutative ring; Section 1 lists the ranks 7 and 11 of ⟨2,2,2⟩ and ⟨2,2,3⟩ over an arbitrary field. Used in Theorem 4.
- Burichenko, Diskr. Mat. 37 (2025) 6–49 (truncated matrices 4×2n), abstract read: a technical result on fast matrix multiplication; not about symmetric decompositions.
- Ballard, Ikenmeyer, Landsberg, Ryder, arXiv:1801.00843v1: cyclic-invariant decompositions and a decomposition of length 23 invariant under ℤ₄×ℤ₃; no lower bounds. Credited (Computational result 1 uses a conjugate of a scheme of this type).
- Yang, arXiv:2402.01011v1, source read: over ℤ/2, SAT excludes decompositions of length ≤ 21 invariant under ⟨σ,τ⟩ or ⟨σ, T(F,F,F)⟩ and of length ≤ 15 invariant under σ. Different field and groups; cited.
- Wang, arXiv:2609.06725v2, source read: Theorem 1.2, R(⟨2,3,3⟩) = 15 over 𝔽₃. Cited as an independent proof of a special case of Burichenko's 2024 theorem.
- Ivanov, GitHub AIV5/mmrank22 (commit 155017bf97, Lean 4, not refereed): R(⟨3,3,3⟩) ≥ 22 and the bounds for ⟨3,2,s⟩ and ⟨2,2,n⟩ over every field. The bound 22 already gives invariant-rank lower bounds 22 for every group, so the code's certificates for C₄×S₃ (≥ 22) and A₄×C₃ (≥ 21) are reported only as Remark 1, with no claim; not used elsewhere.
- Chiantini, Hauenstein, Ikenmeyer, Landsberg, Ottaviani, arXiv:1706.05074, Section 1 read: the splitting of ℤ₃-invariant tensors into Sym³ ⊕ Λ³ and the skew part of matrix multiplication as the structure tensor of gl_n. Arrondo, Bernardi, Macias Marques, Mourrain, arXiv:1811.12725, Section 4 read: skew-symmetric ranks of trivectors in Λ³ℂ⁸ (4, except three orbit types of rank 3, 3, 5). The trivector tr(X[Y,Z]) on sl₃ has a stabilizer of dimension 8 in gl₈ (exact computation, verify/sl3_trivector_orbit.py), so it lies in the open orbit (type XXIII, skew rank 4, Theorem 29 of arXiv:1811.12725v2). Hence the free-orbit bound k ≥ 4 of Theorem 1 already follows from these two papers over fields of characteristic 0; Theorem 1 is new only in positive characteristic. Cited.
- Li, Bao, Zhang, arXiv:2303.09754v2, abstract read: automorphism group of the standard algorithm and local dimensions of Brent solutions; no invariant-rank bounds.
- Tomar, Rousseau, Rudich, arXiv:2612.19539v1 and Tomar, arXiv:2610.11823v3 (source read: main theorem R_𝔽₂ = 23) / hexagon:2610.00548: R(⟨3,3,3⟩) = 23 over 𝔽₂; not about symmetric decompositions; cited for background.
- Vermeylen, Van Barel, arXiv:2404.16699v2: numerical cyclic-symmetric decompositions for rectangular formats; no lower bounds.
- Wu, Peng, Zenodo doi:10.5281/zenodo.24734990 (abstract read: every C₁₃-invariant decomposition over 𝔽₃ has length at least 39) and doi:10.5281/zenodo.25036142 (one orbit partition 1+3+6+12 of K₄×C₃ excluded at length 22). Cited; Proposition 1 concerns K₄×C₃ but gives only an upper bound.
- RakTikoo, Zenodo doi:10.5281/zenodo.24703573 (v1.5.0), archive read: over 𝔽₃, a census of group actions by parameter counts and an exclusion of a translation-invariant C₃×C₃ family; the groups differ from ours and no invariant ranks of our groups are claimed.
- Other Zenodo records on ⟨3,3,3⟩ (Arron 2026; Beuchert 2026; Stapleton 2026; Henry 2026) concern the unconstrained rank, completions of known schemes or formalizations; none treats invariant decompositions of our groups.

## Verdict

We found no answer to Burichenko's question, and no earlier proof of Theorems 2–5 (Theorem 4 over ℂ only for p = 17, 19 and p = 23 at length 23), Computational results 1–4 or Proposition 1. The lower bounds for C₄×S₃ and A₄×C₃ follow from Ivanov's bound and are not claimed. This is not a claim of priority.
