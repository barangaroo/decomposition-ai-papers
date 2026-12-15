# A re-weighted bent-function step graphon for the Ramsey multiplicity of K₇: C_89d ≤ 0.6614789615 · 2⁻²⁰

**DOI:** [10.5281/zenodo.24734106](https://doi.org/10.5281/zenodo.24734106)  
**Zenodo record:** https://zenodo.org/records/24734106  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-02  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [k7-ramsey-multiplicity-v1.zip](k7-ramsey-multiplicity-v1.zip) (311,072 bytes, md5 `e9d477c70bf858d86b3630cdeb973f0a`)
- [k7-ramsey-multiplicity.pdf](k7-ramsey-multiplicity.pdf) (78,701 bytes, md5 `46838a36671bbf569d1afb52a8e8e4ec`)

## Description

An explicit step graphon $W$ on $1024$ equal blocks indexed by $\mathbb{F}_2^{10}$, with red density $A(x \oplus y)/10^6$ between blocks $x$ and $y$ (red inside the blocks) and blue density $1 - A(x\oplus y)/10^6$, has monochromatic $K_7$ homomorphism density $t(K_7,W)+t(K_7,1-W) = N/(2^{163}\,5^{107}) = 0.6614789614\ldots \cdot 2^{-20}$ for an explicit $118$-digit integer $N$. Hence $C_{89d} \le 0.6614789615 \cdot 2^{-20}$ for the Ramsey multiplicity constant of $K_7$ (row 89d of the optimization-constants table at teorth/optimizationproblems). No lower bound or optimality is claimed.
Whose construction this is. This is a re-weighting, on the same $0/1$ support, of the step graphon in the open, unmerged pull request #495 by Matt Van Horn (source mvanhorn/beat-alphaevolve, commit e7052491, directory c89d_k7_bent), which is built on the degree-$4$ bent function $Q' = Q \oplus 1_{F \cup G}$. The form $Q$ and the sets $F$ and $W$ are from Demirbas [Dem2026] (merged as pull request #462), who took the colouring by $Q$ with $F$ fractional from the $K_6$ construction of pull request #412 (Jacob). Our certificate satisfies $\mathrm{round}(A/10^6) = [Q'=0]$ at all $1024$ points; it sets the $7$ elements of $W$ to full red, splits the $32$ elements of $G$ into three densities ($0.123482$, $0.124524$, $0.125587$ instead of $0.144024$), and gives $56$ further elements with $Q'=1$ small red densities ($0.004519$ to $0.014434$). The values come from a floating-point local search seeded at pull request #495, rounded to multiples of $10^{-6}$ and then evaluated exactly.
Comparison (exact). The value is below pull request #495 ($0.6614986139 \cdot 2^{-20}$, upper rounding of its exact value) by $1.9652 \cdot 10^{-5} \cdot 2^{-20}$, and below the merged best value on the 89d page, $0.6825446529 \cdot 2^{-20}$ [Dem2026], by $0.0210657 \cdot 2^{-20}$; of that gap, $0.0210460$ is the improvement of pull request #495 over [Dem2026]. It is also below $0.6869 \cdot 2^{-20}$ (Deza, Franek and Liu 2012) and $0.835 \cdot 2^{-20}$ (Jagger, Šťovíček and Thomason 1996). The baseline it improves on is itself unmerged and not independently replayed.
Verification. Four evaluators compute the density exactly from the certificate and agree on the fraction: a clique counter written for the release check without reading the others (no symmetry reduction; it reproduces the published exact values of pull request #495 and [Dem2026] from text-only rebuilds, and agrees with brute force on $31$ small instances), and three verifiers written during and after the search. python3 verify/verify.py (standard library, under 1 s) checks the certificate, the structure above and the declared symmetries, assembles the exact value from the shipped counts and makes the comparisons; --recount recounts from the certificate ($5$ to $8$ minutes on $2$ threads).
Prior work searched (1–2 December 2026): the live 89d page, all pull requests and issues touching 89d, GitHub repository search, Zenodo, arXiv and web search. We found no value below this one.
Status: computer-assisted, self-archived, unrefereed, not independently replayed by a second party.
