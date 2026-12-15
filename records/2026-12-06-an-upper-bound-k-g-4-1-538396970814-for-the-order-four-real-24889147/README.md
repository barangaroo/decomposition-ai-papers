# An upper bound K_G(4) ≤ 1.538396970814 for the order-four real Grothendieck constant via H₄-symmetric polytopes (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889147.svg)](https://doi.org/10.5281/zenodo.24889147)

- **Read:** [geo4-kg4-h4.pdf](geo4-kg4-h4.pdf) · [web page](https://decomposition.ai/papers/grothendieck-kg4-h4/) · [Zenodo record](https://zenodo.org/records/24889147)
- **Cite:** [doi:10.5281/zenodo.24889147](https://doi.org/10.5281/zenodo.24889147) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** Grothendieck constant, Krivine bound, Coxeter group H4, Bell nonlocality, binary space partition, computer-assisted proof, Lean 4

## Abstract

We prove $K_G(4) \le 1.538396970814$ for the order-four real Grothendieck constant. Hence $\mathrm{SDP}_4(M) \le 1.538396970814\cdot\mathrm{SDP}_1(M)$ for every finite real matrix $M$. The proof is computer-assisted; ten structural lemmas are checked in Lean 4.36 and the rest is prose and cited. Preprint, not peer reviewed.

**Background.** The best published upper bound we found is Krivine's $K_G(4) \le \pi/2 \approx 1.570796326795$ (1979), still listed as the upper bound by Bene and Vértesi (arXiv:2609.35399v1, Table 1). The bound proved here is smaller by at least $0.032399355980$. The best lower bounds are $K_G(4) \ge 1.48579$ (Designolle, Vértesi, Pokutta, arXiv:2409.03739v4, Table 2b; exact) and $K_G(4) \ge 1.486092$ (Márton, Bene, Diviánszky, Vértesi, arXiv:2611.22893v1, §4.1, Table 4; exact denominator, floating-point numerator). We searched arXiv, a local listing of recent arXiv submissions, Zenodo (web search) and the web on 2026-12-06; the OpenAlex API returned HTTP 429 and the Zenodo API timed out that day. We found no earlier certified upper bound on $K_G(4)$ below $\pi/2$; this is not a claim of priority.

**Method.** The construction follows the polytope-shrinking and Frank–Wolfe local-polytope framework of Hirsch et al. (arXiv:1609.06114v4), Designolle et al. (arXiv:2302.04721v4) and Designolle, Vértesi and Pokutta (arXiv:2409.03739v4). It uses a centrally symmetric polytope in $\mathbb{R}^4$ with $6{,}480$ vertices, invariant under the Coxeter group $H_4$ (order $14{,}400$) and defined over $\mathbb{Z}[\phi]$, $\phi=(1+\sqrt5)/2$. The inradius of the polytope is certified by an exact $\mathbb{Z}[\phi]$ binary-space-partition cover of one fundamental chamber ($6$ leaves), and the Gram matrix is collapsed to $1{,}048$ signed orbits under $H_4\times\mathbb{Z}_2$. A rational local-polytope witness with residual at most $3.1515\times10^{-9}$ gives the bound.

**Verification.** Unzip, then run `bash verifiers/run_all_verifications.sh certs/cert_H4_m3240_v0.6590_LP.npz` (needs Lean 4.36.0, a C compiler, Python with numpy, mpmath and python-flint 0.9.0). It runs Lean on the ten lemmas, three independently written verifiers (C99 `__int128`: $1.538396971248$; Arb at 200 bits: $1.538396970814$; mpmath at 55 digits: $1.5383969708136$) and 17 mutation tests that must each be rejected. Runtimes and hardware are in the paper (Section 4) and `logs/`. The verifiers recompute the group, the vertices, the BSP cover, the orbit collapse and the final bound from the stored seeds and strategies; they do not check the prose steps.

**Scope and limits.** Not formalized in Lean: the finite-group chamber folding step, Cauchy–Schwarz on $S^3$, orbit-averaging preservation of the local polytope, and Lemma 1 of Designolle et al. (arXiv:2302.04721v4), which is cited. The C99 verifier uses `long double` square roots with explicit safety pads; outward-rounded arithmetic is in the Arb verifier. Classical sources (Grothendieck 1953, Krivine 1979 and others) were not read in full; they are cited through verified metadata and through the arXiv sources of the papers above. The solver sources in `src/` are not rerun by the verifiers. The text and code were produced with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [geo4-kg4-h4-v1.zip](geo4-kg4-h4-v1.zip) | 3,526,672 | `22850450c05b78c3ec1d47f5c5199ac2` |
| [geo4-kg4-h4.pdf](geo4-kg4-h4.pdf) | 131,556 | `483afaf0bd3b14b192c2e3321c53ea40` |

## How to cite

```bibtex
@misc{pullagurla_grothendieck_kg4_h4,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An upper bound K_G(4) ≤ 1.538396970814 for the order-four real Grothendieck constant via H₄-symmetric polytopes (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889147},
  url          = {https://doi.org/10.5281/zenodo.24889147}
}
```
