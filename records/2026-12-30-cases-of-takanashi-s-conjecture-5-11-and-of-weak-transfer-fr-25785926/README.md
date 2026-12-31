# Cases of Takanashi's Conjecture 5.11 and of weak transfer from G₂ to GL₇, assuming the Lean library constantterm/gln

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-30 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25785926.svg)](https://doi.org/10.5281/zenodo.25785926)

- **Read:** [g2-gl7-transfer-given-gln.pdf](g2-gl7-transfer-given-gln.pdf) · [web page](https://decomposition.ai/papers/g2-gl7-transfer-given-gln/) · [Zenodo record](https://zenodo.org/records/25785926)
- **Cite:** [doi:10.5281/zenodo.25785926](https://doi.org/10.5281/zenodo.25785926) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Automorphic Forms & Langlands
- **Keywords:** G2, Langlands functoriality, twisted endoscopy, triality, adjoint lifting, weak transfer, automorphic representations, Galois representations, Sato-Tate, conditional result

## Abstract

**Results.** For the split exceptional group $G_2$ over an arbitrary number field $F$: **Theorem 1** (unconditional) gives the defining equations of the common semisimple locus $X_{\mathrm{Ad}} \subset \mathrm{GL}_8$ of $\mathrm{Ad}(\mathrm{PGL}_3)$ and $(\mathbf{1}\oplus\mathrm{Std}_7)(G_2)$, and shows that every irreducible reductive subgroup of $\mathrm{GL}_8$ contained in $X_{\mathrm{Ad}}$ is conjugate to $\mathrm{Ad}(\mathrm{PGL}_3)$ or to one of four finite groups of orders 72, 168, 216 and 360. Assuming the theorems exported by the anonymous, unrefereed Lean 4 library constantterm/gln (commit 9924a353b78b2920c20fdf585ae0e302d6206451), **Theorem 2** proves Takanashi's Conjecture 5.11 (arXiv:2612.41393v1) for cuspidal representations of $\mathrm{GL}_8$ that are $L$-algebraic or have finite image; **Theorem 3** shows that the weak lift of Gan, Shin and Takanashi from $G_2$ to $\mathrm{GL}_8$ contains the trivial character, giving a weak transfer to $\mathrm{GL}_7$, when $\pi$ is non-tempered at an unramified place outside the exceptional set of the lift, and that the lift is never cuspidal when $\pi$ is $L$-algebraic; **Corollaries 4 and 5**, with Chenevier's $G_2$-rigidity theorem, give $G_2$-valued parameters, Sato–Tate equidistribution and $G_2$-valued $\ell$-adic Galois representations when the $\mathrm{GL}_7$ lift is cuspidal, and Galois representations for endoscopic and Levi-induced $L$-algebraic $\pi$. Preprint, not peer reviewed.

**Background.** Gan, Shin and Takanashi (arXiv:2612.41383v1) proved the weak lift from $G_2$ to $\mathrm{GL}_8$ for every discrete automorphic representation by twisted endoscopy for triality; Takanashi (arXiv:2612.41393v1, arXiv:2609.19439v5, arXiv:2611.06742v2) proved adjoint-lifting, packet and multiplicity results, stated Conjecture 5.11, and proved that its conclusion holds for the adjoint lifts of certain Heisenberg–Weil Artin representations. Du, Peng and Wang (arXiv:2603.18763v1) gave a coarse classification from the triality trace formula. For globally generic cuspidal $\pi$ the transfer to $\mathrm{GL}_7$ follows from the theta correspondence of Ginzburg, Rallis and Soudry. Chenevier (arXiv:1606.02991v2) proved the rigidity results used in the corollaries and constructed $G_2$-valued Galois representations over totally real fields in the regular case. We found no earlier proof of Theorems 1–3 at their stated generality (arXiv, OpenAlex, Semantic Scholar including works citing the triality papers, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub; searched 30 December 2026). This is not a claim of priority.

**Method.** Theorem 1 combines an explicit factorisation of the characteristic-polynomial equations with Clifford theory and the classification of low-dimensional representations of simple groups (Hiss–Malle); no invariant form is used. Theorem 2 passes through $\ell$-adic Galois representations, Patrikis's lifting results and a parity argument on Hodge–Tate weights. Theorem 3 separates the trivial character from the adjoint lift by the Arthur form of Satake parameters and exterior-square functoriality, and, for $L$-algebraic $\pi$, by Theorem 2 together with Takanashi's vanishing theorem over adjoint lifts.

**Verification.** Four programs check the algebraic and finite-group steps in exact integer, rational, cyclotomic and symbolic arithmetic; two GAP programs check the simple groups with characters of degree 4 and 8 and test the equations of Theorem 1 on every class of every relevant 8-dimensional character; a stress file runs all of them, checks that each refuses `python -O`, runs three mutation controls and recomputes Theorem 1(1) independently. The archive contains the logs from a fresh unpacking.

**Scope and limits.** Theorems 2 and 3 and the corollaries are conditional on constantterm/gln, whose independent check at MIT was not finished: as of 29 December 2026, 15:31 UTC, 5 of 8 independent checks had passed, the comparator check was still running, 2 checks gave no verdict because the export was too large for them, and none had rejected the proof. One statement used in Theorem 2(i), and hence in Theorem 3(b), FontaineMazurTheory.weightsDescend, is outside the challenge file that check covers. Theorem 1 does not depend on it. Representations $\pi$ tempered at all unramified places outside the exceptional set whose lift is non-cuspidal and not generic elliptic, and such non-$L$-algebraic, non-generic $\pi$ with cuspidal $\mathrm{GL}_8$ lift, are not covered, nor are strong transfer at ramified and archimedean places or new multiplicity formulas. The programs do not check the written deductions or the cited papers. The arguments were checked by the author and by independent AI referees; they have not been peer reviewed or formalised in a proof assistant. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [g2-gl7-transfer-given-gln.pdf](g2-gl7-transfer-given-gln.pdf) | 232,330 | `8fbd252e51f6ad20386d8040701a3226` |
| [g2-gl7-transfer-given-gln.zip](g2-gl7-transfer-given-gln.zip) | 348,552 | `46e173cc5fcc23a5d7a7d3fb160b9b39` |

## How to cite

```bibtex
@misc{pullagurla_g2_gl7_transfer_given_gln,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Cases of Takanashi's Conjecture 5.11 and of weak transfer from G₂ to GL₇, assuming the Lean library constantterm/gln},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25785926},
  url          = {https://doi.org/10.5281/zenodo.25785926}
}
```
