# 3×3 matrix multiplication has no S₄×S₃-symmetric decomposition shorter than 27 over ℂ, and bounds for other symmetry groups

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25569336.svg)](https://doi.org/10.5281/zenodo.25569336)

- **Read:** [mm333-symmetry-ranks.pdf](mm333-symmetry-ranks.pdf) · [web page](https://decomposition.ai/papers/mm333-symmetry-ranks/) · [Zenodo record](https://zenodo.org/records/25569336)
- **Cite:** [doi:10.5281/zenodo.25569336](https://doi.org/10.5281/zenodo.25569336) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** matrix multiplication tensor, tensor rank, symmetric decompositions, automorphism group of an algorithm, Hilbert Nullstellensatz, SAT solving, Lean 4, computer-assisted proof

## Abstract

A decomposition of the $3\times 3$ matrix multiplication tensor $\langle 3,3,3\rangle$ into rank-one terms is $G$-invariant if a finite group $G$ of symmetries of the tensor permutes its terms. Burichenko proved over $\mathbb{C}$ that no decomposition invariant under his group $S_4\times S_3$ of order 144 has length at most 23, and asked whether invariant decompositions shorter than the standard one of length 27 exist, for instance of length 26. We show that none exists: over $\mathbb{C}$ and over $\mathbb{Q}$ the shortest such decomposition has length 27, and the same holds for the subgroups $A_4\times S_3$ (order 72) and $D_4\times S_3$ (order 48). Over every field $K$ we prove that a decomposition of length at most 23 has no symmetry of prime order $p\ge 17$ ($p\ne\operatorname{char}K$; over $\mathbb{C}$ Burichenko's embedding theorem already excludes $p>l$, so the new cases there are $p=17,19$, and $p=23$ at length 23), and that decompositions invariant under the primitive groups $A_6$ (Valentiner), $H_{216}$, $\mathrm{PSL}_2(7)$ and $A_5$ acting by simultaneous conjugation have length at least 40, 24, 24 and 24. Computer-assisted; preprint, not peer reviewed. DOI: 10.5281/zenodo.25569336. 

**Background.** Burichenko (Tr. Inst. Mat. 30 (2022) and 31 (2023); arXiv:2211.03404v1, arXiv:2211.04032v1, Theorem 1) proved that no decomposition of length at most 23 is invariant under $G=A\times B\cong S_4\times S_3$, and in the Remark after Theorem 1 asked about shorter invariant decompositions than the standard one. In arXiv:2211.06485v1 (journal version Math. Notes 119 (2026), doi:10.1134/S0001434626600390) he showed that the symmetry group of a decomposition of length $l\le 22$ ($l\le 23$ in the journal version) embeds in $S_l\times S_3$, and asked for further restrictions. Ballard, Ikenmeyer, Landsberg and Ryder (arXiv:1801.00843v1) gave a decomposition of length 23 invariant under a group $\mathbb{Z}_4\times\mathbb{Z}_3$; Ivanov's Lean development AIV5/mmrank22 (not refereed) proves that the rank is at least 22 over every field, and Tomar (arXiv:2610.11823v3) that it is 23 over $\mathbb{F}_2$. Chiantini, Hauenstein, Ikenmeyer, Landsberg and Ottaviani (arXiv:1706.05074) and Arrondo, Bernardi, Macias Marques and Mourrain (arXiv:1811.12725) give the splitting of cyclically invariant tensors and the skew-symmetric ranks of trivectors in eight variables; since the trivector $\operatorname{tr}(X[Y,Z])$ on $\mathfrak{sl}_3$ lies in the open $\mathrm{GL}_8$-orbit (its stabilizer has dimension 8, checked exactly), together they give our free-orbit bound $k\ge4$ over fields of characteristic 0; our proof is new in positive characteristic. Yang (arXiv:2402.01011v1) excluded some symmetric decompositions of length at most 21 over $\mathbb{Z}/2$ by SAT; Wu and Peng proved that every decomposition over $\mathbb{F}_3$ invariant under the Singer group has length at least 39 (doi:10.5281/zenodo.24734990) and excluded one orbit partition of $K_4\times C_3$ at length 22 (doi:10.5281/zenodo.25036142). We found no answer to Burichenko's question and no earlier proof of the other results (arXiv, OpenAlex citers and author lists, zbMATH, TheoremSearch, Zenodo, Hexagon, GitHub, Math-Net.ru; searched 2026-12-23); this is not a claim of priority. 

**Method.** Every decomposition invariant under the cyclic shift of the three factors has at least 4 free orbits, over every field (formalized in Lean 4 in a narrower scope). A catalogue of orbit types by stabilizer and characters, proved complete on paper and built by our code, reduces each orbit pattern to a polynomial system; linear functionals and a concision test exclude most patterns, and the remaining 2,675 and 8,811 get Hilbert Nullstellensatz certificates over $\mathbb{Q}(\omega)$ or $\mathbb{Q}(i)$, some after a lossless split into projective charts. The prime-order result uses eigenblocks of a prime-order symmetry, Burichenko's argument for elements fixing every term, the published ranks of $\langle 2,2,2\rangle$, $\langle 2,2,3\rangle$ and $\langle 2,3,3\rangle$ over every field (the last by Burichenko, Diskr. Mat. 36 (2024), doi:10.4213/dm1804), and an exhaustive check of exponent patterns for $p=17,19$. The result on primitive groups uses the invariant functional $\operatorname{tr}(X[Y,Z])$, which vanishes on orbits whose stabilizer has a commutative commutant, and computed subgroup lattices. 

**Verification.** In `verify/`: `check.py` (about 45 s; `--full-replay` replays all 13,494 certificates in 542 s, log included), `coverage.py` (about 90 s; every orbit pattern is excluded or certified), `symmetry_restrictions.py` (about 65 s) and `stress.py` (about 20 s; independent recomputations and 10 rejected mutations), all in exact arithmetic on an Apple M5 Max; every script refuses `python3 -O`. The Lean 4.37 files use only the standard axioms (`logs/axioms.log`). 

**Scope and limits.** Results concern literal invariance (the group permutes the terms as tensors). The orbit-type catalogue is proved complete on paper; the code that builds it is tested by controls. The code also certifies lower bounds 22 and 21 for $C_4\times S_3$ and $A_4\times C_3$ over $\mathbb{C}$, which already follow from Ivanov's bound; no new result is claimed for them. Over $\mathbb{F}_3$ we also give computational reports, on which no other result depends (invariant rank 23 for a group $C_4\times C_3$ and for the symmetry group of Laderman's decomposition; at least 23 for two groups of order 18): their lower bounds come from SAT proofs (CaDiCaL, checked by `cake_lpr` when produced; 124 GB) that are not in the archive and cannot be checked from it; the archive has the generators, 7 sample proofs and the witnesses. The primitive-group result gives nothing for $H_{72}$, $H_{36}$ or imprimitive groups, and the prime-order result nothing for primes 5 to 13. The proofs on paper are not peer reviewed. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [mm333-symmetry-ranks.pdf](mm333-symmetry-ranks.pdf) | 222,023 | `097cfced1ad0026f9098ab7b6d88e410` |
| [mm333-symmetry-ranks.zip](mm333-symmetry-ranks.zip) | 40,055,045 | `ad8a0c378bf44d0ec284b65492c225a5` |

## How to cite

```bibtex
@misc{pullagurla_mm333_symmetry_ranks,
  author       = {Pullagurla, Aditya Reddy},
  title        = {3×3 matrix multiplication has no S₄×S₃-symmetric decomposition shorter than 27 over ℂ, and bounds for other symmetry groups},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25569336},
  url          = {https://doi.org/10.5281/zenodo.25569336}
}
```
