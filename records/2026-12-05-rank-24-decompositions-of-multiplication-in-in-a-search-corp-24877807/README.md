# Rank-24 decompositions of multiplication in 𝔽₂₅₆ in a search corpus: all 322 factor through 𝔽₄ and reduce to 17 block structures

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877807.svg)](https://doi.org/10.5281/zenodo.24877807)

- **Read:** [aes-r24-f4-structure.pdf](aes-r24-f4-structure.pdf) · [web page](https://decomposition.ai/papers/aes-scheme-decompilation/) · [Zenodo record](https://zenodo.org/records/24877807)
- **Cite:** [doi:10.5281/zenodo.24877807](https://doi.org/10.5281/zenodo.24877807) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, finite field multiplication, AES field, flip graph, subfield structure, semifield isotopy, computer-assisted

## Abstract

Multiplication in the AES field $\mathbb{F}_{256}=\mathbb{F}_2[x]/(x^8+x^4+x^3+x+1)$ has bilinear rank between $20$ and $24$ over $\mathbb{F}_2$ in the published literature (table of Dumas–Lia–Sheekey, ISSAC 2026); the upper bound $24$ comes from the classical construction through the subfield $\mathbb{F}_4$, $\mu_2(8)\le\mu_2(2)\,\mu_4(4)=3\cdot 8$ (Cenk–Özbudak 2010). This record contains a short paper and an exact check of the subfield structure of the rank-$24$ decompositions in our lab corpus.

- **Computational result 1.** The corpus holds $333$ files that are $322$ distinct (by term multiset) rank-$24$ decompositions over $\mathbb{F}_2$: $317$ from flip-graph search, $2$ literature-construction seeds and $3$ Frobenius-$C_8$ SAT witnesses. Every one is exact (all $256\times 256$ products). In every one the $24$ terms split into $\mathbb{F}_4$-bilinear blocks: in $61$ schemes into $8$ three-term blocks, each an $\mathbb{F}_4$-rank-$1$ product done with $3$ multiplications over $\mathbb{F}_2$; in $261$ schemes (all flip) into $5$ such blocks and one $9$-term block whose explicit Albert isotope on its $16$-element image is commutative, associative, unital and without zero divisors, so it is $\mathbb{F}_{16}$ ($276/276$ files certified). The maximum packing of $\mathbb{F}_4$-bilinear triples is unique in every file.
- **Computational result 2.** In all $347$ rank-$24$ files of the archive the block tensors are nonzero, they sum to the field product in the $341$ files in the AES basis (all corpus files among them), the $\mathbb{F}_2$-spans of the factors of different blocks meet only in $0$, and no two terms share a factor, so no flip move applies to these schemes. The $322$ schemes have only $17$ distinct sets of block tensors: $15$ of the first shape ($2$ literature, $3$ $C_8$, $10$ flip) and $2$ of the second (flip); no set occurs in two sources. The $322$ schemes are therefore not independent evidence. Flips keep block tensors, so the first shape cannot reach the second by flips; according to the search logs the walks moved through longer decompositions, which we did not re-check.
- **Reading.** In the first shape the scheme is the $\mathbb{F}_2$-expansion of an $\mathbb{F}_4$-bilinear algorithm of length $8=\mu_4(4)$ for $\mathbb{F}_{4^4}/\mathbb{F}_4$. In the second shape only the block tensors form such an algorithm (writing the $\mathbb{F}_{16}$ block with $\mu_4(2)=3$ products over $\mathbb{F}_4$); the $9$-term block contains no $\mathbb{F}_4$-bilinear triple. Both shapes factor through componentwise multiplication in $\mathbb{F}_4^8$ or $\mathbb{F}_4^5\times\mathbb{F}_{16}$ as a bilinear algorithm, not as an algebra homomorphism.
- **Further checks.** The $14$ other rank-$24$ files of the lab (including the polynomial `0x11d` and normal and self-dual bases) have the same structure; all $86$ rank-$26$ files and the rank $27$ (flipped), $33$, $34$, $64$ files have no $\mathbb{F}_4$-bilinear $(2,2,2)$ triple. Controls: $240$ of $245$ random nonsingular $4\times4\times4$ maps over $\mathbb{F}_2$ have an isotope that is not a field, so the $\mathbb{F}_{16}$ certificate is not vacuous; a basis change that is not $\mathbb{F}_4$-semilinear is still detected; a one-bit tamper is rejected.

Prior work: the $\mathbb{F}_4^8$ and $\mathbb{P}^1(\mathbb{F}_4)$ structure of our seeds is known by construction (Cenk–Özbudak; Ballet et al., arXiv:1906.07456; Ballet–Bonnecaze–Pacifico, arXiv:2007.16082). The automatic flip-graph search of Khoruzhii–Gelß–Pokutta (arXiv:2602.15285) reached rank $26$ for this field, as do our non-$\mathbb{F}_4$ controls. An earlier, unrefereed record of ours claims $\mu_2(8)\ge 22$; nothing here depends on it. We found no paper, table or repository that classifies the subfield structure of rank-$24$ decompositions of $\mathbb{F}_{256}$ (arXiv, Zenodo, GitHub and web searches, 2 and 5 December 2026); this is not a claim of priority.

How to verify: `bash run_verify.sh` (Python 3 standard library, about $7$ minutes on one core of an Apple M5 Max) re-runs the verifier on all $438$ scheme files, the isotopy certificates, the controls and the block-structure check, and compares with the archived results.

What this does not show: the result describes the studied corpus, a search basin seeded from $\mathbb{F}_4$-tower constructions; only the $3$ $C_8$ witnesses come from a separate search. Walk histories, plus moves and reductions were not examined. It says nothing about rank-$24$ decompositions of $\mathbb{F}_{256}$ in general, gives no lower bound, and external rank-$24$ decompositions were not tested.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [aes-r24-f4-structure-v1.zip](aes-r24-f4-structure-v1.zip) | 542,099 | `d8e25cb6234fc46609f8f2011f974342` |
| [aes-r24-f4-structure.pdf](aes-r24-f4-structure.pdf) | 95,115 | `67edb4c059f2100abb6c1724029d6de4` |

## How to cite

```bibtex
@misc{pullagurla_aes_scheme_decompilation,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Rank-24 decompositions of multiplication in 𝔽₂₅₆ in a search corpus: all 322 factor through 𝔽₄ and reduce to 17 block structures},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24877807},
  url          = {https://doi.org/10.5281/zenodo.24877807}
}
```
