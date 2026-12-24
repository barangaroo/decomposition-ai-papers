# Lower bounds and exact values for the bilinear complexity of multiplication in small extensions of finite fields

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25596801.svg)](https://doi.org/10.5281/zenodo.25596801)

- **Read:** [ff-ranks-small-extensions.pdf](ff-ranks-small-extensions.pdf) · [web page](https://decomposition.ai/papers/ff-ranks-small-extensions/) · [Zenodo record](https://zenodo.org/records/25596801)
- **Cite:** [doi:10.5281/zenodo.25596801](https://doi.org/10.5281/zenodo.25596801) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, finite fields, multiplication in finite fields, semifields, division algebras, linear codes, mutually intersecting codes, polynomial multiplication, computer-assisted proof, SAT, DRAT

## Abstract

**Version 2.** We prove lower bounds for the bilinear complexity $\mu_q(n)$ of multiplication in $\mathbb{F}_{q^n}$ over $\mathbb{F}_q$ for seven small pairs $(q,n)$. Each bound holds for every $n$-dimensional division algebra over $\mathbb{F}_q$ (associativity, commutativity and a unit are not assumed): rank at least $11$ for $(4,5)$, $13$ for $(5,6)$, $14$ for $(3,6)$, $13$ for $(4,6)$, $19$ for $(2,7)$, $16$ for $(4,7)$ and $22$ for $(2,8)$. With known upper bounds this gives, for the field extensions, $\mu_5(6)=\mu_5^{\mathrm{sym}}(6)=13$, $\mu_3(6)\in[14,15]$, $\mu_2(7)\in[19,22]$, $\mu_4(7)\in[16,17]$ and $\mu_2(8)\in[22,24]$. For $(4,5)$ and $(4,6)$ the field values $\mu_4(5)=11$ and $\mu_4(6)=14$ were announced earlier by others (see below); there the new content is the extension of the lower bounds $11$ and $13$ to all division algebras. For $\mathbb{F}_{5^6}$ we give an explicit symmetric algorithm of length $13$ from interpolation on an elliptic curve (Proposition 4.2). As corollaries, cyclic and negacyclic convolution of length $7$ over $\mathbb{F}_3$ have bilinear complexity in $[15,16]$, and the product of two binary polynomials with $8$ coefficients has bilinear complexity at least $22$ (Corollary 1.3; previous lower bound $21$). The lower bounds are computer-assisted. Preprint, not peer reviewed. 

**What changed from version 1.** Version 1 (doi:10.5281/zenodo.24553239) proved the parts for $(4,5)$, $(5,6)$, $(2,7)$, $(4,7)$ and $(2,8)$. Version 2 consolidates them with the part for $(3,6)$ and Corollary 1.2, first deposited in doi:10.5281/zenodo.24561056, and the part for $(4,6)$, first deposited in doi:10.5281/zenodo.24528655, and adds Proposition 4.2, Corollary 1.3, Figure 1, two appendices (the arc bound and proofs of the case reductions), revised proofs and a third check of the two added statements. It also credits independent work that version 1 did not cite: in a Kaggle discussion thread of 6 November 2026 the user xolotlmictlan posted computer-assisted proofs of $\mu_4(5)=11$ and of the symmetric value $14$ for $\mathbb{F}_{4^6}$, and a reply the same day by the user pjmathematician announced the asymmetric value $\mu_4(6)=14$ with a proof sketch; a public GitHub repository created on 7 November 2026 (https://github.com/Dyst-0/mu4-lean-proofs) gives a Lean 4 proof of $\mu_4(5)=11$ and $\mu_4(6)=14$. Our part for $(4,5)$ was found independently and gives the same field value; for $\mathbb{F}_{4^6}$ the announced value $14$ exceeds our bound $13$. Version 2 also credits later independent work: a Zenodo preprint by Scientist42 (doi:10.5281/zenodo.24774918, 3 December 2026) states $R_{\mathbb{F}_3}(\mathbb{F}_{3^6})\ge14$ and the convolution bound $15$, and stronger bounds for some polynomial products; it lists $[21,26]$ for the binary 8-coefficient product. No result of version 1 is withdrawn. 

**Background.** The general lower bound is the code bound of Brockett and Dobkin; the previous intervals are those tabulated by Ballet et al. (arXiv:1906.07456), Ballet, Bonnecaze and Pacifico (arXiv:2007.16082), Dumas, Lia and Sheekey (arXiv:2602.09577) and Cotardo and Zullo (arXiv:2605.12295). Wang (arXiv:2603.07280v11) proved automated lower bounds for polynomial products, including $21$ for the binary 8-coefficient product. The bound $\mu_5(6)\le13$ follows from Randriambololona (arXiv:1107.0336v5, Prop. 4.3(b)). Prior-work searches on 5 and 24 December 2026 (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub) are logged in the archive; apart from the work credited above they found no higher lower bound for these fields. This is not a claim of priority. 

**Method.** A bilinear algorithm of length $R$ gives three pairwise mutually intersecting $[R,n,\ge n]_q$ codes, and every nonzero word of the third must avoid the zero set of $\det(G_1\,\mathrm{diag}(w)\,G_2^{\mathsf T})$. We classify the codes up to equivalence, reduce by symmetry, and exclude every remaining case by exhaustive exact computation, pruned over $\mathbb{F}_4$ and $\mathbb{F}_5$ by linear constraints from the Cauchy–Binet formula. 

**Verification.** Every decisive computation was done by at least two independently written programs, with positive and negative controls; for $\mathbb{F}_{2^8}$, $72$ of the $77$ excluded pairs of code classes also have DRAT proofs checked by drat-trim, and the other $5$ rest on two exact searches. `sh verify/run_all.sh` runs the quick mode of all parts (about 2 CPU-hours); the full runs take many CPU-hours and are listed with their commands. `verify/additions/check_additions.py` and `stress.py` recheck Proposition 4.2 and the reduction used for Corollary 1.3 in exact arithmetic in seconds. All Python verifiers refuse to run under `python -O`. 

**Scope and limits.** The lower bounds are computer-assisted; the quick mode repeats the complete computation for three parts and samples the others (Table 2 of the paper). The 76 GB of CNF files and DRAT proofs for $\mathbb{F}_{2^8}$ are not shipped; scripts regenerate them byte for byte against a SHA-256 manifest. The paper of Cenk and Özbudak was not accessible to us. The Lean proof announced for $\mathbb{F}_{4^5}$ and $\mathbb{F}_{4^6}$ was not rebuilt by us, and the Kaggle post could not be opened. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [ff-ranks-small-extensions.pdf](ff-ranks-small-extensions.pdf) | 237,030 | `d15012bdbda22cbc7a47bab133ff1acd` |
| [ff-ranks-small-extensions.zip](ff-ranks-small-extensions.zip) | 5,909,318 | `c358b48dc79b5205da1297bd1795c702` |

## How to cite

```bibtex
@misc{pullagurla_ff_ranks_small_extensions,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Lower bounds and exact values for the bilinear complexity of multiplication in small extensions of finite fields},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25596801},
  url          = {https://doi.org/10.5281/zenodo.25596801}
}
```
