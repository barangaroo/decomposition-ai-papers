# A second proof that principal series of general linear groups over finite local principal ideal rings have exactly one regular constituent

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571821.svg)](https://doi.org/10.5281/zenodo.25571821)

- **Read:** [parashar-regular-principal-series.pdf](parashar-regular-principal-series.pdf) · [web page](https://decomposition.ai/papers/parashar-regular-principal-series/) · [Zenodo record](https://zenodo.org/records/25571821)
- **Cite:** [doi:10.5281/zenodo.25571821](https://doi.org/10.5281/zenodo.25571821) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Representation Theory
- **Keywords:** principal series, general linear group, finite local principal ideal rings, regular representations, Clifford theory, Mackey theory, irreducibility criterion, second proof

## Abstract

Let $\mathcal{O}$ be the ring of integers of a non-Archimedean local field with uniformizer $\varpi$ and residue field $\mathbb{F}_q$, let $\ell \ge 2$, $n \ge 2$, and let $I(\chi) = \mathrm{Ind}_B^{G}(\chi)$ be the principal series of $G = \mathrm{GL}_n(\mathcal{O}/(\varpi^\ell))$ for a character $\chi = \chi_1 \otimes \cdots \otimes \chi_n$ of the diagonal torus. Then $I(\chi)$ contains exactly one irreducible regular constituent, with multiplicity one and dimension $q^{(\ell-1)\binom{n}{2}-(n-d)}(q-1)^{n-d}[n]!_q$, where $d$ is the number of distinct restrictions $\chi_i|_{1+\varpi^{\ell-1}\mathcal{O}}$; hence $I(\chi)$ is irreducible if and only if $d = n$. These are Conjecture 1.3 of Parashar (arXiv:2611.35876v1) and Conjecture 1.1 of Dagar (arXiv:2610.15762v1). Proofs on paper; preprint, not peer reviewed.

**This result is not new.** It was first proved, with the same construction and the same dimension formula, by Cinna Davis (GitHub user 1337isnot1337) in pull request #1290 to the public repository github.com/1337isnot1337/solved-conjectures, merged on 8 December 2026, 15:16 UTC (https://github.com/1337isnot1337/solved-conjectures/pull/1290, merge commit 2d78bafe10f8ea191572412151d171c99f658f22). That proof states irreducibility when $d = n$; the converse follows from its dimension formula. This record is a second proof. By the author's account it was written on 8 December 2026 without knowledge of the pull request, which we found on 9 December 2026; the record contains no dated evidence of this. We claim no priority.

**Background.** Parashar proved the case $n = 3$, $\ell = 2$ (arXiv:2611.35876v1, Theorem 6.8), and the case $n = 2$ follows from Casselman (1973). Dagar proved the irreducibility criterion for $n = 3$ and all $\ell \ge 2$ (arXiv:2610.15762v1, Theorem 3.1). For $d = n$ the "if" direction also follows from Crisp, Meir and Onn (arXiv:1704.05575v2) together with Stasinski and Stevens (arXiv:1611.04796v1). By the author's account (that log is not archived), a search of arXiv, OpenAlex (including works citing both conjecture papers and Stasinski–Stevens) and Zenodo on 8 December 2026 did not find the pull request; these channels do not index GitHub pull requests. A search of arXiv, Zenodo, GitHub (pull requests, issues and code, by hand) and the web on 23 December 2026 found no proof for general $n$ and $\ell$ other than the pull request; on that date OpenAlex was rate limited and zbMATH Open timed out.

**Method and what this record adds.** The construction is the one used in the pull request, extending Parashar's for $\mathrm{GL}_3(\mathcal{O}_2)$: the character $\chi$ determines an upper-triangular matrix $\beta_0$ over $\mathcal{O}_{\lfloor \ell/2 \rfloor}$ with superdiagonal entries $1$, and on $H = (C \cap B)K^{\lceil \ell/2 \rceil}$ the character $\chi$ supplies the one-dimensional extension. Several lemmas coincide with lemmas of the pull request, including the lemma that the only matrices conjugating $\beta_0$ to upper-triangular form with the same ordered diagonal are upper triangular (its Lemma 3(1)). The argument differs from the pull request at two steps. Multiplicity one is obtained by computing $\mathrm{Hom}_G(\mathrm{Ind}_C^G\sigma, I(\chi))$ over the double cosets $C\backslash G/B$, which is Parashar's argument for $n = 3$, $\ell = 2$ (arXiv:2611.35876v1, proof of Theorem 6.8) carried to general $n$ and $\ell$, instead of computing the dimension of the regular part of $I(\chi)$. For odd $\ell$ the inertia-group step uses the fact that the upper-triangular matrices form a maximal isotropic subspace for the relevant alternating form; the record proves this by a dimension count, and the property itself is Hill's result (Hill 1995, Lemma 4.5, as summarized by Stasinski, arXiv:1704.03661v1). The record also states the irreducibility criterion in both directions, relates the construction to Shintani (1968), Hill (1995), Takase, Stasinski–Stevens and Crisp–Meir–Onn, and gives separate computer checks. Section 4 of the paper lists what is the same and what differs.

**Verification.** Three exact-arithmetic programs check the statements on finite groups. `verify_exact_groups.py` (Python standard library, cyclotomic arithmetic) covers every torus character of $\mathrm{GL}_2$ over $\mathbb{Z}/4$, $\mathbb{F}_2[t]/(t^2)$, $\mathbb{Z}/8$, $\mathbb{F}_2[t]/(t^3)$ and $\mathbb{Z}/9$; it also checks Lemmas 2–3 exhaustively on small groups and Lemma 4 in 24 cases. `verify_heisenberg_mackey.cpp` (C++17, Mackey double cosets) covers $\mathrm{GL}_3(\mathbb{Z}/4)$ and $\mathrm{GL}_2(\mathbb{Z}/16)$ (all characters) and sampled characters of $\mathrm{GL}_2(\mathbb{Z}/32)$ and $\mathrm{GL}_2(\mathbb{Z}/27)$, of order up to $393{,}216$, and checks Lemmas 2–3 exhaustively on two groups of order $86{,}016$. `stress.py` (no code shared with the other two) repeats the regular-part count of the earlier proof by brute force over $\mathbb{F}_q$, checks multiplicity one and the regular part of $I(\chi)$ on $\mathrm{GL}_2$ over $\mathbb{Z}/4$, $\mathbb{Z}/8$, $\mathbb{Z}/9$, $\mathbb{Z}/16$ and on $\mathrm{GL}_3(\mathbb{Z}/4)$, and rejects 5 mutations. The runs take about 12 s, 3 s and 20 s on an Apple M5 Max. The programs check finite instances only; they do not check the general proof.

**Scope and limits.** The proof has not been formalized and has been checked by AI referees, not by specialists. We read the proof file of the pull request but did not referee it. The papers of Casselman, Shintani, Hill and Takase were not read in full; they are cited as summarized by Parashar and by Stasinski (arXiv:1704.03661v1), and the proof does not depend on them. Non-regular constituents of $I(\chi)$ for $d < n$ are not determined. Text and code were produced with substantial help from AI systems; the author directed the work.

**Changes in version 2.** Version 1 (doi:10.5281/zenodo.25556446) stated that the verification programs run with Python 3.8 or later. `verify_exact_groups.py` uses `math.lcm`, which was added in Python 3.9, so on Python 3.8 it stops with an error. Version 2 corrects the stated minimum to Python 3.9. The mathematics and the programs are unchanged. The logs come from a fresh run, so the run times that the programs print differ, and those quoted above now read about 12 s, 3 s and 20 s instead of 14 s, 5 s and 20 s; nothing else differs apart from the version number, the DOI and this note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [parashar-regular-principal-series.pdf](parashar-regular-principal-series.pdf) | 172,144 | `4633758757c760068c5d0232b81ee0ff` |
| [parashar-regular-principal-series.zip](parashar-regular-principal-series.zip) | 256,795 | `3300fa554d023cf439a947cccaed3939` |

## How to cite

```bibtex
@misc{pullagurla_parashar_regular_principal_series,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A second proof that principal series of general linear groups over finite local principal ideal rings have exactly one regular constituent},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25571821},
  url          = {https://doi.org/10.5281/zenodo.25571821}
}
```
