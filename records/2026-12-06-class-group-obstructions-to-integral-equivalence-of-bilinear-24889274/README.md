# Class-group obstructions to integral equivalence of bilinear schemes over rings of integers 𝒪_K, and integral bilinear rank of non-commutative ℤ-orders (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889274.svg)](https://doi.org/10.5281/zenodo.24889274)

- **Read:** [alg4-class-group-rank.pdf](alg4-class-group-rank.pdf) · [web page](https://decomposition.ai/papers/class-group-bilinear-rank/) · [Zenodo record](https://zenodo.org/records/24889274)
- **Cite:** [doi:10.5281/zenodo.24889274](https://doi.org/10.5281/zenodo.24889274) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** ideal class group, Steinitz class, De Groote equivalence, bilinear complexity, tensor rank, quaternion orders, group algebras, computer-assisted proof

## Abstract

We study (i) when a bilinear scheme over a number field $K$ has an equivalent scheme with entries in the ring of integers $\mathcal{O}_K$ under De Groote actions, and (ii) the bilinear rank of some non-commutative $\mathbb{Z}$-orders. Computer-assisted preprint, not peer reviewed.

- **Theorem 1 (Dedekind local-to-global criterion).** A right-surjective scheme of format $\langle m,n,k\rangle$ over $K$ has an $\mathcal{O}_{K,\mathfrak{p}}$-integral $\mathrm{GL}(K)$-De Groote equivalent at every prime $\mathfrak{p}$ if and only if a finite integer linear program holds at each bad prime; it has a global $\mathcal{O}_K$-integral equivalent if and only if some local-to-global projective solution has trivial Steinitz classes and trivial scalar ideal classes in $\mathrm{Cl}(\mathcal{O}_K)$ (1A). For every $K$ with $h_K>1$ and every $m\ge 2$ there are concise $\langle m,m,m\rangle$ schemes that are locally integral at every prime but have no global $\mathcal{O}_K$-integral equivalent (scalar class obstruction, 1B); if $\gcd(m,h_K)>1$ this also happens with trivial scalars (Steinitz obstruction, 1C). Witnesses: $m=2$, $K=\mathbb{Q}(\sqrt{-5})$, ranks $14$ and $20$, integral over $\mathbb{Z}[i,\tfrac{1+\sqrt5}{2}]$.
- **Theorem 2 (quaternionic criterion and census).** For the Hurwitz order $\mathcal{H}$ and a finite prime set $T$, equivalence of a rational quaternion scheme to an $\mathcal{H}[T^{-1}]$-integral one is characterized by a valuation condition at $2$ and a lattice-stabilization condition at odd primes (2A). Of 26 rational group-algebra schemes, all $13$ for $\mathbb{Q}[D_4]$ (rank $11$) clear to $M_2(\mathbb{Z})$, and the $13$ for $\mathbb{Q}[Q_8]$ (rank $12$) have six distinct minimal localization sets: $\emptyset$, $\{2\}$, $\{3\}$, $\{2,3\}$, $\{2,3,7\}$, $\{2,3,11\}$ (2B).
- **Theorem 3 (rank-4 orders).** $R_{\mathbb{Z}}(\mathcal{L})=R_{\mathbb{Z}}(\mathcal{H})=8$ for the Lipschitz and Hurwitz orders; the Eichler order $\Gamma_0(2)\subset M_2(\mathbb{Z})$ has $R_{\mathbb{F}_2}=6<7=R_{\mathbb{Z}}$; and $\mathcal{D}=\mathbb{Z}[D_4]/(r^2+1)$ has $R_{\mathbb{Z}}(\mathcal{D})=8>7=R_{\mathbb{Z}}(M_2(\mathbb{Z}))$.
- **Theorem 4.** $R_{\mathbb{F}_2}(\mathbb{F}_2[D_4]/J^3)=10<11=R_{\mathbb{F}_2}(\mathbb{F}_2[Q_8]/J^3)$, hence $16\le R_{\mathbb{Z}}(\mathbb{Z}[D_4])\le 25$ and $17\le R_{\mathbb{Z}}(\mathbb{Z}[Q_8])\le 25$, against the rational ranks $11$ and $12$. The reduction used is the classical radical-substitution lemma of Alder and Strassen, stated here as a cited lemma.

**Background.** Winograd (1971): $R(M_2)=7$. Quaternion rank $8$: Howell–Lafon (1975), de Groote (1975), Makarov (1977) and, over every field of characteristic $\ne 2$ where the algebra is non-split, Lysikov (arXiv:1206.5501v2). Radical substitution: Alder–Strassen (1981), Bürgisser–Clausen–Shokrollahi (1997, Ch. 17.2), Bläser–Mayer–Shringi (STACS 2023, Lemma 5). The integrality question is Open Problem 1 of Moran–Schwartz–Yuan (arXiv:2602.13171v1, §5); the rational-coefficient case is in our earlier record doi:10.5281/zenodo.24829787, whose lattice-stabilization step is re-proved here as Lemma 2.1. Searches of arXiv, DROPS/LIPIcs, Zenodo and the web on 2026-12-06 found no earlier proof of Theorems 1–4; this is not a claim of priority.

**Method.** Local lattices are glued over $\mathcal{O}_K$ using Steinitz classes; obstructions come from determinant-one cancelling pairs that force a common lattice, followed by an ideal-class argument. Rank lower bounds use radical substitution and exhaustive linear algebra over $\mathbb{F}_2$ on all residual tensors. Upper bounds are explicit ternary or flip-graph witnesses.

**Verification.** Unzip, then `bash run_all.sh` (needs python3, clang++, Lean 4 v4.36.0 via elan). It runs a float-token audit, a Python standard-library verifier, a separately written C++17 verifier (own big-integer arithmetic), each with the same 12 corrupted-input tests that must be rejected, and a Mathlib-free Lean 4 build with an axiom audit of 7 theorems (standard axioms only, no `sorry`). Archived log, Apple M5 Max: Python 3.09 s, C++ 1.1 s, whole script about 9 s.

**Scope and limits.** The verifiers check certificates and concrete instances, not the general proofs; Lean covers 7 arithmetic and rank-witness statements, not the theorems of Sections 2–5. The exact values of $R_{\mathbb{F}_2}$ and $R_{\mathbb{Z}}$ for $\mathbb{Z}[D_4]$ and $\mathbb{Z}[Q_8]$ are open within the stated brackets. The census covers 26 given schemes only; 24 of them are rationalized outputs of neural-network decompositions whose training is not in the archive. Classical sources other than those named in the paper were checked by metadata, not re-read. The proofs were written with substantial help from AI systems and reviewed by two AI referee passes; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [alg4-class-group-rank-v1.zip](alg4-class-group-rank-v1.zip) | 290,058 | `2e030dc6541c7e389965a0440277dd10` |
| [alg4-class-group-rank.pdf](alg4-class-group-rank.pdf) | 186,789 | `d0279549566e90d5dcb6fe16e336550f` |

## How to cite

```bibtex
@misc{pullagurla_class_group_bilinear_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Class-group obstructions to integral equivalence of bilinear schemes over rings of integers 𝒪_K, and integral bilinear rank of non-commutative ℤ-orders (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889274},
  url          = {https://doi.org/10.5281/zenodo.24889274}
}
```
