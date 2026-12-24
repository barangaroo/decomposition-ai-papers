# Over every field, the swap tensors T₆ and T₉ have border crossing rank at most 12 and 24 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571080.svg)](https://doi.org/10.5281/zenodo.25571080)

- **Read:** [swap-border-crossing-small-n.pdf](swap-border-crossing-small-n.pdf) · [web page](https://decomposition.ai/papers/swap-border-crossing-small-n/) · [Zenodo record](https://zenodo.org/records/25571080)
- **Cite:** [doi:10.5281/zenodo.25571080](https://doi.org/10.5281/zenodo.25571080) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** swap tensor, crossing rank, border rank, Naslund's crossing problem, Kronecker products, tensor decomposition, Euler class, Borel-fixed points

## Abstract

We prove that over every field the $6\times 6$ swap tensor $T_6$ (the matrix $\mathrm{SWAP}_6$ of $x\otimes y\mapsto y\otimes x$ on $\mathbb{F}^6\otimes\mathbb{F}^6$) has border crossing rank $\underline{P}_{\mathbb{F}}(6)\le 12$, and that $\underline{P}_{\mathbb{F}}(9)\le 24$. The bound at $N=6$ comes from an explicit identity over $\mathbb{Z}[\varepsilon]$ with all coefficients in $\{-1,0,1\}$: six Kronecker products and six rank-one matrices sum to $\varepsilon\,\mathrm{SWAP}_6$ modulo $\varepsilon^2$. The record also proves $\underline{g}_{\mathbb{F},2m+1}\bigl(\binom{2m}{2}\bigr)\le 2m+1$ for all $m$, $\underline{g}_{\mathbb{F},6}(3)\le 11$ when $\operatorname{char}\mathbb{F}\ne 2$, Frobenius distance floors over $\mathbb{C}$ for a fixed number of Kronecker terms, and, in Green's Borel-fixed incidence framework, the exclusion of a family of saturated base fibers; at $(n,r,s)=(5,3,5)$ this gives a self-contained proof of the exclusion of the fiber $x_{(2,1),(2,1,1,1)}$, which Green's research record obtained with the same syzygy. Computer-assisted (exact arithmetic) with proofs on paper. Preprint, not peer reviewed.

**Background.** The crossing rank $P(N)$ is the least $r+s$ with $\mathrm{SWAP}_N$ a sum of $r$ Kronecker products and $s$ rank-one matrices; Naslund asked how fast it grows; assuming an unrefereed OpenAI preprint (github.com/openai/math, Thm. 4.1 and Cor. 6.2), X. Peng (hexagon:2611.01470v1, Cor. 2) showed $P(N)=N^{\sqrt2+o(1)}$; the same rate for the border version follows from the Zariski-closure statement in Cor. 6.2 of the OpenAI preprint (our deduction). This record treats small $N$. The strongest earlier upper bounds at $N=6$ and $N=9$ were the exact bounds $P(6)\le 14$ and $P(9)\le 25$ of E. Green (doi:10.5281/zenodo.24515800, Thm. 8.1(a) and p. 9), with $g_6(3)\le 12$ and the $\mathfrak{so}(p)$ family $g_{p+1}\bigl(\binom p2\bigr)\le p+2$ (Thm. 8.1(c), Thm. 4.2). Border lower bounds are due to Green (doi:10.5281/zenodo.24583539) and C. Bulgaru (Hexagon 2612.00814v4; doi:10.5281/zenodo.25471508), whose all-field bound $\underline{g}_{K,N}(r)\ge p_+\lfloor N/p_+\rfloor^2$ has a larger asymptotic constant than ours but gives no distance floor. Green (doi:10.5281/zenodo.24988778, version 2.1) reduced the question $T_5\in\overline{J_{3,5}}$ to 21 Borel-fixed fibers and excluded 11; Green's research notes in the same record (Session 266) report numerical evidence for border types (6,6) and (3,10) at N=6, and Green's research record (doi:10.5281/zenodo.24984928, Stage 1584) excludes the fiber treated here by the same syzygy, inside its Borel reduction; the record's final ledger lists 15 of the 21 fibers as conditionally excluded and six open. Our lifting theorem is a border version of Green's block lemma (doi:10.5281/zenodo.24515800, Lem. 4.1). All of these are unrefereed preprints or research records. Apart from the fiber exclusion at $(5,3,5)$, which Green's research record contains, we found no earlier proof of the results listed above (arXiv, OpenAlex including works citing Green's records, zbMATH Open, TheoremSearch, Zenodo, GitHub including formal-conjectures issues and pull requests, and Hexagon; searched 2026-12-23; some arXiv and zbMATH queries failed and are listed in the archived log). This is not a claim of priority.

**Method.** Theorem 1 is a block construction on $\mathbb{Z}^6=(\mathbb{Z}^2\otimes\mathbb{Z}^2)\oplus\mathbb{Z}^2$ with a symplectic twist $N\mapsto J_2N^\top J_2$. A lifting theorem turns a splitting of $\mathrm{SWAP}_p$ into a border splitting of $\mathrm{SWAP}_{p+1}$ by factoring the cross block through an invertible signed sum of Kronecker factors; applied to Green's integer $(8,8)$ design it gives $\underline{P}_{\mathbb{F}}(9)\le 24$, and applied to Green's degree-3 certificate at $N=5$ it gives $\underline{g}_{\mathbb{F},6}(3)\le 11$. The distance floors combine a projected-pivot lemma (following Green, doi:10.5281/zenodo.24847772, Lem. 5.4) with the Euler-class floor of Green (doi:10.5281/zenodo.24583539, Thm. 6; doi:10.5281/zenodo.24847772, Prop. 3.3), both proved in the paper, and Eagon–Northcott height bounds; they give $\|T_N-K-Y\|_F\ge 1$ below a recursive threshold, of order $N^2/r$, and five finite trade-off bounds above those of Green and Bulgaru. The fiber exclusions use Green's rank-two syzygy (doi:10.5281/zenodo.24988778, Thm. 4.2) in the saturated case, where no moving quotient is needed; at $(n,r,s)=(5,3,5)$ this gives a self-contained proof of the exclusion of the fiber $x_{(2,1),(2,1,1,1)}$, which Green's research record obtained with the same syzygy (Stages 1583–1584), and the family is new for odd $n\ge7$.

**Verification.** Two independent Python programs in exact integer and rational arithmetic (standard library only, under one second each on an Apple M5 Max, Python 3.15.3): `verify/check.py` checks every entry of the identities of Theorem 1 and Corollaries 2.1–2.3 (also over $\mathbb{F}_2$), the recursion and all 40 cells of the finite table, the Euler coefficients, and the exact dimensions and syzygy conditions for the fiber exclusion; `verify/stress.py` recomputes the identities by matrix-free evaluation over $\mathbb{Z}[\varepsilon]$ and $\mathbb{F}_p[\varepsilon]$, the determinant of Corollary 2.3 by the Leibniz formula, and the table by an unpruned recursion, and rejects 7 corrupted inputs. `check.py --mutate` rejects 5 more. Both programs refuse `python3 -O`. The programs do not check the general proofs of the lifting theorem, the distance floors or the fiber exclusion.

**Scope and limits.** $\underline{P}_{\mathbb{C}}(6)\in[10,12]$ and $\underline{P}_{\mathbb{C}}(9)\in[16,24]$ remain open, as do nine of the 21 fibers at $(5,3,5)$ (six, conditionally, in Green's research record). The count of 12 of 21 fibers excluded by proofs in Green's preprint and here, and its meaning for $T_5\in\overline{J_{3,5}}$, rest on Green's unrefereed reduction (doi:10.5281/zenodo.24988778, Thm. 2.4 and Thm. 5.1); the exclusions themselves do not. Green's $(8,8)$ design and $(3,6)$ certificate (CC BY 4.0) are inputs that the programs recheck. The general arguments are proved on paper, were read by AI referees, and are not formalised or peer reviewed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [swap-border-crossing-small-n.pdf](swap-border-crossing-small-n.pdf) | 200,054 | `2804c98bec893fd9e2a3346775413e43` |
| [swap-border-crossing-small-n.zip](swap-border-crossing-small-n.zip) | 260,503 | `c62de42b624dacddc9df403b39b30c91` |

## How to cite

```bibtex
@misc{pullagurla_swap_border_crossing_small_n,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Over every field, the swap tensors T₆ and T₉ have border crossing rank at most 12 and 24 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25571080},
  url          = {https://doi.org/10.5281/zenodo.25571080}
}
```
