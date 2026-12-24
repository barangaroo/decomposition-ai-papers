# Real symmetric tensors of order d and real border rank at most d+1 have equal ordinary and symmetric border rank

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544847.svg)](https://doi.org/10.5281/zenodo.25544847)

- **Read:** [real-border-comon-d-plus-1.pdf](real-border-comon-d-plus-1.pdf) · [web page](https://decomposition.ai/papers/real-border-comon-d-plus-1/) · [Zenodo record](https://zenodo.org/records/25544847)
- **Cite:** [doi:10.5281/zenodo.25544847](https://doi.org/10.5281/zenodo.25544847) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** symmetric tensors, real border rank, symmetric border rank, Comon's conjecture, weak Lefschetz property, real smoothability, Koszul flattening, Petersen graph, Lean 4

## Abstract

For every order $d \ge 3$, every dimension $n \ge 1$, and every real symmetric tensor $T \in \operatorname{Sym}^d(\mathbb{R}^n)$, we prove that $\underline{R}_{\mathbb{R}}(T) \le d + 1$ implies $\underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$, where $\underline{R}_{\mathbb{R}}(T)$ is the ordinary real border rank and $\underline{R}_{s,\mathbb{R}}(T)$ is the real-weighted symmetric border rank (limits of real linear combinations of $d$-th powers of real vectors). This is a preprint (not peer reviewed); algebraic, combinatorial, linear-algebraic, and topological border-rank cores are formally verified in Lean 4.36.0, and exact zero-float Python scripts check the polynomial and matrix identities. 

**Background.** The border version of Comon's question asks whether ordinary and symmetric border rank coincide for symmetric tensors. Without a bound on the border rank the answer is negative over $\mathbb{C}$ and over $\mathbb{R}$: the author's computer-assisted record doi:10.5281/zenodo.25287230 (Theorem 1; preprint, not peer reviewed) gives a cubic in 90 variables with ordinary border rank 91 and symmetric border rank 92. Minimal-border-rank complex cases were studied by Mańdziuk and Ventura (arXiv:2411.05721v2, Conjecture 1.1 and Corollary 5.4, doi:10.1007/s00029-026-01182-6) and, over both $\mathbb{R}$ and $\mathbb{C}$, rank-drop cases by Friedland (arXiv:1505.00860v4, Conjecture 8.2, under the hypotheses that the border rank is strictly below the rank and at most one above the rank of the unfolding). A companion preprint by the same author (doi:10.5281/zenodo.25544780, version 1; Theorem 1, Lemma 9, and Proposition 10, using de Bondt arXiv:1609.03904v2, Theorem 7.2 and Corollary 7.3(iii)) proves the equality over $\mathbb{R}$ for all binary forms ($n \le 2$), for all $n$ when $\underline{R}_{\mathbb{R}}(T) \le d$, and for $n \ge 4$ when $\underline{R}_{\mathbb{R}}(T) \le d + 1$; the case left is $n = 3$, $\underline{R}_{\mathbb{R}}(T) = d + 1$. For $d = 3$ that case is contained in Seigal (arXiv:1801.05377v1, Proposition 4.6; J. Symbolic Comput. 101 (2020), doi:10.1016/j.jsc.2019.10.001), whose proof reads row 10 of Banchi's table of real plane cubics (arXiv:1409.8447v2, doi:10.1007/s40574-015-0027-z); we show that this row's real border rank is 4, not 3, and that Seigal's conclusion still holds. The general real ternary cubic has real rank 4 (Banchi, Theorem 2.1; Michałek, Moon, Sturmfels, and Ventura, arXiv:1601.06574v2, Proposition 3.2). For rank rather than border rank, real counterexamples to Comon's conjecture are known (Wang and Seigal arXiv:2202.11740v2; Lovitz arXiv:2609.28292v1; J. Li arXiv:2611.13823v1); Theorem 1 says nothing about rank. For $d \ge 4$ we found no earlier proof of the ternary case (arXiv, OpenAlex, Zenodo, GitHub, and web; searched 2026-12-13, 2026-12-14 and 2026-12-23); this is not a claim of priority. 

**Method.** Using statements of the companion preprint (Theorems 1 and 2, Lemmas 4, 6, 7, 8, 9 and 11, and Proposition 10, restated in Section 1.2 of the paper), we treat concise ternary forms at $\underline{R}_{\mathbb{R}}(T) = d + 1$ in four parts: a real inflection Weierstrass $4$-cube limit at $d = 3$; the weak Lefschetz theorem of Boij, Migliore, Miró-Roig, and Nagel (arXiv:2406.17943v1, Lemma 2.3, Theorem 2.6(i), Theorem 4.1) combined with a commuting-surjection argument on the slot graph for $d \ge 5, h_2(T) \ge 5$; a real-smoothability theorem for real-supported zero-dimensional subschemes on all five $\mathrm{GL}_3(\mathbb{R})$-orbits of nonzero real plane conics (closing $d = 4, h_2(T) = 5$ and real-supported length-$4$ complete intersections); and a classification of non-real-supported length-$4$ complete intersections into four normal-form families (II.2a, II.2b, II.3a, II.3b), each proved to satisfy $\underline{R}_{\mathbb{R}}(T) \ge d + 2$ for every $d \ge 4$ via a support argument for $\operatorname{Re}(\gamma(x+iy)^k) + c z^k$, the $8 \times 8$ skew-symmetric Koszul–Ottaviani matrix (after Ottaviani, arXiv:0712.2527v1, Theorem 1.2), non-$2$-colorability of the Petersen graph $KG(5, 2)$, a two-slot Brahmagupta–Fibonacci scheme elimination, and degree induction. 

**Verification.** Unzip the archive, verify checksums with `shasum -a 256 -c SHA256SUMS`, and run `cd verify && python3 -B -I verify.py && python3 -B -I stress.py` (pure Python standard library, exact `int`/`Fraction` arithmetic, zero floats; 0.07 s and 0.26 s on Apple M5 Max (macOS 27.2.1), Python 3.15.3, Lean 4.36.0 (Mathlib rev fc4f59e5)). Both scripts refuse `python3 -O`; the stress script passes 4 independent recomputations and 5 boundary checks and rejects 10/10 targeted mutations. From a Lean 4.36.0 + Mathlib (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) project root, `lake env lean lean/RealBorderComonCore.lean` compiles in 9.78 s with zero errors, zero warnings, zero `sorry`, zero `native_decide`, and only standard axioms `[propext, Classical.choice, Quot.sound]` across all 23 declarations (archived in `logs/axioms.log`). 

**Scope and limits.** Projective algebraic-geometry arguments (Hilbert-scheme compactness, Hilbert–Chow support closedness, implicit-function-theorem real smoothings on $Q_4$ and $Q_5$, weak Lefschetz, Category II orbit classification, the support argument for $\operatorname{Re}(\gamma(x+iy)^k) + c z^k$, degree induction, and cited theorems) are proved on paper rather than formalized in Lean, and were checked by AI referees, not peer reviewed. Theorem 1 depends on the companion preprint, which has not been peer reviewed either. Whether the implication extends to $\underline{R}_{\mathbb{R}}(T) \le d + 2$ for $n \in \{3, 4\}$ is open; between that range and the example with border ranks 91 and 92, the exact range of border ranks for which equality holds over $\mathbb{R}$ is open. All verification code is original (MIT license for code, CC BY 4.0 for text). Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [real-border-comon-d-plus-1.pdf](real-border-comon-d-plus-1.pdf) | 249,009 | `6c3e74cc177bfff08031083984e17705` |
| [real-border-comon-d-plus-1.zip](real-border-comon-d-plus-1.zip) | 322,180 | `e6695d19af69076a618852ebe3e156d4` |

## How to cite

```bibtex
@misc{pullagurla_real_border_comon_d_plus_1,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Real symmetric tensors of order d and real border rank at most d+1 have equal ordinary and symmetric border rank},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25544847},
  url          = {https://doi.org/10.5281/zenodo.25544847}
}
```
