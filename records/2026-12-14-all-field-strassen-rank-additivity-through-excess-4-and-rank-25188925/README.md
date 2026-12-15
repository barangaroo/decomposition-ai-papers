# All-Field Strassen Rank Additivity through Excess 4 and Rank 8, Exact Binary Rank of 𝔽₂[x]/(x⁴) × 𝔽₂[x]/(x⁴), and Sharp Binary Waring Thresholds

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-14 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25188925.svg)](https://doi.org/10.5281/zenodo.25188925)

- **Read:** [all-field-strassen-additivity.pdf](all-field-strassen-additivity.pdf) · [web page](https://decomposition.ai/papers/all-field-strassen-additivity/) · [Zenodo record](https://zenodo.org/records/25188925)
- **Cite:** [doi:10.5281/zenodo.25188925](https://doi.org/10.5281/zenodo.25188925) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, Strassen additivity, direct sum conjecture, finite fields, matroid union, bilinear complexity, Waring rank, Reed-Muller codes, Lean 4

## Abstract

We prove Strassen's direct-sum rank additivity $R_{\mathbb{K}}(T_1 \oplus T_2) = R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2)$ over **every** field $\mathbb{K}$ (all characteristics, finite or infinite, including $\mathbb{F}_2$) for all $a \times 3 \times 3$ tensors, all tensors with rank excess $e_r(T) \le 4$, all tensors with maximum mode rank $d(T) \le 3$, all tensors with $R_{\mathbb{K}}(T) \le 8$, and all pairs with $R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) \le 17$. Combining this all-field theorem with a Lean 4.36.0 kernel proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ yields $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)) = 15$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8) = 14$, and all-field $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$. In contrast, we establish sharp binary Waring additivity thresholds via punctured Reed--Muller codes $\mathrm{RM}(n-4,n)^*$ and $\mathrm{RM}(n-3,n)^*$. This is a preprint (not peer reviewed) accompanied by a standalone Lean 4.36.0 formalization (zero Mathlib) and exact zero-float Python verification suites. 

**Background.** Over $\mathbb{R}$ and $\mathbb{C}$, Buczyński, Postinghel, and Rupniewski (arXiv:1902.06582v2, Theorems 4.16--4.18, doi:10.1137/19M1243099) proved Strassen rank additivity for $a \times 3 \times 3$ tensors and for $R(T) \le 6$, leaving the $\mathbb{F}_2$ case open in Remark 1.3 because $R_{\mathbb{F}_2}(M_{\mathbb{F}_8/\mathbb{F}_2}) = 6$ (Lempel--Seroussi--Winograd, doi:10.1016/0304-3975(83)90108-1) exceeds the $\mathbb{R}/\mathbb{C}$ bound $a + 2$. Rupniewski (arXiv:2209.11040v1, Theorem 1.0.3(1), doi:10.1016/j.laa.2024.06.016) proved $(1,2)$-hook additivity over arbitrary fields, and Li (arXiv:2611.04502v1, Theorems 3.1, 3.5 and Corollary 3.4) proved the excess-gap bound $\Delta_r(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$ and additivity for $\min e_r \le 4$, $\min d \le 3$, $\min R \le 8$, and $R_1 + R_2 \le 17$ over $\mathbb{R}$ and $\mathbb{C}$ using the $a \times 3 \times 3$ theorem of Buczyński--Postinghel--Rupniewski and maximal-rank bounds of Sumi, Miyazaki, and Sakata (doi:10.1007/s10463-010-0294-5). In binary symmetric-tensor Waring rank, $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$ (giving $13 < 7 + 7$ for $m = 2$) is known in quantum $T$-count synthesis (Stavrou, arXiv:1302.5005v2; Campbell--Howard, arXiv:1606.01904v5, doi:10.1103/PhysRevA.95.022316; Mazumder, arXiv:2610.01024v3). We found no earlier proof of all-field $a \times 3 \times 3$ additivity, all-field $e_r \le 4$ or $R \le 8$ additivity, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, or the punctured Reed--Muller binary Waring threshold classification (arXiv, CrossRef, OpenAlex, Zenodo, Hexagon, Palomar, GitHub, and web; searched 2026-12-14); this is not a claim of priority. 

**Method.** We prove the universal pencil bound $R_{\mathbb{K}}(a \times b \times 2) \le a + b - 1$ ($a, b \ge 1$) via Frobenius normal form and a $3$-term Karatsuba identity (giving an independent matroid-union proof of Rupniewski's $(1,2)$-hook theorem), establish the universal all-field bound $R_{\mathbb{K}}(a \times 3 \times 3) \le a + 3$ via hyperplane rank-$1$ spanning and explicit border-clearing identities, and combine Edmonds' matroid union theorem (doi:10.6028/jres.069B.004) with two-mode retraction to prove all-field $a \times 3 \times 3$ and $R_{\mathbb{K}} \le 6$ additivity. Replacing the $\mathbb{R}/\mathbb{C}$ small-format input in Li (arXiv:2611.04502v1, Section 4) and splitting at $d \le 3$ versus $d \ge 4$ lifts $c_{re}$, $e_r \le 4$, $d \le 3$, $R \le 8$, and $R_1 + R_2 \le 17$ to every field $\mathbb{K}$ without needing maximal-rank bounds for $d \ge 4$. For binary symmetric tensors in $\mathcal{C}_3(\mathbb{F}_2^n) \subseteq \mathrm{TS}^3(\mathbb{F}_2^n)$ (resp. formal cubics $\mathbb{F}_2[x_1,\dots,x_n]_3$), identifying the cube-relation kernel as $\mathrm{RM}(n-4,n)^*$ of minimum weight $15$ (resp. $\mathrm{RM}(n-3,n)^*$ of minimum weight $7$) yields sharp additivity thresholds $R_1 + R_2 \le 7$ / $n_1 + n_2 \le 3$ with sharp rank-$1$ failure $\det_3 \oplus e_4^{\otimes 3}$ ($7 < 8$), plus an exhaustive 4,194,304-codeword $\mathrm{RM}(2,6)^*$ sweep proving uniqueness of $\det_3$ for identical-copy subadditivity on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$. 

**Verification.** Unzip the archive, verify checksums with `shasum -a 256 -c SHA256SUMS`, and run `cd verify && python3 -B -I verify.py && python3 -B -I stress.py` (Python standard library only, exact arithmetic, zero floats; ~3.69 s and ~0.14 s on Apple M5 Max (macOS 27.2.1), Python 3.9.6, Lean 4.36.0 (zero Mathlib)). Both scripts refuse `python3 -O` and reject 14/14 corrupted-witness mutations. Run `lean lean/AllFieldAdditivity.lean` with Lean 4.36.0 (zero Mathlib; ~11.50 s): zero errors, zero warnings, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only across all 26 public theorems (archived in `logs/axioms.log`). 

**Scope and limits.** Lean 4.36.0 checks 26 core algebraic, retraction, combinatorial, $T_4$ exact-rank, and binary-Waring theorems; exact Python enumerations certify the finite $\mathbb{F}_2$ orbit, codimension-$2$, $T_4$, and $\mathrm{RM}(2,6)^*$ classifications; the remaining general-dimension arguments (Frobenius normal form, Edmonds' matroid union theorem, $a \times 3 \times 3$ case assembly, field-free audit of Li Section 4, and general-$n$ Reed--Muller duality) are proved on paper. Strassen additivity over $\mathbb{F}_2$ for $R_{\mathbb{F}_2}(T) \ge 9$ ($e_r \ge 5$) and maximal-rank bounds $R_{\mathbb{F}_2}(T) \le d(d+1)/2$ for $d \ge 4$ remain open. All verification code is original (MIT license for code, CC BY 4.0 for text). Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [all-field-strassen-additivity.pdf](all-field-strassen-additivity.pdf) | 192,304 | `bb4d03017205581ea1737e18d512f2ea` |
| [all-field-strassen-additivity.zip](all-field-strassen-additivity.zip) | 283,407 | `b63e3d759737ef77e4cc629d219eeb5a` |

## How to cite

```bibtex
@misc{pullagurla_all_field_strassen_additivity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {All-Field Strassen Rank Additivity through Excess 4 and Rank 8, Exact Binary Rank of 𝔽₂[x]/(x⁴) × 𝔽₂[x]/(x⁴), and Sharp Binary Waring Thresholds},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25188925},
  url          = {https://doi.org/10.5281/zenodo.25188925}
}
```
