# Strassen's rank additivity holds over every field when one tensor has rank at most eight, with exact binary ranks and Waring thresholds

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25586963.svg)](https://doi.org/10.5281/zenodo.25586963)

- **Read:** [all-field-strassen-additivity.pdf](all-field-strassen-additivity.pdf) · [web page](https://decomposition.ai/papers/all-field-strassen-additivity/) · [Zenodo record](https://zenodo.org/records/25586963)
- **Cite:** [doi:10.5281/zenodo.25586963](https://doi.org/10.5281/zenodo.25586963) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** tensor rank, Strassen additivity, direct sum conjecture, finite fields, matroid union, bilinear complexity, Waring rank, Reed-Muller codes, Lean 4

## Abstract

We prove Strassen's direct-sum rank additivity $R_{\mathbb{K}}(T_1 \oplus T_2) = R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2)$ over **every** field $\mathbb{K}$ (all characteristics, finite or infinite, including $\mathbb{F}_2$) when one summand is an $a \times 3 \times 3$ tensor or has rank at most $6$ (Theorem 7), and the excess criteria of Li (arXiv:2611.04502v1, stated there over $\mathbb{R}$ and $\mathbb{C}$) over every field: $\Delta_{r,\mathbb{K}}(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$, and additivity whenever the smaller rank excess is at most $4$, one summand has maximum mode rank at most $3$, one summand has rank at most $8$, or the ranks sum to at most $17$ (Theorem 9). With a Lean 4.36.0 proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ this gives $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)) = 15$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8) = 14$ and, over every field, $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$. For binary symmetric (Waring) rank we determine sharp additivity thresholds through punctured Reed--Muller codes. The rank-eight case of Theorem 9, the headline of the title, is proved here through Theorem 3 of our later record doi:10.5281/zenodo.25571820 (a preprint by the same author, checked by AI referees only). Preprint, not peer reviewed.

**Version 2** (24 December 2026) corrects the proof of Theorem 9. Step 3 of the version 1 proof used the rank formula of Rupniewski's one-element digestion (arXiv:2209.11040v1, Lemma 6.3.3(i) and Corollary 6.3.5(iv)): removing a pure basis element of a minimum cover from its own summand lowers the joint rank by exactly one. Our later record (doi:10.5281/zenodo.25571820, Theorem 1) shows that over every field this can fail, so that step is not justified. Version 2 removes the old argument and derives every part of Theorem 9, with its statement unchanged, from Theorem 3 of that record, whose proof uses no repletion or digestion, together with Theorem 7(1) and the Lean-checked arithmetic Lemmas 9a--9d. The case $\max(a,b,c) \ge 4$ of Theorem 7(2), taken in version 1 from Theorem 4.17 of Buczyński, Postinghel and Rupniewski (arXiv:1902.06582v2; cited there under the number 4.16), whose proof uses their digestion Lemma 4.15, now also follows from that Theorem 3. The prose proof of Lemma 4a named the map $X \mapsto M^{-T}X$ where $X \mapsto M^{T}X$ is meant; its statement and Lean proof are unchanged. The proof of Theorem 3 was amended (a projection onto $C'$ is written out, and the two-matroid union rank formula is derived from Theorem 1c of Edmonds and Fulkerson), and Section 4 corrects version 1's condition $|\mathbb{K}| \ge 5$ for $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) = 7$ to a sourced sufficient condition $|\mathbb{K}| \ge 6$. All statements are otherwise unchanged. Version 2 also credits earlier sources that version 1 did not cite: Bremner and Hu (arXiv:1206.5179v1) found the three orbits of $3 \times 3 \times 3$ tensors of rank $6$ over $\mathbb{F}_2$ that Computational result 8a recounts; Lavrauw, Pavan and Zanella (doi:10.1080/03081087.2012.701299) proved the case $a = 3$ of Theorem 6 over every field; and the orbit catalogue of Khoruzhii, Gelß and Pokutta (doi:10.5281/zenodo.23725762, October 2026) lists rank $8$ for the orbit of $\mathbb{F}_2[x]/(x^4)$, the value of Theorem 10. After the first referee pass it also credits Amy and Mosca (doi:10.1109/TIT.2019.2906374) and Heyfron and Campbell (doi:10.1088/2058-9565/aad604) for the Reed--Muller kernel of Theorem 12(1) and Proposition 14, and Song, Zheng and Huang (doi:10.1137/21M1431424), whose maximal ranks of $m \times n \times 2$ tensors imply Proposition 2; the matroid union step now cites the partition theorem of Edmonds and Fulkerson (doi:10.6028/jres.069B.016, Theorem 1c). No Lean theorem and no computation depended on the digestion formula; the Lean file and both Python scripts are byte-for-byte those of version 1.

**Background.** Buczyński, Postinghel and Rupniewski (arXiv:1902.06582v2, doi:10.1137/19M1243099) proved additivity for $a \times 3 \times 3$ tensors over $\mathbb{R}$ and $\mathbb{C}$ (Theorem 4.18) and noted the case of rank-$6$ tensors in $\mathbb{K}^3 \otimes \mathbb{K}^3 \otimes \mathbb{K}^3$, which occur over $\mathbb{F}_2$ (Remark 1.3). Rupniewski states $(1,2)$-hook additivity over every field (arXiv:2209.11040v1, Theorem 1.0.3(i)). Li proved the excess criteria over $\mathbb{R}$ and $\mathbb{C}$ (arXiv:2611.04502v1, Theorem 3.1, Corollary 3.4, (3.12)). Our later record (doi:10.5281/zenodo.25571820) proves, over every field, the stronger bound $\Delta \le \max\{0, e - 1 - \lceil\sqrt{e+1}\rceil\}$ in the smaller excess $e$. In binary Waring rank, $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$ is known from quantum $T$-count synthesis (Campbell and Howard, doi:10.1103/PhysRevA.95.022316; Mazumder, arXiv:2610.01024v3). The search of 24 December 2026 (arXiv, OpenAlex through its Crossref fallback, TheoremSearch, zbMATH Open, Zenodo, GitHub) found no statement of Theorems 7 or 9 or Corollary 11 by others; this is not a claim of priority.

**Method.** A pencil bound $R_{\mathbb{K}}(a \times b \times 2) \le a + b - 1$ (also implied by Song, Zheng and Huang; our proof uses the Frobenius normal form and a $3$-term Karatsuba identity) gives a proof without digestion of $(1,2)$-hook additivity. Hyperplane rank-$1$ spanning and explicit border-clearing identities give $R_{\mathbb{K}}(T) \le a + 3$ for $a \times 3 \times 3$ tensors over every field, and matroid union (Edmonds and Fulkerson, Theorem 1c) with two-mode retraction gives Theorem 7. Theorem 9 follows from the deletion-free bound of the later record through Lean-checked arithmetic. For binary symmetric tensors the cube-relation kernel is $\mathrm{RM}(n-4,n)^*$ of minimum weight $15$ (for formal cubics $\mathrm{RM}(n-3,n)^*$, weight $7$), a form of the correspondence of Amy and Mosca in the language of Heyfron and Campbell; it gives the sharp thresholds, with an exhaustive sweep of the 4,194,304 codewords of $\mathrm{RM}(2,6)^*$.

**Verification.** Unzip the archive, run `shasum -a 256 -c SHA256SUMS`, then `python3 verify.py` and `python3 stress.py` in `verify/` (standard library only, exact arithmetic; 0.87 s and 0.12 s on an Apple M5 Max (macOS 27.2.1)). Both refuse `python3 -O`; the stress file rejects 14 corrupted witnesses. `lean lean/AllFieldAdditivity.lean` with Lean 4.36.0 (no Mathlib; 16.13 s) builds with no errors or warnings; `logs/axioms.log` shows that the 26 public theorems use only axioms among `propext`, `Classical.choice` and `Quot.sound`. The code checks the Lean lemmas and the finite computations, not the paper proofs.

**Scope and limits.** Theorems 3, 6, 7 and 9, Proposition 2, Corollary 11 and the general Reed--Muller arguments are proved on paper and were checked by AI referees, not by peer review. Theorem 9 and one case of Theorem 7(2) rest on Theorem 3 of our later record, also a preprint checked by AI referees only. We have read only the abstract of Song, Zheng and Huang, and not the journal versions of the papers of Buczyński, Postinghel and Rupniewski and of Rupniewski. Whether additivity holds over $\mathbb{F}_2$ whenever one summand has rank $9$, and whether $R_{\mathbb{F}_2}(T) \le d(d+1)/2$ for $d \ge 4$, remain open. All code is original (MIT licence; text CC BY 4.0). Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [all-field-strassen-additivity.zip](all-field-strassen-additivity.zip) | 328,317 | `201ad5763e58a04d2f3927594e05fe47` |
| [all-field-strassen-additivity.pdf](all-field-strassen-additivity.pdf) | 229,418 | `cb69e7c2784d375cee0bd3af67e3fc3a` |

## How to cite

```bibtex
@misc{pullagurla_all_field_strassen_additivity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Strassen's rank additivity holds over every field when one tensor has rank at most eight, with exact binary ranks and Waring thresholds},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25586963},
  url          = {https://doi.org/10.5281/zenodo.25586963}
}
```
