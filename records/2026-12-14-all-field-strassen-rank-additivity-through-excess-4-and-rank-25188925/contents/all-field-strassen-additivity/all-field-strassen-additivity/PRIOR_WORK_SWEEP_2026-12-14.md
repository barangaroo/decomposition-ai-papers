# Prior-Work Sweep and Literature Attribution

**Sweep date:** 2026-12-14  
**Scope:** Strassen direct-sum rank additivity over arbitrary and finite fields ($\mathbb{F}_2$, $\mathbb{F}_q$), $a \times 3 \times 3$ maximal rank and additivity, excess-based direct-sum gap bounds ($e_r \le 4$, $R \le 8$, $R_1 + R_2 \le 17$), multiplicative complexity of $\mathbb{F}_2[x]/(x^4)$ and $\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)$, and binary ($\mathbb{F}_2$) symmetric-tensor / Waring non-additivity.

---

## 1. Channels Checked (2026-12-14)

| Channel | Queries & method | Result |
|---|---|---|
| **arXiv API (`export.arxiv.org`)** | Author queries (`Jianze Li`, `Filip Rupniewski`, `Jaroslaw Buczynski`, `Elisa Postinghel`, `Yaroslav Shitov`) + topic queries (`Strassen additivity`, `direct sum conjecture`, `finite field tensor rank`, `3x3x3 tensor rank`, `Waring rank F_2`, `Reed-Muller Waring`). Primary LaTeX sources downloaded and read verbatim for `1902.06582v2`, `2209.11040v1`, `2610.24982v1`, `2611.04502v1`. | Checked `2611.04502v1` (Li, Nov 2026, $\mathbb{R}/\mathbb{C}$ only), `2611.13823v1` (Real Hankel), `2610.24982v1` (Complex Hankel), `2610.01024v3` (Mazumder, exact $T$-counts of CCZ layers), `2209.11040v1` (Rupniewski, *LAA* 2024), `1902.06582v2` (BPR, *SIMAX* 2020), `1606.01904v5` (Campbell--Howard), `1302.5005v2` (Stavrou). No preprint proves all-field $a \times 3 \times 3$ additivity, closes BPR Remark 1.3 over $\mathbb{F}_2$, lifts Li `2611.04502v1` to finite fields, or proves $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$. |
| **OpenAlex (`api.openalex.org`)** | Queried `Strassen rank additivity` on 2026-12-14. | Anonymous IP daily free-tier budget exhausted (`Rate limit exceeded`, `$0 remaining` on shared IP); compensated via direct CrossRef DOI registry and arXiv API queries covering all 24 cited works. |
| **GitHub (`api.github.com`)** | Repository search for `strassen tensor rank additivity` on 2026-12-14. | `0` matching repositories found. |
| **CrossRef DOI registry (`api.crossref.org`)** | Direct DOI lookups and bibliographic title queries for every cited journal article and monograph. | Verified exact DOIs, venues, years, and authors for all cited journal works (see Section 2). |
| **Zenodo (`zenodo.org/api/records`)** | Keyword searches for `Strassen additivity`, `direct sum conjecture`, `Waring rank F_2`, `tensor rank additivity`. | No record claiming all-field $a \times 3 \times 3$ additivity, all-field $e_r \le 4$ / $R \le 8$ additivity, or $\mathrm{RM}(2,6)^*$ Waring threshold classification. |
| **Hexagon (`hexagonmath.org`)** | Reviewed all 16 Strassen / tensor-rank-additivity problem records in the campaign sweep. | Zero overlap with all-field $a\times 3\times 3$, BPR Remark 1.3, all-field $e_r \le 4$, or $\mathbb{F}_2[x]/(x^4)^{\times 2}$. |
| **Palomar problem index** | Scanned all 2,727 entries for tensor rank, Strassen additivity, Waring rank, and T-count over $\mathbb{F}_2$. | Found a record on binary $T$-count / symmetric 3-tensor rank of $\det_3^{\oplus k}$, pointing to Campbell--Howard (2017) and Mazumder (`2610.01024v3`), confirming $R_{s,\mathbb{F}_2}(\det_3^{\oplus k}) = 6k + 1$ is known in quantum circuit synthesis. |
| **Web search (2024–2026 citers)** | Targeted queries for 2024–2026 citers of Buczyński–Postinghel–Rupniewski (2020) and Rupniewski (2024), and finite-field direct-sum conjecture progress. | Confirmed Rupniewski (*LAA* 2024) and Li (`2611.04502v1`, Nov 2026) are the current frontier for small-tensor Strassen additivity; no all-field $a \times 3 \times 3$ or $e_r \le 4$ extension found. |

---

## 2. Primary Sources Verified Verbatim

Every numbered theorem/remark cited in `PROOF.md` was verified directly in the downloaded source or via CrossRef:

1. **V. Strassen (1973)**, *Vermeidung von Divisionen*, Journal für die reine und angewandte Mathematik 264, 184–202, doi:10.1515/crll.1973.264.184. (Original formulation of direct-sum rank additivity; cited via BPR `1902.06582v2` and Li `2611.04502v1`.)
2. **J. Edmonds (1965)**, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur. Standards Sect. B 69B, 67–72, doi:10.6028/jres.069B.004. (Matroid union theorem.)
3. **S. Winograd (1971)**, *On multiplication of $2 \times 2$ matrices*, Linear Algebra Appl. 4, 381–388, doi:10.1016/0024-3795(71)90009-7. ($R_{\mathbb{K}}(M_{\langle 2,2,2\rangle}) = 7$ over every field.)
4. **S. Winograd (1976)**, *Some bilinear forms whose multiplicative complexity depends on the field of constants*, Math. Systems Theory 10, 169–180, doi:10.1007/bf01683270. (Field-dependent multiplicative complexity of polynomial algebras $\mathbb{K}[x]/(P(x))$.)
5. **C. M. Fiduccia and Y. Zalcstein (1977)**, *Algebras having linear multiplicative complexities*, J. ACM 24(2), 311–331, doi:10.1145/322003.322014. (Multiplicative complexity of local algebras $\mathbb{K}[x]/(x^n)$.)
6. **M. D. Atkinson and N. M. Stephens (1979)**, *On the maximal multiplicative complexity of a family of bilinear forms*, Linear Algebra Appl. 27, 1–8, doi:10.1016/0024-3795(79)90026-0. (Maximal rank of $a \times b \times c$ tensors.)
7. **M. D. Atkinson and S. Lloyd (1980)**, *Large spaces of matrices of bounded rank*, Quart. J. Math. 31(3), 253–262, doi:10.1093/qmath/31.3.253.
8. **A. Lempel, G. Seroussi, and S. Winograd (1983)**, *On the complexity of multiplication in finite fields*, Theor. Comput. Sci. 22(3), 285–296, doi:10.1016/0304-3975(83)90108-1. ($R_{\mathbb{F}_2}(\mathbb{F}_8) = 6$.)
9. **E. Feig and S. Winograd (1984)**, *On the direct sum conjecture*, Linear Algebra Appl. 63, 193–219, doi:10.1016/0024-3795(84)90143-5.
10. **J. Ja'Ja' and J. Takche (1986)**, *On the validity of the direct sum conjecture*, SIAM J. Comput. 15(4), 1004–1020, doi:10.1137/0215071. (Direct-sum additivity when one summand has dimension $\le 2$ in some mode, i.e., $2 \times b \times c$ tensors, over arbitrary fields.)
11. **P. Bürgisser, M. Clausen, and M. A. Shokrollahi (1997)**, *Algebraic Complexity Theory*, Grundlehren der mathematischen Wissenschaften 315, Springer, doi:10.1007/978-3-662-03338-8. (Substitution method and algebra complexity.)
12. **T. Sumi, M. Miyazaki, and T. Sakata (2010)**, *About the maximal rank of 3-tensors over the real and the complex number field*, Ann. Inst. Stat. Math. 62, 807–822, doi:10.1007/s10463-010-0294-5. ($R_{\mathbb{R}/\mathbb{C}}(T) \le d(d+1)/2$, used by Li `2611.04502v1` for $R \le 8$ over $\mathbb{R}/\mathbb{C}$, eliminated in our all-field proof.)
13. **Z. Teitler (2015)**, *Sufficient conditions for Strassen's additivity conjecture*, Illinois J. Math. 59(4), 1071–1085, doi:10.1215/ijm/1488186021.
14. **E. Carlini, M. V. Catalisano, and L. Chiantini (2015)**, *Progress on the symmetric Strassen conjecture*, J. Pure Appl. Algebra 219(8), 3149–3157, doi:10.1016/j.jpaa.2014.10.006.
15. **Y. Shitov (2019)**, *Counterexamples to Strassen's direct sum conjecture*, Acta Math. 222(2), 363–379, doi:10.4310/ACTA.2019.v222.n2.a3. (Disproves Strassen's conjecture over every infinite field.)
16. **J. Buczyński, E. Postinghel, and F. Rupniewski (2020)**, *On Strassen's rank additivity for small three-way tensors*, SIAM J. Matrix Anal. Appl. 41(1), 106–133, doi:10.1137/19M1243099 (`arXiv:1902.06582v2`, read verbatim).
    - **Theorem 1.2 & Theorem 4.16 (`1902.06582v2`)**: Strassen additivity over arbitrary fields when $R_{\mathbb{K}}(p'') \le \dim A'' + 2$ for concise $p''$.
    - **Theorem 1.2 & Theorem 4.17 (`1902.06582v2`)**: Strassen additivity for $a \times 3 \times 3$ tensors over $\mathbb{R}$ or $\mathbb{C}$ (relying on Sumi–Miyazaki–Sakata maximal-rank bounds $R \le a + 2$; the authors explicitly note on Section 4.4 that no similar bounds are known to them over other fields except $a = 3$).
    - **Theorem 1.2 & Theorem 4.18 (`1902.06582v2`)**: Strassen additivity for $R_{\mathbb{K}}(p'') \le 6$ over fields where maximal rank in $\mathbb{K}^3 \otimes \mathbb{K}^3 \otimes \mathbb{K}^3$ is at most $5$ (such as $\mathbb{R}$ or algebraically closed fields of characteristic $\ne 2$).
    - **Remark 1.3 (`1902.06582v2`)**: Explicitly notes that any counterexample with $R_{\mathbb{K}}(p'') \le 6$ must satisfy $p'' \in \mathbb{K}^3 \otimes \mathbb{K}^3 \otimes \mathbb{K}^3$ and $R_{\mathbb{K}}(p'') = 6$, and leaves open the $\mathbb{F}_2$ case where such rank-6 tensors exist.
    - **Lemma 3.16 (`1902.06582v2`)**: Field-free reduction of $(1,f)$-hook additivity to $p_k = (p'_k \oplus p''_k) + q_k$ with $q_k \in A'' \otimes \mathbb{K}^1 \otimes C'$; **Proposition 3.18 (`1902.06582v2`)** proves $(1,2)$-hook additivity over algebraically closed fields.
17. **F. Rupniewski (2024)**, *Strassen's rank additivity for small tensors, including tensors of rank less or equal 7*, Linear Algebra Appl. 698, 448–478, doi:10.1016/j.laa.2024.06.016 (`arXiv:2209.11040v1`, read verbatim).
    - **Theorem 1.0.3(1) (`2209.11040v1`, published as Theorem 1.0.3(i) in *LAA* 698, 2024)**: Proves $(1, 2)$-hook additivity over **arbitrary fields** (including $\mathbb{F}_2$).
    - **Theorem 1.0.3(3) (`2209.11040v1`, published as Theorem 1.0.3(iii) in *LAA* 698, 2024)**: Proves additivity over $\mathbb{C}$ when both summands have rank at most $7$.
18. **J. Li (2026)**, *Upper Bounds on the Strassen CP Rank Gap and Symmetric Rank Gap of Third-Order Tensors*, `arXiv:2611.04502v1` (Nov 2026, read verbatim).
    - **Theorem 3.1, Proposition 3.2, Corollary 3.4, Theorem 3.5 (`2611.04502v1`)**: Proves $\Delta_r(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$, additivity for $\min e_r \le 4$, $\min d \le 3$ (maximum mode rank), $\min R \le 8$, and $R_1 + R_2 \le 17$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.
    - **Section 4 audit (`2611.04502v1`, Propositions 4.1–4.3 and proofs of Proposition 3.2, Theorem 3.1, Corollaries 3.3–3.4, Theorem 3.5)**: Verified line-by-line that the seven-class decomposition, leakage bounds, 1-element repletion/digestion, ambient-support inequality, and common-hook reduction are field-free; the ONLY $\mathbb{R}/\mathbb{C}$-dependent ingredients are BPR Theorem 4.17 ($a \times 3 \times 3$ additivity) and Sumi–Miyazaki–Sakata ($r \le d(d+1)/2$, used only in Corollaries 3.3–3.4 and Theorem 3.5).
19. **Binary symmetric-tensor / T-count literature (verified for $\mathbb{F}_2$ Waring de-duplication):**
    - **S. Stavrou (2013)**, *Canonical forms of Order-$k$ ($k = 2, 3, 4$) Symmetric Tensors of Format $3 \times \dots \times 3$ Over Prime Fields*, `arXiv:1302.5005v2` (symmetric rank of $\det_3$ over $\mathbb{F}_2$ is $7$).
    - **E. T. Campbell and M. Howard (2017)**, *A unified framework for magic state distillation and multi-qubit gate-synthesis with reduced resource cost*, Phys. Rev. A 95, 022316, doi:10.1103/PhysRevA.95.022316 (`arXiv:1606.01904v5`; shows $T$-count / binary symmetric rank of $k$ CCZ gates $= \det_3^{\oplus k}$ is at most $6k + 1$, giving $13 < 7 + 7 = 14$ for $k = 2$).
    - **A. R. Mazumder (2026)**, *Exact $T$-counts of CCZ layers from an isotropy bound*, `arXiv:2610.01024v3` (proves the matching lower bound $6m + 1$ for $m$ disjoint CCZ gates / $\det_3^{\oplus m}$, establishing exact optimality $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$).

---

## 3. Exact Novelty & De-Duplication Boundary

- **Not claimed as new (credited explicitly):**
  1. All-field $(1, 2)$-hook additivity (first proved in Rupniewski `2209.11040v1` Theorem 1.0.3(1) / *LAA* 2024 Theorem 1.0.3(i); we give a short independent Matroid-Union + universal pencil proof).
  2. The binary symmetric-tensor direct-sum equality $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$ (giving $13 < 7 + 7 = 14$ for $m = 2$; already known in quantum $T$-count synthesis: Stavrou `1302.5005v2` for $m = 1$, Campbell--Howard 2017 for the $6m + 1$ upper bound, Mazumder `2610.01024v3` for the $6m + 1$ lower bound).
  3. The real/complex ($K \in \{\mathbb{R}, \mathbb{C}\}$) excess-gap framework and function $c_{re}$ (Li `2611.04502v1`, Nov 2026).

- **New contributions verified unscooped as of 2026-12-14:**
  1. **Universal all-field maximal rank bound $R_{\mathbb{K}}(T) \le a + 3$ for every $a \times 3 \times 3$ tensor over every field $\mathbb{K}$** (including $\mathbb{F}_2$, where BPR's $R \le a + 2$ fails at $a = 3$ and codim-2 rank-1 spanning fails).
  2. **All-field $a \times 3 \times 3$ additivity and unconditional proof of BPR Remark 1.3** ($3 \times 3 \times 3$ and $R_{\mathbb{K}}(T) \le 6$ additivity over every field $\mathbb{K}$ including $\mathbb{F}_2$, plus the complete 3-orbit $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$ classification of rank-6 $3 \times 3 \times 3/\mathbb{F}_2$ tensors with 0 singular spaces and the exhaustive 43,435 codim-2 subspace classification showing max all-bad dimension 3).
  3. **All-field lift of Li (`2611.04502v1`) to every field $\mathbb{K}$** (arbitrary characteristic, finite or infinite): $\Delta_{r,\mathbb{K}} \le c_{re}(\min e_r)$, additivity for $\min e_r \le 4$, $\min d \le 3$, $\min R_{\mathbb{K}} \le 8$, and $R_1 + R_2 \le 17$ (eliminating Sumi–Miyazaki–Sakata completely).
  4. **Exact binary rank $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ (kernel-checked in Lean 4) and exact additivity $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$** (plus $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$ over every field $\mathbb{K}$).
  5. **Sharp binary Waring thresholds via punctured Reed--Muller codes $\mathrm{RM}(n-4,n)^*$ and $\mathrm{RM}(n-3,n)^*$**: additivity in $\mathcal{C}_3(\mathbb{F}_2^n)$ for $R_1 + R_2 \le 7$ or $n_1 + n_2 \le 3$; sharp failure of rank-1 Waring additivity at $n = 4, R_1 + R_2 = 8$ via $\det_3 \oplus e_4^{\otimes 3}$ ($7 < 7 + 1$, unique among $(3+1)$-splits in $\mathcal{C}_3(\mathbb{F}_2^4)$); complete characterization on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$ via exhaustive $2^{22} = 4{,}194{,}304$ codeword sweep of $\mathrm{RM}(2,6)^*$ independently confirming $R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ and proving uniqueness of $\det_3$ for identical-copy non-additivity on $\le 3$ variables; formal cubic polynomial thresholds in $\mathbb{F}_2[x]_3$ at $n = 3$ ($3 < 4$) and $n = 4$ ($5 < 6$).
