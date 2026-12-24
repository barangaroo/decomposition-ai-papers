---
title: "Strassen's rank additivity holds over every field when one tensor has rank at most eight, with exact binary ranks and Waring thresholds"
title-meta: "Strassen's rank additivity holds over every field when one tensor has rank at most eight, with exact binary ranks and Waring thresholds"
author-meta: "Aditya Reddy Pullagurla"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · Version 2 · Zenodo preprint, DOI 10.5281/zenodo.25586963 (version 1: 10.5281/zenodo.25188925) · Preprint, not peer reviewed"
colorlinks: true
linkcolor: black
urlcolor: blue
geometry: margin=1in
fontsize: 11pt
header-includes:
  - |
    ```{=latex}
    \usepackage{amsmath,amssymb}
    \usepackage{xurl}
    \usepackage{microtype}
    \usepackage{float}
    \usepackage{tikz}
    \usetikzlibrary{arrows.meta}
    \usepackage{fvextra}
    \RecustomVerbatimEnvironment{verbatim}{Verbatim}{breaklines,breakanywhere,fontsize=\small}
    \DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\},fontsize=\small}
    \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
    \let\oldunderscore\_
    \renewcommand{\_}{\oldunderscore\penalty100\hskip0pt\relax}
    \ExplSyntaxOn
    \RenewDocumentCommand{\texttt}{m}
      {
        \tl_set:Nn \l_tmpa_tl { #1 }
        \tl_replace_all:Nnn \l_tmpa_tl { . } { .\penalty100\hskip0pt\relax }
        \tl_replace_all:Nnn \l_tmpa_tl { / } { /\penalty100\hskip0pt\relax }
        {\small\ttfamily\l_tmpa_tl}
      }
    \ExplSyntaxOff
    \setlength{\emergencystretch}{5em}
    ```
---

# Abstract

We establish Strassen's direct-sum rank additivity for small three-way tensors over **every** field $\mathbb{K}$ (all characteristics, finite or infinite, including $\mathbb{F}_2$), removing the $\mathbb{R}/\mathbb{C}$ and field-size hypotheses from the current frontier and determining sharp binary Waring rank thresholds. The headline case, additivity whenever one of the two tensors has rank at most eight (Theorem 9), is proved here through Theorem 3 of our later record [14], a preprint by the same author that has been checked by AI referees only:

1. **All-field maximal rank and additivity for $a \times 3 \times 3$ tensors (closing Remark 1.3 of Buczyński--Postinghel--Rupniewski, `arXiv:1902.06582v2`).** Every $a \times b \times 2$ pencil ($a, b \ge 1$) over any field $\mathbb{K}$ satisfies $R_{\mathbb{K}}(T) \le a + b - 1$ (Proposition 2; this bound also follows from the maximal ranks of $m \times n \times 2$ tensors over arbitrary fields determined by Song, Zheng and Huang [17]; we give a short self-contained proof), giving a proof without digestion of the $(1,2)$-hook additivity theorem that Rupniewski states over every field (Theorem 3). Every $a \times 3 \times 3$ tensor over any field $\mathbb{K}$ satisfies $R_{\mathbb{K}}(T) \le a + 3$, with per-format upper bounds $3, 5, 6, 7, 8, 8, 8, 8, 9$ for $a = 1, \dots, 9$ (Theorem 6). Combining matroid union (the matroid partition theorem of Edmonds and Fulkerson [6]) with two-mode retraction yields $R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S)$ for every $a \times 3 \times 3$ tensor $T$ and every tensor $S$ over every field $\mathbb{K}$, and consequently for every tensor $T$ with $R_{\mathbb{K}}(T) \le 6$ (Theorem 7). Over $\mathbb{F}_2$, we recompute that the $3 \times 3 \times 3$ tensors of rank $6$ form $3$ orbits under $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$, as found by Bremner and Hu [3] (none of them singular) and all $43{,}435$ codimension-$2$ subspaces of $\mathbb{F}_2^{3 \times 3}$ ($6{,}419$ not spanned by rank-$1$ matrices; maximum all-bad subspace dimension $3$; Computational results 8a--8b).
2. **The excess criteria of Li (`arXiv:2611.04502v1`, stated over $\mathbb{R}$ and $\mathbb{C}$) over every field.** Over every field $\mathbb{K}$ the excess-gap bound $\Delta_{r,\mathbb{K}}(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$ holds, and Strassen additivity holds whenever $\min\{e_r(T_1), e_r(T_2)\} \le 4$, $\min\{d(T_1), d(T_2)\} \le 3$, $\min\{R_{\mathbb{K}}(T_1), R_{\mathbb{K}}(T_2)\} \le 8$, or $R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) \le 17$ (Theorem 9). In this version the proof of Theorem 9 rests on the bound of our later record [14, Theorem 3], whose proof uses no repletion or digestion, together with Theorem 7 and the arithmetic Lemmas 9a--9d; no maximal-rank bound for $d \ge 4$ is used.
3. **Exact binary algebra ranks.** We prove in Lean 4 (and independently verify by exact enumeration; the value is also contained in the orbit catalogue [9], see Section 0) that $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ (Theorem 10), so its excess is $e_r = 8 - 4 = 4$. By Theorem 9, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \oplus S) = 8 + R_{\mathbb{F}_2}(S)$ for every tensor $S$ over $\mathbb{F}_2$; in particular, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)) = 15$, and $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8) = 14$. Over every field $\mathbb{K}$, $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$ (Corollary 11).
4. **Sharp binary Waring thresholds via punctured Reed--Muller codes.** In the symmetric tensor space $\mathrm{TS}^3(\mathbb{F}_2^n)$, the kernel of the cube-sum map is the punctured Reed--Muller code $\mathrm{RM}(n-4, n)^*$ of minimum Hamming weight $15$ ($n \ge 4$); this is a form of the correspondence between $T$-count and decoding $\mathrm{RM}(n-4,n)^*$ due to Amy and Mosca [1], in the symmetric-tensor language of Heyfron and Campbell [7] (Theorem 12(1) is not new; the additions are the thresholds and Computational result 13). Hence symmetric rank over $\mathbb{F}_2$ is additive whenever $n_1 + n_2 \le 3$ or $R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2) \le 7$, and both thresholds are sharp via the failure of rank-$1$ Waring additivity $\det_3 \oplus e_4^{\otimes 3}$ at $n = 4, R_1 + R_2 = 8$ ($7 < 7 + 1$; Theorem 12). While $R_{s,\mathbb{F}_2}(\det_3^{\oplus m}) = 6m + 1$ (giving $13 < 7 + 7$ for $m = 2$) is previously known in quantum $T$-count synthesis (upper bound: Campbell--Howard 2017; lower bound: Mazumder `arXiv:2610.01024v3`), an exhaustive sweep of all $2^{22} = 4{,}194{,}304$ codewords of $\mathrm{RM}(2,6)^*$ independently confirms $R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ and proves uniqueness of $\det_3$ for identical-copy subadditivity on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$ (Computational result 13). In the distinct formal cubic polynomial model $\mathbb{F}_2[x_1, \dots, x_n]_3$, the kernel is $\mathrm{RM}(n-3, n)^*$ of minimum weight $7$, shifting the sharp thresholds to $n = 3$ ($3 < 4$) and identical copies at $n = 4$ ($5 < 6$; Proposition 14).

*Version 2* (24 December 2026) corrects the proof of Theorem 9. Version 1 carried the proof of Li's Proposition 3.2 over to every field, and its step 3 used the rank formula of Rupniewski's one-element digestion [15, Lemma 6.3.3(i) and Corollary 6.3.5(iv)]: removing a pure basis element of a minimum cover from its own summand lowers the joint rank by exactly one. Our later record [14] shows (its Theorem 1) that over every field this formula can fail, and that it cannot be used as stated in that step. Version 2 removes the old argument and derives Theorem 9, with its statement unchanged, from [14, Theorem 3]. The case $\max(a,b,c) \ge 4$ of Theorem 7(2) was taken in version 1 from [4, Theorem 4.17] (cited there as Theorem 4.16), whose proof uses the simultaneous digestion lemma [4, Lemma 4.15] that [14] also shows to fail as written; version 2 derives that case from [14, Theorem 3] as well. The prose proof of Lemma 4a named the wrong linear map; the statement and its Lean proof are unchanged. No Lean theorem and no computation depends on the digestion formula: the Lean file and both Python scripts are byte-for-byte those of version 1. Two further proofs were amended: in the proof of Theorem 3 a projection onto $C'$ is now written out and the rank formula for the union of two matroids is derived from the partition theorem of Edmonds and Fulkerson [6, Theorem 1c] (version 1 cited a single-matroid theorem), and Section 4 corrects the field-size condition $|\mathbb{K}| \ge 5$ that version 1 gave for $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) = 7$. All other proofs, and all statements, are unchanged. Version 2 also credits earlier sources, not cited in version 1, that contain the orbit count of Computational result 8a, the case $a = 3$ of Theorem 6, the value of Theorem 10, Proposition 2 and Theorem 12(1) (Table 2). Section 0 lists the changes, Table 1 compares the additivity statements with the cited results, and Figure 1 shows which proof uses which result.


\begin{figure}[!htb]
\centering
\begin{tikzpicture}[font=\scriptsize, x=1.18cm, y=0.85cm]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Which proof uses which result in version 2 (a diagram of logical dependencies, generated by \texttt{paper/figures/make\_fig1.py}). An arrow from A to B means that the proof of B uses A. Solid: the proofs of version 2. Dashed: the two inputs used in version 1 and removed in version 2, the one-element digestion formula of [15] in step 3 of the proof of Theorem 9 and [4, Theorem 4.17] in Theorem 7(2). The later record [14] uses Theorem 6 of this paper and nothing that depends on Theorem 9. Section 5 (binary Waring rank) uses none of these results.}
\end{figure}

# 0. What changed in version 2, and prior work

**The gap in version 1.** The proof of Theorem 9 in version 1 followed Li's proof of [12, Proposition 3.2]. Its step 3 reduced the pure terms on the $T_1$ side by iterated one-element repletion and digestion, as [12, §4.2] does (citing Corollary 6.3.5 of the journal version of [15]; we read the statement of that number in arXiv version 1), and asserted that each step leaves $\Delta$ unchanged or larger and does not increase the residual excess $\dim \mathcal{R} - \dim W_1 - R_{\mathbb{K}}(W_2)$. That assertion rests on the rank formula of the one-element digestion, which states that the joint rank falls by exactly one [15, Lemma 6.3.3(i) and Corollary 6.3.5(iv)]. Theorem 1 of our later record [14] shows that over every field there are fully replete pairs and many pure basis elements for which one such digestion leaves the joint rank unchanged, and [14, §2] notes that the formula cannot be used as stated in step 3 of the proof of Theorem 9 of version 1. We do not know whether step 3 can be repaired as written; version 2 does not use it.

**What replaces it.** [14, Theorem 3] bounds the gap over every field by $\max\{0, e - 1 - \lceil\sqrt{e+1}\rceil\}$, where $e$ is the smaller rank excess, and gives the constraints $e - \Delta \ge 4$ and $\Delta \le (e-\Delta)(e-\Delta-3)$ whenever $\Delta > 0$. Its proof uses two projection kernels of a minimum cover and Theorem 6 of this paper, and no repletion, digestion or additivity for a reduced pair. Section 3.2 derives every part of Theorem 9 from it, through the Lean-checked arithmetic of Lemmas 9a--9d and Theorem 7(1). Theorem 6 does not depend on Theorem 9, so the argument is not circular.

**Part (2) of Theorem 7.** Version 1 took the case $\max(a,b,c) \ge 4$ from [4, Theorem 4.17], the criterion that additivity holds when one summand is concise with $R \le a'' + 2$. Its proof in [4] uses Corollary 4.16(i), which is proved from Lemma 4.15; [14, Theorem 1 and Corollary 2] show that the rank formula of Lemma 4.15(i) fails as written. In that case $e_r(T) \le 6 - 4 = 2$, so version 2 takes it from [14, Theorem 3] instead (Section 2.3). The case $\min(a,b,c) \le 2$ now refers to Theorem 3 of this paper first.

**Unaffected statements.** Lemmas 1a--1c, 2a, 4b and 5a--5d, Proposition 2, Theorems 6 and 7(1), Lemma 7a, Computational results 8a and 8b, Lemmas 9a--9d (which are statements about natural numbers), Lemmas 10a--10c, Theorem 10, Lemmas 12a--12d, Theorem 12, Computational result 13, Lemmas 14a--14b and Proposition 14 keep their statements and proofs. Theorem 3 keeps its statement; its proof now writes out the projection onto $C'$ and derives the two-matroid union rank formula from [6, Theorem 1c] (after the first referee pass). It uses [4, Lemma 3.16], which is proved in Section 3 of [4] from Proposition 3.11 and Lemmas 3.14--3.15 without repletion or digestion. Section 4 replaces version 1's unsourced condition $|\mathbb{K}| \ge 5$ for $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) = 7$ by a sourced sufficient condition $|\mathbb{K}| \ge 6$. Corollary 11 keeps its statement and proof; it now rests on the version 2 proof of Theorem 9. Lemma 4a keeps its statement and Lean proof; its prose proof said that $X \mapsto M^{-T}X$ maps $M^\perp$ onto $I_2^\perp$, whereas the map with this property is $X \mapsto M^{T}X$ (this was noted in [14, §10]); the proof now says so.

**Citation corrections.** Version 1 cited [4, Theorem 4.16] for the criterion $R \le a'' + 2$ and [4, Theorem 4.17] for $a \times 3 \times 3$ additivity over $\mathbb{R}$ and $\mathbb{C}$; in arXiv version 2 of [4] these are Theorems 4.17 and 4.18. It wrote Theorem 1.0.3(1) of [15] for the item numbered (i) in arXiv version 1, and gave a theorem number in the journal version of [15], which we have not read; that number is dropped. Rupniewski proves [15, Theorem 1.0.3(i)] as Corollary 6.3.9 through Proposition 6.3.8 and Corollary 6.3.7, whose items (ii) and (iv) are deduced there from Corollary 6.3.5. We have not checked whether the situation of Corollary 6.3.7 avoids the failure shown in [14]. Our proof of Theorem 3 does not use these results.

**Search.** A dated search on 24 December 2026 (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub, including requests for the works citing [4], [12] and [15]; the queries describe the objects in words as well as by name) found no statement of Theorems 7 or 9 or Corollary 11 by others, and no other work that repairs step 3 of version 1. It found the sources of Table 2. OpenAlex answered through the tool's Crossref fallback on that date, so its lists of citing works are keyword matches; we searched the works citing [4], [12] and [15] by hand only through TheoremSearch and arXiv. The search log is in the archive. This is not a claim of priority.

| Source | Field | Statement | Proof uses a digestion rank formula |
|---|---|---|---|
| [4, Thm. 4.17] (arXiv v2) | every field | additive if one summand is concise with $R \le a'' + 2$ | yes: Cor. 4.16(i), Lemma 4.15 |
| [4, Thm. 4.18] (arXiv v2) | $\mathbb{R}$, $\mathbb{C}$ | additive if one summand is $a \times 3 \times 3$ | yes: through Thm. 4.17 |
| [15, Thm. 1.0.3(i)] (arXiv v1) | every field | additive if one summand is $(1,2)$-hook shaped | yes: Cor. 6.3.9 from Cor. 6.3.7 and 6.3.5 |
| [12, Thm. 3.1, Cor. 3.4, (3.12)] | $\mathbb{R}$, $\mathbb{C}$ | $\Delta \le c_{re}(e)$; additive if $e \le 4$, a rank $\le 8$, ranks sum $\le 17$, or $\min d \le 3$ | yes: §4.2 uses Cor. 6.3.5 of [15] |
| [14, Thm. 3] (our later record) | every field | $\Delta \le \max\{0, e - 1 - \lceil\sqrt{e+1}\rceil\}$; the same four additivity criteria | no |
| This paper, Thm. 3 | every field | additive if one summand is $(1,2)$-hook shaped | no |
| This paper, Thm. 7 | every field | additive if one summand is $a \times 3 \times 3$, or has rank $\le 6$ | no (v2) |
| This paper, Thm. 9 | every field | $\Delta \le c_{re}(e)$; additive if $e \le 4$, $\min d \le 3$, a rank $\le 8$, or ranks sum $\le 17$ | no (v2); v1 used [15, Cor. 6.3.5] |
| This paper, Thm. 10, Cor. 11 | $\mathbb{F}_2$ | $R(\mathbb{F}_2[x]/(x^4)) = 8$; ranks $16, 15, 14$ of three products | no |

Table: Additivity statements for small tensors and whether their proofs use a rank formula for repletion and digestion, in the versions read (arXiv versions of [4] and [15]; version 1 of [12]). "Yes" says only that the proof uses such a formula; [14] does not decide whether these statements hold, and neither do we. Here $e$ is the smaller rank excess, $d$ the maximum mode rank and $\Delta$ the rank saved by the direct sum.

**Earlier work not cited in version 1.** The search for this version found three earlier sources that contain statements of this paper, listed in Table 2: the three orbits of rank $6$ of Computational result 8a [3, §5]; the case $a = 3$ of Theorem 6 [10, Theorem 1]; and the value $8$ of Theorem 10, which can be read from a public orbit catalogue [9]. The first referee pass found two more: Proposition 2 is implied by the maximal ranks of $m \times n \times 2$ tensors of Song, Zheng and Huang [17], and Theorem 12(1) and the kernel of Proposition 14 are forms of the correspondence of Amy and Mosca [1] (see also [7]). Theorems 7, 9 and 10 keep their proofs, and these sources do not contain Theorems 7 or 9 or Corollary 11. Strassen's additivity also fails over $\mathbb{F}_2$ for some very large tensors: a public repository [16] gives two tensors over $\mathbb{F}_2$, each of rank $2{,}960{,}893$ by its account, whose direct sum has rank at most $5{,}921{,}784$, with Lean proofs; we have not checked it. Its ranks are far outside the range of Theorems 7 and 9.

| Statement here | Earlier source | What the earlier source contains |
|---|---|---|
| Computational result 8a (orbit count) | Bremner and Hu [3, §5], arXiv 2012 | over $\mathbb{F}_2$: $55$ nonzero orbits of $3 \times 3 \times 3$ tensors under $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$, maximal rank $6$, three orbits of rank $6$ |
| Theorem 6, case $a = 3$ | Lavrauw, Pavan and Zanella [10, Theorem 1], 2013 | over every field: every $3 \times 3 \times 3$ tensor has rank at most $6$ |
| Theorem 6 over $\mathbb{F}_2$ | Yang [24, Table 3], arXiv 2026 | over $\mathbb{F}_2$: maximal ranks $3, 5, 6, 6, 7, 8, 8, 8, 9$ of $a \times 3 \times 3$ tensors, $a = 1, \dots, 9$ |
| Theorem 10 | Khoruzhii, Gelß and Pokutta [9], Zenodo, October 2026 | CP ranks, stated there to be minimal, of all orbits of $4 \times 4 \times 4$ tensors over $\mathbb{F}_2$; the orbit with the profile of $T_4(\mathbb{F}_2)$ has rank $8$ (read by us) |
| Proposition 2 | Song, Zheng and Huang [17], 2022 (abstract read) | over every field: maximal rank of $m \times n \times 2$ tensors, at most $m + n - 1$ |
| Theorem 12(1), kernel in Proposition 14 | Amy and Mosca [1, Theorems 4.2, 5.2], arXiv 2016; Heyfron and Campbell [7] | the relations among $T$-gate parities form $\mathrm{RM}(n-4,n)^*$ ($\mathrm{RM}(n-k-1,n)^*$ for rotations by $2\pi/2^k$); $T$-count as symmetric rank of a signature tensor |

Table: Earlier sources that contain statements of this paper and were not cited in version 1. Theorems 7 and 9 and Corollary 11 are not among them.


# Scope and Limits

To separate what is machine-checked from what rests on paper proofs or finite computations:

- **Lean 4.36.0 formalization (`lean/AllFieldAdditivity.lean`, zero Mathlib dependencies, zero `sorry`/`admit`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):** proves Lemmas 1a--1c (constrained, two-mode, and hook retraction bounds over any field), Lemma 2a (Karatsuba $3$-term pencil identity over any field), Lemmas 4a--4b ($2 \times 2$ and diagonal $3 \times 3$ hyperplane rank-$1$ spanning over any field), Lemmas 5a--5d ($3 \times 3 \times 3$ and $4 \times 3 \times 3$ border-clearing and hyperplane alignment identities over any field), Lemma 7a ($a \times 3 \times 3$ matroid-union partition inequality), Lemmas 9a--9d ($c_{re}$ arithmetic bound, $e_r \le 4$, $R \le 8$, and $R_1 + R_2 \le 17$ reductions), Lemmas 10a--10c and Theorem 10 (complete formal proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$, including the all-field upper bound, unit lower-triangular matrix rank bound, and nonexistence of a $7$-functional system over $\mathbb{F}_2$), Lemmas 12a--12d ($\det_3$ exact rank $7$ over $\mathbb{F}_2^3$, $7$-cube witness for $\det_3 \oplus e_4^{\otimes 3}$, $13$-cube witness for $\det_3 \oplus \det_3$), and Lemmas 14a--14b (formal cubic polynomial witnesses at $n = 3, 4$).
- **Exact Python verification (`verify/verify.py` and `verify/stress.py`, Python 3 standard library only, exact integer/finite-field arithmetic, refuses `-O`):** proves Computational results 8a, 8b, and 13, independently verifies the exact lower bound $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ over all $\binom{15+7-1}{7} = 116{,}280$ multisets of $7$ nonzero functionals, verifies the exact formal cubic polynomial lower bound $5$ at $n = 4$ (Proposition 14), and checks finite-field instantiations and $14$ corrupted-witness mutation tests.
- **Paper proofs only (not yet formalized end-to-end in Lean 4):** Proposition 2 (induction on $a + b$ using Frobenius normal form), Theorem 3 (combining BPR Lemma 3.16, the matroid partition theorem [6, Theorem 1c], Lemma 1c, and Proposition 2), Theorem 6 (case analysis on $a \in \{1,\dots,9\}$ assembling Lemmas 4a--5d), Theorem 7 (combining the matroid partition theorem [6, Theorem 1c], Lemma 1b, Lemma 7a, Proposition 2, Theorem 6, Theorem 3 and, for one case of Part (2), [14, Theorem 3]), Theorem 9 (from [14, Theorem 3], Theorem 7(1) and Lemmas 9a--9d), Corollary 11, and the general-$n$ Reed--Muller identification in Theorem 12 and Proposition 14.
- **Results of our later record used here:** Theorem 9 and the case $\max(a,b,c) \ge 4$ of Theorem 7(2) rest on [14, Theorem 3], a preprint (version 2 of that record) that has not been peer reviewed and was checked by AI referees only; we have reread its proof for this version (Section 3.2).
- **Prior work credited (not claimed as new):** (i) all-field $(1,2)$-hook additivity is stated by Rupniewski (`arXiv:2209.11040v1`, Theorem 1.0.3(i), proved there as Corollary 6.3.9; see Section 0 for its use of Corollary 6.3.5); (ii) $R_{s,\mathbb{F}_2}(\det_3) = 7$ is in Stavrou (`arXiv:1302.5005v2`, Table 5); for the bounds $6m + 1$ on $R_{s,\mathbb{F}_2}(\det_3^{\oplus m})$ (including $13 < 7 + 7$ for $m = 2$) see Campbell and Howard [5, Corollary 1] (upper bound) and Mazumder (`arXiv:2610.01024v3`, lower bound); (iii) the identification of the cube-relation kernel with $\mathrm{RM}(n-4,n)^*$ in Theorem 12(1), and of $\mathrm{RM}(n-3,n)^*$ in Proposition 14, is a form of the correspondence of Amy and Mosca [1, Theorems 4.2 and 5.2] (see the remark after Theorem 12); (iv) the excess-gap framework and control function $c_{re}$ over $\mathbb{R}$ and $\mathbb{C}$ are due to Li (`arXiv:2611.04502v1`); (v) the deletion-free bound used for Theorem 9 is [14, Theorem 3].
- **What remains open:** Whether Strassen rank additivity holds over $\mathbb{F}_2$ for $R_{\mathbb{F}_2}(T) = 9$ (e.g., $e_r = 5$) or for $4 \times 4 \times 4$ tensors, and whether the maximal-rank bound $R_{\mathbb{K}}(T) \le d(d+1)/2$ holds over $\mathbb{F}_2$ for $d \ge 4$. (Our proof of Theorem 9 deliberately avoids needing $R_{\mathbb{K}}(T) \le d(d+1)/2$ for $d \ge 4$, so Corollary 3.3 and Theorem 3.5 of Li `2611.04502v1` for $d \ge 4$ or $k \ge 9$ are not lifted here.)


# Definitions and Notation

Let $\mathbb{K}$ be an arbitrary field (finite or infinite, of arbitrary characteristic). A third-order tensor $T \in \mathbb{K}^{a \times b \times c} \cong A \otimes B \otimes C$ has **tensor rank** $R_{\mathbb{K}}(T)$ equal to the minimum integer $r \ge 0$ such that
$$T = \sum_{l=1}^{r} u_l \otimes v_l \otimes w_l, \qquad u_l \in A,\; v_l \in B,\; w_l \in C.$$
Equivalently, viewing $T$ via its slice space $W = T(A^*) \subseteq B \otimes C \cong \mathbb{K}^{b \times c}$, $R_{\mathbb{K}}(T)$ is the minimum number of rank-$1$ matrices in $\mathbb{K}^{b \times c}$ whose linear span contains $W$ (see Buczyński--Postinghel--Rupniewski `1902.06582v2`, Lemma 2.9).

A tensor $T \in A \otimes B \otimes C$ is **concise** (or of **multilinear rank** $(a, b, c)$) if the three flattening maps $A^* \to B \otimes C$, $B^* \to A \otimes C$, $C^* \to A \otimes B$ are injective. For any tensor $T$ of multilinear rank $(a, b, c)$, we set:

- the **maximum mode rank** $d(T) := \max\{a, b, c\}$,
- the **rank excess** $e_r(T) := R_{\mathbb{K}}(T) - d(T) \ge 0$,
- the **direct sum** $T_1 \oplus T_2 \in (A_1 \oplus A_2) \otimes (B_1 \oplus B_2) \otimes (C_1 \oplus C_2)$, and
- the **Strassen direct-sum rank gap** $\Delta_{r,\mathbb{K}}(T_1, T_2) := R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) - R_{\mathbb{K}}(T_1 \oplus T_2) \ge 0$.

For a finite-dimensional associative unital $\mathbb{K}$-algebra $\mathcal{A}$, we write $R_{\mathbb{K}}(\mathcal{A})$ for the tensor rank of its multiplication bilinear map $\mathcal{A} \times \mathcal{A} \to \mathcal{A}$ (the bilinear complexity of $\mathcal{A}$). Direct products of algebras correspond to direct sums of multiplication tensors: $M_{\mathcal{A} \times \mathcal{B}} = M_{\mathcal{A}} \oplus M_{\mathcal{B}}$. In particular, $T_4(\mathbb{K})$ denotes the $4 \times 4 \times 4$ multiplication tensor of $\mathbb{K}[x]/(x^4)$ in the monomial basis $\{1, x, x^2, x^3\}$, with entries $T_4(i, j, k) = 1$ if $i + j = k$ and $0$ otherwise ($0 \le i, j, k \le 3$).

A subspace $W \subseteq B \otimes C$ is **$(e, f)$-hook shaped** if $W \subseteq B' \otimes C + B \otimes C'$ for subspaces $B' \subseteq B$, $C' \subseteq C$ with $\dim B' \le e$ and $\dim C' \le f$ (`1902.06582v2`, Definition 3.9).

In Section 5, we distinguish two binary Waring models over $\mathbb{F}_2$:

1. **Totally symmetric $3$-tensors $\mathrm{TS}^3(\mathbb{F}_2^n)$ and their cube-spanned subspace $\mathcal{C}_3(\mathbb{F}_2^n)$:** $\mathrm{TS}^3(\mathbb{F}_2^n)$ denotes the subspace of $(\mathbb{F}_2^n)^{\otimes 3}$ invariant under all $S_3$-permutations of the three modes (dimension $\binom{n+2}{3}$). Because $v_i^2 v_j = v_i v_j = v_i v_j^2$ in $\mathbb{F}_2$, the $2^n - 1$ symmetric cubes $v^{\otimes 3}$ ($v \in \mathbb{F}_2^n \setminus \{0\}$) span the subspace $\mathcal{C}_3(\mathbb{F}_2^n) := \operatorname{span}\{v^{\otimes 3} : v \in \mathbb{F}_2^n \setminus \{0\}\} \subseteq \mathrm{TS}^3(\mathbb{F}_2^n)$ of dimension $\binom{n}{1} + \binom{n}{2} + \binom{n}{3}$ (strictly smaller than $\binom{n+2}{3}$ for every $n \ge 2$). For $T \in \mathcal{C}_3(\mathbb{F}_2^n)$, the **binary symmetric (Waring) rank** $R_{s,\mathbb{F}_2}(T)$ is the minimum integer $r \ge 0$ such that $T = \sum_{l=1}^r v_l^{\otimes 3}$ with $v_l \in \mathbb{F}_2^n$. Note that $\det_3 \in \mathcal{C}_3(\mathbb{F}_2^3) \subset \mathrm{TS}^3(\mathbb{F}_2^3)$ is defined by $(\det_3)_{i,j,k} = 1$ if $\{i, j, k\} = \{0, 1, 2\}$ and $0$ otherwise (symmetric because $+1 = -1$ in $\mathbb{F}_2$).
2. **Formal homogeneous cubic polynomials $\mathbb{F}_2[x_1, \dots, x_n]_3$:** degree-$3$ polynomials in the polynomial ring $\mathbb{F}_2[x_1, \dots, x_n]$, where $(v \cdot x)^3 = \sum_i v_i x_i^3 + \sum_{i < j} v_i v_j (x_i^2 x_j + x_i x_j^2)$ has zero coefficient on all square-free monomials $x_i x_j x_k$ ($6 \equiv 0 \pmod 2$). Its cube-spanned subspace is $P_3(\mathbb{F}_2^n) := \operatorname{span}\{(v \cdot x)^3 : v \in \mathbb{F}_2^n \setminus \{0\}\}$, with polynomial Waring rank $R_{\mathrm{poly},\mathbb{F}_2}(f)$.


# 1. Two-Mode Retraction, Universal Pencil Bound, and All-Field $(1,2)$-Hook Additivity

## 1.1 Retraction identities over arbitrary fields

Let $A = A_1 \oplus A_2$, $B = B_1 \oplus B_2$, $C = C_1 \oplus C_2$ over an arbitrary field $\mathbb{K}$. Given linear maps $\phi_A : A_1 \to A_2$ and $\phi_B : B_1 \to B_2$, define the linear retractions $\pi_A : A \to A_2$ by $\pi_A(x_1, x_2) = x_2 + \phi_A(x_1)$, $\pi_B : B \to B_2$ by $\pi_B(y_1, y_2) = y_2 + \phi_B(y_1)$, and the projection $\pi_C : C \to C_2$ by $\pi_C(z_1, z_2) = z_2$.

**Lemma 1a.** (`AllFieldAdditivity.constrained_retraction_bound`) *Let $P \in (A_1 \oplus A_2) \otimes (B_1 \oplus B_2) \otimes (C_1 \oplus C_2)$ have a rank-$r$ decomposition $P = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$ over a field $\mathbb{K}$, and let $S \in A_2 \otimes B_2 \otimes C_2$. Suppose $P|_{A_2 \otimes B_2 \otimes C_2} = S$, $P|_{A_1 \otimes B_2 \otimes C_2} = 0$, $P|_{A_2 \otimes B_1 \otimes C_2} = 0$, and $(\mathrm{id}_{A_1} \otimes \phi_B \otimes \mathrm{id}_{C_2})(P|_{A_1 \otimes B_1 \otimes C_2}) = 0$. If $\mathrm{killA}, \mathrm{killB} \subseteq \{1, \dots, r\}$ satisfy $\pi_A(u_l) = 0$ for all $l \in \mathrm{killA}$ and $\pi_B(v_l) = 0$ for all $l \in \mathrm{killB}$, then $S$ admits a decomposition of rank $|\{l : l \notin \mathrm{killA} \cup \mathrm{killB}\}|$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.constrained_retraction_bound`). Applying $\pi_A \otimes \pi_B \otimes \pi_C$ to $P$ annihilates every block except $A_2 \otimes B_2 \otimes C_2$ (which maps identically to $S$), while every summand $l \in \mathrm{killA} \cup \mathrm{killB}$ vanishes identically. $\square$

**Lemma 1b.** (`AllFieldAdditivity.two_mode_retraction_bound`) *Specializing Lemma 1a to $P = T \oplus S$ with arbitrary $\phi_A : A_1 \to A_2$ and $\phi_B : B_1 \to B_2$ yields $R_{\mathbb{K}}(S) \le r - |\mathrm{killA} \cup \mathrm{killB}|$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.two_mode_retraction_bound`). For $P = T \oplus S$, the block $P|_{A_1 \otimes B_1 \otimes C_2}$ vanishes identically. $\square$

**Lemma 1c.** (`AllFieldAdditivity.hook_retraction_bound`) *Specializing Lemma 1a to $P = (T \oplus S) + Q$ where $Q \in A_1 \otimes \langle e_0 \rangle \otimes C_2$ ($e_0 \in B_1 \setminus \{0\}$) and $\phi_B(e_0) = 0$ yields $R_{\mathbb{K}}(S) \le r - |\mathrm{killA} \cup \mathrm{killB}|$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.hook_retraction_bound`). Since $Q$ is supported on $j_1 = 0$ and $\phi_B(e_0) = 0$, the cross-contraction $(\mathrm{id}_{A_1} \otimes \phi_B \otimes \mathrm{id}_{C_2})(Q)$ vanishes identically. $\square$

## 1.2 Universal pencil rank bound over every field

**Lemma 2a.** (`AllFieldAdditivity.karatsuba_pencil_3term`) *Over every field $\mathbb{K}$, for every $n \ge 2$ and every vector $u \in \mathbb{K}^n$, the $n \times 2 \times 2$ tensor with slices $e_0 e_0^T + e_1 e_1^T$ and $e_1 e_0^T + u e_1^T$ satisfies the $3$-term identity*
$$\begin{aligned}
&(e_0 - e_1) \otimes c_0 \otimes a_0 + (u - e_1) \otimes c_1 \otimes a_1 + e_1 \otimes (c_0 + c_1) \otimes (a_0 + a_1) \\
&\qquad = (e_0 \otimes c_0 + e_1 \otimes c_1) \otimes a_0 + (e_1 \otimes c_0 + u \otimes c_1) \otimes a_1.
\end{aligned}$$

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.karatsuba_pencil_3term`). $\square$

**Proposition 2.** *Over every field $\mathbb{K}$ (all characteristics, finite or infinite), for all integers $a, b \ge 1$, every $a \times b \times 2$ tensor $T = (A, B)$ satisfies*
$$R_{\mathbb{K}}(T) \le a + b - 1.$$

*Proof.* We proceed by induction on $a + b \ge 2$.

- **Base cases ($a = 1$ or $b = 1$).** If $a = b = 1$, then $T = (A_{00}, B_{00})$ has rank at most $1 = a + b - 1$. If $a = 1$ and $b \ge 2$, the two slices are row vectors $u^T, v^T \in \mathbb{K}^{1 \times b}$, giving $T = e_0 \otimes u \otimes a_0 + e_0 \otimes v \otimes a_1$, of rank at most $2 \le b = a + b - 1$. The case $b = 1, a \ge 2$ is symmetric.
- **Inductive step ($a \ge 2, b \ge 2$).** If $A = 0$, then $R_{\mathbb{K}}(0, B) = \operatorname{rank}(B) \le \min(a, b) \le a + b - 1$; symmetrically if $B = 0$. Otherwise let $r = \operatorname{rank}(A) \ge 1$. Changing bases in $\mathbb{K}^a$ and $\mathbb{K}^b$ puts
$$A = \begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} B_{11} & B_{12} \\ B_{21} & B_{22} \end{pmatrix}.$$
  1. *Case 1 ($B_{22} \ne 0$).* Permuting and rescaling the last $a - r \ge 1$ rows and last $b - r \ge 1$ columns (leaving $A$ unchanged), arrange $B_{r, r} = 1$ (0-indexed). Let $z = B e_r \in \mathbb{K}^a$ and $w^T = e_r^T B \in \mathbb{K}^{1 \times b}$. Since $z_r = w_r = 1$, the single rank-$1$ matrix $R = z w^T$ matches both row $r$ and column $r$ of $B$. Thus $A$ and $B - R$ both vanish on row $r$ and column $r$, reducing $(A, B - R)$ to an $(a-1) \times (b-1) \times 2$ tensor with $a - 1 \ge 1, b - 1 \ge 1$. By induction, $R_{\mathbb{K}}(A, B) \le 1 + ((a-1) + (b-1) - 1) = a + b - 2 < a + b - 1$.
  2. *Case 2 ($B_{22} = 0$ and $B_{21} \ne 0$, or symmetrically $B_{12} \ne 0$).* Suppose $B_{21} \ne 0$ (if $B_{12} \ne 0$, transpose). Choose a nonzero row of $B_{21}$, say row $r$ of $B$, equal to $(w^T, 0)$ with $w \in \mathbb{K}^r \setminus \{0\}$. Choose $P \in \mathrm{GL}_r(\mathbb{K})$ with $w^T P = e_0^T$ and apply $\operatorname{diag}(P^{-1}, I_{a-r})$ on the left and $\operatorname{diag}(P, I_{b-r})$ on the right. This fixes $A = \operatorname{diag}(I_r, 0)$ and sets row $r$ of $B$ to $e_0^T$. Subtracting the two rank-$1$ terms $e_0 e_0^T \otimes a_0$ from $A \otimes a_0$ and $(B e_0) e_0^T \otimes a_1$ from $B \otimes a_1$ zeroes both column $0$ and row $r$ in both slices (since $B_{r,0} = 1$ and all other entries of row $r$ of $B$ vanish, while row $r$ of $A$ is already $0$). This leaves an $(a-1) \times (b-1) \times 2$ tensor, giving $R_{\mathbb{K}}(A, B) \le 2 + ((a-1) + (b-1) - 1) = a + b - 1$ by induction.
  3. *Case 3 ($B_{22} = 0, B_{21} = 0, B_{12} = 0$).* Both slices lie in the top-left $r \times r$ block $(I_r, B_{11})$ with $1 \le r \le \min(a, b)$. Over any field $\mathbb{K}$, the Frobenius (rational) canonical form gives $B_{11} \sim \bigoplus_{i=1}^t C(p_i)$ with $t \ge 1$ companion matrices of sizes $m_i \ge 1$, $\sum_{i=1}^t m_i = r$, so $(I_r, B_{11}) \sim \bigoplus_{i=1}^t (I_{m_i}, C(p_i))$. On a single companion block $(I_m, C(p))$: if $m = 1$, its rank is $1 = 2m - 1$; if $m \ge 2$, partition the $m$ columns into $\lfloor m/2 \rfloor$ consecutive column pairs plus at most one leftover column. Each pair $(2k, 2k+1)$ has columns $(e_{2k}, e_{2k+1})$ in $I_m$ and $(e_{2k+1}, u_k)$ in $C(p)$ (with $u_k = e_{2k+2}$ if $2k+1 < m-1$, or the last column of $C(p)$ if $2k+1 = m-1$), which has rank at most $3$ by Lemma 2a. Any leftover column has rank at most $2$. Hence
  $$R_{\mathbb{K}}(I_m, C(p)) \le 3 \lfloor m/2 \rfloor + 2 (m \bmod 2) = \left\lfloor \frac{3m + 1}{2} \right\rfloor \le 2m - 1 \qquad (m \ge 2).$$
  Summing over all $t \ge 1$ blocks gives $R_{\mathbb{K}}(I_r, B_{11}) \le \sum_{i=1}^t (2m_i - 1) = 2r - t \le 2r - 1 \le a + b - 1$. $\square$

*Known result (added in version 2).* Song, Zheng and Huang [17] determine the maximal rank of $m \times n \times 2$ tensors over every field; we have read their abstract, which says that the maximal rank is the same over every field other than $\mathbb{F}_2$ (the journal text was not accessible to us). For finite fields and $m \ge n \ge 2$ their values, as stated in [23, Theorem 6], are $n + \lceil m/2 \rceil$ ($\mathbb{F}_2$, $n \le m \le 2n - 2$), $2n - 1$ ($\mathbb{F}_2$, $m = 2n - 1$), $n + \lfloor m/2 \rfloor$ (other finite fields, $n \le m \le 2n - 1$) and $2n$ ($m \ge 2n$); each is at most $m + n - 1$. So Proposition 2 is implied by [17] over finite fields and, by its abstract, over every field. What this paper adds is the short proof above, whose one identity (Lemma 2a) is checked in Lean; Theorems 3, 6 and 7 use only the bound $a + b - 1$.

## 1.3 Independent Matroid-Union proof of all-field $(1,2)$-hook additivity

**Theorem 3.** *(Stated over every field by Rupniewski, `arXiv:2209.11040v1`, Theorem 1.0.3(i); the proof below is independent, uses matroid union, and uses no repletion or digestion.)* *Let $\mathbb{K}$ be any field. If $T \in A_1 \otimes B_1 \otimes C_1$ has $(1,2)$-hook shaped slice space $T(A_1^*) \subseteq \langle e_0 \rangle \otimes C_1 + B_1 \otimes C'$ (with $e_0 \in B_1 \setminus \{0\}$ and $\dim C' \le 2$), then for every tensor $S \in A_2 \otimes B_2 \otimes C_2$ over $\mathbb{K}$,*
$$R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S).$$

*Proof.* By the field-free rank-$1$ slice substitution of Buczyński--Postinghel--Rupniewski (`1902.06582v2`, Lemma 3.16), there exist an integer $k \ge 0$ and a tensor $P = (T' \oplus S) + Q$ such that $R_{\mathbb{K}}(P) \le R_{\mathbb{K}}(T \oplus S) - k$, $R_{\mathbb{K}}(T') \ge R_{\mathbb{K}}(T) - k$, $T' \in A_1 \otimes B_1 \otimes C'$ ($\dim C' \le 2$), and $Q \in A_1 \otimes \langle e_0 \rangle \otimes C_2$. It suffices to prove $R_{\mathbb{K}}(P) \ge R_{\mathbb{K}}(T') + R_{\mathbb{K}}(S)$.

Let $P = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$ be a minimal decomposition ($r = R_{\mathbb{K}}(P)$), with projections $u_l = (u_l^{(1)}, u_l^{(2)}) \in A_1 \oplus A_2$ and $v_l = (v_l^{(1)}, v_l^{(2)}) \in B_1 \oplus B_2$. Define two linear matroids on the ground set $E = \{1, \dots, r\}$:

- $M_A$: linear independence of $\{u_l^{(1)}\}_{l \in E}$ in $A_1$;
- $\overline{M}_B$: linear independence of the cosets $\{v_l^{(1)} + \langle e_0 \rangle\}_{l \in E}$ in the quotient $B_1 / \langle e_0 \rangle$.

Edmonds and Fulkerson [6, Theorem 1c] prove that a finite set $E$ can be partitioned into sets $I_1, \dots, I_k$ with $I_i$ independent in a matroid $M_i$ on $E$ if and only if $|A| \le \sum_i \operatorname{rk}_{M_i}(A)$ for every $A \subseteq E$. Apply this to $M_A$, $\overline{M}_B$ and the uniform matroid on $E$ of rank $t$, whose rank function is $\min(t, |A|)$ (a truncation of the free matroid; [6, Lemma 1]). Disjoint $I_A \in \mathcal{I}(M_A)$ and $I_B \in \mathcal{I}(\overline{M}_B)$ with $|I_A| + |I_B| \ge |E| - t$ exist exactly when such a partition exists, that is, when $|A| - \operatorname{rk}_{M_A}(A) - \operatorname{rk}_{\overline{M}_B}(A) \le t$ for every $A \subseteq E$ (for $|A| \le t$ this holds anyway). Taking the least such $t$ and writing $X = E \setminus A$, there exist disjoint sets $I_A \in \mathcal{I}(M_A)$ and $I_B \in \mathcal{I}(\overline{M}_B)$ with $|I_A| + |I_B| \ge \min_{X} \big( |X| + \operatorname{rk}_{M_A}(E \setminus X) + \operatorname{rk}_{\overline{M}_B}(E \setminus X) \big)$. Conversely, for any disjoint independent $I_A, I_B$ and any $X \subseteq E$, $|I_A| + |I_B| \le |X| + |I_A \setminus X| + |I_B \setminus X| \le |X| + \operatorname{rk}_{M_A}(E \setminus X) + \operatorname{rk}_{\overline{M}_B}(E \setminus X)$, since $I_A \setminus X$ and $I_B \setminus X$ are independent subsets of $E \setminus X$. Hence these $I_A, I_B$ attain
$$|I_A| + |I_B| = \min_{X \subseteq E} \Big( |X| + \operatorname{rk}_{M_A}(E \setminus X) + \operatorname{rk}_{\overline{M}_B}(E \setminus X) \Big).$$
Let $X \subseteq E$ realize this minimum, and set $Y = E \setminus X$, $x = |X|$, $\alpha = \operatorname{rk}_{M_A}(Y)$, and $\overline{\beta} = \operatorname{rk}_{\overline{M}_B}(Y)$. Fix a linear map $\pi_{C'} : C_1 \oplus C_2 \to C'$ that is the identity on $C'$ and vanishes on $C_2$ (a projection of $C_1$ onto $C'$ along a complement, extended by zero on $C_2$), and put $w_l^{(1)} := \pi_{C'}(w_l)$. Applying the projections onto $A_1$ and $B_1$ together with $\pi_{C'}$ annihilates both $S$ and $Q$ (since $Q$ lies in $C_2$) and fixes $T' \in A_1 \otimes B_1 \otimes C'$, yielding
$$T' = T'_X + T'_Y, \qquad T'_X = \sum_{l \in X} u_l^{(1)} \otimes v_l^{(1)} \otimes w_l^{(1)},\quad T'_Y = \sum_{l \in Y} u_l^{(1)} \otimes v_l^{(1)} \otimes w_l^{(1)}.$$
Since $T'_X$ is a sum of $x$ rank-$1$ tensors, $R_{\mathbb{K}}(T'_X) \le x$, while $T'_Y \in U_Y \otimes V_Y \otimes C'$ with $\dim U_Y = \alpha$, $\dim V_Y \le \overline{\beta} + 1$ (lifting a basis of the quotient image by adding at most $e_0$), and $\dim C' \le 2$. If $\alpha = 0$ or $\dim V_Y = 0$, then $T'_Y = 0$ and $R_{\mathbb{K}}(T'_Y) = 0 \le \alpha + \overline{\beta}$. Otherwise $\alpha \ge 1$ and $\dim V_Y \ge 1$, so Proposition 2 gives
$$R_{\mathbb{K}}(T'_Y) \le \alpha + \dim V_Y - 1 \le \alpha + (\overline{\beta} + 1) - 1 = \alpha + \overline{\beta}.$$
Hence $|I_A| + |I_B| = x + \alpha + \overline{\beta} \ge x + R_{\mathbb{K}}(T'_Y) \ge R_{\mathbb{K}}(T')$.

Because $\{u_l^{(1)} : l \in I_A\}$ is linearly independent in $A_1$, there exists a linear map $\phi_A : A_1 \to A_2$ with $\phi_A(u_l^{(1)}) = -u_l^{(2)}$ for all $l \in I_A$. Because $\{v_l^{(1)} + \langle e_0 \rangle : l \in I_B\}$ is linearly independent in $B_1 / \langle e_0 \rangle$, there exists a linear map $\overline{\phi}_B : B_1 / \langle e_0 \rangle \to B_2$ mapping $v_l^{(1)} + \langle e_0 \rangle \mapsto -v_l^{(2)}$ for all $l \in I_B$; pulling back to $B_1$ yields $\phi_B : B_1 \to B_2$ with $\phi_B(e_0) = 0$ and $\phi_B(v_l^{(1)}) = -v_l^{(2)}$ for all $l \in I_B$. Applying Lemma 1c gives
$$R_{\mathbb{K}}(S) \le r - (|I_A| + |I_B|) \le r - R_{\mathbb{K}}(T'),$$
so $R_{\mathbb{K}}(T \oplus S) \ge R_{\mathbb{K}}(P) + k \ge R_{\mathbb{K}}(T') + R_{\mathbb{K}}(S) + k \ge R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S)$. The reverse inequality is subadditivity of tensor rank. $\square$


# 2. All-Field $a \times 3 \times 3$ Maximal Rank and Additivity, Including the Case of BPR Remark 1.3

Over $\mathbb{R}$ and $\mathbb{C}$, every $a \times 3 \times 3$ tensor has rank at most $a + 2$ (Sumi--Miyazaki--Sakata 2010), which Buczyński--Postinghel--Rupniewski (`1902.06582v2`, Theorem 4.18) combined with their $R \le a + 2$ criterion, stated over every field (Theorem 4.17, whose proof uses their Lemma 4.15; see Section 0), to obtain $a \times 3 \times 3$ additivity over $\mathbb{R}$ and $\mathbb{C}$. Over $\mathbb{F}_2$, however, two obstructions appear simultaneously:

1. $R_{\mathbb{F}_2}(M_{\mathbb{F}_8/\mathbb{F}_2}) = 6 = a + 3$ at $a = 3$ (Lempel--Seroussi--Winograd 1983), so $R \le a + 2$ fails;
2. codimension-$2$ subspaces of $\mathbb{F}_2^{3 \times 3}$ are not always spanned by rank-$1$ matrices (Computational result 8b below).

We bypass both obstructions by proving the **universal all-field bound $R_{\mathbb{K}}(T) \le a + 3$** using only hyperplane spanning (which holds over every field) and explicit border-clearing identities, and then showing that $R_{\mathbb{K}}(T) \le a + 3$ suffices directly inside the matroid union argument.

## 2.1 Hyperplane spanning and border-clearing lemmas over every field

Let $\langle M, X \rangle := \sum_{i,j} M_{ij} X_{ij}$ be the nondegenerate trace pairing on $\mathbb{K}^{d \times d}$, and $M^\perp := \{X \in \mathbb{K}^{d \times d} : \langle M, X \rangle = 0\}$.

**Lemma 4a.** (`AllFieldAdditivity.hyperplane_2x2_spanned_by_3_rank1`) *Over every field $\mathbb{K}$ and for every nonzero $M \in \mathbb{K}^{2 \times 2}$, the hyperplane $M^\perp \subset \mathbb{K}^{2 \times 2}$ is spanned by $3$ rank-$1$ matrices in $M^\perp$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.hyperplane_2x2_spanned_by_3_rank1`). If $\det M \ne 0$, then $\langle M, X \rangle = \operatorname{tr}(M^T X)$, so the isomorphism $X \mapsto M^{T} X$ maps $M^\perp$ onto $I_2^\perp = \{X : X_{00} + X_{11} = 0\}$, which is spanned by $E_{01}$, $E_{10}$, and $(e_0 + e_1)(e_0 - e_1)^T$ over every field $\mathbb{K}$ (including $\operatorname{char} \mathbb{K} = 2$). Its inverse $Y \mapsto M^{-T} Y$ preserves rank, so $M^\perp$ is spanned by the three rank-$1$ matrices $M^{-T}E_{01}$, $M^{-T}E_{10}$ and $M^{-T}(e_0 + e_1)(e_0 - e_1)^T$; these are the matrices used in the Lean proof. (Version 1 named the map $X \mapsto M^{-T}X$ here.) If $\operatorname{rank} M = 1$, $M = u v^T$, and $M^\perp$ is spanned by $3$ coordinate rank-$1$ matrices in an adapted basis. $\square$

**Lemma 4b.** (`AllFieldAdditivity.hyperplane_3x3_diag_spanned_by_8_rank1`) *Over every field $\mathbb{K}$ and for each $k \in \{1, 2, 3\}$, the hyperplane $D_k^\perp \subset \mathbb{K}^{3 \times 3}$ orthogonal to $D_k = \operatorname{diag}(1, \dots, 1, 0, \dots, 0)$ (with $k$ ones) is spanned by $8$ rank-$1$ matrices in $D_k^\perp$. Consequently, every hyperplane $M^\perp \subset \mathbb{K}^{3 \times 3}$ ($M \ne 0$) is spanned by $8$ rank-$1$ matrices.*

*Proof.* The statement for $D_1, D_2, D_3$ is machine-checked in Lean 4 (`AllFieldAdditivity.hyperplane_3x3_diag_spanned_by_8_rank1`): the six off-diagonal units $E_{ij}$ ($i \ne j$) always lie in $D_k^\perp$, and the remaining $2$-dimensional diagonal trace subspace is spanned by rank-$1$ matrices of the form $(e_i + e_j)(e_i - e_j)^T$ or $E_{ii}$. For arbitrary nonzero $M \in \mathbb{K}^{3 \times 3}$ of rank $k$, write $M = P D_k Q$ with $P, Q \in \mathrm{GL}_3(\mathbb{K})$; then $X \mapsto P^T X Q^T$ is a rank-preserving isomorphism mapping $M^\perp$ onto $D_k^\perp$. $\square$

**Lemma 5a.** (`AllFieldAdditivity.reduction_3x3x3_caseA`) *Over every field $\mathbb{K}$, for any $B, C \in \mathbb{K}^{3 \times 3}$, define the three rank-$1$ matrices $R_1 = (B_{02}, B_{12}, 1)^T (B_{20}, B_{21}, 1)$, $R_2 = (C_{02}, C_{12}, 1)^T (C_{20}, C_{21}, 1)$, and $R_3 = e_2 e_2^T$. Then $B - R_1 + (1 - B_{22}) R_3$ and $C - R_2 + (1 - C_{22}) R_3$ both vanish identically on row $2$ and column $2$ (0-indexed).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_3x3x3_caseA`). Notice that this single formula works simultaneously for all $B_{22}, C_{22} \in \mathbb{K}$ without case splits. $\square$

**Lemma 5b.** (`AllFieldAdditivity.reduction_3x3x3_caseB`) *Over every field $\mathbb{K}$, let $B, C \in \mathbb{K}^{3 \times 3}$ satisfy $B e_0 = e_1$ and $C e_0 = e_2$. Define the three rank-$1$ matrices $R_1 = e_0 e_0^T$, $R_2 = (e_0 + e_1)(1, B_{01}, B_{02})$, and $R_3 = (e_0 + e_2)(1, C_{01}, C_{02})$. Then $I_3 - R_1$, $B - R_2 + R_1$, and $C - R_3 + R_1$ all vanish identically on row $0$ and column $0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_3x3x3_caseB`). $\square$

**Lemma 5c.** (`AllFieldAdditivity.reduction_4x3x3_case2`) *Over every field $\mathbb{K}$, let $B, C, D \in \mathbb{K}^{3 \times 3}$ satisfy $B_{22} = 1$, $C_{22} = 0$, $D_{22} = 0$. Define the three rank-$1$ matrices $R_1 = (B_{02}, B_{12}, 1)^T (B_{20}, B_{21}, 1)$, $R_2 = (B_{02}+C_{02}, B_{12}+C_{12}, 1)^T (B_{20}+C_{20}, B_{21}+C_{21}, 1)$, and $R_3 = (B_{02}+D_{02}, B_{12}+D_{12}, 1)^T (B_{20}+D_{20}, B_{21}+D_{21}, 1)$. Then $B - R_1$, $C - (R_2 - R_1)$, and $D - (R_3 - R_1)$ all vanish identically on row $2$ and column $2$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_4x3x3_case2`). $\square$

**Lemma 5d.** (`AllFieldAdditivity.reduction_4x3x3_case1_hard`) *Over every field $\mathbb{K}$, given any nonzero $A_{11} \in \mathbb{K}^{2 \times 2}$ and arbitrary $B_{11}, C_{11}, D_{11} \in \mathbb{K}^{2 \times 2}$, there exist a nonzero $M \in \mathbb{K}^{2 \times 2}$ and scalars $p_1, p_2, q_1, q_2, r_1, r_2, s_1, s_2 \in \mathbb{K}$ such that all four $2 \times 2$ matrices*
$$A_{11},\quad B_{11} - \begin{pmatrix} p_1 + r_1 & p_2 \\ r_2 & 0 \end{pmatrix},\quad C_{11} - \begin{pmatrix} 0 & 0 \\ q_1 & q_2 \end{pmatrix},\quad D_{11} - \begin{pmatrix} 0 & s_1 \\ 0 & s_2 \end{pmatrix}$$
*lie in the hyperplane $M^\perp$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.reduction_4x3x3_case1_hard`). $\square$

## 2.2 All-field maximal rank of $a \times 3 \times 3$ tensors

**Theorem 6.** *Over every field $\mathbb{K}$ (all characteristics, finite or infinite), every $a \times 3 \times 3$ tensor $T$ satisfies $R_{\mathbb{K}}(T) \le a + 3$. More precisely, the maximal rank of an $a \times 3 \times 3$ tensor over $\mathbb{K}$ satisfies:*

| $a$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ |
|---|---|---|---|---|---|---|---|---|---|
| Upper bound on $R_{\mathbb{K}}$ | $3$ | $5$ | $6$ | $7$ | $8$ | $8$ | $8$ | $8$ | $9$ |

*Proof.* Let $W \subseteq \mathbb{K}^{3 \times 3}$ be the slice space of $T$, with $\dim W \le a$.

- **$a = 1$:** A single $3 \times 3$ matrix has rank at most $3 \le 1 + 3$.
- **$a = 2$:** By Proposition 2 applied to the $3 \times 3 \times 2$ pencil $W$, $R_{\mathbb{K}}(W) \le 3 + 3 - 1 = 5 = 2 + 3$.
- **$a = 3$:** Let $W = \operatorname{span}(A, B, C)$ with $\dim W = 3$ (if $\dim W \le 2$, the bound $5 < 6$ applies).
  - *Case A ($W$ contains a singular nonzero matrix $A$).* If $\operatorname{rank}(A) = 1$, subtracting $A$ leaves a $2$-dimensional subspace of rank at most $5$, giving $1 + 5 = 6$. If $\operatorname{rank}(A) = 2$, put $A = \operatorname{diag}(1, 1, 0)$ (zero row $2$ and column $2$). By Lemma 5a, the three rank-$1$ matrices $R_1, R_2, R_3$ clear row $2$ and column $2$ of $B$ and $C$ simultaneously while leaving $A$ untouched. The remaining three top-left $2 \times 2$ blocks span a subspace of dimension at most $3$ in $\mathbb{K}^{2 \times 2}$, hence lie inside a hyperplane $M^\perp \subset \mathbb{K}^{2 \times 2}$, which is spanned by $3$ rank-$1$ matrices by Lemma 4a. Thus $R_{\mathbb{K}}(W) \le 3 + 3 = 6$.
  - *Case B (Every nonzero matrix in $W$ is invertible).* Multiplying $W$ on the left by $A^{-1}$ sets $A = I_3$. The three first columns $e_0, B e_0, C e_0 \in \mathbb{K}^3$ are linearly independent (otherwise a nontrivial combination $\alpha I_3 + \beta B + \gamma C \in W \setminus \{0\}$ would annihilate $e_0$, contradicting invertibility). Conjugating $W \mapsto P^{-1} W P$ with $P = [e_0 \mid B e_0 \mid C e_0] \in \mathrm{GL}_3(\mathbb{K})$ fixes $I_3$ and sets $B e_0 = e_1$, $C e_0 = e_2$. By Lemma 5b, three rank-$1$ matrices clear row $0$ and column $0$ of $I_3, B, C$ simultaneously, and the remaining three $2 \times 2$ blocks lie in a hyperplane $M^\perp \subset \mathbb{K}^{2 \times 2}$, spanned by $3$ rank-$1$ matrices by Lemma 4a. Thus $R_{\mathbb{K}}(W) \le 3 + 3 = 6$.
- **$a = 4$:** Let $\dim W = 4$. The evaluation map $X \mapsto X e_0$ from $W$ to $\mathbb{K}^3$ has nontrivial kernel ($\dim W = 4 > 3$), so $W$ contains a nonzero singular matrix $A$. If $\operatorname{rank}(A) = 1$, subtracting $A$ leaves a $3$-dimensional space of rank at most $6$, giving $1 + 6 = 7$. Otherwise $\operatorname{rank}(A) = 2$; put $A = \operatorname{diag}(1, 1, 0)$ and extend to a basis $\{A, B, C, D\}$ of $W$.
  - *Case 2 (Some matrix in $W$ has nonzero $(2,2)$ entry).* After basis reduction among $B, C, D$, we have $B_{22} = 1$ and $C_{22} = D_{22} = 0$. By Lemma 5c, three rank-$1$ matrices clear row $2$ and column $2$ of $B, C, D$ (and $A$ already vanishes there); the remaining top-left $2 \times 2$ blocks are spanned by the $4$ standard matrix units $E_{ij}$ ($0 \le i, j \le 1$). Thus $R_{\mathbb{K}}(W) \le 3 + 4 = 7$.
  - *Case 1 ($X_{22} = 0$ for all $X \in W$).* Let $U_{\mathrm{col}} = \operatorname{span}\{(X_{02}, X_{12}) : X \in \operatorname{span}(B, C, D)\} \subseteq \mathbb{K}^2$ and $U_{\mathrm{row}} = \operatorname{span}\{(X_{20}, X_{21}) : X \in \operatorname{span}(B, C, D)\} \subseteq \mathbb{K}^2$.
    - *Subcase 1a ($\dim U_{\mathrm{col}} \le 1$ or $\dim U_{\mathrm{row}} \le 1$).* By transposition, assume $\dim U_{\mathrm{col}} \le 1$. Conjugate the top-left $2 \times 2$ block (preserving $A = \operatorname{diag}(1,1,0)$) so that $X_{12} = 0$ for all $X \in W$. Then the three rank-$1$ matrices $E_{02}, E_{20}, E_{21}$ clear row $2$ and column $2$ of all of $W$, and the $4$ top-left units span the $2 \times 2$ block, giving $R_{\mathbb{K}}(W) \le 3 + 4 = 7$.
    - *Subcase 1b ($\dim U_{\mathrm{col}} = \dim U_{\mathrm{row}} = 2$).* Let $D_0 \in \operatorname{span}(B, C, D)$ span the $1$-dimensional kernel of $X \mapsto (X_{02}, X_{12})$, and let $C_0 \in \operatorname{span}(B, C, D)$ span the $1$-dimensional kernel of $X \mapsto (X_{20}, X_{21})$.
      - If $\operatorname{span}(C_0) = \operatorname{span}(D_0)$, then $C_0$ vanishes identically on row $2$ and column $2$. Extending $\{A, C_0\}$ to $\{A, C_0, B', B''\}$, Lemma 5a clears row $2$ and column $2$ of $B'$ and $B''$ using $3$ rank-$1$ matrices, and the $4$ top-left units span the $2 \times 2$ blocks, giving $3 + 4 = 7$.
      - Otherwise $C_0$ and $D_0$ are linearly independent; extend to a basis $\{B_0, C_0, D_0\}$ of $\operatorname{span}(B, C, D)$. Then the column-$2$ vectors of $B_0, C_0$ form a basis of $\mathbb{K}^2$, and the row-$2$ vectors of $B_0, D_0$ form a basis of $\mathbb{K}^2$. Apply independent $\mathrm{GL}_2(\mathbb{K})$ basis changes on rows $\{0, 1\}$ and columns $\{0, 1\}$ to transform the border entries into: $A$ has zero row $2$ and column $2$ with invertible (hence nonzero) top-left block $A_{11}$; $B_0$ has col-$2$ $(1,0,0)^T$ and row-$2$ $(1,0,0)$; $C_0$ has col-$2$ $(0,1,0)^T$ and row-$2$ $(0,0,0)$; $D_0$ has col-$2$ $(0,0,0)^T$ and row-$2$ $(0,1,0)$. For any scalars $p_1, p_2, q_1, q_2, r_1, r_2, s_1, s_2 \in \mathbb{K}$, the four rank-$1$ matrices
      $$\begin{aligned}
      R_1 &= e_0 (p_1, p_2, 1), & R_2 &= e_1 (q_1, q_2, 1), \\
      R_3 &= (r_1, r_2, 1)^T e_0^T, & R_4 &= (s_1, s_2, 1)^T e_1^T
      \end{aligned}$$
      clear row $2$ and column $2$ of $B_0$ (via $R_1 + R_3$), $C_0$ (via $R_2$), and $D_0$ (via $R_4$), leaving top-left $2 \times 2$ blocks $A_{11}$, $B_{11} - \bigl(\begin{smallmatrix} p_1+r_1 & p_2 \\ r_2 & 0 \end{smallmatrix}\bigr)$, $C_{11} - \bigl(\begin{smallmatrix} 0 & 0 \\ q_1 & q_2 \end{smallmatrix}\bigr)$, and $D_{11} - \bigl(\begin{smallmatrix} 0 & s_1 \\ 0 & s_2 \end{smallmatrix}\bigr)$. By Lemma 5d, there exist a nonzero $M \in \mathbb{K}^{2 \times 2}$ and scalars placing all four $2 \times 2$ blocks inside $M^\perp$, which is spanned by $3$ rank-$1$ matrices by Lemma 4a. Thus $R_{\mathbb{K}}(W) \le 4 + 3 = 7$.
- **$5 \le a \le 8$:** Since $\dim W \le 8 < 9 = \dim \mathbb{K}^{3 \times 3}$, $W$ lies inside a hyperplane $M^\perp$ ($M \ne 0$). By Lemma 4b, $M^\perp$ is spanned by $8$ rank-$1$ matrices, so $R_{\mathbb{K}}(W) \le 8 \le a + 3$.
- **$a \ge 9$:** The full space $\mathbb{K}^{3 \times 3}$ is spanned by the $9$ matrix units $E_{ij}$, so $R_{\mathbb{K}}(W) \le 9 \le a + 3$. $\square$

*Earlier results (added in version 2).* The case $a = 3$ of Theorem 6, $R_{\mathbb{K}} \le 6$ for every $3 \times 3 \times 3$ tensor over every field, is due to Lavrauw, Pavan and Zanella [10, Theorem 1]; the cases $a = 4$ and $5 \le a \le 9$ then follow by adding one slice and from the hyperplane bound, which is a special case of [2, Theorem 2] as stated in [24, Lemma 8]. Version 1 did not cite [10]. The proof above is our own. Over $\mathbb{F}_2$ the maximal ranks for $a = 1, \dots, 9$ are $3, 5, 6, 6, 7, 8, 8, 8, 9$ [24, Table 3], so the bounds of Theorem 6 are attained over $\mathbb{F}_2$ except at $a = 4$ and $a = 5$.

## 2.3 All-field $a \times 3 \times 3$ and $R_{\mathbb{K}} \le 6$ additivity

**Lemma 7a.** (`AllFieldAdditivity.a33_matroid_union_partition_bound`) *For nonnegative integers $a, x, \alpha, \beta, R_T, R_Y$ satisfying $\beta \le 3$, $a \le x + \alpha$, $R_T \le a + 3$, $R_T \le x + R_Y$, and $(\beta \le 2 \implies R_Y \le \alpha + \beta)$, one has $R_T \le x + \alpha + \beta$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.a33_matroid_union_partition_bound`). If $\beta \le 2$, then $R_T \le x + R_Y \le x + \alpha + \beta$; if $\beta = 3$, then $R_T \le a + 3 \le x + \alpha + 3 = x + \alpha + \beta$. $\square$

**Theorem 7.** *(All-field $a \times 3 \times 3$ and $R_{\mathbb{K}} \le 6$ Strassen additivity; proves the open case noted in Remark 1.3 of Buczyński--Postinghel--Rupniewski `1902.06582v2` unconditionally.)* *Let $\mathbb{K}$ be any field (all characteristics, finite or infinite, including $\mathbb{F}_2$). Then:*

1. *For every $a \ge 1$, every $T \in \mathbb{K}^{a \times 3 \times 3}$, and every tensor $S$ over $\mathbb{K}$,*
$$R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S).$$

2. *For every tensor $T$ over $\mathbb{K}$ with $R_{\mathbb{K}}(T) \le 6$ and every tensor $S$ over $\mathbb{K}$,*
$$R_{\mathbb{K}}(T \oplus S) = R_{\mathbb{K}}(T) + R_{\mathbb{K}}(S).$$

*Proof.* For Part (1), if $T = 0$, then additivity holds directly. Otherwise, pass to the concise mode-$1$ support of $T$, so $T \in A_1 \otimes B_1 \otimes C_1$ is concise in mode $1$ of dimension $a' \ge 1$ (renamed $a$) with $\dim B_1 \le 3$, $\dim C_1 \le 3$. Let $T \oplus S = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$ be a minimal decomposition ($r = R_{\mathbb{K}}(T \oplus S)$), and define on $E = \{1, \dots, r\}$ the linear matroid $M_A$ of $\{u_l^{(1)} \in A_1\}$ (of rank $a$) and the linear matroid $M_B$ of $\{v_l^{(1)} \in B_1\}$ (of rank $\le 3$).

By the consequence of [6, Theorem 1c] derived in the proof of Theorem 3, there exist disjoint sets $I_A \in \mathcal{I}(M_A)$ and $I_B \in \mathcal{I}(M_B)$ with
$$|I_A| + |I_B| = \min_{X \subseteq E} \Big( |X| + \operatorname{rk}_{M_A}(E \setminus X) + \operatorname{rk}_{M_B}(E \setminus X) \Big).$$
Let $X \subseteq E$ achieve this minimum, and put $Y = E \setminus X$, $x = |X|$, $\alpha = \operatorname{rk}_{M_A}(Y)$, and $\beta = \operatorname{rk}_{M_B}(Y)$. Writing $T = T_X + T_Y$ by restricting the decomposition to $A_1 \otimes B_1 \otimes C_1$, we have:

- $\beta \le \dim B_1 \le 3$;
- $a = \operatorname{rk}_{M_A}(E) \le \operatorname{rk}_{M_A}(X) + \operatorname{rk}_{M_A}(Y) \le x + \alpha$;
- $R_{\mathbb{K}}(T) \le a + 3$ by Theorem 6;
- $R_{\mathbb{K}}(T) \le x + R_{\mathbb{K}}(T_Y)$, where $T_Y \in U_Y \otimes V_Y \otimes C_1$ has format $\alpha \times \beta \times 3$.

We check that $\beta \le 2 \implies R_{\mathbb{K}}(T_Y) \le \alpha + \beta$:

- If $\beta = 0$, then $T_Y = 0$ and $R_{\mathbb{K}}(T_Y) = 0 \le \alpha$.
- If $\beta = 1$, then $T_Y$ is an $\alpha \times 3$ matrix, so $R_{\mathbb{K}}(T_Y) \le \min(\alpha, 3) \le \alpha + 1$.
- If $\beta = 2$, then $T_Y$ is an $\alpha \times 2 \times 3$ tensor:
  - for $\alpha = 0$: $0 \le 2$;
  - for $\alpha = 1$: a $2 \times 3$ matrix has rank at most $2 \le 3$;
  - for $\alpha = 2$: $2 \times 2 \times 3$ is a $3$-dimensional subspace of $\mathbb{K}^{2 \times 2}$, hence lies in a hyperplane $M^\perp$ of rank at most $3 \le 4$ by Lemma 4a;
  - for $\alpha = 3$: $3 \times 2 \times 3$ is a $3 \times 3 \times 2$ pencil of rank at most $5 = 3 + 2$ by Proposition 2;
  - for $\alpha \ge 4$: $\mathbb{K}^2 \otimes \mathbb{K}^3$ is spanned by $6$ rank-$1$ matrix units, so $R_{\mathbb{K}}(T_Y) \le 6 \le \alpha + 2$.

Thus all hypotheses of Lemma 7a hold, giving $|I_A| + |I_B| = x + \alpha + \beta \ge R_{\mathbb{K}}(T)$. Choosing linear maps $\phi_A : A_1 \to A_2$ killing $\{u_l : l \in I_A\}$ and $\phi_B : B_1 \to B_2$ killing $\{v_l : l \in I_B\}$ and applying Lemma 1b yields $R_{\mathbb{K}}(S) \le r - (|I_A| + |I_B|) \le r - R_{\mathbb{K}}(T)$, proving Part (1).

For Part (2), let $T$ be concise of format $a \times b \times c$ with $R_{\mathbb{K}}(T) \le 6$. If $\min(a, b, c) \le 2$, permute the modes so that $c \le 2$; the slice space $T(A^*)$ lies in $B \otimes C$ with $\dim C \le 2$, so it is $(0,2)$-hook shaped and hence $(1,2)$-hook shaped, and additivity holds over every field $\mathbb{K}$ by Theorem 3 (this case is also the theorem of Ja'Ja' and Takche (1986), whose approach works over any field according to [4, §3.2]). If $\max(a, b, c) \ge 4$, then $d(T) \ge 4$ and $e_r(T) = R_{\mathbb{K}}(T) - d(T) \le 6 - 4 = 2$, so for every $S$ the smaller of the two rank excesses is at most $2 \le 4$ and additivity holds over every field $\mathbb{K}$ by [14, Theorem 3]. (Version 1 cited [4, Theorem 4.17] here, under the number 4.16; see Section 0.) The proof of [14, Theorem 3] uses Theorem 6 but not this theorem. The sole remaining format is $a = b = c = 3$, which is covered over every field $\mathbb{K}$ by Part (1). $\square$

## 2.4 Exhaustive binary classifications in $\mathbb{F}_2^{3 \times 3}$

To document the exact $\mathbb{F}_2$ geometry behind Remark 1.3 and the failure of codimension-$2$ rank-$1$ spanning, we ran exhaustive exact enumerations in `verify/verify.py`.

**Computational result 8a.** *Over $\mathbb{F}_2$, the $512$ matrices of $\mathbb{F}_2^{3 \times 3}$ decompose by rank into $1$ zero matrix, $49$ rank-$1$ matrices, $294$ rank-$2$ matrices, and $168$ invertible matrices ($|\mathrm{GL}_3(\mathbb{F}_2)| = 168$). Partitioning non-scalar matrices into $6$ conjugacy-class pairs $\{A, A + I_3\}$ and enumerating all $762$ regular $3$-dimensional subspaces yields exactly $3$ orbits of rank-$6$ tensors in $\mathbb{F}_2^{3 \times 3 \times 3}$ under $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$ (including $M_{\mathbb{F}_8/\mathbb{F}_2}$). Every singular $2$-dimensional pencil in $\mathbb{F}_2^{3 \times 3}$ has rank at most $4$, and every one of the $384$ singular $3$-dimensional subspaces consisting solely of rank-$\le 2$ matrices and containing $\operatorname{diag}(1,1,0)$ has rank at most $5$. In particular, zero singular $3 \times 3 \times 3$ tensors over $\mathbb{F}_2$ have rank $6$.* (The count of $55$ nonzero orbits, maximum rank $6$ and three orbits of rank $6$ under $\mathrm{GL}_3(\mathbb{F}_2)^3 \rtimes S_3$ is in Bremner and Hu [3, §5]; version 1 did not cite it.)

*Verification.* Confirmed by exact enumeration in `verify/verify.py` (`3x3x3_f2_classification`: `reg_classes=6 reg_checked=762 rank6_orbits=3 s2_all_rk2_spaces=384 s2_max_rank=5 sing_pencil_max_rank=4`).

**Computational result 8b.** *Among all $43{,}435$ two-dimensional subspaces $U \subset \mathbb{F}_2^{3 \times 3}$ (corresponding to all codimension-$2$ subspaces $U^\perp \subset \mathbb{F}_2^{3 \times 3}$), exactly $37{,}016$ have $U^\perp$ spanned by rank-$1$ matrices ("good") and $6{,}419$ do not ("bad"; e.g., an explicit bad codimension-$2$ subspace whose rank-$1$ span has dimension $5 < 7$). The maximum dimension of a subspace $V \subset \mathbb{F}_2^{3 \times 3}$ whose every $2$-dimensional subspace is bad is $3$ (zero $4$-dimensional all-bad subspaces exist).*

*Verification.* Confirmed by exact enumeration in `verify/verify.py` (`codim2_f2_3x3`: `total=43435 bad=6419 good=37016 max_all_bad_dim=3 dim4_all_bad=0`) and `verify/stress.py` (`bad_codim2_span_dim=5`).


# 3. The Excess Criteria of Li (`arXiv:2611.04502v1`) over Every Field

Define the nondecreasing integer control function $c_{re} : \mathbb{N} \to \mathbb{N}$ of Li (`2611.04502v1`, eq. (3.2)) by
$$c_{re}(e) := \begin{cases} 0, & 0 \le e \le 4, \\ e - 4, & 5 \le e \le 20, \\ e - \left\lceil \dfrac{\sqrt{4e + 1} - 1}{2} \right\rceil, & e \ge 21. \end{cases}$$
Note that $u = \lceil (\sqrt{4e + 1} - 1)/2 \rceil$ is equivalently the least nonnegative integer satisfying $e \le u(u + 1)$ (`AllFieldAdditivity.ceilQuadRoot_spec`).

## 3.1 Lean-verified arithmetic and rank-8 reductions

**Lemma 9a.** (`AllFieldAdditivity.cre_gap_bound`) *For all $e, \Delta \in \mathbb{N}$, if ($\Delta > 0 \implies \Delta + 4 \le e \land \Delta \le (e - \Delta)^2$), then $\Delta \le c_{re}(e)$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.cre_gap_bound`). $\square$

**Lemma 9b.** (`AllFieldAdditivity.additivity_of_excess_le_4`) *Under the same hypothesis as Lemma 9a, if $e \le 4$, then $\Delta = 0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.additivity_of_excess_le_4`). $\square$

**Lemma 9c.** (`AllFieldAdditivity.allfield_rank8_additivity`) *For all $R, d, \Delta \in \mathbb{N}$, if $(d \le 3 \implies \Delta = 0)$ and $(R - d \le 4 \implies \Delta = 0)$, then $R \le 8 \implies \Delta = 0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.allfield_rank8_additivity`): if $d \le 3$, use the first hypothesis; if $d \ge 4$, then $R - d \le 8 - 4 = 4$, so use the second hypothesis. $\square$

**Lemma 9d.** (`AllFieldAdditivity.allfield_sum17_additivity`) *For all $R_1, R_2, \Delta \in \mathbb{N}$, if $(R_1 \le 8 \implies \Delta = 0)$ and $(R_2 \le 8 \implies \Delta = 0)$, then $R_1 + R_2 \le 17 \implies \Delta = 0$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.allfield_sum17_additivity`). $\square$

## 3.2 All-field Strassen gap bound and additivity thresholds

**Theorem 9.** *(The statements of Li `arXiv:2611.04502v1`, Theorem 3.1, Corollary 3.4 and the first branch (3.12) of Theorem 3.5, over every field.)* *Let $\mathbb{K}$ be any field (all characteristics, finite or infinite), and let $T_1, T_2$ be any third-order tensors over $\mathbb{K}$ with maximum mode ranks $d(T_i)$ and rank excesses $e_r(T_i) = R_{\mathbb{K}}(T_i) - d(T_i)$. Then:*

1. $\Delta_{r,\mathbb{K}}(T_1, T_2) \le c_{re}(\min\{e_r(T_1), e_r(T_2)\})$.
2. *Strassen rank additivity $R_{\mathbb{K}}(T_1 \oplus T_2) = R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2)$ holds over every field $\mathbb{K}$ whenever any of the following conditions is satisfied:*
   - *(i) $\min\{e_r(T_1), e_r(T_2)\} \le 4$;*
   - *(ii) $\min\{d(T_1), d(T_2)\} \le 3$;*
   - *(iii) $\min\{R_{\mathbb{K}}(T_1), R_{\mathbb{K}}(T_2)\} \le 8$;*
   - *(iv) $R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) \le 17$.*

*Proof (version 2).* We use the following result of our later record [14] (version 2, Theorem 3), read there. *For three-tensors $T_1, T_2$ over any field let $e = \min\{e(T_1), e(T_2)\}$ and $\Delta = R(T_1) + R(T_2) - R(T_1 \oplus T_2)$. Then $\Delta \le \max\{0, e - 1 - \lceil\sqrt{e+1}\rceil\}$. If $\Delta > 0$ then $k = e - \Delta$ satisfies $k \ge 4$ and $\Delta \le k(k-3)$. In particular the rank is additive if $e \le 4$, if one of the tensors has all three flattening ranks at most three, if one of the tensors has rank at most eight, or if the two ranks sum to at most seventeen.* In [14], $d(T)$ is the largest of the three flattening ranks and $e(T) = R(T) - d(T)$. The flattening ranks of $T$ are its multilinear ranks, so these are the quantities $d(T)$ and $e_r(T)$ of this paper, and $\Delta$ is $\Delta_{r,\mathbb{K}}(T_1, T_2)$. The proof in [14, §7] uses two projection kernels of a minimum cover, a rectangle bound, and Theorem 6 of this paper (for $3 \times 3$ leakage spaces and for tensors whose flattening ranks are at most three); it uses no repletion, digestion or additivity for a reduced pair, and nothing that depends on Theorem 9. We reread that proof for this version and found no gap. Write $e = \min\{e_r(T_1), e_r(T_2)\}$ and $\Delta = \Delta_{r,\mathbb{K}}(T_1, T_2)$.

1. **Part (1).** If $\Delta > 0$, then $k = e - \Delta \ge 4$ gives $\Delta + 4 \le e$, and $\Delta \le k(k-3) \le k^2 = (e - \Delta)^2$. So the hypothesis of Lemma 9a holds for the pair $(e, \Delta)$ (it is vacuous when $\Delta = 0$), and Lemma 9a gives $\Delta \le c_{re}(e)$.
2. **Part (2)(i).** If $e \le 4$, Lemma 9b, with the same hypothesis, gives $\Delta = 0$.
3. **Part (2)(ii).** If $d(T_i) \le 3$, the concise support of $T_i$ has format $a_i \times b_i \times c_i$ with $a_i, b_i, c_i \le 3$; padding with zero slices, which does not change rank, makes it an $a_i \times 3 \times 3$ tensor, and Theorem 7(1) gives $\Delta = 0$. (This case is also stated in [14, Theorem 3].)
4. **Part (2)(iii).** Let $R_{\mathbb{K}}(T_i) \le 8$. Apply Lemma 9c with $R = R_{\mathbb{K}}(T_i)$ and $d = d(T_i)$: if $d \le 3$ then $\Delta = 0$ by Part (2)(ii); if $R - d = e_r(T_i) \le 4$ then $e \le 4$ and $\Delta = 0$ by Part (2)(i). Lemma 9c gives $\Delta = 0$, without any maximal-rank bound for $d \ge 4$.
5. **Part (2)(iv).** If $R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2) \le 17$, Lemma 9d with Part (2)(iii) for $i = 1, 2$ gives $\Delta = 0$. $\square$

Every case of Theorem 9 is covered: Part (1) for all $T_1, T_2$ and all four conditions of Part (2), over every field. The bound of [14, Theorem 3] is at most $c_{re}(e)$ for every $e$, and smaller for every $e \ge 9$ [14, §2]; Theorem 9 keeps the statement of version 1.

*The proof of version 1.* Version 1 sliced $T_1$ along a mode of maximum mode rank, fixed a minimum rank-$1$ cover $\mathcal{R}$ of $W_1 \oplus W_2$ and followed [12, §4]: a seven-class partition of $\mathcal{R}$ and leakage bounds, then (step 3) iterated one-element repletion and digestion of the pure terms on the $T_1$ side [15, Corollary 6.3.5], then a common-hook reduction handled by Theorems 3 and 7(1). Step 3 claimed that each repletion and digestion leaves $\Delta$ unchanged or larger and does not increase the residual excess; this rests on the formula that the joint rank falls by exactly one, which [14, Theorem 1] shows can fail (Section 0). Version 2 does not use that argument.


# 4. Exact Binary Rank of $\mathbb{F}_2[x]/(x^4)$ and $\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)$

Let $T_4(\mathbb{K})$ denote the $4 \times 4 \times 4$ multiplication tensor of $\mathbb{K}[x]/(x^4)$ in the monomial basis $\{1, x, x^2, x^3\}$. Over every field, $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) \ge 2 \cdot 4 - 1 = 7$, since multiplication modulo a polynomial with $k$ distinct irreducible factors needs at least $2N - k$ products (Winograd 1976, as stated in [20, §1.2]). If $|\mathbb{K}| \ge 6$, evaluating the full product of two polynomials of degree at most $3$ at $7$ points of the projective line and interpolating uses $7$ products [20, §1.2], and truncation modulo $x^4$ gives $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) = 7$. (Version 1 wrote $|\mathbb{K}| \ge 5$ without a source; we have not determined the rank over $\mathbb{F}_3$, $\mathbb{F}_4$ and $\mathbb{F}_5$.) Over $\mathbb{F}_2$ the rank is $8$ (Theorem 10).

**Lemma 10a.** (`AllFieldAdditivity.T4_rank_le_8_all_fields`) *Over every field $\mathbb{K}$, $R_{\mathbb{K}}(T_4(\mathbb{K})) \le 8$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.T4_rank_le_8_all_fields`) via the explicit $8$-term $\mathbb{Z}$-bilinear scheme (reducing identically over every ring and field $\mathbb{K}$):
$$\begin{aligned}
m_0 &= a_0 b_0, & m_4 &= (a_0 + a_1)(b_0 + b_1), \\
m_1 &= a_1 b_1, & m_5 &= (a_0 + a_2)(b_0 + b_2), \\
m_2 &= a_0 b_3, & m_6 &= (a_1 + a_2)(b_1 + b_2), \\
m_3 &= a_3 b_0, & m_7 &= a_2 b_2,
\end{aligned}$$
giving $c_0 = m_0$, $c_1 = m_4 - m_0 - m_1$, $c_2 = m_5 - m_0 - m_7 + m_1$, and $c_3 = m_2 + m_3 + m_6 - m_1 - m_7$. $\square$

**Lemma 10b.** (`AllFieldAdditivity.unit_lower_tri_rank_ge`) *Over every field $\mathbb{K}$, if a $d \times d$ matrix $M$ is unit lower-triangular ($M_{rr} = 1$ for all $r$ and $M_{rc} = 0$ for all $r < c$) and equals a sum of $s$ rank-$1$ matrices, then $d \le s$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.unit_lower_tri_rank_ge`) by induction on $d$ via Schur-complement elimination of the pivot column. $\square$

For any nonzero $a = (a_0, a_1, a_2, a_3) \in \mathbb{F}_2^4 \setminus \{0\}$, the contracted matrix slice $M_a = \sum_{i=0}^3 a_i T_4(i, \cdot, \cdot)$ is an upper-shifted lower-triangular Toeplitz matrix whose rank is $4 - v_2(a)$, where $v_2(a) = \min\{i : a_i = 1\} \in \{0, 1, 2, 3\}$; its bottom-left $(4 - v_2(a)) \times (4 - v_2(a))$ submatrix is unit lower-triangular. Therefore, if $T_4(\mathbb{F}_2) = \sum_{l=1}^r u_l \otimes v_l \otimes w_l$, then for every $a \in \mathbb{F}_2^4 \setminus \{0\}$, the number of active functionals $|\{l : a \cdot u_l = 1\}|$ must satisfy
$$|\{l \in \{1, \dots, r\} : a \cdot u_l = 1\}| \ge \operatorname{rank}(M_a) = 4 - v_2(a).$$

**Lemma 10c.** (`AllFieldAdditivity.no_seven_functionals_for_T4`) *For every $7$-tuple $L = (u_0, \dots, u_6) \in (\mathbb{F}_2^4)^7$, there exists a nonzero vector $a \in \mathbb{F}_2^4 \setminus \{0\}$ such that $|\{l : a \cdot u_l = 1\}| < 4 - v_2(a)$.*

*Proof.* Machine-checked completely in Lean 4 (`AllFieldAdditivity.no_seven_functionals_for_T4`). Briefly, let $k_0 = |\{l : u_l = (1, 0, 0, 0)\}|$:

- For the $8$ odd vectors $a$ ($a_0 = 1$), the required count is $4$ each (total $\ge 32$), whereas each $u_l = (1,0,0,0)$ contributes $8$ and every other $u_l \in \mathbb{F}_2^4$ contributes at most $4$. Thus $8 k_0 + 4(7 - k_0) \ge 32 \implies k_0 \ge 1$.
- For the $7$ nonzero even vectors $a = (0, a_1, a_2, a_3)$, the $u_l = (1,0,0,0)$ vectors contribute $0$, while the required counts sum to $3 + 2 + 3 + 1 + 3 + 2 + 3 = 17$. Every nonzero functional on $\mathbb{F}_2^3$ hits at most $4$ nonzero vectors, so $4(7 - k_0) \ge 17 \implies k_0 \le 2$.
- If $k_0 = 1$, the $8$ odd sums all attain equality $4$, forcing the $6$ non-$(1,0,0,0)$ functionals to have zero XOR sum on odd vectors while spanning $\mathbb{F}_2^3$ on the last $3$ coordinates; every subset of $6$ functionals is eliminated by Walsh--Hadamard parity on the $6$-bit code.
- If $k_0 = 2$, the $5$ remaining functionals yield a linear code $C_0 \subset \mathbb{F}_2^5$ of dimension $4$ containing nested subcodes $C_1 \supset C_2 \supset C_3$ of dimensions $3, 2, 1$ with minimum weights $2$ on $C_0 \setminus C_1$, $3$ on $C_1 \setminus C_2$, $2$ on $C_2 \setminus C_3$, and $1$ on $C_3 \setminus \{0\}$, which is ruled out via its $2$-dimensional dual code $C_1^\perp \subset \mathbb{F}_2^5$ (formalized as `T4_k0_eq2_core`). $\square$

**Theorem 10.** (`AllFieldAdditivity.T4_exact_rank_8_over_F2`) *The exact tensor rank of $\mathbb{F}_2[x]/(x^4)$ over $\mathbb{F}_2$ is*
$$R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8.$$

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.T4_exact_rank_8_over_F2`), combining Lemma 10a (`T4_rank_le_8_all_fields GF2`) with `T4_no_rank_7_over_F2` (which combines Lemmas 10b and 10c). The Lean statement is the conjunction of `HasRank GF2 (T4 GF2) 8` and the negation of `HasRank GF2 (T4 GF2) 7`, where `HasRank T r` asks for a sum of exactly $r$ rank-$1$ terms whose vectors may be zero; a decomposition with $r < 7$ terms becomes one with $7$ terms by adding zero terms, so the second conjunct excludes every $r \le 7$. Independently confirmed by exact enumeration of all $\binom{15+7-1}{7} = 116{,}280$ multisets of $7$ nonzero vectors in $\mathbb{F}_2^4$ in `verify/verify.py` (`T4_exact_rank_8_f2`: `scheme_entries=64 f2_pairs=256 rank7_multisets_checked=116280 valid_rank7=0`). $\square$

*Earlier data (added in version 2).* The orbit catalogue of Khoruzhii, Gelß and Pokutta [9] (first version 10 October 2026) lists, for each of the $394{,}776$ nonzero orbits of $4 \times 4 \times 4$ tensors over $\mathbb{F}_2$ under $\mathrm{GL}_4(\mathbb{F}_2)^3 \rtimes S_3$, a CP rank with a decomposition, stated there to be minimal; so it contains the value of Theorem 10. For version 2 we read its version 1.1 arrays: exactly one catalogue orbit has the same slice-rank profile as $T_4(\mathbb{F}_2)$ (the numbers of rank-$r$ contractions $\sum_i v_i T(i,\cdot,\cdot)$, $v \ne 0$, in each of the three modes, an invariant of the group), and its stored rank is $8$. Yang [24] had earlier enumerated the $4 \times 4 \times 4$ tensors over $\mathbb{F}_2$ and found maximal rank $9$. Version 1 did not cite either.

**Corollary 11.** *Over $\mathbb{F}_2$, the tensor $T_4(\mathbb{F}_2)$ has format $4 \times 4 \times 4$, rank $8$, and excess $e_r(T_4(\mathbb{F}_2)) = 8 - 4 = 4$. Therefore, by Theorem 9(2)(i) (and also Theorem 9(2)(iii)), for every tensor $S$ over $\mathbb{F}_2$,*
$$R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \oplus S) = 8 + R_{\mathbb{F}_2}(S).$$
*In particular:*
$$\begin{aligned}
R_{\mathbb{F}_2}\!\big(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)\big) &= 16, \\
R_{\mathbb{F}_2}\!\big(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)\big) &= 15, \qquad
R_{\mathbb{F}_2}\!\big(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8\big) = 14.
\end{aligned}$$
*Furthermore, over every field $\mathbb{K}$ (all characteristics, finite or infinite), the $2 \times 2$ matrix multiplication tensor $M_{\langle 2,2,2\rangle}$ satisfies $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$ for every tensor $S$ over $\mathbb{K}$.*

*Proof.* The first equality follows immediately from Theorems 9 and 10. Substituting $S = T_4(\mathbb{F}_2)$ (rank $8$, Theorem 10), $S = M_{\langle 2,2,2\rangle}$ (rank $7$ over every field by Winograd 1971), and $S = M_{\mathbb{F}_8/\mathbb{F}_2}$ (rank $6$ over $\mathbb{F}_2$ by Lempel--Seroussi--Winograd 1983 and Computational result 8a / `stress.py` exhaustive $16{,}807$ check) yields $16$, $15$, and $14$. For the final statement, $M_{\langle 2,2,2\rangle}$ is a concise $4 \times 4 \times 4$ tensor of rank $7$ over every field $\mathbb{K}$ (Winograd 1971), so $e_r(M_{\langle 2,2,2\rangle}) = 7 - 4 = 3 \le 4$ (and $R_{\mathbb{K}} = 7 \le 8$), and Theorem 9 applies over every field $\mathbb{K}$. $\square$


# 5. Sharp Binary Waring Thresholds via Punctured Reed--Muller Codes

In contrast to ordinary tensor rank over $\mathbb{F}_2$ (which is additive through $R \le 8$ and $e_r \le 4$ by Theorem 9), **symmetric (Waring) rank over $\mathbb{F}_2$** violates direct-sum additivity already at $n = 4$ variables and even with a rank-$1$ summand. We determine the exact thresholds for both $\mathrm{TS}^3(\mathbb{F}_2^n)$ and $\mathbb{F}_2[x_1,\dots,x_n]_3$ via punctured Reed--Muller codes.

## 5.1 Binary symmetric-tensor Waring rank in $\mathrm{TS}^3(\mathbb{F}_2^n)$

Consider the $\mathbb{F}_2$-linear cube-sum map
$$\Phi_n : \mathbb{F}_2^{\mathbb{F}_2^n \setminus \{0\}} \longrightarrow \mathrm{TS}^3(\mathbb{F}_2^n), \qquad \Phi_n(c) := \sum_{v \in \mathbb{F}_2^n \setminus \{0\}} c_v \, v^{\otimes 3}.$$
Because a symmetric $3$-tensor is determined by its entries on $(i, i, i)$ ($1 \le i \le n$), $(i, i, j)$ and $(i, j, j)$ ($1 \le i < j \le n$), and $(i, j, k)$ ($1 \le i < j < k \le n$), and because $v_i^2 = v_i$ in $\mathbb{F}_2$, every cube $v^{\otimes 3}$ satisfies $v_i^2 v_j = v_i v_j = v_i v_j^2$. Its independent coordinates are therefore precisely the evaluations at $v \in \mathbb{F}_2^n \setminus \{0\}$ of all square-free monomials of degree $1, 2,$ or $3$ in $(v_1, \dots, v_n)$. The image $\mathcal{C}_3(\mathbb{F}_2^n) := \operatorname{im}(\Phi_n) \subseteq \mathrm{TS}^3(\mathbb{F}_2^n)$ of cube-spanned symmetric tensors thus has dimension $\binom{n}{1} + \binom{n}{2} + \binom{n}{3}$ (with $\binom{n}{k} = 0$ for $k > n$).

**Lemma 12a.** (`AllFieldAdditivity.F2_det3_eq_sum_7_cubes`) *In $\mathrm{TS}^3(\mathbb{F}_2^3)$, $\det_3 = \sum_{v \in \mathbb{F}_2^3 \setminus \{0\}} v^{\otimes 3}$ (a sum of $7$ cubes).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_eq_sum_7_cubes`). $\square$

**Lemma 12b.** (`AllFieldAdditivity.F2_det3_unique_7_cubes`) *If $c : \mathbb{F}_2^3 \setminus \{0\} \to \mathbb{F}_2$ satisfies $\sum_{v \ne 0} c_v v^{\otimes 3} = \det_3$, then $c_v = 1$ for all $v \in \mathbb{F}_2^3 \setminus \{0\}$. In particular, $R_{s,\mathbb{F}_2}(\det_3) = 7$.*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_unique_7_cubes`). $\square$

**Lemma 12c.** (`AllFieldAdditivity.F2_det3_plus_e4_eq_sum_7_cubes`) *In $\mathrm{TS}^3(\mathbb{F}_2^4)$, $\det_3 \oplus e_4^{\otimes 3} = \sum_{u \in \mathbb{F}_2^3 \setminus \{0\}} (u, 1)^{\otimes 3}$, an explicit sum of $7$ cubes (beating $7 + 1 = 8$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_plus_e4_eq_sum_7_cubes`). $\square$

**Lemma 12d.** (`AllFieldAdditivity.F2_det3_plus_det3_eq_sum_13_cubes`; *upper bound previously known in quantum $T$-count synthesis: Campbell and Howard [5, Corollary 1], $\tau = 6N + 1$ at $N = 2$*) *In $\mathrm{TS}^3(\mathbb{F}_2^6)$, $\det_3 \oplus \det_3$ equals the sum of the $13$ cubes $\{(u, 1, 1, 1)^{\otimes 3} : u \in \mathbb{F}_2^3 \setminus \{0\}\} \cup \{(0, 0, 0, v)^{\otimes 3} : v \in \mathbb{F}_2^3 \setminus \{0, (1,1,1)\}\}$ (beating $7 + 7 = 14$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_det3_plus_det3_eq_sum_13_cubes`). $\square$

**Theorem 12.** *(Punctured Reed--Muller kernel, a form of the Amy--Mosca correspondence [1], and sharp binary symmetric-tensor Waring thresholds.)* *For every $n \ge 1$:*

1. *The kernel $\ker(\Phi_n) \subset \mathbb{F}_2^{2^n - 1}$ equals the punctured Reed--Muller code $\mathrm{RM}(n-4, n)^*$ (trivial for $n \le 3$, and of dimension $\sum_{j=0}^{n-4} \binom{n}{j}$ and minimum Hamming weight $15$ for all $n \ge 4$).*
2. *For all $T_1 \in \mathcal{C}_3(\mathbb{F}_2^{n_1})$ and $T_2 \in \mathcal{C}_3(\mathbb{F}_2^{n_2})$, binary symmetric rank is additive, $R_{s,\mathbb{F}_2}(T_1 \oplus T_2) = R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2)$, whenever either $n_1 + n_2 \le 3$ or $R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2) \le 7$.*
3. *Both thresholds are sharp: at $n_1 + n_2 = 4$ and $R_{s,\mathbb{F}_2}(T_1) + R_{s,\mathbb{F}_2}(T_2) = 8$, rank-$1$ Waring additivity fails via $T_1 = \det_3 \in \mathrm{TS}^3(\mathbb{F}_2^3)$ and $T_2 = e_4^{\otimes 3} \in \mathrm{TS}^3(\mathbb{F}_2^1)$, which satisfy $R_{s,\mathbb{F}_2}(\det_3) = 7$, $R_{s,\mathbb{F}_2}(e_4^{\otimes 3}) = 1$, and $R_{s,\mathbb{F}_2}(\det_3 \oplus e_4^{\otimes 3}) = 7 < 7 + 1 = 8$.*

*Proof.*

1. A vector $c \in \mathbb{F}_2^{\mathbb{F}_2^n \setminus \{0\}}$ lies in $\ker(\Phi_n)$ if and only if $\sum_{v \in \mathbb{F}_2^n \setminus \{0\}} c_v f(v) = 0$ for every polynomial $f \in \mathbb{F}_2[x_1, \dots, x_n]$ of degree at most $3$ with zero constant term ($f(0) = 0$). Extend $c$ to $\tilde{c} \in \mathbb{F}_2^{\mathbb{F}_2^n}$ by setting $\tilde{c}_0 := \sum_{v \ne 0} c_v$. Then $\tilde{c}$ is orthogonal to all polynomials of degree at most $3$ on $\mathbb{F}_2^n$, i.e., $\tilde{c} \in \mathrm{RM}(3, n)^\perp = \mathrm{RM}(n - 4, n)$ (where $\mathrm{RM}(r, n) = \{0\}$ for $r < 0$). Conversely, every codeword $\tilde{c} \in \mathrm{RM}(n-4, n)$ has even Hamming weight for $n \ge 4$ (since the constant function $1 \in \mathrm{RM}(3, n)$), so puncturing at $v = 0$ is an isomorphism $\mathrm{RM}(n-4, n) \xrightarrow{\sim} \ker(\Phi_n)$. For $n \le 3$, $\mathrm{RM}(n-4, n) = \{0\}$. For $n \ge 4$, $\mathrm{RM}(n-4, n)$ has dimension $\sum_{j=0}^{n-4} \binom{n}{j}$ and minimum weight $2^4 = 16$, and because $\mathrm{RM}(n-4, n)$ is invariant under affine translations on $\mathbb{F}_2^n$, every minimum-weight codeword has a translate supported at $v = 0$, so the punctured code $\mathrm{RM}(n-4, n)^*$ has minimum Hamming weight $16 - 1 = 15$.
2. Let $c_1 \in \mathbb{F}_2^{2^{n_1} - 1}$ and $c_2 \in \mathbb{F}_2^{2^{n_2} - 1}$ be minimal cube representations of $T_1, T_2$ (of Hamming weights $R_1, R_2$), embedded disjointly as $c_1 \oplus c_2 \in \mathbb{F}_2^{2^{n_1+n_2} - 1}$ of weight $R_1 + R_2$. Any cube representation $c'$ of $T_1 \oplus T_2$ differs from $c_1 \oplus c_2$ by a codeword $z = (c_1 \oplus c_2) \oplus c' \in \ker(\Phi_{n_1+n_2}) = \mathrm{RM}(n_1 + n_2 - 4, n_1 + n_2)^*$.
   - If $n_1 + n_2 \le 3$, then $\ker(\Phi_{n_1+n_2}) = \{0\}$, so $z = 0$ and $c' = c_1 \oplus c_2$ is unique of weight $R_1 + R_2$.
   - If $n_1 + n_2 \ge 4$ and $R_1 + R_2 \le 7$, suppose $z \ne 0$. By Part (1), $\operatorname{wt}(z) \ge 15$, so by the triangle inequality
   $$\operatorname{wt}(c') \ge \operatorname{wt}(z) - \operatorname{wt}(c_1 \oplus c_2) \ge 15 - (R_1 + R_2) \ge 15 - 7 = 8 > R_1 + R_2.$$
   Hence no nonzero $z$ can reduce the weight, proving $R_{s,\mathbb{F}_2}(T_1 \oplus T_2) = R_1 + R_2$.

3. By Lemmas 12a--12b, $R_{s,\mathbb{F}_2}(\det_3) = 7$; since $e_4^{\otimes 3} \ne 0$ is a single cube, $R_{s,\mathbb{F}_2}(e_4^{\otimes 3}) = 1$; and by Lemma 12c, $R_{s,\mathbb{F}_2}(\det_3 \oplus e_4^{\otimes 3}) \le 7$. Moreover, projecting $\mathbb{F}_2^4 \to \mathbb{F}_2^3$ maps any cube representation of $\det_3 \oplus e_4^{\otimes 3}$ to a cube representation of $\det_3$, so $R_{s,\mathbb{F}_2}(\det_3 \oplus e_4^{\otimes 3}) \ge R_{s,\mathbb{F}_2}(\det_3) = 7$, giving exact equality $7 < 7 + 1 = 8$. $\square$

*Earlier work (added in version 2).* Part (1) is not new. Amy and Mosca [1, Theorem 4.2] proved that the binary residues of the relations among phase polynomials of $\{\mathrm{CNOT}, T\}$ circuits form $\mathrm{RM}(n-4,n)^*$, so that the $T$-count is the distance to this code, and [1, Theorem 5.2] gives $\mathrm{RM}(n-k-1,n)^*$ for rotations by $2\pi/2^k$; the case $k = 2$ is the code $\mathrm{RM}(n-3,n)^*$ of Proposition 14. Heyfron and Campbell [7] phrase $T$-count optimization as the symmetric rank of an order-$3$ signature tensor over $\mathbb{F}_2$, and note that the equivalence of this decoding problem with symmetric tensor rank goes back to Seroussi and Lempel (as stated in [7]). Mazumder [13, Appendix A.4, Fact 15] states the correspondence in the form used here: a set of parities gives a relation exactly when it is orthogonal to all monomials of degree $1$ to $3$, whose span has dual $\mathrm{RM}(n-4,n)^*$. Our proof of Part (1) is this duality argument written out. What this section adds are the additivity thresholds of Parts (2)--(3) and Proposition 14 and Computational result 13. Version 1 did not cite [1] or [7].

*(Remark: In `verify/stress.py`, an exhaustive check over all $2^{15} = 32{,}768$ subsets of $\mathbb{F}_2^4 \setminus \{0\}$ further confirms that $\det_3 \oplus e_4^{\otimes 3}$ is the unique $(3 + 1)$-split subadditive direct sum in $\mathcal{C}_3(\mathbb{F}_2^4)$.)*

**Computational result 13.** *(Exhaustive $\mathrm{RM}(2,6)^*$ sweep: independent confirmation of $R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ and uniqueness on $\mathbb{F}_2^3 \oplus \mathbb{F}_2^3$.)* *Over $\mathbb{F}_2$, the punctured Reed--Muller code $\mathrm{RM}(2, 6)^* = \ker(\Phi_6) \subset \mathbb{F}_2^{63}$ has dimension $22$ ($2^{22} = 4{,}194{,}304$ codewords) and minimum Hamming weight $15$. Checking all $4{,}194{,}304$ codewords establishes:*

1. *$R_{s,\mathbb{F}_2}(\det_3 \oplus \det_3) = 13$ (independently confirming the $6m + 1$ optimality theorem of Mazumder `arXiv:2610.01024v3` at $m = 2$; the maximum weight reduction from the $14$-cube direct-sum vector is $1$, achieved by exactly $14$ codewords of $\mathrm{RM}(2, 6)^*$).*
2. *Every strictly subadditive identical direct sum $T \oplus T$ with $T \in \mathcal{C}_3(\mathbb{F}_2^3)$ equals $\det_3 \oplus \det_3$; that is, $\det_3$ is the unique tensor in $\mathcal{C}_3(\mathbb{F}_2^3)$ whose identical direct sum $T \oplus T$ is strictly subadditive over $\mathbb{F}_2$.*

*Verification.* Confirmed by exhaustive enumeration of all $4{,}194{,}304$ codewords of $\mathrm{RM}(2, 6)^*$ in `verify/verify.py` (`f2_waring_exact`: `ts3_ker_dims=[0, 0, 0, 1, 6, 22] rm26_checked=4194304 rm26_min_dist=15 rm26_saving_cws=14`). Specifically, let $B_1 = (\mathbb{F}_2^3 \setminus \{0\}) \times \{0\}$ and $B_2 = \{0\} \times (\mathbb{F}_2^3 \setminus \{0\})$ be the two $7$-element block supports in $\mathbb{F}_2^6 \setminus \{0\}$. For any $T \in \mathcal{C}_3(\mathbb{F}_2^3)$, its unique cube support $S \subseteq \mathbb{F}_2^3 \setminus \{0\}$ (uniqueness holds by $\ker(\Phi_3) = \{0\}$) yields the $2|S|$-cube direct-sum vector supported on $S_1 \cup S_2 \subseteq B_1 \cup B_2$. Any codeword $z \in \mathrm{RM}(2, 6)^*$ reducing the weight of $S_1 \cup S_2$ must satisfy $|z \cap (S_1 \cup S_2)| > \operatorname{wt}(z)/2$, hence also $|z \cap (B_1 \cup B_2)| > \operatorname{wt}(z)/2$, so $z$ must be one of the $14$ weight-saving codewords for $B_1 \cup B_2$ found by the exhaustive sweep. Each of these $14$ codewords has $\operatorname{wt}(z) = 15$ and intersects $B_1 \cup B_2$ in exactly $8$ coordinates: all $7$ coordinates of one block together with $1$ coordinate of the other block (a translate of $\mathrm{RM}(0, 4)^*$ supported on $3 + 1$ variables). If $|S| \le 6$, then $|z \cap (S_1 \cup S_2)| \le |S| + 1 \le 7 < 15/2$, so no weight reduction occurs. Thus $|S| = 7$, which forces $T = \det_3$ uniquely.

## 5.2 Contrast with formal cubic polynomials $\mathbb{F}_2[x_1, \dots, x_n]_3$

In $\mathbb{F}_2[x_1, \dots, x_n]_3$, the map $\Psi_n(c) = \sum_{v \ne 0} c_v (v \cdot x)^3$ forgets the degree-$3$ square-free monomials $x_i x_j x_k$ (since $6 \equiv 0 \pmod 2$), retaining only degrees $1$ and $2$ ($v_i$ on $x_i^3$, $v_i v_j$ on $x_i^2 x_j + x_i x_j^2$).

**Lemma 14a.** (`AllFieldAdditivity.F2_poly_cubic_nonadditivity_n3`) *In $\mathbb{F}_2[x_1, x_2, x_3]_3$, the polynomial $f_2(x_1, x_2) \oplus x_3^3 := (x_1^2 x_2 + x_1 x_2^2) + x_3^3$ equals $(x_1 + x_2 + x_3)^3 + (x_1 + x_3)^3 + (x_2 + x_3)^3$ (a sum of $3$ cubes, versus $3 + 1 = 4$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_poly_cubic_nonadditivity_n3`). $\square$

**Lemma 14b.** (`AllFieldAdditivity.F2_poly_cubic_identical_n4`) *In $\mathbb{F}_2[x_1, x_2, x_3, x_4]_3$, the identical direct sum $f_2(x_1, x_2) \oplus f_2(x_3, x_4)$ equals $(x_1 + x_2 + x_3 + x_4)^3 + (x_1 + x_3 + x_4)^3 + (x_2 + x_3 + x_4)^3 + x_3^3 + x_4^3$ (a sum of $5$ cubes, versus $3 + 3 = 6$).*

*Proof.* Machine-checked in Lean 4 (`AllFieldAdditivity.F2_poly_cubic_identical_n4`). $\square$

**Proposition 14.** *(The kernel is the case $k = 2$ of [1, Theorem 5.2]; the thresholds are the addition.) For every $n \ge 1$, the kernel of $\Psi_n : \mathbb{F}_2^{2^n - 1} \to P_3(\mathbb{F}_2^n) \subset \mathbb{F}_2[x_1, \dots, x_n]_3$ is the punctured Reed--Muller code $\mathrm{RM}(n-3, n)^*$ (trivial for $n \le 2$, and of minimum Hamming weight $7$ for all $n \ge 3$). Consequently, formal cubic polynomial Waring rank over $\mathbb{F}_2$ is additive whenever $n_1 + n_2 \le 2$ or $R_1 + R_2 \le 3$, and both thresholds are sharp: $R_{\mathrm{poly},\mathbb{F}_2}(f_2 \oplus x_3^3) = 3 < 3 + 1 = 4$ at $n = 3$, and $R_{\mathrm{poly},\mathbb{F}_2}(f_2 \oplus f_2) = 5 < 3 + 3 = 6$ (exact) at $n = 4$.*

*Proof.* By the same duality argument as Theorem 12(1) with $\mathrm{RM}(2, n)^\perp = \mathrm{RM}(n-3, n)$, we have $\ker(\Psi_n) = \mathrm{RM}(n-3, n)^*$, which is trivial for $n \le 2$ and has minimum Hamming weight $2^3 - 1 = 7$ for all $n \ge 3$. Hence if $n_1 + n_2 \le 2$ or $R_1 + R_2 \le 3$, any nonzero syzygy has weight at least $7$, so $\operatorname{wt}(c') \ge 7 - (R_1 + R_2) \ge 4 > R_1 + R_2$, forcing additivity. At $n = 2$, $\ker(\Psi_2) = \{0\}$ implies $f_2(x_1, x_2) = x_1^3 + x_2^3 + (x_1 + x_2)^3$ has exact rank $3$. At $n = 3$, Lemma 14a gives rank $\le 3$, while projection onto $(x_1, x_2)$ gives rank $\ge R_{\mathrm{poly},\mathbb{F}_2}(f_2) = 3$ (also checked exhaustively in `verify/stress.py`). At $n = 4$, Lemma 14b gives rank $\le 5$, and exhaustive check over all $2^5 = 32$ codewords of $\mathrm{RM}(1, 4)^*$ in `verify/verify.py` (`poly_ker_dims=[0, 0, 1, 5] poly_n4_exact=5`) rules out rank $4$, establishing exact rank $5 < 6$. $\square$


# How to Verify

All verifications run from the archive root with standard toolchains and no external packages (Python 3.9 or later; the recorded runs used Python 3.15.3). They check the Lean lemmas and the finite computations; they do not check the paper proofs, in particular not the proof of Theorem 9, which rests on [14, Theorem 3]. The Lean file and both Python scripts are unchanged from version 1:

1. **Lean 4.36.0 kernel check (exact toolchain in `lean/lean-toolchain`):**
   ```bash
   lean lean/AllFieldAdditivity.lean
   ```
   Expected result: exit code `0`, `0` warnings, `0` errors (approximately 16.13 s). The archived axiom audit in `logs/axioms.log` verifies that all $26$ public theorems depend exclusively on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`).

2. **Exact Python verifier (Python 3.9+, stdlib only, refuses `-O`):**
   ```bash
   python3 verify/verify.py
   ```
   Expected result: exit code `0`, all $5$ verification suites confirmed in approximately 0.87 s on an Apple M5 Max (macOS 27.2.1) (archived in `logs/verify.log`).

3. **Adversarial stress and mutation suite (Python 3.9+, stdlib only, refuses `-O`):**
   ```bash
   python3 verify/stress.py
   ```
   Expected result: exit code `0`, all $4$ stress suites confirmed including $14/14$ corrupted witnesses rejected and `-O` refusal in approximately 0.12 s (archived in `logs/stress.log`).


# AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work. The Lean proofs were checked by the Lean 4.36.0 kernel with standard axioms only, and the finite enumerations use exact integer and finite-field arithmetic. The statements cited from [4], [12], [14] and [15] were read in the versions listed in the references on 2026-12-24; the dated search log is `PRIOR_WORK_SWEEP_2026-12-24.md`.


# References

1. M. Amy and M. Mosca, *T-count optimization and Reed--Muller codes*, IEEE Trans. Inform. Theory 65(8) (2019), 4771--4784, doi:10.1109/TIT.2019.2906374 (`arXiv:1601.07363v2`; theorem numbers of the arXiv version).
2. M. D. Atkinson and N. M. Stephens, *On the maximal multiplicative complexity of a family of bilinear forms*, Linear Algebra Appl. 27 (1979), 1--8, doi:10.1016/0024-3795(79)90026-0.
3. M. R. Bremner and J. Hu, *Canonical forms of small tensors over $\mathbb{F}_2$*, `arXiv:1206.5179v1` (2012).
4. J. Buczyński, E. Postinghel, and F. Rupniewski, *On Strassen's rank additivity for small three-way tensors*, SIAM J. Matrix Anal. Appl. 41(1) (2020), 106--133, doi:10.1137/19M1243099 (`arXiv:1902.06582v2`; theorem numbers are those of arXiv version 2; the journal text was not checked).
5. E. T. Campbell and M. Howard, *Unified framework for magic state distillation and multiqubit gate synthesis with reduced resource cost*, Phys. Rev. A 95 (2017), 022316, doi:10.1103/PhysRevA.95.022316 (`arXiv:1606.01904v5`).
6. J. Edmonds and D. R. Fulkerson, *Transversals and matroid partition*, J. Res. Nat. Bur. Standards Sect. B 69B (1965), 147--153, doi:10.6028/jres.069B.016.
7. L. E. Heyfron and E. T. Campbell, *An efficient quantum compiler that reduces $T$ count*, Quantum Sci. Technol. 4 (2019), 015004 (published online 2018), doi:10.1088/2058-9565/aad604 (`arXiv:1712.01557v3`).
8. J. Ja'Ja' and J. Takche, *On the validity of the direct sum conjecture*, SIAM J. Comput. 15(4) (1986), 1004--1020, doi:10.1137/0215071.
9. K. Khoruzhii, P. Gelß, and S. Pokutta, *3×3×3 and 4×4×4 Tensor Orbits over Finite Fields*, Zenodo dataset, version 1.1 (28 October 2026), doi:10.5281/zenodo.23725762 (first version 10 October 2026, doi:10.5281/zenodo.23286416).
10. M. Lavrauw, A. Pavan, and C. Zanella, *On the rank of $3 \times 3 \times 3$-tensors*, Linear Multilinear Algebra 61(5) (2013), 646--652, doi:10.1080/03081087.2012.701299 (Theorem 1 read in the authors' copy at biblio.ugent.be).
11. A. Lempel, G. Seroussi, and S. Winograd, *On the complexity of multiplication in finite fields*, Theor. Comput. Sci. 22(3) (1983), 285--296, doi:10.1016/0304-3975(83)90108-1.
12. J. Li, *Upper Bounds on the Strassen CP Rank Gap and Symmetric Rank Gap of Third-Order Tensors*, `arXiv:2611.04502v1` (2026).
13. A. R. Mazumder, *Exact $T$-counts of CCZ layers from an isotropy bound*, `arXiv:2610.01024v3` (2026).
14. A. R. Pullagurla, *Removing a rank-one slice along a minimum cover need not lower the rank of a tensor direct sum; deletion-free bounds on savings*, Zenodo preprint, version 2 (23 December 2026), doi:10.5281/zenodo.25571820 (concept doi:10.5281/zenodo.25556155).
15. F. Rupniewski, *Tensor rank of the direct sum of two copies of $2 \times 2$ matrix multiplication tensor is 14*, `arXiv:2209.11040v1` (2022); journal version: *Strassen's rank additivity for small tensors, including tensors of rank less or equal 7*, Linear Algebra Appl. 698 (2024), 448--478, doi:10.1016/j.laa.2024.06.016 (journal text not checked; numbers refer to arXiv version 1).
16. SatoriYoukai, *A counterexample to direct sum additivity for tensor rank over $\mathbb{F}_2$*, GitHub repository <https://github.com/SatoriYoukai/strassen-f2-counterexample> (created 12 December 2026; README read on 24 December 2026; not peer reviewed).
17. X. Song, B. Zheng, and R. Huang, *Maximal rank of $m \times n \times 2$ tensors over arbitrary fields*, SIAM J. Matrix Anal. Appl. 43(2) (2022), 867--881, doi:10.1137/21M1431424 (abstract read; values for finite fields as stated in [23, Theorem 6]).
18. S. Stavrou, *Canonical forms of Order-$k$ ($k = 2, 3, 4$) Symmetric Tensors of Format $3 \times \dots \times 3$ Over Prime Fields*, `arXiv:1302.5005v2` (2013).
19. T. Sumi, M. Miyazaki, and T. Sakata, *About the maximal rank of 3-tensors over the real and the complex number field*, Ann. Inst. Stat. Math. 62 (2010), 807--822, doi:10.1007/s10463-010-0294-5.
20. C. Wang, *Automated lower bounds for bilinear complexity over finite fields*, `arXiv:2603.07280v11` (2026).
21. S. Winograd, *On multiplication of $2 \times 2$ matrices*, Linear Algebra Appl. 4 (1971), 381--388, doi:10.1016/0024-3795(71)90009-7.
22. S. Winograd, *Some bilinear forms whose multiplicative complexity depends on the field of constants*, Math. Systems Theory 10 (1976), 169--180, doi:10.1007/bf01683270.
23. J. Yang, *New results in canonical polyadic decomposition over finite fields*, master's thesis, Massachusetts Institute of Technology, 2025, `arXiv:2505.09824v2`.
24. J. Yang, *Maximal rank of $4 \times 4 \times 4$ and $k \times 4 \times 3$ tensors over $\mathbb{F}_2$*, `arXiv:2609.05648v1` (2026).
