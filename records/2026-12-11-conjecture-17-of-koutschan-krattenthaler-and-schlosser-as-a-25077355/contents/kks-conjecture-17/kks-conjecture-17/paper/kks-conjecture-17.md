---
title: "Conjecture 17 of Koutschan, Krattenthaler and Schlosser as a corollary of the proof of their Theorem 15: the recurrence for the polynomial factor in their Theorem 16 (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "11 December 2026 · doi:10.5281/zenodo.25077355 · Preprint, not peer reviewed"
geometry: margin=25mm
fontsize: 11pt
colorlinks: true
---

# Abstract

Koutschan, Krattenthaler and Schlosser proved that $\det_{0\le i,j<n}\bigl(4^i\binom{x+i+2j+3}{2j+3}+\binom{x-i+2j+3}{2j+3}\bigr)$ is an explicit product of linear factors times a monic polynomial $\mathrm{Pol}_n(x)$ of degree $2n-2$ (their Theorem 16), and conjectured a third-order recurrence in $n$ for $\mathrm{Pol}_n(x)$ (their Conjecture 17). We show that this recurrence follows from the same authors' computer proof of their Theorem 15, the evaluation of $\det_{0\le i,j<n}\bigl(4^i\binom{x+i+2j+1}{2j+1}+\binom{x-i+2j+1}{2j+1}\bigr)$. That proof establishes three recurrences for the normalized cofactors of the matrix of Theorem 15, published in the authors' electronic material. The polynomial $\mathrm{Pol}_n(x)$ is a rescaled first-column cofactor of that matrix. Specializing two of the three recurrences to the first column and eliminating the second-column cofactor gives the recurrence of Conjecture 17 for every $n\ge1$. We did not re-run the authors' creative-telescoping certificates: the result is a corollary of their published proof, and it is computer-assisted to the extent that proof is. The same route was recorded earlier, as a conditional result, in a public note of the trureturing project (22 October 2026), which left open whether the cofactor recurrences hold for all sizes; the point made here is that this is what the published proof of Theorem 15 provides. Exact computations with the attached programs confirm the recurrence directly from the determinants for $n\le8$ and the cofactor relations for sizes up to 14. This preprint is not peer reviewed.

# 1. Introduction and prior work

Throughout, $\binom{\alpha}{p}=\alpha(\alpha-1)\cdots(\alpha-p+1)/p!$ for $p\ge0$ and $\binom{\alpha}{p}=0$ for $p<0$, and $(\alpha)_p=\alpha(\alpha+1)\cdots(\alpha+p-1)$; these are the conventions of [KKS]. Section, theorem and equation numbers of [KKS] refer to the arXiv version v1.

**The statements.** Theorem 15 of [KKS] states that for all $n\ge1$
$$\det_{0\le i,j\le n-1}\Bigl(4^i\tbinom{x+i+2j+1}{2j+1}+\tbinom{x-i+2j+1}{2j+1}\Bigr)
=2^{\binom{n+1}{2}+1}3^{\binom n2}\prod_{i=1}^{n}\frac{i!}{(2i)!}\prod_{i=0}^{n-1}(x+3i+1)_{n-i}. \tag{8.9}$$
Theorem 16 of [KKS] states that for all $n\ge1$
$$\det_{0\le i,j\le n-1}\Bigl(4^i\tbinom{x+i+2j+3}{2j+3}+\tbinom{x-i+2j+3}{2j+3}\Bigr)
=\Bigl(2\cdot6^{\binom n2}\prod_{i=0}^{n-1}\frac{i!}{(2i+3)!}\Bigr)\Bigl((x+2)(x+3)\prod_{i=0}^{n-1}(x+3i+1)_{n-i}\Bigr)\,\mathrm{Pol}_n(x), \tag{8.10}$$
where $\mathrm{Pol}_n(x)$ is a monic polynomial in $x$ of degree $2n-2$. Conjecture 17 of [KKS] states that
$$\begin{aligned}
&3\,\mathrm{Pol}_{n+3}(x)-2\bigl(18n^2+9nx+72n-3x^2-3x+49\bigr)\mathrm{Pol}_{n+2}(x)\\
&\quad+\bigl(135n^4+108n^3x+810n^3-54n^2x^2+108n^2x+1395n^2-52nx^3-510nx^2\\
&\qquad-1100nx+120n-9x^4-152x^3-855x^2-1780x-1020\bigr)\mathrm{Pol}_{n+1}(x)\\
&\quad-6(n+1)(n-x-2)(n+x+2)(3n+x+3)(3n+x+5)(3n+x+7)\,\mathrm{Pol}_n(x)=0
\end{aligned} \tag{C17}$$
with $\mathrm{Pol}_1(x)=1$, $\mathrm{Pol}_2(x)=\tfrac13(3x^2+31x+60)$ and $\mathrm{Pol}_3(x)=\tfrac19(9x^4+234x^3+2061x^2+6956x+7680)$. In [KKS, §8] the authors write that Theorem 16 does not seem suitable for the holonomic Ansatz and that they can only provide a conjectural recurrence for the remaining factor; in [KKS, §11] the description of this polynomial factor is listed as an open problem.

**How Theorem 15 is proved in [KKS].** The proof is by the holonomic Ansatz [KKS, §2]. For a family of matrices $A_n=(a_{i,j})_{0\le i,j<n}$ one considers the normalized cofactors $c_{n,j}=(-1)^{n-1+j}M_{n-1,j}/M_{n-1,n-1}$, where $M_{i,j}$ is the $(i,j)$ minor of $A_n$ [KKS, (2.1)]. One guesses linear recurrences with polynomial coefficients for $c_{n,j}$ and then proves, by creative telescoping, that the sequence defined by these recurrences and finitely many initial values satisfies the identities (H1) and (H2) of [KKS, §2]. Since (H1) and (H2) define $c_{n,j}$ uniquely, "it follows that the guessed recurrences are correct" [KKS, §2], that is, they hold for the actual normalized cofactors for all $n\ge1$ and $0\le j<n$. For Theorem 15 the proof in [KKS] says that it is analogous to that of Theorem 14, which is by the holonomic Ansatz with details in the electronic material [KKS-EM]. The section "detx41: Variations III (Theorem 15)" of the notebook in [KKS-EM] contains the three guessed recurrences (the file `detx41/annc.m`) and the proofs of (H1), (H2) and (H3) for them.

**Earlier work on Conjecture 17.** We found no proof of Conjecture 17. Chen, Chern and Yoshida [CCY] prove two other conjectured evaluations of [KKS], equations (10.8) and (10.9) of its Conjecture 23, and do not treat Conjecture 17. A public note of the trureturing project [TR-20468], dated 22 October 2026, records an attempt on Conjecture 17. It reports the three initial polynomials, agreement of the recurrence for indices 1 to 9, and "an all-index conditional elimination from supplementary cofactor operators", and it concludes that the conjecture remains unresolved because the premise "that those operators annihilate the actual normalized cofactors for every index" was not established. The note does not display the elimination, so we cannot say whether it is the same computation as in Section 3, but the route is the same. The Lean4Human project lists Conjecture 17 as an open problem, posted on 8 December 2026, with no proof submitted [L4H]. What this note adds to [TR-20468] is the observation in the previous paragraph, that the missing premise is a consequence of the published proof of Theorem 15, together with the elimination written out. The trureturing note takes the opposite view of the same evidence, that stored notebook outputs do not establish the premise; a reader who does not accept the computer proof of Theorem 15 in [KKS] should regard the result below as conditional on that proof.

**Search statement.** We searched arXiv, OpenAlex (including the seven works it lists as citing [KKS], and later works of its first author), Zenodo, GitHub (repositories, code, issues and pull requests) and the web, on 11 December 2026, for the conjecture's label and for the determinant and the recurrence in words. We also read, in a browser on the same day, the entry for this conjecture in the MathDB problem list (mathdb.com, problem 361522), which showed no posted solution. This is not a claim of priority.

# 2. Result

**Lemma 1 (from [KKS]; not re-proved here).** Let $A_m(x)$ be the $m\times m$ matrix of (8.9) and let $c_{m,j}$, $m\ge1$, $0\le j<m$, be its normalized cofactors [KKS, (2.1)], as elements of $\mathbb Q(x)$. Each of the three recurrence operators in the file `detx41/annc.m` of [KKS-EM] annihilates $c_{m,j}$: the corresponding recurrence holds at every index $(m,j)$ for which all the indices $(m',j')$ occurring in it satisfy $0\le j'<m'$.

This is the statement that the guessed recurrences are correct, which the proof of Theorem 15 in [KKS] establishes as described in Section 1. We use it as published. We did not re-run the creative-telescoping certificates of [KKS-EM], and we did not check the uniqueness argument beyond reading it.

**Theorem 2 (given Lemma 1).** For every integer $n\ge1$ the recurrence (C17) holds as an identity of polynomials in $x$, and $\mathrm{Pol}_1$, $\mathrm{Pol}_2$, $\mathrm{Pol}_3$ have the values stated in Conjecture 17.

Theorem 2 is Conjecture 17 of [KKS]. Its proof uses Lemma 1, so it is a corollary of the computer proof of Theorem 15 in [KKS], not of the statement of Theorem 15 alone and not an independent proof.

# 3. Proof

## 3.1 The first cofactor

Write $D_n(x)$ for the matrix in (8.10). Removing the last row and the first column of $A_{n+1}(x)$ gives $D_n(x)$: the entry of $A_{n+1}$ in row $i$ and column $j+1$ is $4^i\binom{x+i+2j+3}{2j+3}+\binom{x-i+2j+3}{2j+3}$. Hence, by the definition of the normalized cofactors,
$$c_{n+1,0}=(-1)^n\frac{\det D_n}{\det A_n}
=\frac{(-1)^n(x+2)(x+3)}{(2n+1)!}\,\mathrm{Pol}_n(x). \tag{1}$$
For the second equality, the factor $\prod_{i=0}^{n-1}(x+3i+1)_{n-i}$ cancels between (8.9) and (8.10), and the remaining constant ratio, apart from $(x+2)(x+3)$, is
$$\frac{2\cdot6^{\binom n2}\prod_{i=0}^{n-1}\frac{i!}{(2i+3)!}}{2^{\binom{n+1}{2}+1}3^{\binom n2}\prod_{i=1}^{n}\frac{i!}{(2i)!}}
=2^{-n}\prod_{i=1}^n\frac{(i-1)!\,(2i)!}{i!\,(2i+1)!}
=2^{-n}\prod_{i=1}^n\frac{1}{i\,(2i+1)}=\frac{1}{(2n+1)!}.$$
The division is in $\mathbb Q(x)$, where the product in (8.9) is nonzero.

## 3.2 Two cofactor relations in the first column

For $m\ge2$ put
$$w_m=\frac{(-1)^{m-1}(2m-1)!}{(x+2)(x+3)},\qquad
Y_m=w_m\,c_{m,0},\qquad Z_m=w_m\,(x+2)(2x+3)\,c_{m,1}.$$
By (1), $Y_m=\mathrm{Pol}_{m-1}(x)$. Define
$$\begin{aligned}
T&=3x+22,\\
U_m&=T\,m(m-1)+(x+2)(x+4)(x+5),\\
V_m&=27m^2+18mx+9m+3x^2+21x+62,\\
W_m&=27m^4+27m^3x-27m^3+9m^2x^2+27m^2x+120m^2\\
 &\qquad+mx^3-3mx^2-49mx-126m+3x^3+33x^2+114x+120,\\
G_m&=(x+5-m)(m+x+4),\qquad H_m=(x+4-m)(x+5-m).
\end{aligned}$$
The file `detx41/annc.m` contains three operators in the shifts $S_m$ and $S_j$; in the notebook they have the supports $\{S_j^2,S_m,S_j,1\}$, $\{S_mS_j,S_m,S_j,1\}$ and $\{S_m^2,S_m,S_j,1\}$ (the notebook writes $n$ for $m$). Take the second and the third operator at $j=0$. The second relates $c_{m+1,1}$, $c_{m+1,0}$, $c_{m,1}$, $c_{m,0}$; the third relates $c_{m+2,0}$, $c_{m+1,0}$, $c_{m,1}$, $c_{m,0}$. For $m\ge2$ all these indices satisfy $0\le j'<m'$, so Lemma 1 applies. After cancelling common factors and using $w_{m+1}=-2m(2m+1)\,w_m$, the two specializations read
$$\begin{aligned}
Z_{m+1}&=-3G_mZ_m-3T\,Y_{m+1}+9U_mY_m,\\
3Y_{m+2}&=V_mY_{m+1}+2H_mZ_m-2W_mY_m .
\end{aligned}\tag{2}$$
The leading coefficients of the two specialized operators, before cancellation, are
$$54m(2m+1)(x+2)(x+3)^2(2x+3)\qquad\text{and}\qquad 972m(m+1)^2(2m+1)(2m+3)(x+2)(x+3)^2(2x+3),$$
which are nonzero in $\mathbb Q(x)$ for every $m\ge2$, so the cancellation is legitimate. The program `conjecture_17_check.py` reads the operators from the authors' file, restricts them to $j=0$, and asserts that the result is (2) with these leading coefficients.

## 3.3 Elimination

Put $J_m=(x+3-m)(m+x+4)$. Then $H_{m+1}G_m=J_mH_m$. Use the second relation in (2) at $m+1$, substitute the first relation for $Z_{m+1}$, and use the second relation at $m$ to remove $2H_mZ_m$:
$$\begin{aligned}
3Y_{m+3}={}&(V_{m+1}-9J_m)\,Y_{m+2}\\
&+(3J_mV_m-6T\,H_{m+1}-2W_{m+1})\,Y_{m+1}\\
&+(-6J_mW_m+18U_mH_{m+1})\,Y_m .
\end{aligned}\tag{3}$$
In detail, $3Y_{m+3}=V_{m+1}Y_{m+2}+2H_{m+1}Z_{m+1}-2W_{m+1}Y_{m+1}$, and $2H_{m+1}Z_{m+1}=-6J_mH_mZ_m-6T\,H_{m+1}Y_{m+1}+18U_mH_{m+1}Y_m$, while $2H_mZ_m=3Y_{m+2}-V_mY_{m+1}+2W_mY_m$. No division by $H_m$ occurs. The last coefficient factors as
$$-6m(3m+x)(x+3-m)(m+x+1)(3m+x+2)(3m+x+4).$$
Relation (3) holds for $m\ge2$. Substituting $m=n+1$ and $Y_m=\mathrm{Pol}_{m-1}(x)$ gives, for every $n\ge1$,
$$\begin{aligned}
3\,\mathrm{Pol}_{n+3}={}&(V_{n+2}-9J_{n+1})\,\mathrm{Pol}_{n+2}
+(3J_{n+1}V_{n+1}-6T\,H_{n+2}-2W_{n+2})\,\mathrm{Pol}_{n+1}\\
&+(-6J_{n+1}W_{n+1}+18U_{n+1}H_{n+2})\,\mathrm{Pol}_n,
\end{aligned}$$
and the three coefficients are equal, as polynomials in $n$ and $x$, to the three coefficients of (C17) moved to the right-hand side. This last comparison is a polynomial identity in two variables; the program `conjecture_17_check.py` asserts it after expansion. The identity (3) holds in $\mathbb Q(x)$. Since each $\mathrm{Pol}_n$ is a polynomial by Theorem 16 of [KKS], it holds as an identity of polynomials, and therefore at every value of $x$.

## 3.4 Initial values

Direct evaluation of the determinants in (8.10) for $n=1,2,3$, divided by the prefactor, gives the three polynomials stated in Conjecture 17 (checked symbolically by `conjecture_17_check.py` and at integer points by `check_conjecture17_statement.py`). Since the leading coefficient of the recurrence is the constant $3$, these values and (C17) determine the sequence. This proves Theorem 2.

# 4. Verification

The elimination in Section 3 is elementary algebra with polynomials in $m$ and $x$; the two expansions it needs were carried out by computer. The archive published with this preprint contains three programs. They use exact integer and rational arithmetic and symbolic algebra, with no floating point. Every line that reports agreement is printed after the corresponding check has passed; a failed check stops the program with a nonzero exit status. They do not check Lemma 1 for all sizes; that rests on [KKS]. Run `bash reproduce.sh`, or `bash reproduce.sh PATH` with the path of the authors' file `detx41/annc.m` to include the comparison with it; the expected last line is `=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ===`.

- `verify/check_conjecture17_statement.py` (Python standard library only). For $1\le n\le8$ it computes $\mathrm{Pol}_n(x)$ from the determinants in (8.10) at $2n+7$ integer points and checks (C17) there. For fixed $n$ the left-hand side of (C17) is a polynomial in $x$ of degree at most $2n+4$, so this proves (C17) for these eight values of $n$ without Lemma 1. It checks the three initial polynomials in the same way. A recurrence with the constant 1020 replaced by 1021 is rejected in 9 of 9 evaluations. Runtime: under one second.
- `verify/check_cofactor_relations.py` (Python standard library only). It computes the actual normalized cofactors $c_{m,0}$ and $c_{m,1}$ of the matrices of (8.9) from their definition for $1\le m\le14$ at the integer points $x=1,\dots,6$, and checks relation (1) for $1\le n\le 13$ and the two relations (2) for $2\le m\le12$ at those points (78 and 132 evaluations). It does not use the authors' file. Deliberately altered versions of both relations are rejected. Runtime: under one second.
- `verify/conjecture_17_check.py` (needs SymPy). It asserts that the three coefficients of (3) at $m=n+1$ equal those of (C17) as polynomials; it checks the three initial polynomials symbolically and compares the determinants of (8.10) with the values predicted by (C17) for $1\le n\le16$ at six positive integer values of $x$ (96 comparisons); and, when given the authors' file with the option `--annc`, it asserts that the $j=0$ restrictions of the second and third operators are the relations (2). The authors' file is not included in the archive, because its licence is not stated. It is the file `detx41/annc.m` in `http://www.koutschan.de/data/det3/detx41.zip`; the SHA-256 of the archive we used is given in the README, and the program checks the SHA-256 of the extracted file. Runtime: about one second.

Runtimes were measured on an Apple M5 Max (one thread) with Python 3.9.6 and SymPy 1.14.0. The log of a run, including the comparison with the authors' file, is in the archive under `logs/`.

# 5. Scope and limits

- The result depends on Lemma 1, which is part of the computer proof of Theorem 15 in [KKS]. We did not re-run the creative-telescoping certificates of that proof, and we cannot run the authors' Mathematica notebook. Without Lemma 1, what is established here is the recurrence for $n\le8$, and the relations (1) and (2) at the tested sizes and points.
- The same route was recorded earlier in [TR-20468] as a conditional result; that note does not display its elimination, and it does not regard the premise as established.
- The statements of [KKS] were read in the arXiv version v1. The journal version was not available to us and was not compared. The notebook in [KKS-EM] was read through the text of its PDF printout `Determinants.pdf`; the operators were read from `detx41/annc.m`.
- The result has not been formalised in a proof assistant and has not been checked by a specialist. An earlier internal note with the same derivation, and then this text, were each reviewed by a separate AI system that was given the files and not the author's conclusions.
- The authors' file `annc.m` is third-party material without a stated licence and is not redistributed.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work. The derivation was found and written with OpenAI Codex, and it was reviewed and prepared for release with Anthropic Claude.

# References

- [KKS] C. Koutschan, C. Krattenthaler and M. J. Schlosser, Determinant evaluations inspired by Di Francesco's determinant for twenty-vertex configurations, J. Symbolic Comput. 127 (2025), 102352, doi:10.1016/j.jsc.2024.102352; arXiv:2401.08481v1.
- [KKS-EM] C. Koutschan, Electronic material accompanying the article "Determinant evaluations inspired by Di Francesco's determinant for twenty-vertex configurations", 2024, http://www.koutschan.de/data/det3/ (reference [12] of [KKS]). Files used: `Determinants.pdf`, `detx41.zip`. Read on 11 December 2026.
- [CCY] Q. Chen, S. Chern and A. Yoshida, Domino tilings, nonintersecting lattice paths and subclasses of Koutschan–Krattenthaler–Schlosser determinants, J. Combin. Theory Ser. A 221 (2026), 106159, doi:10.1016/j.jcta.2026.106159; arXiv:2507.15665v2.
- [TR-20468] The Omega Institute contributors, trureturing, GitHub repository, issue 20468, "Open problem preregistration: whole KKS Conjecture17 polynomial-factor recurrence (arXiv2401.08481)", opened 22 October 2026. Read on 11 December 2026 at <https://github.com/the-omega-institute/trureturing/issues/20468>.
- [L4H] Lean4Human, GitHub organisation, https://github.com/lean4human: its [problem repository for the polynomial-factor recurrence of [KKS]](https://github.com/lean4human/L4H-20261208-105913-CF9C-KoutschanKrattenthalerSchlosserPolynomialFactorRecurrence), created 8 December 2026. Read on 11 December 2026.
