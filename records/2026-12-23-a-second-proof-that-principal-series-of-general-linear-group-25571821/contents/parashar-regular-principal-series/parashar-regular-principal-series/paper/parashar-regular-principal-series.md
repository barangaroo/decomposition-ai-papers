---
title: "A second proof that principal series of general linear groups over finite local principal ideal rings have exactly one regular constituent"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · v2 · doi:10.5281/zenodo.25571821 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usetikzlibrary{arrows.meta}
 - \setlength{\emergencystretch}{3em}
 - \hfuzz=0.5pt
---

# Abstract

Let $\mathcal{O}$ be the ring of integers of a non-Archimedean local field with uniformizer $\varpi$ and finite residue field $\mathbb{F}_q$, let $\ell \ge 2$ and $n \ge 2$, let $G = \mathrm{GL}_n(\mathcal{O}/(\varpi^\ell))$ with upper-triangular subgroup $B$, and let $I(\chi) = \mathrm{Ind}_B^G(\chi)$ for a character $\chi = \chi_1 \otimes \cdots \otimes \chi_n$ of the diagonal torus. Then $I(\chi)$ contains exactly one irreducible regular constituent, it occurs with multiplicity one, and its dimension is $q^{(\ell-1)\binom{n}{2}-(n-d)}(q-1)^{n-d}[n]!_q$, where $d$ is the number of distinct restrictions $\chi_i|_{1+\varpi^{\ell-1}\mathcal{O}}$. Consequently $I(\chi)$ is irreducible if and only if $d = n$. These are Conjecture 1.3 of Parashar (arXiv:2611.35876v1) and Conjecture 1.1 of Dagar (arXiv:2610.15762v1).

**This result is not new.** It was first proved, with the same construction and the same dimension formula, by Cinna Davis in pull request #1290 to the public GitHub repository github.com/1337isnot1337/solved-conjectures, merged on 8 December 2026, 15:16 UTC [Dav26]. That write-up states the irreducibility of $I(\chi)$ when $d = n$; the converse follows from its dimension formula by the comparison of dimensions used for Corollary 2 below. The present note is a second proof. By the author's account it was written without knowledge of [Dav26], which we found on 9 December 2026; the archive contains no dated evidence of this. Its argument differs from [Dav26] at two steps. Multiplicity one is obtained by computing $\mathrm{Hom}_G(\mathrm{Ind}_C^G\sigma, I(\chi))$ over the double cosets $C\backslash G/B$; this is Parashar's argument for $n = 3$, $\ell = 2$ [Par26, proof of Theorem 6.8], carried to general $n$ and $\ell$, whereas [Dav26] computes the dimension of the regular part of $I(\chi)$ and compares. For odd $\ell$, irreducibility on the inertia group rests on the fact that the upper-triangular matrices form a Lagrangian subspace for the relevant alternating form; we prove this by a dimension count, and the property itself is Hill's result [Hil95, Lemma 4.5], as summarized in [Sta17, Section 5]. We also relate the construction to work of Shintani, Hill, Crisp–Meir–Onn and Stasinski–Stevens, state the irreducibility criterion in both directions, and give separate exact computer checks on finite groups of order up to $393{,}216$. The proofs are on paper and have not been formalized; the computations cover finite instances only. Preprint, not peer reviewed.

# 1. Introduction and prior work

Let $\mathcal{O}$ be the ring of integers of a non-Archimedean local field with uniformizer $\varpi$ and finite residue field $\mathbb{F}_q = \mathcal{O}/(\varpi)$ of cardinality $q$. For an integer $\ell \ge 2$, write $\mathcal{O}_\ell := \mathcal{O}/(\varpi^\ell)$. The arguments below apply verbatim to any finite local principal ideal ring $\mathcal{O}_\ell$ of length $\ell \ge 2$ with maximal ideal $(\varpi)$ and residue field $\mathbb{F}_q$, covering both mixed characteristic (such as $\mathbb{Z}/p^\ell\mathbb{Z}$) and equal characteristic (such as $\mathbb{F}_q[t]/(t^\ell)$) in arbitrary residue characteristic $p$.

Let $G := \mathrm{GL}_n(\mathcal{O}_\ell)$ ($n \ge 2$), let $B = TU \le G$ be the Borel subgroup of upper-triangular matrices with diagonal torus $T$ and upper-unitriangular unipotent radical $U$, and for $1 \le j \le \ell$ let
$$K_\ell^j := \ker\bigl(\mathrm{GL}_n(\mathcal{O}_\ell) \twoheadrightarrow \mathrm{GL}_n(\mathcal{O}_j)\bigr) = I_n + \varpi^j M_n(\mathcal{O}_\ell)$$
be the $j$-th principal congruence subgroup (with $K_\ell^\ell = \{I_n\}$). Given characters $\chi_1, \dots, \chi_n : \mathcal{O}_\ell^\times \to \mathbb{C}^\times$, let $\chi := \chi_1 \otimes \cdots \otimes \chi_n$ be the corresponding character of $T$, inflated to $B$ via $B \twoheadrightarrow B/U \cong T$, and let $I(\chi) := \mathrm{Ind}_B^G(\chi)$ be the principal series representation.

Fix an additive character $\psi : (\mathcal{O}_\ell, +) \to \mathbb{C}^\times$ that is nontrivial on $\varpi^{\ell - 1}\mathcal{O}_\ell$. Every character of the abelian normal subgroup $K_\ell^{\ell - 1} \cong (M_n(\mathbb{F}_q), +)$ has the unique form
$$\phi_x(I_n + \varpi^{\ell - 1} Y) = \psi\bigl(\varpi^{\ell - 1} \operatorname{tr}(x Y)\bigr), \qquad x \in M_n(\mathbb{F}_q).$$
Following Definition 2.1 of Parashar [Par26], a matrix $x \in M_n(\mathbb{F}_q)$ is *regular* if its minimal polynomial equals its characteristic polynomial, and an irreducible complex representation $\pi$ of $G$ is *regular* if its restriction $\pi|_{K_\ell^{\ell - 1}}$ contains a character $\phi_x$ with $x$ regular.

**The two conjectures.** Two conjectures about $I(\chi)$ for general $n \ge 2$ and $\ell \ge 2$ were stated in late 2026:

1. **Parashar [Par26, Conjecture 1.3]:** for all $n \ge 2$, $\ell \ge 2$ and every character $\chi$ of $T$, $I(\chi)$ contains exactly one irreducible regular representation, and it occurs with multiplicity one. Parashar notes, in the remark after [Par26, Theorem 1.1] (Casselman's decomposition [Cas73]), that this holds for $n = 2$, and proves the case $n = 3$, $\ell = 2$ [Par26, Theorem B and Theorem 6.8], with the dimension of the regular constituent in [Par26, Corollary 6.9].
2. **Dagar [Dag26, Conjecture 1.1]:** for all $n \ge 2$, $\ell \ge 2$, $I(\chi)$ is irreducible if and only if the restrictions $\chi_1|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}, \dots, \chi_n|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}$ are pairwise distinct. Dagar cites the case $n = 2$ to his joint work with Verma and proves the case $n = 3$ [Dag26, Theorem 3.1].

**The earlier proof.** Both conjectures had been proved for all $n \ge 2$ and $\ell \ge 2$ before this note was written. Pull request #1290 to the public repository github.com/1337isnot1337/solved-conjectures, by Cinna Davis (GitHub user 1337isnot1337), was opened on 8 December 2026, 15:01 UTC and merged on 8 December 2026, 15:16 UTC (merge commit `2d78bafe10f8`); its proof is the file `results/parashar-gln-regular-principal-series/PROOF.md` [Dav26]. It proves Parashar's Conjecture 1.3 for every finite commutative local principal ideal ring of length $\ell \ge 2$, residue characteristic $2$ included. It constructs the regular constituent as $\rho_\chi = \mathrm{Ind}_H^G \mu_\chi$ with the same upper-triangular matrix $\beta$ (diagonal determined by $\chi$, superdiagonal entries $1$), the same subgroup $H = A^\times (B \cap K_\ell^{\lfloor \ell/2 \rfloor}) K_\ell^{\lceil \ell/2 \rceil}$ and the same character $\mu_\chi(bk) = \chi(b)\psi_\beta(k)$ as Theorem 1 below, and it proves the same dimension formula. It states that $I(\chi)$ is irreducible when the restrictions are pairwise distinct. The converse direction of Dagar's conjecture follows from that dimension formula exactly as in our proof of Corollary 2. Section 4 compares the two proofs step by step.

**What this note is.** By the author's account, the proof below was written on 8 December 2026 without knowledge of [Dav26]; our prior-work search that day did not find it, and we found it on 9 December 2026 while preparing this record. This archive contains no dated record that would let a reader check this account, and [Dav26] was public from 15:01 UTC on 8 December 2026. The result belongs to [Dav26], which was public first, and we make no claim of priority for any statement here. We publish this note as a second proof, by a partly different argument, of a result first proved in [Dav26]. Section 4 lists what it shares with [Dav26] and with Parashar's proof for $\mathrm{GL}_3(\mathcal{O}_2)$, and what it adds.

**Related work.** Regular-element centralizers and companion conjugacy over $\mathcal{O}_r$ (Lemma 2 below) go back to Hill [Hil95, Theorem 3.6] (as summarized in Stasinski [Sta17, Section 4]). For even $\ell$, the representation $\mathrm{Ind}_H^G(\tilde{\rho})$ of Theorem 1 is an instance of Shintani's construction of regular representations [Shi68, Section 2, Theorem 2], rediscovered by Hill [Hil95, Theorem 4.1] (both as summarized in [Sta17, Section 4]). For odd $\ell = 2r + 1$ and upper-triangular split regular matrices, the maximal isotropy (Lagrangian) property of $\mathfrak{b}(\mathbb{F}_q)$ in $K_\ell^r / K_\ell^{r+1}$ used in Lemma 4 is due to Hill [Hil95, Lemma 4.5] (as summarized in [Sta17, Section 5]). As pointed out by Takase [Tak16] and Stasinski [Sta17, Section 5], Hill's construction of all split regular representations in [Hil95, Theorem 4.6] does not exhaust the non-semisimple split regular representations and has a gap in asserting the existence of an extension of $\psi_\beta$ to $C_G(\beta) H_\beta$. In a principal series the character $\chi|_{C \cap B}$ supplies an explicit one-dimensional extension $\tilde{\rho}(bk) = \chi(b)\psi_{\beta_0}(k)$ on $H = (C \cap B) K_\ell^m$ directly, so Hill's Theorem 4.6 is not needed. This device and the choice of $\beta_0$ are Parashar's for $\mathrm{GL}_3(\mathcal{O}_2)$ [Par26, Section 6.1]; [Dav26] and the present note both use them for all $n$ and $\ell$. The multiplicity-one argument of Section 3.4 is also Parashar's: his proof of [Par26, Theorem 6.8] computes $\mathrm{Hom}_G$ from the induced character into $I(\chi)$ over the double cosets of the inertia group and $B$, rules out every non-identity double coset because conjugating $\beta$ to upper-triangular form with diagonal $(c_1, c_2, c_3)$ forces the conjugator into $B(\mathbb{F}_q)$, and shows that every regular constituent lies over the orbit of $\psi_\beta$ by restricting $I(\chi)$ to the congruence kernel. Section 3.4 carries this argument to general $n$ and $\ell$, with the orbit step done at level $\mathcal{O}_r$ through Lemma 2(2) and the coset step through Lemma 3(3), which is [Dav26, Lemma 3(1)]. For $d = n$, Crisp, Meir and Onn [CMO21, Section 1 and Theorem 1] (building on [CMO19]) construct a quotient $\mathrm{i}(\chi)$ of $I(\chi)$ that is irreducible and split-semisimple regular; combined with the dimension formula for split-semisimple regular representations (see Stasinski–Stevens [SS17, Theorem 4.10 and Section 5]), this gives the "if" direction of Dagar's conjecture, but not the "only if" direction or the non-semisimple regular constituents that occur when $d < n$.

**Prior-work search.** By the author's account (the log of that search is not archived), on 8 December 2026 we searched arXiv, OpenAlex (including the works citing [Par26], [Dag26] and [SS17]) and Zenodo. These channels do not index GitHub pull requests, and that search did not find [Dav26]. On 23 December 2026 we searched arXiv, Zenodo and DataCite, GitHub (pull requests, issues and code, by hand, after the automated repository search had missed [Dav26]) and the web; the log is archived as `PRIOR_WORK_SWEEP_2026-12-23.md`. On that date every zbMATH Open query timed out and OpenAlex was rate limited, so the lists headed "OpenAlex" in that log are keyword matches from a Crossref fallback, not citation searches. Apart from [Dav26], we found no other proof of either conjecture for general $n$ and $\ell$. This is not a claim of priority.

Figure 1 shows the matrix $\beta_0$ and how the lemmas of Section 3 feed the theorem, with the two steps at which [Dav26] argues differently marked. Table 1 lists the known results.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Left (schematic, $n = 4$): the matrix $\beta_0$ of Theorem 1, with diagonal $(a_1, \dots, a_4)$ determined by $\chi$ and superdiagonal entries $1$; shaded cells are the upper-triangular positions. Right: map of the proof in Section 3. Solid arrows show which lemma is used where. The multiplicity-one argument (Lemma 3 into Theorem 1(3)) is Parashar's argument for $n = 3$, $\ell = 2$ [Par26, proof of Theorem 6.8], carried to general $n$ and $\ell$; Lemma 3(3) is [Dav26, Lemma 3(1)]. The dashed box and arrows mark the two steps at which [Dav26] argues differently (Section 4). Drawn by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

: Known results on the regular constituent and the irreducibility of $I(\chi) = \mathrm{Ind}_B^{\mathrm{GL}_n(\mathcal{O}_\ell)}\chi$. Here $d$ is the number of distinct restrictions $\chi_i|_{1+\varpi^{\ell-1}\mathcal{O}_\ell}$.

| Source | Setting | Statement |
|---|---|---|
| Casselman [Cas73], as summarized in [Par26, Thm. 1.1] and the remark after it | $n = 2$, all $\ell$ | Decomposition of $I(\chi)$ with dimensions for $\chi_1 \ne \chi_2$; exactly one regular constituent, multiplicity one (remark) |
| Parashar [Par26, Thm. B, Thm. 6.8, Cor. 6.9] | $n = 3$, $\ell = 2$ | Exactly one regular constituent, multiplicity one, its dimension |
| Dagar [Dag26, Thm. 3.1] | $n = 3$, all $\ell \ge 2$ | $I(\chi)$ irreducible iff $d = 3$ |
| Crisp–Meir–Onn [CMO21] with [SS17] | all $n, \ell$; $d = n$ | Irreducible quotient $\mathrm{i}(\chi)$ of $I(\chi)$ when $d = n$; with the dimension count of Section 1, $I(\chi)$ is irreducible |
| Davis [Dav26] (GitHub, merged 8 Dec. 2026) | all $n, \ell \ge 2$; finite local PIRs | Exactly one regular constituent, multiplicity one, dimension formula; irreducible when $d = n$ |
| This note (second proof) | all $n, \ell \ge 2$; finite local PIRs | Same statements; irreducible iff $d = n$ stated in both directions |

# 2. Results

**Theorem 1 (Parashar's Conjecture 1.3 with the dimension of the regular constituent; first proved in [Dav26]).**
Let $n \ge 2$ and $\ell \ge 2$, let $G = \mathrm{GL}_n(\mathcal{O}_\ell)$, and let $\chi = \chi_1 \otimes \cdots \otimes \chi_n$ be any complex character of the diagonal torus $T$, inflated to the upper-triangular Borel subgroup $B = TU$. Set $r := \lfloor \ell/2 \rfloor$ and $m := \lceil \ell/2 \rceil = \ell - r$, and let $a = (a_1, \dots, a_n) \in \mathcal{O}_r^n$ be the unique tuple satisfying
$$\chi_i(1 + \varpi^m y) = \psi(\varpi^m a_i y) \qquad \text{for all } y \in \mathcal{O}_r \text{ and } 1 \le i \le n.$$
Let $\beta_0 \in M_n(\mathcal{O}_r)$ be the upper-triangular matrix with diagonal entries $(a_1, \dots, a_n)$, superdiagonal entries $(\beta_0)_{i, i+1} = 1$ ($1 \le i \le n - 1$), and all other entries $0$. Let $\psi_{\beta_0} \in \widehat{K_\ell^m}$ be the character $\psi_{\beta_0}(I_n + \varpi^m \widetilde{Y}) = \psi(\varpi^m \operatorname{tr}(\widetilde{\beta}_0 \widetilde{Y}))$, let $C := C_G(\psi_{\beta_0})$ be its inertia group in $G$, and let $H := (C \cap B) \cdot K_\ell^m \le C$. Then:

1. The formula $\tilde{\rho}(bk) := \chi(b)\,\psi_{\beta_0}(k)$ ($b \in C \cap B$, $k \in K_\ell^m$) defines a one-dimensional character $\tilde{\rho} : H \to \mathbb{C}^\times$.
2. The induced representation $\pi_{\mathrm{reg}}(\chi) := \mathrm{Ind}_H^G(\tilde{\rho})$ is an irreducible regular representation of $G$.
3. $\pi_{\mathrm{reg}}(\chi)$ occurs in $I(\chi) = \mathrm{Ind}_B^G(\chi)$ with multiplicity $1$, and no other irreducible regular representation of $G$ occurs in $I(\chi)$.
4. Let $d := \#\{\chi_1|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}, \dots, \chi_n|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}\} \in \{1, \dots, n\}$. Then
$$\dim \pi_{\mathrm{reg}}(\chi) = q^{(\ell - 1)\binom{n}{2} - (n - d)} (q - 1)^{n - d} [n]!_q, \qquad \text{where } [n]!_q := \prod_{j=1}^n \frac{q^j - 1}{q - 1}.$$

**Corollary 2 (Dagar's Conjecture 1.1; the "if" direction is stated in [Dav26] and the "only if" direction follows from its dimension formula).**
For all $n \ge 2$, $\ell \ge 2$, and every character $\chi = \chi_1 \otimes \cdots \otimes \chi_n$ of $T$, the principal series representation $I(\chi) = \mathrm{Ind}_B^{\mathrm{GL}_n(\mathcal{O}_\ell)}(\chi)$ is irreducible if and only if the restrictions $\chi_1|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}, \dots, \chi_n|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}$ are pairwise distinct (equivalently, $d = n$).

**Computational result 3 (Finite-group checks).**
Three exact-arithmetic programs check the statements of Theorem 1 and Corollary 2 on finite groups: `verify_exact_groups.py` (Python, character values in $\mathbb{Z}[\zeta_M]$) on all torus characters of $\mathrm{GL}_2$ over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{F}_2[t]/(t^2)$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{F}_2[t]/(t^3)$ and $\mathbb{Z}/9\mathbb{Z}$; `verify_heisenberg_mackey.cpp` (C++17, Mackey double cosets) on $\mathrm{GL}_3(\mathbb{Z}/4\mathbb{Z})$ and $\mathrm{GL}_2(\mathbb{Z}/16\mathbb{Z})$ (all characters) and on sampled characters of $\mathrm{GL}_2(\mathbb{Z}/32\mathbb{Z})$ and $\mathrm{GL}_2(\mathbb{Z}/27\mathbb{Z})$, of order up to $393{,}216$; and `stress.py` (Python, no code shared with the other two) on all torus characters of $\mathrm{GL}_2$ over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$, $\mathbb{Z}/16\mathbb{Z}$ and of $\mathrm{GL}_3(\mathbb{Z}/4\mathbb{Z})$, including the regular-part count used by [Dav26]. The programs also check Lemmas 2–4 on small cases and reject mutated inputs. Section 5 gives the scope, commands and output.

# 3. Proofs

Throughout, let $r = \lfloor \ell/2 \rfloor \ge 1$ and $m = \lceil \ell/2 \rceil = \ell - r$. Then $m + r = \ell$, $2m \ge \ell$, and $1 \le r \le m \le \ell - 1$. For any $g \in G = \mathrm{GL}_n(\mathcal{O}_\ell)$, write $\bar{g}_r \in \mathrm{GL}_n(\mathcal{O}_r)$ for its reduction modulo $\varpi^r$, and for any $X \in M_n(\mathcal{O}_r)$, write $\bar{X} \in M_n(\mathbb{F}_q)$ for its reduction modulo $\varpi$. Let $\mathfrak{b}(R) \subseteq M_n(R)$ denote the set of upper-triangular matrices over a ring $R$, and let $B(R) = \mathrm{GL}_n(R) \cap \mathfrak{b}(R)$.

## 3.1. Pontryagin duality on $K_\ell^m$ and restriction of $I(\chi)$

**Lemma 1 (Characters of $K_\ell^m$ and their $G$-action).**

1. The map $\iota_m : (M_n(\mathcal{O}_r), +) \to K_\ell^m$, $Y \mapsto I_n + \varpi^m \widetilde{Y}$ (for any lift $\widetilde{Y} \in M_n(\mathcal{O}_\ell)$ of $Y$), is a group isomorphism.
2. Every character of $K_\ell^m$ has the unique form $\psi_\beta(I_n + \varpi^m \widetilde{Y}) := \psi(\varpi^m \operatorname{tr}(\widetilde{\beta}\widetilde{Y}))$ for a unique $\beta \in M_n(\mathcal{O}_r)$ (where $\widetilde{\beta} \in M_n(\mathcal{O}_\ell)$ is any lift of $\beta$). Under conjugation by $g \in G$, setting $(\psi_\beta)^g(k) := \psi_\beta(g^{-1} k g)$, we have
$$(\psi_\beta)^g = \psi_{\bar{g}_r \beta \bar{g}_r^{-1}}.$$

3. The restriction $\psi_\beta|_{K_\ell^{\ell - 1}}$ equals $\phi_{\bar{\beta}}$.
4. There is a unique tuple $a = (a_1, \dots, a_n) \in \mathcal{O}_r^n$ such that $\chi_i(1 + \varpi^m y) = \psi(\varpi^m a_i y)$ for all $y \in \mathcal{O}_r$ and $1 \le i \le n$. Moreover, $a_i \equiv a_j \pmod{\varpi}$ if and only if $\chi_i|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell} = \chi_j|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}$.
5. For any $g \in G$, define the conjugate character $\chi^g$ on $g B g^{-1}$ by $\chi^g(x) := \chi(g^{-1} x g)$. Then for any $\beta \in M_n(\mathcal{O}_r)$ and $g \in G$, we have $\psi_\beta = \chi^g$ on $K_\ell^m \cap g B g^{-1}$ if and only if $\bar{g}_r^{-1} \beta \bar{g}_r \in \mathfrak{b}(\mathcal{O}_r)$ with diagonal entries $(a_1, \dots, a_n)$ in that order.

*Proof.*

(1) Since $2m \ge \ell$, $(I_n + \varpi^m \widetilde{X})(I_n + \varpi^m \widetilde{Y}) = I_n + \varpi^m(\widetilde{X} + \widetilde{Y})$ in $M_n(\mathcal{O}_\ell)$, and $\varpi^m \widetilde{Y}$ depends only on $\widetilde{Y} \bmod \varpi^{\ell - m} = \widetilde{Y} \bmod \varpi^r$.

(2) Since $m + r = \ell$, $\varpi^m \operatorname{tr}(\widetilde{\beta}\widetilde{Y})$ depends only on $\beta, Y \in M_n(\mathcal{O}_r)$, so $\beta \mapsto \psi_\beta$ is a well-defined homomorphism $(M_n(\mathcal{O}_r), +) \to \widehat{K_\ell^m}$. If $\psi_\beta = 1$ with $\beta \ne 0$, pick $(i, j)$ with $\beta_{ij} = \varpi^e u \ne 0$ ($0 \le e \le r - 1$, $u \in \mathcal{O}_r^\times$). Choosing $Y = \varpi^{r - 1 - e} u^{-1} z E_{ji} \in M_n(\mathcal{O}_r)$ with $z \in \mathcal{O}_r$ arbitrary and lifting $z$ to $\widetilde{z} \in \mathcal{O}_\ell$ gives $\varpi^m \operatorname{tr}(\widetilde{\beta}\widetilde{Y}) = \varpi^{m + r - 1} \widetilde{z} = \varpi^{\ell - 1} \widetilde{z}$, so $\psi(\varpi^{\ell - 1} \widetilde{z}) = 1$ for all $\widetilde{z} \in \mathcal{O}_\ell$, contradicting that $\psi$ is nontrivial on $\varpi^{\ell - 1}\mathcal{O}_\ell$. Since $|M_n(\mathcal{O}_r)| = |\widehat{K_\ell^m}| = q^{r n^2}$, the map $\beta \mapsto \psi_\beta$ is bijective. For $g \in G$,
$$\begin{aligned}(\psi_\beta)^g(I_n + \varpi^m \widetilde{Y}) &= \psi_\beta\bigl(I_n + \varpi^m g^{-1}\widetilde{Y}g\bigr) = \psi\bigl(\varpi^m \operatorname{tr}(\widetilde{\beta} g^{-1}\widetilde{Y}g)\bigr)\\ &= \psi\bigl(\varpi^m \operatorname{tr}(g\widetilde{\beta}g^{-1}\widetilde{Y})\bigr) = \psi_{\bar{g}_r \beta \bar{g}_r^{-1}}(I_n + \varpi^m \widetilde{Y}).\end{aligned}$$

(3) Since $m \le \ell - 1$, every element of $K_\ell^{\ell - 1}$ writes as $I_n + \varpi^{\ell - 1}\widetilde{Z} = I_n + \varpi^m(\varpi^{\ell - 1 - m}\widetilde{Z})$, on which $\psi_\beta$ evaluates to $\psi(\varpi^{\ell - 1}\operatorname{tr}(\widetilde{\beta}\widetilde{Z})) = \phi_{\bar{\beta}}(I_n + \varpi^{\ell - 1}\widetilde{Z})$.

(4) Applying part (2) with $n = 1$ identifies $\widehat{1 + \varpi^m \mathcal{O}_\ell}$ with $\mathcal{O}_r$ via $a_i \mapsto (1 + \varpi^m y \mapsto \psi(\varpi^m a_i y))$. Restricting to $1 + \varpi^{\ell - 1}\mathcal{O}_\ell$ gives $\chi_i(1 + \varpi^{\ell - 1} z) = \psi(\varpi^{\ell - 1} a_i z)$, which depends only on $a_i \bmod \varpi$ and determines $a_i \bmod \varpi$ uniquely because $\psi|_{\varpi^{\ell - 1}\mathcal{O}_\ell} \ne 1$.

(5) Since $K_\ell^m \trianglelefteq G$, we have $K_\ell^m \cap g B g^{-1} = g(K_\ell^m \cap B)g^{-1}$. Every $b = I_n + \varpi^m \widetilde{Y} \in K_\ell^m \cap B$ (with $Y \in \mathfrak{b}(\mathcal{O}_r)$) factors as $b = t u$ where $t = \operatorname{diag}(1 + \varpi^m \widetilde{Y}_{11}, \dots, 1 + \varpi^m \widetilde{Y}_{nn}) \in T$ and $u = t^{-1} b \in U$, so
$$\chi(b) = \chi(t) = \prod_{i=1}^n \chi_i(1 + \varpi^m \widetilde{Y}_{ii}) = \psi\bigl(\varpi^m \operatorname{tr}(D \widetilde{Y})\bigr), \qquad D := \operatorname{diag}(a_1, \dots, a_n) \in M_n(\mathcal{O}_r).$$
Hence $\psi_\beta(g b g^{-1}) = \chi(b)$ for all $b \in K_\ell^m \cap B$ if and only if $\psi(\varpi^m \operatorname{tr}((\bar{g}_r^{-1}\beta\bar{g}_r - D) Y)) = 1$ for all $Y \in \mathfrak{b}(\mathcal{O}_r)$. Taking $Y = c E_{ij}$ for $1 \le i \le j \le n$ and arbitrary $c \in \mathcal{O}_r$ yields $\psi(\varpi^m c (\bar{g}_r^{-1}\beta\bar{g}_r - D)_{ji}) = 1$ for all $c \in \mathcal{O}_r$. By the same nondegeneracy argument as in (2), this holds if and only if $(\bar{g}_r^{-1}\beta\bar{g}_r - D)_{ji} = 0$ for all $j \ge i$, i.e., $\bar{g}_r^{-1}\beta\bar{g}_r \in \mathfrak{b}(\mathcal{O}_r)$ with diagonal $(a_1, \dots, a_n)$. $\square$

## 3.2. Regular matrices over $\mathcal{O}_r$ and the superdiagonal normal form

**Lemma 2 (Conjugacy and centralizers of regular matrices over $\mathcal{O}_r$; cf. Hill [Hil95, Theorem 3.6], as summarized in [Sta17, Section 4]).**
Let $\beta \in M_n(\mathcal{O}_r)$ be such that $\bar{\beta} = \beta \bmod \varpi \in M_n(\mathbb{F}_q)$ is regular. Then:

1. There exists $v \in \mathcal{O}_r^n$ such that $\{v, \beta v, \dots, \beta^{n-1} v\}$ is an $\mathcal{O}_r$-basis of $\mathcal{O}_r^n$.
2. $\beta$ is $\mathrm{GL}_n(\mathcal{O}_r)$-conjugate to the companion matrix of its characteristic polynomial $p_\beta(t) := \det(t I_n - \beta) \in \mathcal{O}_r[t]$. In particular, two matrices in $M_n(\mathcal{O}_r)$ with regular mod-$\varpi$ reductions are $\mathrm{GL}_n(\mathcal{O}_r)$-conjugate if and only if they have the same characteristic polynomial in $\mathcal{O}_r[t]$.
3. The centralizer of $\beta$ in $M_n(\mathcal{O}_r)$ is $\mathcal{O}_r[\beta]$ (free of rank $n$ over $\mathcal{O}_r$), and its centralizer in $\mathrm{GL}_n(\mathcal{O}_r)$ is $\mathcal{O}_r[\beta]^\times$, of order
$$|\mathcal{O}_r[\beta]^\times| = q^{(r - 1)n} |\mathbb{F}_q[\bar{\beta}]^\times|.$$

*Proof.*

(1) Because $\bar{\beta} \in M_n(\mathbb{F}_q)$ has minimal polynomial equal to its characteristic polynomial of degree $n$, $\mathbb{F}_q^n$ is a cyclic $\mathbb{F}_q[t]$-module under $t \cdot w = \bar{\beta} w$. Choose a cyclic vector $\bar{v} \in \mathbb{F}_q^n$ so that $\{\bar{v}, \bar{\beta}\bar{v}, \dots, \bar{\beta}^{n-1}\bar{v}\}$ is an $\mathbb{F}_q$-basis of $\mathbb{F}_q^n$, and lift $\bar{v}$ to $v \in \mathcal{O}_r^n$. The matrix $P := [v \mid \beta v \mid \cdots \mid \beta^{n-1} v] \in M_n(\mathcal{O}_r)$ has $\det(P) \bmod \varpi \ne 0$, hence $\det(P) \in \mathcal{O}_r^\times$ and $P \in \mathrm{GL}_n(\mathcal{O}_r)$. Thus the columns of $P$ form an $\mathcal{O}_r$-basis of $\mathcal{O}_r^n$.

(2) By the Cayley–Hamilton theorem over the commutative ring $\mathcal{O}_r$, $p_\beta(\beta) = 0$. Writing $p_\beta(t) = t^n + c_{n-1} t^{n-1} + \cdots + c_0 \in \mathcal{O}_r[t]$, we have $\beta^n v = -\sum_{j=0}^{n-1} c_j \beta^j v$, so $P^{-1} \beta P$ is the companion matrix of $p_\beta(t)$.

(3) If $X \in M_n(\mathcal{O}_r)$ commutes with $\beta$, expand $X v = \sum_{j=0}^{n-1} d_j \beta^j v$ with unique $d_j \in \mathcal{O}_r$. For every $0 \le k \le n - 1$,
$$X(\beta^k v) = \beta^k(X v) = \sum_{j=0}^{n-1} d_j \beta^{j+k} v = \Bigl(\sum_{j=0}^{n-1} d_j \beta^j\Bigr)(\beta^k v),$$
so $X = \sum_{j=0}^{n-1} d_j \beta^j \in \mathcal{O}_r[\beta]$ because both matrices agree on the $\mathcal{O}_r$-basis $\{v, \beta v, \dots, \beta^{n-1} v\}$. Moreover, the same basis shows that $\{I_n, \beta, \dots, \beta^{n-1}\}$ is an $\mathcal{O}_r$-basis of $\mathcal{O}_r[\beta]$. If $X \in \mathrm{GL}_n(\mathcal{O}_r)$ commutes with $\beta$, then so does $X^{-1}$, hence $X^{-1} \in \mathcal{O}_r[\beta]$ and $Z_{\mathrm{GL}_n(\mathcal{O}_r)}(\beta) = \mathcal{O}_r[\beta]^\times$. Because $\bar{\beta} \in M_n(\mathbb{F}_q)$ is regular, its minimal polynomial over $\mathbb{F}_q$ has degree $n$, so $\{I_n, \bar{\beta}, \dots, \bar{\beta}^{n-1}\}$ is an $\mathbb{F}_q$-basis of $\mathbb{F}_q[\bar{\beta}]$. Consequently, an element $\sum_{j=0}^{n-1} d_j \beta^j \in \mathcal{O}_r[\beta]$ reduces to $0$ in $\mathbb{F}_q[\bar{\beta}]$ if and only if $d_j \in \varpi \mathcal{O}_r$ for every $j$; hence the surjection $\mathcal{O}_r[\beta] \twoheadrightarrow \mathbb{F}_q[\bar{\beta}]$ has kernel $\varpi \mathcal{O}_r[\beta]$ of cardinality $q^{(r - 1)n}$. Every $u \in \mathcal{O}_r[\beta]$ whose reduction $\bar{u}$ lies in $\mathbb{F}_q[\bar{\beta}]^\times$ is invertible in $\mathcal{O}_r[\beta]$: choosing $w \in \mathcal{O}_r[\beta]$ with $uw = 1 - \varpi z$ ($z \in \mathcal{O}_r[\beta]$), nilpotency $(\varpi z)^r = 0$ gives $u^{-1} = w \sum_{j=0}^{r-1} (\varpi z)^j \in \mathcal{O}_r[\beta]$. Thus $|\mathcal{O}_r[\beta]^\times| = q^{(r - 1)n} |\mathbb{F}_q[\bar{\beta}]^\times|$. $\square$

**Lemma 3 (Superdiagonal matrix $\beta_0$ and uniqueness of the stabilizing Borel coset; part (3) is [Dav26, Lemma 3(1)], stated there for any commutative ring).**
Given $a = (a_1, \dots, a_n) \in \mathcal{O}_r^n$, define $\beta_0 = \beta_0(a) \in \mathfrak{b}(\mathcal{O}_r)$ by $(\beta_0)_{ii} = a_i$ ($1 \le i \le n$), $(\beta_0)_{i, i+1} = 1$ ($1 \le i \le n - 1$), and $(\beta_0)_{ij} = 0$ otherwise. Then:

1. $\bar{\beta}_0 \in M_n(\mathbb{F}_q)$ is regular, and $p_{\beta_0}(t) = \prod_{i=1}^n (t - a_i) \in \mathcal{O}_r[t]$.
2. $Z_{\mathrm{GL}_n(\mathcal{O}_r)}(\beta_0) = \mathcal{O}_r[\beta_0]^\times \subseteq B(\mathcal{O}_r)$.
3. If $g \in \mathrm{GL}_n(\mathcal{O}_r)$ satisfies $g^{-1} \beta_0 g \in \mathfrak{b}(\mathcal{O}_r)$ with diagonal entries $(a_1, \dots, a_n)$ in that order, then $g \in B(\mathcal{O}_r)$.

*Proof.*

(1) Because $\beta_0$ is upper triangular, $p_{\beta_0}(t) = \prod_{i=1}^n (t - a_i)$. For every $\lambda \in \overline{\mathbb{F}}_q$, deleting row $n$ and column $1$ of $\bar{\beta}_0 - \lambda I_n$ leaves a lower-triangular $(n-1) \times (n-1)$ matrix with $1$'s on its diagonal, hence determinant $1$. Thus $\operatorname{rank}_{\overline{\mathbb{F}}_q}(\bar{\beta}_0 - \lambda I_n) \ge n - 1$ for every $\lambda \in \overline{\mathbb{F}}_q$, so every eigenspace of $\bar{\beta}_0$ over $\overline{\mathbb{F}}_q$ has dimension at most $1$; therefore every eigenvalue has a single Jordan block, and the minimal polynomial of $\bar{\beta}_0$ equals its characteristic polynomial.

(2) By Lemma 2(3), $Z_{\mathrm{GL}_n(\mathcal{O}_r)}(\beta_0) = \mathcal{O}_r[\beta_0]^\times$. Because $\beta_0 \in \mathfrak{b}(\mathcal{O}_r)$, every polynomial in $\beta_0$ lies in $\mathfrak{b}(\mathcal{O}_r)$, so $\mathcal{O}_r[\beta_0]^\times \subseteq B(\mathcal{O}_r)$.

(3) We proceed by induction on $n \ge 1$. The case $n = 1$ is immediate since $\mathrm{GL}_1(\mathcal{O}_r) = B(\mathcal{O}_r)$. For $n \ge 2$, let $v = (x_1, \dots, x_n)^T := g e_1 \in \mathcal{O}_r^n$ be the first column of $g$. Since $(g^{-1} \beta_0 g) e_1 = a_1 e_1$, we have $(\beta_0 - a_1 I_n) v = 0$. Reading rows $1, 2, \dots, n - 1$ of $(\beta_0 - a_1 I_n) v = 0$ in order gives:
$$x_2 = -(a_1 - a_1) x_1 = 0, \quad x_3 = -(a_2 - a_1) x_2 = 0, \quad \dots, \quad x_n = -(a_{n-1} - a_1) x_{n-1} = 0.$$
Hence $g$ has block form $g = \begin{pmatrix} x_1 & u^T \\ 0 & g' \end{pmatrix}$ with $x_1 \in \mathcal{O}_r^\times$ and $g' \in \mathrm{GL}_{n-1}(\mathcal{O}_r)$. Writing $\beta_0 = \begin{pmatrix} a_1 & e_1^T \\ 0 & \beta_0' \end{pmatrix}$ with $\beta_0' = \beta_0(a_2, \dots, a_n)$, the bottom-right $(n-1) \times (n-1)$ block of $g^{-1} \beta_0 g$ is $(g')^{-1} \beta_0' g'$, which belongs to $\mathfrak{b}_{n-1}(\mathcal{O}_r)$ with diagonal $(a_2, \dots, a_n)$. By the induction hypothesis, $g' \in B_{n-1}(\mathcal{O}_r)$, so $g \in B(\mathcal{O}_r)$. $\square$

## 3.3. Construction and irreducibility of $\eta = \mathrm{Ind}_H^C(\tilde{\rho})$

Let $C := C_G(\psi_{\beta_0})$ be the inertia group of $\psi_{\beta_0}$ in $G$. By Lemma 1(2) and Lemma 3(2),
$$C = \bigl\{g \in G : \bar{g}_r \in \mathcal{O}_r[\beta_0]^\times\bigr\},$$
so $K_\ell^r \subseteq C$ and $C / K_\ell^r \cong \mathcal{O}_r[\beta_0]^\times \subseteq B(\mathcal{O}_r)$. Because every element of $C$ reduces modulo $\varpi^r$ into $B(\mathcal{O}_r)$ and the reduction map $B \twoheadrightarrow B(\mathcal{O}_r)$ is surjective, we obtain the factorization
$$C = (C \cap B) \cdot K_\ell^r.$$
Define the subgroup
$$H := (C \cap B) \cdot K_\ell^m \le C.$$
Note that $H = C$ when $\ell = 2r$ is even (since $m = r$), whereas $[C : H] = q^{\binom{n}{2}}$ when $\ell = 2r + 1$ is odd (since $m = r + 1$, $C = H \cdot K_\ell^r$, and $H \cap K_\ell^r = (B \cap K_\ell^r) \cdot K_\ell^{r+1}$ has index $[M_n(\mathbb{F}_q) : \mathfrak{b}(\mathbb{F}_q)] = q^{\binom{n}{2}}$ in $K_\ell^r$).

**Lemma 4 (Explicit extension and Lagrangian induction on $C$; maximal isotropy of $\mathfrak{b}(\mathbb{F}_q)$ follows Hill [Hil95, Lemma 4.5], as summarized in [Sta17, Section 5]).**

1. The map $\tilde{\rho} : H \to \mathbb{C}^\times$ given by $\tilde{\rho}(b k) := \chi(b)\,\psi_{\beta_0}(k)$ ($b \in C \cap B$, $k \in K_\ell^m$) is a well-defined one-dimensional character of $H$.
2. The induced representation $\eta := \mathrm{Ind}_H^C(\tilde{\rho})$ is an irreducible representation of $C$ lying over $\psi_{\beta_0}$, of dimension
$$\dim \eta = [C : H] = q^{(\ell - 2r)\binom{n}{2}}.$$

*Proof.*

(1) Since $K_\ell^m \subseteq K_\ell^r \subseteq C$, we have $(C \cap B) \cap K_\ell^m = B \cap K_\ell^m$. By Lemma 1(5) with $g = I_n$, $\chi$ and $\psi_{\beta_0}$ agree on $B \cap K_\ell^m$. If $b_1 k_1 = b_2 k_2$ with $b_i \in C \cap B$ and $k_i \in K_\ell^m$, then $b_2^{-1} b_1 = k_2 k_1^{-1} \in B \cap K_\ell^m$, so $\chi(b_2^{-1} b_1) = \psi_{\beta_0}(k_2 k_1^{-1})$, whence $\chi(b_1)\psi_{\beta_0}(k_1) = \chi(b_2)\psi_{\beta_0}(k_2)$. Thus $\tilde{\rho}$ is well-defined. Moreover, every $b \in C \cap B \subseteq C = C_G(\psi_{\beta_0})$ satisfies $\psi_{\beta_0}(b^{-1} k b) = \psi_{\beta_0}(k)$ for all $k \in K_\ell^m$, so
$$\tilde{\rho}\bigl((b_1 k_1)(b_2 k_2)\bigr) = \tilde{\rho}\bigl((b_1 b_2)(b_2^{-1} k_1 b_2 k_2)\bigr) = \chi(b_1 b_2)\psi_{\beta_0}(b_2^{-1} k_1 b_2)\psi_{\beta_0}(k_2) = \tilde{\rho}(b_1 k_1)\tilde{\rho}(b_2 k_2).$$

(2) Since $K_\ell^m \trianglelefteq C$ and $\tilde{\rho}|_{K_\ell^m} = \psi_{\beta_0}$ is $C$-invariant, $\eta|_{K_\ell^m}$ is a direct sum of copies of $\psi_{\beta_0}$, so $\eta$ lies over $\psi_{\beta_0}$.

If $\ell = 2r$ is even, then $m = r$, $H = C$, and $\eta = \tilde{\rho}$ is one-dimensional (dimension $1 = q^{0 \cdot \binom{n}{2}}$), hence irreducible.

Now suppose $\ell = 2r + 1$ is odd, so $m = r + 1$ and $2r = \ell - 1 \ge r + 1$ (since $r \ge 1$). Because $C = (C \cap B) K_\ell^r = H \cdot K_\ell^r$, Mackey's restriction formula gives
$$\mathrm{Res}^C_{K_\ell^r}(\eta) \cong \mathrm{Ind}_{H_0}^{K_\ell^r}(\theta),$$
where $H_0 := H \cap K_\ell^r = (B \cap K_\ell^r) \cdot K_\ell^{r+1}$ and $\theta := \tilde{\rho}|_{H_0}$. We show that $\mathrm{Ind}_{H_0}^{K_\ell^r}(\theta)$ is irreducible, which immediately implies irreducibility of $\eta$.

For any $x = I_n + \varpi^r \widetilde{X}$ and $y = I_n + \varpi^r \widetilde{Y}$ in $K_\ell^r$, we have $3r \ge 2r + 1 = \ell$, so $\varpi^{3r} = 0$ in $\mathcal{O}_\ell$. Therefore $x^{-1} = I_n - \varpi^r \widetilde{X} + \varpi^{2r} \widetilde{X}^2$ and $y^{-1} = I_n - \varpi^r \widetilde{Y} + \varpi^{2r} \widetilde{Y}^2$, and direct expansion modulo $\varpi^{2r+1}$ gives
$$x^{-1} y^{-1} x y = I_n + \varpi^{2r}(\widetilde{X}\widetilde{Y} - \widetilde{Y}\widetilde{X}) \in K_\ell^{2r} = K_\ell^{\ell - 1} \subseteq K_\ell^{r+1} \subseteq H_0.$$
In particular, $[K_\ell^r, K_\ell^r] \subseteq H_0$, so $H_0 \trianglelefteq K_\ell^r$. By Mackey's irreducibility criterion for a one-dimensional character $\theta$ of the normal subgroup $H_0 \trianglelefteq K_\ell^r$,
$$\dim \operatorname{End}_{K_\ell^r}\bigl(\mathrm{Ind}_{H_0}^{K_\ell^r}(\theta)\bigr) = \#\bigl\{y H_0 \in K_\ell^r / H_0 : \theta^y = \theta \text{ on } H_0\bigr\}.$$
Fix $y = I_n + \varpi^r \widetilde{Y} \in K_\ell^r$. For any $x = I_n + \varpi^r \widetilde{X} \in H_0$ (meaning $\bar{X} \in \mathfrak{b}(\mathbb{F}_q)$), since $x^{-1} y^{-1} x y \in K_\ell^{\ell - 1} \subseteq K_\ell^{r+1}$ and $\theta|_{K_\ell^{r+1}} = \psi_{\beta_0}$, Lemma 1(3) yields
$$\begin{aligned}\theta^y(x) &= \theta(y^{-1} x y) = \theta(x)\,\theta(x^{-1} y^{-1} x y) = \theta(x)\,\psi\bigl(\varpi^{\ell - 1}\operatorname{tr}(\bar{\beta}_0(\bar{X}\bar{Y} - \bar{Y}\bar{X}))\bigr)\\ &= \theta(x)\,\psi\bigl(\varpi^{\ell - 1}\operatorname{tr}([\bar{\beta}_0, \bar{X}]\bar{Y})\bigr).\end{aligned}$$
Consider the bilinear form $\omega(\bar{X}, \bar{Y}) := \operatorname{tr}([\bar{\beta}_0, \bar{X}]\bar{Y}) = \operatorname{tr}(\bar{\beta}_0(\bar{X}\bar{Y} - \bar{Y}\bar{X}))$ on $M_n(\mathbb{F}_q)$. Since $\mathfrak{b}(\mathbb{F}_q)$ is an $\mathbb{F}_q$-subspace and $\psi|_{\varpi^{\ell - 1}\mathcal{O}_\ell} \ne 1$, the condition $\theta^y(x) = \theta(x)$ for all $x \in H_0$ holds if and only if $\omega(\bar{X}, \bar{Y}) = 0$ for all $\bar{X} \in \mathfrak{b}(\mathbb{F}_q)$, i.e., $\bar{Y} \in \mathfrak{b}(\mathbb{F}_q)^{\perp_\omega}$.

We verify that $\mathfrak{b}(\mathbb{F}_q)^{\perp_\omega} = \mathfrak{b}(\mathbb{F}_q)$ (cf. Hill [Hil95, Lemma 4.5], summarized in [Sta17, Section 5]):

- Note that $\omega(\bar{X}, \bar{Y}) = -\omega(\bar{Y}, \bar{X})$ and $\omega(\bar{X}, \bar{X}) = 0$ for all $\bar{X}, \bar{Y} \in M_n(\mathbb{F}_q)$, so $\omega$ is alternating and skew-symmetric in every characteristic (including $p = 2$). In particular, its left and right radicals coincide: $\operatorname{Rad}_L(\omega) = \operatorname{Rad}_R(\omega) = \operatorname{Rad}(\omega)$.
- If $\bar{X}, \bar{Y} \in \mathfrak{b}(\mathbb{F}_q)$, then since $\bar{\beta}_0 \in \mathfrak{b}(\mathbb{F}_q)$, the commutator $[\bar{\beta}_0, \bar{X}]$ is strictly upper triangular, hence $[\bar{\beta}_0, \bar{X}]\bar{Y}$ is strictly upper triangular and has trace $0$. Thus $\mathfrak{b}(\mathbb{F}_q) \subseteq \mathfrak{b}(\mathbb{F}_q)^{\perp_\omega}$.
- Because the trace pairing on $M_n(\mathbb{F}_q)$ is nondegenerate, the radical of $\omega$ is
$$\operatorname{Rad}(\omega) = \{\bar{X} \in M_n(\mathbb{F}_q) : [\bar{\beta}_0, \bar{X}] = 0\} = \mathbb{F}_q[\bar{\beta}_0] \subseteq \mathfrak{b}(\mathbb{F}_q),$$
by Lemma 2(3) (applied at $r = 1$) and Lemma 3(2), with $\dim_{\mathbb{F}_q} \operatorname{Rad}(\omega) = n$.

- Passing to the nondegenerate alternating form induced by $\omega$ on $M_n(\mathbb{F}_q) / \operatorname{Rad}(\omega)$ gives
$$\begin{aligned}\dim_{\mathbb{F}_q} \mathfrak{b}(\mathbb{F}_q)^{\perp_\omega} &= n^2 - \dim_{\mathbb{F}_q} \mathfrak{b}(\mathbb{F}_q) + \dim_{\mathbb{F}_q} \operatorname{Rad}(\omega)\\ &= n^2 - \frac{n(n+1)}{2} + n = \frac{n(n+1)}{2} = \dim_{\mathbb{F}_q} \mathfrak{b}(\mathbb{F}_q).\end{aligned}$$

Therefore $\mathfrak{b}(\mathbb{F}_q)^{\perp_\omega} = \mathfrak{b}(\mathbb{F}_q)$. Hence $\theta^y = \theta$ on $H_0$ if and only if $\bar{Y} \in \mathfrak{b}(\mathbb{F}_q)$, i.e., $y \in H_0$. Thus $\dim \operatorname{End}_{K_\ell^r}(\mathrm{Ind}_{H_0}^{K_\ell^r}(\theta)) = 1$, so $\mathrm{Res}^C_{K_\ell^r}(\eta)$ and therefore $\eta$ are irreducible, of dimension $[C : H] = q^{\binom{n}{2}}$. $\square$

## 3.4. Proof of Theorem 1 and Corollary 2

*Proof of Theorem 1.*
Part (1) is Lemma 4(1).

Before proving parts (2) and (3), we recall the short Mackey proof of Clifford correspondence for the normal subgroup $N := K_\ell^m \trianglelefteq G$ and inertia group $C := C_G(\psi_{\beta_0})$ (which requires no semidirect-product hypothesis). For any $\sigma_1, \sigma_2 \in \operatorname{Irr}(C \mid \psi_{\beta_0})$, Frobenius reciprocity and Mackey's restriction formula give
$$\operatorname{Hom}_G\bigl(\mathrm{Ind}_C^G(\sigma_1),\ \mathrm{Ind}_C^G(\sigma_2)\bigr) \cong \bigoplus_{g \in [C \backslash G / C]} \operatorname{Hom}_{C \cap g C g^{-1}}\bigl(\sigma_1,\ \sigma_2^g\bigr).$$
On $N \subseteq C \cap g C g^{-1}$, $\sigma_1$ acts as the scalar character $\psi_{\beta_0}$ whereas $\sigma_2^g$ acts as $(\psi_{\beta_0})^g$; hence the summand at $g$ vanishes unless $(\psi_{\beta_0})^g = \psi_{\beta_0}$, i.e., $g \in C$. Only the identity double coset $g = I_n$ contributes, yielding $\operatorname{Hom}_G(\mathrm{Ind}_C^G(\sigma_1), \mathrm{Ind}_C^G(\sigma_2)) \cong \operatorname{Hom}_C(\sigma_1, \sigma_2)$. Taking $\sigma_1 = \sigma_2$ shows that $\mathrm{Ind}_C^G(\sigma)$ is irreducible for every $\sigma \in \operatorname{Irr}(C \mid \psi_{\beta_0})$, and varying $\sigma_1, \sigma_2$ shows injectivity on isomorphism classes. Conversely, if $\pi \in \operatorname{Irr}(G)$ contains $\psi_{\beta_0}$ upon restriction to $N$, then the $\psi_{\beta_0}$-isotypic subspace of $\pi|_N$ is a nonzero $C$-invariant subspace of $\pi|_C$, so $\pi|_C$ contains some $\sigma \in \operatorname{Irr}(C \mid \psi_{\beta_0})$; by Frobenius reciprocity, $\operatorname{Hom}_G(\mathrm{Ind}_C^G(\sigma), \pi) \cong \operatorname{Hom}_C(\sigma, \pi|_C) \ne 0$, whence $\pi \cong \mathrm{Ind}_C^G(\sigma)$. Thus $\sigma \mapsto \mathrm{Ind}_C^G(\sigma)$ is a bijection $\operatorname{Irr}(C \mid \psi_{\beta_0}) \xrightarrow{\sim} \operatorname{Irr}(G \mid \psi_{\beta_0})$.

For part (2), by transitivity of induction, $\pi_{\mathrm{reg}}(\chi) = \mathrm{Ind}_H^G(\tilde{\rho}) \cong \mathrm{Ind}_C^G(\eta)$. Since $\eta \in \operatorname{Irr}(C \mid \psi_{\beta_0})$ by Lemma 4(2), the Clifford correspondence above implies that $\pi_{\mathrm{reg}}(\chi) = \mathrm{Ind}_C^G(\eta)$ is an irreducible representation of $G$ lying over $\psi_{\beta_0}$. By Lemma 1(3) and Lemma 3(1), $\psi_{\beta_0}|_{K_\ell^{\ell - 1}} = \phi_{\bar{\beta}_0}$ with $\bar{\beta}_0$ regular, so $\pi_{\mathrm{reg}}(\chi)$ is regular.

For part (3), let $\pi$ be any irreducible regular representation of $G$ that occurs in $I(\chi)$. Since $K_\ell^{\ell - 1} \trianglelefteq G$ and $\pi$ contains some regular character $\phi_x$ of $K_\ell^{\ell - 1}$, the span of the $G$-translates of the $\phi_x$-isotypic subspace is a nonzero $G$-subrepresentation of $\pi$, hence equals $\pi$; thus every character appearing in $\pi|_{K_\ell^{\ell - 1}}$ is $G$-conjugate to $\phi_x$ and is therefore regular. Pick any character $\psi_\beta \in \widehat{K_\ell^m}$ occurring in $\pi|_{K_\ell^m}$. By Lemma 1(3), $\psi_\beta|_{K_\ell^{\ell - 1}} = \phi_{\bar{\beta}}$ occurs in $\pi|_{K_\ell^{\ell - 1}}$, so $\bar{\beta} \in M_n(\mathbb{F}_q)$ is regular. On the other hand, since $\pi$ occurs in $I(\chi)$, $\psi_\beta$ occurs in $\mathrm{Res}^G_{K_\ell^m} I(\chi)$. By Mackey's restriction formula for the normal subgroup $K_\ell^m \trianglelefteq G$,
$$\mathrm{Res}^G_{K_\ell^m} \mathrm{Ind}_B^G(\chi) \cong \bigoplus_{g \in G / B K_\ell^m} \mathrm{Ind}_{K_\ell^m \cap g B g^{-1}}^{K_\ell^m}(\chi^g).$$
Thus there exists $g \in G$ such that $\psi_\beta = \chi^g$ on $K_\ell^m \cap g B g^{-1}$. By Lemma 1(5), $\bar{g}_r^{-1} \beta \bar{g}_r \in \mathfrak{b}(\mathcal{O}_r)$ with diagonal $(a_1, \dots, a_n)$, so $\beta$ has characteristic polynomial $p_\beta(t) = \prod_{i=1}^n (t - a_i) = p_{\beta_0}(t)$ in $\mathcal{O}_r[t]$. By Lemma 2(2), $\beta$ is $\mathrm{GL}_n(\mathcal{O}_r)$-conjugate to $\beta_0$. Since the reduction map $G = \mathrm{GL}_n(\mathcal{O}_\ell) \twoheadrightarrow \mathrm{GL}_n(\mathcal{O}_r)$ is surjective (lifting any $P \in \mathrm{GL}_n(\mathcal{O}_r)$ entrywise to $\widetilde{P} \in M_n(\mathcal{O}_\ell)$ gives $\det(\widetilde{P}) \bmod \varpi^r = \det(P) \in \mathcal{O}_r^\times$, hence $\det(\widetilde{P}) \in \mathcal{O}_\ell^\times$), $\psi_\beta$ lies in the $G$-orbit of $\psi_{\beta_0}$ by Lemma 1(2).

Hence every irreducible regular constituent $\pi$ of $I(\chi)$ lies over the $G$-orbit of $\psi_{\beta_0}$, so by the Clifford correspondence proved above, $\pi \cong \mathrm{Ind}_C^G(\sigma)$ for a unique $\sigma \in \operatorname{Irr}(C \mid \psi_{\beta_0})$. Let $\sigma \in \operatorname{Irr}(C \mid \psi_{\beta_0})$. By Mackey's intertwining formula and Frobenius reciprocity,
$$\operatorname{Hom}_G\bigl(\mathrm{Ind}_C^G(\sigma),\ I(\chi)\bigr) \cong \bigoplus_{g \in [C \backslash G / B]} \operatorname{Hom}_{C \cap g B g^{-1}}\bigl(\sigma,\ \chi^g\bigr).$$
Suppose a double coset representative $g \in G$ contributes a nonzero summand. Restricting to $K_\ell^m \cap g B g^{-1} \subseteq C \cap g B g^{-1}$, where $\sigma$ acts by the scalar character $\psi_{\beta_0}$, we obtain $\psi_{\beta_0} = \chi^g$ on $K_\ell^m \cap g B g^{-1}$. By Lemma 1(5), $\bar{g}_r^{-1} \beta_0 \bar{g}_r \in \mathfrak{b}(\mathcal{O}_r)$ with diagonal $(a_1, \dots, a_n)$. By Lemma 3(3), $\bar{g}_r \in B(\mathcal{O}_r)$, which implies $g \in K_\ell^r \cdot B \subseteq C \cdot B$ (since $K_\ell^r \subseteq C$). Therefore the identity double coset $g = I_n$ is the unique double coset in $C \backslash G / B$ that can contribute a nonzero summand, and
$$\operatorname{Hom}_G\bigl(\mathrm{Ind}_C^G(\sigma),\ I(\chi)\bigr) \cong \operatorname{Hom}_{C \cap B}\bigl(\sigma|_{C \cap B},\ \chi|_{C \cap B}\bigr).$$
Because $K_\ell^m$ acts on $\sigma$ by the scalar character $\psi_{\beta_0}$, a linear functional $\varphi : V_\sigma \to \mathbb{C}$ satisfies $\varphi(\sigma(b) v) = \chi(b)\varphi(v)$ for all $b \in C \cap B$ if and only if $\varphi(\sigma(bk)v) = \chi(b)\psi_{\beta_0}(k)\varphi(v) = \tilde{\rho}(bk)\varphi(v)$ for all $b \in C \cap B$ and $k \in K_\ell^m$, i.e., $\varphi \in \operatorname{Hom}_H(\sigma|_H, \tilde{\rho})$. Applying Frobenius reciprocity for $H \le C$ and Lemma 4(2) (irreducibility of $\eta = \mathrm{Ind}_H^C(\tilde{\rho})$), Schur's lemma gives
$$\dim \operatorname{Hom}_G\bigl(\mathrm{Ind}_C^G(\sigma),\ I(\chi)\bigr) = \dim \operatorname{Hom}_H\bigl(\sigma|_H,\ \tilde{\rho}\bigr) = \dim \operatorname{Hom}_C\bigl(\sigma,\ \eta\bigr) = \begin{cases} 1 & \text{if } \sigma \cong \eta, \\ 0 & \text{if } \sigma \not\cong \eta. \end{cases}$$
Thus $\pi_{\mathrm{reg}}(\chi) = \mathrm{Ind}_C^G(\eta)$ is the unique irreducible regular constituent of $I(\chi)$, and it occurs with multiplicity $1$.

For part (4), using $[G : C] = |\mathrm{GL}_n(\mathcal{O}_r)| / |\mathcal{O}_r[\beta_0]^\times|$ and Lemma 2(3), Lemma 4(2) gives
$$\dim \pi_{\mathrm{reg}}(\chi) = [G : H] = [G : C]\,[C : H] = \frac{|\mathrm{GL}_n(\mathcal{O}_r)|}{q^{(r - 1)n} |\mathbb{F}_q[\bar{\beta}_0]^\times|} \cdot q^{(\ell - 2r)\binom{n}{2}}.$$
Let $\lambda_1, \dots, \lambda_d \in \mathbb{F}_q$ be the distinct elements among $a_1 \bmod \varpi, \dots, a_n \bmod \varpi$, with multiplicities $m_1, \dots, m_d \ge 1$ ($\sum_{j=1}^d m_j = n$). By Lemma 1(4), $d$ is the number of distinct restrictions among $\chi_1|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}, \dots, \chi_n|_{1 + \varpi^{\ell - 1}\mathcal{O}_\ell}$. Since $\bar{\beta}_0$ is regular with characteristic polynomial $\prod_{j=1}^d (t - \lambda_j)^{m_j}$, the Chinese remainder theorem gives
$$\mathbb{F}_q[\bar{\beta}_0] \cong \mathbb{F}_q[t]/\Bigl(\prod_{j=1}^d (t - \lambda_j)^{m_j}\Bigr) \cong \prod_{j=1}^d \mathbb{F}_q[t]/\bigl((t - \lambda_j)^{m_j}\bigr),$$
so
$$|\mathbb{F}_q[\bar{\beta}_0]^\times| = \prod_{j=1}^d q^{m_j - 1}(q - 1) = q^{n - d}(q - 1)^d.$$
Substituting $|\mathrm{GL}_n(\mathcal{O}_r)| = q^{(r - 1)n^2} |\mathrm{GL}_n(\mathbb{F}_q)| = q^{(r - 1)n^2 + \binom{n}{2}} (q - 1)^n [n]!_q$ and noting the exponent identity
$$(r - 1)(n^2 - n) + \binom{n}{2} + (\ell - 2r)\binom{n}{2} = \bigl(2(r - 1) + 1 + \ell - 2r\bigr)\binom{n}{2} = (\ell - 1)\binom{n}{2},$$
we obtain
$$\dim \pi_{\mathrm{reg}}(\chi) = q^{(\ell - 1)\binom{n}{2} - (n - d)} (q - 1)^{n - d} [n]!_q. \qquad \square$$

*Proof of Corollary 2.*
Since $|\mathrm{GL}_n(\mathcal{O}_\ell)| = q^{(\ell - 1)n^2 + \binom{n}{2}}(q - 1)^n [n]!_q$ and $|B(\mathcal{O}_\ell)| = q^{(\ell - 1)\frac{n(n+1)}{2} + \binom{n}{2}}(q - 1)^n$, we have
$$\dim I(\chi) = [G : B] = q^{(\ell - 1)\binom{n}{2}} [n]!_q.$$
Comparing with Theorem 1(4),
$$\dim \pi_{\mathrm{reg}}(\chi) = \left(1 - \frac{1}{q}\right)^{n - d} \dim I(\chi).$$
Because $\pi_{\mathrm{reg}}(\chi)$ is an irreducible constituent of $I(\chi)$, $I(\chi)$ is irreducible if and only if $\dim \pi_{\mathrm{reg}}(\chi) = \dim I(\chi)$, which holds if and only if $d = n$. $\square$

# 4. Comparison with the earlier proof [Dav26]

We read the proof file of [Dav26] at the merge commit. We have not refereed it and did not run its program `verify.py`. In [Dav26] the letters $m$ and $r$ are interchanged relative to ours ($m = \lfloor \ell/2 \rfloor$, $r = \lceil \ell/2 \rceil$ there), and $K = K_\ell^{\lfloor \ell/2 \rfloor}$, $K^+ = K_\ell^{\lceil \ell/2 \rceil}$.

**What is the same.** The statement proved, the matrix $\beta$, the subgroup $H$ (in [Dav26, Lemma 7(2)] $H = (I_G(\psi_\beta) \cap B)K^+$, which is our $(C \cap B)K_\ell^m$), the character $\mu_\chi = \tilde\rho$, the dimension formula and its derivation from $|\mathbb{F}_q[\bar\beta]^\times| = q^{n-d}(q-1)^d$, the class of rings (finite local principal ideal rings, any residue characteristic), and the argument that the inertia group lies over the Borel subgroup modulo $\varpi^{\lfloor \ell/2 \rfloor}$ and that $\tilde\rho$ is well defined and multiplicative ([Dav26, Lemma 7]; our Lemma 4(1)). Irreducibility of $\mathrm{Ind}_C^G\eta$ is proved in both by the identity-double-coset argument for a normal subgroup ([Dav26, Proposition 9(1)]). Several lemmas coincide with lemmas of [Dav26]: Lemma 1(1)–(3) is [Dav26, Lemma 1], with the same injectivity argument, and Lemma 1(4) is [Dav26, equations (3)–(4)]; the unit count $|\mathcal{O}_r[\beta]^\times| = q^{(r-1)n}|\mathbb{F}_q[\bar\beta]^\times|$ in Lemma 2(3) is [Dav26, Lemma 4(2)] (there for the superdiagonal $\beta$); Lemma 3(2) corresponds to [Dav26, Lemma 4(2)–(3)]; Lemma 3(3) is [Dav26, Lemma 3(1)], which [Dav26] applies over $\mathbb{F}_q$ in its Proposition 5; and the commutator expansion $x^{-1}y^{-1}xy = I_n + \varpi^{2r}(\widetilde{X}\widetilde{Y} - \widetilde{Y}\widetilde{X})$ in the proof of Lemma 4 is the one in [Dav26, Proposition 8].

**Where the arguments differ.**

1. *Uniqueness and multiplicity one.* [Dav26, Propositions 5–6 and Section 7] restricts $I(\chi)$ to $K_\ell^{\ell-1}$, counts the regular upper-triangular matrices over $\mathbb{F}_q$ with prescribed diagonal by an orbit–stabilizer argument for $B(\mathbb{F}_q)$, obtains $\dim I(\chi)_{\mathrm{reg}}$, embeds $\rho_\chi$ into $I(\chi)$ and compares dimensions. Here (Section 3.4) we follow Parashar's proof of [Par26, Theorem 6.8] for $n = 3$, $\ell = 2$, carried to general $n$ and $\ell$: every regular constituent lies over the $G$-orbit of $\psi_{\beta_0}$ (by restriction to $K_\ell^m$, Lemma 1(5) and Lemma 2(2) at level $\mathcal{O}_r$), and $\dim \mathrm{Hom}_G(\mathrm{Ind}_C^G\sigma, I(\chi))$ is computed for every $\sigma \in \mathrm{Irr}(C \mid \psi_{\beta_0})$: by Lemma 3(3), which is [Dav26, Lemma 3(1)], only the identity double coset of $C\backslash G/B$ contributes, which gives multiplicity $1$ for $\sigma \cong \eta$ and $0$ otherwise. This proof does not compute $\dim I(\chi)_{\mathrm{reg}}$; [Dav26] does not compute these Hom spaces for $\sigma \not\cong \eta$.
2. *The odd-level step.* For odd $\ell$ both proofs use the same commutator expansion and show that the stabilizer of $\tilde\rho|_{H \cap K_\ell^r}$ in $K_\ell^r$ is $H \cap K_\ell^r$. [Dav26, Proposition 8] finishes entrywise, with a lemma that a matrix whose commutator with $\beta$ is strictly upper triangular is upper triangular [Dav26, Lemma 3(2)]. Lemma 4 here finishes with the alternating form $\omega(X,Y) = \operatorname{tr}([\bar\beta_0, X]Y)$: its radical is $\mathbb{F}_q[\bar\beta_0]$, so $\mathfrak{b}(\mathbb{F}_q)$ is a Lagrangian subspace by a dimension count. That $\mathfrak{b}(\mathbb{F}_q)$ is maximal isotropic is Hill's result [Hil95, Lemma 4.5], as summarized in [Sta17, Section 5].
3. *Regularity of $\bar\beta_0$ and centralizers.* [Dav26, Lemma 4(1)–(2)] uses the cyclic vector $e_n$ of the superdiagonal $\beta$. Lemma 3(1) here uses a rank argument, and Lemma 2(1)–(2) treats any $\beta$ with regular reduction (needed for the orbit step in item 1).

**What this note adds.** Nothing in Theorem 1 is new, and most lemmas coincide with lemmas of [Dav26] (see "What is the same"). The note adds only: a second proof in which the multiplicity-one step follows Parashar's $\mathrm{GL}_3(\mathcal{O}_2)$ argument instead of a dimension count, and the last part of the odd-level step is a dimension count for an alternating form instead of an entrywise lemma; the irreducibility criterion stated with both directions (Corollary 2), which in [Dav26] is stated in one direction and follows in the other from its dimension formula; the relation of the construction to the earlier literature on regular representations (Shintani, Hill, Takase, Stasinski, Stasinski–Stevens, Crisp–Meir–Onn); and computer checks written separately from those of [Dav26]. Those checks cover fewer groups than the ones reported in [Dav26, Section 8], which include rank $4$, residue field $\mathbb{F}_4$ and a ramified ring.

# 5. Verification

The proofs in Section 3 do not depend on computation. As a check of the statements on concrete finite groups we wrote three programs in exact arithmetic. None uses floating point, and every success line is printed only after assertions that can fail.

**`verify/verify_exact_groups.py`** (Python 3, standard library). For $\mathrm{GL}_2$ over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{F}_2[t]/(t^2)$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{F}_2[t]/(t^3)$ (odd $\ell = 3$) and $\mathbb{Z}/9\mathbb{Z}$ it builds the conjugacy classes and evaluates character inner products in $\mathbb{Z}[\zeta_M]$ by reduction modulo the cyclotomic polynomial. For every character $\chi$ of $T$ it checks that $\tilde\rho$ is a homomorphism on $H$ (on a generating set whose closure is verified to be $H$), $\langle \pi_{\mathrm{reg}}, \pi_{\mathrm{reg}} \rangle = \langle \pi_{\mathrm{reg}}, I(\chi) \rangle = 1$, the dimension in Theorem 1(4), and $\langle I(\chi), I(\chi) \rangle = 1 \iff d = 2$. It checks that no other regular irreducible representation occurs: $\langle \mathrm{Ind}_{K_\ell^m}^G \psi_\beta, I(\chi)\rangle = 0$ for every regular orbit not containing $\beta_0$, and $\langle \mathrm{Ind}_{K_\ell^m}^G \psi_{\beta_0}, I(\chi) \rangle = \langle \mathrm{Ind}_{K_\ell^m}^G \psi_{\beta_0}, \pi_{\mathrm{reg}} \rangle$. It checks Lemmas 2 and 3 exhaustively over all matrices and all diagonals on $\mathrm{GL}_2$ over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{F}_2[t]/(t^2)$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$ and on $\mathrm{GL}_3(\mathbb{F}_2)$, $\mathrm{GL}_3(\mathbb{F}_3)$, and the Lagrangian property of Lemma 4 in $24$ cases with $n \le 4$, $q \le 5$ (Lemma 4 is checked by this program only). Three negative controls must come out as predicted: a non-regular $\beta_0$ has non-Borel conjugators, dropping the ordering condition in Lemma 3(3) admits a non-Borel conjugator, and a twisted $\tilde\rho$ has multiplicity $0$ in $I(\chi)$.

**`verify/verify_heisenberg_mackey.cpp`** (C++17, integer arithmetic; compiled and run by `run_cpp.sh`). It checks Lemmas 2 and 3 over all $86{,}016$ elements of $\mathrm{GL}_3(\mathbb{Z}/4\mathbb{Z})$ and of $\mathrm{GL}_3(\mathbb{F}_2[t]/(t^2))$ for $8$ diagonal patterns, with a non-regular tamper test. It computes Mackey double-coset intertwining numbers, and the vanishing over every other regular orbit, on $\mathrm{GL}_3(\mathbb{Z}/4\mathbb{Z})$ (all $8$ characters, and all extensions of $\psi_{\beta_0}$ to $C$), $\mathrm{GL}_2(\mathbb{Z}/16\mathbb{Z})$ ($\ell = 4$, all $64$ characters), $\mathrm{GL}_2(\mathbb{Z}/32\mathbb{Z})$ ($\ell = 5$, $25$ characters covering all $16$ pairs $(a_1, a_2)$) and $\mathrm{GL}_2(\mathbb{Z}/27\mathbb{Z})$ ($\ell = 3$, $16$ characters covering all $9$ pairs $(a_1,a_2)$). The last two use sampled characters only.

**`verify/stress.py`** (Python 3, standard library, no code shared with the two programs above). Part A counts, by brute force over $\mathbb{F}_q$ for $q \in \{2,3,4,5,7\}$ and $n \le 4$, the regular upper-triangular matrices with each prescribed diagonal and the units of $\mathbb{F}_q[\bar\beta_0]$, and checks that the regular part of $I(\chi)$ computed from them, the route of [Dav26], has the dimension of Theorem 1(4) for $2 \le \ell \le 6$. Part B builds $C$, $H$ and $\tilde\rho$ from their definitions on $\mathrm{GL}_2$ over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$, $\mathbb{Z}/16\mathbb{Z}$ and on $\mathrm{GL}_3(\mathbb{Z}/4\mathbb{Z})$, for every torus character, and checks by counting double cosets that $[G:H]$ is the dimension of Theorem 1(4), that $\langle \pi_{\mathrm{reg}}, \pi_{\mathrm{reg}}\rangle = \langle \pi_{\mathrm{reg}}, I(\chi)\rangle = 1$, and that $I(\chi)$ is irreducible exactly when $d = n$. It also computes the dimension of the regular part of $I(\chi)$ from the restriction to $K_\ell^{\ell-1}$ and checks that it equals $[G:H]$, so on these groups the regular part of $I(\chi)$ is one copy of $\pi_{\mathrm{reg}}(\chi)$. Part C checks the formula of Theorem 1(4) against the dimensions in [Par26, Theorem 1.1(2)] ($n = 2$, $\chi_1 \ne \chi_2$) and [Par26, Corollary 6.9] ($n = 3$, $\ell = 2$). Part D: $5$ mutations must be rejected (an exponent changed in the formula, "regular" replaced by "$n$ distinct eigenvalues", $\beta_0$ without its superdiagonal, $\tilde\rho$ built from another character with the same $a$, and $d$ counted modulo $\varpi^r$ instead of $\varpi$). It also checks that both Python programs refuse to run under `python3 -O`.

**What the programs do not check.** They check finite instances only, with $n \le 3$ for the group computations (and $n \le 4$ for the counts in Part A and for Lemma 4), and they do not check the general proof.

**Commands and output.** From the unpacked archive (Python 3.9 or later with assertions enabled, and a C++17 compiler called `c++`):

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify_exact_groups.py
sh run_cpp.sh
python3 stress.py
```

On an Apple M5 Max (one thread) the three runs took about 12 s, 3 s (including compilation) and 20 s; the logs in `logs/` record the exact times. The output of the run archived in `logs/` is (long lines wrapped, continuation lines indented):

```text
Verified GL_2(Z/4Z) [even l=2, mixed char 2]: |G|=96, all 4 chars chi, 16
    regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula +
    Dagar Conj 1.1 matched (0.01s).
Verified GL_2(F_2[t]/(t^2)) [even l=2, equal char 2]: |G|=96, all 4 chars chi, 16
    regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula +
    Dagar Conj 1.1 matched (0.02s).
Verified GL_2(Z/8Z) [ODD l=3, mixed char 2]: |G|=1536, all 16 chars chi, 64
    regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula +
    Dagar Conj 1.1 matched (0.39s).
Verified GL_2(F_2[t]/(t^3)) [ODD l=3, equal char 2]: |G|=1536, all 16 chars chi, 64
    regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula +
    Dagar Conj 1.1 matched (1.51s).
Verified GL_2(Z/9Z) [even l=2, mixed char 3]: |G|=3888, all 36 chars chi, 324
    regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula +
    Dagar Conj 1.1 matched (1.80s).
Verified Lemmas 2-3 exhaustively over all diagonals and matrices on GL_2(Z/4Z,
    F_2[t]/(t^2), Z/8Z, Z/9Z) and GL_3(F_2, F_3); Lemma 4 Lagrangian property on 24
    cases up to n=4, p=5.
Negative tamper tests: non-regular beta_0 gave 80 non-Borel conjugators;
    swapped-diagonal conjugator found; twisted regular irrep gave multiplicity 0 --
    all caught.
All assertions succeeded in 11.20s.
```

```text
Exhaustive Lemmas 2-3 on GL_3(Z/4Z) (all 86,016 matrices, 8 diagonal patterns + tamper
    test): matched.
Exhaustive Lemmas 2-3 on GL_3(F_2[t]/(t^2)) (all 86,016 matrices, 8 diagonal patterns
    + tamper test): matched.
Exact Mackey verification on GL_3(Z/4Z) (|G|=86,016, all 8 chars chi, all 8 regular
    orbits + all extensions): matched.
Exact Mackey verification on GL_2(Z/16Z) (|G|=24576, ell=4, 64 chars chi, all 16
    regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.
Exact Mackey verification on GL_2(Z/32Z) (|G|=393216, ell=5, 25 chars chi, all 16
    regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.
Exact Mackey verification on GL_2(Z/27Z) (|G|=314928, ell=3, 16 chars chi, all 9
    regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.
All C++17 exact assertions succeeded in 2.21113s.
```

```text
Part A: regular upper-triangular counts and units of F_q[beta] match Theorem 1(4) in
    2120 cases (n = 2, 3, 4; q = 2, 3, 4, 5, 7; l = 2 to 6).
Part B: GL_2(Z/4Z) (order 96), all 4 torus characters: [G:H] = Theorem 1(4), <pi,pi> =
    <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.
Part B: GL_2(Z/8Z) (order 1536), all 16 torus characters: [G:H] = Theorem 1(4),
    <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d =
    n.
Part B: GL_2(Z/9Z) (order 3888), all 36 torus characters: [G:H] = Theorem 1(4),
    <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d =
    n.
Part B: GL_2(Z/16Z) (order 24576), all 64 torus characters: [G:H] = Theorem 1(4),
    <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d =
    n.
Part B: GL_3(Z/4Z) (order 86016), all 8 torus characters: [G:H] = Theorem 1(4),
    <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d =
    n.
Part C: Theorem 1(4) agrees with the n = 2 (Casselman, chi_1 != chi_2) and n = 3, l =
    2 dimensions for 25 prime powers q < 60; d < n gives a proper constituent.
Part D: 5 mutations rejected; python -O refused by both Python programs.
All stress assertions held.
```

Printed times vary with the machine and the Python version.

# 6. Scope and limits

- **Priority.** Theorem 1 and Corollary 2 were first proved in [Dav26]. This note is a second proof; that it was written without knowledge of [Dav26] is the author's account and is not documented in the archive. Its multiplicity-one argument is Parashar's for $\mathrm{GL}_3(\mathcal{O}_2)$ carried to general $n$ and $\ell$. We read [Dav26] but did not referee it.
- **Review status.** The proofs in Section 3 are on paper and have not been formalized in a proof assistant. They were checked by AI referees, not by specialists, and the note has not been peer reviewed.
- **Read and unread sources.** We read the arXiv sources of Parashar [Par26], Dagar [Dag26], Stasinski [Sta17], Stasinski–Stevens [SS17] and Crisp–Meir–Onn [CMO21] (and inspected [CMO19]), and the proof file of [Dav26]. We did not read the published papers of Casselman [Cas73], Shintani [Shi68], Hill [Hil95] or Takase [Tak16]. Casselman's theorem is cited as summarized in [Par26, Theorem 1.1], and Shintani, Hill and Takase as summarized in [Sta17, Sections 4–5]. Section 3 does not use these unread sources as black boxes; every lemma is proved there.
- **The case $\ell = 1$.** Theorem 1 and Corollary 2 assume $\ell \ge 2$, as both conjectures do. Over $\mathbb{F}_q$ ($\ell = 1$) the congruence-kernel definition of a regular representation does not apply.
- **Non-regular constituents.** Theorem 1 determines only the regular part of $I(\chi)$ and the irreducibility criterion; it does not determine the non-regular constituents when $d < n$.

# 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# 8. Changes in version 2

Version 1 (doi:10.5281/zenodo.25556446) stated that the verification programs run with Python 3.8 or later. `verify/verify_exact_groups.py` uses `math.lcm`, which was added in Python 3.9, so on Python 3.8 it stops with an error. Version 2 corrects the stated minimum in Section 5 to Python 3.9. The mathematics and the programs are unchanged. The logs come from a fresh run, so the run times that the programs print differ, and those quoted in Section 5 now read about 12 s, 3 s and 20 s instead of 14 s, 5 s and 20 s; nothing else differs apart from the version number, the DOI and this note.

# References

- [Cas73] W. Casselman, *The restriction of a representation of $\mathrm{GL}_2(k)$ to $\mathrm{GL}_2(\mathfrak{o})$*, Math. Ann. **206** (1973), 311–318, doi:10.1007/bf01355984 (cited as summarized in [Par26, Theorem 1.1]).
- [CMO19] T. Crisp, E. Meir, and U. Onn, *A variant of Harish-Chandra functors*, J. Inst. Math. Jussieu **18** (2019), no. 5, 993–1049, doi:10.1017/s1474748017000305, arXiv:1607.04486v1.
- [CMO21] T. Crisp, E. Meir, and U. Onn, *Principal series for general linear groups over finite commutative rings*, Comm. Algebra **49** (2021), no. 11, 4857–4868, doi:10.1080/00927872.2021.1931264, arXiv:1704.05575v2.
- [Dag26] P. Dagar, *Parabolically induced representations of $\mathrm{GL}_n(\mathcal{O}_\ell)$*, 2026, arXiv:2610.15762v1.
- [Dav26] Cinna Davis (GitHub user 1337isnot1337), *Prove Parashar's regular constituent conjecture for $\mathrm{GL}_n(\mathcal{O}_\ell)$*, pull request #1290 to github.com/1337isnot1337/solved-conjectures, merged 8 December 2026, 15:16 UTC (merge commit `2d78bafe10f8`), <https://github.com/1337isnot1337/solved-conjectures/pull/1290>. The proof is in the file `PROOF.md` of that pull request.
- [Hil95] G. Hill, *Regular elements and regular characters of $\mathrm{GL}_n(\mathcal{O})$*, J. Algebra **174** (1995), no. 2, 610–635 (cited as summarized in [Sta17, Sections 4–5]), doi:10.1006/jabr.1995.1143.
- [Par26] A. Parashar, *Structure of principal series representations of $\mathrm{GL}_3(\mathcal{O}_2)$*, 2026, arXiv:2611.35876v1.
- [Shi68] T. Shintani, *On certain square-integrable irreducible unitary representations of some $\mathfrak{p}$-adic linear groups*, J. Math. Soc. Japan **20** (1968), no. 3, 522–565, doi:10.2969/jmsj/02030522 (cited as summarized in [Sta17, Section 4]).
- [SS17] A. Stasinski and S. Stevens, *The regular representations of $\mathrm{GL}_N$ over finite local principal ideal rings*, Bull. Lond. Math. Soc. **49** (2017), no. 6, 1066–1084, doi:10.1112/blms.12099, arXiv:1611.04796v1.
- [Sta17] A. Stasinski, *Representations of $\mathrm{GL}_N$ over finite local principal ideal rings - an overview*, 2017, arXiv:1704.03661v1.
- [Tak16] K. Takase, *Regular characters of $\mathrm{GL}(\mathcal{O})$ and Weil representations over finite fields*, J. Algebra **449** (2016), 184–213, doi:10.1016/j.jalgebra.2015.10.021 (cited as summarized in [Sta17, Section 5]).
