---
title: "Sharp Gaussian-Mass Maximality for Integral Unimodular Lattices Through Rank $51$ and Even Unimodular Lattices of Rank $56$ (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-06 · Preprint, not peer reviewed"
---

# Abstract

We prove that for every positive-definite integral unimodular lattice $L \subset \mathbb{R}^n$ of rank $1 \le n \le 51$ and every $t > 0$, the Gaussian mass $\Theta_L(t) = \sum_{x \in L} e^{-\pi t \|x\|^2}$ satisfies $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$, with equality for a single $t > 0$ if and only if $L \cong \mathbb{Z}^n$ (Theorem 3). We also give a standalone proof of the strict inequality $\Theta_L(t) < \Theta_{\mathbb{Z}^{48}}(t)$ for every positive-definite even unimodular lattice of rank $48$ (Theorem 2), and prove $\Theta_L(t) < \Theta_{\mathbb{Z}^{56}}(t)$ for every positive-definite even unimodular lattice of rank $56$ (Theorem 4). The method combines a general $D_r$-gluing theta reduction for $r \ge 5$ (Theorem 1), root-sublattice shell lower bounds ($N_6(D_r) \ge 64\binom{r}{6}$ in $M_{24}(\mathrm{SL}_2(\mathbb{Z}))$ and $N_8(A_r) \ge \binom{r+1}{4}\binom{r-3}{4}$ in $M_{28}(\mathrm{SL}_2(\mathbb{Z}))$), and exact two-piece single-pivot rational polynomial identities over $\mathbb{Q}$ in Hecke and shadow variables. All reduction arguments are proved in prose; all finite polynomial positivity checks are certified over $\mathbb{Q}$ by exact Sturm root counting in two scripts: `verify_unimodular_proof.py` (SymPy) and `referee/independent_verify.py` (Python standard library only, written separately). The two scripts use independent exact arithmetic but read the same stored basis choices and pivot brackets (`odd_33_51_certificates.json`), so the second is an independent exact re-check of the same certificates, not an independent search for certificates. **Dependencies:** Theorem 2 is standalone. Theorems 3 and 4 depend on Kominers (arXiv:2606.01347v1, unrefereed, one version): Theorem 1.1 for the base case $n \le 32$, Proposition 5.1 for even rank $40$, Lemma 6.1 (norm-$1$ splitting), and the Hecke/shadow Lemmas 2.3, 3.1, 3.3. The strongest prior results known to us are Kominers (arXiv:2606.01347v1, Theorem 1.1: all integral unimodular ranks $n \le 32$ and even rank $40$), unrefereed Zenodo preprints by Uygun (Nov 27, 2026, doi:10.5281/zenodo.24602692, claiming ranks $33 \le n \le 44$), and Shi–Dai–Solé (arXiv:2611.19749v3, Theorems 3–5: extremal unimodular lattices and genus averages). This is a preprint and has not been peer reviewed.

---

# 1. Conventions, Prior Work, and Main Theorems

For a full-rank lattice $L \subset \mathbb{R}^n$ and $t > 0$, set $q = e^{-\pi t} \in (0, 1)$ (equivalently $q = e^{-t_K}$ in Kominers's convention, where $t_K = \pi t$; the two conventions parameterize the same interval $q \in (0, 1)$). The Gaussian mass / theta series of $L$ is
$$\Theta_L(q) = \sum_{x \in L} q^{\|x\|^2} = \sum_{x \in L} e^{-\pi t \|x\|^2}.$$
The classical Jacobi theta constants are
$$\vartheta_2(q) = \sum_{m \in \mathbb{Z}} q^{(m+1/2)^2}, \qquad \vartheta_3(q) = \sum_{m \in \mathbb{Z}} q^{m^2}, \qquad \vartheta_4(q) = \sum_{m \in \mathbb{Z}} (-1)^m q^{m^2},$$
so that $\Theta_{\mathbb{Z}^n}(q) = \vartheta_3(q)^n$. For $0 < q < 1$, we have $\vartheta_2(q) > 0$, $\vartheta_3(q) > 0$, $\vartheta_4(q) > 0$ (by the Jacobi triple-product formula), and Jacobi's identity $\vartheta_3(q)^4 = \vartheta_2(q)^4 + \vartheta_4(q)^4$. Following Kominers (arXiv:2606.01347v1, Section 2), we set $\tau = it$ (so $Q = e^{2\pi i \tau} = q^2$) and define
$$\Delta_8(q) = \frac{\vartheta_2(q)^4 \vartheta_4(q)^4}{16}, \qquad u(q) = \frac{\Delta_8(q)}{\vartheta_3(q)^8}, \qquad e(q) = 1 - 16 u(q) = \frac{E_4(\tau)}{\vartheta_3(q)^8},$$
where $E_4(\tau) = 1 + 240 \sum_{m \ge 1} \sigma_3(m) Q^m = \frac{1}{2}(\vartheta_2^8 + \vartheta_3^8 + \vartheta_4^8)$, and $\Delta(\tau) = Q \prod_{m \ge 1}(1 - Q^m)^{24} = \frac{1}{256}\vartheta_2^8 \vartheta_3^8 \vartheta_4^8$. By AM–GM on Jacobi's identity, $0 < u(q) \le 1/64$ (Kominers, arXiv:2606.01347v1, Lemma 2.1); the bound $3/4 \le e < 1$ follows from $e = 1 - 16u$ and is stated as Eq. (12) in Kominers, Section 5. For all $0 < q < 1$:
$$0 < u(q) \le \frac{1}{64}, \qquad \frac{3}{4} \le e(q) < 1, \qquad \frac{\Delta}{\vartheta_3^{24}} = u^2.$$

### Prior Work and Literature Search

- **Regev–Stephens-Davidowitz** (arXiv:1611.05979v6; *Ann. of Math.* 199 (2024), 1–49, doi:10.4007/annals.2024.199.1.1). Posed as a more ambitious open goal (Section 1.5, Eq. (4), stated there in terms of $\rho_s$) the inequality $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ for all stable lattices $L \subset \mathbb{R}^n$ and all $t > 0$; proved the inequality for every full-rank lattice $\mathcal{L} \subset \mathbb{R}^n$ satisfying $\operatorname{covol}(\mathcal{L}') \ge 1$ for all nonzero sublattices $\mathcal{L}' \subseteq \mathcal{L}$ whenever $t \ge (n+2)/(2\pi)$ or $t \le 2\pi/(n+2)$ (Theorem 1.6), covering all $t > 0$ for $n \le 4$. Every positive-definite integral unimodular lattice is automatically stable (every nonzero sublattice has positive-integer squared covolume).
- **Kominers (arXiv:2606.01347v1, Theorem 1.1):** Proved $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ ($t > 0$, equality iff $L \cong \mathbb{Z}^n$) for every positive-definite integral unimodular lattice of rank $n \le 32$, and $\Theta_L(t) < \Theta_{\mathbb{Z}^{40}}(t)$ for every even unimodular lattice of rank $40$. Left open odd rank $33$ and even rank $48$ (Section 7). Our Hecke and shadow setup follows Kominers (arXiv:2606.01347v1, Sections 2–3), who in turn uses Hecke (1940), Elkies (1995, doi:10.4310/MRL.1995.v2.n5.a9) and the shadow theory of Rains and Sloane (J. Number Theory 73 (1998), 359–389, as cited by Kominers; arXiv:math/0207294); we did not re-derive these facts from the primary sources, and the proofs below use them in the form stated by Kominers.
- **Ender Uygun** (unrefereed Zenodo preprints: Sept 2026 concept records doi:10.5281/zenodo.22250351 and doi:10.5281/zenodo.22252046; Nov 27, 2026 versions doi:10.5281/zenodo.24602692 and doi:10.5281/zenodo.24602654, together with individual rank $40$–$44$ certificates such as doi:10.5281/zenodo.24600803 and doi:10.5281/zenodo.24601913). Records 24602692 and 24602654 hold the same bundled PDF ("33v44.pdf"), so they are one document, not two independent claims. Unrefereed preprints claiming proofs of Gaussian-mass maximality for all integral unimodular lattices of ranks $33 \le n \le 44$, using subleading shadow-positivity couplings and (for ranks $42$–$44$) discriminant-form root-system exclusions. Stops at rank $44$.
- **Shi–Dai–Solé (arXiv:2611.19749v3, updated Dec 2, 2026):** Proved strict inequality for *extremal* Type II lattices (Theorem 3), *extremal* Type I lattices (Theorem 5), Type II genus averages (Theorem 4), and certain code-based Construction $A_4$/$A_6$ averages and higher-genus bounds. Does not cover general non-extremal even unimodular lattices of rank $\ge 48$ or general non-extremal odd unimodular lattices.

We found no earlier proof of Theorem 1 ($D_r$-gluing reduction for $r \ge 5$), of general integral unimodular Gaussian-mass maximality in ranks $45 \le n \le 51$, or of general even unimodular Gaussian-mass maximality in ranks $48$ or $56$ (searched arXiv, Zenodo, and the web on 2026-12-06; OpenAlex was rate-limited (HTTP 429) on 2026-12-06, so its list of works citing Regev–Stephens-Davidowitz 2024 and Kominers 2026 was not used; this is not a claim of priority). Our method also gives a uniform, discriminant-form-free proof for ranks $33 \le n \le 44$ that does not use Uygun's preprints.

### Main Results

**Theorem 1 ($D_r$-Gluing Reduction).** *Let $L \subset \mathbb{R}^n$ be a positive-definite integral unimodular lattice with no norm-$1$ vectors that contains a sublattice isometric to the root lattice $D_r$ with $r \ge 5$. Then there exists a positive-definite integral unimodular lattice $M'$ of rank $n - r$ (with $M' = \{0\}$ and $\Theta_{\{0\}}(q) = 1$ if $r = n$) such that for every $0 < q < 1$,*
$$\Theta_L(q) \le \frac{\vartheta_3(q)^r + \vartheta_4(q)^r + \vartheta_2(q)^r}{2}\,\Theta_{M'}(q) < \vartheta_3(q)^r\,\Theta_{M'}(q).$$
*In particular, if $\Theta_{M'}(q) \le \vartheta_3(q)^{n-r}$ for all $0 < q < 1$, then $\Theta_L(q) < \vartheta_3(q)^n$ for all $0 < q < 1$.*

**Theorem 2 (Standalone Even Unimodular Rank $48$).** *For every positive-definite even unimodular lattice $L$ of rank $48$ and every $t > 0$,*
$$\Theta_L(t) < \Theta_{\mathbb{Z}^{48}}(t).$$
*(The proof of Theorem 2 is completely self-contained and does not depend on Theorem 1, odd unimodular lattices, or prior rank-$\le 44$ results.)*

**Theorem 3 (All Integral Unimodular Lattices Through Rank $51$).** *For every positive-definite integral unimodular lattice $L$ of rank $1 \le n \le 51$ and every $t > 0$,*
$$\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t).$$
*Equality holds for a single $t > 0$ if and only if $L \cong \mathbb{Z}^n$, in which case equality holds for all $t > 0$.*

**Theorem 4 (Even Unimodular Rank $56$).** *For every positive-definite even unimodular lattice $L$ of rank $56$ and every $t > 0$,*
$$\Theta_L(t) < \Theta_{\mathbb{Z}^{56}}(t).$$

---

# 2. Proof of Theorem 1 ($D_r$-Gluing Reduction) and $E_8$-Splitting

We first record two standard facts used in the proof.

**Lemma 2.1 (Gaussian Translate Inequality; Micciancio–Regev 2007, doi:10.1137/S0097539705447360, Lemma 2.9).** *For any full-rank lattice $\Lambda \subset \mathbb{R}^k$, any vector $v \in \mathbb{R}^k$, and any $t > 0$ ($q = e^{-\pi t}$),*
$$\Theta_{v + \Lambda}(q) \le \Theta_{\Lambda}(q).$$
*Proof.* Applying Poisson summation to $f(x) = e^{-\pi t \|x + v\|^2}$, whose Fourier transform is $\widehat{f}(y) = t^{-k/2} e^{2\pi i \langle y, v \rangle} e^{-\pi \|y\|^2/t}$, and pairing $y$ with $-y$ in $\Lambda^*$:
$$\Theta_{v + \Lambda}(q) = \frac{t^{-k/2}}{\operatorname{covol}(\Lambda)} \sum_{y \in \Lambda^*} \cos\bigl(2\pi \langle y, v \rangle\bigr) e^{-\pi \|y\|^2 / t} \le \frac{t^{-k/2}}{\operatorname{covol}(\Lambda)} \sum_{y \in \Lambda^*} e^{-\pi \|y\|^2 / t} = \Theta_{\Lambda}(q). \qquad \square$$

**Lemma 2.2 ($E_8$-Splitting).** *If a positive-definite integral unimodular lattice $L$ of rank $n \ge 8$ contains a sublattice isometric to $E_8$, then $L \cong E_8 \oplus M$ orthogonally for a positive-definite integral unimodular lattice $M$ of rank $n - 8$ (with $M = \{0\}$ and $\Theta_{\{0\}}(q) = 1$ if $n = 8$), and $\Theta_L(q) = \Theta_{E_8}(q)\Theta_M(q) < \vartheta_3(q)^8 \Theta_M(q)$ for all $0 < q < 1$.*
*Proof.* Let $V = \operatorname{span}_{\mathbb{R}}(E_8)$. For every $x \in L$, its orthogonal projection $\pi_V(x)$ satisfies $\langle \pi_V(x), y \rangle = \langle x, y \rangle \in \mathbb{Z}$ for all $y \in E_8$, so $\pi_V(x) \in E_8^* = E_8 \subseteq L$. Hence $x - \pi_V(x) \in L \cap V^\perp =: M$, giving the orthogonal decomposition $L = E_8 \oplus M$ with $\operatorname{disc}(M) = \operatorname{disc}(L)/\operatorname{disc}(E_8) = 1$ (where $\operatorname{disc}(\Lambda) = \det(\mathrm{Gram}(\Lambda)) = \operatorname{covol}(\Lambda)^2$, and $M = \{0\}$ if $n = 8$). Finally, $\Theta_{E_8}(q)/\vartheta_3(q)^8 = E_4(\tau)/\vartheta_3(q)^8 = 1 - 16 u(q) < 1$ for all $0 < q < 1$. $\square$

### Proof of Theorem 1

Let $L \subset \mathbb{R}^n$ be a positive-definite integral unimodular lattice with no norm-$1$ vectors, and suppose $D_r \subseteq L$ is an isometric copy of $D_r = \{x \in \mathbb{Z}^r : \sum_{i=1}^r x_i \in 2\mathbb{Z}\}$ with $r \ge 5$. Put $V = \operatorname{span}_{\mathbb{R}}(D_r)$ and let $\widetilde{D} = L \cap V$ be the primitive closure of $D_r$ in $L$.

Since $D_r \subseteq \widetilde{D}$ and $\widetilde{D}$ is integral, we have $D_r \subseteq \widetilde{D} \subseteq \widetilde{D}^* \subseteq D_r^*$. Recall that $\operatorname{disc}(D_r) = [D_r^* : D_r] = 4$ and $D_r^* / D_r = \{[0], [1], [2], [3]\}$ with coset representatives
$$[0] = 0, \qquad [2] = e_1 = (1, 0, \dots, 0), \qquad [1] = \bigl(\tfrac{1}{2}, \tfrac{1}{2}, \dots, \tfrac{1}{2}\bigr), \qquad [3] = \bigl(-\tfrac{1}{2}, \tfrac{1}{2}, \dots, \tfrac{1}{2}\bigr).$$
For every $r \ge 1$ (regardless of parity), $2[2] = [0]$ (since $2e_1 \in D_r$) and $[1] + [2] = [3]$ (since $[1] + [2] - [3] = 2e_1 \in D_r$). Moreover $\langle [1], [2] \rangle = \frac{1}{2} \notin \mathbb{Z}$, so $D_r^*$ is not integral; thus $[\widetilde{D} : D_r] \in \{1, 2\}$.

**Case 1: $[\widetilde{D} : D_r] = 2$.**  
The subgroup $\widetilde{D} / D_r \le D_r^* / D_r$ of order $2$ cannot be $\{[0], [2]\}$, because $D_r \cup (D_r + [2]) = \mathbb{Z}^r$ contains the norm-$1$ vector $e_1$, contradicting that $L$ has no norm-$1$ vectors. When $r$ is odd, $D_r^* / D_r \cong \mathbb{Z}/4\mathbb{Z}$ has $\{[0], [2]\}$ as its unique order-$2$ subgroup, so Case 1 cannot occur. When $r$ is even, the only remaining order-$2$ subgroups are $\{[0], [1]\}$ and $\{[0], [3]\}$, both giving lattices isometric to $D_r^+ = D_r \cup (D_r + [1])$, which is integral if and only if $\|[1]\|^2 = r/4 \in \mathbb{Z}$, i.e., $4 \mid r$ (hence $r \ge 8$). Since $\operatorname{disc}(\widetilde{D}) = \operatorname{disc}(D_r)/2^2 = 1$, $\widetilde{D}$ is unimodular. Just as in Lemma 2.2, $L = \widetilde{D} \oplus M'$ orthogonally with $M' = L \cap V^\perp$ positive-definite integral unimodular of rank $n - r$ (possibly $\{0\}$ if $r = n$). Since $\Theta_{D_r^+}(q) = \frac{1}{2}(\vartheta_3(q)^r + \vartheta_4(q)^r + \vartheta_2(q)^r)$, we obtain equality in the first bound of Theorem 1:
$$\Theta_L(q) = \frac{\vartheta_3(q)^r + \vartheta_4(q)^r + \vartheta_2(q)^r}{2}\,\Theta_{M'}(q).$$

**Case 2: $[\widetilde{D} : D_r] = 1$, i.e., $D_r = L \cap V$ is primitive in $L$.**  
Since $\operatorname{disc}(D_r) = 4 \ne 1 = \operatorname{disc}(L)$, we must have $r < n$. Put $M = L \cap V^\perp$. Because $D_r \subseteq L$, every $x \in L$ satisfies $\pi_V(x) \in D_r^*$ and hence $4\pi_V(x) \in D_r \subseteq L$, so $4\pi_{V^\perp}(x) = 4x - 4\pi_V(x) \in L \cap V^\perp = M$; thus $M$ has full rank $n - r \ge 1$ in $V^\perp$ and is primitive in $L$. Moreover $D_r \subseteq \pi_V(L) \subseteq D_r^*$ (so $\pi_V(L)$ is a lattice in $V$ and double-dualizes to itself), and because $L = L^*$, we have $\pi_V(L)^* = L^* \cap V = L \cap V = D_r$, whence $\pi_V(L) = D_r^*$ with kernel $M$, and symmetrically $\pi_{V^\perp}(L) = M^*$ with kernel $D_r$. Consequently, $L / (D_r \oplus M)$ is the graph of a group isomorphism $\phi : D_r^* / D_r \xrightarrow{\sim} M^* / M$, giving $\operatorname{disc}(M) = |M^* / M| = 4$ and the disjoint coset decomposition
$$L = (D_r \oplus M) \;\sqcup\; \bigl((D_r + [2]) \oplus (M + v_2)\bigr) \;\sqcup\; \bigl((D_r + [1]) \oplus (M + v_1)\bigr) \;\sqcup\; \bigl((D_r + [3]) \oplus (M + v_3)\bigr),$$
where $v_1, v_2, v_3 \in M^*$ represent $\phi([1]), \phi([2]), \phi([3])$.

Define $M' := M \cup (M + v_2)$. Since $2[2] = [0]$ and $\phi$ is an isomorphism, $v_2 \notin M$ and $2v_2 \in M$, so $M'$ is a full-rank lattice in $V^\perp$ with $[M' : M] = 2$, hence $\operatorname{disc}(M') = \operatorname{disc}(M)/2^2 = 1$. Moreover, $M'$ is integral: for any $x \in M$, both $x$ and $e_1 + v_2$ lie in $L$ with $e_1 \perp M$, so $\langle v_2, x \rangle = \langle e_1 + v_2, x \rangle \in \mathbb{Z}$, and $\|v_2\|^2 = \|e_1 + v_2\|^2 - \|e_1\|^2 = \|e_1 + v_2\|^2 - 1 \in \mathbb{Z}$. Thus $M'$ is a positive-definite integral unimodular lattice of rank $n - r$.

Furthermore, since $[1] + [2] = [3]$ and $\phi$ is a group isomorphism, $v_1 + v_2 \equiv v_3 \pmod{M}$ with $M + v_1$ and $M + v_3$ disjoint; hence
$$v_1 + M' = (v_1 + M) \sqcup (v_1 + v_2 + M) = (M + v_1) \sqcup (M + v_3).$$

Now compute the theta series of the four $D_r$-cosets. From $\vartheta_3(q)^r = \sum_{x \in \mathbb{Z}^r} q^{\|x\|^2}$ and $\vartheta_4(q)^r = \sum_{x \in \mathbb{Z}^r} (-1)^{\sum x_i} q^{\|x\|^2}$, we have
$$\Theta_{D_r}(q) = \frac{\vartheta_3(q)^r + \vartheta_4(q)^r}{2}, \qquad \Theta_{D_r + [2]}(q) = \frac{\vartheta_3(q)^r - \vartheta_4(q)^r}{2}.$$
The disjoint union $(D_r + [1]) \sqcup (D_r + [3])$ equals $(\mathbb{Z} + \frac{1}{2})^r$ (whose theta series is $\vartheta_2(q)^r$), and negating the first coordinate is an isometry of $\mathbb{R}^r$ mapping $D_r + [1]$ bijectively onto $D_r + [3]$; hence $\Theta_{D_r + [1]}(q) = \Theta_{D_r + [3]}(q) = \frac{1}{2}\vartheta_2(q)^r$. Substituting into the coset decomposition of $L$ and regrouping gives the exact identity
$$\begin{aligned}
\Theta_L(q) &= \frac{\vartheta_3(q)^r + \vartheta_4(q)^r}{2}\,\Theta_M(q) + \frac{\vartheta_3(q)^r - \vartheta_4(q)^r}{2}\,\Theta_{M + v_2}(q) + \frac{\vartheta_2(q)^r}{2}\,\bigl(\Theta_{M + v_1}(q) + \Theta_{M + v_3}(q)\bigr) \\
&= \frac{\vartheta_3(q)^r}{2}\,\Theta_{M'}(q) + \frac{\vartheta_4(q)^r}{2}\,\bigl(\Theta_M(q) - \Theta_{M + v_2}(q)\bigr) + \frac{\vartheta_2(q)^r}{2}\,\Theta_{v_1 + M'}(q).
\end{aligned}$$
For all $0 < q < 1$, we have $\vartheta_4(q) > 0$, $\Theta_{M + v_2}(q) \ge 0$ (so $\Theta_M(q) - \Theta_{M+v_2}(q) \le \Theta_M(q) + \Theta_{M+v_2}(q) = \Theta_{M'}(q)$), $\vartheta_2(q) > 0$, and $\Theta_{v_1 + M'}(q) \le \Theta_{M'}(q)$ by Lemma 2.1. Hence
$$\Theta_L(q) \le \frac{\vartheta_3(q)^r + \vartheta_4(q)^r + \vartheta_2(q)^r}{2}\,\Theta_{M'}(q).$$

**Strict inequality for $r \ge 5$ (both cases).** Set $a = \vartheta_2(q)^4 / \vartheta_3(q)^4$. For $0 < q < 1$, Jacobi's identity gives $a \in (0, 1)$ and $\vartheta_4(q)^4 / \vartheta_3(q)^4 = 1 - a \in (0, 1)$. Since $r/4 > 1$, we have $a^{r/4} < a$ and $(1 - a)^{r/4} < 1 - a$, whence
$$\left(\frac{\vartheta_2(q)}{\vartheta_3(q)}\right)^r + \left(\frac{\vartheta_4(q)}{\vartheta_3(q)}\right)^r = a^{r/4} + (1 - a)^{r/4} < a + (1 - a) = 1.$$
Therefore $\frac{1}{2}(\vartheta_3(q)^r + \vartheta_4(q)^r + \vartheta_2(q)^r) < \vartheta_3(q)^r$ strictly for all $0 < q < 1$, completing the proof of Theorem 1. $\square$

---

# 3. Proof of Theorem 2 (Standalone Even Unimodular Rank $48$)

Let $L$ be any positive-definite even unimodular lattice of rank $48$, and write $N_{2k} = \#\{x \in L : \|x\|^2 = 2k\}$. Its theta series $\Theta_L(\tau) = \sum_{k \ge 0} N_{2k} Q^k$ ($Q = q^2$) lies in $M_{24}(\mathrm{SL}_2(\mathbb{Z}))$, which has dimension $3$ with basis $\{E_4^6, E_4^3 \Delta, \Delta^2\}$:
$$\begin{aligned}
E_4^6 &= 1 + 1440 Q + 876960 Q^2 + 292072320 Q^3 + O(Q^4), \\
E_4^3 \Delta &= Q + 696 Q^2 + 162252 Q^3 + O(Q^4), \\
\Delta^2 &= Q^2 - 48 Q^3 + O(Q^4).
\end{aligned}$$
Writing $\Theta_L = E_4^6 + c_1 E_4^3 \Delta + c_2 \Delta^2$ and comparing coefficients of $Q^1, Q^2, Q^3$ yields
$$c_1 = N_2 - 1440, \qquad c_2 = N_4 - 696 N_2 + 125280, \qquad N_6 = 52416000 + 195660 N_2 - 48 N_4.$$
Eliminating $N_4$ in favor of $(N_2, N_6)$ gives the exact identity
$$c_2 = 1217280 + \frac{13521}{4} N_2 - \frac{1}{48} N_6.$$
Dividing $\Theta_L = E_4^6 + c_1 E_4^3 \Delta + c_2 \Delta^2$ by $\vartheta_3^{48}$ and using $E_4 / \vartheta_3^8 = e = 1 - 16 u$ and $\Delta / \vartheta_3^{24} = u^2$ yields
$$1 - \frac{\Theta_L}{\vartheta_3^{48}} = \bigl(1 - F_0(u)\bigr) - A_{48}(u)\,N_2 + B_{48}(u)\,N_6,$$
where
$$\begin{aligned}
1 - F_0(u) &= 96 u - 2400 u^2 + 12800 u^3 - 1094400 u^4 + 393216 u^5 - 16777216 u^6, \\
A_{48}(u) &= u^2 - 48 u^3 + \frac{16593}{4} u^4 - 4096 u^5, \\
B_{48}(u) &= \frac{u^4}{48}.
\end{aligned}$$
On $(0, 1/64]$, we have $B_{48}(u) > 0$, $A_{48}(u) > 0$ (as $(1 - 16u)^3 u^2 + \frac{13521}{4} u^4 > 0$, also Sturm-verified), and $1 - F_0(u) > 0$ (exact Sturm check on $(1 - F_0(u))/u$ over $[0, 1/64]$, where its values at $0$ and $1/64$ are $96$ and $57.4580\dots$, with $0$ roots).

Now let $R = \operatorname{span}_{\mathbb{Z}}\{x \in L : \|x\|^2 = 2\} \subseteq L$ be the root sublattice of $L$. Since $L$ is positive-definite and integral, $R$ decomposes as an orthogonal direct sum $R = \bigoplus_{i=1}^m R_i$ of irreducible simply laced ADE root lattices ($A_r$, $D_r$, $E_6$, $E_7$, $E_8$) with total rank $\sum_{i=1}^m r_i \le 48$ and $N_2(L) = \sum_{i=1}^m N_2(R_i)$. Because $R_1, \dots, R_m$ are mutually orthogonal sublattices of $L$, their norm-$6$ shells are pairwise disjoint subsets of the norm-$6$ shell of $L$, so
$$N_6(L) \ge N_6(R) \ge \sum_{i=1}^m N_6(R_i).$$
Since $B_{48}(u) > 0$, substituting this lower bound gives
$$1 - \frac{\Theta_L}{\vartheta_3^{48}} \ge \bigl(1 - F_0(u)\bigr) - \sum_{i=1}^m \bigl(A_{48}(u)\,N_2(R_i) - B_{48}(u)\,N_6(R_i)\bigr).$$
We prove that **every** irreducible ADE component $R_i$ of rank $r_i \le 48$ satisfies the per-rank strict inequality
$$A_{48}(u)\,N_2(R_i) - B_{48}(u)\,N_6(R_i) < \frac{r_i}{48}\,\bigl(1 - F_0(u)\bigr) \qquad \text{for all } u \in (0, 1/64].$$
- **Case A: $R_i$ is $A_r$ ($1 \le r \le 48$), $E_6$, $E_7$, $E_8$, or $D_r$ ($4 \le r \le 31$).**  
  Every such component satisfies $N_2(R_i)/r_i \le 61$ (indeed: $r+1 \le 49$ for $A_r$; $12, 18, 30$ for $E_6, E_7, E_8$; $2(r-1) \le 60$ for $D_r$, $r \le 31$). Since $A_{48}(u) > 0$, $B_{48}(u) > 0$, and $N_6(R_i) \ge 0$, it suffices to show
  $$\frac{1 - F_0(u) - 48 \cdot 61\,A_{48}(u)}{u} = 96 - 5328 u + 153344 u^2 - 13240476 u^3 + 12386304 u^4 - 16777216 u^5 > 0$$
  on $[0, 1/64]$. At $u = 0$ the value is $96$; at $u = 1/64$ it is $26329/65536 \approx 0.4017$; exact Sturm root counting over $\mathbb{Q}$ verifies $0$ real roots on $[0, 1/64]$.
- **Case B: $R_i = D_r$ with $32 \le r \le 48$.**  
  Here $N_2(D_r) = 2r(r-1)$. Choosing any $6$ coordinates in $\{1, \dots, r\}$ and setting them to $\pm 1$ (and all other coordinates to $0$) yields $64\binom{r}{6}$ distinct vectors in $D_r$ of squared norm $6$, so $N_6(D_r) \ge 64\binom{r}{6}$. For each integer $r \in \{32, \dots, 48\}$, exact Sturm root counting over $\mathbb{Q}$ verifies that the degree-$5$ rational polynomial
  $$P_r(u) = \frac{1}{u}\left[\bigl(1 - F_0(u)\bigr) - \frac{48}{r}\left(2r(r-1)A_{48}(u) - 64\binom{r}{6}B_{48}(u)\right)\right]$$
  is strictly positive at $u = 0$ and $u = 1/64$ (minimum endpoint value $5.1766\dots$, attained at $r = 35$) and has $0$ real roots in $[0, 1/64]$.

Summing the per-rank inequality over all components $R_i$ (if $R = \{0\}$, we immediately have $1 - \Theta_L/\vartheta_3^{48} \ge 1 - F_0(u) > 0$) and using $\sum_{i=1}^m r_i \le 48$ together with $1 - F_0(u) > 0$ gives
$$1 - \frac{\Theta_L}{\vartheta_3^{48}} > \left(1 - \frac{\sum_{i=1}^m r_i}{48}\right)\bigl(1 - F_0(u)\bigr) \ge 0$$
for all $u \in (0, 1/64]$, i.e., $\Theta_L(t) < \Theta_{\mathbb{Z}^{48}}(t)$ for all $t > 0$. $\square$

---

# 4. Proof of Theorem 3 (All Integral Unimodular Lattices Through Rank $51$)

We proceed by strong induction on the rank $n \in \{1, \dots, 51\}$.

**Base case ($1 \le n \le 32$).** This is Kominers (arXiv:2606.01347v1, Theorem 1.1).

**Induction step ($33 \le n \le 51$).** Assume Theorem 3 holds for all positive-definite integral unimodular lattices of rank $< n$. Let $L$ be a positive-definite integral unimodular lattice of rank $n$.

1. **Norm-$1$ splitting:** By Kominers (arXiv:2606.01347v1, Lemma 6.1), $L \cong \mathbb{Z}^r \oplus M$ orthogonally, where $r \ge 0$ and $M$ is positive-definite integral unimodular of rank $n - r$ with no norm-$1$ vectors. If $r = n$, then $L \cong \mathbb{Z}^n$ and equality holds for all $t > 0$. If $1 \le r < n$, then $M \not\cong \mathbb{Z}^{n-r}$ has rank $n - r < n$, so the induction hypothesis gives $\Theta_M(t) < \Theta_{\mathbb{Z}^{n-r}}(t)$ and hence $\Theta_L(t) = \Theta_{\mathbb{Z}^r}(t)\Theta_M(t) < \Theta_{\mathbb{Z}^n}(t)$ for all $t > 0$. We may therefore assume $L$ has **no norm-$1$ vectors**.

2. **Even unimodular case:** Since even unimodular lattices exist only when $8 \mid n$, within $33 \le n \le 51$ this occurs only at $n = 40$ (proved by Kominers, arXiv:2606.01347v1, Proposition 5.1) and $n = 48$ (proved by Theorem 2 above). Hence we may assume $L$ is **odd unimodular** with no norm-$1$ vectors.

3. **Eliminating $E_8$ and $D_r$ ($r \ge 5$):**  
   - If $L$ contains an isometric copy of $E_8$, Lemma 2.2 gives $L \cong E_8 \oplus M$ with $\operatorname{rank}(M) = n - 8 < n$; by the induction hypothesis $\Theta_M(q) \le \vartheta_3(q)^{n-8}$, so $\Theta_L(q) < \vartheta_3(q)^n$ strictly for all $0 < q < 1$.
   - If $L$ contains an isometric copy of $D_r$ with $r \ge 5$, Theorem 1 yields an integral unimodular lattice $M'$ of rank $n - r < n$ (or $M' = \{0\}$ with $\Theta_{\{0\}}(q) = 1 = \vartheta_3(q)^0$ if $r = n$) with $\Theta_L(q) < \vartheta_3(q)^r \Theta_{M'}(q)$; by the induction hypothesis (or trivially for $r = n$) $\Theta_{M'}(q) \le \vartheta_3(q)^{n-r}$, so $\Theta_L(q) < \vartheta_3(q)^n$ strictly for all $0 < q < 1$.

4. **Sharp root-count bound:** Thus the root system $R(L) = \bigoplus_i R_i$ contains only components of types $A_r$ ($1 \le r \le n$, root/rank ratio $r+1 \le n+1$), $D_4$ (ratio $6$), $E_6$ (ratio $12$), and $E_7$ (ratio $18$). (Indeed, $D_5 \subset E_6 \subset E_7$ would even eliminate $E_6$ and $E_7$, but retaining them yields the same bound.) Since $n \ge 33 > 17$, every component has ratio at most $n + 1$, giving
   $$N_2(L) \le n(n + 1).$$

5. **Hecke and shadow parametrization:** Set $K = \lfloor n/8 \rfloor$ and $r_8 = n - 8K \in \{0, \dots, 7\}$. By Hecke's theorem and Elkies's shadow transformation (Kominers, arXiv:2606.01347v1, Lemmas 2.3, 3.1, 3.3), there exist real coefficients $a_0 = 1, a_1 = -2n, a_2, \dots, a_K$ such that
   $$\Theta_L(q) = \sum_{j=0}^K a_j \Delta_8(q)^j \vartheta_3(q)^{n - 8j}, \qquad \frac{\Theta_L(q)}{\vartheta_3(q)^n} = 1 - 2n u + \sum_{j=2}^K a_j u^j,$$
   and the shadow $S(L) = L_0^* \smallsetminus L$ has theta series
   $$\Theta_{S(L)}(q) = \sum_{j=0}^K \frac{(-1)^j}{16^j} a_j \vartheta_2(q)^{n - 8j} \vartheta_4(q^2)^{8j} = q^{r_8/4} \sum_{m=0}^\infty B_m q^{2m}.$$
   Writing $T(x) = \sum_{a \ge 0} x^{a(a+1)/2}$ (so $\vartheta_2(q) = 2 q^{1/4} T(q^2)$) and $C(x) = \vartheta_4(x)$, each shell count $N_k = [q^k]\Theta_L(q) \ge 0$ ($k \ge 3$), each shadow shell count $B_m \ge 0$ ($m \ge 0$; and **$B_0 = 0$ when $r_8 = 0$**, since $L$ is odd so $0 \notin S(L)$), and the root-count slack $N_{2,\mathrm{gap}} := n(n+1) - N_2 \ge 0$ are exact affine-linear functions of the $d = K - 1$ parameters $(a_2, \dots, a_K)$ with rational coefficients.

6. **Exact two-piece single-pivot rational certificates:** For each rank $n \in \{33, \dots, 51\}$, we select two size-$d$ bases $B_L, B_R$ of slacks from $\{N_{2,\mathrm{gap}}, N_3, \dots, N_7, B_0, \dots, B_3\}$ (always including $B_0$ when $r_8 = 0$), differing by **exactly one** inequality slack: $B_L \smallsetminus B_R = \{s_{\mathrm{out}}\}$ and $B_R \smallsetminus B_L = \{s_{\mathrm{in}}\}$. Solving the exact $d \times d$ rational linear systems over $\mathbb{Q}$ yields two exact polynomial identities in $(u, a_2, \dots, a_K)$:
   $$\frac{1 - \Theta_L/\vartheta_3^n}{u} = Q_0^L(u) + \sum_{s \in B_L} Q_s^L(u)\,s = Q_0^R(u) + \sum_{s \in B_R} Q_s^R(u)\,s.$$
   Because $B_L$ and $B_R$ are adjacent simplex bases, Cramer's rule forces $Q_{s_{\mathrm{out}}}^L(u)$ and $Q_{s_{\mathrm{in}}}^R(u)$ to be exact rational multiples of each other; in every rank $33 \le n \le 51$, we verify symbolically over $\mathbb{Q}$ that
   $$Q_{s_{\mathrm{out}}}^L(u) = -c_n\,Q_{s_{\mathrm{in}}}^R(u) \qquad \text{with } c_n \in \mathbb{Q}_{>0}.$$
   With an explicit rational bracket $[a_n, b_n] \subset (0, 1/64)$ (and $a_n = b_n$ when the root is rational), exact pure-rational Sturm root counting in `verify_unimodular_proof.py` (and again, with separately written exact arithmetic but the same JSON brackets, in `referee/independent_verify.py`) certifies:
   - $Q_0^L(u) > 0$ on $[0, b_n]$ and $Q_s^L(u) > 0$ on $(0, b_n]$ for every inequality slack $s \in B_L \smallsetminus \{s_{\mathrm{out}}\}$;
   - $Q_0^R(u) > 0$ on $[a_n, 1/64]$ and $Q_s^R(u) > 0$ on $[a_n, 1/64]$ for every inequality slack $s \in B_R \smallsetminus \{s_{\mathrm{in}}\}$;
   - When $a_n < b_n$: $Q_{s_{\mathrm{out}}}^L(u) > 0$ on $(0, a_n]$ and $Q_{s_{\mathrm{in}}}^R(u) > 0$ on $[b_n, 1/64]$. When $a_n = b_n$: $Q_{s_{\mathrm{out}}}^L(u) > 0$ on $(0, a_n)$ and $Q_{s_{\mathrm{in}}}^R(u) > 0$ on $(b_n, 1/64]$, with both vanishing at $u = a_n = b_n$.

   Now take any $u \in (0, 1/64]$:
   - If $u \in (0, a_n]$, every coefficient of the $B_L$-identity is $\ge 0$ (ignoring the equality slack $B_0 = 0$ when $r_8 = 0$), so $(1 - \Theta_L/\vartheta_3^n)/u \ge Q_0^L(u) > 0$.
   - If $u \in [b_n, 1/64]$, every coefficient of the $B_R$-identity is $\ge 0$, so $(1 - \Theta_L/\vartheta_3^n)/u \ge Q_0^R(u) > 0$.
   - If $u \in (a_n, b_n)$ (when $a_n < b_n$), then **either** $Q_{s_{\mathrm{out}}}^L(u) \ge 0$ (in which case all coefficients of the $B_L$-identity are $\ge 0$ on $(a_n, b_n) \subset (0, b_n]$, giving $(1 - \Theta_L/\vartheta_3^n)/u \ge Q_0^L(u) > 0$) **or** $Q_{s_{\mathrm{out}}}^L(u) < 0$ (in which case $Q_{s_{\mathrm{in}}}^R(u) = -c_n^{-1} Q_{s_{\mathrm{out}}}^L(u) > 0$, so all coefficients of the $B_R$-identity are $\ge 0$ on $(a_n, b_n) \subset [a_n, 1/64]$, giving $(1 - \Theta_L/\vartheta_3^n)/u \ge Q_0^R(u) > 0$).

   In all cases, $\Theta_L(q) < \vartheta_3(q)^n$ strictly for all $0 < q < 1$. This completes the strong induction through $n = 51$. $\square$

### Certified Two-Piece Table for Odd Ranks $33 \le n \le 51$

| $n$ | $K$ | $r_8$ | Left basis $B_L$ | Right basis $B_R$ | Pivot $s_{\mathrm{out}} \leftrightarrow s_{\mathrm{in}}$ | Rational bracket $[a_n, b_n]$ | $Q_0^R(1/64)$ |
|-:|-:|-:|--------------------|--------------------|---------|----------------------|-------:|
| 33 | 4 | 1 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $63/4096$ (exact) | $38.1515$ |
| 34 | 4 | 2 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $31/2048$ (exact) | $37.7074$ |
| 35 | 4 | 3 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $61/4096$ (exact) | $37.1666$ |
| 36 | 4 | 4 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $15/1024$ (exact) | $36.5274$ |
| 37 | 4 | 5 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $59/4096$ (exact) | $35.7869$ |
| 38 | 4 | 6 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $29/2048$ (exact) | $34.9409$ |
| 39 | 4 | 7 | $N_{2,\mathrm{gap}}, B_1, B_0$ | $N_{2,\mathrm{gap}}, B_1, N_5$ | $B_0 \leftrightarrow N_5$ | $57/4096$ (exact) | $33.9825$ |
| 40 | 5 | 0 | $B_0{=}0, N_{2,\mathrm{gap}}, B_2, B_1$ | $B_0{=}0, N_{2,\mathrm{gap}}, B_2, N_5$ | $B_1 \leftrightarrow N_5$ | $7/512$ (exact) | $32.9012$ |
| 41 | 5 | 1 | $N_{2,\mathrm{gap}}, B_2, N_5, N_4$ | $N_{2,\mathrm{gap}}, B_2, N_5, B_0$ | $N_4 \leftrightarrow B_0$ | $[3359/250000,\; 13437/1000000]$ | $31.6800$ |
| 42 | 5 | 2 | $N_{2,\mathrm{gap}}, N_5, B_2, N_4$ | $N_{2,\mathrm{gap}}, N_5, B_2, B_0$ | $N_4 \leftrightarrow B_0$ | $[1651/125000,\; 13209/1000000]$ | $30.2916$ |
| 43 | 5 | 3 | $N_{2,\mathrm{gap}}, N_5, B_2, N_4$ | $N_{2,\mathrm{gap}}, N_5, B_2, B_0$ | $N_4 \leftrightarrow B_0$ | $[811/62500,\; 12977/1000000]$ | $28.6902$ |
| 44 | 5 | 4 | $N_{2,\mathrm{gap}}, N_5, B_2, N_4$ | $N_{2,\mathrm{gap}}, N_5, B_2, B_0$ | $N_4 \leftrightarrow B_0$ | $[637/50000,\; 12741/1000000]$ | $26.7953$ |
| 45 | 5 | 5 | $N_{2,\mathrm{gap}}, N_5, B_2, N_4$ | $N_{2,\mathrm{gap}}, N_5, B_2, B_0$ | $N_4 \leftrightarrow B_0$ | $[12499/1000000,\; 1/80]$ | $24.4548$ |
| 46 | 5 | 6 | $N_{2,\mathrm{gap}}, N_5, B_2, N_4$ | $N_{2,\mathrm{gap}}, N_5, B_2, B_0$ | $N_4 \leftrightarrow B_0$ | $[6127/500000,\; 2451/200000]$ | $21.3504$ |
| 47 | 5 | 7 | $N_{2,\mathrm{gap}}, N_5, N_4, B_2$ | $N_{2,\mathrm{gap}}, N_5, N_6, B_2$ | $N_4 \leftrightarrow N_6$ | $[3001/250000,\; 2401/200000]$ | $17.1979$ |
| 48 | 6 | 0 | $B_0{=}0, N_{2,\mathrm{gap}}, N_5, N_4, B_3$ | $B_0{=}0, N_{2,\mathrm{gap}}, N_5, N_6, B_3$ | $N_4 \leftrightarrow N_6$ | $[47/4000,\; 11751/1000000]$ | $11.7680$ |
| 49 | 6 | 1 | $N_{2,\mathrm{gap}}, N_4, N_7, B_3, B_0$ | $N_{2,\mathrm{gap}}, N_6, N_7, B_3, B_0$ | $N_4 \leftrightarrow N_6$ | $[11481/1000000,\; 5741/500000]$ | $7.9941$ |
| 50 | 6 | 2 | $N_{2,\mathrm{gap}}, N_4, N_7, B_3, B_0$ | $N_{2,\mathrm{gap}}, N_6, N_7, B_3, B_0$ | $N_4 \leftrightarrow N_6$ | $[11251/1000000,\; 2813/250000]$ | $4.4464$ |
| 51 | 6 | 3 | $N_{2,\mathrm{gap}}, N_7, N_4, B_3, B_0$ | $N_{2,\mathrm{gap}}, N_7, N_6, B_3, B_0$ | $N_4 \leftrightarrow N_6$ | $[1379/125000,\; 11033/1000000]$ | $0.1073$ |

---

# 5. Proof of Theorem 4 (Even Unimodular Rank $56$)

Let $L$ be any positive-definite even unimodular lattice of rank $56$.

1. **Reduction via $E_8$-splitting and Theorem 1:**  
   - If $L$ contains $E_8$, Lemma 2.2 gives $L \cong E_8 \oplus M$ with $M$ even unimodular of rank $48$, so Theorem 2 yields $\Theta_L(t) = \Theta_{E_8}(t)\Theta_M(t) < \Theta_{\mathbb{Z}^{56}}(t)$ for all $t > 0$.
   - Since $L$ is even, it has no norm-$1$ vectors, so Theorem 1 applies: if $L$ contains $D_r$ with $r \ge 5$, Theorem 1 yields a positive-definite integral unimodular lattice $M'$ of rank $56 - r \le 51$ (or $M' = \{0\}$ with $\Theta_{\{0\}}(q) = 1 = \vartheta_3(q)^0$ if $r = 56$) with $\Theta_L(q) < \vartheta_3(q)^r \Theta_{M'}(q)$; by Theorem 3 (or trivially for $r = 56$), $\Theta_{M'}(q) \le \vartheta_3(q)^{56 - r}$, so $\Theta_L(q) < \vartheta_3(q)^{56}$ strictly for all $0 < q < 1$.
   Thus we may assume the root sublattice $R = \bigoplus_i R_i \subseteq L$ contains **no $E_8$** and **no $D_r$ ($r \ge 5$)**; every irreducible component of $R$ belongs to $\{A_r (1 \le r \le 56),\; D_4,\; E_6,\; E_7\}$.

2. **Modular-form parametrization in $M_{28}(\mathrm{SL}_2(\mathbb{Z}))$:**  
   The space $M_{28}(\mathrm{SL}_2(\mathbb{Z}))$ has dimension $\lfloor 7/3 \rfloor + 1 = 3$, with basis $\{E_4^7, E_4^4 \Delta, E_4 \Delta^2\}$:
   $$\begin{aligned}
   E_4^7 &= 1 + 1680 Q + 1224720 Q^2 + 505659840 Q^3 + 129351117840 Q^4 + O(Q^5), \\
   E_4^4 \Delta &= Q + 936 Q^2 + 331452 Q^3 + 53282368 Q^4 + O(Q^5), \\
   E_4 \Delta^2 &= Q^2 + 192 Q^3 - 8280 Q^4 + O(Q^5).
   \end{aligned}$$
   Writing $\Theta_L = E_4^7 + c_1 E_4^4 \Delta + c_2 E_4 \Delta^2$, coefficient comparison at $Q^1, Q^2, Q^4$ yields
   $$c_1 = N_2 - 1680, \qquad c_2 = N_4 - 936 N_2 + 347760, \qquad N_8 = 36957286800 + 61032448 N_2 - 8280 N_4.$$
   Eliminating $N_4$ in favor of $(N_2, N_8)$ gives
   $$c_2 = \frac{110657610}{23} + \frac{6660296}{1035} N_2 - \frac{1}{8280} N_8.$$
   Dividing by $\vartheta_3^{56}$ yields
   $$1 - \frac{\Theta_L}{\vartheta_3^{56}} = \bigl(1 - F_{0,56}(u)\bigr) - A_{56}(u)\,N_2 + B_{56}(u)\,N_8,$$
   where $B_{56}(u) = \frac{(1 - 16u)u^4}{8280} > 0$, and exact Sturm checks over $\mathbb{Q}$ certify $1 - F_{0,56}(u) > 0$ and $A_{56}(u) > 0$ for all $u \in (0, 1/64]$.

3. **Two exhaustive cases on $R$:**
   - **Case 1: $R$ contains no $A_r$ with $r \ge 38$.**  
     Then every irreducible component of $R$ has root/rank ratio at most $38$ ($A_r$ for $r \le 37$ has $r+1 \le 38$; $D_4$ has $6$; $E_6$ has $12$; $E_7$ has $18$). Hence $N_2(L) \le 56 \cdot 38 = 2128$. Dropping $B_{56}(u) N_8 \ge 0$ and using $A_{56}(u) > 0$, exact Sturm root counting over $\mathbb{Q}$ certifies that
     $$\frac{1 - F_{0,56}(u) - 56 \cdot 38\,A_{56}(u)}{u} > 0 \qquad \text{on } [0, 1/64]$$
     (endpoint values $112$ at $u = 0$ and $54061631/180879360 \approx 0.2989$ at $u = 1/64$, $0$ real roots).
   - **Case 2: $R$ contains $A_r$ with $38 \le r \le 56$.**  
     Since $r \ge 38 > 56/2$, there is at most one such component; write $R = A_r \oplus R'$ where $\operatorname{rank}(R') \le \mathrm{rem} := 56 - r \le 18$. Every component of $R'$ belongs to $\{A_j (j \le \mathrm{rem}), D_4, E_6, E_7\}$, so $N_2(R') \le \mathrm{rem} \cdot \rho_{\max}(\mathrm{rem})$ with
     $$\rho_{\max}(\mathrm{rem}) = \begin{cases} 0 & \mathrm{rem} = 0, \\ \max\bigl(\mathrm{rem}+1,\; 18\cdot\mathbf{1}_{\mathrm{rem}\ge 7},\; 12\cdot\mathbf{1}_{\mathrm{rem}\ge 6},\; 6\cdot\mathbf{1}_{\mathrm{rem}\ge 4}\bigr) & \mathrm{rem} \ge 1. \end{cases}$$
     Moreover, in $A_r = \{x \in \mathbb{Z}^{r+1} : \sum x_i = 0\}$, choosing $4$ coordinates equal to $+1$ and $4$ other coordinates equal to $-1$ gives $\binom{r+1}{4}\binom{r-3}{4}$ distinct vectors of squared norm $8$, so $N_8(L) \ge N_8(A_r) \ge \binom{r+1}{4}\binom{r-3}{4}$. For each integer $r \in \{38, \dots, 56\}$, exact Sturm root counting over $\mathbb{Q}$ verifies that
     $$\frac{1}{u}\left[\bigl(1 - F_{0,56}(u)\bigr) - A_{56}(u)\bigl(r(r+1) + \mathrm{rem}\cdot\rho_{\max}(\mathrm{rem})\bigr) + B_{56}(u)\binom{r+1}{4}\binom{r-3}{4}\right] > 0$$
     on $[0, 1/64]$ (minimum value at $u = 1/64$ is $2.6123\dots$, with $0$ real roots).

In both cases $\Theta_L(t) < \Theta_{\mathbb{Z}^{56}}(t)$ for all $t > 0$. $\square$

---

# 6. Verification

### Pipeline: Stored Data vs. Recomputed Checks

Only the finite list of basis slack names and rational pivot brackets `[a_n, b_n]` for ranks $33 \le n \le 51$ is stored in `odd_33_51_certificates.json`. Everything else is recomputed from defining power series at verification time:
- $E_4, \Delta, \vartheta_2, \vartheta_3, \vartheta_4, \Delta_8, T(x), C(x)$ and all modular/Jacobi identities;
- the exact $d \times d$ rational linear system inversions over $\mathbb{Q}$ yielding $Q_0^L, Q_s^L, Q_0^R, Q_s^R$;
- the symbolic algebraic identities $(1 - P(u))/u = Q_0 + \sum Q_s s$ in $(u, a_2, \dots, a_K)$;
- the exact negative rational pivot ratios $Q_{s_{\mathrm{out}}}^L / Q_{s_{\mathrm{in}}}^R = -c_n \in \mathbb{Q}_{<0}$;
- exact Sturm root counts over $\mathbb{Q}$ for every positivity condition in Theorems 2, 3, and 4.

The scripts verify the finite algebraic and Sturm inequalities of Theorems 2–4; they do not formally check the prose lattice-theoretic reductions (Theorem 1, Lemma 2.1, Lemma 2.2, norm-$1$ splitting, or Hecke/shadow existence). Those reductions are additionally sanity-checked numerically and algebraically on concrete lattices by `test_explicit_lattices.py` and `referee/independent_verify.py`.

### Commands, Hardware, Expected Output, and Runtime

All runs below were executed single-threaded on an Apple M5 Max (`arm64`) using Python 3.9.6 (stdlib) and `uv` Python 3.14.4 with SymPy 1.14.0 and `mpmath` 1.3.0. The three scripts below (`verify_unimodular_proof.py`, `referee/independent_verify.py`, `test_explicit_lattices.py`) locate their inputs relative to `__file__` and exit with status `0` only if every check in them holds (assertions in the first two; numerical tolerance checks in the third). `verify_unimodular_proof.py` and `test_explicit_lattices.py` need SymPy (the latter also `mpmath`); only `referee/independent_verify.py` is standard-library only, and it reads `../UNIMODULAR_PROOF.md` and `odd_33_51_certificates.json` at the package root. `build_exact_certificates_33_51.py` and `certify_odd_33_51_clean.py` generated the stored certificates by a floating-point LP search (NumPy, SciPy, SymPy); they are not part of the proof and not needed for verification, and `certify_odd_33_51_clean.py` writes the JSON to a path relative to the lab root, so it is not meant to be rerun inside the package. Exploratory scripts from the search (rank $\ge 45$ scans and a stale all-in-one variant) are not shipped.

1. **Primary exact rational verifier (SymPy `QQ` + `Poly.count_roots`, zero floats in proof steps):**
   ```bash
   uv run --with sympy python3 verify_unimodular_proof.py
   ```
   Expected final line: `ALL ASSERTIONS PASSED: THEOREMS 2, 3 (RANKS 33..51), AND 4 ARE VERIFIED!` (runtime: $\approx 1.3\text{–}1.6\text{ s}$).

2. **Separately written exact verifier (shares `odd_33_51_certificates.json` with item 1; pure Python stdlib `fractions.Fraction` + custom square-free Sturm root counter, zero SymPy/NumPy/floats in assertions; it rebuilds all power series and linear systems itself and parses the table in `UNIMODULAR_PROOF.md` (the file at the package root), so it is independent in the exact arithmetic but not in the choice of bases and brackets; also checks 7 explicit glued lattices, 4 concrete odd unimodular lattices in ranks $36, 40, 48, 51$, every cell of the Section 4 table, and 3 built-in adversarial mutation tests):**
   ```bash
   python3 -I referee/independent_verify.py
   ```
   Expected final line: `INDEPENDENT PURE-PYTHON REFEREE VERIFICATION: ALL CHECKS PASSED in ...` (runtime: $\approx 0.3\text{–}0.4\text{ s}$).

3. **50-digit explicit lattice sanity check (`mpmath`, non-proof numerical cross-check):**
   ```bash
   uv run --with mpmath --with sympy python3 test_explicit_lattices.py
   ```
   Verifies Theorem 1's coset identity to $< 10^{-45}$ on 6 explicit glued $D_r$-lattices (including Niemeier $D_{10} E_7^2$ and primitive odd $D_5 \oplus D_7$) and verifies Hecke/shadow series to $< 10^{-35}$ on 7 explicit odd unimodular lattices in ranks $35$–$51$. Expected final line: `=== ALL EXPLICIT LATTICE EMPIRICAL CHECKS PASSED TO < 1e-35! ===` (runtime: $\approx 0.3\text{ s}$).

4. **Mutation tests:** Built-in adversarial mutations in `referee/independent_verify.py` (relaxing Theorem 2 Case A ratio $61 \to 62$, injecting an interior negative dip with positive endpoints, relaxing Theorem 4 Case 1 ratio $38 \to 39$) all raise `AssertionError` as required.

---

# 7. Scope and Limits

- **Dependencies on unrefereed preprints:** Theorem 2 (even rank $48$) is standalone. Theorems 3 and 4 rely on Kominers (arXiv:2606.01347v1, preprint, not peer reviewed) for the base case $1 \le n \le 32$ (Theorem 1.1), even rank $40$ (Proposition 5.1), norm-$1$ splitting (Lemma 6.1), and the Hecke/shadow parametrization (Lemmas 2.3, 3.1, 3.3). Theorems 3 and 4 do not depend on Uygun's Zenodo preprints.
- **Classical sources cited via secondary works:** Hecke (1940), Elkies (1995, doi:10.4310/MRL.1995.v2.n5.a9) and Rains–Sloane (1998) are cited for the modular and shadow structure as stated in Kominers (arXiv:2606.01347v1, Sections 2–3); we did not open Hecke or Rains–Sloane; Micciancio–Regev (2007, Lemma 2.9) is reproved self-contained in Lemma 2.1.
- **Unformalized prose steps:** Theorem 1, Lemmas 2.1–2.2, ADE root-system reductions, and the induction structure are proved on paper in Sections 2–5 and are not formalized in a proof assistant (such as Lean 4).
- **Method fails at rank $52$:** a linear program over the same slack constraints, built by us as an exploratory computation (not shipped), gives minimum $-5.04$ of the certificate function at $u = 1/64$ for $n = 52$ (versus $+0.1073$ for $n = 51$). So rank $51$ is the limit of this method, not of the statement. This LP is not part of the shipped scripts.
- **Cases not covered:** General odd integral unimodular lattices of rank $n \ge 52$ and even unimodular lattices of rank $n \ge 64$ are not proved here, nor are non-unimodular integral or non-integral stable lattices.

---

# 8. AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

# References

1. N. D. Elkies, *Lattices and codes with long shadows*, Math. Res. Lett. **2** (1995), no. 5, 643–651, doi:10.4310/MRL.1995.v2.n5.a9.
2. E. Hecke, *Analytische Arithmetik der positiven quadratischen Formen*, Kgl. Danske Vidensk. Selsk. Math.-fys. Medd. **XVII** (1940), no. 12, 1–134 (as cited in Kominers, arXiv:2606.01347v1).
3. S. D. Kominers, *A Sharp Reverse Minkowski Inequality for the Gaussian Mass of Integral Unimodular Lattices Through Rank $32$*, preprint (2026), arXiv:2606.01347v1.
4. D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*, SIAM J. Comput. **37** (2007), no. 1, 267–302, doi:10.1137/S0097539705447360.
5. E. M. Rains and N. J. A. Sloane, *The shadow theory of modular and unimodular lattices*, J. Number Theory **73** (1998), no. 2, 359–389 (arXiv:math/0207294).
6. O. Regev and N. Stephens-Davidowitz, *A Reverse Minkowski Theorem*, Ann. of Math. **199** (2024), no. 1, 1–49, doi:10.4007/annals.2024.199.1.1 (arXiv:1611.05979v6).
7. M. Shi, X. Dai, and P. Solé, *Gaussian mass inequalities for lattices*, preprint (updated Dec 2, 2026), arXiv:2611.19749v3.
8. E. Uygun, *Closing the Rank-(33-44) Boundary for the Gaussian Mass of Integral Unimodular Lattices* and *Gaussian-Mass Maximality for Integral Unimodular Lattices of Ranks 33–44*, unrefereed Zenodo preprints (Sept 2026 concept records doi:10.5281/zenodo.22250351, doi:10.5281/zenodo.22252046; Nov 27, 2026 versions doi:10.5281/zenodo.24602692, doi:10.5281/zenodo.24602654, and rank $40$–$44$ certificates including doi:10.5281/zenodo.24600803 and doi:10.5281/zenodo.24601913).
