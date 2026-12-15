---
title: "A Sharp Reverse Minkowski Inequality for the Gaussian Mass of General Weakly Stable Lattices Through Dimension 12 (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-06 · Preprint, not peer reviewed"
---

# Abstract

We prove that for every dimension $1 \le n \le 12$, every full-rank lattice $L \subset \mathbb{R}^n$ satisfying $\det(L') \ge 1$ for all nonzero sublattices $L' \subseteq L$ (in particular every stable lattice), and every parameter $t > 0$,
$$
\Theta_L(t) := \sum_{v \in L} e^{-\pi t \|v\|^2} \le \Theta_{\mathbb{Z}^n}(t) = \vartheta_3(e^{-\pi t})^n,
$$
with equality for some $t > 0$ if and only if $L$ is isometric to $\mathbb{Z}^n$. The strongest prior published bound for general (non-integral) lattices covered dimensions $1 \le n \le 4$ (Regev and Stephens-Davidowitz, *Ann. of Math.* 199 (2024), inspected in arXiv:1611.05979v6, Theorem 1.6 and the remark at the end of Section 7); separate results for integral unimodular lattices are known through rank $32$ and even rank $40$ (Kominers, arXiv:2606.01347v1) with unreviewed Zenodo claims through rank $44$ (Uygun, doi:10.5281/zenodo.24602692). Starting from the $n \le 4$ base case (which also follows directly from our Lemma 3.3), we formulate an $O(1) \times O(n-1)$ axisymmetric Poisson summation exclusion criterion along a shortest nonzero vector $v \in L$, combining the rank-1 first and second variations, the $\mathrm{SL}_n(\mathbb{R})$ Laplacian, the rank-2 stability constraint, discrete dual-layer separation with rank-$(n-1)$ induction, and global comparison with $\mathbb{Z}^n$. For $5 \le n \le 12$, the finite domain covering all candidate interior maximizers is partitioned into $406$ boxes certified by exact rational linear sum-of-squares polynomial identities (`certs/cert_n05.json` through `certs/cert_n12.json`). The reduction lemmas, Fourier identities, equality characterization, and three all-dimension companion results (a degree-1 dual-mass bound, a critical-point upper bound with automatic sublattice-determinant floor via the log-concave lattice lift of Letwin, Reis, and Rothvoss, and an unstable isodual example showing that a certain class of purely radial arguments cannot suffice) are proved on paper; the $406$ finite box certificates are checked in exact rational arithmetic with no floating-point assertions by two independent implementations of the same checker in Python standard-library code (about 4 seconds each on an Apple M5 Max); the two share one certificate format and one transcription of Proposition 3.5, so they are not independent derivations of the mathematics. This document is a preprint and has not been peer reviewed.

---

# 1. Introduction and prior work

For a full-rank lattice $L \subset \mathbb{R}^n$ with covolume $\det(L)$ and dual lattice $L^* := \{y \in \mathbb{R}^n : \langle y, x \rangle \in \mathbb{Z}\ \forall x \in L\}$, the Gaussian mass at parameter $t > 0$ is
$$
\Theta_L(t) := \sum_{v \in L} e^{-\pi t \|v\|^2}.
$$
In the Gaussian-parameter convention $\rho_s(L) := \sum_{v \in L} e^{-\pi \|v\|^2 / s^2}$ used by Regev and Stephens-Davidowitz [1], one has $\Theta_L(t) = \rho_{1/\sqrt{t}}(L)$, and the Poisson summation formula reads $\Theta_L(t) = \det(L)^{-1} t^{-n/2} \Theta_{L^*}(1/t)$. A full-rank lattice $L \subset \mathbb{R}^n$ is called *stable* if $\det(L) = 1$ and $\det(L') \ge 1$ for every nonzero sublattice $L' \subseteq L$; following Letwin, Reis, and Rothvoss [11], we call $L$ *weakly stable* if $\det(L') \ge 1$ for every nonzero sublattice $L' \subseteq L$ (including $L' = L$, so $\det(L) \ge 1$).

Regev and Stephens-Davidowitz [1, arXiv:1611.05979v6, Section 1.5, Eq. (4)] asked whether every weakly stable lattice $L \subset \mathbb{R}^n$ satisfies the tight reverse Minkowski inequality
$$
\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t) \qquad \text{for all } t > 0,
$$
and noted in the remark at the end of Section 7 that equality holds only for lattices isometric to $\mathbb{Z}^n$ (written $L \cong \mathbb{Z}^n$) in the regimes established there. Let $\mathcal{S}_n$ denote the space of unit-covolume stable lattices in $\mathbb{R}^n$ modulo orthogonal transformations. By the compactness of $\mathcal{S}_n$ and sublattice splitting ([1, arXiv:1611.05979v6, Lemma 2.3 and Proposition 2.5]; see also [2, 3]), proving the inequality for all $L \in \mathcal{S}_n$ in ranks $1, \dots, n$ implies the same bound for all weakly stable lattices of rank $n$ (proved self-contained in Lemma 3.2 below). Stability cannot be dropped: Bollauf and Lin [6, arXiv:2507.03178v2, Example 5] give a $6$-dimensional isodual Construction A$_4$ lattice from a $\mathbb{Z}_4$-linear code that they show is not stable and whose theta-series ratio to $\mathbb{Z}^6$ is reported to exceed $1$ for all $\tau > 0$ (their Fig. 3; they state $\approx 1.0026$ at $\tau = 1$). The same authors studied the maximum theta series over unimodular lattices in [14, arXiv:2403.16932v3], and Kominers [15, arXiv:2606.03482v2] proved the inequality for unimodular Construction A lattices from binary self-dual codes. All three treat integral, unimodular or code-based families; none addresses general stable lattices.

The strongest prior results on this problem are as follows:

- **General (non-integral) lattices.** Regev and Stephens-Davidowitz [1, arXiv:1611.05979v6, Theorem 1.2] proved the asymptotic reverse Minkowski theorem $\Theta_L(t) \le 3/2$ for $t \ge C (\log n)^2$, and Letwin, Reis, and Rothvoss [11, arXiv:2610.29238v2, Theorem 1.1 and Theorem 1.7] sharpened the asymptotic scale to $t \ge C \log n$ via an $\alpha$-strongly log-concave lattice lift with $\alpha = 2\pi / e$. For the exact constant-$1$ inequality $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$, Regev and Stephens-Davidowitz [1, arXiv:1611.05979v6, Theorem 1.6, Proposition 7.3, Corollary 7.4, and the remark at the end of Section 7] proved that $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ holds (with equality iff $L \cong \mathbb{Z}^n$) for all $n \ge 1$ whenever $t \ge \frac{n+2}{2\pi}$ or $t \le \frac{2\pi}{n+2}$. Because $n + 2 \le 6 < 2\pi$ for $n \in \{1, 2, 3, 4\}$, these two regimes overlap and cover every $t > 0$ for $1 \le n \le 4$. For every $n \ge 5$, the inequality remained open on the middle window $t \in \bigl(\frac{2\pi}{n+2}, \frac{n+2}{2\pi}\bigr)$ (by duality $(L, t) \leftrightarrow (L^*, 1/t)$, equivalently $t \in \bigl[1, \frac{n+2}{2\pi}\bigr)$).
- **Epstein zeta analogue.** Eisenberg, Regev, and Stephens-Davidowitz [5, arXiv:2201.05201v3, Theorem 1.3] proved the sharp reverse Minkowski inequality for the Epstein zeta function $\zeta(L, s) \le \zeta(\mathbb{Z}^n, s)$ for all $n \ge 1$ and $s > n/2$.
- **Integral unimodular lattices.** Restricting to positive-definite integral unimodular lattices makes $\Theta_L$ a modular form of weight $n/2$. Kominers [8, arXiv:2606.01347v1, Theorem 1.1, Proposition 4.1, Proposition 5.1] proved $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ for all integral unimodular lattices of rank $n \le 32$ and all even unimodular lattices of rank $40$. Unreviewed Zenodo preprints by Uygun [9] (consolidating doi:10.5281/zenodo.22252047) claim the integral unimodular case for ranks $33 \le n \le 44$. Shi, Dai, and Solé [10] proved Gaussian-mass inequalities for extremal Type I and Type II unimodular lattices, genus averages of Type II lattices, and averaged or restricted code-based constructions. These modular-form arguments do not apply to non-integral lattices.
- **Obstructions to simpler global methods.** Heimendahl, Marafioti, Thiemeyer, Vallentin, and Zimmermann [4, arXiv:2105.07868v2, Section 5.4] proved that every rootless even unimodular lattice in dimension $32$ is a local maximum of $\Theta_{\cdot}(1)$ on $\mathrm{SL}_{32}(\mathbb{R})$, ruling out any proof that attempts to exclude all interior local maxima without using the global bound $\Theta_L(t) \ge \Theta_{\mathbb{Z}^n}(t)$. Kominers [7, arXiv:2605.26803v1, Theorem 1.1, Corollaries 1.2–1.3, Corollary 5.1, Theorem 5.2] proved that for $n \ge 8$, no single radial/scalar Poisson summation certificate can establish $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ with equality at $\mathbb{Z}^n$, because rotations of $\mathbb{Z}^n$ force any sharp scalar Poisson certificate to saturate every integral shell, which conflicts with $E_8 \oplus \mathbb{Z}^{n-8}$, a stable lattice whose squared norms are all integers yet whose Gaussian mass is strictly smaller than $\Theta_{\mathbb{Z}^n}(t)$.

The reduction to strict interior global maxima in Section 3 follows Regev and Stephens-Davidowitz [1, arXiv:1611.05979v6, Section 7], while the proof of Theorem 3 uses only the first-variation argument of Lemma 3.3(3) and the converse part of Theorem 1.1 of Letwin, Reis, and Rothvoss [11, arXiv:2610.29238v2] together with their Lemmas 3.2 and 3.3.

*Prior-work search.* We found no earlier proof of $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ for general (non-integral) stable lattices in any dimension $n \ge 5$ across the parameter window $t \in \bigl(\frac{2\pi}{n+2}, \frac{n+2}{2\pi}\bigr)$ (searched on 2026-12-06: the arXiv API, Zenodo, and the Semantic Scholar list of works citing [1], about 65 papers). OpenAlex was rate-limited on 2026-12-06 and its citer list was not used, so the citation search is incomplete. This is not a claim of priority.

*Companion record.* A companion record by the same author gives a lighter proof for $n \le 8$ (doi:10.5281/zenodo.24885572).

---

# 2. Results

**Theorem 1 (Sharp Gaussian-mass bound for $1 \le n \le 12$).**
*Let $1 \le n \le 12$, let $L \subset \mathbb{R}^n$ be a full-rank weakly stable lattice (that is, $\det(L') \ge 1$ for every nonzero sublattice $L' \subseteq L$), and let $t > 0$. Then*
$$
\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t),
$$
*with equality for some $t > 0$ if and only if $L$ is isometric to $\mathbb{Z}^n$.*

The proof establishes the base cases $1 \le n \le 4$ both via [1, arXiv:1611.05979v6, Theorem 1.6 and the remark at the end of Section 7] and self-contained via Lemmas 3.2–3.3, and certifies $5 \le n \le 12$ by strong induction using exact rational certificates (`certs/cert_n05.json` through `certs/cert_n12.json`, $406$ leaves total).

**Theorem 2 (All-dimension degree-1 dual-mass bound).**
*For every $n \ge 1$, every unit-covolume lattice $L \subset \mathbb{R}^n$, and every $t > 0$, let $u_0 := \pi t \lambda_1(L)^2$ and $v_0 := \frac{\pi}{t} \lambda_1(L^*)^2$. Then*
$$
2 u_0 \left(1 - \frac{1}{\Theta_L(t)}\right) + 2 v_0 \left(1 - \frac{1}{t^{n/2}\Theta_L(t)}\right) \le n.
$$
*In particular, at $t = 1$, every unit-covolume lattice with $\lambda_1(L)^2 = \lambda_1(L^*)^2 = r^2 > \frac{n}{4\pi}$ satisfies $\Theta_L(1) \le 1 + \frac{n}{4\pi r^2 - n}$.*

*Remark.* Theorem 2 is a differentiated form of the Poisson summation identity written as a statement about expectations; we do not claim priority for it.

For example, at $t = 1$ this 3-line bound yields $\Theta_{\Lambda_{24}}(1) \le 1 + \frac{24}{16\pi - 24} \approx 1.9137 < 7.3129 \approx \Theta_{\mathbb{Z}^{24}}(1)$ for the Leech lattice $\Lambda_{24}$ ($r^2 = 4$) and $\Theta_{L_{32}}(1) \le 1 + \frac{32}{16\pi - 32} \approx 2.7519 < 14.1944 \approx \Theta_{\mathbb{Z}^{32}}(1)$ for every rootless even unimodular lattice $L_{32}$ in dimension $32$ ($r^2 = 4$), excluding the local maxima of [4, Section 5.4] globally without modular forms.

**Theorem 3 (All-dimension critical-point bound and automatic quasi-stability).**
*Let $n \ge 1$, $t > 0$, and let $L \subset \mathbb{R}^n$ be any unit-covolume lattice (not assumed stable) that is a critical point of $\Lambda \mapsto \Theta_\Lambda(t)$ on $\mathrm{SL}_n(\mathbb{R})$. Let $X \sim D_{L, 1/\sqrt{t}}$ denote the discrete Gaussian on $L$ with $\mathbb{P}(X = v) = e^{-\pi t \|v\|^2}/\Theta_L(t)$, and set $\beta := \frac{1}{n} \mathbb{E}[2\pi t \|X\|^2] \in (0, 1)$. Then:*
1. *(Exact integral identity.)* $\displaystyle \Theta_L(t) = \int_{\mathbb{R}^n} \frac{dx}{\mathbb{E}_{X \sim D_{L, 1/\sqrt{t}}}[\cosh(2\pi t \langle X, x \rangle)]}$.
2. *(Universal critical-point mass bound.)* $\displaystyle \Theta_L(t) \le \min\!\big((t\beta)^{-n/2},\ (1-\beta)^{-n/2}\big) \le \left(1 + \frac{1}{t}\right)^{n/2}$.
3. *(Automatic sublattice-determinant floor.)* *For every nonzero sublattice $M \subseteq L$ of rank $k$ and every nonzero sublattice $N \subseteq L^*$ of rank $j$,*
$$
\det(M) \ge \left(\frac{1-\beta}{t}\right)^{k/2}, \qquad \det(N) \ge (t\beta)^{j/2}.
$$

*Remark.* Theorem 3 applies the log-concavity argument of Letwin, Reis, and Rothvoss [11] at critical points of $\Lambda \mapsto \Theta_\Lambda(t)$; we do not claim priority for it.

**Proposition 4 (Isodual examples above the integer-lattice mass).**
*Let $m \ge 1$, $n = 2m$, and let $\Lambda_m \subset \mathbb{R}^m$ be any self-dual lattice ($\Lambda_m^* = \Lambda_m$). Set $a := \Theta_{\mathbb{Z}}(1)^{-2} \in (0, 1)$ and define the unit-covolume lattice $L := a \Lambda_m \oplus_\perp a^{-1} \Lambda_m \subset \mathbb{R}^n$. Then $L$ is isometric to $L^*$, satisfies $\lambda_1(L)^2 = \lambda_1(L^*)^2 = \Theta_{\mathbb{Z}}(1)^{-4} \lambda_1(\Lambda_m)^2$, and satisfies*
$$
\Theta_L(1) = \Theta_{\mathbb{Z}^n}(1) \cdot \Theta_{\Lambda_m}\!\big(\Theta_{\mathbb{Z}}(1)^4\big)^2 > \Theta_{\mathbb{Z}^n}(1).
$$
*In particular, taking $\Lambda_8 = E_8$ ($n = 16$, $\lambda_1^2 = 2$) and $\Lambda_{24} = \Lambda_{24}$ ($n = 48$, $\lambda_1^2 = 4$) gives unit-covolume isodual lattices with $\lambda_1^2 = \lambda_1^{*2} \approx 1.4355$ ($0.0897 n$) and $\lambda_1^2 = \lambda_1^{*2} \approx 2.8711$ ($0.0598 n$) whose Gaussian mass strictly exceeds $\Theta_{\mathbb{Z}^n}(1)$.*

Proposition 4 is an elementary variant of the known isodual counterexamples [6]; we state it only to record which hypotheses our method must use. Informally, it shows that an argument which uses only $\det(L) = 1$ and the lower bounds $\lambda_1(L)^2, \lambda_1(L^*)^2 \ge r^2$ cannot certify $\Theta_L(1) \le \Theta_{\mathbb{Z}^n}(1)$ for $r^2 \le \Theta_{\mathbb{Z}}(1)^{-4} \lambda_1(\Lambda_{n/2})^2$, which is already about $1.4355$ for $n = 16$ and about $2.8711$ for $n = 48$. The local maxima at $r^2 = 4$ in $n = 32$ [4, arXiv:2105.07868v2, Section 5.4] are a second, separate obstruction to arguments built on local optimality alone. We do not claim a theorem about all radial methods.

---

# 3. Proofs

## 3.1 Blichfeldt's upper bound and reduction to stable lattices

**Lemma 3.1 (Blichfeldt bound).**
*For every $n \ge 1$ and every full-rank lattice $L \subset \mathbb{R}^n$ with $\det(L) = 1$,*
$$
\lambda_1(L)^2 \le \frac{2}{\pi}\,\Gamma\!\left(\frac{n}{2} + 2\right)^{2/n}.
$$
*Moreover, for any rational $G_n > 1$ and rational enclosure $0 < \pi_{\mathrm{lo}} \le \pi \le \pi_{\mathrm{hi}}$, the strict inequality $G_n > \frac{2}{\pi}\Gamma(\frac{n}{2}+2)^{2/n}$ holds if:*
- *for even $n = 2m$: $(\pi_{\mathrm{lo}} G_n / 2)^m > (m+1)!$;*
- *for odd $n = 2m+1$: $(\pi_{\mathrm{lo}} G_n / 2)^n > \pi_{\mathrm{hi}} \bigl((2m+3)!! / 2^{m+2}\bigr)^2$.*

*Proof.* Set $a := \lambda_1(L) > 0$, $r := a / \sqrt{2}$, and $\rho(x) := \max(0, r^2 - \|x\|^2)$. Let $\omega_n := \operatorname{vol}(B_n(0, 1)) = \pi^{n/2}/\Gamma(n/2+1)$. Integrating $S(y) := \sum_{v \in L} \rho(y - v)$ over the unit-volume torus $\mathbb{R}^n / L$ yields
$$
\int_{\mathbb{R}^n / L} S(y)\,dy = \int_{B_n(0, r)} (r^2 - \|x\|^2)\,dx = \omega_n \int_0^r (r^2 - s^2)\,n s^{n-1}\,ds = \frac{2\omega_n}{n+2} r^{n+2}.
$$
Hence there exists $y_0 \in \mathbb{R}^n$ with $S(y_0) \ge \frac{2\omega_n}{n+2} r^{n+2}$. Let $v_1, \dots, v_M \in L$ be the lattice points in $B_n(y_0, r)$ ($M \ge 1$). Since $\|v_i - v_j\|^2 \ge a^2$ for $i \ne j$,
$$
\frac{M(M-1)}{2} a^2 \le \sum_{1 \le i < j \le M} \|v_i - v_j\|^2 = M \sum_{i=1}^M \|v_i - y_0\|^2 - \left\|\sum_{i=1}^M (v_i - y_0)\right\|^2 \le M \sum_{i=1}^M \|v_i - y_0\|^2.
$$
Dividing by $M$ gives $\sum_{i=1}^M \|v_i - y_0\|^2 \ge \frac{M-1}{2} a^2$, so with $r^2 = a^2 / 2$,
$$
\frac{2\omega_n}{n+2} \left(\frac{a^2}{2}\right)^{n/2+1} \le S(y_0) = M r^2 - \sum_{i=1}^M \|v_i - y_0\|^2 \le M\left(r^2 - \frac{a^2}{2}\right) + \frac{a^2}{2} = \frac{a^2}{2}.
$$
Cancelling $a^2/2$ gives $(a^2/2)^{n/2} \le \frac{n+2}{2\omega_n} = \frac{(n/2+1)\Gamma(n/2+1)}{\pi^{n/2}} = \frac{\Gamma(n/2+2)}{\pi^{n/2}}$, proving the first claim (historically Blichfeldt [12]). The two rational sufficient conditions follow directly from $\Gamma(m+2) = (m+1)!$ for $n = 2m$, $\Gamma(m + 5/2) = \frac{(2m+3)!!}{2^{m+2}}\sqrt{\pi}$ for $n = 2m+1$, and $\pi_{\mathrm{lo}} \le \pi \le \pi_{\mathrm{hi}}$. $\square$

**Lemma 3.2 (Reduction from weakly stable lattices to unit-covolume stable lattices).**
*Fix $d \ge 1$. Suppose that for every rank $1 \le k \le d$, every unit-covolume stable lattice $M \in \mathcal{S}_k$, and every $s > 0$, we have $\Theta_M(s) \le \Theta_{\mathbb{Z}^k}(s)$ with equality if and only if $M \cong \mathbb{Z}^k$. Then for every rank-$d$ weakly stable lattice $K \subset \mathbb{R}^d$ (meaning $\det(N) \ge 1$ for all nonzero sublattices $N \subseteq K$) and every $s > 0$,*
$$
\Theta_K(s) \le \Theta_{\mathbb{Z}^d}(s),
$$
*with equality if and only if $K \cong \mathbb{Z}^d$.*

*Proof.* We induct on $d \ge 1$. Since $K$ is discrete, the set of sublattice determinants below any finite threshold is finite, so $\mu_1 := \min\{\det(N)^{1/\operatorname{rk}(N)} : \{0\} \ne N \subseteq K\}$ is attained. Weak stability gives $\mu_1 \ge 1$. Choose a nonzero sublattice $M_1 \subseteq K$ achieving $\det(M_1)^{1/\operatorname{rk}(M_1)} = \mu_1$ of maximal rank $k := \operatorname{rk}(M_1) \in \{1, \dots, d\}$; maximality forces $M_1$ to be primitive in $K$ (any proper superlattice of the same rank in $K$ has strictly smaller determinant).

Set $\widetilde{M}_1 := \mu_1^{-1} M_1$. Then $\det(\widetilde{M}_1) = 1$, and for every nonzero sublattice $N \subseteq M_1$, $\det(\mu_1^{-1} N) = \bigl(\det(N)^{1/\operatorname{rk}(N)}/\mu_1\bigr)^{\operatorname{rk}(N)} \ge 1$, so $\widetilde{M}_1 \in \mathcal{S}_k$. Since $\mu_1 \ge 1$ and $\Theta_{\widetilde{M}_1}(\cdot)$ is strictly decreasing,
$$
\Theta_{M_1}(s) = \Theta_{\widetilde{M}_1}(\mu_1^2 s) \le \Theta_{\widetilde{M}_1}(s) \le \Theta_{\mathbb{Z}^k}(s),
$$
with equality iff $\mu_1 = 1$ and $M_1 = \widetilde{M}_1 \cong \mathbb{Z}^k$.

If $k = d$, then $M_1 = K$ and the claim follows. Suppose $k < d$, and let $Q := \pi_{M_1^\perp}(K)$ be the orthogonal projection of $K$ onto $M_1^\perp$, a lattice of rank $d - k$. For every nonzero sublattice $\overline{N} \subseteq Q$ of rank $j \ge 1$, its preimage $N := \pi_{M_1^\perp}^{-1}(\overline{N}) \cap K$ is a sublattice of $K$ of rank $k + j$ with $\det(N) = \det(M_1)\det(\overline{N})$. Minimality of $\mu_1$ yields $\det(N) \ge \mu_1^{k+j} = \det(M_1)\mu_1^j$, so $\det(\overline{N}) \ge \mu_1^j \ge 1$. Thus $Q$ is weakly stable of rank $d - k < d$.

By Poisson summation on $\operatorname{span}(M_1)$, for every shift $c \in \operatorname{span}(M_1)$,
$$
\Theta_{M_1 + c}(s) = \det(M_1)^{-1} s^{-k/2} \sum_{w \in M_1^*} e^{2\pi i \langle w, c \rangle} e^{-\frac{\pi}{s}\|w\|^2} \le \det(M_1)^{-1} s^{-k/2} \sum_{w \in M_1^*} e^{-\frac{\pi}{s}\|w\|^2} = \Theta_{M_1}(s),
$$
with equality iff $e^{2\pi i \langle w, c \rangle} = 1$ for all $w \in M_1^*$, i.e., $c \in M_1$ (cf. [1, Claim 2.2 and Lemma 2.3]). Decomposing $K$ into cosets of $M_1$ indexed by $\bar{y} \in Q$ (with representatives $\bar{y} + c_{\bar{y}} \in K$, $c_{\bar{y}} \in \operatorname{span}(M_1)$) and applying the induction hypothesis to $Q$,
$$
\Theta_K(s) = \sum_{\bar{y} \in Q} e^{-\pi s \|\bar{y}\|^2} \Theta_{M_1 + c_{\bar{y}}}(s) \le \Theta_{M_1}(s)\,\Theta_Q(s) \le \Theta_{\mathbb{Z}^k}(s)\,\Theta_{\mathbb{Z}^{d-k}}(s) = \Theta_{\mathbb{Z}^d}(s).
$$
Equality forces $\mu_1 = 1$, $M_1 \cong \mathbb{Z}^k$, $Q \cong \mathbb{Z}^{d-k}$, and $c_{\bar{y}} \in M_1$ for every $\bar{y} \in Q$, hence $K = M_1 \oplus_\perp Q \cong \mathbb{Z}^d$. $\square$

## 3.2 Reduction to strict interior global maxima and geometric constraints

Let $\operatorname{int}(\mathcal{S}_n)$ denote the set of unit-covolume lattices $L \subset \mathbb{R}^n$ such that every proper nonzero sublattice $L' \subsetneq L$ satisfies the strict inequality $\det(L') > 1$.

**Lemma 3.3 (Interior-maximum reduction, variations, and dual-layer geometry).**
*Fix $n \ge 2$ and assume Theorem 1 holds in all ranks $1, \dots, n-1$. Let $t > 0$ be fixed, and let $L \in \mathcal{S}_n$ maximize $\Theta_{\cdot}(t)$ over $\mathcal{S}_n$.*
1. *(Compactness and boundary exclusion.)* *A maximizer exists in $\mathcal{S}_n$. If $L \in \partial \mathcal{S}_n$ (i.e., $L$ admits a proper nonzero sublattice $M \subsetneq L$ with $\det(M) = 1$), then $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$, with equality if and only if $L \cong \mathbb{Z}^n$.*
2. *(Interior dual symmetry and parameter bounds.)* *If $L \in \operatorname{int}(\mathcal{S}_n)$ and $\Theta_L(t) \ge \Theta_{\mathbb{Z}^n}(t)$, then $L$ has an open neighborhood in $\mathrm{SL}_n(\mathbb{R})$ contained in $\operatorname{int}(\mathcal{S}_n)$, $L^* \in \operatorname{int}(\mathcal{S}_n)$ maximizes $\Theta_{\cdot}(1/t)$ over $\mathcal{S}_n$ with $\Theta_{L^*}(1/t) \ge \Theta_{\mathbb{Z}^n}(1/t)$, and $1 < \lambda_1(L)^2 \le \frac{2}{\pi}\Gamma(n/2+2)^{2/n}$, $1 < \lambda_1(L^*)^2 \le \frac{2}{\pi}\Gamma(n/2+2)^{2/n}$.*
3. *(Axisymmetric coordinates, variations, and Laplacian.)* *Let $(\tilde{L}, \tilde{t})$ be either $(L, t)$ or $(L^*, 1/t)$, with $\tilde{a} := \lambda_1(\tilde{L}) > 1$ and $\tilde{b} := \lambda_1(\tilde{L}^*) > 1$. Fix a shortest nonzero vector $v \in \tilde{L}$ ($\|v\| = \tilde{a}$) and set $\hat{v} := v/\|v\|$. For $x \in \tilde{L}$ and $y \in \tilde{L}^*$, decompose $x = x_1 \hat{v} + x_\perp$ and $y = y_1 \hat{v} + y_\perp$ ($x_\perp, y_\perp \in v^\perp$) and set*
$$
u_1(x) := \pi \tilde{t} x_1^2, \quad u_2(x) := \pi \tilde{t} \|x_\perp\|^2, \quad u(x) := u_1 + u_2,
$$
$$
v_1(y) := \frac{\pi}{\tilde{t}} y_1^2, \quad v_2(y) := \frac{\pi}{\tilde{t}} \|y_\perp\|^2, \quad v(y) := v_1 + v_2.
$$
*Define the three axisymmetric polynomials*
$$
T_I(u_1, u_2) := \frac{(n-1)u_1 - u_2}{n}, \qquad
T_H(u_1, u_2) := \frac{((n-1)u_1 - u_2)^2 - (n-1)^2 u_1 - u_2}{n^2},
$$
$$
T_D(u_1, u_2) := \frac{(u_1 + u_2)^2 - \frac{n+2}{2}(u_1 + u_2)}{n^2}.
$$
*Then*
$$
\sum_{x \in \tilde{L} \smallsetminus \{0\}} T_I(u_1, u_2) e^{-u} = 0, \qquad
\sum_{x \in \tilde{L} \smallsetminus \{0\}} T_H(u_1, u_2) e^{-u} \le 0, \qquad
\sum_{x \in \tilde{L} \smallsetminus \{0\}} T_D(u_1, u_2) e^{-u} \le 0.
$$
*In particular, $\pi \tilde{t} \tilde{a}^2 < \frac{n+2}{2}$ (and hence $\pi \tilde{t} < \frac{n+2}{2}$).*
4. *(Rank-2 stability and discrete dual layers.)* *Every off-axis vector $x \in \tilde{L} \smallsetminus \mathbb{R}v$ satisfies $u_1(x) \ge 0$, $u_2(x) \ge \frac{\pi \tilde{t}}{\tilde{a}^2}$, and $u_1(x) + u_2(x) \ge \pi \tilde{t} \tilde{a}^2$. Every higher axis multiple $x = m v$ ($m \in \mathbb{Z}, |m| \ge 2$) satisfies $u_2(x) = 0$ and $u_1(x) \ge 4 \pi \tilde{t} \tilde{a}^2$. Every dual vector $y \in \tilde{L}^*$ has $m := \langle y, v \rangle \in \mathbb{Z}$: if $m \ne 0$, then $v_1(y) \ge \frac{\pi}{\tilde{t}\tilde{a}^2}$, $v_2(y) \ge 0$, and $v_1(y) + v_2(y) \ge \frac{\pi \tilde{b}^2}{\tilde{t}}$; if $m = 0$, then $y$ lies in the rank-$(n-1)$ lattice $K := \tilde{L}^* \cap v^\perp$, which is weakly stable and therefore satisfies $\Theta_K(1/\tilde{t}) \le \Theta_{\mathbb{Z}^{n-1}}(1/\tilde{t})$.*

*Proof.*
*(1)* The space $\mathcal{S}_n$ is closed in $\mathrm{SL}_n(\mathbb{R})/\mathrm{SL}_n(\mathbb{Z})$ (as the intersection of the closed conditions $\det(L') \ge 1$ over sublattices) and precompact by Mahler's compactness criterion because every $L \in \mathcal{S}_n$ satisfies $\lambda_1(L) \ge 1$, hence $\mathcal{S}_n$ is compact ([1, arXiv:1611.05979v6, Proposition 2.5]). Since $\Lambda \mapsto \Theta_\Lambda(t)$ is continuous on $\mathcal{S}_n$, a global maximizer exists. If $L \in \partial\mathcal{S}_n$ has a proper nonzero sublattice $M \subsetneq L$ with $\det(M) = 1$, replace $M$ by its primitivization $M' := \operatorname{span}(M) \cap L$ (which has $1 \le \det(M') \le \det(M) = 1$, so $\det(M') = 1$ and $M' \in \mathcal{S}_k$ with $k := \operatorname{rk}(M') \in \{1, \dots, n-1\}$). Then $Q := \pi_{(M')^\perp}(L)$ has $\det(Q) = \det(L)/\det(M') = 1$, and every nonzero sublattice $\overline{N} \subseteq Q$ lifts to $N := \pi_{(M')^\perp}^{-1}(\overline{N}) \cap L$ with $\det(\overline{N}) = \det(N)/\det(M') = \det(N) \ge 1$, so $Q \in \mathcal{S}_{n-k}$. By the coset inequality in the proof of Lemma 3.2 and the induction hypothesis in ranks $k$ and $n-k$, $\Theta_L(t) \le \Theta_{M'}(t)\Theta_Q(t) \le \Theta_{\mathbb{Z}^k}(t)\Theta_{\mathbb{Z}^{n-k}}(t) = \Theta_{\mathbb{Z}^n}(t)$, with equality iff $L = M' \oplus_\perp Q \cong \mathbb{Z}^n$.

*(2)* *Openness.* Let $L \in \operatorname{int}(\mathcal{S}_n)$ and let $h \in \mathrm{SL}_n(\mathbb{R})$ be close to $I_n$; we show $hL \in \operatorname{int}(\mathcal{S}_n)$. Every nonzero proper sublattice $M \subsetneq L$ has $\det(M) \ge \det(M')$ for $M' := \operatorname{span}(M) \cap L$, which is primitive of the same rank $k \in \{1, \dots, n-1\}$, and $M \mapsto hM$ is a bijection from primitive sublattices of $L$ to primitive sublattices of $hL$. So it suffices to bound $\det(hM')$ below for primitive $M'$. Let $\sigma > 0$ be the smallest singular value of $h$. Then $\det(hM') \ge \sigma^k \det(M') \ge \sigma^{n}\det(M')$ when $\sigma \le 1$. Next, the set $F$ of primitive proper sublattices $M' \subset L$ with $\det(M') \le 2$ is finite: by Minkowski's second theorem its successive minima satisfy $\lambda_1 \cdots \lambda_k \le 2^k \det(M')/V_k \le 2^{k+1}/V_k$ ($V_k$ the volume of the unit $k$-ball), and each $\lambda_i \ge \lambda_1(L) > 0$, so $\lambda_k \le C_n$ for a constant $C_n$ depending only on $n$ and $\lambda_1(L)$. Hence $M'$ is spanned by $k$ linearly independent vectors of $L$ of norm at most $C_n$, a finite set, and $M' = \operatorname{span} \cap L$ is determined by the span. Put $d_0 := \min(\{2\} \cup \{\det(M') : M' \in F\}) > 1$ (each element of $F$ has $\det > 1$ by assumption). Choose a neighborhood of $I_n$ on which $\sigma^n d_0 > 1$ (possible since $\sigma \to 1$ as $h \to I_n$). Then for primitive $M'$ with $\det(M') \le 2$ we get $\det(hM') \ge \sigma^n d_0 > 1$, and for $\det(M') > 2$ we get $\det(hM') \ge 2\sigma^n > 1$ once $\sigma^n > 1/2$. Thus $hL \in \operatorname{int}(\mathcal{S}_n)$, so $\operatorname{int}(\mathcal{S}_n)$ is open in $\mathrm{SL}_n(\mathbb{R})$ (cf. [1, arXiv:1611.05979v6, Proposition 2.5]). For any primitive sublattice $M' \subseteq L^*$ of rank $k \in \{1, \dots, n-1\}$, set $V := \operatorname{span}(M')$ and $N := L \cap V^\perp$. Because $M' = L^* \cap V = (\pi_V(L))^*$, we have $\det(\pi_V(L)) = \det(M')^{-1}$, hence $1 = \det(L) = \det(N)\det(\pi_V(L)) = \det(N)/\det(M')$, i.e., $\det(M') = \det(N) > 1$. For any non-primitive nonzero proper sublattice $M'' \subseteq L^*$, letting $M' := \operatorname{span}(M'') \cap L^*$ gives $\det(M'') = [M':M'']\det(M') > 1$. Thus $L^* \in \operatorname{int}(\mathcal{S}_n)$, and Poisson summation $\Theta_{\Lambda^*}(1/t) = t^{n/2}\Theta_\Lambda(t)$ shows that $L^*$ maximizes $\Theta_{\cdot}(1/t)$ over $\mathcal{S}_n$ with $\Theta_{L^*}(1/t) \ge \Theta_{\mathbb{Z}^n}(1/t)$. The strict lower bounds $\lambda_1(L) > 1$ and $\lambda_1(L^*) > 1$ are the rank-$1$ strict stability condition; the upper bounds are Lemma 3.1.

*(3)* Let $E$ be any real symmetric traceless $n \times n$ matrix, and define $h_E(s) := \Theta_{e^{sE}\tilde{L}}(\tilde{t})$ for $s \in (-\delta, \delta)$ small enough that $e^{sE}\tilde{L} \in \operatorname{int}(\mathcal{S}_n)$ and $\|e^{sE} x\|^2 \ge \frac{1}{2}\|x\|^2$ for all $x \in \mathbb{R}^n$. For $|s| < \delta$, each term $e^{-\pi \tilde{t}\|e^{sE} x\|^2}$ and its first and second $s$-derivatives are dominated uniformly in $s$ by $C(1 + \|x\|^4)e^{-\frac{1}{2}\pi \tilde{t}\|x\|^2}$, which is summable over $\tilde{L}$. By dominated convergence, $h_E$ is twice differentiable at $s = 0$ with termwise derivatives: writing $\psi_x(s) := \pi \tilde{t}\langle x, e^{2sE} x \rangle$, we have $\psi_x'(0) = 2\pi\tilde{t}\langle x, E x\rangle$ and $\psi_x''(0) = 4\pi\tilde{t}\langle x, E^2 x\rangle$, hence
$$
h_E'(0) = -2\pi\tilde{t}\sum_{x \in \tilde{L}\smallsetminus\{0\}} \langle x, Ex\rangle e^{-u(x)} = 0,
$$
$$
h_E''(0) = \sum_{x \in \tilde{L}\smallsetminus\{0\}} \big(4(\pi\tilde{t})^2 \langle x, Ex\rangle^2 - 4\pi\tilde{t}\langle x, E^2 x\rangle\big) e^{-u(x)} \le 0.
$$
Choosing $E = E_v := \operatorname{diag}\!\bigl(\frac{n-1}{n}, -\frac{1}{n}, \dots, -\frac{1}{n}\bigr)$ in an orthonormal basis with first vector $\hat{v}$ gives $\pi\tilde{t}\langle x, E_v x\rangle = \frac{(n-1)u_1 - u_2}{n} = T_I(u_1, u_2)$ and $\pi\tilde{t}\langle x, E_v^2 x\rangle = \frac{(n-1)^2 u_1 + u_2}{n^2}$, so $-\frac{1}{2}h_{E_v}'(0) = 0$ and $\frac{1}{4}h_{E_v}''(0) \le 0$ yield the $T_I$ and $T_H$ relations.

Next let $\{E_i\}$ be an orthonormal basis of the space of real symmetric traceless $n \times n$ matrices under the Frobenius inner product $\operatorname{tr}(AB)$. By orthogonal invariance, to evaluate $\sum_i \langle x, E_i x\rangle^2$ and $\sum_i \langle x, E_i^2 x\rangle$ at a fixed vector $x$, take an orthonormal basis of $\mathbb{R}^n$ with $x = (\|x\|, 0, \dots, 0)^T$. Decomposing $\{E_i\}$ into off-diagonal basis matrices $\frac{1}{\sqrt{2}}(e_p e_q^T + e_q e_p^T)$ ($1 \le p < q \le n$) and diagonal traceless matrices $\operatorname{diag}(d^{(r)})$ ($1 \le r \le n-1$, where $\{d^{(r)}\}$ is an orthonormal basis of $\mathbf{1}^\perp \subset \mathbb{R}^n$ with projector $I_n - \frac{1}{n}\mathbf{1}\mathbf{1}^T$), we obtain:
- off-diagonal contributions: $\sum_{p<q}\langle x, E_{pq} x\rangle^2 = 0$ and $\sum_{p<q}\langle x, E_{pq}^2 x\rangle = \frac{n-1}{2}\|x\|^2$;
- diagonal contributions: $\sum_r (d_1^{(r)})^2 = (I_n - \frac{1}{n}\mathbf{1}\mathbf{1}^T)_{1,1} = \frac{n-1}{n}$, giving $\sum_r \langle x, D_r x\rangle^2 = \frac{n-1}{n}\|x\|^4$ and $\sum_r \langle x, D_r^2 x\rangle = \frac{n-1}{n}\|x\|^2$.

Summing $\sum_i h_{E_i}''(0) \le 0$ yields
$$
0 \ge \frac{4(n-1)}{n} \sum_{x \in \tilde{L}\smallsetminus\{0\}} \left(u(x)^2 - \frac{n+2}{2}u(x)\right) e^{-u(x)},
$$
and dividing by $4n(n-1) > 0$ gives the $T_D$ inequality (cf. [1, arXiv:1611.05979v6, Claim 7.1] and [13]). If $\pi\tilde{t}\tilde{a}^2 \ge \frac{n+2}{2}$, then every $x \in \tilde{L}\smallsetminus\{0\}$ satisfies $u(x) \ge \frac{n+2}{2}$, with strict inequality for infinitely many $x$, making $\sum_{x \ne 0} T_D(u_1, u_2) e^{-u} > 0$, a contradiction. Thus $\pi\tilde{t}\tilde{a}^2 < \frac{n+2}{2}$ (cf. [1, arXiv:1611.05979v6, Proposition 7.2]).

*(4)* Since $v \in \tilde{L}$ is a shortest nonzero vector, $v$ is primitive in $\tilde{L}$. For any $x \in \tilde{L}\smallsetminus\mathbb{R}v$, the sublattice $\mathbb{Z}v + \mathbb{Z}x \subseteq \tilde{L}$ has rank $2$ and determinant $\|v\|\cdot\|x_\perp\| = \tilde{a}\|x_\perp\|$. Stability of $\tilde{L}$ gives $\tilde{a}\|x_\perp\| \ge 1$, hence $u_2(x) = \pi\tilde{t}\|x_\perp\|^2 \ge \pi\tilde{t}/\tilde{a}^2$; also $u_1(x) \ge 0$ and $u_1(x) + u_2(x) = \pi\tilde{t}\|x\|^2 \ge \pi\tilde{t}\tilde{a}^2$. For $x = mv$ with $|m| \ge 2$, $u_2(x) = 0$ and $u_1(x) = m^2 \pi\tilde{t}\tilde{a}^2 \ge 4\pi\tilde{t}\tilde{a}^2$.

For any $y \in \tilde{L}^*$, $m := \langle y, v \rangle \in \mathbb{Z}$ and $y_1 = \langle y, \hat{v} \rangle = m/\tilde{a}$. If $m \ne 0$, then $v_1(y) = \frac{\pi}{\tilde{t}} m^2/\tilde{a}^2 \ge \frac{\pi}{\tilde{t}\tilde{a}^2}$, $v_2(y) \ge 0$, and $v_1(y) + v_2(y) = \frac{\pi}{\tilde{t}}\|y\|^2 \ge \frac{\pi \tilde{b}^2}{\tilde{t}}$. If $m = 0$, then $y \in K := \tilde{L}^* \cap v^\perp$. Since $K = (\pi_{v^\perp}(\tilde{L}))^*$, $K$ is a lattice of rank $n-1$ in $v^\perp$ (with $\det(K) = \tilde{a} > 1$). Every nonzero sublattice $M'' \subseteq K$ is a proper nonzero sublattice of $\tilde{L}^* \in \operatorname{int}(\mathcal{S}_n)$, so $\det(M'') > 1$. Hence $K$ is weakly stable of rank $n-1$, and Lemma 3.2 together with the induction hypothesis yields $\Theta_K(1/\tilde{t}) \le \Theta_{\mathbb{Z}^{n-1}}(1/\tilde{t})$. $\square$

## 3.3 The 2D axisymmetric Laguerre Fourier transform

For $\alpha > -1$ and integer $k \ge 0$, let $L_k^{(\alpha)}(z) := \sum_{m=0}^k (-1)^m \binom{k+\alpha}{k-m}\frac{z^m}{m!}$ be the generalized Laguerre polynomial, and define its normalized version
$$
\widetilde{L}_k^{(\alpha)}(2u) := \frac{L_k^{(\alpha)}(2u)}{L_k^{(\alpha)}(0)} = \sum_{m=0}^k \frac{(-2)^m k(k-1)\cdots(k-m+1)}{m!\,(\alpha+1)(\alpha+2)\cdots(\alpha+m)} u^m,
$$
which satisfies $\widetilde{L}_k^{(\alpha)}(0) = 1$.

**Lemma 3.4 (2D axisymmetric Laguerre Fourier transform).**
*Let $n \ge 2$, $\tilde{t} > 0$, and fix a unit vector $\hat{v} \in \mathbb{R}^n$. For integers $j, k \ge 0$, define the Schwartz function $\Phi_{j,k,\tilde{t}} : \mathbb{R}^n \to \mathbb{R}$ by*
$$
\Phi_{j,k,\tilde{t}}(x_1 \hat{v} + x_\perp) := \widetilde{L}_j^{(-1/2)}(2\pi\tilde{t} x_1^2)\,\widetilde{L}_k^{((n-3)/2)}(2\pi\tilde{t}\|x_\perp\|^2)\,e^{-\pi\tilde{t}(x_1^2 + \|x_\perp\|^2)}.
$$
*Then its $n$-dimensional Fourier transform $\widehat{\Phi}_{j,k,\tilde{t}}(y) := \int_{\mathbb{R}^n} \Phi_{j,k,\tilde{t}}(x) e^{-2\pi i \langle x, y \rangle}\,dx$ satisfies*
$$
\widehat{\Phi}_{j,k,\tilde{t}}(y_1 \hat{v} + y_\perp) = (-1)^{j+k} \tilde{t}^{-n/2}\,\Phi_{j,k,1/\tilde{t}}(y_1 \hat{v} + y_\perp).
$$
*Consequently, for any polynomial $P(u_1, u_2) = \sum_{j+k \le d} c_{j,k} \widetilde{L}_j^{(-1/2)}(2u_1)\widetilde{L}_k^{((n-3)/2)}(2u_2)$ and its dual polynomial $Q(v_1, v_2) = \sum_{j+k \le d} (-1)^{j+k} c_{j,k} \widetilde{L}_j^{(-1/2)}(2v_1)\widetilde{L}_k^{((n-3)/2)}(2v_2)$, every unit-covolume lattice $\tilde{L} \subset \mathbb{R}^n$ satisfies*
$$
\sum_{x \in \tilde{L}} P(u_1(x), u_2(x)) e^{-u(x)} = \tilde{t}^{-n/2} \sum_{y \in \tilde{L}^*} Q(v_1(y), v_2(y)) e^{-v(y)}.
$$

*Proof.* First fix any dimension $d \ge 1$, set $\alpha := d/2 - 1 > -1$, and put $\phi_{d,k,\tilde{t}}(z) := L_k^{(\alpha)}(2\pi\tilde{t}\|z\|^2) e^{-\pi\tilde{t}\|z\|^2}$ for $z \in \mathbb{R}^d$. By the standard Laguerre generating function, for every $z \in \mathbb{R}^d$ and complex $|w| < 1$,
$$
G_w(z) := (1 - w)^{-d/2} \exp\!\left(-\pi\tilde{t}\|z\|^2 \frac{1+w}{1-w}\right) = \sum_{k=0}^\infty \phi_{d,k,\tilde{t}}(z)\,w^k.
$$
On the circle $|w| = 1/2$, we have $|1 - w| \ge 1/2$ and $\operatorname{Re}\!\bigl(\frac{1+w}{1-w}\bigr) = \frac{1 - |w|^2}{|1 - w|^2} \ge \frac{3/4}{9/4} = \frac{1}{3}$. By Cauchy's integral formula on $|w| = 1/2$,
$$
|\phi_{d,k,\tilde{t}}(z)| = \left|\frac{1}{2\pi i}\oint_{|w|=1/2} \frac{G_w(z)}{w^{k+1}}\,dw\right| \le 2^{k + d/2} e^{-\frac{1}{3}\pi\tilde{t}\|z\|^2} \qquad (k \ge 0,\ z \in \mathbb{R}^d).
$$
Hence for every real $w \in (-1/4, 1/4)$, $\sum_{k=0}^\infty |\phi_{d,k,\tilde{t}}(z)\,w^k| \le 2^{d/2 + 1} e^{-\frac{1}{3}\pi\tilde{t}\|z\|^2} \in L^1(\mathbb{R}^d)$. By Fubini's theorem and the Gaussian Fourier transform with parameter $\tilde{t}\frac{1+w}{1-w} > 0$,
$$
\begin{aligned}
\sum_{k=0}^\infty \widehat{\phi}_{d,k,\tilde{t}}(\xi)\,w^k
&= \widehat{G_w}(\xi) = (1-w)^{-d/2}\left(\tilde{t}\frac{1+w}{1-w}\right)^{-d/2}\exp\!\left(-\frac{\pi}{\tilde{t}}\|\xi\|^2\frac{1-w}{1+w}\right) \\
&= \tilde{t}^{-d/2}(1+w)^{-d/2}\exp\!\left(-\frac{\pi}{\tilde{t}}\|\xi\|^2\frac{1+(-w)}{1-(-w)}\right)
= \tilde{t}^{-d/2} \sum_{k=0}^\infty (-1)^k \phi_{d,k,1/\tilde{t}}(\xi)\,w^k.
\end{aligned}
$$
Equating coefficients of $w^k$ gives $\widehat{\phi}_{d,k,\tilde{t}}(\xi) = (-1)^k \tilde{t}^{-d/2}\phi_{d,k,1/\tilde{t}}(\xi)$, and dividing by $L_k^{(\alpha)}(0) > 0$ preserves this identity for the normalized functions. Applying this to $d = 1$ ($\alpha = -1/2$) and $d = n-1$ ($\alpha = (n-3)/2$) and factoring $\int_{\mathbb{R}^n} = \int_{\mathbb{R}} \int_{\mathbb{R}^{n-1}}$ by Fubini's theorem establishes the Fourier transform formula for $\Phi_{j,k,\tilde{t}}$. Taking a finite linear combination and applying the Poisson summation formula to $\tilde{L}$ yields the lattice identity. $\square$

## 3.4 Master 2D axisymmetric exclusion criterion and exact rational bounds

**Proposition 3.5 (Master box exclusion criterion).**
*Fix $n \ge 5$, assume Theorem 1 holds in ranks $1, \dots, n-1$, and let $[\pi_{\mathrm{lo}}, \pi_{\mathrm{hi}}] \subset \mathbb{Q}$ satisfy $0 < \pi_{\mathrm{lo}} \le \pi \le \pi_{\mathrm{hi}}$. Consider a closed rational box $B = [t_1, t_2] \times [a_1, a_2] \times [b_1, b_2] \subset [1, \infty)^3$. Suppose there is a strict interior global maximizer $L \in \operatorname{int}(\mathcal{S}_n)$ of $\Theta_{\cdot}(t)$ with $\Theta_L(t) \ge \Theta_{\mathbb{Z}^n}(t)$ and $(t, \lambda_1(L)^2, \lambda_1(L^*)^2) \in B$. Then none of the following three conditions can hold:*

1. *(Laplacian cutoff, `RSD_triv`.)* *Either $\pi_{\mathrm{lo}} t_1 a_1 \ge \frac{n+2}{2}$ (primal side `P`), or $\pi_{\mathrm{lo}} b_1 / t_2 \ge \frac{n+2}{2}$ (dual side `D`).*
2. *(Degree-1 dual-mass cutoff, `Deg1_RegI`.)* *For rational lower bounds $1 \le \theta_{t_2,\mathrm{lo}} \le \Theta_{\mathbb{Z}}(t_2)$ and $1 \le \theta_{1/t_1,\mathrm{lo}} \le \Theta_{\mathbb{Z}}(1/t_1)$,*
$$
2(\pi_{\mathrm{lo}} t_1 a_1)\!\left(1 - \frac{1}{\theta_{t_2,\mathrm{lo}}^n}\right) + 2\!\left(\frac{\pi_{\mathrm{lo}} b_1}{t_2}\right)\!\left(1 - \frac{1}{\theta_{1/t_1,\mathrm{lo}}^n}\right) > n.
$$
3. *(Axisymmetric linear-SOS exclusion, `SOS`.)* *Choose a side $\sigma \in \{\mathrm{P}, \mathrm{D}\}$ and set*
$$
(\tilde{t}_1, \tilde{t}_2, \tilde{a}_1, \tilde{a}_2, \tilde{b}_1, \tilde{b}_2) :=
\begin{cases}
(t_1, t_2, a_1, a_2, b_1, b_2) & \text{if } \sigma = \mathrm{P}, \\
(1/t_2, 1/t_1, b_1, b_2, a_1, a_2) & \text{if } \sigma = \mathrm{D},
\end{cases}
$$
*and define the outer domain parameters*
$$
U_{\mathrm{lo}} := \pi_{\mathrm{lo}} \tilde{t}_1 \tilde{a}_1, \quad
U_{\mathrm{hi}} := \pi_{\mathrm{hi}} \tilde{t}_2 \tilde{a}_2, \quad
V_{\mathrm{lo}} := \frac{\pi_{\mathrm{lo}} \tilde{b}_1}{\tilde{t}_2}, \quad
U_{2,\mathrm{lo}} := \frac{\pi_{\mathrm{lo}} \tilde{t}_1}{\tilde{a}_2}, \quad
V_{1,\mathrm{lo}} := \frac{\pi_{\mathrm{lo}}^2}{U_{\mathrm{hi}}}.
$$
*Suppose there exist degree $d \in \{3, 5\}$, rational Laguerre coefficients $c = (c_{j,k})_{j+k \le d}$, and rational multipliers $\lambda_H, \lambda_D, \lambda_T, \lambda_{\mathrm{Ind}} \ge 0$, $\mu_I \in \mathbb{R}$, defining $P, Q$ as in Lemma 3.4 and*
$$
F_P(u_1, u_2) := \lambda_H T_H(u_1, u_2) + \mu_I T_I(u_1, u_2) + \lambda_D T_D(u_1, u_2) - \lambda_T - P(u_1, u_2),
$$
$$
F_{\mathrm{Ax}}(u_1) := F_P(u_1, 0), \qquad F_{M_0}(v_2) := Q(0, v_2) + \lambda_{\mathrm{Ind}},
$$
*such that:*
- *(i) $F_P(u_1, u_2)$ is a positive rational combination of atoms of the form $g_1^{e_1} g_2^{e_2} g_3^{e_3} R^2$ ($e_i \in \mathbb{Z}_{\ge 0}$, $R$ linear or quadratic, total degree $\le d$) with $g_1 = u_1$, $g_2 = u_2 - U_{2,\mathrm{lo}}$, $g_3 = u_1 + u_2 - U_{\mathrm{lo}}$;*
- *(ii) $Q(v_1, v_2)$ is a positive rational combination of the same form with $g_1 = v_1 - V_{1,\mathrm{lo}}$, $g_2 = v_2$, $g_3 = v_1 + v_2 - V_{\mathrm{lo}}$;*
- *(iii) $F_{\mathrm{Ax}}(u_1)$ is a positive rational combination of univariate atoms $(u_1 - 4 U_{\mathrm{lo}})^e R(u_1)^2$ of degree $\le d$;*
- *(iv) $F_{M_0}(v_2)$ is a positive rational combination of univariate atoms $(v_2 - V_{\mathrm{lo}})^e R(v_2)^2$ of degree $\le d$;*
- *(v) With exact rational outer bounds $0 < s_{\mathrm{lo}} \le \tilde{t}_2^{-n/2}$, $\tilde{t}_1^{-n/2} \le s_{\mathrm{hi}}$, $0 < e_{U_{\mathrm{hi}},\mathrm{lo}} \le e^{-U_{\mathrm{hi}}}$, $e^{-U_{\mathrm{lo}}} \le e_{U_{\mathrm{lo}},\mathrm{hi}}$, $r_{\min} \le \min_{u \in [U_{\mathrm{lo}}, U_{\mathrm{hi}}]} F_{\mathrm{Ax}}(u)$, $0 < \theta_{\tilde{t}_2,\mathrm{lo}} \le \Theta_{\mathbb{Z}}(\tilde{t}_2)$, $\Theta_{\mathbb{Z}}(1/\tilde{t}_2) \le \theta_{1/\tilde{t}_2,\mathrm{hi}}$, $\Theta_{\mathbb{Z}}(\tilde{t}_1) \le \theta_{\tilde{t}_1,\mathrm{hi}}$, and $0 < \sigma_{\tilde{t}_1,\mathrm{lo}} \le \sqrt{\tilde{t}_1}$, the combined rational lower bound satisfies*

$$
\begin{aligned}
\mathrm{obj}_{\mathbb{Q}} &:= \big(\mathbf{1}_{Q(0,0) \ge 0}\, s_{\mathrm{lo}} + \mathbf{1}_{Q(0,0) < 0}\, s_{\mathrm{hi}}\big) Q(0,0) - P(0,0) \\
&\quad + 2\big(\mathbf{1}_{r_{\min} \ge 0}\, e_{U_{\mathrm{hi}},\mathrm{lo}} + \mathbf{1}_{r_{\min} < 0}\, e_{U_{\mathrm{lo}},\mathrm{hi}}\big) r_{\min}
+ \lambda_T\!\left(\theta_{\tilde{t}_2,\mathrm{lo}}^n - 1\right) \\
&\quad - \lambda_{\mathrm{Ind}} \min\!\left(s_{\mathrm{hi}}\!\left(\theta_{1/\tilde{t}_2,\mathrm{hi}}^{n-1} - 1\right),\ \frac{\theta_{\tilde{t}_1,\mathrm{hi}}^{n-1}}{\sigma_{\tilde{t}_1,\mathrm{lo}}} - s_{\mathrm{lo}}\right) > 0.
\end{aligned}
$$

*Proof.*
*(1)* Under side `P`, $\pi t \lambda_1(L)^2 \ge \pi_{\mathrm{lo}} t_1 a_1 \ge \frac{n+2}{2}$, contradicting Lemma 3.3(3) for $(\tilde{L}, \tilde{t}) = (L, t)$. Under side `D`, $\frac{\pi}{t} \lambda_1(L^*)^2 \ge \pi_{\mathrm{lo}} b_1 / t_2 \ge \frac{n+2}{2}$, contradicting Lemma 3.3(3) for $(\tilde{L}, \tilde{t}) = (L^*, 1/t)$.

*(2)* By Theorem 2 (proved in Section 3.6 below), $2 u_0 (1 - 1/\Theta_L(t)) + 2 v_0 (1 - 1/\Theta_{L^*}(1/t)) \le n$. Since $\Theta_{\mathbb{Z}}(\cdot)$ is strictly decreasing, $t \in [t_1, t_2]$, and $\Theta_L(t) \ge \Theta_{\mathbb{Z}^n}(t)$ (which implies $\Theta_{L^*}(1/t) = t^{n/2}\Theta_L(t) \ge \Theta_{\mathbb{Z}^n}(1/t)$), we have $\Theta_L(t) \ge \Theta_{\mathbb{Z}}(t_2)^n \ge \theta_{t_2,\mathrm{lo}}^n \ge 1$ and $\Theta_{L^*}(1/t) \ge \Theta_{\mathbb{Z}}(1/t_1)^n \ge \theta_{1/t_1,\mathrm{lo}}^n \ge 1$, so $1 - 1/\theta_{t_2,\mathrm{lo}}^n \ge 0$ and $1 - 1/\theta_{1/t_1,\mathrm{lo}}^n \ge 0$. Multiplying by $u_0 \ge \pi_{\mathrm{lo}} t_1 a_1 > 0$ and $v_0 \ge \pi_{\mathrm{lo}} b_1 / t_2 > 0$ preserves signs and yields a contradiction when the left-hand side exceeds $n$.

*(3)* Set $(\tilde{L}, \tilde{t}) := (L, t)$ if $\sigma = \mathrm{P}$ and $(L^*, 1/t)$ if $\sigma = \mathrm{D}$. By Lemma 3.3(2), $\tilde{L} \in \operatorname{int}(\mathcal{S}_n)$ maximizes $\Theta_{\cdot}(\tilde{t})$ over $\mathcal{S}_n$ with $\Theta_{\tilde{L}}(\tilde{t}) \ge \Theta_{\mathbb{Z}^n}(\tilde{t})$, and $(\tilde{t}, \tilde{a}^2, \tilde{b}^2) \in [\tilde{t}_1, \tilde{t}_2] \times [\tilde{a}_1, \tilde{a}_2] \times [\tilde{b}_1, \tilde{b}_2]$. Combining Lemma 3.3(3), the global inequality $\sum_{x \ne 0} e^{-u(x)} = \Theta_{\tilde{L}}(\tilde{t}) - 1 \ge \Theta_{\mathbb{Z}^n}(\tilde{t}) - 1$, and Lemma 3.4 with $\lambda_H, \lambda_D, \lambda_T \ge 0$ and $\mu_I \in \mathbb{R}$ gives
$$
0 \ge \big(\tilde{t}^{-n/2} Q(0,0) - P(0,0)\big) + \lambda_T\big(\Theta_{\mathbb{Z}^n}(\tilde{t}) - 1\big) + \sum_{x \in \tilde{L}\smallsetminus\{0\}} F_P(u_1(x), u_2(x)) e^{-u(x)} + \tilde{t}^{-n/2}\sum_{y \in \tilde{L}^*\smallsetminus\{0\}} Q(v_1(y), v_2(y)) e^{-v(y)}.
$$
We lower-bound each of the four pieces uniformly on the box:
- **Origin term:** Since $\tilde{t} \in [\tilde{t}_1, \tilde{t}_2]$, we have $s_{\mathrm{lo}} \le \tilde{t}^{-n/2} \le s_{\mathrm{hi}}$, so $\tilde{t}^{-n/2} Q(0,0) - P(0,0) \ge (\mathbf{1}_{Q(0,0)\ge 0} s_{\mathrm{lo}} + \mathbf{1}_{Q(0,0)<0} s_{\mathrm{hi}}) Q(0,0) - P(0,0)$.
- **Global $\mathbb{Z}^n$ term:** Since $\lambda_T \ge 0$ and $\Theta_{\mathbb{Z}}(\cdot)$ is decreasing, $\lambda_T(\Theta_{\mathbb{Z}^n}(\tilde{t}) - 1) \ge \lambda_T(\theta_{\tilde{t}_2,\mathrm{lo}}^n - 1)$.
- **Primal sum:** Partition $\tilde{L} \smallsetminus \{0\}$ into $\{\pm v\}$, $\{mv : |m| \ge 2\}$, and $\tilde{L} \smallsetminus \mathbb{R}v$.
  * For $x = \pm v$, $u_2 = 0$ and $u_0 := u_1(v) = \pi \tilde{t} \tilde{a}^2 \in [U_{\mathrm{lo}}, U_{\mathrm{hi}}]$. Hence $F_P(u_0, 0) = F_{\mathrm{Ax}}(u_0) \ge r_{\min}$, and $e_{U_{\mathrm{hi}},\mathrm{lo}} \le e^{-U_{\mathrm{hi}}} \le e^{-u_0} \le e^{-U_{\mathrm{lo}}} \le e_{U_{\mathrm{lo}},\mathrm{hi}}$, yielding $2 F_{\mathrm{Ax}}(u_0) e^{-u_0} \ge 2(\mathbf{1}_{r_{\min}\ge 0} e_{U_{\mathrm{hi}},\mathrm{lo}} + \mathbf{1}_{r_{\min}<0} e_{U_{\mathrm{lo}},\mathrm{hi}}) r_{\min}$.
  * For $x = mv$ ($|m| \ge 2$), $u_2 = 0$ and $u_1 \ge 4 \pi\tilde{t}\tilde{a}^2 \ge 4 U_{\mathrm{lo}}$, so (iii) implies $F_{\mathrm{Ax}}(u_1) \ge 0$.
  * For $x \in \tilde{L} \smallsetminus \mathbb{R}v$, Lemma 3.3(4) gives $u_1 \ge 0$, $u_2 \ge \pi\tilde{t}/\tilde{a}^2 \ge U_{2,\mathrm{lo}}$, and $u_1 + u_2 \ge \pi\tilde{t}\tilde{a}^2 \ge U_{\mathrm{lo}}$, so $g_1, g_2, g_3 \ge 0$ and (i) implies $F_P(u_1, u_2) \ge 0$.
- **Dual sum:** Partition $\tilde{L}^* \smallsetminus \{0\}$ by $m = \langle y, v \rangle \in \mathbb{Z}$.
  * For $m \ne 0$, Lemma 3.3(4) gives $v_1 \ge \frac{\pi}{\tilde{t}\tilde{a}^2} = \frac{\pi^2}{\pi\tilde{t}\tilde{a}^2} \ge \frac{\pi_{\mathrm{lo}}^2}{U_{\mathrm{hi}}} = V_{1,\mathrm{lo}}$, $v_2 \ge 0$, and $v_1 + v_2 \ge \frac{\pi\tilde{b}^2}{\tilde{t}} \ge V_{\mathrm{lo}}$, so (ii) implies $Q(v_1, v_2) \ge 0$.
  * For $m = 0$ ($y \in K \smallsetminus \{0\}$, $v_1 = 0$, $v_2 \ge V_{\mathrm{lo}}$), (iv) implies $Q(0, v_2) \ge -\lambda_{\mathrm{Ind}}$. By Lemma 3.3(4), $\Theta_K(1/\tilde{t}) \le \Theta_{\mathbb{Z}}(1/\tilde{t})^{n-1}$. Using the 1D Jacobi identity $\tilde{t}^{-1/2}\Theta_{\mathbb{Z}}(1/\tilde{t}) = \Theta_{\mathbb{Z}}(\tilde{t})$, the quantity $S_{\mathrm{Ind}}(\tilde{t}) := \tilde{t}^{-n/2}(\Theta_{\mathbb{Z}}(1/\tilde{t})^{n-1} - 1)$ admits two exact forms:
    $$
    S_{\mathrm{Ind}}(\tilde{t}) = \tilde{t}^{-n/2}\big(\Theta_{\mathbb{Z}}(1/\tilde{t})^{n-1} - 1\big) \le s_{\mathrm{hi}}\big(\theta_{1/\tilde{t}_2,\mathrm{hi}}^{n-1} - 1\big),
    $$
    $$
    S_{\mathrm{Ind}}(\tilde{t}) = \tilde{t}^{-1/2}\Theta_{\mathbb{Z}}(\tilde{t})^{n-1} - \tilde{t}^{-n/2} \le \frac{\theta_{\tilde{t}_1,\mathrm{hi}}^{n-1}}{\sigma_{\tilde{t}_1,\mathrm{lo}}} - s_{\mathrm{lo}},
    $$
    where the first uses $\tilde{t} \ge \tilde{t}_1$ and $1/\tilde{t} \ge 1/\tilde{t}_2$, and the second uses $\tilde{t} \ge \tilde{t}_1$ and $\tilde{t} \le \tilde{t}_2$. Since $\lambda_{\mathrm{Ind}} \ge 0$, the $m = 0$ layer contributes at least $-\lambda_{\mathrm{Ind}} \min(\dots)$.

Summing all lower bounds gives $0 \ge \mathrm{obj}_{\mathbb{Q}} > 0$, a contradiction. $\square$

### Justification of exact rational primitives in the verifiers

Both verifiers evaluate Proposition 3.5 using only `fractions.Fraction` and exact integers:

1. **Enclosure of $\pi$.** For integer $m \ge 2$ and $N \ge 1$, the alternating series $\arctan(1/m) = \sum_{k=0}^\infty \frac{(-1)^k}{(2k+1)m^{2k+1}}$ has decreasing terms, so its $(2N)$-term partial sum (ending with a negative term) is a strict lower bound and adding the next positive term $\frac{1}{(4N+1)m^{4N+1}}$ gives a strict upper bound. Verifier 1 (`verify_axisym_proof.py`) applies Machin's identity $\frac{\pi}{4} = 4\arctan(1/5) - \arctan(1/239)$ with $(N_1, N_2) = (12, 6)$; Verifier 2 (`verify_axisym_independent.py`) applies Størmer's identity $\frac{\pi}{4} = 6\arctan(1/8) + 2\arctan(1/57) + \arctan(1/239)$ with $(10, 6, 5)$. Both truncate strictly outward by integer floor/ceiling and assert that their proved interval lies inside the certificate's stored enclosure $[\pi_{\mathrm{lo}}, \pi_{\mathrm{hi}}] = [\frac{6283185307}{2000000000}, \frac{3926990817}{1250000000}]$.
2. **Enclosure of $e^{-x}$ ($x \in \mathbb{Q}_{\ge 0}$).** Verifier 1 halves $x$ $k$ times until $r = x/2^k \le 1/2$, encloses $e^{-r}$ by the $16$-term alternating Taylor series (whose remainder is bounded in $[0, r^{16}/16!]$), and squares $k$ times, truncating strictly outward to a power-of-$2$ denominator via integer floor/ceiling (`trunc_outward`) after each squaring. Verifier 2 sets $m = \lfloor x/2 \rfloor + 1$ so $r = x/m \in [0, 2]$, encloses $e^{+r}$ by the $22$-term positive Taylor series plus the geometric tail upper bound $\frac{r^{23}}{23!}\frac{24}{24 - r}$, truncates outward to $10^{-15}$, and inverts $(e^{+r})^m$.
3. **Enclosure of $\sqrt{x}$ ($x \in \mathbb{Q}_{>0}$).** Verifier 1 writes $x = p/q$, sets $S = 10^{12}$, and computes $r = \lfloor \sqrt{pq S^2} \rfloor$ via `math.isqrt`, giving $\frac{r}{qS} \le \sqrt{x} \le \frac{r+1}{qS}$. Verifier 2 uses pure-rational Babylonian Newton iteration $g \mapsto \frac{1}{2}(g + x/g)$ with outward ceiling rounding to ensure $g^2 \ge x$, yielding $x/g \le \sqrt{x} \le g$. Both assert $\mathrm{lo}^2 \le x \le \mathrm{hi}^2$.
4. **Enclosure of $\Theta_{\mathbb{Z}}(t)$.** For $t \ge 1$, every integer $k \ge 2$ satisfies $k^2 - (4 + 5(k-2)) = (k-2)(k-3) \ge 0$, so
   $$
   1 + 2 e^{-\pi t} + 2 e^{-4\pi t} < \Theta_{\mathbb{Z}}(t) < 1 + 2 e^{-\pi t} + \frac{2 e^{-4\pi t}}{1 - e^{-5\pi t}}.
   $$
   For $0 < t < 1$, both verifiers apply the exact Jacobi identity $\Theta_{\mathbb{Z}}(t) = t^{-1/2}\Theta_{\mathbb{Z}}(1/t)$ with the proved $\sqrt{t}$ enclosure.
5. **Exact univariate minimum $r_{\min}$ on $[U_{\mathrm{lo}}, U_{\mathrm{hi}}]$.** Verifier 1 converts $F_{\mathrm{Ax}}(U_{\mathrm{lo}} + \tau(U_{\mathrm{hi}} - U_{\mathrm{lo}}))$ ($\tau \in [0, 1]$) into the degree-$d$ Bernstein basis $\sum_{j=0}^d b_j \binom{d}{j}\tau^j(1-\tau)^{d-j}$; since the Bernstein polynomials are nonnegative and sum to $1$ on $[0, 1]$, $\min_j b_j$ is an exact lower bound. Verifier 2 substitutes the Möbius map $u = \frac{U_{\mathrm{lo}} + U_{\mathrm{hi}} s}{1 + s}$ ($s \in [0, \infty)$) and clears the positive denominator $(1 + s)^d$: if $F_{\mathrm{Ax}}(u) - \mu = (1+s)^{-d}\sum_{k=0}^d a_k(\mu) s^k$, then $a_k(\mu) \ge 0$ for all $k$ implies $F_{\mathrm{Ax}}(u) \ge \mu$ on $[U_{\mathrm{lo}}, U_{\mathrm{hi}}]$; specifically, writing $F_{\mathrm{Ax}}\!\bigl(\frac{U_{\mathrm{lo}} + U_{\mathrm{hi}} s}{1+s}\bigr)(1+s)^d = \sum_{k=0}^d c_k s^k$ and noting $(1+s)^d = \sum_{k=0}^d \binom{d}{k} s^k$, the ratio $\min_k c_k / \binom{d}{k}$ is an exact lower bound (which algebraically equals the Bernstein minimum).

## 3.5 Proof of Theorem 1 ($1 \le n \le 12$)

*Proof of Theorem 1.* We proceed by strong induction on $n \in \{1, \dots, 12\}$. For $n = 1$, every unit-covolume lattice $L \in \mathcal{S}_1$ is isometric to $\mathbb{Z}$, so Lemma 3.2 yields the claim for all rank-$1$ weakly stable lattices. For $2 \le n \le 4$ (established previously by Regev and Stephens-Davidowitz [1, arXiv:1611.05979v6, Theorem 1.6 and the remark at the end of Section 7]), the induction step also follows directly from Lemma 3.3: assuming Theorem 1 in ranks $1, \dots, n-1$, by duality it suffices to take $t \ge 1$; if a global maximizer $L \in \mathcal{S}_n$ of $\Theta_{\cdot}(t)$ lay in $\operatorname{int}(\mathcal{S}_n)$, then Lemma 3.3(3) would give $\pi < \pi t \lambda_1(L)^2 < \frac{n+2}{2} \le 3$, contradicting $\pi > 3$; hence every global maximizer lies on $\partial\mathcal{S}_n$, and Lemma 3.3(1) plus Lemma 3.2 yields $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ with equality iff $L \cong \mathbb{Z}^n$.

Now fix $n \in \{5, \dots, 12\}$ and assume Theorem 1 holds in all ranks $1, \dots, n-1$. By Lemma 3.2, it suffices to prove that for every unit-covolume stable lattice $L \in \mathcal{S}_n$ and every $t > 0$, $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ with equality iff $L \cong \mathbb{Z}^n$. By Poisson summation $\Theta_{L^*}(1/t) = t^{n/2}\Theta_L(t)$ and the duality invariance of $\mathcal{S}_n$, we may assume $t \ge 1$.

Fix $t \ge 1$, and let $L \in \mathcal{S}_n$ maximize $\Theta_{\cdot}(t)$ over $\mathcal{S}_n$. Since $\mathbb{Z}^n \in \mathcal{S}_n$, we have $\Theta_L(t) \ge \Theta_{\mathbb{Z}^n}(t)$. Suppose for contradiction that $L \in \operatorname{int}(\mathcal{S}_n)$. By Lemma 3.3(2)–(3) and Lemma 3.1, the parameters $(t, \lambda_1(L)^2, \lambda_1(L^*)^2)$ satisfy
$$
1 \le t < \frac{n+2}{2\pi} < t_{\max}, \qquad 1 < \lambda_1(L)^2 < G_n, \qquad 1 < \lambda_1(L^*)^2 < G_n,
$$
where $(t_{\max}, G_n)$ are the exact rational outer bounds stored in `certs/cert_n{n:02d}.json` and verified by `pi_lo * t_max > (n+2)/2` and Lemma 3.1. Thus $(t, \lambda_1(L)^2, \lambda_1(L^*)^2)$ lies in the root box $B_0 := [1, t_{\max}] \times [1, G_n] \times [1, G_n]$.

The certificate tree for dimension $n$ recursively bisects $B_0$ along coordinate hyperplanes $t = m$, $a = m$, or $b = m$ (with exact rational split points $m$ strictly inside the corresponding interval), so the leaf boxes partition $B_0$ with zero gaps. Therefore $(t, \lambda_1(L)^2, \lambda_1(L^*)^2)$ belongs to at least one leaf box $B$. As verified in exact rational arithmetic by both `verify_axisym_proof.py` and `verify_axisym_independent.py` (Section 4), every leaf $B$ satisfies one of conditions (1), (2), or (3) of Proposition 3.5, contradicting the existence of $L \in \operatorname{int}(\mathcal{S}_n)$.

Hence no global maximizer of $\Theta_{\cdot}(t)$ over $\mathcal{S}_n$ lies in $\operatorname{int}(\mathcal{S}_n)$: every global maximizer lies on $\partial\mathcal{S}_n$. By Lemma 3.3(1), every $L \in \partial\mathcal{S}_n$ satisfies $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$, with equality iff $L \cong \mathbb{Z}^n$. Therefore $\Theta_L(t) \le \Theta_{\mathbb{Z}^n}(t)$ for all $L \in \mathcal{S}_n$, with equality iff $L \cong \mathbb{Z}^n$, completing the induction step. $\square$

## 3.6 Proofs of Theorems 2 and 3 and Proposition 4

*Proof of Theorem 2.* Differentiating the Poisson summation identity $\Theta_L(t) = t^{-n/2}\Theta_{L^*}(1/t)$ termwise with respect to $t > 0$ (justified on compact subsets of $(0, \infty)$ by rapid Gaussian decay) yields
$$
-\pi \sum_{x \in L \smallsetminus \{0\}} \|x\|^2 e^{-\pi t \|x\|^2}
= -\frac{n}{2} t^{-n/2 - 1} \Theta_{L^*}(1/t) + \frac{\pi}{t^2} t^{-n/2} \sum_{y \in L^* \smallsetminus \{0\}} \|y\|^2 e^{-\frac{\pi}{t}\|y\|^2}.
$$
Multiplying by $-2t$ and rearranging using $t^{-n/2}\Theta_{L^*}(1/t) = \Theta_L(t)$ gives the exact identity
$$
\sum_{x \in L \smallsetminus \{0\}} (2\pi t \|x\|^2) e^{-\pi t \|x\|^2}
+ t^{-n/2} \sum_{y \in L^* \smallsetminus \{0\}} \left(\frac{2\pi}{t}\|y\|^2\right) e^{-\frac{\pi}{t}\|y\|^2}
= n \Theta_L(t).
$$
Dividing both sides by $\Theta_L(t) = t^{-n/2}\Theta_{L^*}(1/t)$ yields
$$
\mathbb{E}_{X \sim D_{L, 1/\sqrt{t}}}[2\pi t \|X\|^2] + \mathbb{E}_{Y \sim D_{L^*, \sqrt{t}}}\!\left[\frac{2\pi}{t}\|Y\|^2\right] = n.
$$
Since $2\pi t \|x\|^2 \ge 2 u_0$ for all $x \in L \smallsetminus \{0\}$ (an event of probability $1 - 1/\Theta_L(t)$) and $\frac{2\pi}{t}\|y\|^2 \ge 2 v_0$ for all $y \in L^* \smallsetminus \{0\}$ (an event of probability $1 - 1/\Theta_{L^*}(1/t) = 1 - 1/(t^{n/2}\Theta_L(t))$), we obtain
$$
2 u_0 \left(1 - \frac{1}{\Theta_L(t)}\right) + 2 v_0 \left(1 - \frac{1}{t^{n/2}\Theta_L(t)}\right) \le n.
$$
At $t = 1$ with $u_0 = v_0 = \pi r^2 > n/4$, this rearranges to $4\pi r^2 (1 - 1/\Theta_L(1)) \le n$, i.e., $\Theta_L(1) \le \frac{4\pi r^2}{4\pi r^2 - n} = 1 + \frac{n}{4\pi r^2 - n}$. $\square$

*Proof of Theorem 3.* Let $L \subset \mathbb{R}^n$ have $\det(L) = 1$ and be a critical point of $\Lambda \mapsto \Theta_\Lambda(t)$ on $\mathrm{SL}_n(\mathbb{R})$. As in the proof of Lemma 3.3(3), vanishing of the first variation along all traceless symmetric matrices $E$ gives $\sum_{v \in L} \langle v, E v\rangle e^{-\pi t\|v\|^2} = 0$, so $\sum_{v \in L} (v v^T) e^{-\pi t \|v\|^2}$ is a scalar multiple of $I_n$. Taking the trace and dividing by $\Theta_L(t)$ yields
$$
\operatorname{Cov}(D_{L, 1/\sqrt{t}}) = \frac{\beta}{2\pi t} I_n, \qquad \beta := \frac{1}{n}\mathbb{E}_{X \sim D_{L, 1/\sqrt{t}}}[2\pi t \|X\|^2].
$$
By the expectation identity proved in Theorem 2, $\beta + \frac{1}{n}\mathbb{E}_{Y \sim D_{L^*, \sqrt{t}}}[\frac{2\pi}{t}\|Y\|^2] = 1$; since both expectations are strictly positive, $\beta \in (0, 1)$, and $L^*$ is a critical point of $\Theta_{\cdot}(1/t)$ with dual parameter $\beta^* = 1 - \beta$.

Define the smooth, strictly positive, even density on $\mathbb{R}^n$ of Letwin, Reis, and Rothvoss [11, Section 3] with $A := t^{-1} I_n$:
$$
f_L(x) := \frac{e^{-\pi t \|x\|^2}}{\sum_{v \in L} e^{-\pi t \|x + v\|^2}}.
$$
Since $\sum_{v \in L} f_L(x + v) = 1 = 1/\det(L)$ for all $x \in \mathbb{R}^n$, $f_L$ is a probability density whose reduction modulo $L$ is uniform on $\mathbb{R}^n/L$. Expanding $\|x+v\|^2 = \|x\|^2 + \|v\|^2 + 2\langle x, v\rangle$ and pairing $v$ with $-v$ gives
$$
f_L(x) = \frac{1}{\Theta_L(t)\,\mathbb{E}_{X \sim D_{L, 1/\sqrt{t}}}[\cosh(2\pi t \langle X, x \rangle)]}.
$$
Integrating both sides over $\mathbb{R}^n$ uses $\int_{\mathbb{R}^n} f_L(x)\,dx = 1$ to yield claim (1).

By Lemmas 3.2 and 3.3 of Letwin, Reis, and Rothvoss [11] (applied with $A = t^{-1} I_n$), for every $x \in \mathbb{R}^n$,
$$
\nabla^2(-\log f_L)(x) = 4\pi^2 t^2 \operatorname{Cov}(D_{x + L, 1/\sqrt{t}}) \succeq 4\pi^2 t^2 \operatorname{Cov}(D_{L, 1/\sqrt{t}}) = (2\pi t \beta) I_n.
$$
Thus $f_L$ is $\alpha$-strongly log-concave with $\alpha := 2\pi t \beta$. Since $f_L$ is even, $\nabla(-\log f_L)(0) = 0$, so Taylor's theorem gives $-\log f_L(x) \ge -\log f_L(0) + \frac{\alpha}{2}\|x\|^2$, i.e., $f_L(x) \le \frac{1}{\Theta_L(t)} e^{-\pi t \beta \|x\|^2}$. Integrating over $\mathbb{R}^n$ gives
$$
1 = \int_{\mathbb{R}^n} f_L(x)\,dx \le \frac{1}{\Theta_L(t)} (t\beta)^{-n/2} \implies \Theta_L(t) \le (t\beta)^{-n/2}.
$$
Applying the same bound to $(L^*, 1/t)$ (with $\beta^* = 1 - \beta$) gives $\Theta_{L^*}(1/t) \le ((1-\beta)/t)^{-n/2} = t^{n/2}(1-\beta)^{-n/2}$, so $\Theta_L(t) = t^{-n/2}\Theta_{L^*}(1/t) \le (1-\beta)^{-n/2}$. Maximizing $\min((t\beta)^{-n/2}, (1-\beta)^{-n/2})$ over $\beta \in (0, 1)$ occurs at $t\beta = 1 - \beta$, giving $(1 + 1/t)^{n/2}$ and proving claim (2).

Finally, applying the converse part of Theorem 1.1 of Letwin, Reis, and Rothvoss [11, arXiv:2610.29238v2] to $f_L$ (with curvature $\alpha = 2\pi t \beta$) shows that $\sqrt{2\pi/\alpha}\,L^* = (t\beta)^{-1/2} L^*$ is weakly stable, so every nonzero sublattice $N \subseteq L^*$ of rank $j$ satisfies $\det(N) \ge (t\beta)^{j/2}$. Applying the same converse to $f_{L^*}$ (with curvature $\alpha^* = 2\pi(1-\beta)/t$) shows that $\sqrt{2\pi/\alpha^*}\,L = \sqrt{t/(1-\beta)}\,L$ is weakly stable, so every nonzero sublattice $M \subseteq L$ of rank $k$ satisfies $\det(M) \ge ((1-\beta)/t)^{k/2}$, proving claim (3). $\square$

*Proof of Proposition 4.* Because $\Lambda_m^* = \Lambda_m$, we have $\det(\Lambda_m) = 1$, $\det(L) = a^m a^{-m} = 1$, and $L^* = a^{-1}\Lambda_m \oplus_\perp a \Lambda_m$, which is isometric to $L$ by swapping the two orthogonal summands. Since $0 < a = \Theta_{\mathbb{Z}}(1)^{-2} < 1$, we have $\lambda_1(L)^2 = \lambda_1(L^*)^2 = \min(a^2, a^{-2})\lambda_1(\Lambda_m)^2 = a^2 \lambda_1(\Lambda_m)^2 = \Theta_{\mathbb{Z}}(1)^{-4}\lambda_1(\Lambda_m)^2$. By Poisson summation on $\Lambda_m$, $\Theta_{\Lambda_m}(a^2) = a^{-m}\Theta_{\Lambda_m}(a^{-2})$, so
$$
\Theta_L(1) = \Theta_{\Lambda_m}(a^2)\,\Theta_{\Lambda_m}(a^{-2}) = a^{-m} \Theta_{\Lambda_m}(a^{-2})^2 = \Theta_{\mathbb{Z}}(1)^{2m}\,\Theta_{\Lambda_m}\!\big(\Theta_{\mathbb{Z}}(1)^4\big)^2 > \Theta_{\mathbb{Z}^n}(1),
$$
since $\Theta_{\Lambda_m}(s) > 1$ for every $s > 0$. Evaluating at $\Lambda_8 = E_8$ ($\lambda_1^2 = 2$) and $\Lambda_{24} = \Lambda_{24}$ ($\lambda_1^2 = 4$) with $\Theta_{\mathbb{Z}}(1) \approx 1.086435$ ($\Theta_{\mathbb{Z}}(1)^{-4} \approx 0.717770$) gives the numerical values stated in Proposition 4. $\square$

---

# 4. Verification

All exact rational certificates for $5 \le n \le 12$ are stored in `certs/cert_n05.json` through `certs/cert_n12.json` ($3.13\,\mathrm{MB}$ combined, $406$ leaves total).

## 4.1 What is stored vs. recomputed

Each certificate JSON stores:
- the dimension $n$, outer bounds $t_{\max}, G_n \in \mathbb{Q}$, and an outer rational enclosure $[\pi_{\mathrm{lo}}, \pi_{\mathrm{hi}}] = [\frac{6283185307}{2000000000}, \frac{3926990817}{1250000000}]$;
- a binary space-partition tree whose internal nodes specify a split axis (`t`, `a`, or `b`) and rational midpoint `mid`, and whose leaves specify either `RSD_triv` (with side `P` or `D`), `Deg1_RegI`, or `SOS` (with degree $d \in \{3, 5\}$, side `P` or `D`, rational Laguerre vector `c`, rational multipliers `lams`, and four lists of self-describing polynomial atoms `atoms_P`, `atoms_Q`, `atoms_Ax`, `atoms_M0` with strictly positive rational weights).

No precomputed truth flags, polynomial evaluations, Bernstein minima, or objective values are stored or trusted. At verification time, each verifier separately:
1. prove a rational enclosure for $\pi$ from scratch and assert it lies inside the certificate's $[\pi_{\mathrm{lo}}, \pi_{\mathrm{hi}}]$;
2. assert $\pi_{\mathrm{lo}} t_{\max} > \frac{n+2}{2}$ and the Blichfeldt inequality of Lemma 3.1;
3. traverse the binary tree asserting strict midpoint containment (`lo < mid < hi`) so the leaves form a complete cover of $[1, t_{\max}] \times [1, G_n]^2$;
4. recompute the Laguerre transformation matrices, expand every atom from its specification (`M`, `SL`, `SQ`), assert exact coefficient-by-coefficient equality over $\mathbb{Q}$ for all four polynomial identities (`sum_P == FP_Q`, `sum_Q == Q_Q`, `sum_Ax == FAx_Q`, `sum_M0 == FM0_Q`), assert all cone multipliers $\lambda_H, \lambda_D, \lambda_T, \lambda_{\mathrm{Ind}} \ge 0$ and atom weights $> 0$, assert $\theta_{t_2,\mathrm{lo}} \ge 1$ and $\theta_{1/t_1,\mathrm{lo}} \ge 1$ on `Deg1_RegI` leaves, compute the exact rational outer bounds on $e^{-x}$, $\sqrt{x}$, $\Theta_{\mathbb{Z}}$, and $r_{\min}$, and assert $\mathrm{obj}_{\mathbb{Q}} > 0$. In `verify_axisym_proof.py`, the reported `min_obj` lower bound is formatted by pure-integer downward truncation (`format_sci_floor`) with an assertion verifying `printed <= min_obj`.

## 4.2 Summary of certified trees ($5 \le n \le 12$)

| $n$ | $G_n$ | $t_{\max}$ | Leaves | Max depth | `RSD_triv` | `Deg1_RegI` | `d3_P` | `d3_D` | `d5_P` | `d5_D` | $\min \mathrm{obj}_{\mathbb{Q}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $5$ | $17/10$ | $223/200$ | $3$ | $2$ | $2$ | $0$ | $1$ | $0$ | $0$ | $0$ | $\ge 1.082 \times 10^{-1}$ |
| $6$ | $46/25$ | $637/500$ | $3$ | $2$ | $2$ | $0$ | $1$ | $0$ | $0$ | $0$ | $\ge 9.817 \times 10^{-3}$ |
| $7$ | $99/50$ | $1433/1000$ | $7$ | $5$ | $3$ | $0$ | $2$ | $2$ | $0$ | $0$ | $\ge 2.386 \times 10^{-3}$ |
| $8$ | $211/100$ | $199/125$ | $14$ | $8$ | $6$ | $0$ | $6$ | $2$ | $0$ | $0$ | $\ge 4.185 \times 10^{-3}$ |
| $9$ | $9/4$ | $1751/1000$ | $35$ | $10$ | $11$ | $1$ | $19$ | $4$ | $0$ | $0$ | $\ge 6.277 \times 10^{-4}$ |
| $10$ | $119/50$ | $191/100$ | $46$ | $10$ | $16$ | $1$ | $10$ | $4$ | $12$ | $3$ | $\ge 1.041 \times 10^{-4}$ |
| $11$ | $251/100$ | $207/100$ | $74$ | $12$ | $26$ | $4$ | $9$ | $3$ | $27$ | $5$ | $\ge 1.987 \times 10^{-4}$ |
| $12$ | $66/25$ | $2229/1000$ | $224$ | $17$ | $65$ | $4$ | $23$ | $20$ | $105$ | $7$ | $\ge 1.681 \times 10^{-4}$ |
| **Total** | — | — | **$406$** | — | **$131$** | **$10$** | **$71$** | **$35$** | **$144$** | **$15$** | — |

## 4.3 Exact commands, outputs, hardware, and mutation tests

Tested on an Apple M5 Max (`Darwin arm64`, single thread, Python 3.9.6, `python3 -I`, zero external packages for both exact verifiers), invoked from an unrelated working directory. Run times vary by a few tenths of a second between runs (the per-dimension times below are from one run).

Both verifiers assert that the certificate set is exactly $n = 5, \dots, 12$ (one file per dimension, each file name matching the stored `n`) and that the leaf total is $406$, so a missing or duplicated file is rejected.

```bash
python3 -I verify_axisym_proof.py --test-mutations
```
Output:
```text
Proved 3.1415926535 < pi < 3.1415926536 (exact Q Machin series)
  n= 5: VERIFIED EXACT OVER Q | leaves=   3 | min_obj>=1.082e-01 | {'RSD_triv': 2, 'Deg1_RegI': 0, 'd3_P': 1, 'd3_D': 0, 'd5_P': 0, 'd5_D': 0} | 0.01s
  n= 6: VERIFIED EXACT OVER Q | leaves=   3 | min_obj>=9.817e-03 | {'RSD_triv': 2, 'Deg1_RegI': 0, 'd3_P': 1, 'd3_D': 0, 'd5_P': 0, 'd5_D': 0} | 0.01s
  n= 7: VERIFIED EXACT OVER Q | leaves=   7 | min_obj>=2.386e-03 | {'RSD_triv': 3, 'Deg1_RegI': 0, 'd3_P': 2, 'd3_D': 2, 'd5_P': 0, 'd5_D': 0} | 0.02s
  n= 8: VERIFIED EXACT OVER Q | leaves=  14 | min_obj>=4.185e-03 | {'RSD_triv': 6, 'Deg1_RegI': 0, 'd3_P': 6, 'd3_D': 2, 'd5_P': 0, 'd5_D': 0} | 0.05s
  n= 9: VERIFIED EXACT OVER Q | leaves=  35 | min_obj>=6.277e-04 | {'RSD_triv': 11, 'Deg1_RegI': 1, 'd3_P': 19, 'd3_D': 4, 'd5_P': 0, 'd5_D': 0} | 0.14s
  n=10: VERIFIED EXACT OVER Q | leaves=  46 | min_obj>=1.041e-04 | {'RSD_triv': 16, 'Deg1_RegI': 1, 'd3_P': 10, 'd3_D': 4, 'd5_P': 12, 'd5_D': 3} | 0.36s
  n=11: VERIFIED EXACT OVER Q | leaves=  74 | min_obj>=1.987e-04 | {'RSD_triv': 26, 'Deg1_RegI': 4, 'd3_P': 9, 'd3_D': 3, 'd5_P': 27, 'd5_D': 5} | 0.68s
  n=12: VERIFIED EXACT OVER Q | leaves= 224 | min_obj>=1.681e-04 | {'RSD_triv': 65, 'Deg1_RegI': 4, 'd3_P': 23, 'd3_D': 20, 'd5_P': 105, 'd5_D': 7} | 2.37s
Mutation tests: 6/6 corrupted certificates rejected by AssertionError.
ALL 8 DIMENSIONS (406 total leaves) VERIFIED IN 3.64s.
```

Second implementation of the same checker (`verify_axisym_independent.py`). It uses a different arithmetic layer (Størmer's formula for $\pi$, reciprocal positive Taylor series for $e^{-x}$, Babylonian Newton iteration for $\sqrt{x}$, three-term Laguerre recurrence with exact Laguerre ODE verification $x L'' + (\alpha+1-x)L' + kL \equiv 0$, Möbius substitution for $r_{\min}$, and dictionary-based sparse bivariate polynomial arithmetic), but it reads the same certificate format and transcribes the same Proposition 3.5 conditions (the quantities $T_H$, $T_D$ and the leaf conditions) as the first. It therefore checks the arithmetic twice; it does not re-derive the mathematics.
```bash
python3 -I verify_axisym_independent.py
```
Output:
```text
Proved 3.1415926535 < pi < 3.1415926536 (exact Q Stormer series)
  n= 5: VERIFIED EXACT OVER Q (second implementation) | leaves=   3 | 0.01s
  n= 6: VERIFIED EXACT OVER Q (second implementation) | leaves=   3 | 0.01s
  n= 7: VERIFIED EXACT OVER Q (second implementation) | leaves=   7 | 0.03s
  n= 8: VERIFIED EXACT OVER Q (second implementation) | leaves=  14 | 0.06s
  n= 9: VERIFIED EXACT OVER Q (second implementation) | leaves=  35 | 0.18s
  n=10: VERIFIED EXACT OVER Q (second implementation) | leaves=  46 | 0.40s
  n=11: VERIFIED EXACT OVER Q (second implementation) | leaves=  74 | 0.70s
  n=12: VERIFIED EXACT OVER Q (second implementation) | leaves= 224 | 2.83s
ALL 8 DIMENSIONS (406 leaves) VERIFIED IN 4.21s (second implementation).
```

The six built-in mutation tests of `verify_axisym_proof.py` (run with `--test-mutations`) corrupt (1) a Laguerre coefficient `c[0]`, (2) the sign of an atom weight in `atoms_P`, (3) `G_n` to `1/1`, (4) `t_max` to `1/1`, (5) the cone multiplier `lH` to `-1/100`, and (6) the certificate set by dropping one entry from the in-memory list of certificate files (a real file deletion is tested separately, below); all raise `AssertionError`. `verify_axisym_independent.py --test-mutations` runs the dropped-file mutation (6) only. Separately, a copy of the package with `certs/cert_n12.json` deleted was rejected by both verifiers with `AssertionError: certificate set must be exactly n=5..12`.

*Shipped files.* The package contains `README.md`, `LICENSE`, `paper/`, `certs/`, `generate_certificates.py`, `verify_axisym_proof.py`, `verify_axisym_independent.py`, `GENERAL_PROOF_ANALYSIS.md`, and `logs/` (saved verifier output). `generate_certificates.py` produced the certificates; it needs `numpy` and `scipy` and is not part of the proof, since the verifiers read only the certificate files. The Fourier identities on which Lemma 3.4 rests are proved on paper in Section 3.3.

## 4.4 What the verifiers do and do not check

The two verifiers check the exact arithmetic inequalities and polynomial sum-of-squares identities in Proposition 3.5 and the completeness of the coordinate-bisection cover of $[1, t_{\max}] \times [1, G_n]^2$ for $n = 5, \dots, 12$. They do **not** formalize or machine-check the paper proofs of Lemmas 3.1–3.4, the derivation of Proposition 3.5, the base case $1 \le n \le 4$ (proved on paper in Section 3.5 and in [1, arXiv:1611.05979v6, Theorem 1.6 and remark at the end of Section 7]), or Theorems 2–3 and Proposition 4.

---

# 5. Scope and limits

- **Unread classical sources.** Blichfeldt [12] and Sarnak–Strömbergsson [13] were not inspected directly in print; they are cited for historical attribution and as cited in [1, arXiv:1611.05979v6, Claim 7.1], while self-contained proofs of both inequalities used here are given in Lemma 3.1 and Lemma 3.3(3).
- **Prose vs. machine-checked steps.** The reduction lemmas, Fourier transform identity, equality characterization, and Theorems 2–3 and Proposition 4 are proved on paper only and have not been formalized in an interactive theorem prover (such as Lean 4). Only the finite certificate checks for $5 \le n \le 12$ are machine-verified.
- **Dimensions $n \ge 13$.** Theorem 1 is proved for $1 \le n \le 12$ only; no exact rational certificates have been constructed for $n \ge 13$. Proposition 4 and the dimension-$32$ local maxima of [4, arXiv:2105.07868v2, Section 5.4] are informal indications that arguments of the present type may need additional input in higher dimensions; we make no claim of a barrier. Establishing the tight inequality for general weakly stable lattices in all dimensions $n \ge 1$ remains open.
- **Code provenance.** The verification and certificate-generation scripts (`verify_axisym_proof.py`, `verify_axisym_independent.py`, `generate_certificates.py`) were written for this work using standard Python libraries (plus `numpy`/`scipy` for the generator only).

---

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

---

# References

1. O. Regev and N. Stephens-Davidowitz, *A Reverse Minkowski Theorem*, Ann. of Math. (2) 199 (2024), no. 1, 1–49, doi:10.4007/annals.2024.199.1.1, arXiv:1611.05979v6.
2. U. Shapira and B. Weiss, *Stable lattices and the diagonal group*, J. Eur. Math. Soc. (JEMS) 18 (2016), no. 8, 1753–1767, doi:10.4171/jems/628, arXiv:1609.08481v1.
3. U. Shapira and B. Weiss, *A volume estimate for the set of stable lattices*, C. R. Math. Acad. Sci. Paris 352 (2014), no. 11, 875–879, doi:10.1016/j.crma.2014.08.019, arXiv:1408.1248v1.
4. A. Heimendahl, A. Marafioti, A. Thiemeyer, F. Vallentin, and M. C. Zimmermann, *Critical even unimodular lattices in the Gaussian core model*, Int. Math. Res. Not. IMRN 2023, no. 6, 5352–5396, doi:10.1093/imrn/rnac164, arXiv:2105.07868v2.
5. Y. Eisenberg, O. Regev, and N. Stephens-Davidowitz, *A tight reverse Minkowski inequality for the Epstein zeta function*, Proc. Amer. Math. Soc. (published electronically 2022), doi:10.1090/proc/16306, arXiv:2201.05201v3.
6. M. F. Bollauf and H.-Y. Lin, *Generalized theta series of a lattice*, IEEE Information Theory Workshop (ITW), 2025, pp. 827–832, doi:10.1109/itw62417.2025.11240478, arXiv:2507.03178v2.
7. S. D. Kominers, *Saturation and no-go theorems for scalar Poisson certificates of Gaussian mass maximality*, arXiv:2605.26803v1 (2026).
8. S. D. Kominers, *A sharp reverse Minkowski inequality for the Gaussian mass of integral unimodular lattices through rank 32*, arXiv:2606.01347v1 (2026).
9. E. Uygun, *Closing the Rank-(33-44) Boundary for the Gaussian Mass of Integral Unimodular Lattices* (unreviewed Zenodo preprint, 2026), doi:10.5281/zenodo.24602692 (consolidating doi:10.5281/zenodo.22252047).
10. M. Shi, X. Dai, and P. Solé, *Gaussian mass inequalities for lattices*, arXiv:2611.19749v3 (2026).
11. B. Letwin, V. Reis, and T. Rothvoss, *Strongly log-concave measures and lattices*, arXiv:2610.29238v2 (2026).
12. H. F. Blichfeldt, *The minimum value of quadratic forms, and the closest packing of spheres*, Math. Ann. 101 (1929), 605–608, doi:10.1007/BF01454863.
13. P. Sarnak and A. Strömbergsson, *Minima of Epstein's zeta function and heights of flat tori*, Invent. Math. 165 (2006), no. 1, 115–151, doi:10.1007/s00222-005-0488-2.
14. M. F. Bollauf and H.-Y. Lin, *On the maximum flatness factor over unimodular lattices*, arXiv:2403.16932v3 (2025).
15. S. D. Kominers, *Majorization and Gaussian-mass maximality for Construction-A lattices from binary self-dual codes*, arXiv:2606.03482v2 (2026).
