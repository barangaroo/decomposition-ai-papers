---
title: "Upper bounds on the first Laplace eigenvalue of closed hyperbolic 3-manifolds ($\\lambda_1 < 46.992$) and 3-orbifolds ($\\lambda_1 < 325.2$), and bounds in terms of the first Betti number (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-04 · doi:10.5281/zenodo.24829795 · Preprint, not peer reviewed"
geometry: margin=2.5cm
fontsize: 10pt
header-includes:
  - \usepackage{amsmath,amssymb}
---

# Abstract

Let $\lambda_1(M)$ denote the first positive eigenvalue of the Laplace–Beltrami operator on functions. We prove: (A) every closed oriented hyperbolic 3-manifold satisfies $\lambda_1(M) < 5874/125 = 46.992$; (B) every closed oriented hyperbolic 3-orbifold satisfies $\lambda_1(M) < 1626/5 = 325.2$; (C) on a closed connected Riemannian $n$-manifold, or a closed oriented hyperbolic $n$-orbifold, whose Weitzenböck operator on $p$-forms satisfies $\mathcal{R}_p \ge -K_p$ and whose Betti number satisfies $b_p > \binom{n}{p}$, one has $\lambda_1 \le 2K_p b_p/(b_p - \binom{n}{p})$, with strict inequality for $b_p$ above an explicit threshold; for hyperbolic 3-orbifolds this reads $\lambda_1 \le 4b_1/(b_1-3)$ when $b_1 \ge 4$; (D) for closed oriented hyperbolic 3-orbifolds with $b_1 \ge b$, $b \in \{2,\dots,8,10\}$, explicit bounds from $18.816$ ($b=2$) down to $5.547$ ($b=10$), which give $\lambda_1 < 4b_1/(b_1-3)$ for every $b_1 \ge 4$. The strongest earlier bounds we know are those of Bonifacio, Mazáč and Pal (arXiv:2308.11174v1): $\lambda_1 < 193785/4096 \approx 47.3108$ for manifolds (Theorem 1.2), $\lambda_1 < 400$ for orbifolds (Theorem 7.3), and $\lambda_1 < 252549/8000 \approx 31.569$ for orbifolds with $b_1 \ge 1$ (Theorem 1.1). Theorems A and B use the Selberg trace formula criterion of that paper (Proposition 7.2) with other Gaussian widths and a partition of the volume range into exact rational patches; Theorem D uses their spectral identities (Theorem 4.12) for several harmonic 1-forms at once. Theorem C has a short pen-and-paper proof. The certificates for A, B and D are checked in exact rational arithmetic (Sturm sequences) by two independently written verifiers. We also record an exact representation-theoretic description of the second-order perturbation of $\lambda_1$ at the genus-2 Bolza surface, and floating-point numerical observations (not proofs) of the constants in it. Preprint, not peer reviewed.

# 1. Introduction and prior work

For a closed hyperbolic 3-manifold or 3-orbifold $M = \Gamma\backslash\mathbb{H}^3$ let $0 = \lambda_0 < \lambda_1(M) \le \lambda_2(M) \le \dots$ be the eigenvalues of $\Delta = -\operatorname{div}\nabla$ on functions. Bonifacio, Mazáč and Pal [BMP] proved upper bounds on $\lambda_1$ by two methods: linear programming applied to the spectral identities that follow from associativity of products of eigensections ([BMP, Theorem 4.12]), and linear programming applied to the Selberg trace formula ([BMP, Proposition 7.2]). Their results that we compare with are:

- $\lambda_1 < 193785/4096 \approx 47.3108$ for every closed oriented hyperbolic 3-manifold [BMP, Theorem 1.2];
- $\lambda_1 < 400$ for every closed oriented hyperbolic 3-orbifold [BMP, Theorem 7.3];
- $\lambda_1 < 252549/8000 \approx 31.569$ for every closed oriented hyperbolic 3-orbifold with $b_1 \ge 1$ [BMP, Theorem 1.1].

[BMP, §7] notes that Theorem 1.2 is the strongest upper bound on the spectral gap of closed hyperbolic 3-manifolds known to the authors, and that numerically their trace-formula bound seems to converge above $47$ as the derivative order grows. The largest spectral gap of a closed hyperbolic 3-manifold reported there is $29.218(5)$ (Meyerhoff manifold). For surfaces, the analogous associativity method was developed by Kravchuk, Mazáč and Pal [KMP] and by Bonifacio [Bon22]; Bonifacio [Bon21] treated general dimension.

**What is new here, and what is borrowed.** Theorems A and B apply [BMP, Proposition 7.2] unchanged. The difference is the choice of Gaussian width $\omega$ (down to $\omega = 1/6$ for manifolds and $\omega = 1/24$ for orbifolds, instead of $\omega = 1/2$) and a partition of the volume range into rational patches, each with its own functional. Theorem D implements the extension suggested in [BMP, §8, item 1]: it uses the spectral identities of [BMP, Theorem 4.12] for $b$ orthonormal harmonic 1-forms jointly instead of a single one. Theorem C is an elementary Bochner-type argument with the functions $\langle\omega_a,\omega_{a'}\rangle$ as test functions. For surfaces ($n=2$, $p=1$, $b_1 = 2g$, $K_1 = 1$) it gives $\lambda_1 \le 2g/(g-1)$, which contains nothing new: by [KMP, §4.5], Yang and Yau proved $\lambda_1\operatorname{Area} \le 8\pi(g+1)$ [YY], El Soufi and Ilias improved this to $8\pi\lfloor (g+3)/2\rfloor$ [ESI] (with area $4\pi(g-1)$ this equals $2g/(g-1)$ for $g = 2,3$ and is smaller for $g \ge 4$), and Ros (genus 3, $\lambda_1 \le 2(4-\sqrt7) \approx 2.7085$ for hyperbolic surfaces [Ros], as quoted in [KMP, §1]) and Karpukhin–Vinokurov (all genera [KV], as described in [KMP, §4.5]) improved it further in many genera.

**Search statement.** We searched arXiv (full-text queries on hyperbolic 3-manifold eigenvalue bounds, bootstrap bounds for hyperbolic manifolds, first eigenvalue and Betti number), the list of works citing [BMP] in OpenAlex, Zenodo (phrase queries "hyperbolic 3-manifolds" eigenvalue, "Selberg trace formula" "3-orbifolds", "conformal bootstrap" hyperbolic, and others), the lab's own Zenodo records, and the web, on 4 December 2026. We found no bound on $\lambda_1$ for closed hyperbolic 3-manifolds below $47.3108$, none for 3-orbifolds below $400$, and no earlier statement of Theorem D. For Theorem C (for $n \ge 3$) we did not find the statement, but the argument is elementary and the search was partial, so it may well be known. This is not a claim of priority; the OpenAlex citation list could only be checked in part (rate limits), as recorded in the accompanying self-check.

# 2. Results

Throughout, $M$ is closed and oriented, and $\lambda_1 = \lambda_1^{(0)}(M)$.

**Theorem A (computer-assisted).** Every closed oriented hyperbolic 3-manifold satisfies $\lambda_1(M) < 5874/125 = 46.992$.

**Theorem B (computer-assisted).** Every closed oriented hyperbolic 3-orbifold satisfies $\lambda_1(M) < 1626/5 = 325.2$.

**Theorem C (proved by hand).** Let $(M,g)$ be a closed connected Riemannian $n$-manifold, $n \ge 2$, and $1 \le p \le n-1$. Write the Hodge Laplacian on $p$-forms as $\Delta_H = \nabla^*\nabla + \mathcal{R}_p$ and suppose $\langle \mathcal{R}_p\eta,\eta\rangle \ge -K_p|\eta|^2$ pointwise for a constant $K_p > 0$. Let $N_p = \binom{n}{p}$. If $b_p(M) > N_p$, then
$$\lambda_1(M) \le \frac{2K_p\, b_p(M)}{b_p(M) - N_p},$$
and the inequality is strict if $b_p(M) > (n+1)N_p - \binom{n}{p+1} - \binom{n}{p-1}$. The same holds for closed oriented hyperbolic $n$-orbifolds, where $\mathcal{R}_p = -p(n-p)$, so $K_p = p(n-p)$. In particular, a closed oriented hyperbolic 3-orbifold with $b_1 \ge 4$ satisfies $\lambda_1 \le 4b_1/(b_1-3)$, strictly if $b_1 \ge 9$; a closed oriented hyperbolic 4-orbifold with $b_2 \ge 7$ satisfies $\lambda_1 \le 8b_2/(b_2-6)$, strictly if $b_2 \ge 23$.

**Proposition C$'$ (a second proof of the case $n=3$, $p=1$; computer-checked identity).** For $b \ge 4$, an explicit 7-term rational combination of the $N=2$ spectral identities of [BMP, Theorem 4.12] for $b$ orthonormal harmonic 1-forms gives the identity (3.2) below, which together with a Parseval lower bound yields $\lambda_1 \le 4b/(b-3)$ again.

**Theorem D (computer-assisted).** Let $M$ be a closed oriented hyperbolic 3-orbifold with $b_1(M) \ge b$. Then $\lambda_1(M) < \Lambda_b$, where

| $b$ | $\Lambda_b$ | decimal | $4b/(b-3)$ (Theorem C) |
|---:|---:|---:|---:|
| 2 | $2352/125$ | 18.816 | — |
| 3 | $7471/500$ | 14.942 | — |
| 4 | $12489/1000$ | 12.489 | 16 |
| 5 | $4927/500$ | 9.854 | 10 |
| 6 | $799/100$ | 7.990 | 8 |
| 7 | $6959/1000$ | 6.959 | 7 |
| 8 | $1261/200$ | 6.305 | 6.4 |
| 10 | $5547/1000$ | 5.547 | 5.714... |

For comparison, [BMP, Theorem 1.1] gives $\lambda_1 < 31.569$ under $b_1 \ge 1$.

**Corollary D.1.** Every closed oriented hyperbolic 3-orbifold with $b_1(M) \ge 4$ satisfies $\lambda_1(M) < 4b_1(M)/(b_1(M)-3)$.

*Proof.* For $b_1 \ge 9$ this is the strict case of Theorem C ($n=3$, $p=1$: the threshold is $4\cdot 3 - 3 - 1 = 8$). For $b_1 \in \{4,\dots,8\}$, apply Theorem D with $b = b_1$: each $\Lambda_b$ in the table is smaller than $4b/(b-3)$. $\square$

**Proposition E (exact representation theory at the Bolza surface).** Let $X$ be the Bolza surface ($y^2 = z(z^4-1)$), $\iota$ its hyperelliptic involution, and $O_h = \operatorname{Isom}(X)/\langle\iota\rangle$ (order 48), which contains the central orientation-reversing involution $J$. Then:

1. The real 6-dimensional tangent space $T_X\mathcal{T}_2$ decomposes under $O_h$ as $Q_+ \oplus Q_- \cong T_{2g} \oplus T_{2u}$, with $J = +1$ on $Q_+$ and $J = -1$ on $Q_-$.
2. For every 3-dimensional irreducible representation $V$ of $O_h$, $\operatorname{Sym}^2 V \cong A_{1g} \oplus E_g \oplus T_{2g}$; hence $\dim\operatorname{Hom}_{O_h}(Q_+, \operatorname{Sym}^2V) = 1$, $\dim\operatorname{Hom}_{O_h}(Q_-, \operatorname{Sym}^2V) = 0$, $\dim\operatorname{Hom}_{O_h}(Q_+\otimes Q_-, \operatorname{Sym}^2V) = 0$ and $\dim\operatorname{Hom}_{O_h}(\operatorname{Sym}^2 Q_-, \operatorname{Sym}^2V) = 3$.
3. Consequently, if the $\lambda_1$-eigenspace is a 3-dimensional irreducible $V$, then in $O_h$-adapted coordinates $(v,w) \in Q_+ \oplus Q_-$ the first-order part of the $3\times 3$ reduced perturbation matrix has the form $c_1\begin{pmatrix}0&v_3&v_2\\ v_3&0&v_1\\ v_2&v_1&0\end{pmatrix}$, which is traceless with smallest eigenvalue at most $-|c_1|\,\|v\|/\sqrt{3}$, and vanishes on $Q_-$; the second-order part restricted to $Q_-$ has the form $\alpha\|w\|^2 I_3 + (\beta-\gamma)\operatorname{diag}(w_1^2,w_2^2,w_3^2) + \gamma\, ww^{\mathsf T}$, with trace $(3\alpha+\beta)\|w\|^2$.

Proposition E reduces local maximality of $\lambda_1$ at the Bolza surface to two numbers, $c_1 \ne 0$ and $\alpha + \beta/3 < 0$. It does not decide their values. The floating-point observations in §5 suggest both conditions hold; a proof with interval arithmetic is given in a companion preprint by the same author [Pul26] (doi:10.5281/zenodo.24829799).

# 3. Proofs

## 3.1 Theorems A and B

[BMP, Proposition 7.1] writes the Selberg trace formula for a closed oriented hyperbolic 3-orbifold of volume $V$, tested against a Gaussian of width $\omega$ and its derivatives up to order $\Lambda$, in terms of explicit functions $N_{j,\omega}(V)$, $S_j(\lambda) = (-\lambda)^j/j!$ and $T_{j,\omega}(p)$. [BMP, Proposition 7.2] states: if a vector $\alpha = (\alpha_0,\dots,\alpha_\Lambda)$ satisfies (i) $\sum_j \alpha_j N_{j,\omega}(V) = 1$, (ii) $\sum_j\alpha_j S_j(\lambda) \ge 0$ for all $\lambda \ge \lambda_*$, and (iii) $\sum_j \alpha_j T_{j,\omega}(p) \ge 0$ for all $p \ge 0$, then $\lambda_1 < \lambda_*$. [BMP] use it for orbifolds as well (proof of Theorem 7.3); the elliptic terms correspond to $p = 0$ and are covered by (iii).

By the minimum-volume theorems, it suffices to treat $V \ge V_{\min}$. For manifolds: [Mil09, Theorem 1.3] (arXiv v3) states that a closed orientable hyperbolic 3-manifold of volume at most $0.943$ is homeomorphic to the Weeks manifold (completing [GMM09]); the volume of the Weeks manifold is $0.94270736\ldots$, the value quoted in [BMP, proof of Theorem 1.2], so every closed orientable hyperbolic 3-manifold has $V \ge 0.94270736\ldots > 942707/1000000$. We did not recompute the Weeks volume. For orbifolds: the smallest closed oriented hyperbolic 3-orbifold has volume $0.039050\ldots > 18/461$ ([GM09], [MM12]; as cited in [BMP, proof of Theorem 7.3]; we did not read these papers).

The certificate for each theorem covers $[V_{\min}, \infty)$ by consecutive rational patches $[V_{\rm lo}, V_{\rm hi}]$ (the last one unbounded). On each patch it fixes $\omega$, $\Lambda = L$, and rational $\alpha_1,\dots,\alpha_L$. Condition (i) then determines $\alpha_0(V) = (1 + A u)/(1-u)$ with $u = V E_\omega$, $E_\omega = e^{-\omega}/(8\pi^{3/2}\omega^{3/2})$ and $A = \sum_{j \ge 1}\alpha_j \nu_j$; here $N_{0,\omega}(V) = 1 - u$ and $N_{j,\omega}(V) = -u\,\nu_j$ for $j \ge 1$ with explicit rational $\nu_j$ ([BMP, Proposition 7.1]). This is a Möbius function of $u$, monotone on each patch provided $u = 1$ is not inside the patch; its range on the patch is therefore enclosed by its values at the endpoints (for the unbounded patch, by the value at $V_{\rm lo}$ and the limit $-A$). Since $S_0 \equiv 1$ and $T_0$ is a negative constant (it equals $-1$ after all $T_j$ are multiplied by the positive factor $2\sqrt{\pi\omega}\,e^{\omega}$, the normalisation used in the verifiers; in [BMP] $T_0=-e^{-\omega}/(2\sqrt{\pi\omega})$), conditions (ii) and (iii) for every $V$ in the patch follow from strict positivity on $[0,\infty)$ of the two rational polynomials obtained by replacing $\alpha_0$ by the smallest value of its range in (ii) and by the largest value in (iii). The patches are:

Theorem A ($\lambda_* = 5874/125$):

| patch | $V_{\rm lo}$ | $V_{\rm hi}$ | $\omega$ | $L$ |
|---:|---:|---:|---:|---:|
| 1 | $942707/10^6$ | $117863/125000$ | $1/6$ | 35 |
| 2 | $117863/125000$ | $945229/10^6$ | $1/6$ | 35 |
| 3 | $945229/10^6$ | $968011/10^6$ | $1/6$ | 21 |
| 4 | $968011/10^6$ | $131909/10^5$ | $1/6$ | 21 |
| 5 | $131909/10^5$ | $60773/10^4$ | $1/4$ | 13 |
| 6 | $60773/10^4$ | $22$ | $1/2$ | 7 |
| 7 | $22$ | $\infty$ | $1/3$ | 3 |

Theorem B ($\lambda_* = 1626/5$):

| patch | $V_{\rm lo}$ | $V_{\rm hi}$ | $\omega$ | $L$ |
|---:|---:|---:|---:|---:|
| 1 | $18/461$ | $140841/10^6$ | $1/24$ | 35 |
| 2 | $140841/10^6$ | $6297/10^4$ | $1/16$ | 13 |
| 3 | $6297/10^4$ | $7609/2500$ | $1/6$ | 9 |
| 4 | $7609/2500$ | $60773/10^4$ | $1/4$ | 9 |
| 5 | $60773/10^4$ | $22$ | $1/2$ | 7 |
| 6 | $22$ | $\infty$ | $1/3$ | 3 |

The verifiers (§4) recompute $N_j$, $S_j$, $T_j$ from their defining series in rational arithmetic, enclose $e^{-\omega}$, $\pi$ and $E_\omega$ between rationals, check that the patches tile $[V_{\min},\infty)$ without gaps and that no bounded patch contains $u = 1$ (the unbounded patch has $u > 1$ throughout), and certify the positivity of each polynomial on $[0,\infty)$ by an exact Sturm sequence together with positivity at $0$. Hence $\lambda_1 < \lambda_*$ for every $V \ge V_{\min}$. $\square$

## 3.2 Theorem C

Let $d\mu = \operatorname{Vol}(M)^{-1} dV_g$, $b = b_p(M) > N_p$, and let $\omega_1,\dots,\omega_b$ be an $L^2(d\mu)$-orthonormal basis of harmonic $p$-forms. (For an orbifold $\Gamma\backslash\mathbb{H}^n$, Hodge theory holds for $\Gamma$-invariant forms and all integrations by parts below are valid on the orbifold.) Define pointwise $b\times b$ symmetric matrices
$$A_{aa'} = \langle\omega_a,\omega_{a'}\rangle,\qquad B_{aa'} = \langle\nabla\omega_a,\nabla\omega_{a'}\rangle,\qquad R_{aa'} = \langle\mathcal{R}_p\omega_a,\omega_{a'}\rangle.$$

*Step 1.* Since $\nabla$ is metric, $\Delta A_{aa'} = \langle\nabla^*\nabla\omega_a,\omega_{a'}\rangle + \langle\omega_a,\nabla^*\nabla\omega_{a'}\rangle - 2B_{aa'}$, and $\nabla^*\nabla\omega_a = -\mathcal{R}_p\omega_a$ with $\mathcal{R}_p$ symmetric, so $\Delta A = -2R - 2B$.

*Step 2.* The functions $f_{aa'} = A_{aa'} - \delta_{aa'}$ have mean zero, so $\lambda_1\int f_{aa'}^2\,d\mu \le \int|\nabla f_{aa'}|^2\,d\mu = \int A_{aa'}\Delta A_{aa'}\,d\mu$. Summing over $a,a'$ and writing $I = \int\operatorname{tr}(A^2)\,d\mu$, and using $\int\operatorname{tr}A\,d\mu = b$:
$$\lambda_1\,(I - b) \le -2\int\operatorname{tr}(AR)\,d\mu - 2\int\operatorname{tr}(AB)\,d\mu. \tag{3.1}$$

*Step 3.* At a point, let $X \in \mathbb{R}^{b\times N_p}$ hold the coordinates of $\omega_a$ and $Y$ those of $\nabla\omega_a$, and let $W$ be the matrix of $\mathcal{R}_p$. Then $A = XX^{\mathsf T}$ has rank at most $N_p$, $B = YY^{\mathsf T}$, $\operatorname{tr}(AB) = \|X^{\mathsf T}Y\|_F^2 \ge 0$, and $KA + R = X(K + W)X^{\mathsf T} \succeq 0$ gives $-\operatorname{tr}(AR) \le K_p\operatorname{tr}(A^2)$. By Cauchy–Schwarz on the at most $N_p$ nonzero eigenvalues of $A$ and then in $L^2(d\mu)$, $I \ge N_p^{-1}\int(\operatorname{tr}A)^2 d\mu \ge b^2/N_p > b$. From (3.1), $\lambda_1 \le 2K_pI/(I-b)$, and $t \mapsto t/(t-b)$ is decreasing on $(b,\infty)$, so $\lambda_1 \le 2K_p(b^2/N_p)/(b^2/N_p - b) = 2K_pb/(b - N_p)$.

*Step 4 (strictness).* Suppose equality holds. Then every inequality above is an equality: $\operatorname{tr}A \equiv b$ and the $N_p$ nonzero eigenvalues of $A$ all equal $b/N_p$, so $P = (N_p/b)A$ is a rank-$N_p$ orthogonal projection at every point; $\operatorname{tr}(A(K_pA+R)) \equiv 0$ with both factors positive semidefinite and $\operatorname{im}(K_pA+R) \subseteq \operatorname{im}A$ gives $R = -K_pA$; and each $f_{aa'}$ attains the Rayleigh quotient $\lambda_1$, so $\Delta A = \lambda_1(A - I)$. Combining with $\Delta A = 2K_pA - 2B$ and $\lambda_1 = 2K_pb/(b-N_p)$ gives $2B = \lambda_1(I - P)$, so $\operatorname{rank}B = b - N_p$ at every point. On the other hand each $\omega_a$ is closed and coclosed, so $\nabla\omega_a$ lies in the kernel $\mathcal{K}$ of the antisymmetrisation map $T^*\otimes\Lambda^p \to \Lambda^{p+1}$ and of the contraction $T^*\otimes\Lambda^p\to\Lambda^{p-1}$. The adjoints of these maps are injective with orthogonal images (their norms satisfy $\|\operatorname{alt}^*\beta\|^2 = (p+1)\|\beta\|^2$ and $\|\operatorname{tr}^*\gamma\|^2 = (n-p+1)\|\gamma\|^2$, and $\langle\operatorname{alt}^*\beta,\operatorname{tr}^*\gamma\rangle = 0$), so $\dim\mathcal{K} = nN_p - \binom{n}{p+1} - \binom{n}{p-1}$ and $\operatorname{rank}B \le \dim\mathcal{K}$. If $b - N_p > \dim\mathcal{K}$ this is a contradiction. For hyperbolic orbifolds, $\mathcal{R}_p = -p(n-p)$ on $\mathbb{H}^n$. $\square$

## 3.3 Identities for several harmonic 1-forms

**Lemma 3.1.** Let $M$ be a closed oriented hyperbolic 3-orbifold, $b \ge 1$, and $\omega_1,\dots,\omega_b$ orthonormal harmonic 1-forms (spin $J = 1$, $t = 0$). Index the eigensections of $M$ by $m = 0,1,2,\dots$ ($m = 0$ the constant function), with spin $J_m$ and parameter $t_m$, and put $x_m = t_m^2$. For each $m$ let $C_m = (\widehat c_{ijm})_{i,j\le b}$, the real $b\times b$ matrix of triple products of [BMP, Definition 3.13] with $i,j$ ranging over the forms. Define, for $J_m$ even, $Q_m = (\operatorname{tr}C_m)^2$ and $S_m = \|C_m - b^{-1}(\operatorname{tr}C_m)I\|_F^2$, and for $J_m$ odd, $A_m = \|C_m\|_F^2$. Then $Q_m, S_m, A_m \ge 0$, $Q_0 = b^2$, $S_0 = 0$, and for every quadruple $n = (n_1,\dots,n_4)$ with $n_i \ge 1$ and $n_1+n_2+n_3+n_4$ even, writing $\Psi_m = \widehat\Psi_m(n;r)$ and $\Psi'_m = \widehat\Psi_m(n_1,n_4,n_3,n_2;1-r)$ for the blocks $\widehat\Psi$ defined in [BMP, Proposition 4.9] with all four external labels equal to $(t,J) = (0,1)$:
$$\text{(C1)}\quad \sum_{J_m\,\mathrm{even}}\Big[Q_m\big(\Psi_m - b^{-1}\Psi'_m\big) - S_m\Psi'_m\Big] + \sum_{J_m\,\mathrm{odd}} A_m\Psi'_m = 0,$$
$$\text{(C2)}\quad \sum_{J_m\,\mathrm{even}}\big(b^{-1}Q_m + S_m\big)\big(\Psi_m - \Psi'_m\big) + \sum_{J_m\,\mathrm{odd}} A_m\big(\Psi_m - \Psi'_m\big) = 0,$$
as identities of polynomials in $r$. Moreover $\Psi_m$ and $\Psi'_m$ depend on $m$ only through $J_m$ and $x_m$; only $J_m \le n_1+n_2$ contribute; and $x_m \ge 0$ for $J_m \ge 1$.

*Proof.* (a) *Theorem 4.12 of [BMP]* holds for all labels $i,j,k,\ell$; with $\sum n_i$ even its sign factor is $+1$:
$$\textstyle\sum_m \widehat c_{ijm}\widehat c_{k\ell m}\,\widehat\Psi^{ijk\ell}_m(n;r) = \sum_m \widehat c_{i\ell m}\widehat c_{kjm}\,\widehat\Psi^{i\ell kj}_m(n_1,n_4,n_3,n_2;1-r).$$
By its definition in [BMP, Proposition 4.9], $\widehat\Psi^{ijk\ell}_m$ is built from $\widehat\alpha_{n_1,n_2,n_5}$, $\widehat\alpha_{n_3,n_4,n_5}$, $p_{n_5}$ and $\mathcal H$, which depend on the labels only through their spectral data. All four external labels have the same data $(t,J) = (0,1)$, so $\widehat\Psi^{ijk\ell}_m = \widehat\Psi_m$ is independent of $i,j,k,\ell$, and the sum over $n_5$ runs over $J_m \le n_5 \le \min(n_1+n_2,n_3+n_4)$, so only $J_m \le n_1+n_2$ contribute.

(b) *Symmetry and reality.* $\widehat c_{ijm} \in \mathbb{R}$, and $\widehat c_{ijm}$ is symmetric in $i,j$ if $1+1+J_m$ is even and antisymmetric otherwise ([BMP, Remarks 3.10 and 3.14]). So $C_m$ is real symmetric for even $J_m$ and real antisymmetric (with zero trace) for odd $J_m$. For the constant function, $\widehat c_{ij0} = \delta_{ij}$ [BMP, Remark 3.17], so $C_0 = I$, $Q_0 = b^2$, $S_0 = 0$.

(c) *Contractions.* Set $j = i$, $\ell = k$ and sum over $i,k$ (C1): the left side becomes $\sum_m(\operatorname{tr}C_m)^2\Psi_m$ and the right side $\sum_m\sum_{i,k}\widehat c_{ikm}\widehat c_{kim}\Psi'_m = \sum_m \varepsilon_m\|C_m\|_F^2\Psi'_m$ with $\varepsilon_m = (-1)^{J_m}$. Set $k = i$, $\ell = j$ and sum over $i,j$ (C2): both sides become $\sum_m\|C_m\|_F^2(\cdot)$ with no sign. For even $J_m$, $\|C_m\|_F^2 = b^{-1}(\operatorname{tr}C_m)^2 + S_m$ (orthogonal splitting into trace and traceless parts); for odd $J_m$, $\operatorname{tr}C_m = 0$ and $\|C_m\|_F^2 = A_m$. Moving everything to one side gives (C1) and (C2). Each of $Q_m, S_m, A_m$ is a sum of squares of real numbers.

(d) *Dependence on $t_m$.* For $J_m \ge 1$, [BMP, §1.2] gives $t_m \in \mathbb{R}$, the two signs of $t_m$ being the two chiralities; so $x_m \ge 0$. In $\widehat\Psi_m$ each term is a product $\widehat\alpha_{n_1,n_2,n_5}\widehat\alpha_{n_3,n_4,n_5}$, and both factors have the same parity in $t_m$: the parity of $\widehat\alpha_{n_1,n_2,n_5}$ is that of $n_1+n_2+n_5$ (plus 1 if $J_m = 1$), as follows from the recursion [BMP, Lemma 3.12] and the initial values in [BMP, Remark 3.18], and $n_1+n_2 \equiv n_3+n_4 \pmod 2$ (the verifier asserts the equality of the two parities); together with $p_{n_5}$ and $\mathcal H$ this makes $\widehat\Psi_m$ a rational function of $x_m = t_m^2$. Hence both chiralities of a given spin contribute through the same function of $x_m$, and the identities above hold with each channel coefficient a nonnegative weight times a function of $(J_m,x_m)$ alone. $\square$

The verifier `cleanroom_verify_b1_and_c1.py` implements exactly this: for each identity tagged `C1` or `C2` it computes the $r^k$ coefficient of $\Psi$ and $\Psi'$ for every spin $J \le 2N$, and adds it to the channel polynomials as in (C1) ($Q$: $\Psi - \Psi'/b$; $S$: $-\Psi'$; $A$: $\Psi'$) or (C2) ($Q$: $(\Psi-\Psi')/b$; $S$ and $A$: $\Psi - \Psi'$). Each block of spin $J$ is multiplied by the polynomial $D_J(x) = \prod_{k=0}^{2N-J-1}(x + (J+k+1)^2)$ (for $J = 0$ by $D_0(x)/(x+1)$), which is positive on the ranges used, so that all channel functions become polynomials in $x$ with the same signs. The author's verifier uses the same formulas.

## 3.4 Proposition C$'$

Take $b \ge 4$ and the identities of Lemma 3.1 at $N = 2$, writing $c^2_{Q,J,m} = Q_m$ and $c^2_{S,J,m} = S_m$. The combination with weights $\big(54(b+1),\, 18(3b-5),\, 36(b+1),\, -45(b-3),\, -70(b-3),\, -15(b-3),\, -30(b-3)\big)$ on the seven identities listed in `verify/verify_analytic_b1_closed_form.py` cancels the identity contribution and the channels $(A,1)$, $(A,3)$, $(S,2)$, $(S,4)$, $(Q,4)$ and leaves
$$\begin{aligned}0 = {}&\sum_{m\ge1}\frac{\lambda_m\big((5b^2+b-48)\lambda_m + 16b^2 + 8b - 144\big)}{4b(\lambda_m+3)}c_{Q,0,m}^2 + \sum_m 6\big((b-3)x_m + b + 5\big)c_{Q,2,m}^2\\ &+ \sum_{m\ge1}4\big((b-3)\lambda_m - 4b\big)c_{S,0,m}^2,\end{aligned} \tag{3.2}$$
where the first and last sums run over scalar eigenfunctions ($\lambda_m = x_m + 1$) and the middle sum over spin-2 eigensections ($x_m \ge 0$). We only need $\sum_{m\ge1}S_m > 0$, i.e. some nonconstant scalar eigenfunction $\varphi_m$ has $S_m \ne 0$. By [BMP, Definition 3.13], for scalar $\varphi_m$ the entries of $C_m$ are a fixed nonzero multiple (the invariant trilinear form $T_{1,1,0}$ of [BMP, Definition 2.1]) of $\int\langle\omega_i,\omega_j\rangle\varphi_m\,d\mu$, so $S_m$ is a positive multiple of the squared $L^2$-coefficient of the traceless matrix function $A(x) - b^{-1}\operatorname{tr}A(x)\,I$ (notation of §3.2) on $\varphi_m$. This function has mean zero (since $\int A\,d\mu = I$) and is not identically zero, because $A(x)$ has rank at most 3 < $b$ and $\operatorname{tr}A \not\equiv 0$. So it has a nonzero coefficient on some $\varphi_m$ with $m \ge 1$. The first two sums have nonnegative coefficients for $b \ge 4$, so if every $\lambda_m \ge \lambda_1 > 4b/(b-3)$ the right side of (3.2) would be positive. Hence $\lambda_1 \le 4b/(b-3)$. The identity (3.2) is checked as a polynomial identity in $\mathbb{Q}[b,x]$ by the verifier. $\square$


## 3.5 Theorem D

Apply Lemma 3.1 with cutoff $N = 4$ ($1 \le n_i \le 4$; 33 identities in each certificate). A certificate is a rational vector $y$ of weights on identities of type (C1) or (C2) and powers $r^k$. Summing $y$ against the identities gives
$$0 = \sum_{J_m\ \mathrm{even}}\big[Q_m\,F_{Q,J_m}(x_m) + S_m\,F_{S,J_m}(x_m)\big] + \sum_{J_m\ \mathrm{odd}} A_m\,F_{A,J_m}(x_m),$$
where $F_{\cdot,J}$ are rational functions of $x$. Multiplying the spin-$J$ functions by $D_J(x) > 0$ turns them into polynomials, $P_{\cdot,J}=D_J\,F_{\cdot,J}$; this does not preserve the equation, but it preserves the sign of each term, so each term of the right-hand side has the sign of the corresponding polynomial $P$ evaluated at $x_m$, and positivity of the polynomials on the stated ranges (below) is all that is used. The $m = 0$ term is $b^2P_{Q,0}(-1)$. Suppose $\lambda_1 \ge \Lambda_b$, so every nonconstant scalar eigenfunction has $x_m = \lambda_m - 1 \ge x_{\rm gap} := \Lambda_b - 1$. The verifiers check: $P_{Q,0}(-1) > 0$; $P_{Q,0}, P_{S,0} > 0$ on $[x_{\rm gap},\infty)$; $P_{Q,J}, P_{S,J} > 0$ on $[0,\infty)$ for $J = 2,4,6$; $P_{A,J} > 0$ on $[0,\infty)$ for $J = 1,3,5,7$ (this includes $x = 0$, the harmonic forms themselves); and $P_{Q,8} \equiv P_{S,8} \equiv 0$. Spins $J \ge 9$ do not occur. Then the right side is at least $b^2P_{Q,0}(-1) > 0$, a contradiction. A certificate for $b$ applies to every $M$ with $b_1(M) \ge b$, since any $b$ orthonormal harmonic forms may be used. The coefficients $\widehat\alpha$ are recomputed from the recursion of [BMP, §3] in rational arithmetic. $\square$

## 3.6 Proposition E

All statements are finite computations with the 48 elements of $O_h$ acting on $Q(X)_{\mathbb{R}}$ (holomorphic quadratic differentials, identified with $T_X\mathcal{T}_2$) and on the 3-dimensional irreducible representations, performed in exact arithmetic over $\mathbb{Q}(i,\sqrt2)$: characters, multiplicities, the dimensions of the equivariant Hom spaces, equivariance of the displayed matrix forms over all 48 elements, the characteristic polynomial of the first-order matrix, and the trace of the second-order form. The bound $\lambda_{\min} \le -|c_1|\|v\|/\sqrt3$ holds for any traceless real symmetric $3\times3$ matrix with $\operatorname{tr}(M^2) = 2c_1^2\|v\|^2$. $\square$

# 4. Verification

The archive contains the certificates (`data/`), the verifiers (`verify/`) and the logs of a run from a fresh unzip of the archive (`logs/`).

```
python3 verify/verify_all_theorems.py          #  23-60 s
python3 verify/cleanroom_verify_stf.py         # 115-135 s
python3 verify/cleanroom_verify_b1_and_c1.py   #   5-20 s
python3 verify/rep_theory_bolza.py             #  1-2 s  (needs SymPy)
python3 verify/cleanroom_verify_bolza_oh.py    #   2-3 s  (needs SymPy)
```

1. `verify_all_theorems.py`: Theorems A and B (7 and 6 patches), identity (3.2), Theorem D (8 certificates), with 23 mutation tests.
2. `cleanroom_verify_stf.py` (written independently): Theorems A and B with $\pi$ from Størmer's formula, $e^{-\omega}$ from a separate series, $N_j$ and $T_j$ by direct differentiation, and separate Sturm code; 6 mutation tests per theorem.
3. `cleanroom_verify_b1_and_c1.py` (written independently): Proposition C$'$ and Theorem D (47 mutation tests), and the linear-algebra inputs of Theorem C ($\mathcal{R}_p = -p(n-p)$ on $\mathbb{H}^n$ and $\dim\mathcal{K}$ for $2 \le n \le 5$).
4. `rep_theory_bolza.py` and `cleanroom_verify_bolza_oh.py`: Proposition E, twice, in exact arithmetic over $\mathbb{Q}(i,\sqrt2)$.

Runtimes are from one run on an Apple M5 Max (one thread, Python 3.12.13, SymPy 1.14.0); they depend on the machine and its load (an independent replay took up to about 2.5 times as long on the first script and about 1.2 times on the second). The first three scripts use only the Python standard library (`fractions`, integer arithmetic); the last two need SymPy. Both STF verifiers also assert that the certificate's $V_{\min}$ and $\lambda_*$ equal the constants stated in Theorems A and B. Every printed "PASS" or "VERIFIED" line follows an `assert` that can fail, and each mutation test checks that a tampered certificate (tightened $\lambda_*$, a gap in the volume cover, a flipped weight sign, shifted $x_{\rm gap}$, negated weights) is rejected. Expected last lines: `ALL 11 EXACT-RATIONAL CHECKS + MUTATION TESTS PASSED`, `ALL CLEAN-ROOM STF CHECKS PASSED`, `ALL CLEAN-ROOM C1/C2/D CHECKS PASSED`.

*What the code does not check:* [BMP, Propositions 7.1–7.2] and [BMP, Theorem 4.12] (cited, not re-proved); the minimum-volume theorems and the decimal values of the minimal volumes; the hand proof of Theorem C (the code checks only its two linear-algebra inputs); the reduction of $\alpha_0(V)$ to a Möbius function of $u$ is implemented in the code and argued in §3.1, not derived by the code. *History:* an earlier version of the author's Theorem D verifier used the wrong parity for the power of $t_m$ in $\widehat{\alpha}$ at odd $J \ge 3$ (an extra factor $x/2$); it was found by the independent verifier and corrected, and both verifiers now agree. The certificates were produced by floating-point SDP and then rationalised; the producer scripts are not part of the proof and are not included.

# 5. Numerical observations at the Bolza surface (not proofs)

The scripts in `numerics/` (NumPy/SciPy, floating point) compute Laplace eigenvalues on deformations of the Bolza surface by two independent method-of-particular-solutions codes, one on a two-domain octagon decomposition and one following the cylinder method of Strohmaier and Uski [SU]. They agree to between $2\times10^{-15}$ and $6\times10^{-14}$ on the undeformed and several deformed surfaces. **Computational observation (not a proof):** $\lambda_1 \approx 3.83888725884220$ (the value $3.8388872588421995\ldots$ of [SU, §5] with their stated rigorous error bound $10^{-6}$), the $\lambda_1$-eigenspace transforms as $T_{1u}$, and in the Ahlfors–Bers normalisation $c_1 \approx 2.00080259589533$, $\alpha \approx 0.6133507785$, $\beta \approx -2.4645481679$, so $\alpha + \beta/3 \approx -0.2081652775$. Along a two-parameter symmetric slice, $\lambda_1$ decreased monotonically along the triple-degeneracy ridge out to the largest step tried ($\lambda_1 \approx 3.796943$). These numbers come from floating-point linear algebra without error control and were not rerun for this archive.

# 6. Scope and limits

- **Cited inputs not re-proved:** [BMP, Propositions 7.1–7.2, Theorem 4.12, Definition 3.13, Remarks 3.10–3.18]; the minimal-volume theorem [Mil09, Theorem 1.3] (read in the arXiv v3 source) with the Weeks volume $0.94270736\ldots$ as quoted in [BMP] (not recomputed); the orbifold minimal volume from [GM09, MM12] as cited in [BMP] (not read).
- **Theorem C** is proved on paper only and has not been formalised. The argument is elementary and our search for earlier statements was partial (the OpenAlex list of works citing [BMP] could not be retrieved); a specialist may know it. The surface bounds [YY, ESI, Ros, KV] are cited as described in [KMP] and were not read.
- **Theorem D** is certified only for $b \in \{2,\dots,8,10\}$ at cutoff $N = 4$; for $b_1 = 9$ and $b_1 \ge 11$ we rely on Theorem C. For $b_1 \ge 1$ our computations did not improve [BMP, Theorem 1.1].
- **Proposition E** is exact representation theory only. §5 is numerical evidence and is not a proof of local maximality.
- Nothing here bears on the global maximum of $\lambda_1$ for genus-2 surfaces.
- All code was written for this project (Python standard library and SymPy; NumPy/SciPy in `numerics/`); MIT licence.

# 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- [BMP] J. Bonifacio, D. Mazáč, S. Pal, *Spectral bounds on hyperbolic 3-manifolds: associativity and the trace formula*, Commun. Math. Phys. 406 (2025), 51; arXiv:2308.11174v1; doi:10.1007/s00220-024-05222-0.
- [Bon21] J. Bonifacio, *Bootstrap bounds on closed hyperbolic manifolds*, JHEP 02 (2022) 025; arXiv:2107.09674; doi:10.1007/JHEP02(2022)025.
- [Bon22] J. Bonifacio, *Bootstrapping closed hyperbolic surfaces*, JHEP 03 (2022) 093; arXiv:2111.13215; doi:10.1007/JHEP03(2022)093.
- [ESI] A. El Soufi, S. Ilias, *Le volume conforme et ses applications d'après Li et Yau*, Séminaire de Théorie Spectrale et Géométrie (1983–1984), VII.1–VII.15 (as cited in [KMP]; not read).
- [GM09] F. W. Gehring, G. J. Martin, *Minimal co-volume hyperbolic lattices, I: The spherical points of a Kleinian group*, Ann. of Math. 170 (2009), 123–161; doi:10.4007/annals.2009.170.123.
- [GMM09] D. Gabai, R. Meyerhoff, P. Milley, *Minimum volume cusped hyperbolic three-manifolds*, J. Amer. Math. Soc. 22 (2009), 1157–1215; arXiv:0705.4325; doi:10.1090/S0894-0347-09-00639-0.
- [KMP] P. Kravchuk, D. Mazáč, S. Pal, *Automorphic spectra and the conformal bootstrap*, Commun. Amer. Math. Soc. 4 (2024); arXiv:2111.12716v3; doi:10.1090/cams/26.
- [Mil09] P. Milley, *Minimum volume hyperbolic 3-manifolds*, J. Topol. 2 (2009), 181–192; arXiv:0809.0346; doi:10.1112/jtopol/jtp006.
- [MM12] T. H. Marshall, G. J. Martin, *Minimal co-volume hyperbolic lattices, II: Simple torsion in a Kleinian group*, Ann. of Math. 176 (2012), 261–301; doi:10.4007/annals.2012.176.1.4.
- [Pul26] A. R. Pullagurla, *The Bolza surface is a strict local maximum of the first Laplace eigenvalue on genus-2 Teichmüller space (computer-assisted)*, preprint, Zenodo, 2026; doi:10.5281/zenodo.24829799.
- [KV] M. Karpukhin, D. Vinokurov, *The first eigenvalue of the Laplacian on orientable surfaces*, Math. Z. 301 (2022), 2733–2746; arXiv:2106.00627 (as cited in [KMP]; not read).
- [Ros] A. Ros, *On the first eigenvalue of the Laplacian on compact surfaces of genus three*, J. Math. Soc. Japan 74 (2022), 813–828; arXiv:2010.14857 (as cited in [KMP]; not read).
- [SU] A. Strohmaier, V. Uski, *An algorithm for the computation of eigenvalues, spectral zeta functions and zeta-determinants on hyperbolic surfaces*, Commun. Math. Phys. 317 (2013), 827–869; arXiv:1110.2150v4; doi:10.1007/s00220-012-1557-1.
- [YY] P. C. Yang, S.-T. Yau, *Eigenvalues of the Laplacian of compact Riemann surfaces and minimal submanifolds*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 7 (1980), 55–63 (as cited in [KMP]; not read).
