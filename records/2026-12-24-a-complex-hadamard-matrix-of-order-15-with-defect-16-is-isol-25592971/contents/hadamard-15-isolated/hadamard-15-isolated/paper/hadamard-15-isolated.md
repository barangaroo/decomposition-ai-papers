**Abstract.** A complex Hadamard matrix is isolated if every complex Hadamard matrix close enough to it is equivalent to it. Defect zero implies isolation, and Hall and Nicoară recently gave an isolated matrix of order 13 with defect 1. We prove that the complex Hadamard matrix of order 15
$$H=I+wK-T,\qquad w=\tfrac{5+\sqrt{-11}}{6},$$
where $K$ and $T$ are the adjacency matrices of the Kneser graph $KG(6,2)$ and the triangular graph $T(6)$, is isolated, and so is its complex conjugate. This matrix was found by Szöllősi and, in the Bose–Mesner algebra of the line graph of the Petersen graph, by Chan; its defect is 16, Ikuta and Munemasa observed that it fails the span condition, and the online catalogue of complex Hadamard matrices lists it among the matrices whose isolation is undecided. The proof has two parts. The first is the second-order restriction of Nicoară on directions of convergence, used for all directions at once: if $H$ were not isolated, the cubic obstruction $\mathcal O_H$ of Hall and Nicoară, restricted to the 16-dimensional space of first-order deformations, would have a nonzero real critical point. The second is an exact certificate that it has none: an identity of degree 8, symmetric under the action of the symmetric group $S_6$, that writes $720\,(x^{\mathsf T}G_0x)^4$ plus a sum of squares as a combination of the 16 gradient equations. The certificate (692 multipliers, 11 Gram blocks of total size 413, and 720 sample points that determine every $S_6$-invariant form of degree 8) is checked in exact integer and rational arithmetic; the data at the sample points are computed by two independent programs, and the identity is also confirmed at points outside the sample set.

# Introduction {#sec-intro}

A complex Hadamard matrix of order $n$ is a matrix $H\in M_n(\mathbb C)$ with $|H_{ij}|=1$ and $HH^*=nI$. Two such matrices are equivalent if one is obtained from the other by permuting rows and columns and multiplying rows and columns by complex numbers of modulus one. $H$ is isolated if some neighbourhood of $H$ contains no complex Hadamard matrix inequivalent to $H$. The defect $d(H)$ of Tadej and Życzkowski [TZ06; TZ08] is the dimension of the space of first-order deformations modulo the trivial ones (Section \ref{sec-second}); $d(H)=0$ implies isolation. Whether the converse holds was open until Hall and Nicoară [HN26, Theorem 1.1] exhibited an isolated matrix in $BH(13,6)$ with $d(H)=1$; an earlier record of the author [Pul26, Theorem 1] lists isolated Butson matrices of orders 12, 14 and 16 with defects up to 7. For $d(H)\ge 2$ the scalar condition $\mathcal O_H(R)\ne0$ used in [HN26] can never hold on all nonzero $R$, since a real cubic form in two or more variables has a nonzero zero; one uses instead the gradient of $\mathcal O_H$ [Pul26, Theorem 2].

Index the rows and columns of a $15\times15$ matrix by the 2-element subsets $e,f$ of $\{1,\dots,6\}$, and put
$$H_{ef}=\begin{cases}1,& e=f,\\ -1,& |e\cap f|=1,\\ w=\tfrac{5+\sqrt{-11}}{6},& e\cap f=\emptyset.\end{cases}$$
Figure 1 shows the pattern. Since $|w|^2=(25+11)/36=1$, all entries have modulus one, and $HH^*=15I$ (Computational result 5). Szöllősi constructed a complex Hadamard matrix $V_{15}$ of order 15 with entries $\pm1,\pm b$, $b=(-5+\sqrt{-11})/6$ [Sz10, (18)]. Chan lists four solutions in the Bose–Mesner algebra of the line graph of the Petersen graph and states that the second of them, with coefficients $((5\pm\sqrt{-11})/6,\,-1,\,(5\pm\sqrt{-11})/6)$, is equivalent to $V_{15}$ [Cha, proof of Theorem 3.4, item 3]. Ikuta and Munemasa rederived these matrices as their case (40) and verified that they do not satisfy the span condition [IM15, pp. 16–17]. The catalogue of complex Hadamard matrices of Bruzda, Tadej and Życzkowski lists the two matrices as $A_{15C}$ and $A_{15D}$ (its script `CHM/A15X.m` builds the eight matrices $A_{15\Sigma}$ as cases $k=1,\dots,8$, and the catalogue's per-letter defects, $A_{15A},A_{15B}$: 0, $A_{15C},A_{15D}$: 16, $A_{15E},A_{15F}$: 10, $A_{15G},A_{15H}$: 0, agree with that order; case $k=3$ has the sign $+$ of $\sqrt{-11}$, so we read $H$ as $A_{15C}$ and $\overline H$ as $A_{15D}$; the letters are not printed next to the coefficients), lists their defect as 16, and states for them that "one cannot answer the question about isolation" [BTZ]. Proposition 9 identifies $H$ and $\overline H$ with Chan's matrices.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\input{figures/matrix.tex}
\captionof{figure}{The $15\times15$ matrix $H=I+wK-T$, drawn from its definition by \texttt{paper/figures/make\_figures.py}. Rows and columns are the 2-subsets of $\{1,\dots,6\}$ in lexicographic order; the label $12$ stands for $\{1,2\}$. Black cells are the diagonal entries $1$, white cells the entries $-1$ (pairs meeting in one point), hatched cells the entries $w=(5+\sqrt{-11})/6$ (disjoint pairs). The symmetric group $S_6$ permutes rows and columns and fixes $H$ (Section~\ref{sec-cert}).}
\end{minipage}\par\medskip
```

**Theorem 1.** The complex Hadamard matrix $H=I+wK-T$ of order 15, $w=(5+\sqrt{-11})/6$, is isolated up to equivalence, and so is its complex conjugate $\overline H$. Both have defect 16.

The proof (Section \ref{sec-cert}) is computer-assisted. Section \ref{sec-second} reduces isolation to the absence of nonzero real critical points of the cubic $\mathcal O_H$ on the 16-dimensional deformation space $V$ (Proposition 4), following Nicoară's second-order restriction as presented by Hall and Nicoară [HN26, Lemma 3.1]; we include the proof because $H$ is not dephased and we use a different normalization of the deformations. Section \ref{sec-cert} gives the certificate. Table 1 places the result among known results.

: Isolation results for complex Hadamard matrices with positive defect, and the known facts about the matrices of order 15 in the Bose–Mesner algebra of the Petersen line graph. "Preprint" means not refereed as far as we know on 24 December 2026.

| Source | Matrices | Order | Defect | Statement |
|:---|:---|:---|:---|:---|
| [TZ06; TZ08] | any | any | 0 | defect 0 implies isolated |
| [HN26, Thm 1.1] (preprint) | one matrix in $BH(13,6)$ | 13 | 1 | isolated |
| [Pul26, Thm 1] (preprint) | Butson matrices | 12, 14, 16 | 1, 2, 4, 7 | isolated |
| [IM15, p. 17]; [BTZ] | cases (39) and Thm 2 (vi) of [IM15] | 15 | 0 | isolated (span condition) |
| [IM15, p. 17]; [BTZ] | case (41) of [IM15] | 15 | 10 | span condition fails; isolation not decided |
| [IM15, p. 17]; [BTZ] | case (40) of [IM15], i.e. $H$ and $\overline H$ | 15 | 16 | span condition fails; isolation not decided |
| this paper | $H$ and $\overline H$ | 15 | 16 | isolated (Theorem 1) |

The defects 0 and 10 in rows 4 and 5 are the catalogue values [BTZ]; for case (39) and case (41) our stress test recomputes them exactly (Section \ref{sec-verify}). Burdette and Nicoară note that their Theorem 1.2 implies that when no real Hadamard matrix of order $n$ exists, as for $n=15$, there are only finitely many normalized complex Hadamard matrices of order $n$ with exactly three distinct entries [BN26, Theorem 1.2 and the remark after it, §3, p. 16]. Since $H$ has the three entries $1,-1,w$, no continuous family of three-entry matrices passes through $H$; this does not decide isolation among all complex Hadamard matrices, which is what Theorem 1 states.

# The second-order condition {#sec-second}

Fix a complex Hadamard matrix $H$ of order $n$, let $\tau=\frac1n\mathrm{Tr}$, and for a real $n\times n$ matrix $R$ put
$$h_R=\tfrac1n(R\circ H)H^*,$$
where $\circ$ is the entrywise product, so that $h_RH=R\circ H$. Let $\mathcal K=\{R\in M_n(\mathbb R): h_R=h_R^*\}$; this is the real solution space of the equations obtained by linearizing $HH^*=nI$ in the phases of the entries, $H\circ e^{iR}$. It contains the $(2n-1)$-dimensional space $\mathcal G=\{(a_i+b_j)_{ij}\}$ of row and column phases. Let $\mathcal S=\{R: R\mathbf 1=0,\ R^{\mathsf T}\mathbf 1=0\}$ and $V=\mathcal K\cap\mathcal S$. The cubic obstruction of Hall and Nicoară [HN26, (3.4)] is
$$\mathcal O_H(R)=\tau(h_R^3)-\frac1{n^2}\sum_{i,j}R_{ij}^3 .$$

**Lemma 2.** $M_n(\mathbb R)=\mathcal G\oplus\mathcal S$ and $\mathcal K=\mathcal G\oplus V$. Hence $\dim V=\dim\mathcal K-(2n-1)$, which is the dephased defect $d(H)$ of [TZ08] (the dimension of the space $T_H$ of [HN26, (2.2)]).

*Proof.* If $a_i+b_j\in\mathcal S$, the row sums give $na_i+\sum_jb_j=0$, so all $a_i$ are equal to some $a$, and the column sums give $b_j=-a$; hence the matrix is $0$. The $2n$ conditions defining $\mathcal S$ satisfy one linear relation (the sum of all row sums equals the sum of all column sums) and are otherwise independent, so $\dim\mathcal S=n^2-2n+1$ and $\dim\mathcal G+\dim\mathcal S=n^2$. Since $\mathcal G\subset\mathcal K$, every $R\in\mathcal K$ splits as $G+S$ with $G\in\mathcal G$ and $S=R-G\in\mathcal K\cap\mathcal S$. Hall and Nicoară show, for dephased $H$, that the undephased kernel is the direct sum of $\mathcal G$ and $T_H$ [HN26, §2]. For a matrix $H'=D_1HD_2$ with diagonal unitary $D_1,D_2$ one has $h'_R=\frac1n(R\circ H')H'^*=D_1h_RD_1^*$, so $h'_R$ is Hermitian exactly when $h_R$ is; hence $\mathcal K$, $\mathcal G$, $\mathcal S$ and $V$ are the same for $H$ and for its dephased form, and $\dim V=\dim\mathcal K-(2n-1)=d(H)$ also for $H$ that is not dephased. $\square$

**Lemma 3 (Nicoară).** Let $P,Q\subset M_n(\mathbb C)$ be unital $*$-subalgebras with $\tau(pq)=\tau(p)\tau(q)$ for $p\in P$, $q\in Q$. Let $U_m\ne I$ be unitaries with $U_m\to I$, $\tau(pU_mqU_m^*)=\tau(p)\tau(q)$ for $p\in P$, $q\in Q$, and $(U_m-I)/(it_m)\to h$, where $t_m=\|U_m-I\|_2$ and $\|x\|_2=\tau(x^*x)^{1/2}$. Then $h=h^*$, $\|h\|_2=1$, and for every relation $\sum_{i=1}^r[p_i,q_i]=0$ with $p_i\in P$, $q_i\in Q$ self-adjoint,
$$\sum_i\tau(p_iq_ih^2)=\sum_i\tau(p_ihq_ih).$$

This is [HN26, Lemma 3.1], where it is described as the scalar-corner case of [Nic11, Corollary 3.3(ii)]; we repeat their proof. *Proof.* Put $V_m=U_m-I$. Unitarity gives $V_m+V_m^*=-V_m^*V_m$; dividing by $t_m$ gives $h=h^*$, and $\|h\|_2=1$ by the choice of $t_m$. Let $A=\sum_ip_iq_i$; the relation gives $A=\sum_iq_ip_i=A^*$. By the two product conditions and the trace property,
$$0=\sum_i\tau(p_iU_mq_iU_m^*-p_iq_i)=\tau\bigl(A(V_m+V_m^*)\bigr)+\sum_i\tau(p_iV_mq_iV_m^*)=-\tau(AV_m^*V_m)+\sum_i\tau(p_iV_mq_iV_m^*).$$
Dividing by $t_m^2$ and letting $m\to\infty$, with $V_m/t_m\to ih$, gives $0=-\tau(Ah^2)+\sum_i\tau(p_ihq_ih)$. $\square$

**Proposition 4 (gradient criterion).** If there is no $0\ne R\in V$ with
$$D_S\mathcal O_H(R)=3\Bigl(\tau(h_R^2h_S)-\frac1{n^2}\sum_{i,j}R_{ij}^2S_{ij}\Bigr)=0\quad\text{for all }S\in V,$$
then $H$ is isolated up to equivalence.

For dephased $H$, with $T_H$ in place of $V$, this is [Pul26, Theorem 2]; for $d(H)=1$ it reduces to the criterion of Hall and Nicoară [HN26, Corollary 3.3]. The formula for $D_S\mathcal O_H(R)$ holds because $R\mapsto h_R$ is linear and $h_R,h_S$ are Hermitian for $R,S\in V$.

*Proof.* Suppose $H$ is not isolated: there are complex Hadamard matrices $H_m\to H$, none equivalent to $H$. Write $(H_m)_{ij}=H_{ij}e^{i\Theta^{(m)}_{ij}}$ with real $\Theta^{(m)}\to0$, and split $\Theta^{(m)}=G^{(m)}+R^{(m)}$ with $G^{(m)}=(a^{(m)}_i+b^{(m)}_j)\in\mathcal G$ and $R^{(m)}\in\mathcal S$ (Lemma 2). Multiplying row $i$ by $e^{-ia_i^{(m)}}$ and column $j$ by $e^{-ib_j^{(m)}}$ replaces $H_m$ by the equivalent matrix $H'_m=H\circ e^{iR^{(m)}}$; as the splitting is continuous, $R^{(m)}\to0$ and $H'_m\to H$, and $R^{(m)}\ne0$ since $H'_m$ is not equivalent to $H$. Put $u=H/\sqrt n$, $U_m=\frac1nH'_mH^*$, $t_m=\|U_m-I\|_2>0$. Then $U_m$ is unitary, $U_m\to I$, and $(U_m-I)H=H'_m-H$. Passing to a subsequence, $(U_m-I)/(it_m)\to h$ for some $h$. Entrywise,
$$\frac{e^{i\Theta_m}-1}{it_m}\to z_{ij}:=(hH)_{ij}\overline{H_{ij}},\qquad \Theta_m=R^{(m)}_{ij}.$$
Since $(e^{i\theta}-1)/i=\theta+O(\theta^2)$ and $\Theta_m\to0$, the quotients $\Theta_m/t_m$ are bounded and $\Theta_m/t_m\to z_{ij}$; so $R:=\lim R^{(m)}/t_m$ exists, is real, lies in the closed subspace $\mathcal S$, and satisfies $hH=R\circ H$, that is $h=h_R$.

Let $P$ be the diagonal matrices and $Q=uPu^*$. The matrix $U_mu=H'_m/\sqrt n$ is unitary with entries of modulus $n^{-1/2}$, so $\tau(e_{ii}U_mqU_m^*)=\tau(e_{ii})\tau(q)$ for $q\in Q$, and Lemma 3 applies. It gives $h_R=h_R^*$, so $R\in\mathcal K\cap\mathcal S=V$, and $\|h_R\|_2=1$, so $R\ne0$. For $S\in V$ put $p_i=e_{ii}$ and $q_i=u\,\mathrm{diag}(S_{i1},\dots,S_{in})\,u^*$. A direct computation gives $\sum_ip_iq_i=h_S$, hence $\sum_iq_ip_i=h_S^*$ and $\sum_i[p_i,q_i]=h_S-h_S^*=0$. Lemma 3 gives $\tau(h_Sh_R^2)=\sum_i\tau(p_ih_Rq_ih_R)$. Since $h_Ru=R\circ u$ and $|u_{ij}|^2=1/n$,
$$\mathrm{Tr}(p_ih_Rq_ih_R)=\bigl((h_Ru)\,\mathrm{diag}(S_{i\cdot})\,(h_Ru)^*\bigr)_{ii}=\frac1n\sum_jR_{ij}^2S_{ij},$$
so $\tau(h_R^2h_S)=\frac1{n^2}\sum_{i,j}R_{ij}^2S_{ij}$ for every $S\in V$, that is $D_S\mathcal O_H(R)=0$ for all $S\in V$, with $R\ne0$. $\square$

# The certificate and the proof of Theorem 1 {#sec-cert}

From now on $n=15$ and $H=I+wK-T$. The group $S_6$ acts on the 2-subsets of $\{1,\dots,6\}$, hence on $15\times15$ matrices by $(\sigma\cdot R)_{\sigma e,\sigma f}=R_{ef}$, and $\sigma\cdot H=H$ because $|\sigma e\cap\sigma f|=|e\cap f|$. Consequently $h_{\sigma\cdot R}$ is $h_R$ with rows and columns permuted, $\sigma\cdot$ preserves $\mathcal K$, $\mathcal S$ and $V$, and $\mathcal O_H(\sigma\cdot R)=\mathcal O_H(R)$.

**Computational result 5 (the deformation space).** In exact arithmetic over $\mathbb Q(\sqrt{-11})$: $|H_{ef}|=1$ and $HH^*=15I$; $\dim\mathcal K=45$ and $\dim V=16$, so $d(H)=16$. The archive stores 16 integer matrices $R_0,\dots,R_{15}$ with entries in $\{-1,0,1\}$ that form a basis of $V$. In this basis, write $x\in\mathbb R^{16}$ for $\sum_ax_aR_a$. Then: (a) for each of the 720 elements $\sigma\in S_6$ the action is an integer matrix $\rho(\sigma)$, and $\rho(\sigma)\rho(\tau)=\rho(\sigma\tau)$; (b) the Gram matrix $G_0=(\sum_{ef}(R_a)_{ef}(R_b)_{ef})_{ab}$ is positive definite and $\rho(\sigma)^{\mathsf T}G_0\rho(\sigma)=G_0$; (c) $\mathcal O_H(x)=\kappa^{-1}\sum_{a,b,c}T_{abc}x_ax_bx_c$ with $\kappa=675$ and $T$ a symmetric integer tensor with entries of absolute value at most 102; (d) $\mathcal O_H(\rho(\sigma)x)=\mathcal O_H(x)$ for all $\sigma$.

The critical points of $\mathcal O_H$ on $V$ in the sense of Proposition 4 are the common zeros of the 16 quadratic forms
$$g_a(x)=\sum_{b,c}T_{abc}x_bx_c=\frac\kappa3\,\frac{\partial\mathcal O_H}{\partial x_a}(x),\qquad a=0,\dots,15.$$

Let $m_4(x)$ be the vector of the 3876 monomials $x_ix_jx_kx_l$, $i\le j\le k\le l$. The certificate consists of: 692 integer vectors $w_r\in\{-1,0,1\}^{16}$; an integer matrix $U$ of size $413\times3876$, whose rows define quartic forms $F=Um_4(x)$, split into 11 consecutive groups of sizes $9,30,55,48,26,89,48,30,47,26,5$; for each group $\lambda$ a symmetric matrix $B_\lambda$ whose entries are stored rationals with denominator $10^4$, except 28 entries marked free; and 720 sample points $p_1,\dots,p_{720}\in\{-1,0,1\}^{16}$. For $c\in\mathbb Q^{692}$ and the matrices $B_\lambda$ put
$$P(x)=\sum_{r=1}^{692}c_r\sum_{\sigma\in S_6}g_0(\rho(\sigma)x)\,\bigl(w_r^{\mathsf T}\rho(\sigma)x\bigr)^6-720\,(x^{\mathsf T}G_0x)^4-\frac1{D_f^2}\sum_{\lambda=1}^{11}\sum_{\sigma\in S_6}F_\lambda(\rho(\sigma)x)^{\mathsf T}B_\lambda F_\lambda(\rho(\sigma)x),$$
with $D_f=10^5$ and $F_\lambda$ the quartics of group $\lambda$. By Computational result 5, every term of $P$ is an $S_6$-invariant form of degree 8 on $\mathbb R^{16}$.

**Computational result 6 (the identity at the sample points).** The 720 linear equations $P(p_s)=0$ in the 692 unknowns $c_r$ and the 28 free entries form a nonsingular integer system (its determinant has 16877 decimal digits). Its exact rational solution, inserted into the $B_\lambda$, makes all 11 matrices $B_\lambda$ positive definite: exact $LDL^{\mathsf T}$ gives 413 positive pivots.

**Computational result 7 (the sample points).** The space of $S_6$-invariant forms of degree 8 on $\mathbb R^{16}$ (with the action $\rho$) has dimension 720. For 720 integer vectors $v_j$ (seeded pseudorandom, entries in $[-3,3]$), the forms $h_j(x)=\sum_{\sigma}(v_j^{\mathsf T}\rho(\sigma)x)^8$ give a $720\times720$ integer matrix $(h_j(p_s))$ of rank 720 modulo the prime 2147483629.

**Lemma 8.** Let a finite group act linearly on $\mathbb Q^{16}$, let $D$ be the dimension of the invariant forms of degree 8, and let $p_1,\dots,p_D\in\mathbb Q^{16}$ and invariant forms $h_1,\dots,h_D$ be such that the matrix $(h_j(p_s))$ is nonsingular. Then an invariant form of degree 8 that vanishes at $p_1,\dots,p_D$ is zero.

*Proof.* The evaluation map $f\mapsto(f(p_s))_s$ from the $D$-dimensional space of invariant forms to $\mathbb Q^D$ has the images of $h_1,\dots,h_D$ as a basis of the target, so it is onto, hence injective. Rank $720$ modulo a prime implies a nonzero integer determinant. $\square$

*Proof of Theorem 1.* By Computational results 6 and 7 and Lemma 8 (the coefficients are rational and the invariant forms of degree 8 over $\mathbb R$ are spanned by those over $\mathbb Q$), the completed certificate satisfies $P(x)=0$ identically. Let $x\in\mathbb R^{16}$ be a common zero of $g_0,\dots,g_{15}$. By Computational result 5(d), $\nabla\mathcal O_H(\rho(\sigma)x)=\rho(\sigma)^{-\mathsf T}\nabla\mathcal O_H(x)=0$, so $g_0(\rho(\sigma)x)=0$ for every $\sigma$, and $P(x)=0$ becomes
$$720\,(x^{\mathsf T}G_0x)^4+\frac1{D_f^2}\sum_{\lambda,\sigma}F_\lambda(\rho(\sigma)x)^{\mathsf T}B_\lambda F_\lambda(\rho(\sigma)x)=0 .$$
Both terms are nonnegative because $B_\lambda$ is positive definite; hence $x^{\mathsf T}G_0x=0$ and $x=0$ since $G_0$ is positive definite. So $\mathcal O_H$ has no nonzero critical point on $V$ in the sense of Proposition 4, and $H$ is isolated. If $\overline H_m\to\overline H$ with $\overline H_m$ inequivalent to $\overline H$, then $H_m\to H$ with $H_m$ inequivalent to $H$, because complex conjugation commutes with permutations and maps unimodular scalings to unimodular scalings; so $\overline H$ is isolated too. Complex conjugation maps $\mathcal K$ for $H$ onto $\mathcal K$ for $\overline H$ (as $h_R$ becomes $\overline{h_R}$), so $d(\overline H)=d(H)=16$. $\square$

Figure 2 shows how the statements fit together.

```{=latex}
\par\medskip\noindent\begin{minipage}{\linewidth}\centering
\begin{tikzpicture}[x=1cm,y=1cm,every node/.style={font=\footnotesize},
  box/.style={draw,rounded corners=2pt,align=center,inner sep=2.5pt,minimum height=7mm},
  cmp/.style={draw,double,rounded corners=2pt,align=center,inner sep=2.5pt,minimum height=7mm},
  inp/.style={draw,dashed,align=center,inner sep=2.5pt,minimum height=7mm},
  arr/.style={-latex,thick}]
\node[inp] (N) at (-5.0,2.6) {Nicoară's restriction\\{[}HN26, Lemma 3.1{]}};
\node[box] (L2) at (-1.5,2.6) {Lemma 3\\(proof repeated)};
\node[box] (L1) at (-5.0,1.0) {Lemma 2\\$\mathcal K=\mathcal G\oplus V$};
\node[box] (P3) at (4.9,1.8) {Proposition 4\\no critical point on $V$\\$\Rightarrow$ isolated};
\node[cmp] (C5) at (-5.0,-0.7) {Comp.\ result 5\\$d(H)=16$, basis, $\rho$,\\invariant cubic};
\node[cmp] (C6) at (-1.6,-0.7) {Comp.\ result 6\\identity at 720 points,\\$B_\lambda\succ0$};
\node[cmp] (C7) at (1.8,-0.7) {Comp.\ result 7\\720 points determine\\invariant octics};
\node[box] (L8) at (6.9,-0.7) {Lemma 8\\interpolation};
\node[box] (T4) at (4.9,-2.6) {Theorem 1\\$H$ and $\overline H$ isolated};
\node[cmp] (P9) at (-1.6,-3.7) {Proposition 9\\$H,\overline H$ = Chan's matrices\\($A_{15C}/A_{15D}$)};
\draw[arr] (N)--(L2); \draw[arr] (L2)--(P3); \draw[arr] (L1)--(P3);
\draw[arr] (P3)--(T4); \draw[arr] (C5)--(C6); \draw[arr] (C5.south) |- (T4.west);
\draw[arr] (C6)--(T4); \draw[arr] (C7)--(T4); \draw[arr] (L8)--(T4);
\end{tikzpicture}
\captionof{figure}{Proof map. Single boxes are proved on paper in this note, double boxes are exact computations done by the archived programs, and the dashed box is the cited source of Lemma 3, whose proof is repeated here. Proposition 9 is not needed for Theorem 1; it identifies $H$ with the matrices of [IM15] and [BTZ]. Schematic: no numbers are drawn.}
\end{minipage}\par\medskip
```

**Proposition 9 (identification).** Let $A_1,A_2,A_3$ be the distance-1, distance-2 and distance-3 matrices of the line graph of the Petersen graph, with $A_2=A_1^2-A_1-4I$ as in the computer code of [IM15]. For $x=(5\pm\sqrt{-11})/6$ the matrix $I+xA_1-A_2+xA_3$ is a complex Hadamard matrix, and a relabelling of the 15 vertices turns it into $H$ (sign $+$) or into $\overline H$ (sign $-$).

This is checked by `check_identification.py`, which constructs the line graph, finds a relabelling that maps the distance-2 graph onto the triangular graph $T(6)$, and compares all 225 entries. These matrices are case (40) of [IM15] and the second solution in [Cha, proof of Theorem 3.4, item 3], with coefficients $(x,y,z)=(x,-1,x)$ on $(A_1,A_2,A_3)$.

**How the certificate was found.** The multipliers and Gram matrices come from a semidefinite program computed in floating point and rounded to rationals with denominators $10^9$ and $10^4$; the basis $R_0,\dots,R_{15}$ was chosen by lattice reduction so that every $\rho(\sigma)$ has entries in $\{-1,0,1\}$. None of this enters the proof: the verifiers use only the stored integers and rationals, determine the 692 multipliers and 28 free entries exactly, and check positivity exactly. The exact solution differs from the rounded multipliers by a relative amount below $10^{-12}$ (printed by `check_identity.py` as an illustration).

# Verification {#sec-verify}

The archive contains the certificate (`verify/data/certificate.json.gz`, `verify/data/U.txt.gz`) and the programs below. All arithmetic that enters the proof is exact: Fractions and integers in Python, integers in C++ (every product and sum on 128-bit integers is overflow-checked), python-flint for the exact determinant, the exact rational solution of the linear system and the rank modulo a prime. NumPy is used only with 64-bit integers, under bounds asserted at run time. Run in this order from `verify/` (Python 3 with NumPy and python-flint, a C++17 compiler; do not pass `-O`):

: Verifiers and what they check. Times are wall-clock on an otherwise idle Apple M5 Max (Python 3.12, python-flint 0.9.0); the times recorded in `logs/` come from a later run on a shared, loaded machine and are longer.

| Program | Checks | Time |
|:---|:---|:---|
| `check_matrix.py` | Computational result 5 | 49 s |
| `check_identity.py` | Computational result 6 (C++ evaluation, 8 threads; exact rational solution; $LDL^{\mathsf T}$) | 67 s |
| `check_unisolvent.py` | Computational result 7 | 5 s |
| `recompute_identity.py` | all 720 rows of the system of Computational result 6, recomputed by a second program (NumPy, 4 processes) and compared entry by entry | 189 s |
| `check_identification.py` | Proposition 9; calibration of $\mathcal O_H$ on the example of [HN26] | 2 s |
| `stress.py` | recomputations, boundary cases, mutations | 40 s |

Their last lines, in the same order, are printed only after all assertions hold:

```
matrix checks passed: d(H) = 16, basis, S6 action and invariant cubic confirmed
identity check passed: exact multipliers and positive definite Gram blocks exist
unisolvence check passed: evaluation at the 720 points is injective on invariant octics
recomputation passed: two independent programs give the same 720 x 720 system
identification and calibration passed
stress: all 6 mutations rejected, all recomputations agree
```

The calibration in `check_identification.py` runs the same routines on the matrix and tangent printed in [HN26, (4.1)–(4.2)] and obtains their values $\mathrm{Tr}\bigl(((R\circ H)H^*)^3\bigr)=-538434$, $\sum R_{ij}^3=-3018$ and $\mathcal O_H(R)=-168/169$ [HN26, Proposition 4.1], so our normalization of $\mathcal O_H$ is theirs. The stress file checks the homomorphism property of $\rho$ on all $720^2$ pairs; recomputes the Molien dimensions by Newton's identities (invariant forms of degree 2, 3 and 8 have dimensions 1, 2 and 720); repeats the rank test with another seed and prime; recomputes the exact solution and checks positivity by $LDL^{\mathsf T}$ in reversed order; confirms $P=0$ exactly at three points outside the sample set, which tests that $P$ is identically zero independently of Lemma 8; and recomputes the defects of the other two matrices of the Petersen family in Table 1 (0 and 10) and of $\overline H$ (16). It rejects 6 mutations: a changed basis entry (no longer in $V$), a changed coefficient of $T$ (no longer invariant), a duplicated sample point (rank below 720), a negated Gram diagonal entry (not positive definite), the sign of the term $720(x^{\mathsf T}G_0x)^4$ flipped (the completed Gram matrices are then not positive definite), and a multiplier changed by $10^{-30}$ ($P$ no longer vanishes at a fresh point). The programs do not check the proofs of Lemmas 2, 3, 8 and Proposition 4, or the cited facts about earlier work.

# Scope and limits {#sec-scope}

Theorem 1 is a statement about two matrices of order 15 and their equivalence classes; we do not decide isolation for other matrices of positive defect. The proof is computer-assisted: Computational results 5–7 are established by the archived programs in exact arithmetic, and the deduction of Theorem 1 from them (Sections \ref{sec-second} and \ref{sec-cert}) is on paper. It has been checked by the author and by AI referees, not by peer review. Lemma 3 is taken, with its proof, from the preprint [HN26]; that paper attributes it to [Nic11, Corollary 3.3(ii)], which we have not read. The record [Pul26] cited for earlier isolated examples is the author's own and is not peer reviewed; nothing in the proof of Theorem 1 depends on it. Our equivalence of $H$ with Szöllősi's $V_{15}$ rests on Chan's statement [Cha, proof of Theorem 3.4]; we checked only the identification with the Petersen line-graph form (Proposition 9). The catalogue entries cited in Table 1 are those of the version labelled v.2026.11.28, consulted on 24 December 2026.

# Search for earlier work {#sec-search}

On 24 December 2026 we searched arXiv, OpenAlex (including works citing [Cha], [IM15] and [HN26]), zbMATH Open, TheoremSearch, Zenodo (by title and by relevance), GitHub (repositories, code and issues, including the google-deepmind/formal-conjectures repository), the Hexagon preprint catalogue, the online catalogue [BTZ] and the web, for the matrix (Petersen line graph, order 15, defect 16, Kneser and triangular graph) and for isolation results on complex Hadamard matrices of positive defect. The author's earlier record [Pul26, Remark 4] mentioned a degree-8 certificate for this matrix that had not been checked independently, and made no claim about it; the present note checks that certificate with new programs. We found no proof that $H$ or $\overline H$ is isolated, and no continuous family through them; the catalogue [BTZ] lists their isolation as undecided. The dated log is in the archive (`SEARCH_LOG_2026-12-24.md`). This is not a claim of priority.

# Use of AI

Text and code were produced with substantial help from AI systems; the author directed the work. The certificate was found with AI-assisted search code, and the verifiers in the archive were written independently of the search code.

# References {#sec-refs}

- [BN26] T. Burdette and R. Nicoară, A three-entry approach to real Hadamard matrices, arXiv:2612.25699v3 (23 December 2026). Not refereed.
- [BTZ] W. Bruzda, W. Tadej and K. Życzkowski, Catalog of Complex Hadamard Matrices, version v.2026.11.28, <https://matrix-toolbox.github.io/chm>; entry for the matrices $A_{15\Sigma}$ at <https://matrix-toolbox.github.io/chm/catalogue/1502.html>; appendix A at <https://matrix-toolbox.github.io/chm/CHM_dL/index.html>, and the script <https://github.com/matrix-toolbox/chm/blob/0cc7c46dbc53e29fc78439521222b78ce69fea3a/CHM/A15X.m>, consulted 24 December 2026.
- [Cha] A. Chan, Complex Hadamard matrices and strongly regular graphs, arXiv:1102.5601v2 (3 November 2020). Published in Discrete Mathematics (2026), doi:10.1016/j.disc.2026.115297; we read the arXiv version.
- [HN26] S. Hall and R. Nicoară, An isolated complex Hadamard matrix with nonzero defect, arXiv:2611.20136v2 (23 November 2026). Not refereed.
- [IM15] T. Ikuta and A. Munemasa, Complex Hadamard matrices contained in a Bose–Mesner algebra, Special Matrices 3 (2015), 91–110, doi:10.1515/spma-2015-0009; page numbers refer to arXiv:1411.0057v3.
- [Nic11] R. Nicoară, Limit points of commuting squares, Indiana Univ. Math. J. 60 (2011), 847–858, doi:10.1512/iumj.2011.60.4294. Not read; cited as in [HN26].
- [Pul26] A. R. Pullagurla, Isolated complex Hadamard matrices of defect 2, 4 and 7, and of order 12, Zenodo (2026), doi:10.5281/zenodo.24531563. Not peer reviewed.
- [Sz10] F. Szöllősi, Exotic complex Hadamard matrices and their equivalence, Cryptography and Communications 2 (2010), 187–198, doi:10.1007/s12095-010-0021-3; arXiv:1001.3062v2.
- [TZ06] W. Tadej and K. Życzkowski, A concise guide to complex Hadamard matrices, Open Systems & Information Dynamics 13 (2006), 133–177, doi:10.1007/s11080-006-8220-2.
- [TZ08] W. Tadej and K. Życzkowski, Defect of a unitary matrix, Linear Algebra Appl. 429 (2008), 447–481, doi:10.1016/j.laa.2008.02.036.
