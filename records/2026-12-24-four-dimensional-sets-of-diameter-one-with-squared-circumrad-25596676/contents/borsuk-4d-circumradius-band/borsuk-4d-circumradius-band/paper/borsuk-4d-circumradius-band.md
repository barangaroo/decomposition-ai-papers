---
title: "Four-dimensional sets of diameter one with squared circumradius between 0.3655 and 0.3665 split into five pieces of smaller diameter (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "24 December 2026 · DOI: 10.5281/zenodo.25596676 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\R}{\mathbb R}
 - \newcommand{\one}{\mathbf 1}
---

## Abstract

Borsuk's problem in dimension four asks whether every bounded set in $\R^4$ of diameter $1$ is a union of five sets of diameter less than $1$. It is open; six pieces always suffice. Write $r$ for the squared radius of the smallest ball containing the set. Xiang states five pieces whenever $r\le0.30922$ or $r\ge0.36635$, leaving the window $0.30922<r<0.36635$, and shows that his ordered rule, applied to the whole contact lens, cannot reach $r=0.3655$. We prove, by an exact computer-assisted argument, that every set of diameter $1$ in $\R^4$ with $731/2000\le r\le733/2000$ splits into five pieces of squared diameter below $0.999998$. The new ingredient is a cut that uses the width of the set itself: either the whole set lies on one side of a tilted plane, or a witness point fixes a distinguished label and gives three further linear cuts. Together with Xiang's large-radius theorem (an unrefereed preprint, on which this corollary is conditional), five pieces suffice for all $r\ge0.3655$. The check covers 107 parameter boxes (26 of them with the tilted rule) and 424 chamber comparisons. Two exact programs that derive every cut separately, one by double description with 128/256-bit integers and one by reconstructing vertices from plane triples, give squared diameter bounds $0.999986916$ and $0.999997485$; both reject 23 corrupted certificates. The geometric reductions are proved on paper and are not machine checked. The general four-dimensional question, and the window $0.30922<r<0.3655$, remain open. This preprint has not been peer reviewed.

## 1. Introduction and prior work

For a bounded set $K\subset\R^4$ of diameter $1$, Borsuk's question [1] asks for a partition into at most five sets of diameter strictly less than $1$. The vertices of a regular four-simplex show that five can be needed. Chalmers [2, Theorem 1] and, independently, Tolmachev [3] proved that six always suffice, after the bound seven of Arman, Bondarenko, Prymak and Radchenko [4]; all three are arXiv preprints, not yet peer reviewed. Whether five always suffice is open.

Let $r$ be the squared radius of the smallest closed ball containing $K$ (the squared circumradius); $1/4\le r\le 2/5$. Five pieces are known at both ends of this range. At small radius: $r\le773/2500$ by our earlier record [5, Theorem 1] and $r\le0.30922$ by Xiang [6, Theorem 1.1], who keeps the method of [5] with a new certificate. At large radius: $r\ge0.373$ by Peng and Wu [7, Theorem 1.1, version 3.1.0], and $r\ge0.36635=7327/20000$ by Xiang [6, Theorem 1.1]. Xiang's large-radius proof deletes a contact point of least weight, bounds its height by an inverse Gram estimate [6, Lemma 2.1], places the remaining four contacts in the polar frame of Peng and Wu, and controls a matrix series by a sixth-order enclosure [6, Section 3]. He also proves [6, Proposition A.1] that the ordered rule of that frame cannot partition the whole contact lens of one five-contact system at $r=0.3655$, for any choice of its threshold function.

We prove five pieces on the band $731/2000\le r\le733/2000$. This band overlaps Xiang's range $r\ge0.36635$, so the two results together give five pieces for every $r\ge0.3655$. The proof reuses Xiang's reduction with three changes: monotone lower bounds for the height of the omitted contact (Lemma 2), a sharper bound on the deficit mass of the four retained contacts (Lemma 3), and a cut that uses the width of the set being partitioned (Lemma 4). The last is what passes Xiang's obstruction: the rule is not applied to the whole contact lens, only to a convex body that contains the set and depends on the set through one witness point.

**Search statement.** On 24 December 2026 we searched arXiv, OpenAlex with Semantic Scholar and Crossref fallback (including works citing [2] and [4]), TheoremSearch, zbMATH Open (one automated query failed with a server error and was repeated by hand through its interface), Zenodo, GitHub repositories, forks and code, the Hexagon repository (search "borsuk" and "circumradius") and the web, for five-part Borsuk partitions in four dimensions under circumradius conditions. We read Xiang's paper [6] and its code release, the Peng–Wu record [7], a draft of Cheng [8] with $r\le0.30936$ (17 December 2026, not peer reviewed), and the public notes on the four-dimensional problem in the repository Sager611/riemann at commit 3d5eabf4ce [9], which record a four-contact result for $r\ge0.365$ and, after their audit of [6], the open window $0.30922<r<0.36635$ on 23 December 2026. We found no earlier statement of five pieces for all sets with $r$ in $[0.3655,0.36635)$. This is not a claim of priority.

Figure 1 shows the known ranges and the parameter boxes of the certificate. Table 1 lists the results.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize,x=1cm,y=1cm]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Left: ranges of the squared circumradius $r$ (diameter $1$) in which five pieces are proved. The axis starts at $0.30$, so the small-radius bars, which begin at $r=1/4$, are cut off at the left. Grey bars are earlier results, the black bar is Theorem 1; it overlaps Xiang's range $r\ge0.36635$. The dashed line marks $r=3/8$, above which every minimal set of contacts has five points. Right: the 107 parameter boxes of the certificate in the plane of the height $h$ of the four retained contacts and $r$ (each box also has a range of the height $T$ of the omitted contact; all use $0\le T\le 0.61$). Dark boxes use the tilted width rule of Lemma 4, light boxes the direct rule; the shaded strip $h<0.037$ is handled by four anchors (Section 3.5). Heights above $\sqrt r/4\approx0.1513$ cannot occur. Drawn from \texttt{verify/chambers/pilot.json} by \texttt{paper/figures/make\_fig1.py}.}
\end{figure}

| Source | Range of $r$ (diameter $1$) | Status |
|---|---|---|
| Chalmers [2, Thm. 1]; Tolmachev [3] | all | six pieces, preprints |
| Pullagurla [5, Thm. 1] | $r\le773/2500=0.3092$ | five pieces, exact certificate |
| Xiang [6, Thm. 1.1] | $r\le0.30922$ or $r\ge0.36635$ | five pieces, exact certificates, preprint |
| Peng, Wu [7, Thm. 1.1] | $r\ge0.373$ | five pieces, exact certificates, preprint |
| Cheng [8] | $r\le0.30936$ | five pieces, draft, not peer reviewed |
| Theorem 1 (here) | $731/2000\le r\le733/2000$ | five pieces, exact certificate |
| Corollary 2 (here, conditional on [6]) | $r\ge0.3655$ | five pieces |

: Five-part results in $\R^4$ by squared circumradius. "Five pieces" means a partition into at most five sets of diameter less than $1$.

## 2. Results

**Theorem 1 (computer-assisted).** Let $K\subset\R^4$ have diameter $1$, and let $r$ be the squared radius of the smallest ball containing $K$. If $731/2000\le r\le733/2000$, then $K$ is a union of at most five sets, each of squared diameter less than $0.999998$.

**Corollary 2 (conditional on [6, Theorem 1.1]).** If Xiang's statement holds that five pieces suffice for $r\ge7327/20000$, then every set of diameter $1$ in $\R^4$ with $r\ge0.3655$ is a union of at most five sets of diameter less than $1$.

*Proof.* $733/2000=0.3665>0.36635$, so Theorem 1 and [6, Theorem 1.1] together cover $r\ge0.3655$. $\square$

Xiang's paper is a preprint; its large-radius half has been audited step by step, with the certificates replayed, in the public notes [9] but has not been peer reviewed. Theorem 1 does not depend on [6, Theorem 1.1]. It does rely on lemmas of [6] that we cite rather than reprove: the inverse Gram estimate [6, Lemma 2.1] in (3.1), the polar representation [6, (3.1)], and the sixth-order expansion with the averaging bound [6, Lemma 3.1] in Section 3.3; we checked these in the source.

## 3. Reduction to a parameter box

We follow [6, Sections 2–4] and indicate where we change it. Normalize the diameter to $1$ and replace $K$ by its closed convex hull, which has the same diameter and circumradius; a partition of the hull restricts to $K$. Put the centre of the smallest ball at the origin. Its boundary points in $K$ (contacts) contain $0$ in their convex hull: otherwise a small translation lowers the largest distance. Take an inclusion-minimal set of contacts with $0=\sum\lambda_ip_i$, $\lambda_i>0$, $\sum\lambda_i=1$; these points are affinely independent. Since $|p_i-p_j|\le1$,
$$2r=\sum_{i,j}\lambda_i\lambda_j|p_i-p_j|^2\le 1-\sum_i\lambda_i^2 .$$
For $r\ge0.3655>1/3$ this leaves four or five contacts.

### 3.1 Five contacts

Delete a contact of least weight $\mu\le1/5$. As in [6, (2.2)–(2.4)], choose coordinates $p_i=(b_i,-h)$ for $i\le4$ and $p_5=(Y,T)$ with $b_i,Y$ in a three-dimensional horizontal space $V$, $h>0$, $|b_i|^2=R:=r-h^2$, $T=h(1/\mu-1)\ge4h$ and $16h^2\le r$. Put $g=1-2r$, $D_{ij}=1-|p_i-p_j|^2$ for $i\ne j$, $D_{ii}=0$, and let $\Delta$ be the leading $4\times4$ block of $D$, with entry sum $s_0=\sum_{i<j\le4}\Delta_{ij}$. From $(I+D)\lambda=g\one$, every row sum of $D$ is at most $g/\mu-1$. Xiang's inverse Gram estimate [6, Lemma 2.1] gives
$$\mu\le\min\Big(\frac15,\ \frac g2+\frac{h^2}{g+2h^2}\Big). \tag{3.1}$$
Eliminating the fifth row from the variance identity gives, with $a_0=(1-\mu)/4$ [6, (2.7)],
$$\tfrac12\sum_{i\le4}(\lambda_i-a_0)^2+\sum_{i<j\le4}\lambda_i\lambda_j\Delta_{ij}=(1-2\mu)(3/8-r)+3\mu^2/8 . \tag{3.2}$$
**Lemma 1** (extends [6, Lemma 2.2] to $r\ge0.355$). *If $r\ge0.355$ then $s_0<1$, the four retained contacts have their own smallest ball of squared radius $R$, centred at the orthogonal projection of the origin onto their affine hull, and $d=3/8-R\ge s_0/(16+8s_0)$.*

*Proof.* Suppose $s_0\ge1$. Write the two smallest retained weights as $a_0-z\pm v$; the other two have mean $a_0+z$. Then $\tfrac12\sum_{i\le4}(\lambda_i-a_0)^2\ge 2z^2+v^2$, and the deficit term is at least the smallest product of two retained weights times $s_0$, so at least $(a_0-z)^2-v^2$. Hence the left side of (3.2) is at least $2z^2+(a_0-z)^2\ge2a_0^2/3\ge2/75$, using $a_0\ge1/5$. Since every weight is at least $\mu$, the deficit term alone is also at least $\mu^2s_0\ge\mu^2$. The right side of (3.2) is decreasing in $r$ and convex in $\mu$, so on an interval of $\mu$ it is at most its larger endpoint value. At $r=0.355$ it equals $0.0259375<2/75$ at $\mu=0.19$, $0.02$ at $\mu=0$ and $0.027<0.19^2\le\mu^2$ at $\mu=0.2$. This contradicts the first lower bound on $[0,0.19]$ and the second on $[0.19,0.2]$. So $s_0<1$. Then every row sum of $\Delta$ is below $1$, and $(I+\Delta)^{-1}\one=(I-\Delta^2)^{-1}(I-\Delta)\one$ has positive entries. Normalizing gives weights $\alpha_i>0$, $\sum\alpha_i=1$, with $\sum\alpha_ib_i=0$, since the Gram matrix of the $b_i$ is $(I+\Delta)/2+(R-1/2)\one\one^t$. So $R$ is the squared smallest radius of $b_1,\dots,b_4$. The variance identity for the $\alpha_i$ reads
$$d=\tfrac12\sum_i(\alpha_i-1/4)^2+\sum_{i<j}\alpha_i\alpha_j\Delta_{ij},$$
and minimizing $2z^2+s_0(1/4-z)^2+(1-s_0)v^2$ over the two smallest weights $1/4-z\pm v$ gives $d\ge s_0/(16+8s_0)$. $\square$

The endpoint checks in this proof are assertions in both programs (functions `controls` in `verify/chambers/verify_a.py` and the corresponding code of replay B).

### 3.2 Parameter boxes

A box is $l\le r\le u$, $a\le h\le b$, $L\le T\le U$, with a proposed bound $S$ for $s_0$. Put $G=1-2l$.

**Lemma 2.** *In the box, $T\ge m:=\max\{L,\ 4a,\ a(1/(G/2+a^2/(G+2a^2))-1)\}$ and every retained row sum of $D$ is at most $N:=G(1+\min(U,\sqrt u)/a)-1$ (for $a>0$).*

*Proof.* $T=h(1/\mu-1)$ and (3.1). The bound in (3.1) increases in $g$ because $2h^2<g^2$, and with $v=h^2/(G+2h^2)$, $w=G/2+v$, the derivative of $h(1/w-1)$ in $h$, multiplied by $w^2$, is $G/2-G^2/4-(1+G)v+3v^2$, which is positive for $0.267\le G\le0.29$ and $h\le0.152$. So the lower endpoint $a$ gives a lower bound in both places. For the row sums, $(I+D)\lambda=g\one$ gives $\sum_j D_{ij}\le g/\mu-1$ and $1/\mu-1=T/h$. $\square$

**Lemma 3** (mass of the retained deficits). *Let $n=\min(S,N)$ with $n<1$ and $n\le S<2n$, put $x=S-n$, $y=n-x$ and*
$$W=\begin{cases}2+\dfrac{2(1-x)^2}{1+y-2x^2},& x\le y,\\[1.2ex]1+\dfrac2{1+x}+\dfrac{\big(1-x+y-2y/(1+x)\big)^2}{1-(x-y)^2-2y^2/(1+x)},& x\ge y.\end{cases}$$
*If $(1-1/W)/2<l-b^2$, then $s_0<S$.*

*Proof.* Suppose $s_0\ge S$. Scale $\Delta$ down to entry sum $S$; this only lowers the deficit term in the variance identity, and the row sums become at most $n$. Sort the weights $A\le B\le C\le D'$. Among symmetric nonnegative matrices with zero diagonal, entry sum $S$ and row sums at most $n$, the cost $\sum_{i<j}\alpha_i\alpha_j\Delta_{ij}$ is minimized by the graph with edge weights $y,x,x$ on the pairs $12,13,23$ if $x\le y$, and $y,y,x-y,x$ on $12,13,14,23$ if $x\ge y$. This is a linear program; a dual certificate is given by row prices $p_i\ge0$ and $\theta$ with $\theta-p_i-p_j\le\alpha_i\alpha_j$ on every pair, which bound the cost below by $\theta S-n\sum p_i$. For $x\le y$ take $\theta=AC+BC-AB$, $p_1=\theta-AC$, $p_2=\theta-BC$, $p_3=p_4=0$; the only nontrivial constraint is $CD'-\theta=C(D'-C)+(C-A)(C-B)\ge0$. For $x\ge y$ take $p_2=A(D'-B)$, $p_3=A(D'-C)$, $p_1=(B-A)(C-A)+A(D'-A)$, $p_4=0$, $\theta=BC+p_2+p_3$; the unused pairs have slacks $(B-A)(D'-C)$ and $(C-A)(D'-B)$. Both graphs attain their bounds. Let $E$ be the graph matrix; $I+E$ is strictly diagonally dominant, and minimizing the quadratic form over weights of sum one gives $R\le(1-1/W)/2$ with $W=\one^t(I+E)^{-1}\one$, which is the displayed formula. This contradicts $R=r-h^2\ge l-b^2$. $\square$

Without Lemma 3 one has the generic bound $s_0\le16d/(1-8d)$ from Lemma 1 with $d\le3/8-l+b^2$, and $s_0\le2N$. Lemma 3 is checked for each box with its own $S$; after it, the unscaled $\Delta$ has row sums at most $n$.

### 3.3 Inequalities in the polar frame

Use $\one^\perp\subset\R^4$ as horizontal coordinates. Let $e=\one/4$, $P=I-\one e^t$, $A=(I+P\Delta P)^{1/2}$ and $v=P\Delta e$. With $B$ the matrix of columns $b_i$, after an isometry $\sqrt2\,Bw=APw+A^{-1}v$ whenever $\sum w_i=1$ [6, (3.1)]; indeed $(BP)^tBP=P(I+\Delta)P/2$ and $PB^tBe=v/2$. Here $\|P\Delta P\|\le n$ and $|v|\le n/4$.

At a point $(X,t)$ of $K$, sort the horizontal coordinates in decreasing order, apply the same permutation to the contact labels, and write $z_j=X_j-X_{j+1}\ge0$ $(j=1,2,3)$ for the gaps, $f_j=P\sum_{i\le j}e_i$, $q=|X|^2+t^2$, so $X=\sum_j z_jf_j$. Averaging the unit-ball constraints of the last $k$ retained contacts ($1\le k\le3$) gives
$$q+\sum_jC_{kj}z_j+(a+b)t\le1-l+(b-a)\sqrt u\qquad\text{whenever } C_{kj}\le-2f_j^tBw_k, \tag{3.3}$$
with $w_k$ uniform on the last $k$ labels. Both programs bound $\sqrt2f_j^tBw_k$ by Xiang's sixth-order expansion $f_j^tw_k+\sum_{i=1}^6\binom{1/2}{i}f_j^t(P\Delta)^i(w_k+(2i-1)e)$, bounding the polynomial part by averages of products of random symmetric unit edges [6, Lemma 3.1] (replay A: ordered products without replacement; replay B: full expansion homogenized to degree six), and the tail by
$$|f_j|\Big[\sqrt{1/k-1/4}\Big(1-\sqrt{1-n}-\sum_{i=1}^6\big|\tbinom{1/2}{i}\big|n^i\Big)+\frac n4\Big((1-n)^{-1/2}-\sum_{i=1}^6 2i\big|\tbinom{1/2}{i}\big|n^{i-1}\Big)\Big],$$
from the two matrix series at operator norm at most $n$. Also $q\le u$ and $-t\le1-m$.

**Omitted contact** (a variant of [6, Lemma 3.2]). Put $Y_*=\sqrt{u-m^2}$, $Z_0=\sqrt3Y_*/2$ and $Z_1=\frac{G(1+m/a)-1}{4\sqrt2}+Z_0(1-\sqrt{1-n})$. Then every point of $K$ satisfies
$$q-2mt-2Y_*\big(\tfrac{\sqrt3}2z_1+z_2\big)-2\min(Z_0,Z_1)z_3\le1-l . \tag{3.4}$$
For $Z_0$ this is Cauchy–Schwarz if $t\le0$ and $q\le u$ otherwise. For $Z_1$, the fifth deficit column $w'_i=D_{i5}$ satisfies $Pw'=\sqrt2AY$, is nonnegative, and has sum at most $G(1+T/a)-1$; since the largest entry of $f_3$ is $1/4$, $f_3^tY\le Z_1+\gamma(T-m)$ with $\gamma=G/(4\sqrt2a)$. If $t+\gamma z_3\le0$ the depth term absorbs the excess; otherwise the left side is at most $u+2(m\gamma-Z_1)z_3\le u+u\sqrt{2u/3}<1-l$, which is checked on every box.

### 3.4 Coverage

The initial ranges $0\le h\le0.152$ and $0\le T\le0.61$ contain every feasible pair, since $16h^2\le r\le0.3665$ and $T\le\sqrt r$. A box may be skipped only if $l-b^2\ge3641/10000$ (then the four retained contacts are anchors, Section 3.5) or $16a^2>u$ (infeasible). Both programs sweep the rational box boundaries, in different orders, and assert that the remaining boxes cover all of $[731/2000,733/2000]\times[0,0.152]\times[0,0.61]$.

### 3.5 Four contacts and four anchors

If the minimal support has four contacts, they have squared smallest radius $r\ge0.3655$. If it has five and $R=r-h^2\ge3641/10000$, the four retained contacts have squared smallest radius $R$ by Lemma 1. In both cases we have four points of $K$ with own squared smallest radius $R'\ge3641/10000$, and we use Xiang's four-anchor argument [6, Theorem 1.2 and Section 4.2]: recentre at their centre, where all four are needed since $R'>1/3$; their weights satisfy $1-3(1-2R')\le\alpha_i\le1-2R'$, so $s_0\le(3/8-0.3641)/(1-3(1-2\cdot0.3641))^2<1$; averaging the four unit balls with the weights gives $q\le1-R'$; and by width we may orient the normal so that $t\ge-1/2$ on $K$. The check uses only the three horizontal inequalities (3.3) with $l=0.3641$, $a=b=0$, and the width cut, with Xiang's anchor score $\theta=(0.45379091,\ 0.44534610,\ 0.24497089,\ 0.00350339)$. All four variables lie in $[-1,1]$ since $q\ge3z_j^2/4$.

## 4. The partition and the tilted width rule

Let $Z=-t$. A *direct score* $\theta\in\R^4$ assigns a point to the central piece if $Z+\theta_1z_1+\theta_2z_2+\theta_3z_3+\theta_4\le0$, and otherwise to the piece of the physical label of its largest horizontal coordinate, ties broken by label. Reversing the orientation of the vertical axis replaces $Z$ by $-Z$ everywhere, including the height terms of (3.3) and (3.4). Of the 107 boxes, 81 use one direct score in the orientation $Z=-t$.

The remaining 26 boxes use the following rule, with slopes $w_+,w_->0$, thresholds $D_+,D_-$ and a pivot $H$ stored in the certificate.

**Lemma 4** (tilted width dichotomy). *For $K$ as above, at least one of the following holds.*
*(P) $Z+w_+z_3\le D_+$ on all of $K$.*
*(M) $-Z+w_-z_3\le D_-$ on all of $K$.*
*(W1) $Z\le H$ on $K$, and there is a label $J$ such that for every point of $K$ and every nonempty set $I$ of $k$ labels other than $J$,*
$$Z+w_-\Big(X_J-\frac1k\sum_{i\in I}X_i\Big)\le\sqrt{1+(1+1/k)w_-^2}-D_- .$$
*(W2) The mirror image of (W1): $-Z\le1-H$ on $K$, with $Z\to-Z$, $w_-\to w_+$, $D_-\to D_+$.*

*Proof.* Suppose (P) and (M) both fail. The vertical extent of $K$ is at most its diameter $1$, so either $Z\le H$ on $K$ or $-Z\le1-H$ on $K$. In the first case take a point $(X^*,t^*)$ violating (M) and let $J$ be the label of a smallest coordinate of $X^*$. For any $I$ as stated, $\frac1k\sum_{i\in I}X^*_i-X^*_J\ge z_3^*$ (the mean of coordinates other than the smallest is at least the third largest), so the linear functional $\phi(X,Z)=-Z+w_-\big(\frac1k\sum_{i\in I}X_i-X_J\big)$ has $\phi(X^*,Z^*)>D_-$. Its horizontal coefficients sum to zero, so its norm on $\one^\perp\times\R$ is $\sqrt{1+(1+1/k)w_-^2}$. For any other point, $\phi(X^*,Z^*)-\phi(X,Z)\le\|\phi\|$ because the diameter is $1$, which is the stated inequality. The second case is symmetric, with the witness to the failure of (P). $\square$

In case (P) the certificate's plus score is used, with the extra cut (P); in case (M) the minus score in the reversed orientation, with the cut (M). In case (W1) the rule depends on the descending rank of $J$ at the point: one score if $J$ has rank 3 or 4, another if it has rank 1 or 2. Ranks are taken in the order of decreasing coordinates with ties broken by label, as for the largest coordinate; any fixed rule for ties works, because each closed rank region is checked against every other, and a point with tied coordinates lies in all the closed regions it could be assigned to. For each $k=1,2,3$ the cut of (W1) is applied with $I$ the $k$ smallest other coordinates at that point. (W2) is the same with the two orientations exchanged. So each tilted box carries $H,w_+,D_+,w_-,D_-$, two direct scores and four width scores. The two witnesses of (W1) and (W2) may have different labels $J$. The constraints of Section 3 are written in sorted coordinates and do not depend on labels, so each case is checked once for each rank pattern of $J$, which covers every label.

**Which pairs are compared.** Two points in the same piece must have distance below $1$. For a fixed piece and fixed sorted coordinates, the largest distance is attained when the free labels are matched in reversed order, since exchanging a pair in the same order weakly decreases the inner product. For the central piece of a direct score all four sorted coordinates are reversed; for a peripheral piece the top label is common and the other three are reversed. In the width cases the label $J$ is common to both points: two central points in rank regions are compared with the positions of $J$ matched, and in a peripheral piece the owner and $J$ are matched separately (both positions first when $J$ is the owner). Replay A uses the reversal argument; replay B enumerates all six legal permutations when one label is fixed and both permutations when two are fixed.

## 5. The finite check

For each box and each case, the constraints (3.3), (3.4), $q\le u$, $-t\le1-m$, the case cuts and the score planes define closed supersets of the sorted regions in the coordinates $(z_1,z_2,z_3,t)$. The convex quadratic $q$ is replaced by tangent halfspaces $q(y)\ge2p^tB_0y-q(p)$ at rational points $p$, with $B_0$ the Gram matrix of $f_1,f_2,f_3$ and the vertical unit vector. Every cut is weakened to an integer normal with a right side rounded up to a multiple of $2^{-20}$, compensating all coefficient errors on the box $[-1,1]^4$ (replay B may also round gap coefficients down, since gaps are nonnegative). Every cut is derived anew from the box data; only the search for scores used floating point. The squared distance between two bounded polytopes is maximized at a pair of vertices, by convexity in each argument; all pairs are bounded above on an outward grid, including a vertex paired with its own image under a nonidentity permutation.

Replay A enumerates vertices by double description with exact 128-bit coordinates and 256-bit intermediates (overflow is detected and reported, never wrapped). Replay B intersects, for every discarded vertex, each triple of incident planes with the incoming plane by exact minors and keeps the solutions that satisfy all inequalities. The two programs also compute the sixth-order coefficients independently; the stress file asserts that all 963 coefficients agree.

**Result.** Both replays check 107 boxes ($26$ tilted) and 424 chamber comparisons including the two anchor chambers, with 13010 clipping calls each. The largest squared diameter bound is
$$\begin{aligned}\text{replay A:}&\quad 36028325629965503/36028797018963968\approx0.999986916,\\ \text{replay B:}&\quad 72057412812354803/72057594037927936\approx0.999997485 .\end{aligned}$$
Both are below $1$, which proves Theorem 1 with squared piece diameter below $0.999998$. Each replay rejects all 23 corrupted certificates of the stress file (deleted rows, holes in the radius, height or depth ranges, non-integer tokens, wrong branch codes, zero or negative slopes, understated deficit bounds, wrong separators, witnesses and pivots, and a sign error in a distinguished-label score), and every Python entry point refuses to run without assertions.

## 6. Verification

From the unpacked archive, `cd verify` and run `python3 replay.py a`, `python3 replay.py b` and `python3 replay.py stress` (Python 3.10 or later, a C++17 compiler; standard library only). The script compiles four small native helpers, checks the SHA-256 of the certificate `chambers/pilot.json`, runs the replay and asserts the band, the counts and the bound. On an Apple M5 Max the three commands took about one minute in total. The certificate stores integers in units of $10^{-8}$: for each box the seven parameters $l,u,a,b,L,U,S$, a branch code (0 direct, 1 tilted) and an option code (0), then the scores in the order of Section 4.

The programs check the finite inequalities: coverage, Lemma 3 for each box, the tangent and rounding steps, the vertex enumeration and the distance bounds. The geometric reductions (Lemmas 1–4, the polar frame, (3.3), (3.4), the anchor reduction and the permutation argument) are proved in the text and are not machine checked. The polar coefficient and height routines of replay A are adapted from Xiang's MIT-licensed code release [6]; this is marked in the file header. Replay B does not use that code.

## 7. Scope and limits

Theorem 1 covers a band of width $1/1000$. It does not decide Borsuk's problem in $\R^4$ and does not touch the window $0.30922<r<0.3655$ (or $0.30936<r<0.3655$ if the draft [8] holds). The rule is not optimized; the band was chosen to pass Xiang's obstruction at $r=0.3655$, and the cost of the check grows quickly as the band is extended downwards. Corollary 2 is conditional on [6, Theorem 1.1]. The proofs on paper were checked by AI systems and have not been peer reviewed. Text and code were produced with substantial help from AI systems; the author directed the work.

## References

[1] K. Borsuk, Drei Sätze über die n-dimensionale euklidische Sphäre, Fundamenta Mathematicae 20 (1933) 177–190, doi:10.4064/fm-20-1-177-190.

[2] L. R. Chalmers, The four-dimensional Borsuk number is five or six, arXiv:2611.17375v1 (2026).

[3] A. Tolmachev, Novel upper bounds for Borsuk numbers from contact points and spherical partitions, arXiv:2611.16775v1 (2026).

[4] A. Arman, A. Bondarenko, A. Prymak, D. Radchenko, Borsuk number in four dimensions is at most seven, arXiv:2610.39078v1 (2026).

[5] A. R. Pullagurla, Five-part Borsuk partitions in $\R^4$ for squared circumradius $\le773/2500$, and further five-part criteria (computer-assisted), Zenodo (2026), doi:10.5281/zenodo.24829824.

[6] C. Xiang, Five-part Borsuk partitions in four dimensions at small and large circumradius, Hexagon preprint 2612.02070v1, 14 December 2026, https://hexagonmath.org/2612.02070v1; also Zenodo, doi:10.5281/zenodo.25246007. Code: https://github.com/xccElephant/borsuk-4d-bounds (revision 769a466e0ec39f24f7e12fab6e4c1cf7fb309b04).

[7] Q. Peng, P. Wu, Five-partitions of sets in four dimensions with prescribed circumradius, version 3.1.0 (7 December 2026), https://github.com/zxcipo753/borsuk4d-five-partition; version 3.0.0 on Zenodo, doi:10.5281/zenodo.24895333.

[8] L. Cheng, Five-part Borsuk partitions at small radius in four dimensions, draft, 17 December 2026, https://github.com/LetianCheng-Math/borsuk-four-small-radius.

[9] Public notes on Borsuk's problem, repository Sager611/riemann, folder Borsuk, commit 3d5eabf4ce (23 December 2026), https://github.com/Sager611/riemann.
