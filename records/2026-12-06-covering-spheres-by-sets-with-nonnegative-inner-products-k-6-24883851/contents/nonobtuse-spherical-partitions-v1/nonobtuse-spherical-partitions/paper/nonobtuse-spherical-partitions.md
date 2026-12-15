---
title: "Covering spheres by sets with nonnegative inner products: $K(6,0)\\le 54$ from $E_6^*$, and $K(m,0)\\le 2^{m-1}+2m^2$ for $m\\ge 9$"
subtitle: "Preprint, not peer reviewed"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "Version 1, 6 December 2026"
geometry: margin=2.4cm
fontsize: 10pt
header-includes:
  - \usepackage{amssymb}
abstract: |
  Following Tolmachev (arXiv:2611.16775), let $K(m,0)$ be the least number of closed sets covering the unit sphere $S^{m-1}$ such that any two vectors in the same set have nonnegative inner product. The closed orthants give $K(m,0)\le 2^m$, and Tolmachev proved $K(7,0)\le 88$ and $K(8,0)\le 156$. We show $K(6,0)\le 54$: the normal cones of the $54$ minimal vectors of the lattice $E_6^*$ have this property. This is a computational result, checked by two independent exact programs. We also prove by hand that $K(m,0)\le 2^{m-1}+2m^2$ for every $m\ge 9$, using the normal cones of the half-cube vectors, the vectors $\pm2e_i\pm2e_j$ and $\pm3e_i$. Without the vectors $\pm3e_i$ this is Tolmachev's configuration $V^D_{m,2}$, whose normal regions have a positive tolerance. Adding the axes brings the tolerance to zero. An exact replay at the boundary case $m=9$ confirms the statement there. Combined with Tolmachev's product lemma, these give the smallest bounds we know for $m=6$ ($54$ instead of $64$), $m=12$ ($2336$ instead of $2496$) and $m=13$ ($4434$ instead of $4992$). For the other $m\ge 7$ that we tabulate, products of Tolmachev's blocks are smaller. None of these bounds improves a known upper bound on a Borsuk number.
---

# 1. Results

**Definition** (Tolmachev [To26, Definition 3.1]). For $m\ge1$ and $0\le\mu<1$, $K(m,\mu)$ is the least number of closed sets covering $S^{m-1}$ such that $\langle u,v\rangle\ge-\mu$ whenever $u,v$ lie in the same set.

For a finite set $V\subset\mathbb{R}^m$ spanning $\mathbb{R}^m$, the *normal cone* of $s\in V$ is $C_s=\{x:\langle x,s\rangle\ge\langle x,s'\rangle\text{ for all }s'\in V\}$. The sets $C_s\cap S^{m-1}$ are closed and cover the sphere, since every $x$ has a maximizing site. A closed convex cone is *nonobtuse* if any two of its vectors have nonnegative inner product; for a pointed polyhedral cone (all cones here are pointed) this holds if and only if its extreme rays have pairwise nonnegative inner products. If all $C_s$ are nonobtuse, then $K(m,0)\le|V|$.

**Computational result 1.** *Let $V\subset\mathbb{R}^6$ be the $54$ minimal vectors (norm $4/3$) of $E_6^*$. Every normal cone $C_s$, $s\in V$, is nonobtuse. Hence $K(6,0)\le54$.*

**Theorem 2.** *Let $m\ge9$, let $H$ be the $2^{m-1}$ vectors in $\{\pm1\}^m$ with an even number of entries $-1$, let $R=\{\pm2e_i\pm2e_j:i<j\}$ and $X=\{\pm3e_i\}$. All normal cones of $V=H\cup R\cup X$ are nonobtuse. Hence $K(m,0)\le|V|=2^{m-1}+2m(m-1)+2m=2^{m-1}+2m^2$.*

**Corollary 3.** *$K(12,0)\le2336$ and $K(13,0)\le4434$.*

Table 1 compares these values (row "this note") with the smallest bounds (row "products") obtainable from the orthant bound and Tolmachev's blocks $K(1,0)=2$, $K(7,0)\le88$, $K(8,0)\le156$ [To26, Proposition 6.2] under his product lemma $K(a+b,\mu)\le K(a,\mu)K(b,\mu)$ [To26, Lemma 3.2].

| $m$ | 6 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|
| products | 64 | 312 | 624 | 1248 | 2496 | 4992 | 7744 | 13728 |
| this note | **54** | 418 | 712 | 1266 | **2336** | **4434** | 8584 | 16834 |

Through the product lemma, the new values for $m=6,12,13$ also lower the product bounds in some larger dimensions; for example $K(20,0)\le K(12,0)K(8,0)\le 2336\cdot156=364416$, compared with $156^2\cdot 16=389376$.

**Relation to Borsuk numbers.** Tolmachev's Proposition 3.3 gives $b(n)\le1+K(n-1,\mu)$ for admissible $\mu$, in particular for $\mu=0$. Our bounds give $b(7)\le55$, $b(13)\le2337$ and $b(14)\le4435$, which are weaker than the known bounds $b(7)\le45$ [To26] and $b(13)\le2137$, $b(14)\le4067$ [P1]. The interest here is in $K(m,0)$ itself.

# 2. Prior work

The quantity $K(m,\mu)$ and the reduction $b(n)\le1+K(n-1,\mu)$ are from Tolmachev [To26, Definition 3.1 and Proposition 3.3]; with $\mu=0$ and orthants this is Lassak's bound $b(n)\le2^{n-1}+1$ (as stated in [To26]). Tolmachev's configuration $V_m^S$ of [To26, (6.1)] consists of $H$ and the $4(m-1)$ vectors $2(\pm e_i\pm e_m)$; his Proposition 6.2 shows that its normal regions have inner products at least $-\kappa_m$ with $\kappa_m=\max\{0,(m-8)/((m-5)^2+m-1)\}$, which gives $K(7,0)\le88$ and $K(8,0)\le156$, and a positive tolerance for $m\ge9$. Tolmachev's configuration $V^D_{m,\lambda}$ of [To26, (7.1)] consists of $H$ and all $2m(m-1)$ vectors $\lambda(\pm e_i\pm e_j)$; for $\lambda=2$ it is exactly $H\cup R$, and [To26, Proposition 7.2] shows that for $m\ge9$ its normal regions have inner products at least $-\kappa(m,\lambda)$, which is positive for $\lambda=2$. His configuration of Proposition 5.2 adds axis vectors $\pm ae_i$ to $H$. Theorem 2 is the configuration $V^D_{m,2}$ with the axes $\pm3e_i$ added; the new point is that this brings the tolerance to zero for $m\ge9$. Fact (F1) below is the sign-choice argument used in the proofs of [To26, Propositions 5.2 and 7.2], and the half-cube case follows the sign-cone argument of [To26, Lemmas 3.8 and 3.9] in a form adapted to these sites. We read [To26] in version v1 (12 November 2026).

*Search.* On 5 December 2026 we searched the arXiv listings (abstract query "Borsuk" with "sphere", newest first, and the works on Borsuk numbers listed there), Zenodo (phrases "Borsuk", "spherical partition", "nonobtuse", "Tolmachev") and the web for coverings of spheres by sets with nonnegative inner products. We found no bound on $K(6,0)$ below $64$ and no bound on $K(12,0)$ or $K(13,0)$ below the product values in Table 1. On 6 December 2026 we also listed the works citing [To26] in OpenAlex (cited-by count 2): they are [P1] and [P2], both records by the present author, and neither states a bound on $K(6,0)$, $K(12,0)$ or $K(13,0)$. This is a statement about our search, not a claim of priority.

# 3. Proof of Theorem 2

All sites are invariant under coordinate permutations and changes of an even number of signs; for $m\ge3$ this group acts transitively on $H$, on $R$ and on $X$. It suffices to treat the cones of $2e_1+2e_2$, $3e_1$ and $h=(1,\dots,1)$. We use two facts.

**(F1)** For every $x$, $\max_{\varepsilon\in H}\langle x,\varepsilon\rangle\ge\sum_i|x_i|-2\min_i|x_i|$: match the signs of $x$, and if the parity is odd, flip a coordinate of least absolute value.

**(F2) Tail lemma.** Let $0\le p_i\le1$ ($i=1,\dots,k$), $T=\sum p_i$, $d=\min p_i$, and $L\ge0$ with $T-2d\le L$ and $k\ge L+4$. Then $\sum p_i^2\le L$.

*Proof.* Since $d\le T/k$, $T(1-2/k)\le L$, so $T\le Lk/(k-2)$ and $k-T\ge k(k-2-L)/(k-2)\ge2$. As $p_i\ge d$, $\sum p_i(1-p_i)\ge d(k-T)\ge2d$. Hence $\sum p_i^2=T-\sum p_i(1-p_i)\le T-2d\le L$. $\square$

**Root cone of $2e_1+2e_2$.** Let $x$ be in the cone. Comparison with $2e_1-2e_2$ and $-2e_1+2e_2$ gives $x_1,x_2\ge0$; comparison with $2e_1\pm2e_i$ and $2e_2\pm2e_i$ gives $|x_i|\le\min(x_1,x_2)$ for $i\ge3$; comparison with $3e_1$ and $3e_2$ gives $\max(x_1,x_2)\le2\min(x_1,x_2)$. If $\min(x_1,x_2)=0$ then $x=0$. Otherwise scale so that $\min(x_1,x_2)=1$, let $A=\max(x_1,x_2)\in[1,2]$, and put $p_i=|x_i|\le1$ for the $k=m-2$ other coordinates. By (F1), $2(1+A)\ge(1+A+T)-2d$, so $T-2d\le1+A=:L$. Since $k=m-2\ge7\ge L+4$, (F2) gives $\sum_{i\ge3}x_i^2\le1+A\le2A$. Let $y$ be a second vector of the cone, scaled in the same way, and let $B=\max(y_1,y_2)$. On the first two coordinates $\langle x,y\rangle$ is $1+AB$ or $A+B$, and $1+AB-A-B=(A-1)(B-1)\ge0$, so it is at least $A+B$. By Cauchy–Schwarz the remaining coordinates contribute at least $-\sqrt{2A}\sqrt{2B}=-2\sqrt{AB}\ge-(A+B)$. Hence $\langle x,y\rangle\ge0$.

**Axis cone of $3e_1$.** Comparison with $-3e_1$ gives $x_1\ge0$, and comparison with $2e_1\pm2e_i$ gives $3x_1\ge2x_1+2|x_i|$, so $|x_i|\le x_1/2$. If $x_1=0$ then $x=0$; otherwise scale to $x_1=1$ and put $p_i=2|x_i|\le1$ for the $k=m-1$ other coordinates. By (F1) (the least absolute value is attained off the first coordinate), $3\ge1+(T-2d)/2$, so $T-2d\le4$. Since $k=m-1\ge8$, (F2) gives $\sum p_i^2\le4$, i.e. $\sum_{i\ge2}x_i^2\le1$. For two vectors scaled this way, $\langle x,y\rangle\ge1-1=0$.

**Half-cube cone of $h$.** Let $S=\sum_ix_i$. Comparison with $\pm3e_i$ gives $S\ge3|x_i|$. Comparison with the vector $h'$ obtained by flipping the signs of coordinates $i\ne j$ gives $S\ge S-2(x_i+x_j)$, i.e. $x_i+x_j\ge0$. So $x$ has at most one negative coordinate, and if $x_i<0$ then $x_j\ge-x_i$ for all $j\ne i$. Let $x,y$ be in the cone.

- If neither has a negative coordinate, or both have their negative coordinate at the same position, every term of $\sum_l x_ly_l$ is nonnegative.
- If $x\ge0$ and $y_i<0$, scale $y_i=-1$; then $y_l\ge1$ for $l\ne i$ and $\langle x,y\rangle\ge\sum_{l\ne i}x_l-x_i=S-2x_i\ge0$, since $S\ge3x_i$.
- If $x_i<0$ and $y_j<0$ with $i\ne j$, scale $x_i=y_j=-1$ and write $B=x_j\ge1$, $D=y_i\ge1$, and $x_l=1+p_l$, $y_l=1+q_l$ ($p_l,q_l\ge0$) at the $k=m-2$ other positions, with $P=\sum p_l$, $Q=\sum q_l$. Then $\langle x,y\rangle\ge-D-B+k+P+Q$. From $S\ge3x_j$, i.e. $-1+B+k+P\ge3B$, we get $B-P\le k-1-B$; also $B-P\le B$. Hence $B-P\le(k-1)/2$, likewise $D-Q\le(k-1)/2$, and $\langle x,y\rangle\ge k-(k-1)=1$.

This covers all three cone types and proves Theorem 2. $\square$

*Where $m\ge9$ is used.* The root case needs $m-2\ge7$ and the axis case needs $m-1\ge8$. For $m=7$ the axis cone is obtuse (Section 4). For $m=8$ an exact computation finds all cones nonobtuse, but $|V|=256=2^8$ there, so this gives nothing new.

# 4. Verification

The archive contains three verification programs and a mutation test, all in the Python 3 standard library with exact integer and `Fraction` arithmetic, each ending in assertions:

- `verify/check_e6.py` builds the $54$ sites as the two Weyl orbits (of size $27$) of the minuscule weights $\omega_1$ and $\omega_6$ of $E_6$ in Dynkin coordinates (Gram matrix three times the inverse Cartan matrix); the second orbit is the negative of the first. It computes generators of the normal cone of one site from the dominant chamber and their images under the stabilizer, checks that the site is maximal on each generator, and checks that all pairwise products of generators are nonnegative. Symmetry under $W(E_6)\times\{\pm1\}$, which acts transitively on the $54$ sites, reduces the check to one cone.
- `verify/replay_e6_dd.py` was written independently from the statement only. It builds $E_6^*$ as the orthogonal projection of $E_8$ onto the orthogonal complement of an $A_2$ of roots, finds the $54$ projections of norm $4/3$, and for **each** of the $54$ sites computes the extreme rays of its normal cone by an exact double-description method and checks all pairwise products. No symmetry is used.
- `verify/replay_roots_dd.py m` builds the sites of Theorem 2 for a given $m$ and computes, by exact double description, the extreme rays of the cones of $h$, $2e_1+2e_2$ and $3e_1$, and checks their pairwise products. This checks Theorem 2 at that $m$; it does not check the proof for general $m$.

Commands and results of the run from a fresh unzip of the archive (6 December 2026, Apple M5 Max, Python 3.9.6, one process each; times depend on machine load: an earlier run from the same archive on a heavily loaded machine took up to 808 s for $m=9$), with logs in `logs/`:

- `python3 -I verify/check_e6.py`: 54 sites, 403 generators (not all extreme), minimum product 0; exit 0 (0.5 s).
- `python3 -I verify/replay_e6_dd.py`: 16 extreme rays per cone, minimum product 0 over all 54 cones; exit 0 (4.1 s).
- `python3 -I verify/replay_roots_dd.py 9`: cones with 5877, 4804, 13024 extreme rays, minimum product 0; 418 sites; exit 0 (127 s).
- `python3 -I verify/replay_roots_dd.py 8` (outside the theorem): cones with 2990, 1980, 4656 extreme rays, minimum product 0; 256 sites; exit 0 (19 s).
- `python3 -I verify/replay_roots_dd.py 7` (negative control): axis cone obtuse; assertion fails, exit 1 (0.4 s).
- `python3 -I verify/mutate_e6.py` (mutation test): one site deleted in a copy of `replay_e6_dd.py`; an obtuse pair (product $-4$) is found and the nonobtuseness assertion fails, as required; exit 0 (0.3 s).

The two $E_6^*$ programs share no code and construct the lattice in different ways, so Computational result 1 has two independent exact checks.

# 5. Scope and limits

- Theorem 2 for general $m$ rests on the hand proof in Section 3. It was read by an independent referee; specialists have not reviewed it. The exact replay covers only $m=9$.
- We make no claim that any of these bounds is optimal, and none improves a known bound on a Borsuk number.
- Table 1 compares only with the orthant bound and with products of the blocks in [To26]; other constructions may exist that our search did not find.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems (Anthropic Claude, OpenAI ChatGPT, Google Gemini); the author directed the work.

# References

[P1] A. R. Pullagurla, *Explicit upper bounds for Borsuk numbers: $b(6)\le 28$, $b(11)\le 551$, $b(12)\le 1105$, $b(13)\le 2137$, and $b(n)$ for $14\le n\le 24$*, Zenodo (2026), doi:10.5281/zenodo.24734223.

[P2] A. R. Pullagurla, *Exponential rate for spherical polars and constant-width illumination: base $C_* < 1.204$*, Zenodo (2026), doi:10.5281/zenodo.24733815.

[To26] A. Tolmachev, *Novel upper bounds for Borsuk numbers from contact points and spherical partitions*, arXiv:2611.16775v1 (2026).
