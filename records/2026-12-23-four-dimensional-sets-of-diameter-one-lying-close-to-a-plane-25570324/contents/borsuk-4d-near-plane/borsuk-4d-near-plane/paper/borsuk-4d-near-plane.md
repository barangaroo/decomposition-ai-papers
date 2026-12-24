---
title: "Four-dimensional sets of diameter one lying close to a plane split into five smaller pieces: partial cases of Borsuk's problem (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI: 10.5281/zenodo.25570324 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usetikzlibrary{shapes.geometric}
 - \setlength{\emergencystretch}{2em}
 - \newcommand{\R}{\mathbb R}
---

## Abstract

Borsuk's problem in dimension four asks whether every bounded set in $\R^4$ of diameter $1$ is a union of five sets of diameter less than $1$. This is open; the best general bound is six. We prove five pieces for two classes of sets that lie close to a two-dimensional plane, with no condition on the circumradius. (1) If every point of the set is within distance $1607/4000=0.40175$ of some affine two-plane, five pieces suffice. This follows by projecting to the plane and using a five-part cover of planar sets of diameter $1$ by sets of diameter below $5953/10000$, a bound proved by Tolmachev and Protasov and listed by Tolmachev, Protasov and Voronov. We reprove that planar bound in exact arithmetic by a complete case reduction and two independent programs. (2) If the closure of the set contains three points at mutual distance $1$, and the whole set is within $11/25$ of the plane of those points, five pieces suffice. The proof is an exact certificate: five affine functions split a convex body containing the set, and Lagrangian bounds on $1817$ boxes of directions show that every cell has diameter below $1$. Three programs check the certificate with rational and integer arithmetic. The distance $11/25$ exceeds $(1+\sqrt5)/8\approx0.40451$, beyond which the lifting estimate used for (1), $\sqrt{d^2+4t^2}$ with $d$ the diameter of the planar pieces, cannot be below $1$. We also show that the product of a regular hexagon of width $1$ with a disc of radius $t$ is a union of five sets of diameter less than $1$ for $t<0.391337$, and is not for $t\ge1/\sqrt6\approx0.40825$. Whether every bounded set in $\R^4$ splits into five smaller pieces remains open; these are partial cases. This preprint has not been peer reviewed.

## 1. Introduction and prior work

For a bounded set $K\subset\R^4$ of positive diameter, Borsuk's question asks for a partition of $K$ into at most five sets of strictly smaller diameter. The vertices of a regular four-simplex show that five can be needed. Chalmers [2, Theorem 1] and, independently, Tolmachev [3] proved that six always suffice. Whether five always suffice is open. Xiang [4, Theorem 1.1] states five parts when the squared circumradius $r$ of a diameter-one set satisfies $r\le0.30922$ or $r\ge0.36635$ (an unreviewed record). Our earlier record [5] proves five parts for $r\le773/2500$ and gives, in its Theorem 4, the inequality $(k+1)R^2+\operatorname{dist}(c,L)^2\le\rho^2+kD^2/2$ for a compact set of diameter $D$ and circumradius $R$ within distance $\rho$ of a $k$-flat $L$, where $c$ is the circumcentre.

This note treats sets of diameter one that lie close to a two-dimensional affine plane. For such a set, [5, Theorem 4] with $k=2$ bounds the squared circumradius only by $(1+t^2)/3$, and every planar set of diameter $1$ satisfies the hypothesis with any $t$, whatever its squared circumradius in $[1/4,1/3]$. So the radius results above do not cover these classes. Theorem 1 is a short consequence of a planar covering bound: if each planar set of diameter at most $1$ is covered by five sets of diameter at most $d$, then a set within $t$ of a plane splits into five sets of diameter at most $\sqrt{d^2+4t^2}$. Tolmachev, Protasov and Voronov [1, Table 1] list $0.5877$ and $0.5953$ as the previously known lower and upper bounds for this planar constant $d_5$, to four decimal places. The upper bound is proved by Tolmachev and Protasov [8, Table 1], improving $0.6020$, with a universal covering system of five sets $\Omega_{6,2}$, $\Omega_{6,1.1}$, $\Omega_{6,1.2.1}$, $\Omega_{6,1.2.2}$, $\Omega_{6,1.2.3}$; their partitions are published as data [6], which contains partitions of four of these sets. We do not rely on the four-decimal value: Lemma 6 reproves an upper bound below $5953/10000$ by an exact case reduction that uses those four sets and, in place of $\Omega_{6,1.2.2}$, a case of our own, with fans recomputed in exact arithmetic. The lifting estimate of Theorem 1 cannot reach beyond $(1+\sqrt5)/8\approx0.40451$ (Remark 1). Theorem 2 passes it for sets whose closure contains a unit equilateral triangle, measured from the plane of the triangle.

**Search statement.** On 23 December 2026 we searched arXiv (the listing of all titles and abstracts matching "Borsuk" from September to December 2026; the arXiv API was rate limited that day), OpenAlex with Semantic Scholar fallback for works citing [1], [2] and [3], TheoremSearch, zbMATH Open (three of five queries answered; two returned server errors), Zenodo, GitHub repositories and the web, for Borsuk partitions of four-dimensional sets near a plane, sets containing an equilateral triangle, thin sets and planar five-part covers. We also read the summary files of the public notes on the four-dimensional problem in the repository Sager611/riemann at commit 56a9a3bf72 [7], which treat contact configurations, spherical sets and slabs about a hyperplane. We found no earlier statement of Theorem 2, Theorem 1 or Propositions 3 and 4. Theorem 1 is an immediate consequence of the planar bound listed in [1]. This is not a claim of priority.

Figure 1 shows the hexagon split of Proposition 3 and all thresholds on one axis. Table 1 places the results among known ones.

\begin{figure}[htbp]
\centering
\begin{tikzpicture}[font=\scriptsize]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Left: the five closed pieces of the regular hexagon of width $1$ used in Proposition 3, drawn from the exact rational vertices checked by \texttt{verify/hexagon\_replay.py} (generated by \texttt{paper/figures/make\_fig1.py}). Each piece has diameter at most $\sqrt{D}\approx0.6224$, $D=0.387420$. Right: the thicknesses $t$ in this note. Five pieces suffice for every diameter-one set within $t$ of a plane up to $0.40175$ (Theorem 1), and within $11/25$ of the plane of a unit triangle in its closure (Theorem 2). The hexagon times a disc of radius $t$ has a five-piece cover for $t<\sqrt{1-D}/2\approx0.391337$ and none from $0.40825$ on. The lifting estimate of Theorem 1 cannot reach beyond $0.40451$.}
\end{figure}

| Source | Setting | Statement |
|---|---|---|
| Chalmers [2, Thm. 1]; Tolmachev [3] | every bounded set in $\R^4$ | six parts suffice |
| Xiang [4, Thm. 1.1], unreviewed | diameter $1$, squared circumradius $r\le0.30922$ or $r\ge0.36635$ | five parts |
| Our earlier record [5, Thm. 1] | diameter $1$, $r\le773/2500$ | five parts |
| Tolmachev, Protasov [8, Table 1]; listed in [1, Table 1] | planar sets of diameter $1$ | five sets of diameter $0.5953$ suffice ([8], improving $0.6020$), $0.5877$ is needed (four decimals) |
| Lemma 6 (here) | planar sets of diameter at most $1$ | five sets of diameter below $0.595215$ (exact reconstruction) |
| Theorem 1 (here) | within $1607/4000$ of some affine two-plane, any $r$ | five parts |
| Theorem 2 (here) | unit triangle in the closure, within $11/25$ of its plane, any $r$ | five parts |
| Propositions 3, 4 (here) | hexagon of width $1$ times a disc of radius $t$ | five pieces for $t<\sqrt{1-D}/2\approx0.391337$; impossible for $t\ge1/\sqrt6$ |

: Results on five-part partitions in $\R^4$ and the planar constant used here. "Five parts" means a partition into at most five sets of diameter less than $1$. The hexagon product has diameter greater than $1$, so Proposition 4 is no counterexample to Borsuk's question.

## 2. Results

Throughout, a *split into five smaller pieces* of a set $K$ of diameter $1$ is a partition of $K$ into at most five sets, each of diameter less than $1$.

**Theorem 1.** Let $K\subset\R^4$ have diameter $1$. If some affine two-plane has every point of $K$ within distance $1607/4000$ of it, then $K$ splits into five smaller pieces. Every piece has diameter at most $\sqrt{49999717/50000000}$.

**Theorem 2 (computer-assisted).** Let $K\subset\R^4$ have diameter $1$, and suppose its closure contains three points at mutual distance $1$. If every point of $K$ is within distance $11/25$ of the plane through those three points, then $K$ splits into five smaller pieces. Every piece has diameter less than $\sqrt{0.999996}$.

The sets in Theorem 2 have squared circumradius between $1/3$, that of the unit triangle, and $2/5$, the bound $R^2\le nD^2/(2(n+1))$ of Jung's theorem in $\R^n$ for $n=4$ (as stated in [5, §1]); so Theorem 2 includes sets in the window $0.30922<r<0.36635$ left by the radius results above.

**Proposition 3 (computer-assisted).** Let $H$ be a regular hexagon of width $1$ in a two-plane of $\R^4$ and $B_t$ the closed disc of radius $t$ about the origin in the orthogonal plane. For $t<\sqrt{1-D}/2\approx0.391337$, where $D=225523632237427/582116479702572\approx0.387420$, the product $H\times B_t$ is the union of five closed sets of diameter less than $1$. At $t=391/1000$ their squared diameters are at most $36343864398191414983/36382279981410750000\approx0.998944$.

**Proposition 4.** For $t\ge1/\sqrt6$ the product $H\times B_t$ is not a union of five sets of diameter less than $1$.

Proposition 3 with Lemma 5 below gives Theorem 1 at thickness $391/1000$ without Lemma 6. Proposition 4 shows that a proof of Theorem 1 beyond $1/\sqrt6$ must use the diameter of the projection, not only its containment in the hexagon.

**Remark 1 (limit of the lifting estimate).** The proof of Theorem 1 covers the projection by five sets of diameter at most $d$ and bounds the diameter of each lifted piece by $\sqrt{d^2+4t^2}$, since two points over the same planar piece can differ by $2t$ in the orthogonal plane. This bound is below $1$ only if $d^2+4t^2<1$. For the circle of diameter $1$, a set of diameter less than $\sin(\pi/5)$ meets it in an arc of angular length less than $2\pi/5$, so five such sets do not cover it and $d\ge\sin(\pi/5)$. Since $\sin^2(\pi/5)=(5-\sqrt5)/8$ and $4\big((1+\sqrt5)/8\big)^2=(3+\sqrt5)/8$, the lifting estimate is below $1$ only for $t<(1+\sqrt5)/8\approx0.40451$, whatever planar cover is used. This limits the method of proof of Theorem 1; it does not give a set within that distance of a plane that fails to split, and it does not exclude covers of the projection whose lifted pieces are bounded in another way. Theorem 2 reaches $11/25$ by working with the four-dimensional body.

## 3. Proofs

| Step | Statement | Used in | Proof |
|---|---|---|---|
| Lemma 5 | the projection lies in a regular hexagon of width $1$ | Theorem 1, Proposition 3 | §3.1, on paper |
| Lemma 6 | five-part planar cover, diameters below $0.595215$ | Theorem 1 | §3.2, case reduction on paper; $0.595215$ by `planar_fans.py`, the weaker $0.5953$ also by `planar_outer.py` |
| Lifting | $d^2+4t^2<1$ gives five pieces in $\R^4$ | Theorem 1, Proposition 3 | §3.3 |
| Hexagon split | five rational polygons, squared diameters at most $D$ | Proposition 3 | §3.4, two exact programs |
| Twelve points | at most two in a set of diameter less than $1$ | Proposition 4 | §3.5, on paper, one program |
| Certificate | five affine scores and Lagrangian width bounds | Theorem 2 | §3.6, three exact programs |

: Map of the proofs.

### 3.1 A regular hexagon containing the projection

**Lemma 5.** Let $Y\subset\R^2$ be nonempty with diameter at most $1$. Then $Y$ lies in a regular hexagon of width $1$.

This is Pál's universal cover, as cited in [1, Definition 1 and reference 20]; we did not read Pál's paper and give a proof. Let $h(n)=\sup_{y\in Y}\langle y,n\rangle$ for unit vectors $n$. It is continuous, and $h(n)+h(-n)\le1$. Write $n_\theta$ for the unit vector at angle $\theta$, $m(\theta)=(h(n_\theta)-h(-n_\theta))/2$, so $m(\theta+\pi)=-m(\theta)$, and $g(\theta)=m(\theta)-m(\theta+\pi/3)+m(\theta+2\pi/3)$. Then $g(\theta+\pi/3)=-g(\theta)$, so $g$ has a zero $\theta$. Since $n_\theta+n_{\theta+2\pi/3}=n_{\theta+\pi/3}$, the point $o$ with $\langle o,n_\theta\rangle=m(\theta)$ and $\langle o,n_{\theta+2\pi/3}\rangle=m(\theta+2\pi/3)$ also has $\langle o,n_{\theta+\pi/3}\rangle=m(\theta+\pi/3)$. For each of the three directions $n$, with $m$ the corresponding value, every $y\in Y$ satisfies $\langle y-o,n\rangle\le h(n)-m=(h(n)+h(-n))/2\le\tfrac12$ and $\langle y-o,n\rangle\ge-h(-n)-m=-(h(n)+h(-n))/2\ge-\tfrac12$. So $Y$ lies in the intersection of three strips of width $1$ centred at $o$ with normals at mutual angles $\pi/3$, which is a regular hexagon of width $1$. $\square$

After a rotation and translation the hexagon is $H=\{(x,y):|y|\le\tfrac12,\ \sqrt3|x|+|y|\le1\}$, with side normals at angles $30^\circ+60^\circ j$. In the coordinates $(u,v)=(\sqrt3x,y)$ it is $\{2|v|\le1,\ |u|+|v|\le1\}$, and the squared distance is $(\Delta u)^2/3+(\Delta v)^2$.

### 3.2 The planar five-part bound

**Lemma 6 (computer-assisted).** Every planar set of diameter at most $1$ is covered by five closed convex polygons of diameter less than $0.595215$.

The bound $0.5953$ is proved by Tolmachev and Protasov [8, Table 1] (improving $0.6020$) and listed in [1, Table 1], to four decimal places. Their universal covering system consists of the five sets $\Omega_{6,2}$, $\Omega_{6,1.1}$, $\Omega_{6,1.2.1}$, $\Omega_{6,1.2.2}$, $\Omega_{6,1.2.3}$ drawn in [8, Fig. 1], and their partitions are in [6]. The repository [6] has partitions of four of them, in the files `d5_omega6_2.json`, `d5_omega6_11.json`, `d5_omega6_121.json` and `d5_omega6_123.json`; these are our cases 2, 11, 121 and 123, with the same directions, tilt $\delta$ and $477/523$ split. There is no published partition of $\Omega_{6,1.2.2}$, and [8] gives no coordinates for it. Our extra case takes its place in the reduction below. Judging only from [8, Fig. 1], $\Omega_{6,1.2.2}$ has straight cuts at two opposite vertices and one tilted cut at each of the other four, while our extra case has straight cuts at three alternate vertices and two tilted cuts at each of the other three; so the two do not appear to coincide. [8] does not state its case reduction, so we have not determined how $\Omega_{6,1.2.2}$ is used there, and we do not claim a gap in the original work. The cuts were recomputed in exact arithmetic.

*Reduction.* Let $Y$ be the set, placed in $H$ by Lemma 5, with $h$ its support function as above; angles are in degrees. Put $r=619393/10^7$ and $(\cos\delta,\sin\delta)=\big((1-r^2)/(1+r^2),\,2r/(1+r^2)\big)$, so $\delta\approx7.089^\circ$, and $A=\{60,180,300\}$. Each row of the next table is the intersection of $H$ with the half-planes $\langle y,n_\alpha\rangle\le s_\alpha$ for the listed directions $\alpha$, with $s_\alpha=1/2$ unless another value is given.

| Case | Directions with $s_\alpha=1/2$ | Other values |
|---|---|---|
| 2 | $120,180,240$ | none |
| 11 | $60,300$ | $s_{180}=477/1000$ |
| 121 | $A$ and $60+\delta,\ 300-\delta$ | $s_0=523/1000$ |
| 123 | $A$ and $240+\delta,\ 300-\delta$ | $s_0=523/1000$ |
| extra | $A$ and $120j\pm\delta$ for $j=0,1,2$ | none |

We show that some symmetry of the hexagon (rotations by multiples of $60^\circ$ and reflections) takes $Y$ into one of the five polygons. For every direction $\alpha$, $h(\alpha)+h(\alpha+180)\le1$, so in each opposite pair one support is at most $1/2$. Choose one such direction from each of the pairs $\{0,180\},\{60,240\},\{120,300\}$. Of the eight choices, six are three consecutive multiples of $60$, and a symmetry takes them to $\{120,180,240\}$: case 2. The other two are alternating triples; after a rotation by $60$ if needed the chosen directions are $A$. If some support in $A$ is at most $477/1000$, a rotation by a multiple of $120$ (which preserves $A$) moves that direction to $180$: case 11. Otherwise all supports in $A$ exceed $477/1000$, so the supports at $0,120,240$ are below $523/1000$. Now test the six directions $120j\pm(60+\delta)$. If one of them has support at most $1/2$, a rotation by a multiple of $120$ followed if necessary by the reflection in the $0^\circ$ axis moves it to $300-\delta$; these symmetries preserve $A$ and $\{0,120,240\}$. If then the support at $60+\delta$ is at most $1/2$ we are in case 121; if not, the support at the opposite direction $240+\delta$ is below $1/2$: case 123. If all six tests fail, the six opposite directions, which are $120j\pm\delta$, have supports below $1/2$: the extra case. Cases 2, 11, 121 and 123 are the four sets of [8] with partitions in [6]; the extra case is ours and replaces $\Omega_{6,1.2.2}$ of [8]. All steps use suprema, so $Y$ need not be closed.

*Fans.* Each polygon contains the origin in its interior. Five points on its boundary, given in `verify/planar_fans.py` as fractions along the edges, cut it into five closed sectors at the origin. Each sector lies in the convex hull of the origin, its two cut points and the polygon vertices between them; the five hulls are the covering polygons, and the diameter of each is the largest distance between two of these points. The first program, `verify/planar_fans.py`, works in exact arithmetic in $\mathbb Q(\sqrt3)$: it finds the vertices of each polygon from all pairs of supporting lines, checks that the sectors cover the polygon by comparing areas, and compares all distances between the points spanning each sector. The largest diameter is below $0.595215$; this value is checked by this program only. The second program, `verify/planar_outer.py`, shares no code with the first. It enumerates all $2^{12}=4096$ outcomes of the twelve support tests above, including outcomes that may be geometrically impossible, and checks that each is covered by one of the five rows after a symmetry. It then encloses $\sqrt3$ between $1.73205080$ and $1.73205081$, replaces each polygon by a slightly larger rational polygon (every offset increased by $2\cdot10^{-6}$), cuts it by five integer rays into sectors whose areas sum to the whole, and bounds every sector's squared diameter in rational arithmetic. All five cases stay below $0.5953^2$, so the second program confirms the weaker bound $0.5953$ used in Theorem 1. $\square$

### 3.3 Proof of Theorem 1

Translate the plane to pass through the origin and write points of $\R^4$ as $(y,z)$ with $y$ in the plane and $z$ orthogonal to it, so $|z|\le1607/4000$ on $K$. The projection $Y$ of $K$ has diameter at most $1$. By Lemma 6 it is covered by closed sets $C_1,\dots,C_5$ of diameter less than $0.5953$. Put $K_i=\{(y,z)\in K:y\in C_i,\ y\notin C_j\text{ for }j<i\}$. These sets partition $K$, and two points of one $K_i$ satisfy $|y-y'|^2+|z-z'|^2<0.5953^2+(2\cdot1607/4000)^2=49999717/50000000$. $\square$

### 3.4 Proof of Proposition 3

In the coordinates $(u,v)$ of §3.1, the file `verify/data/hexagon_walls.json` gives five integer rows $(a_i,b_i,c_i)$ and the scores $a_i+b_iu+c_iv$. Piece $i$ is the closed set of points of $H$ where score $i$ is largest; the five pieces cover $H$. Each is a convex polygon, and its diameter is the largest distance between two of its vertices. `verify/hexagon_split.py` computes the vertices exactly in two ways, by clipping and by solving all pairs of boundary lines, and finds the largest squared vertex distance $D=225523632237427/582116479702572$. `verify/hexagon_replay.py` checks the same split from a separate table of $14$ rational vertices: each of the five vertex cycles is strictly convex, each vertex lies in $H$ and maximises its own score, and the areas sum to $3/2$, the area of $H$, so the five closed polygons cover $H$. Two points of $H\times B_t$ over the same piece have squared distance at most $D+4t^2$, which is less than $1$ for $t<\sqrt{1-D}/2$; at $t=391/1000$ it is $36343864398191414983/36382279981410750000$. Taking each piece times $B_t$ gives five closed sets. $\square$

### 3.5 Proof of Proposition 4

Let $p_0,\dots,p_5$ be the vertices of $H$ in cyclic order and $e$ a unit vector orthogonal to the plane of $H$. For $t\ge1/\sqrt6$ the twelve points $p_i\pm e/\sqrt6$ lie in $H\times B_t$. The squared distance between $p_i$ and $p_j$ is $0,1/3,1,4/3$ for index gaps $0,1,2,3$. Let $S$ be a set of diameter less than $1$. Points over non-adjacent vertices are at distance at least $1$, so the vertices under points of $S$ are pairwise equal or adjacent; since no three vertices of a hexagon are pairwise adjacent, there are at most two of them. Points over adjacent vertices at opposite heights have squared distance $1/3+4/6=1$. So if $S$ uses two vertices, all its points have the same height and $S$ holds at most one point over each vertex; if it uses one vertex, it holds at most the two points over it. In both cases $S$ contains at most two of the twelve points, and five such sets contain at most ten. `verify/product_obstruction.py` checks all $220$ triples. $\square$

### 3.6 Proof of Theorem 2

Replace $K$ by its closure; distances do not increase and the distance bound to the plane is preserved. Place the three points at $p_0,p_1,p_2$, centred at the origin in the first two coordinates, and let $z=(z_1,z_2)$ be the last two coordinates. In the scaled coordinates $u(x)=(\sqrt3x_1,x_2,z_1,z_2)$ the points are $(1,0,0,0)$, $(-\tfrac12,\tfrac12,0,0)$ and $(-\tfrac12,-\tfrac12,0,0)$. Since $K$ has diameter $1$ and contains the $p_i$, it lies in the convex body
$$T=\{x:|x-p_i|\le1\ (i=0,1,2),\ |z|\le 11/25\}.$$
The certificate `verify/data/triangle_cert.json` gives five integer rows $W_c$ and the affine scores $f_c(x)=W_c\cdot(1,u(x))/1000$. The closed cells $C_c=\{x\in T:f_c(x)\ge f_k(x)\text{ for all }k\}$ cover $T$; it suffices that each has diameter less than $1$, and points on common walls are assigned to the cell of least index.

*Directions.* Give vectors the inner product $\langle v,w\rangle_D=3v_0w_0+v_1w_1+v_2w_2+v_3w_3$. For $x\ne y$ put $e=\operatorname{diag}(1/\sqrt3,1,1,1)(x-y)$. Then $\|e\|_D=|x-y|$ and $\langle w,e\rangle_D=w\cdot(u(x)-u(y))$ for every $w$. After exchanging $x$ and $y$ if necessary, $e$ is a positive multiple of a vector whose largest coordinate in absolute value equals $+1$, so its direction lies on one of the four cube faces $\{v_f=1,\ |v_j|\le1\}$. The certificate divides these faces into $1817$ dyadic boxes. For a box with centre $w$ let $\kappa^2=\min_b\langle w,b\rangle_D^2/\|b\|_D^2$ over its eight corners $b$, all of which have $\langle w,b\rangle_D>0$. The set $\{v:\langle w,v\rangle_D\ge\kappa\|v\|_D\}$ is a convex cone containing the corners, so it contains every direction in the box. Hence, for $x,y$ in one cell with direction in this box,
$$\kappa\,|x-y|\le w\cdot(u(x)-u(y))\le \max_{C_c}w\cdot u+\max_{C_c}(-w)\cdot u .$$

*Width bounds.* On $C_c$ the functions $1-|x-p_i|^2$ ($i=0,1,2$), $(11/25)^2-|z|^2$ and $f_c-f_k$ ($k\ne c$) are nonnegative. For nonnegative multipliers, $w\cdot u$ plus their weighted sum is at least $w\cdot u$ on $C_c$; it is a quadratic with no mixed terms and a negative definite quadratic part when the ball multipliers have positive sum, so its maximum over $\R^4$ is explicit. The certificate lists the multipliers (to the first ball multiplier the checkers add $10^{-6}$, which keeps the quadratic part definite). In every one of the $1817\times5$ pairs of box and cell, the sum $h$ of the two bounds satisfies $h<\kappa$, so $|x-y|<1$; the largest value of $h^2/\kappa^2$ over the pairs with $h>0$ is $0.99999517043813\ldots<0.999996$. The cells are compact, so their diameters are less than $1$. $\square$

## 4. Verification

From the unpacked directory run, with Python 3.10 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 triangle_check.py data/triangle_cert.json
    python3 triangle_check2.py data/triangle_cert.json
    python3 triangle_replay.py
    python3 hexagon_split.py
    python3 hexagon_replay.py
    python3 product_obstruction.py
    python3 planar_fans.py
    python3 planar_outer.py
    python3 stress.py

All programs together took about ten seconds on an Apple M5 Max with Python 3.15.3, one process; `logs/` holds the output of a run from a fresh unzip of the archive.

- *Theorem 2.* `triangle_check.py` checks with fractions that the boxes are dyadic, pairwise disjoint and fill the four faces by volume, evaluates the explicit maximum of each Lagrangian bound and compares $h$ with $\kappa$ for all $1817\times5$ pairs. `triangle_check2.py` uses no bound formula from the first program: it checks coverage by descending the dyadic tree, and for each pair builds the $5\times5$ matrix of $t-w\cdot u$ minus the weighted constraints and tests positive semidefiniteness by exact elimination. `triangle_replay.py` imports neither: it pins the certificate's SHA-256 digest, paints the faces on an atomic $16^3$ grid, recovers each Lagrangian from integer evaluations at nine points, and performs $72680$ corner tests in integer arithmetic. It prints the exact maximum ratio quoted in §3.6. All three read the same multipliers.
- *Proposition 3.* `hexagon_split.py` and `hexagon_replay.py` as in §3.4.
- *Proposition 4.* `product_obstruction.py`; `stress.py` recomputes the twelve-point check from coordinates.
- *Lemma 6 and Theorem 1.* `planar_fans.py` and `planar_outer.py` as in §3.2.
- *Stress file.* `stress.py` runs every program, compares the outputs where two programs check the same statement, tests boundary cases (thickness $391/1000$ passes and $392/1000$ fails for Proposition 3; $1607/4000$ passes and $402/1000$ fails for Theorem 1; the classical three-piece split of the hexagon, with squared diameter $3/4$), and requires rejection of $30$ mutations: two thicker bodies ($441/1000$, which shows the certificate has little slack, and $54/100$), a dropped box, a moved wall, a negative multiplier, malformed face labels and a short wall row for both triangle checkers, a changed certificate for the digest-pinned replay, moved walls and thicker bodies for the hexagon split, the height $39/100$ for the twelve points, and a moved cut, a thicker body and a dropped case for the planar programs. Every program refuses to run under `python3 -O`.

The programs check the finite inequalities. They do not check the geometric reductions written in prose: Lemma 5, the case reduction of Lemma 6, the lifting step, the cone argument and the Lagrangian inequality of §3.6, and the counting in §3.5.

## 5. Scope and limits

- The general question, whether every bounded set in $\R^4$ splits into five smaller pieces, is not decided. Theorems 1 and 2 assume that the set lies close to a plane, and Theorem 2 also assumes a unit equilateral triangle in the closure and measures distance from its plane. We do not know which sets that could fail to split, if any, satisfy these hypotheses.
- The thicknesses are not claimed to be optimal. Remark 1 limits only the lifting estimate used for Theorem 1; Proposition 4 limits only covers of the whole hexagon product.
- Theorem 1 is an immediate consequence of the planar constant listed in [1]; the bound $0.5953$ is proved in [8]. Our contribution there is the exact reconstruction in Lemma 6, which uses four of the five covering sets of [8] (with the partitions of [6]) and replaces the fifth, $\Omega_{6,1.2.2}$, by a case of our own; we did not determine whether the two coincide, and from [8, Fig. 1] they appear to differ. We did not read Pál's paper; Lemma 5 is proved here.
- Xiang's record [4] is unreviewed and is cited for context only; nothing here depends on it.
- The proofs on paper were checked by AI referees, not peer reviewed. The computational steps are checked by two or three programs each, except the twelve-point count of Proposition 4, which is short enough to check by hand and is recomputed in the stress file.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

[1] A. D. Tolmachev, D. S. Protasov, V. A. Voronov. Coverings of planar and three-dimensional sets with subsets of smaller diameter. arXiv:2210.12394v1 (2022). Read: Section 1, Definition 1, Table 1, references.

[2] L. R. Chalmers. The four-dimensional Borsuk number is five or six. arXiv:2611.17375v1 (2026). Read: Theorem 1 in the TeX source.

[3] A. Tolmachev. Novel upper bounds for Borsuk numbers from contact points and spherical partitions. arXiv:2611.16775v1 (2026). Read: abstract.

[4] C. Xiang. Five-part Borsuk partitions in four dimensions at small and large circumradius. Zenodo (2026), doi:10.5281/zenodo.25246007. Read: Theorem 1.1 of the record.

[5] A. R. Pullagurla. Five-part Borsuk partitions in $\R^4$ for squared circumradius $\le 773/2500$, and further five-part criteria (computer-assisted). Zenodo (2026), doi:10.5281/zenodo.24829824. Theorems 1 and 4.

[6] D. Protasov, A. Tolmachev. GitHub repository vosatorp/partitions, <https://github.com/Vosatorp/Partitions> (reference 21 of [1]). The four five-part layout files and the checker were read on 22 December 2026; their SHA-256 digests are in the search log of the archive.

[7] Public notes on Borsuk's problem by the GitHub user Sager611, repository Sager611/riemann, folder Borsuk, commit 56a9a3bf72 (full hash in the search log of the archive), <https://github.com/Sager611/riemann>, read on 23 December 2026.

[8] A. D. Tolmachev, D. S. Protasov. O pokrytii ploskikh mnozhestv [On covering planar sets], in Russian. Doklady Rossiiskoi Akademii Nauk. Matematika, Informatika, Protsessy Upravleniya 499 (2021), 44–48, doi:10.31857/S2686954321040147. English translation: Covering planar sets, Doklady Mathematics 104 (2021), 196–199, doi:10.1134/S1064562421040141 (reference 19 of [1]). Read: Table 1 and Fig. 1 of the Russian original.
