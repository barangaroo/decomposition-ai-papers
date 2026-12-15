---
title: "Five-part Borsuk partitions in $\\mathbb{R}^4$ for squared circumradius at most $773/2500$, and further five-part criteria (computer-assisted)"
author: "Aditya Reddy Pullagurla"
date: "Independent researcher, Sydney, Australia · ORCID 0009-0005-2870-4637 · 2026-12-05 · Zenodo record 24829824 · Preprint, not peer reviewed"
geometry: margin=2.3cm
fontsize: 10pt
header-includes:
  - \usepackage[htt]{hyphenat}
  - \sloppy
---

# Abstract

Let $K \subset \mathbb{R}^4$ be a bounded set of diameter $1$. **Theorem 1:** if $K$ lies in a closed ball of squared radius $r \le 773/2500 = 0.3092$, then $K$ can be partitioned into $5$ sets of diameter strictly less than $1$. The partition is a regular-simplex cone partition in a suitably chosen orientation $g \in \mathrm{SO}(4)$; we show that the bad orientations have Haar measure less than $1$, through a three-phase exclusion along one-parameter rotation fibres. The resulting finite inequality over a $12$-dimensional box is certified by an exact-integer certificate of $61{,}003$ tree nodes, accepted by three separately written verifiers (two in C99 integer arithmetic, one in standard-library Python). The analytic reductions are proved in the text and are not formalised.

The paper also proves five-part partitions for further classes of sets in $\mathbb{R}^4$, each with its own hypothesis: (i) for a compact set of diameter $D$ within distance $\rho$ of a $k$-flat $L$, $(k+1)R^2 + \mathrm{dist}(c, L)^2 \le \rho^2 + kD^2/2$, where $R$ and $c$ are the circumradius and circumcentre (Theorem 4, a proof), so a diameter-$1$ set in a cylinder of radius $1/2$ has $R^2 \le 3/8$; every such set in $\mathbb{R}^4$ with $R^2 = 3/8$ is covered by five balls of squared radius at most $24999/100000$ (Theorem 5, computer-assisted, two independent programs); (ii) every diameter-$1$ set containing the ten edge midpoints of a regular $4$-simplex (scaled to diameter $1$) splits into five parts of diameter $< 39/40$ (Theorem 7); (iii) every bounded diameter-$1$ set whose circumsphere carries five contacts forming a regular $4$-simplex and whose squared circumradius is at least $8/25$ splits into five parts (Corollary 8, a consequence of Theorem 11 with a second, separate proof); (iv) two criteria for five points in the closed convex hull (Theorems 10, 11); (v) in every placement of a topologically $6$-chromatic graph in $\mathbb{R}^4$ with all points at mutual distance at most $1$, some edge has length at most $\sqrt{2/3}$, and this is sharp (Theorem 12, a proof); (vi) a sharp bound on the third-largest radius of the smallest enclosing ball after deleting one point (Proposition 13, a proof). For all bounded sets in $\mathbb{R}^4$ the strongest published bound is $b_4 \le 6$ (Chalmers, arXiv:2611.17375v1; Tolmachev, arXiv:2611.16775v1). Whether $b_4 = 5$ remains open; none of the results here decides it. This is a preprint and has not been peer reviewed.

# 1. Introduction and prior work

Borsuk (1933) asked whether every bounded set in $\mathbb{R}^n$ of diameter $1$ can be partitioned into $n+1$ sets of smaller diameter. Write $b_n$ for the least number of parts that always suffices. Kahn and Kalai (1993) showed that $b_n > n+1$ in high dimensions. In $\mathbb{R}^4$ the regular simplex gives $b_4 \ge 5$. Upper bounds for $\mathbb{R}^4$: Lassak (1982) gave $b_4 \le 9$; Tolmachev and Voronov (arXiv:2605.19068v1) gave $b_4 \le 8$; Arman, Bondarenko, Prymak and Radchenko (arXiv:2610.39078v1, Theorem 1) gave $b_4 \le 7$; Chalmers (arXiv:2611.17375v1, Theorem 1, with a Lean formalisation in doi:10.5281/zenodo.23966881) and Tolmachev (arXiv:2611.16775v1, Theorem 1) gave $b_4 \le 6$. Whether $b_4 = 5$ is open.

All of these 2026 proofs split by the squared circumradius $r = R(K)^2$ of the set, which lies in $[1/4, 2/5]$ for diameter-$1$ sets in $\mathbb{R}^4$ (the upper bound is Jung's theorem, Jung 1901). At small circumradius, Arman, Bondarenko, Prymak and Radchenko (arXiv:2610.39078v1, Proposition 5) cover the whole circumball by seven balls of smaller diameter when $r \le 299/1000$, and Chalmers (arXiv:2611.17375v1, Proposition 3) partitions the whole ball into six sets when $r \le 153/500$. Neither gives five parts.

**Five parts at small circumradius.** A single fixed regular-simplex cone partition gives five parts when $r < 3/10$ (Remark 1 below). We did not find this elementary bound stated in a citable source. An online problem summary (ProofAtlas, "Borsuk problem in four dimensions", page read on 2026-12-04) lists items titled "Closed low-circumradius threshold", "Nonexplicit strip above 3/10", "Contained regular 4-simplex" and "Robust near-tetrahedron" without statements, constants or sources, so we cannot compare with them.

**Five parts at large circumradius** (for context; not used here). Five-part results for large $r$ have been posted as unreviewed Zenodo records: $r \ge 197/500$ and $r \ge 97/250$ (Yu, doi:10.5281/zenodo.24700352 and doi:10.5281/zenodo.24773425) and $r \ge 123/320$ (Garman, doi:10.5281/zenodo.24679029). The ProofAtlas page cited above also lists a "directed-interval high-radius endpoint": five parts for squared circumradius $r \ge 303/800$, marked there as source-reported and as relying on floating-point interval computations, with no author or source identified (page read on 2026-12-05). None of these concerns small $r$.

**Other restricted classes.** Khalimonchik (doi:10.5281/zenodo.24351558, unreviewed) states five parts for four-dimensional convex bodies symmetric with respect to a hyperplane; that hypothesis differs from the cylinder hypothesis of Theorems 4 and 5. The contact-covariance bound used in Theorem 4 is Lemma 6 of Arman, Bondarenko, Prymak and Radchenko (arXiv:2610.39078v1), stated there for five contacts in $\mathbb{R}^4$; we give its proof for any number of contacts and any dimension. The graph-width statement of Theorem 12 uses the box complex and the notion of topological $t$-chromaticity of Simonyi, Tardos and Vrećica (arXiv:math/0502452v2, Definitions 2 and 4); for $G = K_{d+2}$ it is the case covered by Schütte's distance-ratio theorem (Schütte 1963, as stated in Theorem 1 of Swanepoel, arXiv:1304.7033v2; we did not read Schütte's paper), and our proof (a Radon-type partition followed by a variance bound) follows the method of Bárány's proof of Schütte's theorem as adapted by Swanepoel (proof of his Theorem 2; Bárány 1994, as cited in Swanepoel; we did not read Bárány's paper); and the planar width of graphs was introduced by Kamiński, Medvedev and Milanič (arXiv:0812.4346v1, who determine the plane-width $\sqrt2$ of odd wheels in Proposition 2.5).

**Search statement.** On 2026-12-04 and 2026-12-05 we searched arXiv (all listings matching "Borsuk", newest first, back to August 2026), Zenodo (queries "Borsuk", "title:Borsuk", "Borsuk's", "Borsuk AND four", "Borsuk AND circumradius", "Borsuk five parts", "five-ball cover"), citers of arXiv:2610.39078, arXiv:2611.17375 and arXiv:2611.16775 (OpenAlex reports $2$, $1$ and $2$ citing works respectively but refused to list them on 2026-12-04, 2026-12-05 and 2026-12-06 because of its daily API limit; Semantic Scholar on 2026-12-05 lists two citers of arXiv:2610.39078, namely arXiv:2611.16775 and arXiv:2611.17375, one of arXiv:2611.17375, namely arXiv:2611.16775, and none of arXiv:2611.16775; all are cited here), and the web (including queries on circumradius bounds for sets in a cylinder and on diameter placements of topologically chromatic graphs). We found no earlier proof that five parts suffice for every bounded diameter-$1$ set in $\mathbb{R}^4$ with $r \le 773/2500$, or for any threshold above $3/10$, and no earlier statement of Theorems 4, 5, 7, 10, 11, 12, Corollary 8 or Proposition 13. This is not a claim of priority.

**Methods borrowed.** Averaging a regular-simplex partition over random orientations is a standard device. The reduction to contact data and the circumradius split follow the papers cited above. The one-parameter fibre exclusion, the involution $J$, the $17\times17$ quadratic certificate with absorbed trigonometric error, the centred-form interval checks, and the covering certificates of Part II are ours.

# 2. Results

## Part I: small circumradius

**Theorem 1 (computer-assisted).** Let $K \subset \mathbb{R}^4$ be a bounded set of diameter $1$ contained in a closed ball of squared radius $r \le 773/2500$. Then $K$ can be partitioned into $5$ sets, each of diameter strictly less than $1$.

Theorem 1 is monotone in $r$: a set in a ball of squared radius $r' \le r$ also lies in one of squared radius $r$. So it suffices to prove it at $r = 773/2500$.

**Computational result 2 (exact certificates).** The certificate `data/cert_r3092.txt` ($r = 773/2500$, $h_0 = 13962/10^5$, $\beta = 11200/10^5$, $\delta = 2762/10^5$, $[a_2, b] = [17500, 150000]/10^5$) has $61{,}003$ tree nodes: $4{,}810$ infeasible boxes, $1{,}273$ ordering cuts, $22{,}013$ single-distance cuts, $2{,}406$ quadratic-certificate leaves and $30{,}501$ splits, with $21{,}790{,}110$ three-dimensional interval leaves (maximum depth $48$). It is accepted by all three verifiers in `verify/`. A second certificate `data/cert_r3090.txt` at $r = 309/1000$ ($54{,}291$ nodes, $341$ quadratic-certificate leaves, $3{,}688{,}751$ three-dimensional leaves) is also accepted. The second certificate is not needed for Theorem 1.

**Remark 1 (the elementary bound $r < 3/10$).** For unit vectors $u, w$ in the same closed simplex cone $C_j(g)$ (defined in Section 3.1), $-\langle u, w \rangle \le 2/3$, with equality for the bisectors of two disjoint pairs of extreme rays. In the notation of Section 3.1, the one- and three-ray cases give at most $3/8 < 4/9$, and in the two-ray case $\tfrac49 T_6 - (4 - 20s + 25s^2 + 15f^2) = \tfrac{20}{3}s - \tfrac{35}{3}s^2 + \tfrac{20}{3}d^2 - \tfrac{25}{3}f^2 \ge 0$ on the feasible region ($|f| \le s$ and $5s + 3|f| \le 2$), so $\mu^2 \le 4/9$. A diameter pair $x, y$ with $\|x\|,\|y\| \le \sqrt r$ needs $-\langle x/\|x\|, y/\|y\| \rangle \ge 1/(2r) - 1$, which exceeds $2/3$ when $r < 3/10$. So for $r < 3/10$ every orientation gives five parts. Theorem 1 raises this to $773/2500$.

**Computational observation 3 (numerical, not a proof).** At $r = 30925/100000$ with $h_0 = 0.13962$, $\beta = 0.114$, $\delta = 0.02562$, a local optimiser (SLSQP, double precision) finds four endpoints that satisfy, up to rounding, all constraints of the excluded configuration in Lemma 2: $\|x_1 - R(h_0) y_3\|^2 \approx 0.99214$, $\|x_2 - R(\delta) y_3\|^2 \approx 1$, $\|x_1 - R(\beta) y_2\|^2 \approx 1$, and $\|x_2 - y_2\|^2 \approx 1.000075 \ge 1$. With the six-digit coordinates of Appendix A, the constraints hold up to errors of about $2\times10^{-7}$ (recomputed with 50-digit arithmetic in `verify/cleanroom/cleanroom_verify_borsuk_math.py`). This suggests that the four-point, three-phase exclusion used here cannot reach much beyond $r \approx 0.30924$ with these phase parameters. It is not used in the proof.

## Part II: further five-part criteria

Throughout Part II, $K \subset \mathbb{R}^4$ is bounded with diameter $1$ unless stated otherwise; "five parts" means a partition of $K$ into five sets of diameter strictly less than $1$. Passing to the closure changes neither hypothesis nor conclusion (a partition of $\overline K$ into five sets of diameter $<1$ restricts to $K$), so we may assume $K$ compact. The evidence level is stated with each result.

**Theorem 4 (cylinder inequality; proof).** Let $X \subset \mathbb{R}^n$ be compact of diameter $D$, with minimum enclosing ball of radius $R$ and centre $c$. If every point of $X$ is within distance $\rho$ of a $k$-dimensional affine subspace $L$, then
$$(k+1)R^2 + \mathrm{dist}(c, L)^2 \le \rho^2 + kD^2/2.$$
In particular a diameter-$1$ set in a cylinder of radius $1/2$ about a line has $R^2 \le 3/8$. This is attained in every $n \ge 3$ (by a regular tetrahedron of edge $1$). For $k = 1$, $D = 1$, $\rho = 1/2$ and $R^2 = 3/8$: $c \in L$, and with heights measured along $L$ from $c$, the contact points of the minimum ball that carry positive weight in a barycentric representation of $c$ have heights $\pm 1/\sqrt8$, horizontal parts of norm $1/2$, total weight $1/2$ at each height, and the horizontal parts at the two heights span mutually orthogonal subspaces, each containing $0$ in the convex hull of its points.

**Theorem 5 (computer-assisted; two independent programs).** Let $K \subset \mathbb{R}^4$ have diameter $1$, lie in a cylinder of radius $1/2$ about a line, and have squared circumradius $3/8$. Then $K$ is covered by five closed balls of squared radius at most $24999/100000$; hence $K$ has five parts.

**Corollary 6 (non-explicit neighbourhood).** There is $\varepsilon > 0$ such that every diameter-$1$ set in $\mathbb{R}^4$ in a cylinder of radius $1/2$ with squared circumradius at least $3/8 - \varepsilon$ is covered by five balls of radius $< 1/2$, hence has five parts. The proof gives no value of $\varepsilon$.

**Theorem 7 (ten edge midpoints; computer-assisted, two independent programs).** Let $M_{10} \subset \mathbb{R}^4$ be the ten edge midpoints of a regular $4$-simplex, scaled so that $\mathrm{diam}\, M_{10} = 1$, and let $\mathcal{D}$ be the intersection of the ten closed unit balls centred at them. Then $\mathcal{D}$ is the union of five closed sets of diameter strictly less than $39/40$. Consequently every set of diameter $1$ containing $M_{10}$ has five parts. The same holds if the set only meets the closed $1/100$-neighbourhood of each of the ten midpoints.

**Corollary 8 (regular-simplex contacts; follows from Theorem 11).** Let $K \subset \mathbb{R}^4$ be bounded with diameter $1$ and squared circumradius $r \ge 8/25$, and suppose the circumsphere contains five points of $\overline K$ that are the vertices of a regular $4$-simplex. Then $K$ has five parts. Indeed a regular $4$-simplex inscribed in a sphere of squared radius $r$ has squared edge $5r/2 \ge 4/5$, and $(12649\sqrt2/20000)^2 = 0.79998\ldots < 4/5$; the contacts lie in $\overline K$, so Theorem 11 applies. Section 5.2 gives a second proof that uses the circumsphere directly (computer-assisted, two independent programs per step).

**Lemma 9 (five common-centre balls; computer-assisted, two programs).** Under the hypotheses of Corollary 8 with $r \ge 321/1000$, the five open balls of radius $1/2$ centred at the points $h_i/\sqrt{20}$ cover $\overline K$, where $h_i$ are the unit contact directions and the circumcentre is the origin. (The original derivation proves this for $r > (37 - 3\sqrt{65})/40 \approx 0.32033$; only $r \ge 321/1000$ is used in Section 5.2 and independently replayed.)

**Theorem 10 (five anchors at near-unit distances; computer-assisted, one archived exact program).** Let $K \subset \mathbb{R}^4$ have diameter $1$, and suppose the closed convex hull of $K$ contains five points whose ten mutual distances all lie in one interval $[\ell, u]$ of the following table. Then $K$ has five parts; the five covering balls of radius $<1/2$ are centred at the images of the five points under the homothety of ratio $c$ about their centroid.

| $\ell$ | .902 | .904 | .906 | .911 | .915 | .920 | .924 | .929 | .933 | .938 | .942 | .947 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $u$ | .902 | .905 | .910 | .920 | .930 | .940 | .950 | .960 | .970 | .980 | .990 | 1 |
| $c$ | .500 | .497 | .493 | .485 | .477 | .469 | .460 | .452 | .444 | .436 | .428 | .420 |

In particular, if $K$ has no five-part partition, its closed convex hull contains no five points at pairwise distance at least $0.947$.

**Theorem 11 (regular simplex in the hull; computer-assisted).** Let $K \subset \mathbb{R}^4$ have diameter $1$, and suppose the closed convex hull of $K$ contains a regular $4$-simplex of edge at least $12649\sqrt2/20000 \approx 0.89443$ (its centre need not be the circumcentre of $K$). Then $K$ has five parts.

**Theorem 12 (graph width; proof).** Let $G$ be a finite graph with no continuous $\mathbb{Z}_2$-equivariant map $\|B_0(G)\| \to S^4$ (for instance, $G$ topologically $6$-chromatic in the sense of Simonyi, Tardos and Vrećica, which includes the $6$-chromatic Kneser, Schrijver and generalized Mycielski graphs). For every map $x : V(G) \to \mathbb{R}^4$ with $\|x_i - x_j\| \le 1$ for all vertices $i, j$, some edge $ij$ has $\|x_i - x_j\|^2 \le 2/3$. If in addition $\chi(G) = 6$, the bound $2/3$ is attained. More generally in $\mathbb{R}^d$ the bound is $s_d^2 = 1 - 1/(2p) - 1/(2q)$ with $p = \lfloor (d+2)/2 \rfloor$, $q = \lceil (d+2)/2 \rceil$.

**Proposition 13 (third-largest deletion radius; proof on paper, attainment checked exactly).** Let $x_1, \dots, x_n$ ($n \ge 4$) be points in a Euclidean space with $\|x_i - x_j\| \le 1$, contained in a ball of squared radius $r$. Let $\rho_k$ be the squared radius of the smallest ball enclosing $\{x_i : i \ne k\}$, and let $\rho_{(3)}$ be the third largest of $\rho_1, \dots, \rho_n$. Write $\mathcal{J}(a) = (1 - 1/a)/2$, $s = n-3$, $Z = 1/(1-2r)$. Then $\rho_{(3)} \le T_n(r)$, where $T_n(r) = r$ for $r \le \mathcal{J}(n-2)$, $T_n(r) = \mathcal{J}\big(s + 4(Z-s)/(Z-s+3)\big)$ for $\mathcal{J}(n-2) < r < \mathcal{J}(n)$, and $T_n(r) = \mathcal{J}(n-1)$ for $r \ge \mathcal{J}(n)$. The bound is attained in $\mathbb{R}^{n-1}$ for every $r \ge 0$. For $n = 5$ and $1/3 \le r \le 2/5$, $T_5(r) = (7 - 1/r)/12$; at $r = 3/8$, at most two of the five four-point subsets have a smallest enclosing ball of squared radius greater than $13/36$.

**Remark 14 (an alternative method).** A different argument, which averages over rotations in two perpendicular planes rather than along one-parameter fibres, gave five parts for $r \le 617/2000 = 0.3085$ (and, in a refined version, $r \le 30851/100000$). Both thresholds are below $773/2500$, so Theorem 1 supersedes them; they are not proved in this paper and are mentioned only as an alternative route.

**Not included.** Statements from the same programme whose evidence is not yet at the level required here are omitted: five parts for every set in a cylinder of radius $1/2$ with round projection and $R^2 \ge 37497/100000$ (it depends on a certificate not included here); four-point and five-contact criteria near $r = 3/8$ and the large-radius endpoint $r \ge 3/8$ (they depend on a separate, not yet independently replayed computation); five-circle and section criteria; an $18$-point contact example; and a finite-size bound for near-diameter $6$-chromatic witnesses.

# 3. Proof of Theorem 1

## 3.1 Simplex cones and endpoint coordinates

Translate the enclosing ball to $B(0, \sqrt r)$ and replace $K$ by its closure $\overline K$, which is compact, has diameter $1$, and lies in $B(0,\sqrt r)$. Let $v_1,\dots,v_5 \in S^3$ be the vertices of a regular simplex, $\langle v_i, v_j\rangle = -1/4$ for $i \ne j$. For $g \in \mathrm{SO}(4)$ let
$$C_j(g) = \{z \in \mathbb{R}^4 : \langle z, g v_j\rangle \ge \langle z, g v_\ell\rangle \text{ for all } \ell\}, \qquad j = 1,\dots,5.$$
If for some $g$ no pair $x, y \in \overline K$ with $\|x-y\| = 1$ lies in one closed cone $C_j(g)$, then each compact set $\overline K \cap C_j(g)$ has diameter $< 1$; assigning boundary points to one cone each gives the partition. So it suffices to show that the set of bad orientations has Haar measure $< 1$.

Fix a diameter pair $x = tu$, $y = \rho w$ ($u, w \in S^3$, $t, \rho \le \sqrt r$) in a common cone $C_j(g)$. Then $1 = t^2 + \rho^2 - 2t\rho\langle u,w\rangle \le 2r - 2r\langle u,w\rangle$, so
$$-\langle u, w\rangle \ge M := \frac{1}{2r} - 1.$$
For $r = 773/2500$, $M = 477/773$, and $M^2 = 227529/597529 > 3/8$, $M > 3/5$ (checked in exact arithmetic by the verifiers).

Every $u \in C_j(g)\cap S^3$ is proportional to $\sum_{m=1}^4 p_m a_m$ with $a_m = -g v_m$ ($m \ne j$), $p_m \ge 0$, $\sum p_m = 1$; here $\langle a_m, a_\ell\rangle = -1/4$. The largest value of $-\langle u, w\rangle$ over unit $w$ in the cone is $\|\mathrm{proj}_{C_j}(-u)\|/\|u\|$. We show that its active support $A$ has exactly two rays when this value is at least $M$:

- $|A| = 1$, say $A = \{4\}$ (so $\langle -u, a_4\rangle = \tfrac14(p_1+p_2+p_3) - p_4 \ge 0$):
$$\tfrac38\|u\|^2 - \langle -u, a_4\rangle^2 = \tfrac{5}{32}\big((p_1-p_2)^2+(p_2-p_3)^2+(p_3-p_1)^2\big) + \tfrac{5}{16}p_4(p_1+p_2+p_3-2p_4) \ge 0,$$
since $p_1+p_2+p_3 \ge 4p_4$. So the ratio is at most $3/8 < M^2$.
- $|A| = 3$, say $A = \{2,3,4\}$: primal feasibility gives $p_2, p_3, p_4 \le p_1/2$, and
$$\tfrac38\|u\|^2 - \|\mathrm{proj}_{\mathrm{span}(a_2,a_3,a_4)}(-u)\|^2 = \tfrac58\Big(\textstyle\sum_{k=2}^4 p_k(\tfrac{p_1}{2} - p_k) + \tfrac12(p_2p_3+p_2p_4+p_3p_4)\Big) \ge 0.$$
- $|A| = 4$ is impossible, since $-u$ cannot have positive inner product with all four rays.

So $u$ has a unique leading pair $I \subset \{1,\dots,5\}\mathbin{\backslash}\{j\}$ of size $2$. Take $I = \{1,2\}$, $A = \{3,4\}$ and set $s = p_3+p_4$, $d = p_1-p_2$, $f = p_3-p_4$. Then $24\|u\|^2 = T_6(s,d,f) := 9 - 30s + 30s^2 + 15d^2 + 15f^2$. The projection onto $\mathrm{span}(a_3,a_4)$ has coefficients $c_3 = (2-5s-3f)/6$, $c_4 = (2-5s+3f)/6$, so primal feasibility is $5s + 3|f| \le 2$; dual feasibility reduces to $p_1, p_2 \ge (1-s)/3$, that is $|d| \le (1-s)/3 \le 1/3$. The resulting value is
$$\mu^2(s,d,f) = \frac{4 - 20s + 25s^2 + 15f^2}{T_6(s,d,f)}.$$
On $s \in [1/4, 2/5]$, using $|f| \le (2-5s)/3 \le s$,
$$\mu^2(s,d,f) \le \mu^2\big(s,0,\tfrac{2-5s}{3}\big) = \frac{8(2-5s)^2}{215s^2 - 190s + 47} \le \frac{8}{23} < \frac38 < M^2,$$
because the denominator has negative discriminant and the derivative $-720(s-1)(5s-2)/(215s^2-190s+47)^2$ is $\le 0$ on $[1/4, 2/5]$. Hence $s \le 1/4$. Next, $\mu^2 \ge M^2$ implies $15M^2 d^2 \le L(s) := (4 - 20s + 40s^2) - M^2(9 - 30s + 45s^2)$ (using $|f| \le s$). The verifiers check $40 - 45M^2 > 0$ (so $L$ is convex), $L(1/10) < 0$ and $L(1/4) < 0$, and $L'(1/10) < 0$. Hence every feasible endpoint has $s \in [0, 1/10]$, $|d| \le 1/3$, $|f| \le s$. On this box
$$T_6^2\,\frac{\partial \mu^2}{\partial s} = (-150s^2+210s-60) + (50s-20)\,15d^2 + (10-10s)\,15f^2 < -30,$$
so $\mu^2$ is decreasing in $s$ and in $d^2$ and increasing in $f^2$; the interval evaluations use these monotonicities. Writing $\gamma = -\langle u,w\rangle \le \mu(u)$, the identity $1 = t^2 + \rho^2 + 2t\rho\gamma$ with $\rho \le \sqrt r$ gives
$$t \ge t_{\min}(u) := \frac{1-r}{\sqrt{1-r+r\mu^2(u)} + \sqrt{r\mu^2(u)}}.$$
The verifiers certify (four interval leaves) that the component $C(u)$ along the bisector $w_I$ of $I$ is at least $92/100$ on the feasible set. With $M > 3/5$ the inequality $\big(2(0.92)^2 - 1 + 6\cdot\tfrac35\big)^2 > 140\,(0.92)^2(1 - 0.92^2)$ (checked exactly) forces the partner $w$ to have a leading pair $L$ disjoint from $I$. There are $15$ unordered labels $\{I, L\}$.

For a label $\{I,L\}$ let $w_I, w_L$ be the unit bisectors; $\langle w_I, w_L\rangle = -2/3$. In an orthonormal basis $(e_0,e_1,e_2,e_3) = (w_I, k_I, e_I, e_L)$ with $w_L = -\tfrac23 w_I + \tfrac{\sqrt5}{3}k_I$,
$$u_I(s,d,f) = T_6^{-1/2}\big(3-5s,\ \sqrt5\,s,\ \sqrt{15}\,d,\ \sqrt{15}\,f\big) =: (C,Z,D,F),$$
$$v_L(s,d,f) = \Big(\tfrac{-2C+\sqrt5 Z}{3},\ \tfrac{\sqrt5 C + 2Z}{3},\ -F,\ -D\Big).$$

## 3.2 Rotation fibres and monotonicity

Let $R(\phi)$ rotate the $(e_0,e_1)$-plane by $\phi$ and fix $e_2, e_3$. Then
$$-\langle u_I, R(\phi)v_L\rangle = K(\phi)(C_uC_v - Z_uZ_v) - L(\phi)(C_uZ_v + Z_uC_v) + D_uF_v + F_uD_v,$$
with $K(\phi) = (2\cos\phi + \sqrt5\sin\phi)/3$ and $L(\phi) = (\sqrt5\cos\phi - 2\sin\phi)/3$.

**Lemma 1.** Let $a_2 = 0.175$. For all feasible endpoints and radii $t_u, t_v > 0$, $\phi \mapsto \|t_uu_I - R(\phi)t_vv_L\|^2$ is strictly increasing on $[0, a_2]$.

*Proof.* The derivative is $2t_ut_v\big(L(\phi)(C_uC_v - Z_uZ_v) + K(\phi)(C_uZ_v + Z_uC_v)\big)$. From $C \ge 0.92$ we get $Z \in [0, 0.4]$ and $C_uC_v - Z_uZ_v \ge 0.6864$, while $C_uZ_v + Z_uC_v \ge 0$. The verifiers check $\cos a_2, \sin a_2, L(a_2) > 0$; since $K(0), L(0) > 0$, $K' = L$, $L' = -K$, both $K$ and $L$ stay positive on $[0,a_2]$. $\square$

**Two-phase exclusion on $[a_2, b]$, $b = 1.5$.** On this range $K$ is concave and $L$ is decreasing, so it suffices to bound them at the endpoints. The verifiers certify by exact 4D interval arithmetic ($1{,}610$ leaves) that $\|t_uu_I - R(\phi)t_vv_L\|^2 > 1$ for all feasible endpoints and $\phi \in [a_2, b]$. Hence, on a fibre for a fixed label, no two bad phases are at circular distance in $[a_2, b]$.

## 3.3 Three-phase exclusion

Let
$$J = \begin{pmatrix} -2/3 & \sqrt5/3 & 0 & 0\\ \sqrt5/3 & 2/3 & 0 & 0\\ 0&0&0&-1\\ 0&0&-1&0\end{pmatrix}, \qquad S = \mathrm{diag}(1,1,-1,-1).$$
$J$ is an orthogonal involution with $\det J = +1$, $Ju_I(s,d,f) = v_L(s,d,f)$, $Jv_L = u_I$ and $JR(\phi)J^{-1} = R(-\phi)$; $S$ commutes with $R(\phi)$ and maps $(s,d,f) \mapsto (s,-d,-f)$ in both cones.

**Lemma 2.** Fix $h_0, \beta, \delta > 0$ with $\beta + \delta \le h_0 < a_2$. Suppose there are no feasible $x_1 = t_1u_I(s_1,d_1,f_1)$, $y_3 = t_3v_L(s_3,d_3,f_3)$, $x_2 = t_2u_I(\cdot)$, $y_2 = t_2'v_L(\cdot)$, with radii in $[t_{\min}, \sqrt r]$, such that
$$d_1 \ge |d_3|,\quad \|x_1 - R(h_0)y_3\|^2 \le 1,\quad \|x_2 - R(\delta)y_3\|^2 \le 1,\quad \|x_1 - R(\beta)y_2\|^2 \le 1,\quad \|x_2 - y_2\|^2 \ge 1.$$
Then every cluster of the bad set $A \subset S^1$ of a fibre (classes under circular distance $< a_2$) has measure at most $h_0$.

*Proof.* Since $2a_2 < b$ and $[a_2,b]$ is excluded, "distance $< a_2$" is an equivalence relation on $A$, and each class $C$ lies in an interval of length $h = \mathrm{diam}(C) < a_2$. If $h \le h_0$ we are done. Otherwise place the ends of $C$ at phases $0$ and $h$: there are an $I$-leading endpoint $x_1$ at phase $0$ and an $L$-leading endpoint $R(h)y_3$ at phase $h$. If $|d_1| \ge |d_3|$, apply $S$ if needed so $d_1 \ge |d_3|$. A bad phase $m \in [\beta, h-\delta]$ would give a diameter pair $(R(m)x_2, R(m)y_2)$; the distance bounds of $\overline K$ and Lemma 1 (with $h_0 \le h$, $\delta \le h-m$, $\beta \le m$, all $\le a_2$) give the excluded configuration. So $C \subset [0,\beta)\cup(h-\delta,h]$ and $|C| \le \beta + \delta \le h_0$. If $|d_3| > |d_1|$, apply the isometry $JR(-h)$ (and $S$ if needed): it maps the cluster to $h - C$ with the roles of the endpoints exchanged, and the previous case excludes $[\delta, h-\beta]$ from $C$. $\square$

## 3.4 Measure bound

Adjacent clusters are separated by gaps $> b = 1.5$. Using $333/106 < \pi < 22/7$ (proved in the Python verifier from Machin's formula), the verifiers check: $5b > 2\pi$, so a fibre has at most $4$ clusters; with at most $3$ clusters, $\mu(A) \le 3h_0$ and $45h_0 = 6.2829 < 2\pi$; with $4$ clusters, $\mu(A) \le 2\pi - 4b < 2/7$ and $15 \cdot 2/7 < 2\pi$. Hence on every fibre the bad set of each of the $15$ labels has measure less than $2\pi/15$. Integrating over the cosets of the one-parameter subgroup $\{R(\phi)\}$ (for each label, in the basis of that label) and summing over the $15$ labels, the bad orientations have Haar measure less than $1$. This proves Theorem 1, given the hypothesis of Lemma 2 at $(h_0,\beta,\delta) = (13962, 11200, 2762)/10^5$.

## 3.5 Certifying the hypothesis of Lemma 2

The hypothesis is a statement over a $12$-dimensional box $B_0\times B_1\times B_2\times B_3$ of $(s,d,f)$ coordinates of the four endpoints (with $d_1 \in [0,1/3]$ on $B_0$). The certificate is a binary space partition. Each leaf is closed in one of four ways: (I) one box contains no feasible endpoint; (O) $\max_{B_0} d_1 < \min_{B_1}|d_3|$; (D) $\|x_1 - R(h_0)y_3\|^2 > 1$ on $B_0\times B_1$, using trigonometric enclosures with error $\le 10^{-12}$; or (C) a quadratic certificate. For (C), let $\mathbf z = (x_1,y_3,x_2,y_2,1) \in \mathbb{R}^{17}$ and $g_1 = 1 - \|x_1 - R(h_0)y_3\|^2$, $g_2 = 1 - \|x_2 - R(\delta)y_3\|^2$, $g_3 = 1 - \|x_1 - R(\beta)y_2\|^2$, $g_4 = \|x_2-y_2\|^2 - 1$, with matrices $G_i$. Let $\tilde G_i$ use rational $\tilde c_\alpha,\tilde s_\alpha$ within $\eta = 10^{-12}$ of $\cos\alpha,\sin\alpha$ in the off-diagonal rotation blocks. Then $|g_i - \tilde g_i| = 2|\langle u, \Delta R\, v\rangle| \le 2\eta(\|u\|^2+\|v\|^2)$, which is absorbed by $D_{\mathrm{err}} = 2\eta\,\mathrm{diag}\big((\lambda_1+\lambda_3)I_4, (\lambda_1+\lambda_2)I_4, \lambda_2I_4, \lambda_3I_4, 0\big)$. The leaf supplies rationals $\lambda_1,\lambda_2,\lambda_3 \ge 0$, a block matrix $\Phi$ (blocks $Q_k$, vectors $b_k$, corner $c_{\mathrm{tot}}$) and bounds $m_k$ with

(a) $\Phi - (G_4 + \sum\lambda_i\tilde G_i) - D_{\mathrm{err}} \succeq 0$;
(b) $\max\{t^2u^TQ_ku + 2tb_k^Tu\} \le m_k$ over the feasible directions in $B_k$ and $t \in [t_{\min}(u), \sqrt r]$, for $k = 0,\dots,3$;
(c) $m_0+m_1+m_2+m_3+c_{\mathrm{tot}} < 0$.

Then on the box, $g_1,g_2,g_3 \ge 0$ imply $g_4 \le g_4 + \sum\lambda_ig_i \le \mathbf z^T\Phi\mathbf z \le \sum m_k + c_{\mathrm{tot}} < 0$, so $\|x_2-y_2\| < 1$. Check (b) uses the exact centered form
$$\Phi_k(tu) = t^2u_0^TQ_ku_0 + 2tb_k^Tu_0 + 2t\textstyle\sum_i\big(t(Q_ku_0)_i + b_{k,i}\big)\delta_{u,i} + t^2\delta_u^TQ_k\delta_u$$
for $u = u_0 + \delta_u$, bounding each term over the box in integer arithmetic.


# 4. A cylinder inequality and its four-dimensional extremal sets

## 4.1 Contact covariance

Let $X$ be compact, with minimum enclosing ball $B(c, R)$, and translate $c$ to $0$. By the minimum-ball condition, $0$ lies in the convex hull of the contacts $X \cap \partial B(0,R)$, so there are finitely many contacts $v_i$ and weights $w_i > 0$ with $\sum w_i = 1$ and $\sum w_i v_i = 0$. Put $M = \sum_i w_i v_iv_i^T$, so $\mathrm{tr}\, M = R^2$.

**Lemma 4.1.** Every eigenvalue of $M$ is at most $U := D^2/2 - R^2$.

*Proof.* Let $V, W$ be independent random contacts with law $(w_i)$. For a unit vector $u$, since $\|V\| = \|W\| = R$, $\mathbb{E}V = \mathbb{E}W = 0$ and $\|V - W\| \le D$,
$$0 \le \mathbb{E}\big[(D^2 - \|V-W\|^2)\langle u, V-W\rangle^2\big] = 4U\,u^TMu - 4\|Mu\|^2,$$
by expanding $D^2 - \|V-W\|^2 = D^2 - 2R^2 + 2\langle V, W\rangle$ and $\langle u, V-W\rangle^2$ and using independence (every term with a single factor $V$ or $W$ has mean $0$, and $\mathbb{E}[\langle V,W\rangle\langle u,V\rangle\langle u,W\rangle] = \|Mu\|^2$). For an eigenvector $u$ with eigenvalue $\lambda \ge 0$ this gives $\lambda(U - \lambda) \ge 0$. $\square$

For five contacts in $\mathbb{R}^4$ and $D = 1$ this is Lemma 6 of Arman, Bondarenko, Prymak and Radchenko (arXiv:2610.39078v1), whose proof is the same double average.

## 4.2 Proof of Theorem 4

Let $P$ be the orthogonal projection onto the $k$-dimensional direction space of $L$ and $Q = I - P$. By Lemma 4.1, $\mathrm{tr}(PM) \le kU$. Let $a \in L$ be the point nearest to $c = 0$. Every contact satisfies $\|Q(v_i - a)\| \le \rho$, so, averaging and using $\sum w_i v_i = 0$,
$$\rho^2 \ge \sum_i w_i\|Q(v_i - a)\|^2 = \|Qa\|^2 + \mathrm{tr}(QM) = \mathrm{dist}(c,L)^2 + \mathrm{tr}(QM).$$
Adding, $R^2 = \mathrm{tr}(PM) + \mathrm{tr}(QM) \le k(D^2/2 - R^2) + \rho^2 - \mathrm{dist}(c,L)^2$, which is the inequality.

*Attainment.* In $\mathbb{R}^n$, $n \ge 3$, the four points $(\pm\tfrac12, 0, 0, -1/\sqrt8)$ and $(0, \pm\tfrac12, 0, 1/\sqrt8)$ (last coordinate along $L$, here in $\mathbb{R}^3 \times \mathbb{R}$) form a regular tetrahedron of edge $1$ with circumcentre $0$ and $R^2 = 3/8$, in the cylinder of radius $1/2$ about the last axis.

*Equality for a line.* Take $k = 1$, $D = 1$, $\rho = 1/2$, $R^2 = 3/8$. Then both estimates are equalities: $c \in L$, every positive-weight contact has horizontal norm exactly $1/2$, and $e^TMe = U = 1/8$ for the unit direction $e$ of $L$. Since $\|v_i\|^2 = 3/8$, each contact has height $\langle v_i, e\rangle = \pm 1/\sqrt8$; the mean height is $0$, so each height carries weight $1/2$. As $e$ attains the largest eigenvalue $U$ of $M$, it is an eigenvector, so $\sum_i w_i \langle v_i, e\rangle \pi(v_i) = 0$ for the horizontal projection $\pi$; together with $\sum w_i \pi(v_i) = 0$ this gives zero weighted horizontal mean on each level separately. For contacts $v$ on the upper and $v'$ on the lower level, $1 \ge \|v - v'\|^2 = \tfrac14 + \tfrac14 + \tfrac12 - 2\langle \pi v, \pi v'\rangle$, so $\langle \pi v, \pi v'\rangle \ge 0$; averaging over $v'$ gives $0$, so every such inner product vanishes. Hence the horizontal parts of the two levels span orthogonal subspaces, and each level has $0$ in the convex hull of its horizontal parts. $\square$

## 4.3 Proof of Theorem 5

Let $K$ be as in Theorem 5, compact, with circumcentre $0$. In $\mathbb{R}^4$ the horizontal space is $3$-dimensional, and the two orthogonal nonzero horizontal spans of Theorem 4 have dimensions summing to at most $3$, so one of them is a line. Reverse the height if needed so that this is the lower level; being balanced, it contains an antipodal pair, which we put at $(\pm\tfrac12, 0, 0, -H)$ in coordinates $(x,y,z,h)$, $H = 1/\sqrt8$. The upper horizontal parts lie in the $yz$-plane and contain $0$ in their convex hull; by planar Carathéodory we can select either an antipodal pair or a triangle containing $0$. In the triangle, select the endpoints of the largest angular gap, which lies in $[2\pi/3, \pi]$. After a rotation of the $yz$-plane the two selected points are $(0, \pm s, q, H)$ with $s = \sqrt{1/4 - q^2}$ and $0 \le q \le 1/4$ ($q = 0$ for an antipodal pair).

Reflections $x \mapsto -x$ and $y \mapsto -y$ preserve the constraints below, so it suffices to cover the part with $x, y \ge 0$ by three balls and to reflect the first ball in $x$ and the second in $y$, giving five balls. Put $n = x^2+y^2+z^2+h^2$. Every point of $K$ satisfies $x^2+y^2+z^2 \le 1/4$ (cylinder), $n \le 3/8$ (enclosing ball), and, from distance at most $1$ to the farther lower point, to the farther selected upper point, and on average to all upper contacts (weight $1/2$, horizontal mean $0$),
$$n \le \tfrac58 - x - 2Hh, \qquad n \le \tfrac58 - 2sy + 2qz + 2Hh, \qquad n \le \tfrac58 + 2Hh.$$
The range $0 \le q \le 1/4$ is split into five closed intervals; for each, `supplement/cylinder/JOIN-CENTERS.txt` lists three integer centres (in units of $10^{-5}$). The program `cylinder_join.py` subdivides the box $[0,\tfrac12]^2 \times [-\tfrac12,\tfrac12] \times [-\sqrt{3/8}, \sqrt{3/8}]$ and, on each box, either excludes it (the least possible $n$ on the box exceeds an upper bound for $n$ from the displayed inequalities, rounded outward, or the cylinder constraint fails) or certifies that for one centre $C$ the bound $\|p - C\|^2 = n + \|C\|^2 - 2\langle p, C\rangle < 24999/100000$ holds on the box. It closes the five intervals with $13{,}565$, $18{,}699$, $14{,}323$, $11{,}285$ and $9{,}653$ boxes. A separately written program `join_referee.py` eliminates $x, y$ through their upper bounds and subdivides only $(n, z, h)$; it closes the same five intervals with $2{,}707$, $3{,}103$, $3{,}001$, $2{,}467$ and $2{,}345$ boxes. Both use integer arithmetic with outward rounding ($s$ and $H$ by integer square roots). The centres were found by a numerical search; only the listed integers enter the proof. $\square$

*Proof of Corollary 6.* Otherwise take counterexamples $K_m$ with squared circumradius tending to $3/8$; align the cylinder axes and translate along the axis so the circumcentres have height $0$. The $K_m$ then lie in a fixed compact set, and a subsequence converges in the Hausdorff metric to a compact set $K_\infty$ in the same cylinder, of diameter $1$ and squared circumradius $3/8$ (diameter and circumradius are continuous in the Hausdorff metric). By Theorem 5, $K_\infty$ is covered by five balls of radius at most $\sqrt{24999/100000} < 1/2$; enlarging them by $\mathrm{d}_H(K_m, K_\infty) < 1/2 - \sqrt{24999/100000}$ covers $K_m$ for large $m$ by five balls of radius $< 1/2$, a contradiction. $\square$

# 5. Edge midpoints and regular-simplex contacts

## 5.1 Proof of Theorem 7

Work in the hyperplane $\Sigma = \{x \in \mathbb{R}^5 : \sum x_i = 0\}$. Let $Q$ be the circulant matrix with first row $(6639, 146, -1492, 1496, 182)/6971$ and rows $q_0, \dots, q_4$ its cyclic shifts; it is orthogonal (checked exactly) and fixes $\mathbf 1$. The points $u_i = \mathbf 1/5 - q_i$ are the vertices of a regular simplex centred at $0$, and its edge midpoints $h_{ij} = \mathbf 1/5 - (q_i + q_j)/2$ have $\|h_{ij}\|^2 = 3/10$, $\|h_{ij} - h_{kl}\|^2 = 1$ for disjoint pairs and $1/2$ otherwise. So $\mathrm{diam}\, M_{10} = 1$ (the diameter graph is the Petersen graph). The rotation $Q$ only places the configuration in general position with respect to the cones below.

Let $\mathcal{D} = \bigcap_{ij} \bar B(h_{ij}, 1)$ and $V_k = \{x \in \Sigma : x_k \le x_j \ \forall j\}$. The family $\{h_{ij}\}$ and the family $\{V_k\}$ are invariant under the same cyclic shift, so it suffices to show $\mathrm{diam}(\mathcal{D} \cap V_0) < 39/40$; assigning boundary points to one cone gives the partition. $V_0$ is spanned by the rays $5e_i - \mathbf 1$, $1 \le i \le 4$.

*First program* (`midpoints/check.py`). A node is a subcone spanned by four integer rays $w_j$ (barycentric subdivision by longest-edge bisection, so children cover their parent exactly). For any integer vector $n$ with $\langle n, w_j\rangle > 0$ for all $j$, every $x \in \mathcal{D}$ satisfies $\langle n, x\rangle \le \|n\| + \min_{ij}\langle n, h_{ij}\rangle$; with an exact rational upper bound $\sigma$ for the right side, $\mathcal{D} \cap \mathrm{cone}(w_j)$ lies in the simplex $\mathrm{conv}(0, \sigma w_j/\langle n, w_j\rangle)$. The normal $n$ is proposed in floating point (a fixed fallback is used if the proposal fails the exact positivity test), so the proposal affects efficiency only. Vertices are rounded down on the grid $10^{-5}$, and the distance between two such simplices is at most the largest vertex distance; a pair of nodes is accepted when the largest rounded squared vertex distance is below $(39/40 - 5\cdot 10^{-5})^2$, which allows for rounding. All $58{,}293$ terminal pairs (level $\le 19$) are accepted; the largest rounded squared distance is $0.9505269785$.

*Second program* (`midpoints/replay.cpp`, written separately). It covers $V_0$ by four cubical charts $v = (5\lambda_j - \sum_i\lambda_i)_j$, $\lambda_0 = 0$, one of $\lambda_1,\dots,\lambda_4$ fixed at $L = 32768$ and the others in $[0, L]$; on a box it bounds $\|v\|^2$ below and $\min_{ij}\langle h_{ij}, v\rangle$ above, which bounds the radial extent of $\mathcal{D}$ along the patch by the positive root of a quadratic, rounded up. It accepts all $947{,}042$ terminal pairs (level $\le 22$; largest rounded squared distance $0.9505274813$), with signed 64-bit and 128-bit integer bounds checked by assertions.

*Neighbourhoods.* If a diameter-$1$ set $K$ meets $\bar B(h_{ij}, 1/100)$ for each $ij$, then $\|x - h_{ij}\| \le 101/100$ for $x \in K$, and with $\sigma = 39/40$, $\|\sigma x - h\| \le \sigma\|x - h\| + (1-\sigma)\|h\| < \tfrac{39}{40}\cdot\tfrac{101}{100} + \tfrac{1}{40}\cdot\tfrac{11}{20} < 1$ (as $\|h\| = \sqrt{3/10} < 11/20$). So $\sigma K \subset \mathcal{D}$, and the five parts of $\mathcal{D}$ pulled back by $1/\sigma$ have diameter $< 1$. $\square$

## 5.2 A second proof of Corollary 8

Take $K$ compact with circumcentre $0$. Put $a_i = e_i - \mathbf 1/5 \in \Sigma$ ($\|a_i\|^2 = 4/5$); after a rotation the five contacts are $b_r a_i$ with $b_r = \sqrt{5r/4}$. Let $h_{ij} = -(a_i + a_j)/2$, the edge midpoints of the regular simplex with vertices $-a_i$ (squared norm $3/10$, mutual diameter $1$; this configuration is congruent to $M_{10}$ of Section 5.1), and $\delta = 2/125$.

*Case A: $K$ meets every $\bar B(h_{ij}, \delta)$.* Then $K \subset \bigcap \bar B(h_{ij}, 127/125)$. Both programs of Section 5.1 run with this enlarged radius (`--enlarged`): the first accepts $81{,}254$ terminal pairs (largest rounded squared distance $0.9998994829$), the second $1{,}781{,}653$ ($0.9999000006$), both below $(1 - 5\cdot10^{-5})^2$. So the five cone cells have diameter $< 1$. This case does not use the circumsphere.

*Case B: $K$ misses $\bar B(h, \delta)$ for some midpoint;* relabel so $h = h_{01}$. Let $b = 12649/20000$; since $4b^2/5 < 8/25 \le r$, the point $ba_i$ lies on the segment from $0$ to the contact $b_ra_i$, and since $\|x\| \le \sqrt r < 1$ and $\|x - b_ra_i\| \le 1$, convexity gives $\|x - ba_i\| \le 1$ for every $x \in K$. Use the sites $c_i = a_i/4 + t w_i$, $t = 23/50000$, where $w_i$ are the rows of
$$W = \begin{pmatrix} 0&-3&1&1&1\\ -3&0&1&1&1\\ 3&3&0&-3&-3\\ 3&3&-3&0&-3\\ 3&3&-3&-3&0\end{pmatrix}.$$
Suppose $x \in K$, $q = \|x\|^2 \le 321/1000$, and $\|x - c_i\| \ge 1/2$ for all $i$. Then $(x, q)$ satisfies the linear inequalities $-2b\langle a_i, x\rangle + q \le 1 - b^2\|a_i\|^2$, $2\langle c_i, x\rangle - q \le \|c_i\|^2 - 1/4$, $2\langle h, x\rangle - q \le 3/10 - \delta^2$, $\sum_j x_j = 0$, $0 \le q \le 321/1000$, which define a bounded polytope. The convex function $\|x\|^2 - q$ attains its maximum over it at a vertex. `midpoints/missing_anchor.py` enumerates all vertices by exact Gaussian elimination and finds $50$ feasible vertices, all with $\|x\|^2 - q < -10^{-5}$; `midpoints/replay_missing.py`, written separately, fixes $q$, enumerates the active sets by integer Cramer determinants, obtains each vertex as an affine function of $q$ on its feasibility interval, and finds the exact maximum $-4139386349864037496997/246405476826813906250000000 < 0$ over the $122$ interval endpoints. Either contradicts $q = \|x\|^2$. Hence, if $r \le 321/1000$, the five open balls $B(c_i, 1/2)$ cover $K$; by compactness the largest distance to the nearest site is $< 1/2$, and nearest-site assignment gives five parts. If $r \ge 321/1000$, Lemma 9 gives five parts directly. $\square$

## 5.3 Proof of Lemma 9

Let $h_i$ be the unit contact directions ($\langle h_i, h_j\rangle = -1/4$, $\sum h_i = 0$, $\sum h_ih_i^T = \tfrac54 I$). For $x \in K$ put $q = \|x\|^2 \le r \le 2/5$ and $u_i = \sqrt5\langle x, h_i\rangle$, so $\sum u_i = 0$ and $\sum u_i^2 = 25q/4$. If $\|x - h_i/\sqrt{20}\| \ge 1/2$ for all $i$, expanding gives $u_i \le H := 5q - 1$; distance at most $1$ to each contact $\sqrt r h_i$ gives $u_i \ge -L(r,q) := -\sqrt5(1-r-q)/(2\sqrt r)$. If $q < 1/5$ then $H < 0$, contradicting $\sum u_i = 0$. For $1/5 \le q \le 2/5$ we must show that $\max\{\sum u_i^2 : u \in [-L, H]^5, \sum u_i = 0\} < 25q/4$. As $1 - r - q \ge 0$, $L$ decreases in $r$ and in $q$, and $r \ge \max(321/1000, q)$.

*First program* (`regular_contact/threshold_check.py`) follows the original derivation, which uses the closed form $M(H, L) = kH^2 + (4-k)L^2 + ((4-k)L - kH)^2$, $k = \min(4, \lfloor 5L/(H+L)\rfloor)$, of the box maximum, convexity of $M - 25q/4$ between the switches of $k$, and eight tabulated exact margins for $0.32 \le q \le 0.4$; that derivation covers every $r > (37 - 3\sqrt{65})/40$.

*Second program* (`regular_contact/threshold_replay.py`, written separately, for $r \ge 321/1000$ only). On $q \in [\alpha, \beta]$ it uses $H \le 5\beta - 1$ and a rational upper bound for $L(\max(321/1000, \alpha), \alpha)$, enumerates every vertex of the enlarged box intersected with $\sum u_i = 0$ (four coordinates at box ends, the fifth determined and checked to lie in range), and asserts that the largest $\sum u_i^2$ is below $25\alpha/4$; unresolved intervals are bisected. It closes $[1/5, 2/5]$ with $18$ intervals; with $321/1000$ replaced by $320/1000$ it fails, as it should, because the original threshold is $0.32033\ldots$.

So no $x \in K$ is at distance $\ge 1/2$ from all five centres; by compactness the open balls give five parts. $\square$

# 6. Five anchors in the convex hull

## 6.1 Proof of Theorem 10

Replace $K$ by its closed convex hull (compact, diameter $1$). Let $p_0, \dots, p_4$ be the anchors centred at their centroid, $D_{ij} = \|p_i - p_j\|^2 \in [\ell^2, u^2]$, $g_i = \|p_i\|^2$, $m = \tfrac15\sum g_i = \sum_{i<j} D_{ij}/25$; then $g_i = \tfrac15\sum_j D_{ij} - m$ is linear in $D$. Let $G$ be the Gram matrix of $p_i - p_4$ ($i = 0..3$), with entries $(D_{i4} + D_{j4} - D_{ij})/2$. Fix a row with factor $c$. If $x \in K$ is at distance $\ge 1/2$ from every $cp_i$, then with $q = \|x\|^2$ and $z_i = \langle x, p_i\rangle$ (so $\sum z_i = 0$),
$$q + g_i - 1 \le 2z_i \le (q - 1/4)/c + c\,g_i,$$
the left from $\|x - p_i\| \le 1$, the right from $\|x - cp_i\| \ge 1/2$. Summing gives $1/4 - c^2m \le q \le 1 - m$; on this interval each upper bound exceeds the corresponding lower bound (the difference is increasing in $q$ and is checked at the left end, an affine function of $D$, at all box vertices). So the feasible set in $(z, q)$ is a bounded polytope, and at each vertex exactly one of the two bounds is tight in each coordinate. For each of the $32$ choices of tight bounds, write $2z_i = A_iq + B_i$; then $q = -\sum B_i/\sum A_i$ and all $z_i$ are affine in $D$. With $d = (z_i - z_4)_{i<4}$, consider the $5\times5$ block matrix $\begin{pmatrix} G & d\\ d^T & q\end{pmatrix}$. If it is positive definite at every vertex of the $D$-box, it is positive definite on the whole box (it is affine in $D$), and, being affine in $(z, q)$ for fixed $D$, on the whole feasible polytope. But for an actual $x$ the vectors $p_i - p_4$ and $x$ live in $\mathbb{R}^4$ and $q = \|x\|^2 = d^TG^{-1}d$ (because $G$ is positive definite, the differences span $\mathbb{R}^4$ and $\langle x, p_i - p_4\rangle = z_i - z_4$), so the Schur complement $q - d^TG^{-1}d$ vanishes, a contradiction. `five_anchors/check.py` verifies positive definiteness by positive pivots in exact rational arithmetic for all $32$ choices and all edge assignments (reduced to $34$ orbits of the $1{,}024$ assignments under relabelling) for each of the twelve rows, and prints the maximum residual; all are negative. Hence the open half-radius balls cover $K$, and compactness gives five parts. $\square$

## 6.2 Proof of Theorem 11

Replace $K$ by its closed convex hull and shrink the given simplex about its centroid until its edge is exactly $12649\sqrt2/20000$; in the coordinates of Section 5.2 its vertices are $ba_i$, $b = 12649/20000$, centred at $0$, and every $x \in K$ has $\|x - ba_i\| \le 1$. Let $h_{ij}$, $\delta$ be as in Section 5.2.

If $K$ meets every $\bar B(h_{ij}, \delta)$, Case A of Section 5.2 applies verbatim. Otherwise relabel so that $K$ misses $\bar B(h_{01}, \delta)$ and use the sites $c_i$ of Section 5.2. For points with $\|x\|^2 \le 0.36$ the vertex argument of Section 5.2, with upper endpoint $0.36$ instead of $0.321$ (the contact constraints are replaced by $\|x - ba_i\| \le 1$, which is what the programs use), shows that the open balls $B(c_i, 1/2)$ cover them: `five_anchors/replay_low.py` (the Cramer program) gives the same maximum $-4139386349864037496997/246405476826813906250000000$, and `five_anchors/missing_anchor_360.py` (the vertex enumeration) finds $50$ vertices, all below $-10^{-5}$.

For points with $\|x\|^2 \ge 0.36$ use the largest-coordinate cell. If $y$ has $\|y\|^2 \le 0.36$ and nearest site $c_i$, the nearest-site inequality gives $(y_j - y_i)/2 \le 2t\langle y, w_i - w_j\rangle + \|c_j\|^2 - \|c_i\|^2$, (from $\|y - c_i\| \le \|y - c_j\|$ and $\langle y, a_j - a_i\rangle = y_j - y_i$). Here $\|c_i\|^2 = \|a_i\|^2/16 + t^2\|w_i\|^2$ because $\langle a_i, w_i\rangle = 0$ (the rows of $W$ have zero sum and zero diagonal), so $\|c_j\|^2 - \|c_i\|^2 \le 36t^2$; with $\|w_i - w_j\| \le 12$ and $\|y\| \le 0.6$ this gives $y_j - y_i \le 2(2t \cdot 0.6 \cdot 12 + 36t^2) < 0.014$. So $Y = y + 0.014\,a_i$ lies in cell $i$, $\|Y - y\| < 0.014$, and $Y$ is within $1.014$ of every anchor; for a high point put $Y = y$. `five_anchors/spikes.py` checks that $\|x - Y\| < 0.986$ for every high point $x$ in cell $i$ (unit balls about the anchors) and every point $Y$ in cell $i$ within $1.014$ of every anchor, using the cone subdivision of Section 5.1 with the rearrangement inequality (both points may be taken in one sorted chamber, the second with its last four coordinates reversed), discarding patches whose rounded outer vertices have norm below $0.6 - 3\cdot10^{-6}$; it accepts $84$ distance leaves and discards $13$ low-norm leaves. Hence any two points of the same part, at least one high, are at distance $< 1$; two low points of the same part lie in one open half-radius ball. The closed pieces cover $K$ and compactness gives strict diameters. $\square$

`five_anchors/example.py` (illustrative) checks exactly a $12$-point set with anchors satisfying the $[.920, .940]$ row whose squared circumradius lies strictly between $0.346$ and $0.351$, showing that the hypothesis of Theorem 10 can hold in the circumradius range not covered by Theorem 1.

# 7. Topologically six-chromatic graphs: proof of Theorem 12

Let $B_0(G)$ be the box complex (Simonyi, Tardos and Vrećica, arXiv:math/0502452v2, Definition 2): its simplices are $A \uplus B$ with $A \cap B = \emptyset$ and every pair in $A \times B$ an edge (either side may be empty); the involution swaps the two copies. Given $x : V(G) \to \mathbb{R}^d$, send $+i \mapsto (x_i, 1)$ and $-i \mapsto -(x_i, 1)$ in $\mathbb{R}^{d+1}$ and extend affinely on simplices. This map is odd. If it avoided $0$, normalising would give an equivariant map $\|B_0(G)\| \to S^d$, which the hypothesis excludes (for a topologically $(d+2)$-chromatic graph, $\mathrm{coind}\,\|B_0(G)\| \ge d+1$, and an equivariant map to $S^d$ would give $\mathrm{coind} \le d$ by the Borsuk–Ulam theorem). At a zero, the last coordinate shows that the two sides carry mass $1/2$ each, so there are probability vectors $\lambda$ on $A$ and $\mu$ on $B$ with $\sum\lambda_ix_i = \sum\mu_jx_j =: m$, where $A \uplus B$ is a simplex. Choosing such $\lambda, \mu$ with the fewest nonzero entries, the support sizes $a, b$ satisfy $a + b \le d+2$ (the linear system has $d+2$ rows, and a dependence among the support columns would allow removing one entry).

With $X, Y$ independent with laws $\lambda, \mu$, every pair $(X, Y)$ is an edge, so
$$\min_{ij \in E(G)}\|x_i - x_j\|^2 \le \mathbb{E}\|X - Y\|^2 = \mathbb{E}\|X - m\|^2 + \mathbb{E}\|Y - m\|^2 \le 1 - \tfrac12\textstyle\sum\lambda_i^2 - \tfrac12\sum\mu_j^2 \le 1 - \tfrac1{2a} - \tfrac1{2b},$$
using $\mathbb{E}\|X - m\|^2 = \sum_{i<i'}\lambda_i\lambda_{i'}\|x_i - x_{i'}\|^2 \le (1 - \sum\lambda_i^2)/2$. Over $a + b \le d+2$ the right side is maximised exactly at $\{a, b\} = \{p, q\}$, giving $s_d^2$; for $d = 4$, $s_4^2 = 2/3$, and every other pair of support sizes gives at most $5/8$ (`graph_width/check.py` checks these maxima exactly for $d \le 100$).

*Attainment.* If $G$ has a proper colouring with $d+2$ colours, map the colour classes to the vertices of two regular simplices of edge $1$ with $p$ and $q$ vertices, centred at $0$ in orthogonal subspaces (a single vertex at $0$ if $p = 1$). Distances within a simplex are $\le 1$, and every cross distance has square $(p-1)/(2p) + (q-1)/(2q) = s_d^2$, so every edge has length $s_d$ or $1$ and all distances are at most $1$. Some edge joins the two simplices, since otherwise $G$ would be $\max(p,q)$-colourable, which is less than $\chi(G)$; so the shortest edge has length exactly $s_d$. For $d = 4$ these are two orthogonal unit triangles; `graph_width/check.py` checks the rank-four Gram matrix and all $15$ distances. $\square$

The topologically $6$-chromatic examples (Kneser, Schrijver and generalized Mycielski graphs) are those listed after Definition 4 of Simonyi, Tardos and Vrećica. Theorem 12 shows that a counterexample to $b_4 = 5$ cannot be built by placing such a graph with all edges of length $> \sqrt{2/3}$; it does not exclude sparse graphs that are $6$-chromatic for other reasons.

# 8. The third-largest deletion radius: proof of Proposition 13

*Variance form.* For points $x_i$ the squared radius of the smallest enclosing ball equals $\max_a \sum_{i<j}a_ia_j\|x_i - x_j\|^2$ over probability vectors $a$ (the variance of the weighted points is at most the squared radius of any enclosing ball, and the barycentric weights of the centre of the smallest ball in its contacts attain it). With all distances $\le 1$ this is at most $(1 - \sum a_i^2)/2 \le \mathcal{J}(m)$ for $m$ points. Write $e_{ij} = 1 - \|x_i - x_j\|^2 \ge 0$.

*Step 1 (positivity).* If $m$ points have squared radius $> \mathcal{J}(m-1)$, then $\sum_{i<j}e_{ij} < 1$. Indeed the maximal variance is a convex function of the deficits (a maximum of affine functions); if $\sum e_{ij} \ge 1$, lower the deficits to total $1$ (this only increases the variance), and on that simplex the maximum is at a vertex, a single unit deficit, which gives $\mathcal{J}(m-1)$. Consequently, with $\eta < 1$ bounding the off-diagonal row sums of $(e_{ij})$, the matrix $I + (e_{ij})$ is positive definite, every subset is affinely independent, and the fixed point of $b \mapsto \mathbf 1 - (e_{ij})b$ (a contraction preserving $[1-\eta, 1]^k$) is positive. So for every subset the optimal weights are positive, all points of the subset are equidistant from the weighted barycentre, and the circumcentre lies in the relative interior and realises the smallest enclosing ball.

*Step 2 (lifting).* $T_n$ is continuous and increasing in $r$, and on the outer ranges the bound follows from containment ($\rho_k \le r$) and from the variance form with $m = n-1$ ($\rho_k \le \mathcal{J}(n-1)$). In the middle range let $\rho \le r$ be the actual squared circumradius and suppose three deletions have squared radius $> T := \mathcal{J}(s + 4(Z-s)/(Z-s+3))$ (computed with $\rho$). Since $T > \mathcal{J}(n-2)$, a minimal support of the whole ball has at least $n-1$ points, so at most one point $y$ lies off the sphere. If there is one, centre the ball at $0$, let $V$ be the span of the supporting points ($\dim V \le n-2$), $\lambda = (\rho - \|y\|^2)/(1 - \rho - \|y\|^2) \in [0, 1)$, and replace $y$ by $y'$ with $\|y'\|^2 = \rho$ and $\mathrm{proj}_V y' = (1-\lambda)\mathrm{proj}_Vy$ (possible in $V^\perp$ after adding dimensions). For each support point $p$, $\|p - y'\|^2 = (1-\lambda)\|p - y\|^2 + \lambda \le 1$, so distances weakly increase and stay $\le 1$, the three strict lower bounds persist (variance form), and the smallest ball is unchanged. So all points lie on the sphere.

*Step 3 (three apices).* The three deletions omit three different apices; the remaining $s = n-3$ points form a common base. Each of the three deleted sets has $s+2$ points and squared radius $> \mathcal{J}(s+1)$, so Step 1 applies to it and its subsets. Centre coordinates at the circumcentre of the base, whose squared radius is $w \le \mathcal{J}(s)$; the full centre is $gu$ with $u$ a unit vector orthogonal to the base span and $g^2 = \rho - w > 0$. An apex is $p + hu + v$ with $p$ in the base span and $v$ orthogonal to the base span and to $u$; the three vectors $v$ lie in a common $2$-dimensional space (the full configuration has dimension at most $n-1$). The base plus one apex has squared circumradius at most $Q = 1/(4(1-w))$ (the variance with mass $t$ on the apex is at most $(1-t)^2w + t(1-t)$), and projecting the full centre onto its affine span gives the exact squared circumradius $\rho - g^2\|v\|^2/(h^2 + \|v\|^2)$. Since $\rho > \mathcal{J}(s+1) \ge Q > w$, this gives $\|v\| \ge k|h|$ with $k^2 = (\rho - Q)/(Q - w)$. Among three vectors in a plane, two admit a unit $\beta$ with $\langle \beta, v\rangle \ge \|v\|/2$ for both (the bisector of two at angle $\le 2\pi/3$, or any choice if one vector is $0$). The two corresponding apices and the base lie in the half-space $\langle \beta, \cdot\rangle \ge k h/2$ (in the coordinates $(h, v)$), whose boundary is at distance $gk/\sqrt{4+k^2}$ from the full centre, which lies on the other side. Projecting the centre onto the boundary encloses that deletion in a ball of squared radius at most $\rho - \mathcal{H}$, $\mathcal{H} = (\rho - w)(\rho - Q)/(\rho + 3Q - 4w)$. With $a = 1/(1-2w) \le s$ one has $Q = \mathcal{J}(a+1)$ and
$$\frac1{1 - 2(\rho - \mathcal{H})} = a + \frac{4(Z - a)}{Z - a + 3},$$
which increases in $a$ for $Z - a > 1$ (derivative $1 - 12/(Z-a+3)^2 > 0$). So that deletion has squared radius at most $\mathcal{J}(s + 4(Z-s)/(Z-s+3)) = T$, a contradiction.

*Attainment.* Middle range: put $\mathcal{B} = (3/(Z-s) - 1)/2 \in (0,1)$, give the three edges among three apices squared length $1 - \mathcal{B}$ and all other pairs squared length $1$ (an equilateral triangle and a regular $(s-1)$-simplex in orthogonal subspaces, centres separated along a further axis). Minimising $\sum a_i^2 + 2\sum_{i<j}e_{ij}a_ia_j$ gives full squared radius $\mathcal{J}(Z) = r$ and deletion of any apex gives $\mathcal{J}(s + 2/(1+\mathcal{B})) = T_n(r)$. For $r \le \mathcal{J}(n-2)$: a regular $(n-3)$-simplex of squared radius $r$ with two vertices $p \pm v$ duplicated as $p \pm v'$, $v' \perp$ everything, $\|v'\| = \|v\|$; every deletion of a marked point leaves a full copy of the simplex. For $r \ge \mathcal{J}(n)$: the regular simplex of edge $1$. `deletion_radius/attainment_check.py` builds the middle-range and regular-simplex configurations for $n = 4, \dots, 8$ (four values of $r$ in each middle range), checks realisability, and computes every enclosing radius exactly by enumerating the faces of the probability simplex; the third-largest deletion radius equals $T_n(r)$ in all $25$ cases. It also checks $T_5(r) = (7 - 1/r)/12$ and $T_5(3/8) = 13/36$. $\square$


# 9. Verification

**What is in the archive.** Part I: `data/cert_r3092.txt` and `data/cert_r3090.txt` (the certificates, plain text integers); `verify/verify_3phase_exact.c` (C99, `__int128`, checks the positive-semidefinite condition (a) through a stored Cholesky factor and a Gershgorin bound on the integer residual); `verify/verify_independent_exact.py` (standard-library Python; ignores the stored Cholesky factor and checks (a) by Bareiss fraction-free elimination, all $17$ leading principal minors positive; computes $\pi$ bounds from Machin's formula); `verify/cleanroom/cleanroom_verify_cert_c99.c` (a second C99 verifier written separately, which assembles the $17\times17$ matrices from first principles); `verify/cleanroom/cleanroom_tamper_test.py` (eight file-level tampers); `verify/cleanroom/cleanroom_verify_borsuk_math.py` (SymPy/mpmath re-derivation of the identities in Section 3.1, the monotonicity of $\mu^2$, the centred-form identity, and the numerical point of Observation 3); `generator/` (the untrusted program that produced the certificate; not needed for checking). Part II: `supplement/` with one folder per result, listed in Table 1, and `supplement/run_supplement.sh`.

**Table 1. Part II checks and their independence.**

| Result | Programs (in `supplement/`) | Independent |
|---|---|---|
| Thm 4, Cor 6, Thm 12, Prop 13 (bound) | none (proofs in Sections 4, 7, 8) | — |
| Theorem 5 | `cylinder_join.py`; `join_referee.py` | 2 |
| Theorem 7 | `check.py`; `replay.cpp` (`midpoints/`) | 2 |
| Cor 8 (2nd proof), Case A | the same two, `--enlarged` | 2 |
| Cor 8 (2nd proof), Case B | `missing_anchor.py`; `replay_missing.py` | 2 |
| Lemma 9 ($r \ge 0.321$) | `threshold_check.py`; `threshold_replay.py` | 2 |
| Theorem 10 | `five_anchors/check.py` | 1 |
| Theorem 11, inner region | `replay_low.py`; `missing_anchor_360.py` | 2 |
| Theorem 11, outer region | `spikes.py` | 1 |
| Thm 12 constants; Prop 13 attainment | `graph_width/check.py`; `attainment_check.py` | 1 each |

The programs `join_referee.py`, `replay.cpp`, `replay_missing.py` and `threshold_replay.py` were written separately from the first program of their row and share no code with it; `replay_low.py` and `missing_anchor_360.py` run `replay_missing.py` and `missing_anchor.py` with the upper endpoint $0.36$ in place of $0.321$ and change nothing else. For Theorem 10 and the outer region of Theorem 11, an internal reviewer reported separate replays, which are not archived; we count these steps as checked by one archived program.

**Commands.** From the archive root: `bash verify/run_all.sh --symbolic` (Part I; the symbolic step needs `sympy` and `mpmath`; all other steps need only `clang` and Python 3) and `bash supplement/run_supplement.sh` (Part II; Python 3 standard library and `clang++`). Expected last lines: `ALL STEPS EXITED 0` and `SUPPLEMENT: ALL STEPS EXITED 0`.

**Fresh-archive run** (Apple M5 Max, Apple clang 21.0.0, Python 3.9.6; logs `logs/fresh_unzip_run.log` and `logs/fresh_unzip_supplement.log`): Part I, `verify/run_all.sh --symbolic`: 19 min 35 s wall on a machine shared with other jobs (C99 verifier on `cert_r3092.txt` $67$ s; Python verifier with its six mutations $326$ s, 4 worker processes; separately written C99 verifier $90$ s and $15$ s; tamper suite $11$ min; symbolic check $1.5$ s); on an otherwise idle machine the same steps took 6 min 49 s (27.5 s, 131 s, 35.6 s, 6.1 s, 203 s). Part II, `supplement/run_supplement.sh`: $36$ s wall, every step exit $0$, all four mutation tests rejected.

**Checks that can fail.** Every acceptance line is printed only after assertions. Part I: each verifier has six built-in mutations (radius increased, $h_0$ increased, a matrix entry decreased, a bound $m_0$ decreased, an invalid split, $c_{\mathrm{tot}}$ increased); all are rejected. The tamper suite changes the certificate file itself (last quadratic leaf, leaf-type flips, truncation, trailing data, header change); both C99 verifiers reject all of them. One tamper changes only the stored Cholesky factor: both C99 verifiers reject it and the Python verifier accepts it, which shows that the Python check of (a) does not use the stored factor. Part II: `run_supplement.sh` ends with four mutation tests that must fail and do: the first-interval cylinder centres moved by $0.02$ along $z$ (both cylinder programs fail), the rotation row of Section 5.1 perturbed (the orthogonality assertion fails), and the replay of Lemma 9 run from $r = 0.320$ (it leaves an interval unresolved).

**Floating point.** The Part I verifiers use no floating point (static scans in `run_all.sh`). In Part II, `midpoints/check.py` and `five_anchors/spikes.py` use floating point only to propose a supporting normal; the normal is then checked and used in exact integer arithmetic, and a bad proposal can only cause a fallback or a deeper subdivision. All other Part II programs use exact integers or rationals.

**What is not checked by machine.** Part I: the verifiers check the finite inequalities of Sections 3.1 to 3.5 (rational constants, trigonometric enclosures, the concentration and two-phase leaves, the tree and its leaves); they do not check the geometric reductions in prose (cone partition and compactness, active-support analysis, Lemmas 1 and 2 as arguments, the Haar-measure step), which are proved in Section 3 and are not formalised. Part II: the programs check the finite covering and polytope statements; the reductions to them (Sections 4 to 6), Theorem 4, Theorem 12 and the upper bound of Proposition 13 are proved in the text only.

# 10. Scope and limits

- Theorem 1 covers every bounded diameter-$1$ set in $\mathbb{R}^4$ with squared circumradius at most $773/2500$. It says nothing about $773/2500 < r \le 2/5$; the general question $b_4 = 5$ stays open.
- Theorems 5, 7, 10 and 11 and Corollaries 6 and 8 each assume extra structure (a cylinder with extremal circumradius; a prescribed ten-point, five-contact or five-point configuration). Theorem 12 restricts how a counterexample could be built from topologically $6$-chromatic graphs; it is not a partition result. Proposition 13 is an auxiliary sharp inequality.
- Corollary 6 gives no explicit $\varepsilon$.
- Theorem 10 and the outer region of Theorem 11 rest on one archived exact program each (Table 1). Proposition 13's upper bound and Theorem 4 are proved on paper; Proposition 13's attainment is checked for $n \le 8$ only, and is proved in the text for all $n$.
- The geometric reductions have been checked by internal reviewers and, for Part I, by a symbolic script; they have not had outside expert review.
- Observation 3 is a floating-point computation and indicates a limit of this particular method, not of the problem.
- Sources: we read the arXiv sources or abstract pages of arXiv:2610.39078v1 (Theorem 1, Proposition 5, Lemma 6), arXiv:2611.16775v1, arXiv:2611.17375v1 (Proposition 3 is the six-set small-radius partition), arXiv:math/0502452v2 (Definitions 2 and 4 and the examples after Definition 4), arXiv:0812.4346v1 (Section 1 and Proposition 2.5) and the arXiv source of arXiv:1304.7033v2 (Theorem 1, proof of Theorem 2, references). Borsuk (1933), Jung (1901), Lassak (1982), Kahn and Kalai (1993), Schütte (1963) and Tolmachev and Voronov (arXiv:2605.19068v1) are cited for their main results as reported elsewhere; we did not read them. The Zenodo records of Yu, Garman and Khalimonchik are cited from their titles and descriptions.
- All code in the archive is the author's, released under the MIT licence; no third-party code is included.

# 11. AI disclosure

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.

# Appendix A. Endpoints of Observation 3

At $r = 0.30925$ the four endpoints lie on the sphere $t = \sqrt r \approx 0.556103$, with $(s,d,f)$ coordinates $x_1$: $(0, 0.317655, 0)$; $y_3$: $(0.087442, 0.000001, -0.087442)$; $x_2$: $(0, 0.032253, 0)$; $y_2$: $(0.066278, 0, -0.066278)$.

# References

- A. Arman, A. Bondarenko, A. Prymak, D. Radchenko. Borsuk number in four dimensions is at most seven. arXiv:2610.39078v1 (2026).
- I. Bárány. The densest $(n+2)$-set in $\mathbb{R}^n$. Intuitive Geometry (1991), Coll. Math. Soc. János Bolyai 63, Elsevier, Amsterdam, 1994, pp. 7–10. As cited in Swanepoel (arXiv:1304.7033v2, reference [2]); not read.
- E. H. Bareiss. Sylvester's identity and multistep integer-preserving Gaussian elimination. Math. Comp. 22 (1968), 565–578. doi:10.1090/S0025-5718-1968-0226829-0.
- K. Borsuk. Drei Sätze über die $n$-dimensionale euklidische Sphäre. Fund. Math. 20 (1933), 177–190. doi:10.4064/fm-20-1-177-190.
- L. R. Chalmers. The four-dimensional Borsuk number is five or six. arXiv:2611.17375v1 (2026). Lean formalisation: doi:10.5281/zenodo.23966881.
- D. Garman. Borsuk's conjecture in dimension 4: five-ball covering for $R^2 \ge 123/320$. Zenodo, doi:10.5281/zenodo.24679029 (2026), not peer reviewed.
- H. W. E. Jung. Ueber die kleinste Kugel, die eine räumliche Figur einschliesst. J. Reine Angew. Math. 123 (1901), 241–257. doi:10.1515/crll.1901.123.241.
- J. Kahn, G. Kalai. A counterexample to Borsuk's conjecture. Bull. Amer. Math. Soc. 29 (1993), 60–62. doi:10.1090/S0273-0979-1993-00398-7.
- M. Kamiński, P. Medvedev, M. Milanič. The plane-width of graphs. J. Graph Theory 68 (2011), 229–245. arXiv:0812.4346v1.
- P. Khalimonchik. Barycentric variance reduction and Borsuk's partition conjecture for symmetric 4D bodies and perturbed two-tier polytopes in $\mathbb{R}^n$. Zenodo, doi:10.5281/zenodo.24351558 (2026), not peer reviewed.
- M. Lassak. An estimate concerning Borsuk partition problem. Bull. Acad. Polon. Sci. Sér. Sci. Math. 30 (1982), 449–451.
- ProofAtlas. Borsuk problem in four dimensions. https://www.proofatlas.ai/collaboration/borsuk-problem-r4/ (read 2026-12-04 and 2026-12-05).
- K. Schütte. Minimale Durchmesser endlicher Punktmengen mit vorgeschriebenem Mindestabstand. Math. Ann. 150 (1963), 91–98. doi:10.1007/BF01396584. Not read.
- G. Simonyi, G. Tardos, S. T. Vrećica. Local chromatic number and distinguishing the strength of topological obstructions. arXiv:math/0502452v2 (2007).
- K. J. Swanepoel. Equilateral sets and a Schütte theorem for the 4-norm. Canad. Math. Bull. 57 (2014), 640–647. arXiv:1304.7033v2.
- A. Tolmachev. Novel upper bounds for Borsuk numbers from contact points and spherical partitions. arXiv:2611.16775v1 (2026).
- A. Tolmachev, V. Voronov. Reducing the upper bound for the Borsuk number in $\mathbb{R}^4$ to 8. arXiv:2605.19068v1 (2026).
- Y. Yu. Borsuk's problem in dimension four: a five-ball cover for large circumradius. Zenodo, doi:10.5281/zenodo.24700352 (2026), not peer reviewed.
- Y. Yu. Four-dimensional Borsuk problem holds when $R^2 \ge (97/250)D^2$. Zenodo, doi:10.5281/zenodo.24773425 (2026), not peer reviewed.
