---
title: "Every Polyomino with at Least Three Cells Can Be Singled Out by Packing Exactly Two Copies"
subtitle: "The possible packing counts, an area bound $100tk^2$, a family that needs area of order $k^{3/2}$, and exact areas for bars, staircases and palindromic paths (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "26 December 2026 · doi:10.5281/zenodo.25656794 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype,float}
  - \floatplacement{figure}{!htbp}
  - \setlength{\emergencystretch}{4em}
  - \hbadness=10000
  - \AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

For a polyomino $P$ and a connected polyomino $F$ (a frame), let $\operatorname{pack}(P,F)$ be the largest number of disjoint copies of $P$ in $F$, with rotations and reflections allowed. The frame identifies $P$ at count $t\ge 1$ if $P$ is the only polyomino, of any size, whose packing number in $F$ equals $t$. Friedman asked in 2008 for the smallest identifying frames. We determine which counts can occur when the area is not restricted: every $t\ge 1$ if $P$ has one or two cells, and every $t\ge 2$ if $P$ has $k\ge 3$ cells. In each case a frame with at most $100tk^2$ cells exists. In particular two copies always suffice for $k\ge3$. For every $k\ge 253$ we give a $k$-cell polyomino without holes whose least identifying area lies between $k^{3/2}/25$ and $500k^{3/2}$, both at count two and over all counts. For straight bars and alternating staircases the least area at every count $t\ge 2$ is $\max\{kt,(k-1)(t+1)\}$. For monotone paths with a palindromic turn word the least area over all counts is $3(k-1)$. The proofs are on paper, except that sixteen small shapes are handled by an exact enumeration with the attached code. That a frame always exists was already credited to an anonymous contributor on Friedman's page, without a published proof or bound that we could find.

# 1. Introduction and prior work

A **polyomino** is a finite nonempty edge-connected set of cells of the square grid. It may have holes. Two polyominoes are the same **shape** if a grid isometry (translation, rotation or reflection) maps one to the other. A **copy** of $P$ is an image of $P$ under such an isometry. A shape $R$ **contains** $P$ if some copy of $P$ is a subset of $R$. Connected subsets of $P$ are its **subshapes**.

For a polyomino $P$ and a polyomino $F$, called a **frame**, $\operatorname{pack}(P,F)$ is the maximum number of pairwise disjoint copies of $P$ inside $F$. The copies need not cover $F$. We say that $F$ **identifies $P$ at count $t$** if $t\ge1$, $\operatorname{pack}(P,F)=t$, and $\operatorname{pack}(Q,F)\ne t$ for every shape $Q\neq P$ of any size. Let $T(P)$ be the set of counts at which $P$ can be identified, and let $A(P,t)$ be the least number of cells of a frame identifying $P$ at $t$.

Friedman introduced the question in July 2008 [1] and lists it as Problem 17 of his unsolved problems [2]. He asks for the smallest frame over all counts. The list asks whether such frames exist for all polyominoes without holes, and states the conjecture that minimal frames exist for all $k$-ominoes and that the number of copies required never exceeds $k$. It adds that an anonymous contributor proved existence. We found no published text of that proof, so we do not know which counts or areas it gives. Hu [3] determined the least areas for all 35 hexominoes, proved the lower bound restated as Lemma 1 below, and proved that $P$ has a frame whenever $P$ and all smaller polyominoes tile the plane. Friedman's page [1], in its version of 15 December 2026, also shows frames, described there as minimum, for all 35 hexominoes, credited to Mike Hermsen, with the same distribution of areas. Hu [4] proved that every heptomino has a frame with at most 5621 cells and found four exact minima. Hu's notes [5] record $3(k-1)$ as a known formula for straight bars and alternating staircases, which is the case $t=2$ of Theorem 3 below. A different problem, in which copies may overlap and nothing has to be singled out, is to find the smallest polyomino containing $N$ translates of a given one [6].

In August 2011 Friedman [7] asked a related question for rectangular frames: which polyominoes can be singled out by a packing number in some rectangle. There a polyomino is called super-distinguishable if it is the only one, of any size, with a certain packing number in some rectangle. The page lists some examples. It also reports that Berend van der Zwaag and George Sicherman showed that some polyominoes cannot be singled out by any rectangle, even among the polyominoes with equally many cells. So Theorem 1 does not hold with rectangular frames only.

![(a) A frame identifying the T tetromino at count two. The two disjoint copies are marked. The frame is one of the sixteen in Lemma 6. (b) Schematic, not to scale: the general frame of Section 4. The special arm $S$ ends in two copies $U,V$ of $P$. Each of three congruent ordinary arms carries terminal pieces, one for every way to delete a cell from $P$ and keep it connected, and a junction $z$ that repeats the surroundings of the centre $o$.](figures/fig1_construction.pdf){width=95%}

Figure 1 shows a small frame and the general construction. Table 1 places the results of this paper among these. We found no earlier statement of Theorems 1, 2 and 4, or of Theorem 3 for all $t$. We searched arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH, Zenodo, DataCite, TheoremSearch and GitHub on 26 December 2026. This is not a claim of priority.

| Source | Setting | Statement |
|:------------|:-----------------|:-----------------------------|
| Friedman [1], [2] | all polyominoes | question of least area; frames through five cells, several credited to George Sicherman; conjecture that minimal frames exist and need at most $k$ copies |
| Hermsen, credited in [1] | 35 hexominoes | a frame for each, described as minimum, with the same distribution of areas as in [3] |
| Anonymous, credited in [2] | all polyominoes | existence of a frame; no published proof or bound found |
| Hu [3] | 35 hexominoes; shapes that tile the plane together with all smaller shapes | exact least areas; existence of a frame; $t\ge2$ and $A(P,t)\ge\max\{kt,(k-1)(t+1)\}$ for all polyominoes with $k\ge3$ |
| Hu [4] | 108 heptominoes | a frame with at most 5621 cells; four exact minima |
| Hu [5] | bars, staircases | least area $3(k-1)$, recorded as known |
| Theorem 1 | all polyominoes | $T(P)=\{2,3,\dots\}$ for $k\ge3$; area at most $100tk^2$ |
| Theorem 2 | one shape for each $k\ge253$ | least area of order $k^{3/2}$ |
| Theorem 3 | bars, staircases, all $t\ge2$ | $A(P,t)=\max\{kt,(k-1)(t+1)\}$ |
| Theorem 4 | palindromic monotone paths | least area $3(k-1)$, attained at $t=2$ |

Table: Known results and the results of this paper.

# 2. Results

**Theorem 1.** Let $P$ be a polyomino with $k$ cells. Then $T(P)=\{1,2,3,\dots\}$ if $k\le2$, and $T(P)=\{2,3,4,\dots\}$ if $k\ge3$. For every $t\in T(P)$ some frame with at most $100tk^2$ cells identifies $P$ at $t$.

**Theorem 2.** Let $k\ge253$, $L=\lfloor(k+3)/4\rfloor$ and $H=k-3L+3$. Let
$$P=\bigl(\{0,\dots,L-1\}\times\{0,1,2\}\bigr)\cup\bigl(\{0\}\times\{3,\dots,H-1\}\bigr).$$
This polyomino has $k$ cells and no holes, and
$$\tfrac1{25}\,k^{3/2}\;\le\;\min_{t}A(P,t)\;\le\;A(P,2)\;\le\;500\,k^{3/2}.$$

**Theorem 3.** Let $P$ be a straight bar or an alternating staircase with $k\ge3$ cells. Then $A(P,t)=\max\{kt,(k-1)(t+1)\}$ for every $t\ge2$.

A **monotone path** is a sequence of cells in which each step goes right or up. Its **turn word** has one letter for each cell other than the two ends: 0 if the path goes straight there and 1 if it turns. A bar has turn word $00\cdots0$ and an alternating staircase $11\cdots1$.

**Theorem 4.** Let $P$ be a monotone path with $k\ge3$ cells whose turn word $X$ is a palindrome. Let $b$ be the letter different from the first letter of $X$. Then $\min_tA(P,t)=A(P,2)=3(k-1)$, and the monotone path with turn word $XbXX$ is a frame attaining it.

Theorem 1 concerns the smallest count when the area is free. It does not show that some frame of least area has count at most $k$, so that part of the conjecture in [2] stays open here.

Table 2 shows how the lemmas feed the theorems.

| Statement | Role | Uses | Proved in |
|:----------|:--------------------------|:--------------|:----------|
| Lemma 1 (Hu) | lower bound, exclusion of $t=1$ | | Section 3 |
| Lemma 2 | attaches a straight ray to $P$ without creating a new copy | | Section 4.1 |
| Lemma 3 | the frame has no accidental contacts or copies of $P$ | Lemma 2 | Section 4.3 |
| Lemma 4 | compares all other shapes with the ordinary arms | Lemma 3 | Section 4.4 |
| Lemmas 5, 6 | shapes excluded from the construction | code for Lemma 6 | Section 5 |
| Theorem 1 | all counts | Lemmas 1, 4, 5, 6, Theorem 3 | Section 6 |
| Lemma 7 | lower bound for Theorem 2 | Lemma 1 | Section 7 |
| Lemma 8 | shares deletions in one terminal piece | | Section 7 |
| Theorem 2 | area of order $k^{3/2}$ | Lemmas 4, 7, 8 | Section 7 |
| Theorems 3, 4 | exact areas | Lemma 1 | Section 8 |

Table: Proof map.

# 3. The lower bound

**Lemma 1 (Hu [3], Lemma "Deletion bound").** Let $F$ identify $P$ at $t$, where $P$ has $k\ge3$ cells. Then $t\ge2$. Every connected polyomino $Q$ obtained from $P$ by deleting one cell has $\operatorname{pack}(Q,F)\ge t+1$. Hence $|F|\ge\max\{kt,(k-1)(t+1)\}$.

*Proof.* If $t=1$ and $F\neq P$ as shapes, then $F$ itself has packing number one, a contradiction. If $F=P$, delete a leaf of a spanning tree of the adjacency graph of $P$. The remaining $k-1$ cells are connected and pack exactly once, since $2(k-1)>k$. This is again a contradiction, so $t\ge2$. Deleting a cell from each of $t$ disjoint copies of $P$ gives $\operatorname{pack}(Q,F)\ge t$, and equality is excluded. The area bounds follow by disjointness. $\square$

# 4. The construction

## 4.1 Attaching a ray

Consider a polyomino $P$ in its bounding box. Let $v\in P$ lie on a side of the box with outward unit normal $d$. The **ray** at $v$ consists of the cells $v+d,v+2d,\dots$. It meets no cell of $P$. The ray is **safe** for $P$ if $P$ is the only copy of $P$ in the union of $P$ and the ray. A **hook** is a bar with at least two cells together with one more cell attached beside one of its end cells. The **P-pentomino** is `###/##.`, where rows are separated by slashes and `#` marks a cell.

**Lemma 2.** Let $P$ have $k\ge4$ cells and be neither a bar, a hook, nor the P-pentomino. Then there is a cell $v$ with a safe ray such that the following holds. If $P\setminus v$ is connected, there are a connected set $Q\supseteq P\setminus v$ with at most $2k$ cells and a ray at a cell of $Q$ such that $Q$ together with this ray contains no copy of $P$.

*Proof.* Turn $P$ so that its box has height $H$ and width $W$ with $H\ge W\ge2$. The **end run** at the top is the number of consecutive rows, starting with the top row, that contain exactly one cell of $P$. Since $P$ is connected, the cells of an end run lie in one column. Define end runs at the bottom, left and right similarly. Among top and bottom if $H>W$, and among all four sides if $H=W$, choose a side with the largest end run and turn $P$ so that this side is the top. Let $a$ be its end run, and let $v$ be any cell of the top row.

*The upward ray at every top cell is safe.* Suppose a copy $C\ne P$ of $P$ lies in $P$ and the ray. Then $C$ uses a ray cell. The union has width $W$. So if $H>W$, the box of $C$ has height $H$ and width $W$, and the top side of $C$ corresponds to the top or bottom side of $P$. If $H=W$, it corresponds to one of the four sides. The ray cells and the top $a$ rows of $P$ contribute one cell per row, all in one column. As $C$ is not a bar, it reaches below these rows. Its end run at the top is therefore at least $a+1$, which contradicts the choice of $a$.

*Case $a=0$.* The top row has a second cell $w$. The ray at $w$ is safe for $P$, so $P\setminus v$ with the ray at $w$ contains no copy of $P$. Take $Q=P\setminus v$.

*From now on $a\ge1$.* Then $v$ is the only top cell and it is a leaf. So $Q_0=P\setminus v$ is connected and has height $H-1$. If a cell $w\ne v$ on a side of the box of $P$ has a safe ray and also lies on that side of the box of $Q_0$, then $Q=Q_0$ with this ray suffices, because the copy $P$ needs $v$.

*Case $H=W$.* A horizontal ray at a cell on the right side of $Q_0$ stays within the $H-1$ rows of $Q_0$. No copy of $P$ fits there. Take $Q=Q_0$.

*Case $H>W\ge3$.* If some cell of the bottom row has a safe downward ray, we are done. Suppose not. Number the columns $1,\dots,W$ and let $v$ be in column $x$.

We claim: if the bottom row is a single cell, in column $z$ say, then $z\in\{x,W+1-x\}$. Take a copy $C\neq P$ in the union of $P$ and the downward ray at that cell. It has height $H$ and width $W$ and uses $r\ge1$ ray cells, so it misses the top $r$ rows of $P$. It misses exactly $r$ cells of $P$. So each of these rows is a single cell, and $C$ contains all other cells of $P$. If the end run of $P$ at the bottom is $c$, that of $C$ is at least $c+r$. Hence the isometry from $P$ to $C$ exchanges top and bottom. It carries the single top cell of $P$ in column $x$ to the bottom cell of $C$ in column $z$. Since $C$ fills all $W$ columns, $z=x$ or $z=W+1-x$.

Choose a column $j\notin\{x,W+1-x\}$. It contains a cell of $Q_0$. Let $Q$ be $Q_0$ together with all cells of column $j$ from its highest cell in $Q_0$ up to the top row of $Q_0$. Then $Q$ is connected with at most $(k-1)+(H-2)\le2k$ cells. Add the upward ray in column $j$. Suppose a copy $C$ of $P$ lies in this set. The set has width $W<H$, so $C$ has height $H$ and fills all $W$ columns. As $Q$ has height $H-1$, the top row of $C$ is a single ray cell in column $j$. This row corresponds to the top row of $P$, which would force $j\in\{x,W+1-x\}$, or to the bottom row of $P$. In the second case the bottom row is a single cell in column $z$, which gives $j\in\{z,W+1-z\}=\{x,W+1-x\}$. Both are impossible.

*Case $H>W=2$.* Let $m$ be the number of rows with two cells. Then $k=H+m$, and $m\ge1$ because $P$ is connected and uses both columns. Column cells of $v$ remain in $Q_0$, since the row below $v$ has a cell in the column of $v$. So $Q_0$ still uses both columns, and it suffices to find a cell $w\neq v$ with a safe horizontal ray. Suppose a copy $C\neq P$ uses such a ray, starting beside $w$ in column $c$.

- *Subcase $m\ge2$.* Let $w$ be the cell of a single-cell row other than the top if there is one, and otherwise any cell below the top row. If $C$ has height $H$, it lies in column $c$ and the first ray column, so it has at most one row with two cells, a contradiction. Otherwise $C$ has width $H$ and height two. If it uses one column of $P$, it has at most $(H-1)+2<H+m$ cells. If it uses both columns of $P$, it has $H-2$ ray cells and needs $m+2$ cells of $P$ in two adjacent rows, one of them the row of $w$. So $m=2$ and the row of $w$ has two cells. By the choice of $w$, the top row is then the only single-cell row. Hence $H=3$ and $P$ is the P-pentomino, which is excluded.
- *Subcase $m=1$.* The rows above the double row lie in one column, and so do the rows below it. If the double row is the bottom row, $P$ is a hook, which is excluded. It is not the top row, as $a\geq1$. So it is an interior row. Let $w$ be the cell of the double row in the column $c$ with fewer cells (either one in a tie). Column $c$ has at most $(H+1)/2<H$ cells. If $C$ has height $H$, it lies in column $c$ and the first ray column, where it has at most one cell, so column $c$ has at least $H$ cells, a contradiction. Otherwise $C$ has width $H$ and height two. If it uses only column $c$ of $P$, it consists of a bar of $H$ cells ending in $w$ and one cell beside $w$, so it is a hook, which is excluded. If it uses both columns, then it has $H-2$ ray cells and three cells of $P$ in two adjacent rows, one of which is the row of $w$. The other of these rows is a single-cell row. So $C$ contains both cells of the double row, and hence a bar of $H$ cells, and the remaining cell $y$ lies next to one of them. In $P$ the double row is interior. So in $C$ the column with two cells is not an extreme column. It is therefore column $c$. Then $P$ is a bar of $H$ cells with a cell beside it, and that bar is the column with more cells. So column $c$ contains only $w$, although it also contains $y$, a contradiction.

In all cases the required cell or set exists. $\square$

## 4.2 The frame

A **cross** is a connected subset of the union of one horizontal and one vertical grid line that is not a bar. It has a centre, where the two lines meet, and between two and four **arms**, whose lengths count the cells without the centre. For the rest of this section $P$ has $k\geq4$ cells and is not a bar, not a hook, not the P-pentomino, and not a cross with all arms of length at most two. So if $P$ is a cross, then either it has at least three arms and one of length at least three, or it has exactly two arms, both of length at least two and one of length at least three.

For a unit direction $d$ let $e$ be its left quarter turn. A **block** in direction $d$ is a path of six steps. If $P$ is not a cross, all six steps are $d$. If $P$ is a cross, the steps are $d,d,e,d,d,-e$. A **link** consists of $5k$ blocks followed by two steps $d$. It has $30k+2$ cells, and its displacement is $Md$ with $M=30k+2$ if $P$ is not a cross and $M=20k+2$ if $P$ is a cross. A **stem** consists of $k$ blocks followed by $2k$ steps $d$ and has $8k$ cells. The base of a path is not counted among its cells.

Let $v$ be the cell from Lemma 2 and let $U$ be a copy of $P$, placed so that its safe ray points towards the base of a stem. Place a second copy $V$ of $P$ just beyond the side of $U$ opposite to $v$, so that exactly one cell of $U$ is adjacent to exactly one cell of $V$. This is possible: translate $V$ so that the first cell of its nearest row or column is opposite the last cell of the farthest row or column of $U$. Put $B=U\cup V$.

*Special arm.* From the centre $o=(0,0)$ draw a stem to the south. Attach $U$ to its end at $v$, so that the last $2k$ cells of the stem lie on the safe ray of $U$. This stem together with $B$ is the special arm $S$.

*Terminal pieces.* For every cell $u\neq v$ with $P\setminus u$ connected, the piece $T_u$ is $U\setminus u$, attached at $v$. If $P\setminus v$ is connected, the piece $T_v$ is the set $Q$ of Lemma 2, attached along the ray given there. Let $m$ be the number of pieces. A spanning tree of $P$ has at least two leaves, so $2\le m\le k$.

*Ordinary arms.* The east arm $O$ starts at $o$ with $m+1$ consecutive links to the east. At $(jM,0)$ for $1\le j\le m$ attach a stem to the north that ends in the $j$-th terminal piece. At $z=((m+1)M,0)$ attach a further link to the east, a link to the south, and a stem to the north with no piece at its end. In these three paths at $z$ use the right quarter turn in place of $e$. The north and west arms are the images of $O$ under quarter turns about $o$. Let $F_2$ be the union of $o$, $S$ and the three ordinary arms.

*The junction $z$.* Read backwards from $z$, the incoming link is a link to the west with right quarter turns. So the reflection in the horizontal axis, followed by the translation taking $o$ to $z$, maps $o$, the stem of $S$ and the first link of each ordinary arm onto $z$, the bare stem at $z$ and the four-way surroundings of $z$ in $O$.

## 4.3 No accidental contacts and no accidental copies

**Lemma 3.** (i) $F_2$ is connected with at most $200k^2$ cells. The components of $F_2\setminus o$ are $S$ and the three ordinary arms. Each terminal piece, and $B$, is joined to the rest of $F_2$ by a single edge. (ii) No copy of $P$ contains $o$ or meets an ordinary arm. The only copy of $P$ in $S\setminus V$ is $U$.

*Proof.* (i) Links and stems stay within one cell of their axis. Every path leaves a junction, and every link enters one, with two straight steps. Hence the cells of two perpendicular paths at a junction that are closest to each other, apart from the four neighbours of the junction, are of the form $(2,\pm1)$ and $(\pm1,2)$ up to symmetry, and these are not adjacent. In a bent path the sideways steps are two steps apart along the axis, so a path has no contacts with itself.

A piece with its stem reaches at most $10k$ from the axis of its arm and at most $2k$ sideways from the axis of its stem. Therefore, apart from its links, the arm $O$ lies in the union of
$$\{x\ge M-2k,\ 0\le y\le10k\}\quad\text{and}\quad\{x\ge(m+1)M-1,\ |y|\le M\},$$
and $|y|\le1$ on its horizontal links. Successive stems are $M\ge20k+2$ apart, so the pieces of $O$ are separated from one another and from the paths at $z$. The other two arms lie in the images of these sets under quarter turns, and $S$ lies in $\{|x|\le2k,\ -10k\le y\le-1\}$. As $M-2k\ge18k+2$, $m\geq2$ and $(m+1)M-1>M+1$, these sets are pairwise not adjacent. Each piece lies beyond the end of its stem in the direction of the stem, and touches the stem only at its attachment cell, because the ray in Lemma 2 leaves through a side of the bounding box. The same holds for $U$, and $V$ lies on the far side of $U$.

An ordinary arm has $m+3$ links, $m$ stems with pieces of at most $2k$ cells, and one bare stem. So
$$|F_2|\le1+10k+3\bigl((m+3)(30k+2)+10km+8k\bigr)\le120k^2+310k+19\le200k^2 .$$

\(ii) First let $C$ be a set of $k$ connected cells that meets neither a terminal piece nor $B$. It lies in the union of the links, the stems and $o$. If $P$ is not a cross, all paths are straight and any two junctions are more than $k$ steps apart. So $C$ lies in one horizontal and one vertical line, and $C$ is a bar or a cross, not a copy of $P$. If $P$ is a cross with at least three arms, the centre of a copy would be a cell with three neighbours, hence a junction. Every path at a junction turns after two steps, so no arm has length three, a contradiction. If $P$ is a cross with two arms, the centre of a copy is a junction or a turn of a path. At a junction both arms have length at most two. At a turn of a path one of the two arms is a sideways step, of length one. Both are impossible.

Now let $C$ be a copy of $P$ that meets a terminal piece. As $|C|=k$, it lies in the piece and the last $2k$ cells of its stem. For $T_u$ with $u\neq v$ this is part of $P$ with its safe ray, without the cell $u$, so it contains no copy of $P$. For $T_v$ use Lemma 2. Finally let $C$ meet $U$ but not $V$. It lies in $U$ and its safe ray, so $C=U$. $\square$

## 4.4 Comparison with all other shapes

Let $J=S\setminus V$, the stem of $S$ together with $U$.

**Lemma 4.** (i) $\operatorname{pack}(P,F_2)=2$, and the only pair of disjoint copies of $P$ in $F_2$ is $U,V$. (ii) If a shape $R$ does not contain $P$ and fits in $J$, then it fits in $O$. (iii) If a shape $R$ does not contain $P$ and $\operatorname{pack}(R,F_2)\ge2$, then it fits in $O$.

*Proof.* (i) By Lemma 3 every copy of $P$ lies in $S$. Let $C,C'$ be disjoint copies. If one of them, say $C$, contained cells of both $U$ and $V$, it would use the only edge between $U$ and $V$. Then $C'$ does not use this edge. So $C'$ lies in $J$, whence $C'=U$, or in $V$, whence $C'=V$. In both cases $C'$ meets $C$. So neither copy uses that edge, and each is $U$ or $V$. There may be further copies of $P$ that contain cells of both $U$ and $V$, but each of them meets $U$ and $V$.

\(ii) Let $C$ be a copy of $R$ in $J$. If $C\subseteq U$, then $C\neq U$. Starting from $C$, add the remaining cells of $U$ one at a time so that the set stays connected. If $u$ is the last cell added, then $U\setminus u$ is connected and contains $C$. The piece $T_u$ contains a copy of $P\setminus u$, so $R$ fits in $O$. If $C$ lies in the stem, it fits in the bare stem at $z$. Otherwise $C$ meets both. The stem touches $U$ only at $v$, so $C\cap U$ is connected and contains $v$. It is a proper subset of $U$. As before, $C\cap U\subseteq U\setminus u$ with $U\setminus u$ connected, and here $u\ne v$ because $v\in C$. The piece $T_u$ is attached at $v$ to a stem of the same form as in $S$. So $R$ fits in $O$.

\(iii) Let $C,C'$ be disjoint copies of $R$. If one of them lies in an ordinary arm, then $R$ fits in $O$ by congruence. Suppose neither does.

If $C$ contains $o$, then $C'$ lies in $S$, so $|R|\le10k$. If $C$ met $B$, it would contain the $8k$ cells of the stem. Then $C'$ would lie in $B$ and have fewer than $2k$ cells, a contradiction. So $C$ avoids $B$. Since $|C|\le10k<30k+2$, it reaches no other junction. So $C$ lies in $o$, the stem of $S$ and the first links of the ordinary arms. By the description of $z$ in Section 4.2, $R$ fits in $O$.

If neither copy contains $o$, both lie in $S$. At most one of them uses the edge between $U$ and $V$. The other lies in $J$ or in $V$. In the first case (ii) applies. In the second case $R$ is a proper subshape of $P$, so it fits in $U\subseteq J$ and (ii) applies again. $\square$

The proofs of Lemma 4 (ii), (iii) use only the following about the terminal pieces, and this remark is used in Section 7: together with its stem, no piece contains $P$; $O$ contains a copy of $P\setminus u$ for every connected $P\setminus u$; and for $u\ne v$ it contains a copy of $P\setminus u$ together with a complete stem attached at $v$.

# 5. The remaining shapes

The construction excludes bars, hooks, the P-pentomino and crosses with all arms of length at most two. Bars are covered by Theorem 3, whose proof in Section 8 uses only Lemma 1. For the others we use small frames with a stronger property:

> $(\ast)$ $\operatorname{pack}(P,F)=2$, every proper subshape $Q$ of $P$ has $\operatorname{pack}(Q,F)\ge3$, and every shape that is not a subshape of $P$ has $\operatorname{pack}(Q,F)\le1$.

**Lemma 5.** Let $P$ be a hook whose bar has $a+1$ cells, $a\ge2$. The following set $F$ of $3a+6$ cells has property $(\ast)$:
$$\{(x,\pm1):0\le x\le a\}\cup\{(x,0):-a-1\le x\le0\}\cup\{(1,2),(-a-1,1)\}.$$

*Proof.* Put $c=(0,0)$. The set $F\setminus c$ has three components: a left one, which is a copy of $P$; a bottom bar with $a+1$ cells; and a top one, a bar of $a+1$ cells with an extra cell above its second cell. The top component has $a+2=k$ cells and is not a copy of $P$ since $a\ge2$. The left component and the bottom bar with $c$ are two disjoint copies of $P$. In a set of disjoint copies at most one contains $c$ and at most one lies in the left component, so $\operatorname{pack}(P,F)=2$.

Every proper subshape of $P$ lies in the bar with $a+1$ cells or in the hook with $a+1$ cells. The bar occurs in the three rows $y=1$, $y=0$ (for $-a-1\le x\le-1$) and $y=-1$. The smaller hook occurs in the left component, in the top component as $(1,1),\dots,(a,1),(1,2)$, and as $(0,-1),\dots,(a-1,-1)$ with $c$. These triples are disjoint, so all proper subshapes pack at least three times.

Let $Q$ not be a subshape of $P$ and let $C,C'$ be disjoint copies of $Q$. One of them, say $C$, avoids $c$. It does not lie in the left component or in the bottom bar, whose connected subsets are subshapes of $P$. So it lies in the top component. A connected subset of the top component that is not a subshape of $P$ contains $(1,2)$, $(1,1)$, $(0,1)$ and $(2,1)$. So $Q$ has a cell with three neighbours. The only cells of $F$ with three neighbours are $(1,1)$ and $c$, and all three neighbours of each are needed. Both have $(0,1)$ as a neighbour, so $C$ and $C'$ intersect, a contradiction. $\square$

**Lemma 6.** For the P-pentomino and for each of the 15 crosses with all arms of length at most two, the frame listed in `verify/small.txt` has property $(\ast)$. The largest of these frames has 26 cells.

*Proof.* By exact enumeration. The program `check.py` generates the crosses from all arm lengths in $\{0,1,2\}$ and compares them with the list. For each frame $F$ it generates every connected subset with at most $|F|/2$ cells by adding neighbouring cells, and groups the subsets by shape. Larger connected subsets cannot pack twice. For every shape it searches all pairs of disjoint placements and, for each pair, a third one. There are 14,873 subsets in 7,847 classes. In every frame each class with a disjoint pair is a subshape of the target, and the target is the only class with a disjoint pair but no disjoint triple. The program `stress.py` tests property $(\ast)$ again for all 16 frames with separately written code. $\square$

The frame for the P-pentomino is the example that Friedman's page [1] credits to George Sicherman. We did not compare the other listed frames with the examples there.

# 6. Proof of Theorem 1

*Small $k$.* For $k\le2$ take a straight strip of $kt$ cells. The bar with $j$ cells packs $\lfloor kt/j\rfloor$ times, which equals $t$ only for $j=k$: this is immediate for $j>k$, and for $k=2$, $j=1$ the number is $2t$. Other shapes do not occur. Now let $k\ge3$. Lemma 1 excludes $t=1$. Let $t\ge2$.

*Bars.* Theorem 3 gives a frame with $\max\{kt,(k-1)(t+1)\}\le100tk^2$ cells.

*Shapes of Lemmas 5 and 6.* Let $G_2$ be the frame with property $(\ast)$. For $i=3,\dots,t$ let $G_i$ be $G_{i-1}$ with a new copy $V_i$ of $P$, placed one column to the right of $G_{i-1}$ and joined to it by exactly one edge. To do this, put the lowest cell of the leftmost column of $V_i$ beside the highest cell of the rightmost column of $G_{i-1}$. In a set of disjoint copies of a shape in $G_i$, at most one uses the new edge, and the others lie in $G_{i-1}$ or in $V_i$.

- $\operatorname{pack}(P,G_i)=\operatorname{pack}(P,G_{i-1})+1$. A copy of $P$ meeting $V_i$ is $V_i$ itself or uses the new edge and so meets $V_i$ in a set containing the endpoint of that edge. Hence at most one of a set of disjoint copies meets $V_i$. So $\operatorname{pack}(P,G_t)=t$.
- A proper subshape of $P$ gains at least one placement at each step, so its number in $G_t$ is at least $3+(t-2)=t+1$.
- A shape that is not a subshape of $P$ does not fit in $V_i$. It gains at most one at each step, so its number is at most $1+(t-2)=t-1$.

So $G_t$ identifies $P$ at $t$. Its area is at most $\max\{26,3k\}+(t-2)k\le100tk^2$.

*All other shapes.* These have $k\ge4$ and satisfy the assumptions of Section 4. Let $w_1$ be the eastern end of $F_2$, that is, the last cell of the eastward link at $z$. Then $w_1=(D,0)$ with $D=(m+2)M$. Put $w_i=(iD,0)$. For $i=1,\dots,t-2$ add the translates $O_i=O+w_i$ and $J_i=J+w_i$, where $O$ and $J$ are regarded as based at $o$. The eastern end of $O_i$ is $w_{i+1}$. Call the result $F_t$.

*Contacts.* $O_i$ and $J_i$ touch the earlier part only through edges at $w_i$, and do not touch each other. Indeed the link entering $w_i$ and the paths leaving it start with two straight steps at $w_i$, as at the other junctions. The perpendicular paths of the previous arm lie at least $M-1$ columns to the left of $w_i$, whereas $J_i$ stays within $2k$ columns of $w_i$. The other parts of $O_i$ are at least $M-2k$ columns to the right of $w_i$. The north, west and special arms lie in $x\le M+1$, while $D\ge4M$.

*Copies of $P$.* The argument of Lemma 3 (ii) applies to $F_t$ without change, since every path at $w_i$ is straight for more than $k$ steps if $P$ is not a cross, and turns after two steps if it is. So the copies of $P$ in $F_t$ lie in $S$ or are the copies $U_i=U+w_i$. By Lemma 4 (i), $\operatorname{pack}(P,F_t)=2+(t-2)=t$, and every set of $t$ disjoint copies contains both $U$ and $V$.

*Larger shapes containing $P$.* Suppose $R\neq P$ contains $P$ and $R$ has $t$ disjoint copies in $F_t$. They contain $t$ disjoint copies of $P$, among them $U$ and $V$. The two copies of $R$ containing $U$ and $V$ are larger than $P$ and together cover $B=U\cup V$, so each contains a cell outside $B$. As $B$ is joined to the rest by a single edge, both contain the end $v$ of this edge in $B$. This contradicts disjointness.

*Shapes not containing $P$.* Let $R$ be such a shape. If $R$ fits in $O$, it packs at least $3+(t-2)=t+1$ times, once in each of the ordinary arms and the $O_i$. If not, then $\operatorname{pack}(R,F_2)\le1$ and $R$ does not fit in $J$, by Lemma 4. Consider disjoint copies of $R$ in $F_t$. At most $t-2$ of them contain one of $w_1,\dots,w_{t-2}$. Each of the others lies in $F_2$, in some $O_i$ or in some $J_i$, hence in $F_2$. There is at most one such copy. So $\operatorname{pack}(R,F_t)\le t-1$.

Therefore $F_t$ identifies $P$ at $t$. Each pair $O_i,J_i$ has at most $(m+3)(30k+2)+10km+8k+9k\le40k^2+109k+6\le100k^2$ cells. So $|F_t|\le200k^2+100(t-2)k^2=100tk^2$. $\square$

# 7. A family with area of order $k^{3/2}$

In this section $k\ge253$, and $L$, $H$ and $P$ are as in Theorem 2. Then $L\ge64$, $L\le H\le L+3$ and $k=3L+H-3$. Figure 2 (a) shows the shape. It has no holes.

![(a) The shape of Theorem 2, drawn with $L=12$, $H=13$. (b) Schematic: the piece of Lemma 8 with $L=12$, $q=4$, three bands and shortened columns; the theorem needs $L\ge64$ and longer columns. Crosses mark the holes. The shaded cells form a copy of $P$ without the cell $(9,1)$, whose place is taken by the hole of band 0.](figures/fig2_area_family.pdf){width=92%}

**Lemma 7.** If $F$ identifies $P$ at some count $t$, then $|F|\ge L\sqrt{(L-2)/8}$.

*Proof.* For $1\le i\le L-2$ let $u_i=(i,1)$ and $D_i=P\setminus u_i$, which is connected. By Lemma 1 there are $t+1$ disjoint copies of $D_i$ in $F$. Write them as $g(D_i)$ with isometries $g$. We claim that the full copies $g(P)$ are pairwise disjoint as sets of grid cells, whether or not they lie in $F$. Suppose $x\in g(P)\cap g'(P)$. The copies of $D_i$ are disjoint, so $x$ is the added cell of one of them, say $x=g(u_i)$. All four neighbours of $u_i$ lie in $D_i$, so all four neighbours of $x$ lie in $g(D_i)$. If also $x=g'(u_i)$, the copies of $D_i$ share these neighbours, a contradiction. So $x\in g'(D_i)$. As $g'(P)$ is connected, it contains a neighbour $y$ of $x$. Since $y\in g(D_i)$, it is not in $g'(D_i)$, so $y=g'(u_i)$. Then all neighbours of $y$ lie in $g'(D_i)$. Every neighbour of $u_i$ in $P$ has at least two neighbours in $P$. So $y$ has a neighbour other than $x$ in $g(P)$, which lies in $g(D_i)$ and in $g'(D_i)$, a contradiction.

Since $P$ does not pack $t+1$ times, one of these isometries, call it $g_i$, has $g_i(u_i)\notin F$, while $g_i(D_i)\subseteq F$. If $g_i=g_j$ for $i\neq j$, then $g_i(u_i)\in g_j(D_j)\subseteq F$, a contradiction. So $g_1,\dots,g_{L-2}$ are distinct. An isometry is determined by its linear part, for which there are eight choices, and the image of $(0,0)$. So the cells $g_i(0,0)$ take at least $(L-2)/8$ different values.

The bottom row and the left column of $P$ have $L$ and $H\ge L$ cells and do not contain $u_i$. So each cell $g_i(0,0)$ lies in a row and in a column of the grid that both contain at least $L$ cells of $F$. There are at most $|F|/L$ such rows and at most $|F|/L$ such columns. Hence $(L-2)/8\le(|F|/L)^2$. $\square$

*Lower bound in Theorem 2.* We have $L\ge k/4$ and $L-2\ge\frac{31}{32}L$. So $|F|^2\ge L^2(L-2)/8\ge\frac{31}{256}\cdot\frac{k^3}{64}\ge\frac{k^3}{625}$.

For the upper bound we use the frame $F_2$ of Section 4 with fewer terminal pieces. $P$ is not a cross, so all paths are straight. It contains a $3\times L$ rectangle, so it is not among the excluded shapes. The end run at the top is $H-3$, and at the other sides it is zero. So in the proof of Lemma 2 we may take $v=(0,H-1)$ with the upward ray. Put $q=\lceil\sqrt L\rceil$.

If $P\setminus u$ is connected, then $u=v$ or $u$ lies in the bottom three rows, because all other cells of the first column above them are cut vertices. A cell $u=(x,r)$ with $r\le2$ and $x<2q$ gets its own piece $T_u$ (if $P\setminus u$ is connected), and so does $v$. These are at most $6q+1$ pieces. All cells $(x,r)$ with $2q\le x\le L-1$ and $0\le r\le2$ are served by one more piece $R$. Sort them into six lists according to $r$ and the parity of $x$. Split each list, in increasing order of $x$, into groups of at most $q$ consecutive entries. The number $G$ of groups satisfies $G\le3q+6$, since each list has at most $(L-2q+1)/2$ entries and $L\le q^2$. For group number $j$, $0\le j<G$, let $r_j$ be its row and $h_j$ its largest $x$.

The set $R$ is the union of

- the **bands** $\{0,\dots,L+2q-3\}\times\{4j,4j+1,4j+2\}$ for $0\le j<G$, each without the one cell $(h_j,4j+r_j)$, called its hole;
- the **columns** $\{x\}\times\{0,\dots,4G+H+8k\}$ for $x=0,2,\dots,2q-2$.

**Lemma 8.** The set $R$ is connected and contains no copy of $P$, even together with the downward ray at $(0,0)$. For every $(x,r)$ with $2q\le x\le L-1$ and $0\le r\le2$ it contains a copy of $P\setminus(x,r)$ together with $8k$ further cells on the ray at $v$.

*Proof.* The holes have $h_j\ge2q$, so they do not lie in the columns. Every band is connected, also without its hole, since it has three rows, and every column meets every band. So $R$ is connected.

A copy of $P$ contains a rectangle with $L$ rows and three columns or with three rows and $L$ columns. In the rows $4j+3$ and in the rows above all bands, no two horizontally adjacent cells belong to $R$, and the same holds for the rows of the added ray. Any four consecutive rows contain such a row. So a rectangle of the first kind does not fit. One of the second kind has to lie in the three rows of a band. It occupies $L$ consecutive columns among $0,\dots,L+2q-3$, and so it contains all columns from $2q-2$ to $L-1$. One of these is $h_j$, the column of the hole, a contradiction.

Let $(x,r)$ belong to group $j$, so $r=r_j$, and translate $P$ by $(h_j-x,4j)$. The number $h_j-x$ is even and lies between $0$ and $2q-2$. So the first column of $P$ and the first $8k$ cells of the ray at $v$ go to one of the columns, whose height is sufficient since $4j+H-1+8k\leq4G+H+8k$. The three rows of $P$ go into band $j$, and exactly the cell $(x,r)$ goes to the hole. $\square$

*Upper bound in Theorem 2.* Use as terminal pieces the at most $6q+1$ sets $T_u$ and the set $R$, attached to the end of its stem at the cell $(0,0)$ along the downward ray. So $m\le6q+2$. By Lemma 8 and Section 4 these pieces have the properties listed after Lemma 4.

We check the geometry. The width of $R$ is $L+2q-2<2k$. Its height is $4G+H+8k+1\le12q+24+L+3+8k+1<10k$, because $q\le L/8+1$ for $L\ge64$ and $2k\ge8L-6$. So $R$ and its stem reach less than $18k$ from the axis of the arm and less than $2k$ to the side of the axis of the stem. As $M=30k+2$, we have $M-2k>18k$, and the separation argument in the proof of Lemma 3 (i) holds with $18k$ in place of $10k$ for the ordinary arms. Lemma 3 (ii) holds because $R$ with the ray contains no copy of $P$. So Lemma 4 holds, and the proof of Theorem 1 for $t=2$ shows that the new frame $F$ identifies $P$ at two.

Finally we count cells. The bands have at most $3\cdot2k\,(3q+6)$ cells and the columns at most $10kq$, so $|R|\le28qk+36k$. Hence
$$|F|\le1+10k+3\bigl((6q+5)(30k+2)+10k(6q+1)+16k+28qk+36k\bigr)=804qk+646k+36q+31 .$$
Since $L\le(k+3)/4$ and $k\ge253$, we have $q\le\sqrt L+1\le0.566\sqrt k$. So $|F|\le(455.1+40.7+0.1)\,k^{3/2}<500k^{3/2}$. $\square$

# 8. Paths

A monotone path with $N$ cells is determined up to isometry by its turn word, which has $N-2$ letters, and two such paths are the same shape exactly when their words agree up to reversal. Its connected subsets are its intervals. For the word $W$ of a path whose cells are numbered from $0$, the factor of length $n$ starting at position $i$ of $W$ is the word of the interval of cells $i,\dots,i+n+1$. If every letter of $W$ is replaced by the other one, equality of words up to reversal is preserved. So packing numbers of corresponding shapes are the same, and bars and alternating staircases are exchanged. Figure 3 shows an example for each theorem.

![Frames of least area, drawn exactly. (a) Theorem 3: an L-shaped frame identifying the bar with four cells at count three. Three disjoint bars are marked. (b) Theorem 4: the path with turn word $XbXX$ for $X=010$, which identifies the five-cell path with word $X$ at count two. Two disjoint copies are marked.](figures/fig3_paths.pdf){width=92%}

*Proof of Theorem 3.* Lemma 1 gives the lower bound. By the remark on exchanging letters we may assume that $P$ is a bar. Let $F$ be L-shaped, with a short arm of $k$ cells and a long arm of $N$ cells that share the corner cell. So $|F|=k+N-1$. A connected subset of $F$ that is not a bar contains the corner. So its shape packs at most once, and $1<t$. A bar with more than $k$ cells fits only in the long arm.

*Case $t\le k-1$.* Let $N=(k-1)t$. Then $|F|=(k-1)(t+1)\ge kt$. For the bar with $k$ cells, giving the corner to the short arm yields $1+\lfloor((k-1)t-1)/k\rfloor=1+(t-1)=t$ copies, because $1\le t+1\le k$. Not using the short arm yields at most $\lfloor(k-1)t/k\rfloor\le t-1$. So $\operatorname{pack}(P,F)=t$. A bar with $j\le k-1$ cells packs at least once in the short arm without the corner and at least $t$ times in the long arm. A bar with $j\ge k+1$ cells packs at most $\lfloor(k-1)t/j\rfloor<t$ times.

*Case $t\ge k$.* Let $N=k(t-1)+1$. Then $|F|=kt\ge(k-1)(t+1)$. The bar with $k$ cells packs $1+(t-1)=t$ times, and not more by area. A bar with $j\le k-1$ cells packs at least $1+\lfloor(k(t-1)+1)/(k-1)\rfloor=t+\lfloor t/(k-1)\rfloor\ge t+1$ times. A bar with $j\ge k+1$ cells packs at most $\lfloor(k(t-1)+1)/(k+1)\rfloor\le t-1$ times.

In both cases $F$ identifies $P$ at $t$ and its area equals the lower bound. $\square$

For $k=6$ and $t=2$ this is the 15-cell frame of the straight hexomino shown on Friedman's page [1]. The page also shows a frame of least area for the straight pentomino, with 12 cells and a different shape.

*Proof of Theorem 4.* Put $n=k-2\ge1$, so $X$ has length $n$. Let $a$ be the first letter of $X$, which is also the last. Let $F$ be the monotone path with word $W=XbXX$. It has $3n+3=3(k-1)$ cells. By Lemma 1, $A(P,2)\geq3(k-1)$ and $A(P,t)\ge4(k-1)$ for $t\ge3$. So it suffices to show that $F$ identifies $P$ at two. Number the positions of $W$ from $0$. The letter $b$ stands at position $n$. We write $XX$ for the last $2n$ letters of $W$. As $X$ is a palindrome, the reversal of a factor of $XX$ is again a factor of $XX$.

*1. $P$ packs exactly twice.* The factors $X$ at positions $0$ and $2n+1$ give disjoint copies. Three copies would need $3n+6$ cells.

*2. Proper subshapes of $P$ pack at least three times.* It is enough to consider the subshapes with $n+1$ cells, obtained by deleting an end cell. As $X$ is a palindrome, deleting either end gives the same shape. The cells $0,\dots,n$, the cells $n+1,\dots,2n+1$ and the cells $2n+2,\dots,3n+2$ are three disjoint copies of it, contained in the occurrences of $X$ at positions $0$, $n+1$ and $2n+1$.

*3. A shape with fewer than $k$ cells that is not a subshape of $P$ packs at most once.* Its word $Y$ is not a factor of $X$. So every occurrence in $W$ contains position $n$, or contains the last letter of the first $X$ and the first letter of the second $X$ in $XX$. Two occurrences of the same kind give intersecting intervals. If two copies are disjoint, there is one of each kind. So, up to reversal of one side, $sbp=s'p'$ with suffixes $s,s'$ and prefixes $p,p'$ of $X$, where $s'$ and $p'$ are nonempty. The reversal of $s'p'$ again has this form, because $X$ is a palindrome. If $|s'|\le|s|$, then $|p'|>|p|$, and reversing both sides exchanges the roles of suffixes and prefixes. So we may assume $|s'|>|s|$. Then $s'=sbg$ and $p=gp'$ for a possibly empty word $g$. Let $\delta=|g|$. Since $gp'$ is a prefix of $X$, the letter of $X$ with index $\delta$ is the first letter of $p'$, which is $a$. Since $bg$ is a suffix of $X$, the letter with index $n-1-\delta$ is $b$. But $X$ is a palindrome, so these letters are equal, a contradiction.

*Slot counts.* For a cyclic word with $\nu\geq1$ letters $a$, let $h(\zeta)$ for $\zeta\in\mathbb Z/\nu$ be the number of letters $b$ between two cyclically consecutive letters $a$. Two cyclic words agree if and only if their functions $h$ agree up to a shift of $\mathbb Z/\nu$. For $X$, choose slot $0$ to be the one between the last and the first letter of $X$. Then $h(0)=0$ and, since $X$ is a palindrome, $h(-\zeta)=h(\zeta)$. Let $\varepsilon_\zeta$ be the function that is $1$ at $\zeta$ and $0$ elsewhere.

*4. A shape with more than $k$ cells packs at most once.* It suffices to consider words $Y$ of length $n+1$. Suppose there are disjoint occurrences at positions $i<i'$. Then $i'\ge i+n+3$, and since $i'\le2n$ we have $i\le n-3$. So the first occurrence contains position $n$ and equals $x_i\cdots x_{n-1}\,b\,x_0\cdots x_{i-1}$, where $X=x_0\cdots x_{n-1}$. It is a rotation of $Xb$. The second lies in $XX$ and equals $x_\rho\cdots x_{n-1}x_0\cdots x_\rho$ for some $\rho$. It is a rotation of $X$ with the letter $x_\rho$ doubled. The two words agree up to reversal, and the reversal of the second has the same form. Counting letters gives $x_\rho=b$. So as cyclic words they have slot counts $h+\varepsilon_0$ and $h+\varepsilon_\sigma$ with $h(\sigma)\ge1$. As $h(0)=0$, the first function has one zero fewer than $h$, and the second has as many zeros as $h$. So they do not agree up to a shift, a contradiction.

*5. A shape with $k$ cells other than $P$ packs at most once.* Let its word $Y$, of length $n$, have disjoint occurrences at positions $i<i'$. Then $i'\ge i+n+2$ and $i'\le2n+1$. So $i\leq n-1$, and the second occurrence lies in $XX$ and is a rotation of $X$. If $i=0$, the first occurrence is $X$ and $Y=X$. Let $i\ge1$. The first occurrence is $Y=x_i\cdots x_{n-1}\,b\,x_0\cdots x_{i-2}$, and it is a rotation of $X$ up to reversal, hence a rotation of $X$. Counting letters gives $x_{i-1}=b$. Let $\sigma$ be the slot of this letter in $X$. Then $h(\sigma)\ge1$, so $\sigma\neq0$. As a cyclic word $Y$ arises from $X$ by moving a letter $b$ from slot $\sigma$ to slot $0$. So its slot counts are $h'=h+\varepsilon_0-\varepsilon_\sigma$. Since $Y$ is a rotation of $X$, there is $\mu\in\mathbb Z/\nu$ with $h'(\zeta)=h(\zeta+\mu)$ for all $\zeta$, that is,
$$h(\zeta+\mu)-h(\zeta)=\varepsilon_0(\zeta)-\varepsilon_\sigma(\zeta).$$
As $\sigma\ne0$, we have $\mu\neq0$. Let $\kappa\ge2$ be the order of $\mu$. Summing over the coset of $\langle\mu\rangle$ that contains $0$ shows that $\sigma=K\mu$ with $1\le K\leq\kappa-1$. Going through $0,\mu,2\mu,\dots$ we get $h(j\mu)=1$ for $1\le j\le K$ and $h(j\mu)=0$ for $K<j\le\kappa$. As $h(-j\mu)=h(j\mu)$, the set $\{1,\dots,K\}$ is mapped to itself by $j\mapsto\kappa-j$. So $K=\kappa-1$ and $\sigma=-\mu$. In particular $h(\sigma)=1$ and $h'(\sigma)=0$. The word $Y$ starts and ends at slot $\sigma$. So read from left to right it has the slot counts $h'(\sigma+1),\dots,h'(\sigma+\nu-1)$. As $h'(\sigma+j)=h(\sigma+j+\mu)=h(j)$, these are $h(1),\dots,h(\nu-1)$, which are the slot counts of $X$ read from left to right. So $Y=X$, and the shape is $P$.

By 1 to 5, $P$ is the only shape with packing number two in $F$. Shapes that are not monotone paths do not occur in $F$. $\square$

# 9. Verification

The archive contains the programs in `verify/`. They need Python 3.9 or later and only the standard library, and use exact integer arithmetic. Run them in that directory. Table 3 lists them. Together they take under two minutes on an Apple Silicon Mac (single thread; about 40 seconds when observed, varying with machine load; exact times are in `logs/`).

| Command | What is checked |
|:-----------------------|:----------------------------------------------|
| `python3 check.py` | Lemma 6 completely; Lemma 5 for $2\le a\le14$ |
| `python3 audit.py 7` | Section 4 on the constructed frames of all shapes with at most 7 cells and 187 further crosses: size, contacts, all copies of $P$, the copy of the centre at $z$, all deletions |
| `python3 counts.py 8` | the frames of Section 6 for all shapes with at most 8 cells at $t=4$ and 13 more shapes at $t=3,5,9$: contacts, all copies of $P$, area |
| `python3 bands.py` | the piece $R$ of Lemma 8 for 40 pairs $(L,H)$ with $64\le L\le256$ |
| `python3 paths.py` | Theorem 3 for $3\le k\le12$, $2\le t\le18$; Theorem 4 for all 1020 palindromes with $3\le k\le18$ |
| `python3 stress.py` | separately written code for: all 16 frames of Lemma 6; 7 constructed frames against all shapes with at most 7 to 9 cells; Lemma 2 for 1949 shapes; Lemma 1 on all 1818 frames with at most 9 cells; the constants of Theorem 2; 16 corrupted inputs, all rejected |

Table: Programs. The last output lines are listed in the archive's `README.md`.

Only `check.py` is part of a proof (Lemma 6). The other programs test finite cases of statements proved above. They do not check the proofs, and `audit.py` and `counts.py` do not enumerate every competing shape in the large frames. `construct.py` writes out the frame of Theorem 1 for a given shape and count. For bars it uses a different valid frame, with extra bars attached as in Section 6.

# 10. Scope and limits

- The proofs of Theorems 1 to 4 are on paper. They were checked by AI referees. They have not been peer reviewed or formalised.
- Theorem 1 does not bound the count in a frame of least area. It gives no formula for $A(P,t)$, and the constant 100 is not optimised.
- Theorem 2 shows that the largest least area among $k$-cell polyominoes grows at least like $k^{3/2}$, and Theorem 1 that it is at most $200k^2$. We do not know the right order.
- Theorem 4 covers palindromic turn words only.
- We did not see the existence proof credited in [2] and cannot say how it relates to Theorem 1. The sources [3], [4] and [5] are unreviewed public files. We read them at the versions cited. Hu reports Lean proofs of the results of [4] and of part of those of [3]. We did not rerun them.
- One paper with a related title, M. Brand, "Small polyomino packing", Inf. Process. Lett. 126 (2017), could not be accessed. It is not used.

# 11. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] E. Friedman, *Problem of the Month (July 2008)*, Math Magic. <https://erich-friedman.github.io/mathmagic/0708.html>, version last updated 15 December 2026.

[2] E. Friedman, *Unsolved problems from Math Magic*, Problem 17. <https://erich-friedman.github.io/mathmagic/unsolved.html>, read 26 December 2026.

[3] T. Hu, *Minimum distinguishing frames for the 35 free hexominoes*, manuscript, 7 December 2026. <https://github.com/Kepler16f/AI4Math-Exploration/blob/0b8f9097762617d208bf13c3a5a7604210fb4f81/results/combinatorics/friedman-17-hexominoes/paper/manuscript.tex>

[4] T. Hu, *Distinguishing frames for the heptominoes*, manuscript, December 2026. <https://github.com/Kepler16f/AI4Math-Exploration/blob/c1903c10f666ac5ac57c33d63fd394335849fdb5/results/combinatorics/friedman-17-heptominoes/paper/manuscript.tex>

[5] T. Hu, *Friedman #17: distinguishing frames for the hexominoes* (in Chinese; title translated), research notes in the repository of [3], 7 December 2026. <https://github.com/Kepler16f/AI4Math-Exploration/blob/0b8f9097762617d208bf13c3a5a7604210fb4f81/results/combinatorics/friedman-17-hexominoes/reproduction/baseline/README.zh.md>

[6] D. M. Condon, Y. Wang, E. Yang, *De Bruijn polyominoes*, arXiv:2405.18543v2, 2026.

[7] E. Friedman, *Problem of the Month (August 2011)*, Math Magic. <https://erich-friedman.github.io/mathmagic/0811.html>, version last updated 12 December 2026.
