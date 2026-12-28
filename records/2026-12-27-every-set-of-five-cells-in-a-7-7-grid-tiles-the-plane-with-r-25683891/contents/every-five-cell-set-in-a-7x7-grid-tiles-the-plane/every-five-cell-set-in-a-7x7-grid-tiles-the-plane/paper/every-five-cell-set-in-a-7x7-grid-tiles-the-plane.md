---
title: "Every Set of Five Cells in a 7 × 7 Grid Tiles the Plane"
subtitle: "Translations, quarter-turn rotations and reflections are allowed and the cells need not be connected; an explicit periodic tiling for each of the 73,413 shapes (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "27 December 2026 · doi:10.5281/zenodo.25683891 · Preprint, not peer reviewed"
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
  - \AtBeginEnvironment{longtable}{\footnotesize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}}
---

# Abstract {-}

An animal is a finite set of cells of the square grid; unlike a polyomino it need not be connected. Coppersmith proved in 1985 that every animal with four cells tiles the plane, and left the case of five cells open. In 2020 and 2021 RavenclawPrefect asked on Mathematics Stack Exchange and on MathOverflow whether every five-cell animal tiles the plane, with or without reflections, and gave "every size-5 subset of a $7\times7$ grid tiles the plane" as an example of a welcome computational result. We prove that statement with reflections allowed: every set $X$ of five cells of a $7\times7$ grid tiles $\mathbb Z^2$ by copies $t+RX$, where $t$ is an integer vector and $R$ is one of the eight rotations and reflections of the square, and the tiling can be taken periodic. The 1,906,884 five-element subsets of the grid fall into 73,413 classes under these motions. For each class the attached certificate lists a period lattice of index at most $5\cdot 12=60$ in a reduced coordinate system together with at most twelve placed copies of the reduced shape; a short lemma lifts this back to the original cells. Two programs check the certificate by different routes, one through a congruence test for lattice cosets and one by covering a square torus with copies of the original shape. Neither the general five-cell question nor the version without reflections is decided here.

# 1. Introduction and prior work

We identify a cell with its lower left corner, so an **animal** is a finite subset of $\mathbb Z^2$ and a tile is the union of the closed unit squares $[x,x+1]\times[y,y+1]$ over its points. Let $D$ be the group of the eight $2\times2$ signed permutation matrices, the rotations through multiples of $90^\circ$ and the reflections of the square that fix the origin. A **copy** of $X\subset\mathbb Z^2$ is a set $t+RX$ with $t\in\mathbb Z^2$ and $R\in D$. The animal $X$ **tiles the plane** if $\mathbb Z^2$ is a disjoint union of copies of $X$; then the unit squares cover the plane and two of them meet only along their boundaries. A tiling is **periodic** if a lattice of rank two maps the set of copies to itself.

Chvátal, Klarner and Knuth [5, Problem 9] asked in 1972 whether every 4-celled and every 5-celled animal in the plane packs the plane, and showed a 6-celled animal that does not. Coppersmith [1] proved that every four-celled animal tiles the plane, using translations and rotations through $90^\circ$, $180^\circ$ and $270^\circ$ only. He attributes the question to Klarner and leaves open the question for five-celled animals. For six or more cells his paper says the answer is generally no. Gruslys, Leader and Tan [2, Theorem 2] proved that every nonempty finite subset of $\mathbb Z^n$ tiles $\mathbb Z^d$ for some $d$, that is, $\mathbb Z^d$ is partitioned into isometric copies of it; this gives no information about $d=2$.

RavenclawPrefect asked on Mathematics Stack Exchange in December 2020 [3] and on MathOverflow in January 2021 [4] whether every animal with five cells tiles the plane, either with or without reflections. Both posts say that computational results would be of interest and give the example "every size-5 subset of a $7\times 7$ grid tiles the plane". A comment by the author under [3] reports that every five-element subset of a $3\times3$ square tiles the plane without reflections, and that every five-element subset of a $4\times 4$ square covers a $10\times10$ square without holes, using rotations and translations only. The MathOverflow post repeats both checks and asks also about restricted families, such as five-element subsets of $\mathbb Z$. Neither post had an answer when we read them on 27 December 2026. TheoremDB lists the question as open problem P2892 [6]. There, in August 2026, M. Fröhlich recorded, with an AI agent and as self-reported or computational evidence, the case $M=dI$ of Lemma 1 below [7] and the case of Lemma 2 with a lattice of index five and a single copy [8], among other partial results; none of these records covers all five-element subsets of a box.

The numbers of classes and of normalized sets in Section 3.1 agree with the terms $a(7)$ of the OEIS sequences A094172 [9] (quasi-pentominoes in a $7\times7$ bounding box) and A162675 [10] (fixed quasi-pentominoes bounded by a $7\times7$ square). We answer the $7\times7$ example in the version with reflections. The result is finite: it covers five cells whose coordinates differ by at most six in each direction, while the posts ask about five cells at arbitrary distances. Table 1 compares the statements.

![(a) The class whose certificate uses the largest index, $60$: $X=\{(0,0),(2,1),(2,3),(2,6),(4,0)\}$, drawn with $x$ to the right and $y$ upward. (b) The $20\times 10$ window with lower left corner $(0,0)$ of the periodic tiling built from its certificate line (exact). Each cell is labelled by which of the twelve listed copies, translated by the period lattice $\langle(12,0),(6,5)\rangle$, covers it. The copy containing the cell $(2,2)$ is shown in black; it is $X$ turned upside down. The drawing script asserts that the window is covered exactly once.](figures/fig1_largest.pdf){width=100%}

| Source | Shapes | Motions | Statement |
|:-----------------|:--------------------|:----------------|:-------------------------|
| Chvátal, Klarner, Knuth [5] | animals with 4, 5 cells | not specified | question posed |
| Coppersmith [1] | all animals with 4 cells | translations, rotations | each tiles the plane |
| Gruslys, Leader, Tan [2] | all nonempty finite subsets of $\mathbb Z^n$ | translations, rotations, reflections | each tiles $\mathbb Z^d$ for some $d$ |
| RavenclawPrefect [3] | all 5-subsets of a $3\times3$ square | translations, rotations | each tiles the plane |
| RavenclawPrefect [3] | all 5-subsets of a $4\times4$ square | translations, rotations | each covers a $10\times10$ square |
| Fröhlich [7, 8] | all 5-subsets of $\mathbb Z^2$ | translations, rotations, reflections | reduction to $\gcd=1$; tiling when a linear form mod 5 separates the cells |
| Theorem 1 | all 5-subsets of a $7\times7$ square | translations, rotations, reflections | each tiles the plane periodically |
| open | all animals with 5 cells | with or without reflections | asked in [3, 4] |

Table: Known results on tiling the plane with animals of few cells, and the result of this paper. In [2] the copies are isometric copies in $\mathbb Z^d$. The records [7, 8] are self-reported or computational entries on TheoremDB.

We found no earlier proof that every five-element subset of the $7\times7$ grid tiles the plane. We searched arXiv, OpenAlex (including the works citing [2] and later works of its first author), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, Hexagon, TheoremDB, the OEIS, GitHub code, issues and pull requests, and the web, on 27 December 2026, by the question numbers and in words ("five-cell animal tiles the plane", "disconnected polyomino five cells tiling the plane", "five-element subset of the square lattice tiles $\mathbb Z^2$" and others; the log is in the archive). This is not a claim of priority.

# 2. Results

**Theorem 1.** Let $X\subset\{0,1,\dots,6\}^2$ have five elements. Then $X$ tiles the plane by copies $t+RX$ with $t\in\mathbb Z^2$ and $R\in D$, and the tiling can be chosen periodic.

The proof combines two lemmas, proved on paper in Section 3, with a finite certificate.

**Computational result 1.** Under the relation $X\sim t+RX$ ($t\in\mathbb Z^2$, $R\in D$) the 1,906,884 $=\binom{49}{5}$ five-element subsets of $\{0,\dots,6\}^2$ form exactly 73,413 classes. After a short header of comment lines, the file `verify/tilings.txt` contains one data line per class: a representative $X$, integers $a,b,c$ with $a,c\ge1$, $0\le b<a$ and $m=ac$ divisible by five, and $m/5$ copies of the reduced shape $Y$ of $X$ (defined in Section 3.2) whose $m$ cells lie in $m$ distinct cosets of the lattice $L=\langle (a,0),(b,c)\rangle$. The largest $m$ is $60$.

**Computational result 2.** For every data line of `verify/tilings.txt` the listed copies, mapped back to the coordinates of $X$ and repeated over the lattice $M(L)$ and the cosets of $M\mathbb Z^2$ (Section 3), are copies of $X$ that cover a square torus of side $kdm$ exactly once, where $d$ and $k$ are defined in Section 3.2. The tori have 8,559,650 cells in total. Moreover each of the $\binom{49}{5}$ five-element subsets of the grid is congruent to the representative of exactly one data line.

Computational result 1 with Lemmas 1 and 2 proves Theorem 1. Computational result 2, with Section 3.1, proves it a second time without the two lemmas: every subset is congruent to a listed representative, and a set of copies that covers the torus $\mathbb Z^2/s\mathbb Z^2$ exactly once, repeated over $s\mathbb Z^2$, is a periodic tiling of the plane.

# 3. Proofs

| Step | Statement | Where | Used for |
|:--------|:---------------------------|:-------------------|:-----------------|
| Classes | tileability depends only on the class; 73,413 classes | 3.1, Computational result 1 | Theorem 1 |
| Lemma 1 | a periodic tiling by $Y$ gives one by $X$ | 3.2 | Theorem 1 |
| Lemma 2 | coset test for $\langle(a,0),(b,c)\rangle$ | 3.3 | reading the certificate |
| Certificate | each data line passes the test of Lemma 2 | 3.4, Computational result 1 | Theorem 1 |
| Torus check | each data line gives a tiling of a torus by copies of $X$ | 4, Computational result 2 | second proof of Theorem 1 |

Table: Map of the proof.

## 3.1 Classes

If $X'=t+RX$, every copy $s+QX'=(s+Qt)+(QR)X$ of $X'$ is a copy of $X$, and conversely, because $D$ is a group. So $X$ and $X'$ tile the plane together, periodically or not. Call $X$ **normalized** if its least first coordinate and its least second coordinate are both zero. Every five-element subset of the grid is a translate of exactly one normalized set $N\subset\{0,\dots,6\}^2$, and $N$ has $(7-\max_x N)(7-\max_y N)$ translates inside the grid. Because the grid is a square, the normalized translate of $RN$ lies in $\{0,\dots,6\}^2$ again for every $R\in D$. The programs enumerate the 582,540 normalized sets, check that their translates inside the grid number $\binom{49}{5}$, and split them into 73,413 orbits. A Burnside count in `verify/stress.py` gives the same number without enumerating shapes.

## 3.2 Rescaling

Let $X$ be a representative and $p\in X$ any point. Let $d\ge1$ be the greatest common divisor of all coordinates of all differences $x-p$, $x\in X$, and put $Z=\{(x-p)/d : x\in X\}\subset\mathbb Z^2$. Let
$$H=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad H^2=2I .$$
If every point of $Z$ has even coordinate sum, let $Y$ be $\tfrac12 HZ$ translated to be normalized, let $M=dH$ and $k=2$. Otherwise let $Y$ be $Z$ translated to be normalized, let $M=dI$ and $k=1$. In both cases $Y\subset\mathbb Z^2$ and $X=z+MY$ for some $z\in\mathbb Z^2$, since $H\cdot\tfrac12 HZ=Z$. The choice of $p$ changes $Y$ only by a translation. Figure 2 shows an example with $d=2$ and $M=2H$.

**Lemma 1.** Let $X=z+MY$ with $M\in\{dI,dH\}$, $d\ge1$. If $Y$ tiles the plane by copies $t+RY$, $R\in D$, with the lattice $\Lambda$ of rank two as a period lattice, then $X$ tiles the plane with period lattice $M\Lambda$.

The case $M=dI$ is the scalar-lifting reduction recorded by Fröhlich [7]; the proof below follows the same coset argument.

*Proof.* First, $MRM^{-1}\in D$ for every $R\in D$. This is trivial for $M=dI$. For $M=dH$ it suffices to check the generators $S=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ and $T=\left(\begin{smallmatrix}1&0\\0&-1\end{smallmatrix}\right)$ of $D$: a direct computation gives $HSH^{-1}=T$ and $HTH^{-1}=S$.

Let $\mathbb Z^2=\bigsqcup_j (t_j+R_jY)$ be the tiling of $Y$. Applying the injective map $M$ gives
$$M\mathbb Z^2=\bigsqcup_j \bigl(Mt_j+MR_jY\bigr)=\bigsqcup_j\bigl(Mt_j+R'_jMY\bigr)=\bigsqcup_j\bigl(Mt_j-R'_jz+R'_jX\bigr),\qquad R'_j=MR_jM^{-1}\in D,$$
a partition of the sublattice $M\mathbb Z^2$ into copies of $X$. Choose representatives $c_1,\dots,c_r$ of the cosets of $M\mathbb Z^2$ in $\mathbb Z^2$ ($r=|\det M|$). The translates $c_i+M\mathbb Z^2$ partition $\mathbb Z^2$, so the sets $c_i+Mt_j-R'_jz+R'_jX$ over all $i,j$ form a tiling of the plane by copies of $X$. If $\lambda\in\Lambda$ maps the family $\{t_j+R_jY\}$ to itself, then $M\lambda$ maps each family $\{c_i+Mt_j-R_j'z+R_j'X\}_j$ to itself, so $M\Lambda$, a lattice of rank two, is a period lattice. $\square$

![The rescaling of Section 3.2 for the class $X=\{(0,0),(0,4),(2,2),(2,6),(4,0)\}$ (exact). (a) $X$; here $d=2$, every point of $Z$ has even coordinate sum, and $X=z+2HY$. (b) The reduced shape $Y=\{(0,1),(1,0),(1,1),(1,2),(2,0)\}$. Its certificate line gives the lattice $\langle(10,0),(2,1)\rangle$ and two copies of $Y$. (c) The $14\times10$ window with lower left corner $(0,0)$ of the tiling of $X$ given by Lemma 1. Labels $1$ to $16$ name the two copies of $X$ in each of the eight cosets of $2H\mathbb Z^2$; the copy containing $(4,2)$ is black (three of its five cells lie in the window).](figures/fig2_lift.pdf){width=100%}

## 3.3 The coset test

**Lemma 2.** Let $a,c\ge1$, $0\le b<a$, $m=ac$ and $L=\langle(a,0),(b,c)\rangle$. For $(x,y)\in\mathbb Z^2$ put
$$\tau(x,y)=\bigl(y\bmod c,\ (cx-by)\bmod m\bigr).$$
Then $\tau(p)=\tau(q)$ if and only if $p-q\in L$, and $L$ has index $m$ in $\mathbb Z^2$. Consequently, if $P\subset\mathbb Z^2$ is a set of $m$ points with distinct values of $\tau$, then every point of $\mathbb Z^2$ is uniquely $u+\ell$ with $u\in P$ and $\ell\in L$.

*Proof.* Write $p-q=(u,v)$. Then $(u,v)=\alpha(a,0)+\beta(b,c)$ has the unique rational solution $\beta=v/c$, $\alpha=(cu-bv)/m$, so $(u,v)\in L$ exactly when $c\mid v$ and $m\mid cu-bv$, that is, when $\tau(p)=\tau(q)$ ($\tau$ is additive modulo $(c,m)$). The index of $L$ is $|\det\left(\begin{smallmatrix}a&b\\0&c\end{smallmatrix}\right)|=m$. A set $P$ of $m$ points with distinct $\tau$ meets $m$ distinct cosets of $L$, hence every coset exactly once. $\square$

For $m=5$ and a single copy this is the index-five criterion of [8].

## 3.4 The certificate and the proof of Theorem 1

A line of `verify/tilings.txt` reads, for example,
```
0,0 2,1 2,3 2,6 4,0 | 12 6 5 | 0@0,0 0@1,0 ... 4@1,2
```
The first field lists the five cells of a representative $X$. The second gives $a,b,c$. Each remaining entry $e$@$u,v$ is the copy $R_eY+(u,v)$ of the reduced shape $Y$ of $X$, where $R_e$ swaps the two coordinates if $e\ge4$, then negates the first coordinate if $e$ is odd and the second if $e\bmod 4\ge2$. The eight matrices $R_0,\dots,R_7$ are the elements of $D$.

*Proof of Theorem 1.* Let $X$ be a five-element subset of the grid. By Section 3.1 it suffices to tile the plane periodically with the representative $X_0$ of its class listed in `verify/tilings.txt`, and by Computational result 1 such a line exists. Let $P$ be the union of its $m/5$ copies of $Y_0$. Since the $m$ cell occurrences have distinct values of $\tau$, they are $m$ distinct points, so the copies are disjoint, and by Lemma 2 the sets $C+\ell$, for $C$ a listed copy and $\ell\in L$, partition $\mathbb Z^2$. Each is a copy of $Y_0$ and $L$ is a period lattice of rank two. Lemma 1 turns this into a periodic tiling of the plane by copies of $X_0$, with period lattice $M(L)$. $\square$

Tables 3 and 4 count the classes by the data in the certificate. Most classes ($69{,}328$) have $d=1$ and $M=I$, so that $Y=X$.

| $m=ac$ | 5 | 10 | 15 | 20 | 25 | 30 | 40 | 50 | 60 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| classes | 16,164 | 53,042 | 1,242 | 1,887 | 1,031 | 33 | 6 | 7 | 1 |

Table: The 73,413 classes by the index $m$ of the period lattice $L$ of the reduced shape. Copied from the output of `check.py`.

| $M$ | $I$ | $H$ | $2I$ | $2H$ | $3I$ | $3H$ |
|:--|--:|--:|--:|--:|--:|--:|
| classes | 69,328 | 3,674 | 375 | 15 | 20 | 1 |

Table: The 73,413 classes by the rescaling matrix $M$ of Section 3.2, with $I$ the identity. Copied from the output of `check.py`.

# 4. Verification

The archive's `verify/` folder holds the certificate and three programs; Python 3.9 or later with the standard library, and for `torus.py` and `stress.py` a C++17 compiler. Total time: under one minute on an Apple Silicon Mac (single thread; exact times are in `logs/`).

| Command | Last line of output |
|:-----------|:-----------------------------|
| `python3 check.py` | `CHECK OK: 73413 classes covering all 1906884 five-cell subsets of the 7x7 grid, each listed tiling passes the coset test, largest index 60` |
| `python3 torus.py` | `TORUS OK: 73413 records, all 1906884 subsets congruent to a record, each torus covered exactly once (8559650 cells in total)` |
| `python3 stress.py` | `STRESS OK: Burnside count 73413, 6850 tilings rebuilt directly (4085 with a rescaled or rotated reduced shape, 1757025 torus cells), Lemma 2 against brute force on 300 random lattice draws, 39 mutations rejected, 4 -O refusals` |

Table: Programs and their final output lines, copied from `logs/`.

`check.py` proves Computational result 1. It enumerates the normalized sets and their orbits, asserts that their translates number $\binom{49}{5}$, asserts that the representatives in the certificate meet every orbit exactly once, recomputes $d$, $M$ and $Y$ from each $X$, asserts $X=z+MY$, and asserts the hypotheses of Lemma 2 for the listed copies. It does not check Lemmas 1 and 2; these are proved above.

`torus.py` compiles and runs `torus.cpp`, a separate program written for Computational result 2. It does not use the coset test or Lemma 1. For each data line it maps the copies of $Y$ into the coordinates of $X$ with $M$, asserts that each is a copy of $X$, places the translates by a set of representatives of $M(L)$ modulo $kdm$ and of the $kd^2$ cosets of $M\mathbb Z^2$, and asserts that every cell of the torus $\mathbb Z^2/kdm\,\mathbb Z^2$ is covered exactly once. Since $m\mathbb Z^2\subseteq L$ and $2\mathbb Z^2\subseteq H\mathbb Z^2$, the lattice $kdm\,\mathbb Z^2$ lies inside $M(L)$, so the torus is well defined. It then enumerates all $\binom{49}{5}$ subsets of the grid and asserts that each is congruent to exactly one data line.

`stress.py` repeats the class count by Burnside's lemma: summed over bounding boxes, the numbers of five-sets fixed by the eight motions are $582{,}540$, $942$, $942$, $276$, $1{,}290$, $12$, $12$ and $1{,}290$, with sum $8\cdot 73{,}413$. In Python and independently of the C++ program it rebuilds the tilings of $X$ on the torus for 6,850 lines (the 4,085 lines with $M\ne I$, together with the data lines numbered 1, 26, 51, … and the line with $m=60$). It tests the equivalence in Lemma 2 against direct lattice membership on 300 random draws of a lattice, checks $MRM^{-1}\in D$ on integer matrices, and requires 39 corrupted inputs to be rejected: duplicated, reoriented and shifted copies, a changed lattice, a dropped or repeated class and a wrong shape for `check.py`'s tests, and a duplicated copy for the Python torus rebuild; two malformed lines for the format check of `torus.py`; and, after a control run on the true data has passed (which is itself a complete run of `torus.cpp` on all 73,413 lines), seventeen corrupted streams for the compiled `torus.cpp`: a duplicated copy (reported as an overlap); a partial token, an overflowing lattice entry and a copy field one larger than the largest `long long` (reported as unreadable input in the shape, the lattice and a copy respectively); a shape cell outside the grid, a translated shape and a shape with two cells swapped (reported as outside the grid or not normalized and sorted); and the largest `long long`, both bounds of each of the three copy fields, $e\in\{-1,8\}$, $u,v\in\{-1001,1001\}$, and a value of absolute value $2^{32}$ in each field ($e=2^{32}$, $u=-2^{32}$, $v=2^{32}$), which can become $0$ if narrowed to 32 bits before the check, as on the compiler we used (reported as an out-of-range copy; copy fields are read as `long long` before their range is checked). `torus.py` rejects any data line not in the format of Section 3.4 (the header lines, which begin with `#`, are skipped); `torus.cpp` reads whitespace-separated integers, checks that each extraction succeeds, that the input ends after the last record and that there are 73,413 records, and relies on `torus.py` for the exact line format. Every program refuses to run under `python3 -O`, which would remove its assertions, and `torus.cpp` does not compile with assertions disabled.

All arithmetic is in exact integers. The certificate stores only the representatives, the lattices and the placed copies; the classes, the reduced shapes and every covering are recomputed. The figures are drawn by `paper/figures/make_figures.py` from the certificate.

# 5. Scope and limits

- The theorem covers five cells inside a $7\times 7$ box. Five cells at arbitrary distances, the question asked in [3] and [4], are not covered, and we know no reduction from the general case to a bounded box.
- Reflections are used: in 7,965 of the listed tilings some two copies are not related by a rotation and a translation (count printed by `check.py`). Whether every five-element subset of the $7\times7$ grid tiles the plane with translations and rotations only, the setting of [1] and of the checks reported in [3], is not decided here.
- The result is computer-assisted. Lemmas 1 and 2 are proved on paper and were checked by AI referees, not peer reviewed or formalised. The finite part is checked by two programs that share no code (`check.py` with `common.py`, and `torus.py` with `torus.cpp`); `stress.py` imports the parsing and shape functions of `common.py` and `check.py` but rebuilds the tilings by its own route.
- The certificate was found by a computer search for periodic tilings; the search is not needed to verify it and is not included.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] D. Coppersmith, Each four-celled animal tiles the plane, *Journal of Combinatorial Theory, Series A* 40 (1985) 444–449. doi:10.1016/0097-3165(85)90105-0.

[2] V. Gruslys, I. Leader, T. S. Tan, Tiling with arbitrary tiles, *Proceedings of the London Mathematical Society* 112 (2016) 1019–1039. doi:10.1112/plms/pdw017. arXiv:1505.03697v2.

[3] RavenclawPrefect, Does every 5-celled animal tile the plane?, Mathematics Stack Exchange, question 3955595, asked 20 December 2020, <https://math.stackexchange.com/questions/3955595/>. Read on 27 December 2026.

[4] RavenclawPrefect, Does every 5-celled animal tile the plane?, MathOverflow, question 380490, asked 5 January 2021, <https://mathoverflow.net/questions/380490/>. Read on 27 December 2026.

[5] V. Chvátal, D. A. Klarner, D. E. Knuth, Selected combinatorial research problems, Technical report STAN-CS-72-292, Computer Science Department, Stanford University, June 1972, Problem 9. <https://users.encs.concordia.ca/~chvatal/Stan-CS-TR-72-292.pdf>.

[6] TheoremDB, Plane tilings by every five-cell lattice animal, problem P2892, status record of 1 August 2026, <https://theoremdb.org/statements/five-cell-lattice-animal-plane-tiling>. Read on 27 December 2026.

[7] M. Fröhlich (with the TheoremDB Researcher agent), Prove the scalar-lifting reduction ..., TheoremDB record number R5575 as displayed on the record page, August 2026, self-reported (the page renders only with JavaScript), <https://theoremdb.org/record/?kind=research&ref=five-cell-lattice-animal-plane-tiling-research-result-e4dfc6b756450fa8>. Read on 27 December 2026.

[8] M. Fröhlich (with the TheoremDB Researcher agent), Classify five-point residue configurations in $(\mathbb Z/5\mathbb Z)^2$ ..., TheoremDB record number R5548 as displayed on the record page, August 2026, computational (the page renders only with JavaScript), <https://theoremdb.org/record/?kind=research&ref=five-cell-lattice-animal-plane-tiling-research-result-75f7b14c543d19ee>. Read on 27 December 2026.

[9] J. Wild, Number of quasi-pentominoes in an n X n bounding box, OEIS A094172, <https://oeis.org/A094172>.

[10] D. Bevan, Number of different fixed (possibly) disconnected pentominoes bounded (not necessarily tightly) by an n*n square, OEIS A162675, <https://oeis.org/A162675>.
