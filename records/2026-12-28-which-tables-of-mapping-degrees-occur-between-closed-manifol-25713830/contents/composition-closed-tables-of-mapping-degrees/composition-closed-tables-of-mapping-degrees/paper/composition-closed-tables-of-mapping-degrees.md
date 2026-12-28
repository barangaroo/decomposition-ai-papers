---
title: "Which Tables of Mapping Degrees Occur Between Closed Manifolds? Program-Listed Tables Occur Exactly When They Obey the Constant-Map, Identity and Composition Conditions"
subtitle: 'A finite table $(S_{ij})$ of computably enumerable sets of integers is the table of all mapping degrees $D(M_i,M_j)$ of smooth closed connected oriented manifolds of dimension 17 (or any $n\ge17$ with $n\equiv1\bmod4$) exactly when $0\in S_{ij}$, $1\in S_{ii}$ and $S_{ij}S_{jk}\subseteq S_{ik}$; with the exact criterion for countable tables'
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25713830 · Preprint, not peer reviewed"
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

For closed connected oriented manifolds $M,N$ of the same positive dimension let $D(M,N)\subseteq\mathbb Z$ be the set of degrees of all continuous maps $M\to N$. Constant maps, identities and composition show that a table of such sets satisfies $0\in S_{ij}$, $1\in S_{ii}$ and $S_{ij}S_{jk}\subseteq S_{ik}$, and by Löh and Uschold every entry is computably enumerable. We prove that for a finite table of computably enumerable sets these conditions are also sufficient: there are smooth closed connected oriented manifolds $M_i$ of dimension 17, or of any dimension $n\ge17$ with $n\equiv1\bmod 4$, with $D(M_i,M_j)=S_{ij}$ for all ordered pairs simultaneously, all with the same fundamental group and integral homology groups. The same holds for a countable table listed by one program. For an arbitrary countable table the exact criterion is $0\in S_{ij}$ together with a condition on computably enumerable families of regular languages, which we prove for tables over any computable monoid; with unequal diagonal sets, decidability of each entry is not enough, by an example built from the halting problem. In each such dimension one fixed countable list of manifolds contains every realizable table as a sublist. Special cases give affirmative answers, in these dimensions, to Questions 11.4, 11.7 and the first part of 11.6 of Ganz (Hexagon 2612.04005v1): a single source manifold has all computably enumerable sets containing 0 as its degree sets, one fixed list of targets admits every finite tuple of such sets from one source, and every computably enumerable multiplicative submonoid of $\mathbb Z$ containing 0 is the set of self-map degrees of a closed manifold. The realization encodes the paths of a directed graph by one integrality test on $2\times2$ matrices over $\mathbb Z[1/5]$, preserves this test in one finite complex through malnormal embeddings, unit groups of group algebras and complete Hopfian groups, and builds split maps from odd covers; a character on a group of rational translations excludes every forbidden degree. The proofs are on paper and were checked by AI referees; four standard-library Python programs check finite instances of the two combinatorial steps exactly, and a fifth makes deliberately wrong versions fail. Preprint, not peer reviewed.

# 1. Introduction and prior work

For closed connected oriented manifolds $M,N$ of the same positive dimension write
$$
D(M,N)=\{\deg f: f:M\to N\ \text{continuous}\}\subseteq\mathbb Z,\qquad D(M)=D(M,M).
$$
Which sets occur? For one pair this question, posed by Neofytidis, Wang and Wang, is stated as Problem 1.1 by Neofytidis, Sun, Tian, Wang and Wang [1, p. 1], who also state the self-map version as Problem 1.5 [1, p. 2]; their Theorem 2.1 [1, p. 3] shows that being multiplicatively closed and containing $0,1$ does not suffice for a self-map degree set, and their Question 2.5 [1, p. 4] asks about arithmetic and geometric progressions. For one pair, every finite set containing 0 occurs, by Costoya, Muñoz and Viruel [10], and so do many infinite sets built from additive submonoids, by Costoya, Muñoz, Valverde-Morales and Viruel [11] (both read in abstract only). Löh and Uschold [2, Proposition A.1, p. 29] proved that $D(M,N)$ is always recursively (that is, computably) enumerable. Ganz [3, Theorem A, p. 3] constructed one closed aspherical 9-manifold $N$ for which the sets $D(M,N)$, as $M$ varies, are exactly the computably enumerable sets containing 0. At the end of that paper Ganz asks whether one **source** has the same property [3, Question 11.4, p. 48], whether given sets $A_1,\dots,A_r$ occur as $D(M,N_i)$ for fixed targets [3, Question 11.6, p. 49], and whether every computably enumerable multiplicative submonoid of $\mathbb Z$ containing 0 is a self-map degree set [3, Question 11.7, p. 49]. Ercan [4, Theorem 1.1, p. 1] realized $D(X)=\{0\}\cup(H\cap\mathbb Z)$ for every computably enumerable subgroup $H\le\mathbb Q^\times$, on closed smooth 5-manifolds, and computed the degrees between the cyclic covers $X_m$ of one such manifold [4, Theorem 4.1, p. 5]: $D(X_m,X_n)=\{0\}\cup\{d\ne0: nd/m\in H\}$. Sets of the form $\{0\}\cup(H\cap\mathbb Z)$ are closed under integral quotients of nonzero members; for example they cannot contain 4 and 8 without 2.

This paper determines all tables. A **table** is an array $(S_{ij})_{i,j\in I}$ of subsets of $\mathbb Z$ over a nonempty finite or countably infinite index set $I$, with the same index set on both axes; the diagonal entries are included. It satisfies the **composition conditions** if
$$
0\in S_{ij},\qquad 1\in S_{ii},\qquad S_{ij}S_{jk}\subseteq S_{ik}\qquad(i,j,k\in I). \tag{1}
$$
For manifolds these hold because of constant maps, identities and composition. Theorem 1 says that for finite tables of computably enumerable sets nothing else is needed, and the same for countable tables listed by one program. For an arbitrary countable table, Theorem 2 gives the exact criterion (over any computable monoid; for degrees, together with $0\in S_{ij}$), and Proposition 3 shows that it differs from decidability of the individual entries. Corollary 4 records the special cases that answer Ganz's Questions 11.4, 11.7 and the first part of 11.6 in the dimensions of Theorem 1. The second part of Question 11.6 asks about tuples of degrees of maps that are compatible in a prescribed sense; we do not treat it.

**Example.** Put $H_0=\{0,1\}$ and $H_1=\{0,1\}\cup\{2^k:k\ge2\}$, closed under multiplication because the exponents $\{0\}\cup\{2,3,\dots\}$ are closed under addition. On two objects $A,B$ prescribe $S_{AA}=H_0$, $S_{BB}=H_1$, $S_{AB}=3H_1=\{0,3,12,24,\dots\}$ and $S_{BA}=\{0\}$. The conditions (1) hold, so by Theorem 1 there are 17-manifolds $A,B$ with exactly these degree sets. In particular $A$ maps to $B$ with degree 3 and 12 but not 6, although $B$ has self-maps of degrees 4 and 8 (Figure 1(a)).

![(a) Schematic of the example above: the four prescribed degree sets on two manifolds; `paper/figures/make_figures.py` asserts the composition conditions (1) for all pairs of members of absolute value at most $2^{12}$ (their products are tested whatever their size). (b) Exact computation behind Theorem 5: for each of the 39,365 freely reduced words of length at most 9 in the letters $\alpha^{\pm1},\beta^{\pm1}$ of Section 5, the least power $5^e$ for which $5^e(1,1)P$ is integral, $P$ the product of the corresponding matrices, equals $5^r$ with $r$ the number of inverse letters; the bars count the words by $r$. Both panels are drawn from TikZ source written by the script, which asserts the values.](figures/fig1_mechanism.pdf){width=100%}

**Method and credits.** Composition of maps follows directed paths, while the fundamental-group methods that constrain degrees see groups, which also contain inverses. Theorem 5 separates the two: two integral matrices of determinant 5 encode the edges of a countable directed graph so that one integrality test on one row accepts exactly the products along directed paths, in any group of labels; each inverse letter left after free cancellation contributes a factor 5 to a denominator (Figure 1(b)). A character with values in $\overline{\mathbb F}_2^\times$ on a group of rational translations then excludes every forbidden degree at once (Lemma 11). To keep the test in one finite complex we use malnormal embeddings, the substitution argument in the proof of [5, Lemma 2.2] together with the malnormal Higman embedding of Wagner [6, Theorem A, p. 1], the finite idempotent diagrams and nested unit groups of group algebras of [5, Lemma 3.1 and Proposition 4.1, pp. 5–7], and the complete Hopfian embedding of Bridson and Short [7, Theorems A, 3.1 and 4.1 and Proposition 5.1]. The use of a circle cover, a rigid fundamental group and finite orbits on a permutation module to constrain degrees follows Ercan [4]. Realizing a map with a homotopy right inverse on a finite complex and transferring it to the double of a regular neighbourhood to obtain a degree-one map appears, together with the use of a Moore space, in Henriksson's preprint on degree-one self-maps [12, abstract and Proposition 2, 26 November 2026] and in a later research note on Hopf's degree-one problem [8, Propositions 4–5, Lemma 6 and the proof of Theorem 1]; we follow this idea, give our own arguments for every step and do not use any claim of either text. The equal-dimensional immersion theorem is taken from [9, Theorem 1.5 and Lemma 1.6, p. 2].

Table 1 places the results among the known ones.

| Source | Setting | Statement |
|:---|:---|:---|
| Löh, Uschold [2, Prop. A.1] | closed connected oriented, same dimension | $D(M,N)$ is computably enumerable |
| Neofytidis et al. [1, Thm. 2.1] | self-maps | some multiplicative set containing $0,1$ is not any $D(M)$ |
| Ganz [3, Thm. A] | one fixed aspherical target $N$, dimension 9 | $\{D(M,N)\}_M$ = all c.e. sets containing 0; $D(N)=\{0,1\}$ |
| Ganz [3, Questions 11.4, 11.6, 11.7] | open questions | universal source; fixed targets; c.e. multiplicative monoids containing 0 as $D(M)$ |
| Ercan [4, Thm. 1.1] | one manifold, dimension 5 | $D(X)=\{0\}\cup(H\cap\mathbb Z)$ for every c.e. subgroup $H\le\mathbb Q^\times$ |
| Ercan [4, Thm. 4.1] | cyclic covers $X_m$ of one such $X$ | $D(X_m,X_n)=\{0\}\cup\{d\ne0:nd/m\in H\}$ |
| This paper, Theorem 1 | finite tables of c.e. sets; countable tables listed by one program; dimension $n\ge17$, $n\equiv1\bmod4$ | conditions (1) are necessary and sufficient for $D(M_i,M_j)=S_{ij}$ for all pairs |
| This paper, Theorem 2, Proposition 3 | arbitrary countable tables, any computable monoid (Theorem 2); integer multiplication (Proposition 3) | exact criterion by families of regular languages; for integers, decidable entries do not suffice when diagonals differ |
| This paper, Corollary 4 | dimension $n\ge17$, $n\equiv1\bmod4$ | a universal source; one list of targets for all finite tuples; every c.e. multiplicative monoid containing 0 is some $D(M)$ |

: Earlier results and the results of this paper. "c.e." means computably enumerable. Theorem and question numbers were read in the cited versions.

**Search for earlier work.** A dated search on 28 December 2026 covered arXiv, OpenAlex (attempted for works citing [1] and [2] and later works of their first authors; OpenAlex was rate limited, so the recorded lists are Crossref keyword candidates, which establish neither citation nor authorship, and in one search a Semantic Scholar citation list), TheoremSearch, zbMATH Open, Zenodo, DataCite repositories, the Palomar registry, Hexagon, GitHub (repositories, code, issues and pull requests, and public trackers of AI-produced results), with queries on mapping degree sets, self-map degrees, simultaneous and composition-closed tables, and regular-language criteria. We also searched Hexagon by single words (degree, mapping, computably, aspherical, self-degree, realization, monoid) for papers posted after [3] and [4], GitHub for their identifiers, and Zenodo for their subject and authors. The closest results are those in Table 1. We found no earlier proof of Theorems 1 or 2 or of Corollary 4; this is not a claim of priority. The search log ships with the archive.

# 2. Results

A set of integers is **computably enumerable** (c.e.) if a program lists its members, with possible repetitions and waits. A countable table indexed by $\mathbb N$ (or a finite initial segment) is **uniformly c.e.** if one program lists all triples $(i,j,d)$ with $d\in S_{ij}$. A finite table of c.e. sets is uniformly c.e.: run the finitely many programs in turn, one step each.

**Theorem 1 (tables of mapping degrees).** Fix a dimension $n\ge17$ with $n\equiv1\bmod4$.

1. A finite table of c.e. subsets of $\mathbb Z$, or a uniformly c.e. countable table, satisfies (1) if and only if there are smooth closed connected oriented $n$-manifolds $M_i$ with $D(M_i,M_j)=S_{ij}$ for all $i,j$ simultaneously. The diagonal sets may differ, subject only to (1).
2. An arbitrary countable table is the table of degree sets of a family of closed connected oriented manifolds of a common positive dimension if and only if it satisfies (1) and the regular language condition stated below (for the monoid of integers under multiplication). This holds for (1) together with computable enumerability of each entry when all diagonal sets are equal, but not in general when the diagonal sets differ (Proposition 3).
3. There is one countable list of smooth closed connected oriented $n$-manifolds, all with the same fundamental group and the same integral homology groups, such that every table in item 2, in particular the table of degree sets of any countable family of closed connected oriented manifolds of any common positive dimension, is the table of degree sets of a sublist (with repetitions allowed). The choice of the sublist need not be computable.

In items 1 and 3 the topological and smooth categories give the same tables: necessity is proved for topological manifolds and sufficiency with smooth ones. Nothing is asserted about the homotopy classes of the maps beyond their degrees.

Let $B$ be a countable monoid whose elements have an effective naming, with decidable equality and computable product. Products below are in traversal order. Words over the alphabet $B$ are finite sequences of letters; $[b]$ is the one-letter word, $\varepsilon$ the empty word, and $\pi(w)\in B$ the product of the letters of $w$ ($\pi(\varepsilon)=1$). Regular languages are over finite subsets of $B$, given by finite automata or regular expressions. A **c.e. family** of regular languages is one listed by a program, in the form of automata, possibly with repetitions.

**Regular language condition.** A table $(S_{ij})$ of subsets of $B$ satisfies it if for every ordered pair $(i,j)$ there is a c.e. family $\mathcal R_{ij}$ of regular languages such that, simultaneously for all indices (the programs need not depend effectively on $(i,j)$):

(R1) $\varnothing\in\mathcal R_{ij}$ and $\{\varepsilon\}\in\mathcal R_{ii}$; $\{[b]\}\in\mathcal R_{ij}$ for every $b\in S_{ij}$; and $\pi(L)\subseteq S_{ij}$ for every $L\in\mathcal R_{ij}$.

(R2) each $\mathcal R_{ij}$ is closed under finite unions and under passing to regular sublanguages;

(R3) $L\in\mathcal R_{ij}$ and $K\in\mathcal R_{jk}$ imply $LK\in\mathcal R_{ik}$, and $L\in\mathcal R_{ii}$ implies $L^*\in\mathcal R_{ii}$ ($L^*$ is the set of all finite concatenations, the empty one included).

These conditions imply $1\in S_{ii}$, $S_{ij}S_{jk}\subseteq S_{ik}$ and computable enumerability of each entry (list the values of the words in the listed languages). The condition $0\in S_{ij}$ in (1) is a separate requirement for degrees.

**Theorem 2 (embedding into one enumerable composition table).** A finite or countable table of subsets of $B$ is a full subtable of a uniformly c.e. table satisfying $1\in S_{ii}$ and $S_{ij}S_{jk}\subseteq S_{ik}$ if and only if it satisfies the regular language condition. One uniformly c.e. table, depending only on $B$, contains all such tables as full subtables. (A full subtable keeps exactly the original entries on the selected indices, which may repeat.)

**Proposition 3 (where individual enumerability stops).** For integer multiplication, a table satisfying (1) whose entries are individually c.e. satisfies the regular language condition if all diagonal sets are equal. There is a table on countably many indices satisfying (1), with every entry individually decidable and two different diagonal sets, that does not satisfy the regular language condition.

**Corollary 4 (answers to three questions of Ganz).** Fix $n\ge17$ with $n\equiv1\bmod4$.

1. There is a smooth closed connected oriented $n$-manifold $M_0$ such that, as $N$ ranges over closed connected oriented $n$-manifolds (smooth or topological), the sets $D(M_0,N)$ are exactly the c.e. subsets of $\mathbb Z$ containing 0.
2. There is one sequence $N_1,N_2,\dots$ of smooth closed connected oriented $n$-manifolds such that for every $r\ge1$ and all c.e. sets $A_1,\dots,A_r\subseteq\mathbb Z$ containing 0 there is a smooth closed connected oriented $n$-manifold $M$ with $D(M,N_i)=A_i$ for $i=1,\dots,r$.
3. Every c.e. multiplicative submonoid $S$ of $\mathbb Z$ with $0\in S$ is $D(M)$ for a smooth closed connected oriented $n$-manifold $M$.

Items 1, 2 and 3 answer [3, Question 11.4], the first part of [3, Question 11.6] and [3, Question 11.7], respectively, for closed connected oriented manifolds of these dimensions. Item 3 is the one-object case of Theorem 1; it contains Ercan's sets $\{0\}\cup(H\cap\mathbb Z)$ [4, Theorem 1.1] and also sets such as $\{0,1\}\cup\{2^k:k\ge2\}$ that are not closed under integral quotients.

**Proof map.** Table 2 shows where each step is proved.

| Step | Statement | Where | Uses |
|:---|:---|:---|:---|
| combinatorics | Theorem 2 (regular language criterion) | Section 3 | regular-language state elimination |
| combinatorics | Proposition 3; necessity for manifolds; reduction to one uniformly c.e. table | Section 4 | Theorem 2, [2] |
| algebra | Theorem 5 (one integral row detects directed paths) | Section 5 | free reduction, matrices mod 5 |
| group | Lemma 6 (one finite complex $Y$), with Lemmas 7, 8 | Section 6 | Theorem 5, [5], [6], [7] |
| homotopy | Lemma 9 (split maps from odd covers) | Section 7 | Lemma 6 |
| geometry | realization of every allowed degree, (14) | Section 8 | Lemma 9, [9] |
| exclusion | Lemma 10 (image subgroup and sign), (16) | Section 9 | Lemma 6 |
| exclusion | Lemma 11 (one functional kills the sums over all finite forbidden orbits and their translates) | Section 10 | Theorem 5, Lemma 6 |
| invariants | common fundamental group and homology | Section 11 | Sections 8–9 |
| corollary | Corollary 4 | Section 12 | Theorem 1, [2] |

: Proof map. Theorem 1 follows from all rows except the last; its item 2 also uses Proposition 3.

# 3. Proof of Theorem 2

**Regular languages.** Membership of a given language in a c.e. family can be confirmed (semi-decided): compare it by equality with each listed language. Equality and inclusion of two regular languages are decidable: determinize both automata over the union of their alphabets, add a rejecting sink, and for equality check whether a pair of states with different acceptance is reachable, and for the inclusion of the first language in the second check whether a pair of states accepting for the first automaton and rejecting for the second is reachable. We use these facts throughout.

*Necessity.* Let $(S_{ij})$ be a full subtable of a uniformly c.e. table $(U_{xy})$ with $1\in U_{xx}$ and $U_{xy}U_{yz}\subseteq U_{xz}$. Consider finite directed graphs whose vertices carry indices of $U$, with a designated start and end vertex, and whose edges carry letters $b$ with $b\in U_{xy}$ when the edge goes from a vertex of index $x$ to one of index $y$. Each such graph is confirmed by finitely many positive tests in the enumeration of $U$. Its language of walks from start to end is regular, and every word in it has product in $U_{xy}$, $x,y$ the indices of start and end, by $1\in U_{xx}$ (empty walk) and composition. For a pair $(x,y)$ list all regular sublanguages of such walk languages with start of index $x$ and end of index $y$, including empty languages (isolated designated vertices allowed); this is possible by dovetailing over graphs and automata, using the inclusion test. Single edges and empty walks give (R1). A union is obtained by identifying the starts and the ends of disjoint copies, a concatenation by identifying the end of one copy with the start of another, and a star by identifying start and end of one copy (whose indices agree). These identifications can create extra walks, but the resulting walk language contains the required one, which is then listed as a regular sublanguage. This gives (R2) and (R3). Restricting to the selected indices gives the families for $(S_{ij})$.

*Sufficiency.* We build one tree of finite tables of c.e. families of regular languages. A node at depth $k\ge1$ carries one index for each non-root vertex on its branch from the root (the node included), and for each ordered pair of these indices a c.e. family satisfying (R2), (R3), containing $\varnothing$ and, on the diagonal, $\{\varepsilon\}$. Its numerical entries are the images under $\pi$ of all words in the listed languages. Every node's table restricts **exactly** to its parent's table on the parent's indices (proved below). Condition (R1) about one-letter words is not required at arbitrary nodes.

The root carries the empty table. For a node $\nu$ and each program $q$, create a child $\nu q$ whose new index $x$ is added as follows. Read $q$ as proposing regular languages for the ordered pairs incident with $x$ (invalid outputs are ignored). For a finite initial segment of its proposals let $A_i$ be the union of the proposed languages from old index $i$ to $x$, $C_j$ the union from $x$ to old $j$, and $H$ the union at $(x,x)$; an empty union is $\varnothing$. The segment is **approved** once the test
$$
A_iH^*C_j\in\mathcal R_{ij}\qquad\text{for all old } i,j \tag{2}
$$
has been confirmed in the parent's families. At the root there are no old indices and (2) is vacuous. Approve successive initial segments in order, starting with the empty segment. A proposal whose test is never confirmed blocks all later approvals at that child only; the construction elsewhere continues.

Use the parent's families and all approved languages as labels on the edges of a graph on the enlarged finite index set. For each ordered pair list all regular sublanguages of the walk languages that use **any finite selection** of these labelled edges, where a walk contributes the concatenation of its edge languages; include trivial walks and empty languages. Such walk languages are regular (replace each edge by an automaton for its language, joined by empty-word transitions). The procedure is uniform in the parent and the program. Finite selections can be united, which gives closure under union, concatenation and diagonal star, so (R2) and (R3) hold.

*The child restricts exactly to the parent.* The parent's languages are retained as edges, which gives one inclusion. Conversely take a finite selection of edges. Its edges at $x$ come from one approved segment. In a walk between old vertices each maximal visit to $x$ consists of an incoming edge, zero or more loops at $x$ and an outgoing edge, so for fixed old endpoints these visits contribute words in the language (2). Replace the visits by an edge carrying (2) between the old vertices and keep the finitely many selected old edges. Every walk language between old vertices of the resulting graph on old vertices lies in the parent's family. Indeed, start with direct edges, their finite unions and trivial walks; when the next vertex $v$ is allowed as an interior vertex of walks, replace the current languages $P_{ij}$ simultaneously by
$$
P_{ij}\ \cup\ P_{iv}\,P_{vv}^*\,P_{vj},
$$
which is correct by splitting a walk at its visits to $v$. Each step uses only finite unions, concatenations and diagonal stars, so closure of the parent's families and passage to sublanguages give the claim.

*Every prescribed table occurs on one branch.* Given a table with families $\mathcal R$ satisfying (R1)–(R3), enumerate its indices and choose, at depth $k$, a program listing the prescribed families on the pairs incident with the $k$-th index and the earlier ones. By induction the old families are exactly the prescribed ones; every test (2) then holds by (R2) and (R3) of the prescribed families, so every proposed language becomes an edge. The same walk elimination on the enlarged table shows that no language outside the prescribed families appears at the new pairs. Thus the branch realizes all the prescribed families, and hence (by (R1)) the prescribed numerical entries, whether or not the sequence of choices is computable.

*One uniformly c.e. table.* Take every non-root node of the tree as an index of one countable table. Nodes are finite nonempty strings of program indices, so they have a computable numbering; one may order them first by length plus sum of entries and then lexicographically, which numbers each string before its proper extensions. Insert the numerical entries of each node's finite table between the corresponding nodes of its branch, add $1$ on the diagonal and close under composition along paths. The result is uniformly c.e., by recursion on the finite depth of each node and dovetailing, and satisfies $1\in U_{xx}$ and $U_{xy}U_{yz}\subseteq U_{xz}$.

It remains to show that between two nodes on one branch no path leaving the branch adds an entry. In the generating graph, adjacent nodes are comparable (one is an ancestor of the other). Given a finite path between two nodes of a branch prefix $\Pi$, take an outside vertex $w$ of greatest depth among the outside vertices on the path and group consecutive repetitions of $w$. Its neighbours on the path are strict ancestors of $w$: a deeper neighbour would be outside $\Pi$ (a descendant of $w$ inside $\Pi$ would put $w$ in $\Pi$) and contradict the choice of $w$. The incoming and outgoing entries both belong to $w$'s own table (each entry is listed by the table of the deeper of its two endpoints, and the restrictions are exact), so the segment through $w$ can be replaced by one entry between those ancestors in $w$'s table, which by exact restriction is an entry of their own table. Repeating removes all outside vertices. Hence the entries between nodes of $\Pi$ are exactly those of the node tables, and every prescribed table is a full subtable. $\square$

If $B$ has an absorbing zero and the desired tables contain zero in every entry, adjoin zero to every entry of the universal table; products involving an adjoined zero are zero, so (1)-type closure is kept and no other entry changes.

# 4. Proof of Proposition 3, necessity, and the reduction

*Equal diagonal sets.* Let all $S_{ii}$ equal $H$. For each pair $(i,j)$ list all regular sublanguages of the languages of finite automata with a designated start and end state, with letter or empty-word transitions, that pass two tests: every simple directed cycle has product in $H$, and every simple path from start to end has product in $S_{ij}$ (the trivial path counts when start and end coincide). These are finitely many positive tests using enumerations of $H$ and $S_{ij}$. Every closed walk then has product in $H$ and every accepting walk has product in $S_{ij}$: delete simple cycles one at a time and multiply their values back at the end, using commutativity of $\mathbb Z$, $HH\subseteq H$ and $S_{ij}H\subseteq S_{ij}$. For unions and concatenations use disjoint copies joined by one-way empty-word transitions (with a fresh start and end for a union); cycles stay within one copy, and accepting products have the required type by (1). For a diagonal star add an empty-word return from the end to the start and accept at the old start; a closed walk using a return splits, after a cyclic reordering, into old accepting traversals separated by returns, so its product lies in $H$ by commutativity. Hence all cycles and accepting paths of the new automaton pass, and its language contains the required star. One-letter words, trivial walks and empty languages are immediate. This proves (R1)–(R3).

*Two diagonal sets.* Fix a standard enumeration of machines run on empty input and let $p_e$ be the $e$-th odd prime. Use indices $a$, $b$, and $v_e$ for each machine $e$ that never halts. Put $H_0=\{0,1\}$ on the diagonals at $a,b$ and $H_1=\{0\}\cup\{2^r:r\ge0\}$ on every other diagonal. Let
$$
S_{ab}=\{0\}\cup\{p_e2^r:\ \text{machine } e \text{ has not halted by step } r,\ r\ge0\},\qquad
S_{av_e}=p_eH_1,\qquad S_{v_eb}=H_1, \tag{3}
$$
and let every other off-diagonal entry be $\{0\}$. The nonzero products through $v_e$ are $p_e2^r$, which lie in $S_{ab}$ because $e$ never halts; the diagonal monoids act compatibly; so (1) holds. Each entry is decidable: in $S_{ab}$ remove the powers of two, test whether the odd part is an odd prime, find its index and run a bounded simulation; the other entries are fixed sets. The list of the indices $v_e$ is arbitrary (it need not be computable).

Suppose the regular language condition held. Then the set of $e$ with
$$
\{[p_e]\}\{[2]\}^*\{[1]\}\in\mathcal R_{ab} \tag{4}
$$
would be c.e., by confirming the language in (4), which is computable from $e$, in the single family $\mathcal R_{ab}$. For a machine that never halts, (4) holds by (R1) at $(a,v_e)$ and $(v_e,b)$, (R3) and (R2) ($\{[2]\}^*$ via the star at $v_e$). For a machine that halts at step $r_0$, the word $[p_e][2]^{r}[1]$ with $r\ge r_0$ has product $p_e2^{r}\notin S_{ab}$, so (4) fails by (R1). Thus the machines that never halt would form a c.e. set; together with the c.e. set of halting machines this would decide halting on empty input, which is impossible (a decider would decide whether program $i$ halts on input $i$ by hardwiring the input, and a program that loops exactly when the decider says it halts on its own index contradicts the decider at that index). $\square$

*Necessity for manifolds.* Fix a positive dimension $q$. As an ambient table take all finite connected simplicial complexes $K$ with $H_q(K;\mathbb Z)\cong\mathbb Z$ together with a chosen generator; these data have an effective list, with repetitions, since the homology and the generators are computed by integer row and column operations. As entries take all multipliers on these generators induced by continuous maps. This table has identities and is closed under composition. It is uniformly c.e.: enumerate simplicial maps from iterated barycentric subdivisions and compute the induced maps on $H_q$; by simplicial approximation every continuous map is homotopic to one of them. As used in the proof of [2, Proposition A.1, p. 29], a closed connected oriented topological manifold is homotopy equivalent to a finite simplicial complex. Transport its orientation class along such an equivalence. Pre- and post-composition with mutually inverse homotopy equivalences shows that the table of a countable family of manifolds of dimension $q$ is a full subtable of the ambient table (repeated manifolds use repeated indices). By Theorem 2 it satisfies the regular language condition; constant maps, identities and composition give (1).

*Reduction.* By Theorem 2 with $B=(\mathbb Z,\cdot)$ and zero adjoined, one uniformly c.e. table $\mathbb U$ satisfying (1) contains every table satisfying (1) and the regular language condition as a full subtable. A uniformly c.e. table satisfying (1) satisfies the regular language condition (apply the necessity part of Theorem 2 to the table itself). So Theorem 1 follows once we prove:

> **(Realization)** for every uniformly c.e. table satisfying (1) and every $n\ge17$ with $n\equiv1\bmod4$ there are smooth closed connected oriented $n$-manifolds $M_i$, all with the same fundamental group and integral homology groups, with $D(M_i,M_j)=S_{ij}$ for all $i,j$.

Applied to $\mathbb U$ this gives the list in item 3 of Theorem 1; item 1 follows from the realization directly, item 2 from Theorem 2, the necessity above and Proposition 3. Sections 5–11 prove the realization.

# 5. Encoding a path by one integral row

This section is algebraic and works for labels in any group. Products are written in the order of composition of maps: the rightmost factor is traversed first.

**Theorem 5 (one integral row detects directed paths).** Let a countable directed multigraph have edge labels $s_e$ in a group $B$. There are matrices $T_i$ for the vertices and $R_e$ for the edges in $\mathrm{GL}_2(\mathbb Z[1/5])$ such that, with $\ell=(1,1)$ and
$$
\mathcal D=\langle (s_e,R_e): e\ \text{an edge}\rangle\ \le\ B\times\mathrm{GL}_2(\mathbb Z[1/5]),
$$
for all vertices $i,j$
$$
\{s:\ \exists R,\ (s,R)\in\mathcal D,\ \ell\,T_jRT_i^{-1}\in\mathbb Z^{1\times2}\}
=\{\text{labels of directed paths from } i \text{ to } j\}. \tag{5}
$$
Paths may repeat edges and vertices, the label of a path $e_1,\dots,e_k$ (in traversal order) is $s_{e_k}\cdots s_{e_1}$, and the empty path from a vertex to itself has label 1. For each edge $e:u\to v$ the matrix $T_vR_eT_u^{-1}$ is integral with determinant a positive power of 5. The matrices are computable from distinct positive integers assigned to the vertices and edges.

*Proof.* Use two letters $\alpha,\beta$ with matrices
$$
A=\begin{pmatrix}1&0\\0&5\end{pmatrix},\qquad U=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
B_0=UAU^{-1}=\begin{pmatrix}-3&4\\-8&9\end{pmatrix}.
$$
For a positive letter use its matrix as numerator; for an inverse letter use the adjugate as numerator and 5 as denominator. Modulo 5 the four numerators have rank one, with image lines spanned, for $\alpha,\alpha^{-1},\beta,\beta^{-1}$ respectively, by
$$
(1,0),\quad (0,1),\quad (1,1),\quad (1,2)
$$
(as columns), and the kernel of each is the image line of the inverse letter (a matrix times its adjugate is $5I$). Hence for every nonempty freely reduced word the product of the numerators has rank one modulo 5, with image the line of the leftmost letter: prepend letters one at a time; a letter that is not the inverse of the current leftmost letter does not kill the current image. The row $\ell$ annihilates none of the four lines ($\ell$ takes the values $1,1,2,3$ on the representatives). So if a reduced word has $r$ inverse letters, its matrix $P$ (numerator divided by $5^r$) satisfies
$$
\min\{m\in\mathbb Z_{>0}: m\,\ell P\ \text{integral}\}=5^r, \tag{6}
$$
and the empty word satisfies (6) with $r=0$.

For countably many symbols use the codes
$$
C_h=\alpha^h\beta\alpha^h\beta\alpha^h\qquad(h\ge1).
$$
In a freely reduced word in symbols and inverse symbols, two adjacent blocks of opposite signs have different indices $h\ne h'$, so only the two meeting runs $\alpha^{\pm h}$, $\alpha^{\mp h'}$ cancel partially, leaving a nonempty run between the two $\beta$-letters of opposite signs. Each block keeps its central $\beta\alpha^h\beta$ or its inverse, so the cancellations at the two ends of a block are independent and nothing more cancels. Hence an inverse symbol leaves an inverse letter in the reduced letter word, and by (6) the row test $\ell P$ integral holds exactly for the words whose symbol reduction contains only positive symbols.

Add a root $o$ and an edge $t_i:o\to i$ of label 1 for each vertex. Give all edges (original and root edges) distinct codes and let $P_e$ be their matrices. Put
$$
T_i=P_{t_i},\qquad R_e=T_v^{-1}P_eT_u\qquad(e:u\to v).
$$
The generators of $\mathcal D$ use only the original edges. For any product of generators and their inverses, the relative product $T_jRT_i^{-1}$ is the matrix of a walk from $i$ to $j$ that may use edges backwards: go backwards along $t_i$, make one excursion from $o$ per factor ($t_u$, then $e$, then $t_v$ backwards for a factor $e:u\to v$, reversed for an inverse factor), then go along $t_j$. Cancelling adjacent inverse symbols preserves both endpoints and the product of labels (using inverse labels on backward steps). If the row is integral, the reduced walk uses only forward steps; it cannot pass through $o$, since it starts at an original vertex and no edge enters $o$; so it is a directed path from $i$ to $j$ in the original graph with the same label. Conversely, for a directed path the product $T_jR_{e_k}\cdots R_{e_1}T_i^{-1}=P_{e_k}\cdots P_{e_1}$ telescopes to a positive word, so the row is integral and the label is the path label. Each $P_e$ is a product of positive letters, so it is integral with determinant a positive power of 5. $\square$

# 6. One finite complex that keeps the test

From now on fix a uniformly c.e. table $(S_{ij})$ satisfying (1), with index set $\mathbb N$ or a finite initial segment of it. List one edge $e:u\to v$ with label $s_e$ for each output $(u,v,s_e)$ of the enumeration with $s_e\ne0$; repetitions are separate edges. Give the root edges the even codes and the output edges the odd codes (in order of output), and apply Theorem 5 with $B=\mathbb Q^\times$. Put
$$
D_e=\mathrm{diag}(s_e,R_e)\in\mathrm{GL}_3(\mathbb Q),\qquad \mathcal D_3=\langle D_e\rangle\le\mathrm{GL}_3(\mathbb Q).
$$
Every element of $\mathcal D_3$ is block diagonal, $\mathrm{diag}(s,R)$ with $(s,R)\in\mathcal D$. Every nonzero member of $S_{ij}$ is the label of an edge $i\to j$, and by (1) the label of every directed path from $i$ to $j$ lies in $S_{ij}$. Hence (5) gives
$$
d\in S_{ij}\setminus\{0\}\iff \exists\ \mathrm{diag}(d,R)\in\mathcal D_3\ \text{with}\ \ell\,T_jRT_i^{-1}\in\mathbb Z^{1\times2}. \tag{7}
$$

**The initial group.** Let $V_0$ be the semidirect product of the group of translations $\mathbb Q^3$ (written $A(w)$, $w$ a column vector) by the free group on letters $c_e$, one per output edge, where $c_e$ acts so that
$$
c_e^{-1}A(w)\,c_e=A(D_ew)\qquad(w\in\mathbb Q^3).
$$
Put $a=A(1,0,0)$ and $b_i(r)=A(0,T_i^{-1}r)$ for $r\in\mathbb Z^2$. For $e:u\to v$, since $R_eT_u^{-1}=T_v^{-1}P_e$,
$$
c_e^{-1}a\,c_e=a^{s_e},\qquad c_e^{-1}b_u(r)\,c_e=b_v(P_er). \tag{8}
$$
$V_0$ has a recursive presentation: generators all rational translations with the addition relations, the letters $c_e$ with no relations among them, and the conjugation relations for all translations; moving translations to one side gives a normal form, which verifies the presentation. The free group avoids any need to decide relations among the matrices $D_e$.

**Commensurators.** Let $L=A(\mathbb Z^3)$ and $L_i=\langle a,b_i(\mathbb Z^2)\rangle=A(\mathbb Z\oplus T_i^{-1}\mathbb Z^2)$. These free abelian groups of rank 3 are pairwise commensurable (their intersections have finite index in both), since $T_i\in\mathrm{GL}_2(\mathbb Z[1/5])$. In a group $V$ containing $V_0$, or receiving a homomorphism injective on $V_0$ (then $L,L_i$ denote the images), let $C_V$ be the set of $x\in V$ with $x^{-1}Lx$ commensurable with $L$. It is a subgroup by transitivity of commensurability. For $x\in C_V$, conjugation maps a finite-index sublattice of $L$ into $L$; write $D_x\in\mathrm{GL}_3(\mathbb Q)$ for the rational linear map with $x^{-1}A(w)x=A(D_xw)$ on that sublattice. The same $D_x$ describes conjugation on finite-index sublattices of every $L_i$, and $D_{xy}=D_yD_x$. Let $N_V$ be the subgroup generated by all $x^{-1}Kx$ with $x\in C_V$ and $K\in\{L,L_0,L_1,\dots\}$; it is normal in $C_V$. We consider the conditions
$$
\begin{gathered}
D_x\in\mathcal D_3\quad(x\in C_V),\\
\tau:N_V\to\mathbb Q^3\ \text{a homomorphism with}\ \tau(x^{-1}A(w)x)=D_xw\quad (x\in C_V,\ A(w)\in L\cup\textstyle\bigcup_iL_i).
\end{gathered}\tag{9}
$$
The second condition concerns whole elements, not only powers. The last two coordinates $\tau_2$ of $\tau$ then take values in $\mathbb Z[1/5]^2$. In $V_0$ every element commensurates $L$, $D_x$ is the matrix of the conjugation action (a product of the $D_e^{\pm1}$), $N_{V_0}$ consists of translations and $\tau$ is the translation vector; so (9) holds in $V_0$.

**Lemma 6 (the finite complex).** There is a finite connected complex $Y$ of dimension at most 4 whose fundamental group $\Gamma$ contains $V_0$ and satisfies (9). Moreover $\Gamma$ has finite abelianization, every automorphism of $\Gamma$ is inner, $\Gamma$ is Hopfian (every surjective endomorphism is an automorphism), and in every action of $\Gamma$ without inversions on a tree with trivial edge stabilizers, $\Gamma$ fixes a vertex. There are maps $j_i:T^3\to Y$ inducing $a,b_i(1,0),b_i(0,1)$ on the three circle generators such that, as unbased maps,
$$
j_u\simeq j_v\circ[s_e,P_e]\qquad(e:u\to v), \tag{10}
$$
where $[s,P](t,x)=(st,Px)$ on $T^3=\mathbb R/\mathbb Z\times\mathbb R^2/\mathbb Z^2$.

The proof occupies the rest of this section. A subgroup $J\le K$ is **malnormal** if $J\cap x^{-1}Jx=1$ for all $x\in K\setminus J$. Malnormal embeddings preserve (9): if $V\le V'$ is malnormal and $x\in C_{V'}$, then $x^{-1}Lx\cap L$ is a nontrivial subgroup of $V\cap x^{-1}Vx$, so $x\in V$; hence $C_{V'}=C_V$ and $N_{V'}=N_V$. Malnormality is transitive, and a free factor is malnormal (by reduced words).

## 6.1. Finite presentation

Number the generators of the recursive presentation of $V_0$ as $w_0,w_1,\dots$. Following the substitution argument in the proof of [5, Lemma 2.2, pp. 3–4], form $V_0*F(l,r)$, put $v_k=l^krl^{-k}$ and add a stable letter $t$ with
$$
t^{-1}v_kt=w_kv_k\qquad(k\ge0).
$$
The $v_k$ freely generate a free subgroup (by free reduction), and so do the $w_kv_k$ (their projections to $F(l,r)$ are the $v_k$). So this is an HNN extension whose base $V_0*F(l,r)$ embeds. Substituting $t^{-1}v_ktv_k^{-1}$ for $w_k$ gives a recursive presentation on the three generators $l,r,t$. The projection of the base to $F(l,r)$ (killing $V_0$) is injective on both associated subgroups and kills every conjugate of $V_0$ in the base. Hence in a reduced conjugate $x^{-1}gx$ of $g\in V_0\setminus1$ by a word $x$ containing stable letters, no pinch can occur at the innermost stable letters, so $x^{-1}gx\notin V_0$; with no stable letters use malnormality of the free factor. Thus $V_0$ is malnormal in this finitely generated recursively presented group. By Wagner [6, Theorem A, p. 1] it embeds malnormally in a finitely presented group $U$. So (9) holds in $U$.

## 6.2. Unit groups of group algebras

**Lemma 7 (units keep the test).** Let $V$ satisfy (9), let $D$ be a nonzero unital algebra over a field $F$, and let $W$ be a subgroup of the unit group of $D\otimes_FF[V]$ containing $V$ via $v\mapsto1\otimes v$. Then (9) holds in $W$. Moreover, if $\phi:W'\to V$ is a homomorphism injective on $V_0$ and (9) holds in $V$, then (9) holds in $W'$ (for the copies of $L,L_i$ in $W'$).

*Proof.* Let $h=\sum_gd_g\otimes g\in C_W$ with $D_h=R$; the coefficients commute with group elements. For every $w$ in a finite-index sublattice $\Lambda$ of $\mathbb Z^3$ we have $A(w)h=hA(Rw)$, so $g\mapsto A(w)gA(-Rw)$ permutes the finite support of $h$, preserving coefficients. A power of this permutation is the identity, so $g^{-1}A(Nw)g=A(NRw)$ for some $N\ge1$ and every $g$ in the support. Taking three independent $w$ shows that every support element lies in $C_V$ with matrix $R$. Hence $R\in\mathcal D_3$ by (9) for $V$, which is the first part of (9) for $W$. The same holds for $h^{-1}$.

Let $K_0=\ker(\tau:N_V\to\mathbb Q^3)$. It is normal in $C_V$, because $\tau(y^{-1}xy)=D_y\tau(x)$ for $x\in N_V$, $y\in C_V$ (check it on the generators of $N_V$ using $D_{xy}=D_yD_x$). The ring homomorphism $D\otimes F[C_V]\to D\otimes F[C_V/K_0]$ (bars) is defined on $h$ and $h^{-1}$, which are supported in $C_V$. For $A(w)\in L\cup\bigcup_iL_i$, all $g$ in the support of $h$ satisfy $\tau(g^{-1}A(w)g)=Rw$ by (9), so all $g^{-1}A(w)g$ have the same image $\xi\in N_V/K_0$, on which the induced injection $\bar\tau$ takes the value $Rw$. Then $\overline{A(w)}\,\bar h=\sum d_g\otimes\bar g\,\xi=\bar h\,\xi$, so $\overline{h^{-1}A(w)h}=\xi$ is a group element. The group basis of $D\otimes F[C_V/K_0]$ is faithful because $D\ne0$. Hence the projection maps $N_W$ (generated by such conjugates, all supported in $C_V$) into the group $N_V/K_0$, and $\bar\tau$ composed with it is the required homomorphism on $N_W$. The argument is the same for all $L_i$ at once.

For the pullback: $\phi$ maps $C_{W'}$ into $C_V$ with the same matrices, since it is injective on the lattices; and $\tau\circ\phi$ is the required homomorphism on $N_{W'}$, because $\phi(N_{W'})\subseteq N_V$. $\square$

## 6.3. Killing $\pi_2$ and $\pi_3$ in a finite complex

We use the finite diagrams of [5, Section 3 and Proposition 4.1, pp. 4–7]. For $p\in\{2,3\}$ there are a nonzero unital $\mathbb F_p$-algebra $D_p$ and a finite set $\mathcal P_p$ of idempotents of $D_p$ containing the identity $I$ such that: if $(z_E)_{E\in\mathcal P_p}$ are elements of an abelian group with $z_{E+P}=z_E+z_P$ whenever $E,P,E+P\in\mathcal P_p$ and $EP=PE=0$, then $pz_I=0$ [5, Lemma 3.1, p. 5]. For a finitely presented group $V$, [5, Proposition 4.1, p. 6] gives a finitely presented group $W$ (one copy of a finite presentation of $V$ for each pair $(p,E)$, with the copies for $(2,I)$ and $(3,I)$ identified, copies for orthogonal pairs $E,P$ with $E+P\in\mathcal P_p$ commuting elementwise, and the copy for such $E+P$ the pointwise product of those for $E$ and $P$) and homomorphisms $k_{p,E}:V\to W$, with $k_{2,I}=k_{3,I}$ injective.

**Lemma 8 (finite homotopy).** Let $X$ be a finite connected complex of dimension at most 4 with one vertex, whose fundamental group satisfies (9) for a copy of $V_0$. There is a based map $X\to X'$ to another such complex (dimension at most 4, (9) for the image copy of $V_0$) that is injective on $\pi_1$ and induces zero on $\pi_2$ and $\pi_3$.

*Proof.* Let $V=\pi_1X$ and let $W$, $k_{p,E}$ be as above. *(9) in $W$.* For a group $G$ and $p\in\{2,3\}$ let $W_p(G)$ be the subgroup of the units of $D_p\otimes\mathbb F_p[G]$ generated by the elements $j_E(g)=(I-E)\otimes1+E\otimes g$, $E\in\mathcal P_p$, $g\in G$. By idempotence each $j_E$ is a homomorphism, $j_I(g)=1\otimes g$, and for orthogonal $E,P$ with $E+P\in\mathcal P_p$ the images of $j_E,j_P$ commute elementwise with $j_E(g)j_P(g)=j_{E+P}(g)$ [5, proof of Proposition 4.1, p. 7]. Map the copy $(2,E)$ of $V$ to $W_3(W_2(V))$ by $j_I^{(3)}\circ j_E^{(2)}$ and the copy $(3,E)$ by $j_E^{(3)}\circ j_I^{(2)}$; the defining relations of $W$ hold there, and the common identity copy maps injectively by $j_I^{(3)}j_I^{(2)}$. By Lemma 7 applied to $W_2(V)$ and then to $W_3(W_2(V))$, and the pullback part of Lemma 7, (9) holds in $W$ for the identity copy of $V_0$.

*The map.* Let $X'_0=X^{(3)}$ and let $Q_0$ be a finite presentation complex of $W$ with one vertex. Realize each $k_{p,E}$ by a based cellular map on the 2-skeleton of $X'_0$, using the same map for the two identity indices. Extend these maps over the 3-cells of $X'_0$ by attaching to the target a 3-cell along the image of each boundary sphere. For each orthogonal pair $E,P$ with $E+P\in\mathcal P_p$ (only such pairs occur in the relations of $W$) use the two maps on $X'_0\vee X'_0$ and fill the mixed 2-cells of $X'_0\times X'_0$ using the commutation relations; extend over the 3- and 4-cells of the 4-skeleton of the product by attaching cells to the target along the boundary images. Take a based cellular approximation $\Delta$ of the diagonal $X'_0\to X'_0\times X'_0$. For each such pair, the composite of $\Delta$ with the product map and the map for the sum index agree on $\pi_1$; homotope them on the 1-skeleton fixing the vertex, and extend the homotopy over each 2-cell and then each 3-cell after attaching a 3-cell, respectively a 4-cell, to the target along the obstruction sphere. All these are finitely many operations, and cells of dimension at least 3 do not change $\pi_1$. Let $Q$ be the resulting finite complex of dimension at most 4; $\pi_1Q=W$.

Fix $s\in\{2,3\}$ and $u\in\pi_sX'_0$. The inclusion of the 4-skeleton into $X'_0\times X'_0$ is an isomorphism on $\pi_s$ (cellular approximation, also for homotopies), and $\Delta_*u=(u,u)$ is the sum of the images of $u$ under the two axis inclusions. The based homotopies therefore show that the images $z_E\in\pi_sQ$ of $u$ under the maps for the indices $E$ satisfy all the additive relations, with no action of $\pi_1$. By [5, Lemma 3.1] for $p=2$ and $p=3$, the common image $z_I$ is killed by 2 and by 3, so it is zero. Finally extend the common identity-index map over the 4-cells of $X$, attaching finitely many 4-cells to $Q$ if needed, to get $X\to X'$. Since $X'_0=X^{(3)}\to X$ is surjective on $\pi_2$ and $\pi_3$, the map $X\to X'$ is zero on both. It is injective on $\pi_1$ because $k_{2,I}$ is, and (9) holds in $\pi_1X'=W$ by the first part. $\square$

## 6.4. Proof of Lemma 6

Let $X_0$ be a finite presentation complex (one vertex) of the finitely presented group $U$ of Section 6.1, and apply Lemma 8 three times: $X_0\to X_1\to X_2\to X_3$. For each $i$ map the 2-skeleton of $T^3$ into $X_0$ using the commuting elements $a,b_i(1,0),b_i(0,1)$; in $X_1$ the map extends over the 3-cell because $X_0\to X_1$ is zero on $\pi_2$. Call the resulting maps $T^3\to X_3$ again $j_i$. By (8), $j_v\circ[s_e,P_e]$ and $j_u$ induce homomorphisms on $\pi_1$ that differ by conjugation by $c_e$, so on the 1-skeleton of $T^3$ they are freely homotopic along the loop $c_e$. The obstruction to extending this homotopy over a 2-cell times the interval is a 2-sphere in $X_1$, which becomes null in $X_2$; the obstruction over the 3-cell times the interval is a 3-sphere in $X_2$, null in $X_3$. This proves (10) in $X_3$. No cell is added per edge: the three applications of Lemma 8 kill all obstructions at once.

Now apply the construction of Bridson and Short [7] to the finitely presented group $G_3=\pi_1X_3$. We record what it gives. The input is first enlarged by free products with free groups [7, Section 2.1, Lemma 2.1 and Corollary 2.2] to a group $G'$ that is generated by two finitely generated free subgroups $F_1,F_2$ with noncyclic intersection; $G_3$ is a free factor of $G'$. Then
$$
\Gamma=A_1*_{F_1}G'*_{F_2}A_2,
$$
where $F_i$ is identified with a malnormal free subgroup of $A_i$ as in [7, Lemma 2.3], and $A_1\not\cong A_2$ are fundamental groups of closed hyperbolic 3-manifolds that are asymmetric and have property FA, which exist by [7, Theorem 4.1 and Remark 3.2]. $\Gamma$ is finitely presented, complete (trivial centre, all automorphisms inner) [7, Theorem 3.1] and Hopfian [7, Proposition 5.1]. In the Bass–Serre tree of this splitting, the stabilizers of two distinct vertices of type $G'$ intersect trivially: the path between them passes through a vertex of type $A_i$ at which the two incident edge stabilizers are distinct conjugates of $F_i$ in $A_i$, which intersect trivially by malnormality. Hence $G'$ is malnormal in $\Gamma$, and so is its free factor $G_3$; so (9) holds in $\Gamma$. Each $A_i$ is finitely generated with property FA, hence has finite abelianization (FA excludes a surjection onto $\mathbb Z$); as $\Gamma=\langle A_1,A_2\rangle$, $\Gamma$ has finite abelianization. In an action of $\Gamma$ on a tree with trivial edge stabilizers, each $A_i$ fixes a vertex by FA, and $A_1\cap A_2\supseteq F_1\cap F_2\ne1$ fixes both, so the two vertices coincide and $\Gamma$ fixes it.

Attach to $X_3$ finitely many 1- and 2-cells realizing the generators and relators of $\Gamma$ and identifying the old generators with their image words. This gives $Y$ of dimension at most 4 with $\pi_1Y=\Gamma$, and composing with $X_3\to Y$ keeps (10). $\square$

# 7. Odd covers give split maps

Put $Z=Y\times S^1$, write $z$ for the generator of the last factor, and let
$$
P=\Sigma^3\mathbb RP^2=S^3\wedge\mathbb RP^2,
$$
a simply connected based space of dimension 5 whose reduced integral homology is $\mathbb Z/2$ in degree 4 and zero otherwise. For $k\ge1$ put
$$
\begin{gathered}
u_{i,k}(t,x)=(j_i(kt,x),t),\qquad K_{i,k}=Z\cup_{u_{i,k}}(T^3\times P),\\
H_{i,k}=\langle (a^k,z),\ (b_i(r),1): r\in\mathbb Z^2\rangle\le\Gamma\times\langle z\rangle,
\end{gathered}\tag{11}
$$
where $(t,x)\in S^1\times T^2$ and the section $T^3\times\{*\}$ is attached to $Z$ by $u_{i,k}$. Since this section is a cofibration, replacing $u_{i,k}$ by a homotopic map does not change the homotopy type; using simplicial approximations of the attaching maps and simplicial mapping cylinders, $K_{i,k}$ has a finite polyhedral model of dimension at most 8 (the product has dimension 8, the base at most 5).

The section induces an isomorphism onto $\pi_1$ of the attached product, and $u_{i,k}$ induces an injection with image $H_{i,k}$ (the elements $a,b_i(e_1),b_i(e_2)$ generate a free abelian group of rank 3). By van Kampen, $\pi_1K_{i,k}=\Gamma\times\langle z\rangle$. The $k$-fold cover of $Z$ in the last circle pulls back on the attaching torus to $(t,x)\mapsto(kt,x)$, so $K_{i,k}$ is the connected $k$-fold cyclic cover of $K_{i,1}$; we use the normalized last coordinate on each cover. On universal covers the lifted products, relative to their sections, are copies of $(\mathbb R^3\times P,\mathbb R^3\times\{*\})$ indexed by the cosets of $H_{i,k}$. Hence
$$
H_4(\widetilde K_{i,k},\widetilde Z;\mathbb Z)\cong\mathbb F_2[(\Gamma\times\langle z\rangle)/H_{i,k}] \tag{12}
$$
(finite sums of left cosets, with the left translation action), and the other relative integral homology groups vanish. Collapsing $P$ to its basepoint is an equivariant retraction onto $\widetilde Z$, which splits the absolute homology into that of $\widetilde Z$ and the relative part, also over $\mathbb F_2$, where the relative group in degree 4 is the same permutation module; $z$ acts trivially on the homology of $\widetilde Z=\widetilde Y\times\mathbb R$ (translation in $\mathbb R$).

**Lemma 9 (split maps).** For an edge $e:i\to j$ put $d=s_e$, $k=|d|$, $\epsilon=\mathrm{sign}\,d$. There are maps
$$
K_{i,1}\xrightarrow{\ r\ }K_{j,k}\xrightarrow{\ s\ }K_{i,1},\qquad rs\simeq\mathrm{id}_{K_{j,k}}. \tag{13}
$$
In the normalized coordinates $r$ induces the identity on $\Gamma$ and $z\mapsto z^\epsilon$ on fundamental groups, and $s$ induces the inverse.

*Proof.* Put $F=[\epsilon,P_e]$ on $T^3$ and $B_\epsilon=\mathrm{id}_Y\times[\epsilon]$ on $Z$. By (10) there is a homotopy $H:B_\epsilon\circ u_{i,1}\simeq u_{j,k}\circ F$ of maps $T^3\to Z$: indeed $B_\epsilon u_{i,1}(t,x)=(j_i(t,x),\epsilon t)$ and $u_{j,k}F(t,x)=(j_j(k\epsilon t,P_ex),\epsilon t)=(j_j\circ[d,P_e](t,x),\epsilon t)$, and (10) gives $j_i\simeq j_j\circ[d,P_e]$. The number of sheets of the covering $F$ of $T^3$ is $p=\det P_e$, a positive power of 5, so odd, whatever the parity of $k$.

*The map $r$.* Set $r=B_\epsilon$ on $Z$. On the copy of $P$ over $w\in T^3$ start with the inclusion of the copy over $F(w)$ in $K_{j,k}$ and move its basepoint backwards along $H(w,-)$; by homotopy extension for the cofibration $T^3\times\{*\}\subset T^3\times P$ this is a continuous family, and its end maps fit with $B_\epsilon$ on the adjunction.

*The map $s_0$.* In $K_{i,1}$ move the basepoint of the inclusion of the copy over $w$ along $B_\epsilon^{-1}H(w,-)$, giving maps $\sigma_w:P\to K_{i,1}$ based at $B_\epsilon^{-1}u_{j,k}F(w)$. Define $s_0=B_\epsilon^{-1}$ on $Z$, and on the copy of $P$ over $y\in T^3$ take the sum of the $\sigma_w$ over the $p$ points $w\in F^{-1}(y)$, as follows. Write $S^3=D^3/\partial D^3$. Fix a small embedded torus of revolution $T^2\subset\mathrm{int}\,D^3$ and use the last two torus coordinates of each $w$ as a point of it; these points are distinct for distinct $w$ over the same $y$, since the first circle coordinate of $w$ is $\epsilon$ times that of $y$. By compactness and local triviality of the finite cover there is a uniform positive lower bound for the distances between these points (no bound is needed if $p=1$), so small disjoint round balls of a common radius about them exist. Collapse the exterior of the balls, identify each ball modulo its boundary with $S^3$ by translation and positive dilation, smash with $\mathbb RP^2$, and apply the corresponding $\sigma_w$. This is continuous wherever the sheets can be labelled, and independent of the labelling, so it defines $s_0:K_{j,k}\to K_{i,1}$.

*$rs_0$ is a homotopy equivalence.* The composite fixes $Z$. On the copy over $y$, each of its $p$ summands is the inclusion of that copy with basepoint moved along a path and back along the same path, so it is based homotopic to the inclusion (contract the loop relative to its endpoints and use homotopy extension). Hence, on universal covers with the lift fixing $\widetilde Z$, every summand is based homotopic to the inclusion of the same lifted copy, and since each ball has degree one in the suspension coordinate, $rs_0$ acts on (12) as multiplication by $p$, that is, as the identity. The other relative integral groups vanish. By the relative homology sequence, $rs_0$ induces an isomorphism on the integral homology of the simply connected universal covers, hence is a homotopy equivalence there (Whitehead), and since it is an isomorphism on $\pi_1$ it is a homotopy equivalence. Put $s=s_0\circ(rs_0)^{-1}$, with a homotopy inverse. $\square$

# 8. Closed manifolds and the realization of every allowed degree

Write $n=m+1$ with $4\mid m$ and $m\ge16$.

## 8.1. Smooth neighbourhoods of the spines

Take a finite simplicial model $K$ of $K_{i,1}$ of dimension at most 8 and embed it linearly in $\mathbb R^n$ by placing its vertices in general position; this is possible since $2\cdot8<n$. We construct a compact smooth domain $N\supset K$ with the following properties.

* $N$ deformation retracts onto $K$, and $N\setminus K$ deformation retracts onto $\partial N$.
* For every neighbourhood $O$ of $K$ there is a smooth isotopy of embeddings $N\to N$, starting at the identity, ending with an embedding into $O\cap\mathrm{int}\,N$.

Triangulate a box around $K$ with $K$ as a subcomplex (cut by finitely many hyperplanes supporting the simplices of $K$ and triangulate the cells), and pass to the barycentric subdivision, so that $K$ is a full subcomplex. Let $q$ be the piecewise linear function equal to 0 at the vertices of $K$ and 1 at all other vertices. On $\{0<q<1\}$ every point is uniquely $(1-q)y+qw$ with $y$ in the face of the smallest containing simplex spanned by vertices of $K$ and $w$ in the opposite face; $y,w$ depend continuously on the point there, and along the segment from $y$ to $w$ the function $q$ is the linear parameter, so the gradient of every incident top simplex takes the value 1 on $w-y$.

Smooth $q$ by convolution near the compact band $\{1/4\le q\le3/4\}$ to $q'$ with $|q'-q|<1/16$ there and $dq'(w-y)>1/2$ there; this is possible because near each point only finitely many simplex gradients occur, all with value 1 on the local direction $w-y$, and compactness makes the estimate uniform for small convolution radii. Let $N$ be the union of $\{q\le1/4\}$ and $\{q'\le1/2\}\cap\{1/4\le q\le3/4\}$. It is a compact smooth manifold with boundary $\{q'=1/2\}$, each segment from $K$ meets the boundary exactly once, and sliding along the segments gives the two deformation retractions (continuity at $K$ holds because the distance to the projected endpoint is bounded by a constant times $q$). For the shrinking isotopy, for small $\delta>0$ approximate the field $y-w$ on the band $\{\delta/2\le q\le3/4\}$ by a smooth field on which all incident derivatives of $q$ are less than $-1/2$ and the derivative of $q'$ on $\partial N$ is negative (same compactness argument), multiply by a smooth cutoff equal to 1 on $\{\delta\le q\le2/3\}$ and zero near the ends of the larger band, and flow: the flow decreases $q$ also across faces (by piecewise linearity), and for a long enough time pushes $N$ into $\{q<2\delta\}$.

Let $N_{i,k}$ be the connected $k$-fold cover of $N_i=N$ in the time direction (the cover corresponding to $K_{i,k}\to K_{i,1}$), with $N_{i,1}=N_i$. The three properties lift to $N_{i,k}$ and its lifted spine, and $N_{i,k}\simeq K_{i,k}$ with the stated fundamental group coordinates. Each $N_{i,k}$ has the tangent framing pulled back from $\mathbb R^n$. Paths, loops and 2-disks in $N_{i,k}$ can be moved off the spine (dimension at most 8, and $2+8<n$) and then pushed to the boundary, so $\partial N_{i,k}$ is connected and its inclusion induces an isomorphism on $\pi_1$.

## 8.2. The marked circle and the closed manifolds

Choose an oriented embedded circle in $\mathrm{int}\,N_i$ representing $z$, with a tube $S^1\times D^m$ whose normal framing is chosen so that the tangent vector followed by the normal frame is a nullhomotopic loop of oriented frames in the global trivialization. This is possible because the oriented normal bundle over a circle is trivial and $SO(m)\to SO(n)$ is an isomorphism on $\pi_1$ for $m\ge3$. The preimage in $N_{i,k}$ is one circle (its projection has time degree 1) with the pulled-back tube, covering by $(t,v)\mapsto(kt,v)$, and its full frame is still nullhomotopic.

Double $N_{i,k}$ along its boundary, $DN_{i,k}=N_+\cup_\partial N_-$, orienting the halves oppositely. Put
$$
Q_m=T^m\#T^m\#\mathbb CP^{m/2}.
$$
Remove the interior of the marked tube in the positive half of $DN_{i,k}$ and the interior of a product tube $D^m\times S^1$ about $\{\mathrm{pt}\}\times S^1$ in $Q_m\times S^1$ (at a point away from the connected-sum regions), and glue the boundaries by a fixed reflection in the normal coordinate and the identity on the circle. With smooth collars this gives a smooth closed connected oriented $n$-manifold $M_{i,k}$; write $M_i=M_{i,1}$. The cyclic covers of the two pieces agree on the tubes and give an oriented $k$-fold covering $M_{i,k}\to M_i$. Changing a tube radius changes the manifold only by an orientation-preserving diffeomorphism (radial reparametrization in a larger product neighbourhood), on covers as well; so the smaller radii used below change nothing.

## 8.3. Realizing the edges

Let $e:i\to j$ have label $d$, $k=|d|$, $\epsilon=\mathrm{sign}\,d$. Transport (13) along the homotopy equivalences $N\simeq K$ to maps $r:N_i\to N_{j,k}$ and $s:N_{j,k}\to N_i$ with $rs\simeq\mathrm{id}$.

*An embedding homotopic to $s$.* We use the equal-dimensional immersion theorem in the form [9, Theorem 1.5, p. 2]: for $n$-manifolds $M$, $N$ with $M$ compact and open (no closed component; equivalently, by [9, Lemma 1.6], with a handle decomposition without $n$-handles) and $N$ without boundary, immersions $M\to N$ correspond up to homotopy to formal immersions. The source $N_{j,k}$ is compact and connected with nonempty boundary; the target is $\mathrm{int}\,N_i$. After moving $s$ into the interior, the two trivial tangent bundles give a formal immersion over $s$ by a constant matrix of determinant sign $\epsilon$, so there is an immersion homotopic to $s$ through formal immersions to this constant matrix. A small smooth perturbation makes it injective on the lifted spine: for two open simplices of the spine the set of pairs of distinct points in their product has dimension at most 16, less than the codimension $n$ of the diagonal in the square of the target, so transversality removes coincidences; near the diagonal of the source, local injectivity of an immersion excludes coincidences uniformly for all small $C^1$ perturbations, and on the remaining compact set of pairs finitely many localized perturbations, moving one point independently of the other, give transverse evaluation maps. These perturbations remain immersions in the same formal class. By compactness and local injectivity the result is injective on a neighbourhood of the spine. Precomposing with the shrinking isotopy of Section 8.1 gives an embedding
$$
E:N_{j,k}\hookrightarrow\mathrm{int}\,N_i
$$
homotopic to $s$, with derivative formally homotopic to the constant matrix.

*The tube.* The image under $E$ of the marked circle of $N_{j,k}$ is freely homotopic to the marked circle of $N_i$ traversed with sign $\epsilon$, because $s$ acts by $z\mapsto z^\epsilon$. By parametric general position this homotopy can be taken to be an isotopy of embedded circles: vanishing of the loop derivative has codimension $n>2$ in the two-parameter family, and a double point at the same time has codimension $n>3$ in the three-parameter family of pairs of distinct parameters and time; perturb values and first derivatives in charts, fixed near the ends. The two full frames along the parametrized circles are homotopic in the ambient trivialization (in the sign-$\epsilon$ component) by the nullhomotopic choices and the formal homotopy of $dE$ to a constant matrix; transport along the isotopy does not change their loop classes. With the tangent vectors fixed, the remaining normal frames agree up to homotopy by the $\pi_1$ isomorphism $SO(m)\to SO(n)$. This gives a framed isotopy, and isotopy extension and uniqueness of tubular neighbourhoods (on a smaller radius) put $E$ in the form $(t,v)\mapsto(\epsilon t,v)$ on small marked tubes, by an ambient isotopy supported in the interior.

*The map of closed manifolds.* Let $\varphi:DN_i\to N_i$ be the fold. View $E(N_{j,k})$ inside $N_+$. On it $r\varphi$ is homotopic to $E^{-1}$, by $rE\simeq rs\simeq\mathrm{id}$. Extend this homotopy from the collared compact submanifold $E(N_{j,k})$ to all of $DN_i$, obtaining $R:DN_i\to N_{j,k}$ equal to $E^{-1}$ on $E(N_{j,k})$. Define $DN_i\to DN_{j,k}$ by $E^{-1}$ into the positive half on $E(N_{j,k})$ and by $R$ into the negative half on the closed exterior; the two agree on the common boundary in the double. The small positive marked tube of the target has exactly the marked tube of the source as preimage, where the map is $(t,v)\mapsto(\epsilon t,v)$. Hence it restricts to the tube exteriors and glues with $(q,t)\mapsto(q,\epsilon t)$ on the exterior in $Q_m\times S^1$ (which commutes with the fixed normal reflection). The resulting map $M_i\to M_{j,k}$ has degree $\epsilon$, by counting preimages of a point in the interior of the second piece. Composing with the $k$-fold covering $M_{j,k}\to M_j$ gives degree $\epsilon k=d$. Constant maps give degree 0. Since every nonzero member of $S_{ij}$ is the label of an edge from $i$ to $j$,
$$
S_{ij}\subseteq D(M_i,M_j). \tag{14}
$$

# 9. The image subgroup and the sign of a degree

As in Section 8, $n=m+1$ with $4\mid m$ and $m\ge16$. The fundamental group of every $M_i$ is
$$
\Delta=G\times\langle z\rangle,\qquad G=\Gamma*B_1*B_2,\qquad B_1=B_2=\mathbb Z^m, \tag{15}
$$
by the boundary isomorphism of Section 8.1, general position for the tube removals, and van Kampen along the circles (the two torus groups are distinct factors). Since $\Gamma$ is a free factor, it is malnormal in $G$, so (9) holds in $G$.

We use the action of $G$ on its free product tree: vertices are the elements of $G$ and the left cosets of $\Gamma$, $B_1$, $B_2$, an element joined to the three cosets containing it; edge stabilizers are trivial, and the stabilizer of a coset vertex $g\Gamma$ (or $gB_l$) is the conjugate $g\Gamma g^{-1}$ ($gB_lg^{-1}$). A nontrivial element of a conjugate factor fixes only its coset vertex. An element that fixes no vertex acts by translation along a unique axis; its centralizer preserves the axis and acts on it by translations with trivial kernel (the kernel would fix edges), so this centralizer is cyclic. The centralizer of a nontrivial element fixing a vertex fixes that vertex. Hence every noncyclic abelian subgroup of $G$ lies in a conjugate of a factor.

**Lemma 10 (image subgroup and sign).** Let $f:M_i\to M_j$ have degree $d\ne0$. After composing with an inner automorphism, the induced homomorphism $\Delta\to\Delta$ is
$$
(g,z^t)\longmapsto\big(\alpha(g),\,z^{\lambda(g)+dt}\big) \tag{16}
$$
with $\alpha$ an automorphism of $G$ that fixes $\Gamma$ pointwise and maps $B_1,B_2$ isomorphically onto conjugates of the two torus factors (possibly interchanged), and $\lambda:G\to\mathbb Z$ a homomorphism vanishing on $\Gamma$. In particular it is injective with image of index $|d|$.

*Proof.* *Finite index.* If the image had infinite index, $f$ would lift to the corresponding connected noncompact cover of $M_j$, whose ordinary top homology vanishes, so $\deg f=0$. *The time factor.* A finite-index subgroup of $G$ contains nontrivial powers of elements of both torus factors, which fix different vertices, so its centralizer is trivial. The image of $z$ is central in the image of $f_*$, so its $G$-component is trivial: $f_*(g,z^t)=(\alpha(g),z^{\lambda(g)+ht})$ for some homomorphisms $\alpha:G\to G$, $\lambda:G\to\mathbb Z$ and an integer $h$, with $\alpha(G)$ of finite index. $\lambda$ vanishes on $\Gamma$ because $\Gamma$ has finite abelianization.

*$\alpha$ is onto.* Suppose $\alpha(G)$ has index $b$. Model $G$ by a central vertex joined by three edges to $Y$ and to two $m$-tori. The connected $b$-sheeted cover has $b$ central vertices, $3b$ edges, $b_0\le b$ components over $Y$ and $b_1,b_2\ge1$ components over the tori, each contributing first Betti number at least $m$ (a torus cover is a torus). Its first Betti number is therefore at least
$$
1+3b-(b+b_0+b_1+b_2)+m(b_1+b_2)=1+2b-b_0+(m-1)(b_1+b_2)\ \ge\ 2m+b-1 .
$$
Since the first Betti number of $G$ is $2m$ and $\alpha(G)$ is a quotient of $G$, $b=1$.

*The factors.* The map induced by $\alpha$ on the free part $\mathbb Z^{2m}$ of the abelianization of $G$ is onto, hence unimodular. The image of each $B_l$ is a noncyclic abelian subgroup (its image in the free abelianization has rank $m$), so it lies in a conjugate factor, which cannot be a conjugate of $\Gamma$ (which contributes nothing to the free part). Unimodularity forces the images of $B_1,B_2$ to lie in conjugates of distinct torus factors, each mapped by a unimodular matrix onto it. Killing both torus factors (normal closures) induces a surjection $\Gamma\to\Gamma$, an automorphism since $\Gamma$ is Hopfian; so $\alpha|_\Gamma$ is injective. Its image is a copy of $\Gamma$, which fixes a vertex of the tree by Lemma 6; that vertex is not an element vertex (trivial stabilizer) or a torus coset vertex ($\Gamma$ is not abelian, since its abelianization is finite while it contains $\mathbb Z^3$), so the image lies in a conjugate $g\Gamma g^{-1}$; it projects onto $\Gamma$ in the quotient, so it equals $g\Gamma g^{-1}$. Since every automorphism of $\Gamma$ is inner, after conjugating we may assume $\alpha|_\Gamma=\mathrm{id}$.

*$\alpha$ is injective.* Mark the three coset vertices whose stabilizers are the three images $\alpha(\Gamma)$, $\alpha(B_1)$, $\alpha(B_2)$; they are distinct, having different types. If one of them lies in the interior of the subtree spanned by the three, two branches at it can be brought to start along the same edge by an element of its stabilizer, which acts transitively on the incident edges; conjugating the factor(s) in one branch by that element is precomposition with a partial conjugation automorphism of $G$ (the element lies in the image of the fixed factor) and strictly decreases the number of edges of the spanning subtree. After finitely many steps the three vertices are leaves of their spanning subtree. Then a nonidentity element of any of the three stabilizers moves the branch point and the regions beyond the other two leaves into the region beyond its own leaf (no incident edge is fixed), so every nonempty reduced product moves the branch point. Hence the free product of the three images is the free product of the factors, and $\alpha$ is injective. Then (16) with $h$ in place of $d$ has finite-index image only if $h\ne0$, and then it is injective with index $|h|$.

*$h=d$.* Use rational cohomology. Let $t_i\in H^1(M_i;\mathbb Q)$ be the time class (dual to $z$, zero on $G$) and $V_i$ the span of the $2m$ classes of the torus factors. By (16), $f^*V_j=V_i$ and $f^*t_j=ht_i+v$ with $v\in V_i$. There is a degree-one map $M_i\to Q_m\times S^1$ equal to the identity on the exterior in $Q_m\times S^1$: on the other exterior extend the circle coordinate by its cohomology class (maps to a circle are classified by $H^1$) with a collar homotopy, and cone the normal coordinate to zero inside a collar. Pull back along it the orientation class $\omega$ of $Q_m$ and the class $x$ of $\mathbb CP^{m/2}$ given by the $(m/4)$-th power of the hyperplane class; write $\omega_i,x_i$ for the pullbacks. Then
$$
x_i^2=\omega_i,\qquad x_iV_i=\omega_iV_i=0,\qquad\langle\omega_it_i,[M_i]\rangle=1,
$$
and the product of an oriented integral basis of either torus factor is $\omega_i$. Since $f^*$ maps each oriented integral torus basis to an integral basis of one torus factor (Lemma 10's unimodular matrices), $f^*\omega_j=\pm\omega_i$.

In degree $m/2$ the classes annihilated by all of $V_i$ form exactly $\mathbb Qx_i$. Indeed in degrees $m/2$ and $m/2+1$ the cohomology of $M_i$ is the direct sum of that of the two closed pieces $DN_i$ and $Q_m\times S^1$: restriction to each tube exterior is an isomorphism in these degrees by excision (the removed codimension is $m$), and the common boundary $S^1\times S^{m-1}$ has no cohomology in these degrees or the preceding ones. The piece $DN_i$ contributes nothing in degree $m/2$: by the retraction of the double to one half, excision and duality,
$$
H_q(DN_i;\mathbb Z)\cong H_q(N_i;\mathbb Z)\oplus H^{n-q}(N_i;\mathbb Z), \tag{17}
$$
and $N_i$ has the rational homology of $Z$ ($P$ is rationally acyclic), which vanishes above degree 5, while $m/2\ge8$ and $n-m/2\ge9$. In $Q_m\times S^1$ every class of degree $m/2$ is $cx+y$ with $c\in\mathbb Q$ and $y$ in the span of products of torus classes (from either torus, with or without the factor $t_i$; the projective summand contributes only $x$ in degree $m/2$ and nothing in the odd degree $m/2-1$); products of classes from different tori vanish. Since $xV=0$, $(cx+y)v=yv$ for $v\in V$. Write $y=y_1+y_2$ with $y_l$ in the part coming from the $l$-th torus (each $y_l$ is $a_l+b_lt_i$ with $a_l,b_l$ in the exterior algebra of that torus on an oriented integral basis, in degrees $m/2$ and $m/2-1$). If $y_1\neq0$, some coefficient of $a_1$ or $b_1$ is nonzero, and multiplying by a basis class $v$ of the first torus missing from that monomial gives $yv=y_1v\neq0$: the product stays in degree at most $m/2+1<m$, it lies in the first-torus part, and monomials with and without $t_i$ remain independent. The same holds for $y_2$. Hence $y$ annihilated by all of $V$ forces $y=0$. This proves the claim.

Hence $f^*x_j=cx_i$ for some $c\in\mathbb Q$, so $f^*\omega_j=c^2\omega_i$ and the sign above is $+$. Pairing $f^*(\omega_jt_j)=\omega_i(ht_i+v)=h\,\omega_it_i$ with $[M_i]$ gives $d=h$. $\square$

## 9.1. A nonzero degree acts onto on the universal cover

Write $H_i=H_{i,1}$, a subgroup of $\Delta$. Over $\mathbb F_2$, as $\Delta$-modules,
$$
H_4(\widetilde M_i;\mathbb F_2)\cong V_i'\oplus\mathbb F_2[\Delta/H_i],\qquad z|_{V_i'}=\mathrm{id}. \tag{18}
$$
For the double: in the universal cover of $DN_i$ the two halves are universal covers of $N_i$ meeting along the universal cover of the boundary (by the $\pi_1$ isomorphism), and the inclusion of one half is an isomorphism in degree 4, because the relative groups of the pair in degrees 4 and 5 are, by excision and duality, compactly supported cohomology groups of the other lifted half in degrees $n-4,n-5>8$, which vanish by the proper deformation retraction onto the lifted spine of dimension at most 8 (proper by equivariance and compactness of the quotient). So (12) gives the permutation summand, and the rest of the fourth homology of this piece is fixed by $z$. Both tube exteriors have fundamental groups injecting into (15), so their preimages in $\widetilde M_i$ are disjoint unions of copies of their universal covers; removing the lifted tubes does not change fourth homology (excision in codimension $m$), and the lifted common boundaries $\mathbb R\times S^{m-1}$ have no homology in degrees 3 and 4. Mayer–Vietoris gives the direct sum of the modules of the two pieces induced up to $\Delta$. The universal cover of $Q_m\times S^1$ has $z$ acting trivially on homology, and $z$ is central, so $z$ acts trivially on all the induced copies. This proves (18).

Let $f:M_i\to M_j$ have degree $d\ne0$. Lift $f$ to the cover of $M_j$ corresponding to the image of $f_*$, which has index $|d|$ by Lemma 10 (even if $\lambda\ne0$); the lift has degree $\mathrm{sign}\,d$ and induces an isomorphism on $\pi_1$. The further lift $\widetilde f:\widetilde M_i\to\widetilde M_j$ is proper (equivariance with respect to that isomorphism and compactness of the quotients) and has the same degree $\pm1$: after smooth approximation, each preimage of a regular value in the intermediate cover gives exactly one preimage of a chosen lift of that value, with the same local sign, and the lifted approximating homotopy is proper. Hence the lift $\widetilde f_*$ (the map $f_*$ itself need not be onto when $d$ is even) is onto on ordinary fourth homology of the universal covers over $\mathbb F_2$: for every $\eta\in H_c^{n-4}(\widetilde M_j;\mathbb F_2)$,
$$
\widetilde f_*\big(\widetilde f^*\eta\cap[\widetilde M_i]_{\rm lf}\big)=\eta\cap[\widetilde M_j]_{\rm lf},
$$
with locally finite fundamental classes, and duality gives all of ordinary fourth homology in this form. The unit degree upstairs matters because $d$ may be even.

# 10. One character excludes every forbidden degree

**Lemma 11 (forbidden orbits).** For $d\in\mathbb Z\setminus\{0\}$ let $H_i'(d)=\langle (a,z^d),(b_i(r),1):r\in\mathbb Z^2\rangle\le\Delta$. The translates of the $H_i'(d)$-fixed vectors span $\mathbb F_2[\Delta/H_j]$ if and only if $d\in S_{ij}$.

*Proof.* If $e:i\to j$ is an edge with label $d$, then by (8) the coset $(c_e,1)H_j$ is fixed by $H_i'(d)$: $(c_e,1)^{-1}(a,z^d)(c_e,1)=(a^d,z^d)=(a,z)^d$ and $(c_e,1)^{-1}(b_i(r),1)(c_e,1)=(b_j(P_er),1)$ lie in $H_j$. Its translates form the basis.

Conversely let $d\notin S_{ij}$. A fixed vector has finite support, so every coset $(x,z^t)H_j$ in its support has finite orbit under $H_i'(d)$, and positive powers of each of the three generators fix it. Since $H_j=\{(a^cb_j(u),z^c)\}$, this gives, for some $l,r_1,r_2>0$ and $u,v_1,v_2\in\mathbb Z^2$, the relations in $G$
$$
x^{-1}a^lx=a^{dl}b_j(u),\qquad x^{-1}b_i(r_he_h)x=b_j(v_h)\quad(h=1,2),
$$
where $e_1,e_2$ are the coordinate vectors. So conjugation by $x$ carries a finite-index subgroup of $L_i$ into $L_j$, with image of rank 3 (conjugation is injective), hence of finite index; thus $x\in C_G$. By (9), $D_x=\mathrm{diag}(s,R)\in\mathcal D_3$ is block diagonal, and the first relation forces $u=0$ and $s=d$. By (7),
$$
\ell\,T_jRT_i^{-1}\notin\mathbb Z^{1\times2}. \tag{19}
$$

Choose an injective homomorphism $\chi:\mathbb Z[1/5]/\mathbb Z\to\overline{\mathbb F}_2^{\,\times}$: take a primitive fifth root of unity, then a fifth root of it, and so on; these have orders $5,5^2,\dots$ and give compatible injections on the cyclic subgroups that exhaust the domain. Let $\tau_2$ be the last two coordinates of $\tau$ in (9). Define an $\mathbb F_2$-linear functional with values in $\overline{\mathbb F}_2$ on the basis of $\mathbb F_2[\Delta/H_j]$ by
$$
\Phi\big((y,z^q)H_j\big)=\begin{cases}\chi\big(\ell\,T_j\,\tau_2(y)\bmod\mathbb Z\big),& y\in N_G,\\ 0,& y\notin N_G.\end{cases} \tag{20}
$$
Right multiplication by $H_j$ preserves membership in $N_G$ and changes the argument of $\chi$ by an integer, since $\tau_2(a)=0$ and $\ell\,T_jT_j^{-1}r=\ell r$; so $\Phi$ is well defined, and $\Phi(H_j)=1$.

Split the support of a fixed vector into orbits of the subgroup $(b_i(\mathbb Z^2),1)$; the coefficients are constant on each orbit. Take an **arbitrary** left translate by $(g,z^p)$ of the orbit through $(x,z^t)H_j$. Its group coordinates have representatives
$$
gx\,\big(x^{-1}b_i(r)x\big)\qquad(r\in\mathbb Z^2).
$$
The increments $x^{-1}b_i(r)x$ lie in $N_G$, with $\tau_2$-value $RT_i^{-1}r$ by (9). If $gx\notin N_G$, the whole translated orbit has value 0. Otherwise its values are the value at $r=0$ times $\chi(\ell\,T_jRT_i^{-1}r\bmod\mathbb Z)$. This character of $r\in\mathbb Z^2$ is trivial on the stabilizer of the orbit (by well-definedness of (20)) and nontrivial by (19). So its sum over the finite quotient by the stabilizer is zero: translating the sum by a point of nontrivial character value multiplies it by that value without changing it. This holds on every orbit, whichever coordinate detects the nonintegrality there. Hence $\Phi$ vanishes on all translates of all $H_i'(d)$-fixed vectors, while $\Phi(H_j)=1$; they do not span. $\square$

**Conclusion of the realization.** Let $f:M_i\to M_j$ have degree $d\ne0$; use the normalization of Lemma 10. Compose the surjection of Section 9.1 with the projection of (18) onto the target permutation summand. The source summand $V_i'$ maps to zero: by equivariance via (16) its image consists of $z^d$-fixed vectors, but $z^d$ has only infinite orbits on $\Delta/H_j$ ($z$ is central and $H_j$ contains no nonzero power of $z$, by independence of the three lattice generators), and the vectors have finite support. The source permutation summand is generated by the vector $H_i$, whose image is fixed by the image of $H_i$, which is $H_i'(d)$ by (16) (recall $\lambda|_\Gamma=0$ and $h=d$). So the translates of this image vector by the image group, and therefore by $\Delta$, span $\mathbb F_2[\Delta/H_j]$. By Lemma 11, $d\in S_{ij}$. With (14) this gives $D(M_i,M_j)=S_{ij}$ for all $i,j$.

# 11. Common fundamental group and homology

The group (15) is the same for all $i$. The integral homology of $K_{i,1}$ splits, by the collapse of $P$, as the homology of $Z$ plus the relative homology of $(T^3\times P,T^3\times\{*\})$, so it does not depend on $i$; by (17) and the universal coefficient theorem neither does the homology of $DN_i$. Let $X$ be either closed piece ($DN_i$ or $Q_m\times S^1$) and $X^\circ$ its tube exterior. For $2\le q\le n-3$ excision gives $H_q(X^\circ)=H_q(X)$. In degree $n-2$ the same holds because $H_{n-1}(X)\to H_{n-1}(X,X^\circ)\cong\mathbb Z$ is the intersection number with the marked circle, which is onto because the time class is integral and takes the value 1 on that circle; and $H_n(X)\to H_n(X,X^\circ)$ is an isomorphism by orientation. In the Mayer–Vietoris sequence of $M_i=DN_i^\circ\cup(Q_m\times S^1)^\circ$ the boundary circle injects into the degree-one groups and the boundary sphere $S^{m-1}$ maps to zero in both exteriors (by the same surjectivity), so for $2\le q\le n-2$ the group $H_q(M_i)$ is the direct sum of those of the two closed pieces. Degree 1 is fixed by (15), degree $n-1$ by duality with $H^1$, and degrees 0 and $n$ by connectedness and orientation. This completes the realization, and with Section 4 the proof of Theorem 1. $\square$

# 12. Proof of Corollary 4

Necessity in items 1 and 2: every $D(M,N)$ contains 0 (constant maps) and is c.e. by [2, Proposition A.1].

*Item 1.* Let $W_1,W_2,\dots$ be a standard list of all c.e. subsets of $\mathbb Z$. Take indices $0$ and $e\ge1$ and put $S_{00}=S_{ee}=\{0,1\}$, $S_{0e}=W_e\cup\{0\}$, and $\{0\}$ in every other entry. This table is uniformly c.e. (one program dovetails all $W_e$), and it satisfies (1): a product of two composable entries $S_{ij}S_{jk}$ is $\{0\}$ unless both lie on the path $0\to0\to e\to e$ or both are diagonal $\{0,1\}$, and $\{0,1\}(W_e\cup\{0\})\{0,1\}=W_e\cup\{0\}$. By Theorem 1 there are smooth closed connected oriented $n$-manifolds $M_0,M_e$ with $D(M_0,M_e)=W_e\cup\{0\}$, and every c.e. set containing 0 has this form.

*Item 2.* Take indices $t_1,t_2,\dots$ and one index $x_\sigma$ for each finite sequence $\sigma=(e_1,\dots,e_r)$ of positive integers, numbered computably. Put $\{0,1\}$ on every diagonal, $S_{x_\sigma t_h}=W_{e_h}\cup\{0\}$ for $h\le r$, and $\{0\}$ in every other entry. No two entries other than diagonals and $\{0\}$ are composable (each nontrivial off-diagonal entry goes from some $x_\sigma$ to some $t_h$), so (1) holds, and the table is uniformly c.e. Let $N_h$ and $M_\sigma$ be the manifolds of Theorem 1. Given $A_1,\dots,A_r$, choose $e_h$ with $W_{e_h}\cup\{0\}=A_h$ and take $M=M_{(e_1,\dots,e_r)}$.

*Item 3.* A c.e. multiplicative submonoid $S\ni0$ satisfies (1) as a table with one entry ($1\in S$ as a monoid). Apply Theorem 1. $\square$

# 13. Verification

The theorems are proved on paper. Four standard-library Python programs check finite instances of the two combinatorial steps in exact integer and rational arithmetic, and a fifth tries to break them. Run in `verify/` of the archive with Python 3.10 or later; total time under 30 seconds on an Apple Silicon Mac (single thread each; observed times are in the logs).

| Command | Last line printed after its checks pass |
|:---|:---|
| `python3 -B check.py --base` | `Identities, both cancellations and distinct inverse letters passed.` |
| `python3 -B check.py` | `42129 path comparisons including 582 integral rows passed.` |
| `python3 -B verify.py` | `Cancelling-pair insertion and rational rows agree on all 42129 choices, with 582 accepted.` |
| `python3 -B guard.py --base` | `The single excursion is safe until a nontrivial loop is admitted.` |
| `python3 -B guard.py` | `163840 saturation comparisons passed. Safe counts [1046, 1070, 1088, 4592, 32768].` |
| `python3 -B guard_verify.py` | `Graph reachability in all 163840 cases gave counts [1046, 1070, 1088, 4592, 32768].` |
| `python3 -B stress.py` | `Stopping-time cutoffs and dimension inequalities passed.` |

: Replay commands and their final output lines (copied from the logs of a fresh unzip of the archive).

* `check.py` implements Theorem 5 with integer numerator matrices and a power-of-five denominator, including inverses, for the graph with arrows of labels 4 and 8 from vertex 0 to vertex 1, an arrow of label $-3$ back, and a loop of label 2 at a third vertex, with codes $h$ as in Sections 5–6 (root edges even, arrows odd). For every signed word of length at most 4 in the 8 signed arrows and all 9 ordered pairs of vertices (42,129 cases) it asserts that the row test of (5) holds exactly when free cancellation leaves a directed path between the two vertices, and that the label is then the path label. 582 cases pass the row test, and the accepted labels from vertex 0 to vertex 1 are asserted to be exactly $\{4,8,-48,-96,-192\}$ and the accepted one-arrow words to be exactly the four arrows with their endpoints and labels. The loop at the third vertex has label $2=8/4$, the same quotient as the two arrows; it is never accepted between 0 and 1. `--base` checks only the letter matrices: for each letter the product of its matrix with the numerator of its inverse (the adjugate) is $5I$, and the corresponding product with the denominator 5 passes the row test; single inverse letters fail it, and the mixed products $AB_0^{-1}$ and $A^{-1}B_0$ fail it.
* `verify.py`, written separately, uses rational row vectors and changes of basis instead of matrices, generates the expected accepted cases by inserting cancelling pairs into directed paths, and checks the same 42,129 cases with the same 582 accepted, including the exact set $\{4,8,-48,-96,-192\}$ of accepted labels from vertex 0 to vertex 1; it also checks the exact denominator (6) for all 39,365 reduced words of length at most 9 in the two basic letters and their inverses.
* `guard.py` checks the one-vertex extension test (2) in a finite model: languages are replaced by their sets of values in the cyclic group of order 3, and the test is compared with the direct closure of the enlarged table, for five closed tables on two old vertices and all $8^5$ choices of the five new entries (163,840 proposals). `guard_verify.py`, written separately, decides the same question by reachability in the product of the graph with the residues and gets the same five counts of safe proposals, 1,046, 1,070, 1,088, 4,592 and 32,768.
* `stress.py` runs the six ordinary commands above and requires their exact final lines, requires every program to refuse to run under `python3 -O` (which strips assertions), runs four deliberately wrong versions (`--mutate`: the two letter matrices identified; the starting vertex erased in the rational check; loops at the new vertex omitted in either extension check) and requires each to fail with an assertion error, checks the 16 transitions between the four letters modulo 5, 155 finite character sums in characteristic 2 of the kind used in Lemma 11, the dimension inequalities used in Sections 8–9 for $n=17,21,\dots,125$, and bounded versions of the stopping times in (3).

The programs check finite instances only. They do not check the infinite constructions, the group theory, the geometry or the identification of all continuous map degrees, which rest on the proofs above. The script that draws Figure 1 asserts the values in both panels; it is not part of the verification of the theorems.

# 14. Scope and limits

* Theorem 1 realizes the tables in every dimension $n\ge17$ with $n\equiv1\bmod4$. We do not determine the least dimension in which all tables occur, and we do not treat other dimensions.
* The theorems concern the sets of degrees only. Nothing is asserted about which homotopy classes of maps realize a degree or about relations among several maps; in particular the second part of [3, Question 11.6], on compatible tuples of maps, is not addressed. Corollary 4 is stated for closed **connected** oriented manifolds.
* In item 3 of Theorem 1 and in Proposition 3 the selection of indices need not be computable; this is what the hypotheses allow.
* References [10] and [11] were read in abstract only and are cited only for the statements in their abstracts.
* The preprints [8] and [12] state that they await independent review; we credit them for the idea of transferring a homotopy section on a finite complex to the double of a regular neighbourhood and for the use of a Moore space (first in [12], then in [8]), but our proofs do not depend on any of their claims. Reference [12] was read in its abstract and first two sections only.
* The proofs are on paper. They were checked by AI referees and by the author, not by peer review, and are not formalized. Steps that a specialist may wish to check closely are the general-position and immersion arguments in Section 8, the handling of $\pi_2$ and $\pi_3$ in Lemma 8, and the use of the Bridson–Short construction in Section 6.4. Publication priority is not claimed.

# 15. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# References

[1] C. Neofytidis, H. Sun, Y. Tian, S. Wang and Z. Wang, On the realisation problem for mapping degree sets, *Proceedings of the American Mathematical Society* 152 (2024), 1769–1776. doi:10.1090/proc/16712; arXiv:2303.11922v2; problem, theorem and page numbers refer to this version.

[2] C. Löh and M. Uschold, $L^2$-Betti numbers and computability of reals, arXiv:2202.03159v4; proposition and page numbers refer to this version.

[3] D. Ganz, One aspherical manifold realizes every computably enumerable mapping degree set, Hexagon preprint 2612.04005v1 (December 2026), <https://hexagonmath.org/pdf/2612.04005v1>.

[4] E. Ercan, Nonrecursive degrees of self-maps of a single closed manifold, Hexagon preprint 2612.08436v1 (dated 4 December 2026), <https://hexagonmath.org/pdf/2612.08436v1>.

[5] OpenAI, A universal group of type $F_\infty$, preprint dated September 23, 2026, in the repository openai/math at commit 0364b3e06d1c3b91010358658966a9ae79491f15, file `preprints/A-universal-group-of-type-F-infinity-September-23-2026/paper.pdf` (SHA-256 67e7907dc8afc00512ff80ba196072860e0d237e5703d9f013af4dbfde835733), <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/A-universal-group-of-type-F-infinity-September-23-2026/paper.pdf>.

[6] F. Wagner, Malnormal subgroups of finitely presented groups, arXiv:2404.00841v2.

[7] M. R. Bridson and H. Short, Complete embeddings of groups, *Bulletin of the Australian Mathematical Society* 110 (2024), 136–144. doi:10.1017/S0004972723001442.

[8] A proposed counterexample to Hopf's degree-one self-map problem, research note, aiXiv 2612.02318v1 (6 December 2026), <https://aixiv.online/html/2612.02318v1>.

[9] J. Francis, The h-principle, Lectures 5 & 6: The Hirsch–Smale theorem, notes by C. Elliott, Northwestern University, January 2011, <https://sites.math.northwestern.edu/~jnkf/classes/hprin/5%266smalehirsch.pdf>.

[10] C. Costoya, V. Muñoz and A. Viruel, Finite sets containing zero are mapping degree sets, *Advances in Mathematics* 457 (2024), 109942. doi:10.1016/j.aim.2024.109942; arXiv:2301.13719.

[11] C. Costoya, V. Muñoz, B. Valverde-Morales and A. Viruel, Realizing additive monoids as mapping degree sets, arXiv:2607.27993v2.

[12] A. Henriksson, Degree-one self-maps of closed manifolds from one-sided inverses, preprint (26 November 2026), Zenodo (record titled "Hopf v1"). doi:10.5281/zenodo.24571309.
