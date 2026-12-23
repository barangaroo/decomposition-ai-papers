---
lang: en
papersize: a4
fontsize: 11pt
geometry:
  - top=22mm
  - bottom=22mm
  - left=22mm
  - right=22mm
  - headheight=15pt
  - headsep=8mm
  - footskip=12mm
colorlinks: true
urlcolor: tealtext
header-includes:
  - |
    \usepackage{tikz,booktabs,fancyhdr,array}
    \definecolor{ink}{HTML}{132E46}
    \definecolor{tealtext}{HTML}{00675F}
    \definecolor{wash}{HTML}{EAF3F4}
    \definecolor{greytext}{HTML}{465F6D}
    \pagestyle{fancy}
    \fancyhf{}
    \renewcommand{\headrulewidth}{0pt}
    \fancyhead[L]{\small\sffamily\bfseries\color{tealtext}decomposition.ai\enspace / \enspace Tensor geometry}
    \fancyhead[R]{\small\sffamily\color{greytext}Preprint, not peer reviewed \enspace 2026-12-23}
    \fancyfoot[L]{\small\sffamily\color{greytext}Stabilizer states after mergers \enspace / \enspace Not peer reviewed}
    \fancyfoot[R]{\sffamily\bfseries\color{ink}\thepage}
    \setlength{\parskip}{5pt plus 1pt minus 1pt}
    \setlength{\parindent}{0pt}
    \setlength{\abovedisplayskip}{6pt}
    \setlength{\belowdisplayskip}{6pt}
    \newcommand{\pagehead}[2]{\noindent{\large\sffamily\bfseries\color{tealtext}#1}\enspace{\LARGE\sffamily\bfseries\color{ink}#2}\par\vspace{3pt}}
    \newcommand{\minor}[1]{\par\medskip\noindent{\large\sffamily\bfseries\color{tealtext}#1}\par}
    \newcommand{\labcap}[2]{{\small\sffamily\color{greytext}\textbf{\color{tealtext}#1}\enspace #2\par}}
    \newcommand{\F}{\mathbb F_2}
    \newcommand{\eps}{\varepsilon}
    \newcommand{\card}[1]{\lvert #1\rvert}
    \newcommand{\ind}{\mathbf{1}}
    \newcommand{\cut}{\Lambda}
    \raggedbottom
---

\begingroup\sffamily\bfseries\color{ink}\raggedright\fontsize{19}{23}\selectfont Eight stabilizer states are necessary and sufficient to match the remaining flattening ranks of Diao’s sixteen-party tensor after every merger\par\endgroup
\vspace{4pt}
\begingroup\sffamily\small\color{greytext}Aditya Reddy Pullagurla \enspace / \enspace decomposition.ai \enspace / \enspace 2026-12-23 \enspace / \enspace DOI 10.5281/zenodo.25566280 \enspace / \enspace Preprint, not peer reviewed\par\endgroup
\vspace{4pt}

**Abstract.** Zibo Diao constructed a tensor $C_*$ on sixteen labelled parties whose bipartite flattening ranks no pure stabilizer state matches [D, Theorem B, Lemma 4.3], together with eight binary stabilizer codes such that, whenever two or more parties merge, one of the eight matches every flattening rank that remains visible [D, Theorem C and §6]. He proved that eight is the minimum among his eighteen candidate codes and left the minimum over arbitrary stabilizer states open. We prove that seven pure complex Pauli stabilizer states never suffice, for arbitrary finite abelian local alphabets and even when every visible rank may be off by a factor below $33/32$. The minimum is therefore exactly eight. The proof shows that for each state one set of at most three labels separates every pair whose merger that state covers, and then counts such sets. Its inputs are a subgroup-sum proof of Diao's balanced inequality for stabilizer cut profiles and 476 exact rank identities of the target. Three exact programs, two of them written independently, check the target data and the eight codes, and Lean 4 checks the subgroup inequality and the counting bound. One corollary, about Euclidean spectral prices, is conditional on Theorem A and Lemma 4.1 of Diao's preprint, which has not been refereed.

\minor{The matching rule}

Let $J$ be the 16 labels of Diao's tensor $C_*$ [D, §5]. For a nonzero complex tensor, write its *cut profile* as $s(S)=\log_2\operatorname{rank}_{\mathbb C} M_{S\mid J\mathbin{\backslash} S}$ for the matrix obtained by flattening along $S$. Write $h$ for the profile of $C_*$. A strict coarsening is a partition of $J$ with a block of size at least two. A state covers it if $s(S)=h(S)$ for **every** union $S$ of blocks. A family is fixed in advance. One member must work for the entire partition. It may depend on the partition.

**Theorem 1.** For $C_*$ the minimum is **eight** for pure complex Pauli stabilizer states on $J$ with arbitrary finite abelian local alphabets. The same answer holds if each profile may deviate from the target by at most $\eps$ bits on each accessible cut, for $0\le\eps<\log_2(33/32)$.

It suffices to cover all $\binom{16}{2}=120$ single-pair mergers. Each is itself a strict coarsening. Conversely, choose two labels in a nonsingleton block. All unions of blocks keep these two together, so a state covering that pair also covers the partition.

For example, suppose $x_3$ and $x_4$ merge. The code in row $w=2$ of Figure 1 misses only the cut $\{x_3,y_1,q_{13}\}$ and its complement. Neither keeps that pair together. All the cuts that remain visible match. The difficulty is to rule out a family of seven states whose errors might be spread over many cuts.

\begin{center}
\small
\begin{tikzpicture}[x=.865cm,y=.465cm]
\input{figures/incidence.tex}
\end{tikzpicture}
\end{center}
\vspace{1pt}
\labcap{Figure 1.}{Exact incidence data for Diao's eight codes [D, §6], drawn from the triples $T_w$ of Table 4. Each row marks a triple. A code covers a pair merger precisely when its row marks exactly one of the two labels. The sixteen columns are distinct, which gives the upper bound in Theorem 1. The column of $x_4$ is empty.}

\newpage

\minor{Known results and prior work}

Table 1 lists what was known for this tensor. Diao's inequality $\cut$ (Section 2) has $\cut(s)\ge0$ for every pure stabilizer cut profile and $\cut(h)=-1$ for the target [D, Lemma 4.3 and the proof of Theorem B], so no stabilizer state matches all cuts before any merger. The last paragraph of [D, §6] shows that within his family of candidate codes eight triples are needed, and states that the optimal number among arbitrary stabilizer realizations remains open. Theorem 1 answers that question at the level of cut ranks.

\begin{center}
\small
\renewcommand{\arraystretch}{1.12}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{3.7cm}>{\raggedright\arraybackslash}p{5.0cm}>{\raggedright\arraybackslash}p{6.1cm}@{}}
\toprule
Source & States allowed & Statement for $C_*$\\
\midrule
Diao [D, Lemma 4.3, proof of Thm B] & Arbitrary pure stabilizer states, no merger & No state matches all cuts: $\cut(h)=-1<0\le\cut(s)$\\
Diao [D, Theorem C and §6] & His eighteen candidate CSS codes & Eight cover all strict coarsenings; no seven of the eighteen do\\
Theorem 1 (here) & Arbitrary pure stabilizer states, finite abelian alphabets, error below $\log_2(33/32)$ bits & No seven states cover all strict coarsenings; the minimum is eight\\
Corollary 3.2 (here) & Modular-adjusted subgroup-sum profiles, error below $1/70$ bit & At least eight are needed\\
\bottomrule
\end{tabular}
\end{center}
\vspace{1pt}
\labcap{Table 1.}{The question in the last paragraph of [D, §6] and what is known about it. All entries concern the same labelled tensor $C_*$.}

The question, the group, the inequality, the eight codes and the counting step come from [D] and its supplement [S]. The new step here is the reduction of an arbitrary stabilizer state, or of any submodular profile satisfying $\cut\ge0$, to a separating set of at most three labels (Lemma 2). Our proof of the inequality for stabilizer profiles (Proposition 3) uses sums of subgroups and the six-cross containment of Pálfy and Szabó in the form dual to [K, Theorem 3, (11)]; Diao's proof [D, Lemmas 4.2–4.3] uses kernels and an annihilator. We found no earlier lower bound over arbitrary stabilizer states for this question. We searched arXiv, OpenAlex (including works citing [K] and [SC]), Zenodo, GitHub (repositories, code, issues and pull requests, including Diao's repository through its commits of 18 December 2026), Hexagon, zbMATH and TheoremSearch on 2026-12-23. The one later preprint we found that cites [D], by J. Su [Su], studies preparation costs of code states and does not address this minimum. This is not a claim of priority.

\labcap{Proof map.}{Section 1 proves Lemma 2, the reduction to separating sets and the count. Section 2 proves the inequality for all stabilizer profiles (Proposition 3, Lemma 3.1, Corollary 3.2). Sections 3 and 4 reconstruct the target and check the identities of Table 2 (Lemma 4). Section 5 combines these into the lower bound, proves the larger tolerance, and recalls the eight states. Corollary 5 alone uses the conditional inputs listed in Section 7.}

\pagehead{01}{Why seven states cannot suffice}

Write $A+y=A\cup\{y\}$ and $A-x=A\mathbin{\backslash}\{x\}$. Call $xy$ a match for $s$ if
$$
|s(S)-h(S)|\le\eps\quad\text{whenever}\quad (x\in S)\ \Longleftrightarrow\ (y\in S).
$$
A set separates $xy$ if it contains exactly one endpoint. Let $\cut$ be a sum of terms $\pm s(A)$, allowing repetition. A term is small for $|A|\le3$. Its allowance is $\eps$, and a large term has allowance $3\eps$. Let $E$ be the sum of the allowances.

**Lemma 2.** Suppose $\eps\ge0$ and $\cut(h)+E<0$. On every large term require the identity for its sign in Table 2. If $s$ is submodular with $\cut(s)\ge0$, some set of at most three labels separates all matches of $s$. On sixteen labels any collection of such profiles matching all pairs must contain at least eight members.

\begin{center}
\small
\begin{tabular}{@{}cll@{}}
\toprule
Term & Required identity at the target & Indices\\
\midrule
$+s(A)$ & $h(A+y)+h(A+z)=h(A)+h(A+y+z)$ & $y,z\notin A,\ y\ne z$\\[3pt]
$-s(A)$ & $h(A)+h(A-x+z)=h(A-x)+h(A+z)$ & $x\in A,\ z\notin A$\\
\bottomrule
\end{tabular}
\end{center}
\vspace{1pt}
\labcap{Table 2.}{The two equalities used to control a large term. No identity is required for a small term.}

**Proof.** Some signed term increases from $h$ to $s$ by more than its allowance, since otherwise $\cut(s)\le\cut(h)+E<0$. Every match must cross its set $A$. If the endpoints stayed together, the discrepancy at $A$ would be at most $\eps$. A small $A$ already proves the assertion.

For a large $A$, suppose two matches $xy,wz$ have $x,w\in A$ and distinct $y,z\notin A$. We allow $x=w$. We will bound the increase using submodularity,
$s(U\cap V)+s(U\cup V)\le s(U)+s(V)$.

* **Positive term.** The cuts $A+y,A+z,A+y+z$ each keep at least one matched pair together. Take $U=A+y$, $V=A+z$. The three known cuts and Table 2 give
  $$
  s(A)\le s(A+y)+s(A+z)-s(A+y+z)\le h(A)+3\eps.
  $$

* **Negative term.** Both $A-x$ and $A-x+z$ leave $x,y$ outside, while $A+z$ includes $w,z$. Take $U=A$, $V=A-x+z$. This gives the other required direction,
  $$
  s(A)\ge s(A-x)+s(A+z)-s(A-x+z)\ge h(A)-3\eps.
  $$

Each case contradicts the choice of the term. Thus all matches share a single outside endpoint, whose singleton suffices. With no matches take the empty set.

Choose one separating set per profile. For $k$ profiles the sixteen binary membership words of length $k$ must be distinct. At most one has weight zero and at most $k$ have weight one. Diao's count [D, §6] now applies to these sets. Each of the $k$ sets adds at most three ones, so
$$
30-k=2(16-1)-k\ \le\ \sum_{i\in J}\operatorname{wt}(i)\ \le\ 3k,
\qquad k\ge8.\quad\square
$$

For $k=7$, even the sixteen lightest distinct words take $7+8\cdot2=23$ ones, and seven sets can supply at most $21$. The proof does not require a state to disagree on just one cut and its complement. It restricts which mergers the same state can cover.

\newpage

\pagehead{02}{The inequality for all stabilizer states}

All logarithms are base two. Use the following order on $J$ and write $B$ for the set of eight $x,y$ labels.
$$
x_1,x_2,x_3,x_4,\ y_1,y_2,y_3,y_4,\ a,\ q_{12},q_{34},q_{13},q_{24},q_{23},\ c,d .
$$
Juxtaposition means union. For any set function $s$ define
$$
H_s(U\mid V)=s(UV)-s(V),\qquad
I_s(P;Q\mid V)=s(PV)+s(QV)-s(V)-s(PQV).
$$
Use seven rows, with one row for each of the five listed $q$ labels and two further rows.
$$
\begin{array}{c|c|c}
V & P_V & Q_V\\ \hline
q_{ij}\ \ (ij=12,34,13,24,23) & x_i y_j & y_i x_j\\
c & q_{12}q_{34}&q_{13}q_{24}\\
d & c q_{23}& x_4 y_1
\end{array}
$$
The directed inequality of Diao [D, §4.2, (1), Lemmas 4.2–4.3] uses
$$
\begin{aligned}
L(s)&=\sum_V I_s(P_V;Q_V\mid V)+\sum_{j=2}^4H_s(a\mid x_jy_j)
       +H_s(x_1\mid y_1a)-H_s(x_1\mid dy_4),\\
\cut(s)&=L(s)-3H_s(a\mid B).
\end{aligned}
$$

**Proposition 3.** Every pure complex Pauli stabilizer profile $s$ in Theorem 1 is submodular and satisfies $\cut(s)\ge0$.

**Proof.** This is Diao's inequality [D, Lemma 4.3]; we give a proof using sums of subgroups. Each local alphabet $A_i$ is a finite abelian group. Paulis translate its basis and multiply by a character, up to scalar phase. The stabilizing subgroup has a one-dimensional common fixed space. It contains no nonidentity scalar and maps injectively into $G=\prod_i(A_i\times\widehat A_i)$ with label image $P$. Let $E_S$ be the coordinate subgroup supported inside $S$, $P_S=P\cap E_S$ and $b_i=\log|A_i|$.

The stabilizer average is a rank-one projector. A nonidentity label has trace zero, by a fixed-point-free translation or a character sum. The trace of the average gives $|P|=\prod_i|A_i|$. A partial trace over $S^c$ keeps precisely $P_S$, leaving a multiple of the local subgroup average. Its rank is $\prod_{i\in S}|A_i|/|P_S|$, the flattening rank. Hence
$$
s(S)=\sum_{i\in S}b_i-\log |P_S|.
$$
Since $P_U\cap P_V=P_{U\cap V}$ and $P_U+P_V\subseteq P_{U\cup V}$, the subgroup order formula gives submodularity.

\minor{A reduction to subgroup sums}

Set $K_i=P+E_{\{i\}}$. For nonempty $S$ the sum $K_S=\sum_{i\in S}K_i$ is $P+E_S$. Each local label group has size $|A_i|^2$, so
$$
g(S):=\log|K_S|=\log|P|+2\sum_{i\in S} b_i-\log|P_S|
     =s(S)+\log|P|+\sum_{i\in S}b_i .
$$
The terms of $\cut$ are nonempty. Their coefficients sum to zero in total and on sets containing any given label, since the correction cancels the three excess occurrences of $a$. Hence $\cut(s)=\cut(g)$. Lemma 3.1 below finishes Proposition 3. $\square$

**Lemma 3.1.** For any sixteen subgroups $K_i$ of one finite abelian group and $g(S)=\log|\sum_{i\in S}K_i|$, one has $\cut(g)\ge0$.

**Proof of Lemma 3.1.** We prove the Pálfy–Szabó containment dual to [K, Theorem 3, (11)] and [D, §4.2]. Write $X_i=K_{x_i}$, $Y_i=K_{y_i}$, $A=K_a$, $F=K_B$. For two subgroups put
$$
e(U,V)=\log|U|-\log|U\cap V|=\log|U+V|-\log|V|.
$$

\newpage

\pagehead{02}{A direct proof of the subgroup inequality}

This is the log size of the image of $U$ modulo $V$. It satisfies the triangle inequality by passing through $U\cap V\cap W$ and injecting $(U\cap V)/(U\cap V\cap W)$ into $V/(V\cap W)$. Intersecting both arguments with a fixed subgroup can only decrease $e$, by injection. Adding a fixed subgroup has the same property by quotienting. In particular $e(U,V\cap W)\le e(U,V)+e(U,W)$ by the triangle inequality through $U\cap V$.

For each row write $P'=K_{P_V}$, $Q'=K_{Q_V}$, $V'=K_V$. The order formula gives
$$
 I_g(P_V;Q_V\mid V)=\log\frac{|(P'+V')\cap(Q'+V')|}{|V'|}
 \ \ge\ e(P'\cap Q',V'),\qquad H_g(U\mid V)=e(K_U,K_V).
$$

\minor{The seven rows}

Define
$$
\begin{aligned}
R_{ij}&=(X_i+Y_j)\cap(X_j+Y_i), & J_0&=\bigcap_{j=2}^4(X_j+Y_j),\\
C^0&=(R_{12}+R_{34})\cap(R_{13}+R_{24}),&
D^0&=(C^0+R_{23})\cap(X_4+Y_1).
\end{aligned}
$$
Replacing the five $R_{ij}$ by the corresponding $K_{q_{ij}}$, then the resulting intersections by $K_c$ and $K_d$, costs at most one row term per replacement. Each occurs once. The triangle and contraction inequalities therefore give $e(D^0,K_d)\le\sum_V I_g(P_V;Q_V\mid V)$.

We claim $X_1\cap(Y_1+J_0)\subseteq D^0+Y_4$. Take $u_1$ in the left side. Choose $t\in J_0$ with $t-u_1\in Y_1$. Then $t=u_i+v_i$ for all four indices with $u_i\in X_i,v_i\in Y_i$. Set
$$
w_{ij}=u_i-v_j=u_j-v_i\in R_{ij}.
$$
The equality $w_{12}+w_{34}=w_{13}+w_{24}=w_{14}+w_{23}$ puts $w_{14}$ in $C^0+R_{23}$. It is also in $X_4+Y_1$, so $u_1=w_{14}+v_4\in D^0+Y_4$.

Consequently, by the triangle inequality and the containment,
$$
\begin{aligned}
e(X_1,K_d+Y_4)&\le e(D^0,K_d)+e(X_1,Y_1+J_0)\\
&\le e(D^0,K_d)+e(X_1,Y_1+A)+\sum_{j=2}^4 e(A,X_j+Y_j).
\end{aligned}
$$
The second line uses $e(Y_1+A,Y_1+J_0)\le e(A,J_0)$. This proves $L(g)\ge0$ for any $A$.

\minor{Balancing by one intersection}

Apply the last inequality with $A'=A\cap F$. For $T\subseteq F$ one has $e(A',T)=e(A,T)-e(A,F)$. Also $X_1\cap(Y_1+A')=X_1\cap(Y_1+A)$ since $X_1,Y_1\subseteq F$. Thus the three terms with $T=X_j+Y_j$ each lose $e(A,F)=H_g(a\mid B)$ while the $X_1$ term is unchanged. The resulting inequality is $\cut(g)\ge0$. $\square$

**Corollary 3.2.** Let $h$ have $\cut(h)=-1$ and the identities of Table 2 for the large terms. For $0\le\eps<1/70$, covering all pairs takes at least eight profiles if each has the form
$$
s(S)=\log\Big|P+\sum_{i\in S}E_i\Big|-\log|P|-\sum_{i\in S}b_i
$$
for arbitrary subgroups $P,E_i$ of a finite abelian group and real numbers $b_i$. These data may differ between members.

**Proof.** Log order of the indicated sum is submodular. The subgroups for two sets sum to the subgroup for the union and intersect in a group containing the subgroup for the intersection. The order formula gives the claim. The modular correction cancels in $\cut$, so Lemma 3.1 applied to $K_i=P+E_i$ gives validity. Use Lemma 2 with $E=70\eps$. $\square$

\newpage

\pagehead{03}{Reconstructing the target tensor}

We give all inputs for the finite argument. The data and projection formula come from [D, §5, Table 1 and Lemma 5.1]. For $V=\F^6$ and $Z=\F^5$, an integer records a binary vector with coordinate one in the low bit. On $G=V\times Z$ set
$$
(u,z)(v,w)=(u+v,z+w+\beta(u,v)),\qquad
\beta(u,v)=u_4v_4\,\mathbf b+\sum_{i<j}u_jv_i c_{ij}.
$$
The mask of $\mathbf b$ is $2$. In lexicographic order the fifteen $c_{ij}$ are
$$
8,\ 18,\ 18,\ 0,\ 7,\ 30,\ 22,\ 8,\ 6,\ 18,\ 12,\ 5,\ 4,\ 2,\ 1.
$$
Bilinearity gives associativity and $(u,z)^{-1}=(u,z+\beta(u,u))$. In Table 3 let each listed basis span $U_i\le V$. Put
$$
N_i=\{(u,z):u\in U_i,\quad\lambda_i\cdot z=\rho_i(u)\},\qquad
\rho_i(u)=\ind_{\{i=x_1,\ u\in\{42,58\}\}}.
$$

\begin{center}
\renewcommand{\arraystretch}{1.11}
\begin{tabular}{@{}lrrr@{\hspace{10mm}}lrrr@{}}
\toprule
$i$ & $\lambda_i$ & Basis & Rows & $i$ & $\lambda_i$ & Basis & Rows\\
\midrule
$x_1$ & 2 & 36,16,14 & 8,0,12 & $a$ & 4 & 19,13 & 12,0\\
$x_2$ & 22 & 48,18,1 & 0,12,0 & $q_{12}$ & 16 & 48,16 & 0,0\\
$x_3$ & 1 & 8,7,2 & 0,0,0 & $q_{34}$ & 8 & 40,8 & 0,0\\
$x_4$ & 13 & 40,4 & 16,0 & $q_{13}$ & 7 & 36,2 & 24,0\\
$y_1$ & 6 & 48,28,2 & 0,0,0 & $q_{24}$ & 31 & 34,4 & 24,0\\
$y_2$ & 18 & 16,4,3 & 0,0,0 & $q_{23}$ & 19 & 7,1 & 0,0\\
$y_3$ & 5 & 40,12,1 & 16,0,0 & $c$ & 24 & 32,6 & 0,0\\
$y_4$ & 9 & 34,8 & 20,0 & $d$ & 11 & 44,6 & 16,0\\
\bottomrule
\end{tabular}
\end{center}
\vspace{1pt}
\labcap{Table 3.}{Diao's kernel data [D, Table 1] with the check rows of [S, §17.1]. Each row mask acts on the six bits of an arbitrary vector. Addition of masks means bitwise exclusive or.}

For a basis vector $u$ the corresponding check row $r$ gives
$\lambda_i\cdot\beta(u,v)=\lambda_i\cdot\beta(v,u)=r\cdot v$
on the six coordinate vectors $v$, hence on $V$. This proves invariance under conjugation. Pairing the rows with their own bases gives zero except on the two ordered pairs of the outer basis vectors of $x_1$. There $\rho_{x_1}$ is the product of the two outer basis coordinates, so its polarization gives exactly those entries. Thus each $N_i$ is closed under products and is a normal subgroup.

\minor{From kernels to cuts}

Let $C_*$ denote the simultaneous quotient image in $\prod_i G/N_i$ and use its indicator tensor. Set $T_v=\{i:v\in U_i\}$ for $v\ne0$. Expanding the spans gives $T_{42}=\{x_1,y_4,d\}$ and $T_{58}=\{x_1\}$. Write $\mu(S)=\dim\bigcap_{i\in S}U_i$ with $\mu(\varnothing)=6$ and $r(S)=\dim\langle\lambda_i:i\in S\rangle$. Then
$$
f(S)=\log|\pi_S C_*|=6-\mu(S)+r(S)+\ind_{\{S=T_{42}\}},\qquad
h(S)=f(S)+f(S^c)-11.
$$
Indeed each common $u$ admits $2^{5-r(S)}$ central solutions when consistent. At $42$ the masks $2,9,11$ sum to zero and each pair is independent. The sole inconsistent case is $u=42$, $S=T_{42}$, where the common space is $\{0,42\}$. This halves the kernel size. The joint kernel is trivial, giving $f(J)=11$.

For a subgroup in a product of two groups, rows sharing any column have identical supports by multiplying by an element supported on the row side. Each nonempty row support is a coset of the same column subgroup. The nonempty blocks are all-ones rectangles of rank one, and their number is the product of projection sizes divided by the code size. This proves the formula for $h$.

\newpage

\pagehead{04}{The large terms have the required equalities}

**Lemma 4.** For the target in Section 3, $\cut(h)=-1$. The expansion of $\cut$ has 31 small and 13 large terms with multiplicity, and every large term satisfies Table 2.

**Proof.** Substitution of the masks in Section 3 gives
$$
\begin{array}{c|rrrr}
\text{sets in each of the seven rows}&V&VP_V&VQ_V&VP_VQ_V\\ \hline
h&5&7&7&9
\end{array}
$$
The paired values on $(x_jy_j,x_jy_ja)$ for $j=2,3,4$ are $(7,7),(7,7),(8,8)$. They are $(7,7)$ on $(y_1a,x_1y_1a)$ and $(7,8)$ on $(dy_4,x_1dy_4)$. Finally $h(B)=h(Ba)=10$. Thus only the negative conditional contributes to $\cut(h)$. Seven four-term expansions give 21 small terms and seven negative five-sets. Five differences add ten small terms. The correction adds three copies each of $+h(B)$ and $-h(Ba)$.

\minor{A short check of the masks}

No nonzero vector belongs to four $U_i$. To check, expand each basis in Table 3. The nonzero vectors occurring more than once are exactly
$$
1,2,4,6,7,8,13,16,19,30,32,34,36,38,40,42,44,48.
$$
Each occurs three times, with distinct triples, and the three corresponding masks sum to zero. Hence $f(S)=6+r(S)$ for $|S|\ge4$. For the 31 nonzero $t\in\F^5$ count the ones in the list $(t\cdot\lambda_i)_{i\in S}$. With $R=J\mathbin{\backslash} B$, the frequency table is
$$
\begin{array}{c|rrrrrrrrrr}
\text{number of ones}&0&3&4&5&6&7&8&9&10&11\\ \hline
S=J&0&0&0&0&4&6&7&8&4&2\\
S=R&1&6&14&8&0&2&0&0&0&0
\end{array}
$$
On $R$ the unique nonzero vanishing mask is $3$, and it takes value one on every label in $B$.

\minor{Negative five-sets}

For $A=VP_VQ_V$ the five distinct nonzero masks span dimension three. Indeed each of the two child pairs sums to the mask of $V$, and five distinct nonzero masks cannot fit in dimension two. Any four of them still span three dimensions. A functional can be one on at most four vectors in a three-dimensional binary space. By the frequency table it is one at least six times on $J$ if nonzero. Thus after deleting $A$ and any one outside label, the remaining masks span all five dimensions. Consequently, for $x\in A,z\notin A$,
$$
h(A)=h(A-x)=9,\qquad h(A+z)=h(A-x+z).
$$

\minor{The two correction sets}

Deleting up to two labels of $R$ preserves its rank four since every positive weight there is at least three. The masks of $B$ span five dimensions, since they generate $1,2,4,8,16$. Hence $h(B)=h(B+y)=h(B+z)=h(B+y+z)=10$ for distinct $y,z\in R$. For $A=Ba$, $h(A)=h(A+z)=10$. If $x=a$, then $h(A-x)=h(A-x+z)=10$. If $x\in B$, the complement gains a mask outside the span of $R$, so both values are 11. In $B$ the four pairs of masks for $(x_i,y_i)$ differ by mask $4$. An intact pair and the mate of $x$ recover its mask, so $B-x$ still has rank five. This proves Table 2. $\square$

The nine large sets give $7\cdot5\cdot11+9\cdot7+\binom82=476$ indexed checks of 469 distinct equations. The seven cases at $B$ with outside labels $a,z$ repeat those at $Ba$ with $x=a$. There are no other repetitions. For a five-set the smallest corner has size four and belongs to just one such set, since no two of the seven share four labels. For $Ba$ deleting any $x$ other than $a$ gives a bottom corner different from $B$. With multiplicities, $\cut(h)+E=-1+70\eps<0$ for $\eps<1/70$.

\newpage

\pagehead{05}{The bound and the matching states}

\minor{A larger tolerance for stabilizer states}

Apply Lemma 2 with Lemma 4 and Proposition 3 for the exact lower bound. For a single-pair merger the target's unmerged singleton ranks are 16 or 32 by Table 3. Error below $\log_2(33/32)$ forces each to agree exactly, since every other positive integer differs by a factor of at least $33/32$. For any accessible bipartition, choose the side $S$ avoiding the pair. The flattening rank of the stabilizer state divides the product of its singleton ranks on $S$. The ratio of that product to the rank is $|P_S|/\prod_{i\in S}|P_{\{i\}}|$, an integer. Thus its log rank is integral. The target log rank is integral too, and the error is below one bit. Every pair covered to this tolerance is therefore covered exactly.

\minor{The matching construction}

For Diao's eight choices [D, §6] replace the group in Section 3 by $V\oplus Z$ under addition and $\rho_i(u)$ by $\ell_i\cdot u$ from Table 4. Omitted masks are zero. The simultaneous quotient image is a binary code $C_w$. Each local dimension is unchanged since each kernel has the same size.

\begin{center}
\renewcommand{\arraystretch}{1.14}
\begin{tabular}{@{}rlll@{}}
\toprule
$w$ & $T_w$ & Nonzero masks $\ell_i$ & Odd parity at\\
\midrule
1 & $x_2,y_3,q_{23}$ & $\ell_{x_1}=6,\ \ell_{y_3}=5$ & $42,1$\\
2 & $x_3,y_1,q_{13}$ & $\ell_{x_1}=2,\ \ell_{y_1}=2$ & $42,2$\\
6 & $q_{23},c,d$ & $\ell_d=2$ & $42,6$\\
16 & $x_1,y_2,q_{12}$ & $\ell_{x_1}=18$ & $42,16$\\
30 & $x_1,y_1,a$ & $\ell_{x_1}=2$ & $42,30$\\
32 & $q_{12},q_{34},c$ & $\ell_{x_1}=18,\ \ell_{q_{12}}=48$ & $42,32$\\
34 & $x_2,y_4,q_{24}$ & $\ell_{y_4}=2$ & $42,34$\\
38 & $q_{13},q_{24},c$ & $\ell_{x_1}=6,\ \ell_{q_{13}}=4$ & $42,38$\\
\bottomrule
\end{tabular}
\end{center}
\vspace{1pt}
\labcap{Table 4.}{Explicit linear forms obtained by Diao's path construction [D, §6]. The last column lists repeated nonzero vectors $v$ for which the sum of $\ell_i\cdot v$ over $i\in T_v$ is odd.}

For a nonzero common $v$, one or two central equations are independent. Three occur precisely at a repeated vector with the full triple selected. Their only relation is the sum of the three masks. Evaluating the displayed forms on the repeated vectors of Section 4 gives the last column. For example, $\ell_d=2$ on the repeated vectors $6,42,44$ of $U_d$ gives $1,1,0$. For each odd triple the common $U$-space is $\{0,v\}$, since repeated vectors have distinct triples. The same kernel count as for $C_*$ now gives
$$
\log|\pi_S C_w|=f(S)+\ind_{\{S=T_w\}},\qquad
s_w(S)=h(S)+\ind_{\{S=T_w\}}+\ind_{\{S=T_w^c\}}.
$$

The uniform unit vector on $C_w$ is a pure stabilizer state. Phases from the annihilator force support in the code, and translations by codewords force constant amplitudes there. These operators commute. The two exceptional cuts are inaccessible precisely when a pair merger splits the triple. The columns of Figure 1 are distinct, so every pair has such a row. This completes the proof of Theorem 1. $\square$

\minor{Conditional consequence for Euclidean prices}

**Corollary 5 (conditional on [D, Theorem A and Lemma 4.1]).** Fix $d\ge1$ and a compatible ordinary spectral system on the whole of $\mathbb R^d$ over $\mathbb C$. Assume the price formulas of [D, Theorem A and Lemma 4.1], listed in Section 7. Then exactly eight preselected pure Pauli stabilizer states are needed if for each strict coarsening one member must match the price of $C_*$ at every placement constant on its blocks.

**Proof.** For profile $s$ these inputs give price
$\frac{\sqrt{2\pi}}2\,\mathbb E_g\int_{\mathbb R}s(\{j:g\cdot p_j>u\})\,du$ at locations $p_j$ with $g$ standard Gaussian. Each threshold cut is a union of blocks. Conversely, put an accessible set at a unit vector and the rest at zero. By symmetry of $s$ the integral is $|g_1|s(S)$ after rotating coordinates. Since $\mathbb E|g_1|=\sqrt{2/\pi}$, this price recovers $s(S)$. Theorem 1 applies. $\square$

\newpage

\pagehead{06}{Verification}
\setlength{\parskip}{3pt plus 1pt minus 1pt}

**Computational result 6.** Counting kernel elements gives score $-1$, 476 checks of 469 equations, one exceptional pair of complementary cuts per code and coverage of all 120 pair mergers.

**Computational result 7.** Binary elimination with the exceptional correction from Section 3 reproduces all nine profiles on 65,536 subsets. The second calculation regenerates the eight sets of masks and checks accessibility in 26,236 ordered cases with distinct outside endpoints.

**Computational result 8.** In each flattening of the nine coset tensors, distinct nonzero rows have disjoint supports. Counting them reproduces all 589,824 log ranks.

\minor{Replay}

Use Python 3.9 or later, standard library only, in the unpacked folder. All four programs use exact integer arithmetic and refuse to run under `python3 -O`.

```text
shasum -a 256 -c SHA256SUMS
python3 -I -B verify/check.py        # about 0.3 s
python3 -I -B verify/stress.py       # about 3 s
python3 -I -B verify/rows.py         # about 4 s
python3 -I -B verify/paper_data.py   # under one second
```

Times are for one core of an Apple M5 Max with Python 3.15.3. The expected last lines are

```text
8 binary codes checked on all 65536 subsets each, 120 pair mergers covered
17 invalid inputs or unsafe runs rejected, including both -O tests
Direct row supports agree on all 589824 log ranks and 120 pair mergers
Paper tables and TikZ incidence data agree, 4 altered copies rejected
```

`check.py` tests the group law and the sixteen kernels on all 2,048 elements, counts kernel intersections by a sum over supersets, evaluates $\cut(h)$, checks every identity of Table 2 and compares the eight codes with the target on all subsets. `stress.py` is an independent transcription. It uses the dual equations of the quotient maps and binary row reduction, regenerates the forms of Table 4 along paths, checks $7\cdot5^2\cdot11\cdot10+9^2\cdot7\cdot6+8^2\cdot8\cdot7=26,236$ ordered merger cases, compares its profiles with those of `check.py`, and rejects 17 corrupted inputs or unsafe runs: a dropped or sign-flipped term of $\cut$, a broken group law, three corrupted target values, each of the eight codes removed, the forms of one code set to zero, and both `-O` runs. `rows.py` builds the 2,048 coset tuples of each of the nine codes, groups them by each side of a cut, checks that distinct nonzero rows have disjoint supports and counts them; it never uses the projection formula. `paper_data.py` reads Tables 3 and 4 and the source of Figure 1 and compares them with the inputs of the first two programs; it rejects four altered copies. The programs check the finite data. They do not check the proofs of Lemma 2, Proposition 3 or the integrality argument.

\minor{Lean}

In the `lean` directory run `lake update`, `lake exe cache get` and `bash replay.sh` (Lean 4.34.1, mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`, about 15 s against a cached mathlib build). Inside `MergerCover` the declarations `eight_le`, `GroupScore.balanced` and `Instance.lower_bound` prove the statements of Lemma 2, Lemma 3.1 and Corollary 3.2. `eight_le` and `lower_bound` take the target data as hypotheses: the value $\cut(h)=-1$ and the identities of Table 2. For each of the three, `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` (file `logs/axioms.log`). The sources contain no `sorry`, `admit`, `native_decide` or new axiom. The stabilizer reduction of Proposition 3, the concrete target values, the integrality argument, the construction and Corollary 5 are proved on paper only.

\pagehead{07}{Conditional inputs, scope and limits}

\minor{Inputs used only by Corollary 5}

Theorem 1, Lemmas 2–4, Proposition 3, Corollary 3.2 and Computational results 6–8 use no unrefereed result. Corollary 5 assumes two statements of [D], Hexagon 2612.01834v1 (14 December 2026), a preprint that is not peer reviewed; its record describes the text as primarily AI-generated and states that no part has been checked by a human.

* Theorem A of [D]. For every field, every $d\ge1$, every ordinary spectral system $H$ on the whole of $\mathbb R^d$ and every placement $x$, the price of the indicator tensor $T_C$ of a subgroup code $C$ is $\frac{\sqrt{2\pi}}{2}\,\mathbb E_{g\sim N(0,I_d)}\int_{\mathbb R}\log_2 r_C(\{j:g\cdot x_j>u\})\,du$, where $r_C$ is the flattening rank. Its proof uses two OpenAI preprints cited there.
* Lemma 4.1 of [D]. For a pure stabilizer state $\psi$ with label group $P$ and every placement, $2H(\psi;x)=H(T_P;x)$, and hence the price of $\psi$ is the same Gaussian transform of its cut profile $s_\psi$.

Corollary 5 uses them only to pass between prices and cut ranks. If either fails, Theorem 1 is unaffected.

\minor{Scope and limits}

Below $1/70$ bit the proof needs only submodularity and $\cut(s)\ge0$ from the competing profiles. Both hold on the closed convex cone of stabilizer cut profiles. For $t\ge1$ integral, take $C_*^{\otimes t}$ grouped by original label. Its profile is $t h$ by multiplicativity of ranks. Divide each competing profile by $t$ to obtain the lower bound for errors below $t/70$ bits. Tensor powers of the eight states give exact covers. We make no assertion about the largest possible tolerance, equivalence under local unitaries, mixed states or postselection. The result concerns one tensor; we have not applied the separating-set argument to any other target.

The proofs of Lemma 2, Proposition 3, Lemma 3.1, Corollary 3.2, Lemma 4, the integrality step and Theorem 1 are written out in full here. Lemma 2, Lemma 3.1 and Corollary 3.2 are also checked in Lean. The rest has been read by AI reviewers and not by a human referee. The kernel data of Table 3 are transcribed from [D, Table 1] and [S, §17.1]; `paper_data.py` compares the tables in this paper with the program inputs, and `check.py` proves that the transcribed subgroups are normal.

\minor{AI disclosure}

Text and code were produced with substantial help from AI systems; the author directed the work. OpenAI Codex developed the argument, the text and the programs. An AI review of an earlier draft suggested the integrality argument for the larger tolerance.

\minor{References}

[D] Zibo Diao, [Gaussian Cuts for Finite Group Codes and a Sixteen-Party Separation](https://hexagonmath.org/2612.01834v1), Hexagon 2612.01834v1, 14 December 2026 (listed there under the name ZiBo Diao). Preprint, not peer reviewed. See [§6 and the question on printed page 10](https://hexagonmath.org/pdf/2612.01834v1#page=11).

[S] Zibo Diao, [supplementary proofs (in Chinese), §§17–18, 23.1 and 25.3](https://github.com/diaozb/tcs-theory-forge/blob/d6b81c6c38f45d92d6b4d6e61da9421fc66f6bf8/gaussian-cuts/proof.md), repository diaozb/tcs-theory-forge, revision d6b81c6, 13 December 2026.

[K] Shahram Khazaei, [Separating Abelian and Homomorphic Entropy Cones](https://arxiv.org/abs/2608.09543v1), arXiv:2608.09543v1, 2026. See [Theorem 3 and equation (11)](https://arxiv.org/pdf/2608.09543v1#page=3).

[Su] Jiankun Su, [Beyond Bipartite Cuts: The Geometry of Multipartite Entanglement Costs](https://hexagonmath.org/2612.05474v1), Hexagon 2612.05474v1, 21 December 2026. Preprint, not peer reviewed.

[SC] Xidan Song and Ruifeng Cao, [Arithmetic of qudit dimensions governs erasure correction on the Fano plane and stabilizer-state entanglement](https://arxiv.org/abs/2610.18905v2), arXiv:2610.18905v2, 2026.
