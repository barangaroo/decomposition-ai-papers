---
title: "A divisibility criterion for simultaneous unrounded flattening ranks under two approximation errors"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · DOI 10.5281/zenodo.25570129 · Preprint, not peer reviewed"
fontsize: 11pt
papersize: a4
geometry: [left=26mm,right=26mm,top=23mm,bottom=24mm,headheight=14pt]
colorlinks: true
linkcolor: water
urlcolor: water
header-includes:
  - |
    \usepackage{amsmath,amssymb,booktabs,array,xurl,tikz,fancyhdr}
    \definecolor{water}{HTML}{006966}
    \definecolor{ink}{HTML}{1A3450}
    \pagestyle{fancy}
    \fancyhf{}
    \fancyhead[L]{\footnotesize\color{ink}decomposition.ai}
    \fancyhead[R]{\footnotesize\color{water}Simultaneous ranks of tensor cuts}
    \fancyfoot[L]{\footnotesize\color{ink}Preprint, not peer reviewed}
    \fancyfoot[R]{\small\thepage}
    \setlength{\parskip}{5pt plus 1pt minus 1pt}
    \setlength{\emergencystretch}{2em}
    \renewcommand{\arraystretch}{1.18}
    \newcommand{\rk}{\operatorname{rank}}
    \newcommand{\Z}{\mathbb Z}
    \newcommand{\Q}{\mathbb Q}
    \newcommand{\F}{\mathcal F}
    \newcommand{\EE}{\mathcal E}
    \newcommand{\one}{\mathbf 1}
    \newcommand{\pt}[1]{^{\Gamma_{#1}}}
    \newcommand{\window}{(\ell^{2d}-1)^{-1/2}}
    \raggedbottom
---

# Abstract

A tensor of copied indices can be approximated with two errors, one small in Frobenius norm and the other divisible by a large power of a prime $\ell$, extending the dyadic model of OpenAI [1]. We determine when one approximation attains the unrounded rank fraction $q/(b+q)$ on every cut in a prescribed family. In the error interval of Theorem 1, this happens exactly when the reduced denominator divides the product of the sizes of the labels that every requested cut splits in the same way. Earlier work proved necessity and sufficiency for specific denominator families in the dyadic case [2--4]; here sufficiency holds for **every denominator** and every integer base. The rank lower bound holds on the requested cuts, and we give an exact example where it fails on another cut. We construct two consecutive ranks together, controlling all partial transposes and the weighted sum of squared coefficients; the one-digit frame is a signed form, from [4], of the burst-erasure frame of Hollmann and Tolhuizen [8]. We also count the saturated cuts, give an NP-complete graph decision problem, and, for bases with several primes, give a finite-precision criterion when no label has a common split. For bipartite graphs of pair labels we obtain an ordinary tensor rank formula, including the limiting ratio $(1-\epsilon^2)/(1+\lambda)$ at fixed relative error $0<\epsilon<1$, growing alphabet product and modulus exponent $q$, and $b/q\to\lambda<\infty$. The proofs are on paper; Lean checks one rank identity, and exact Python programs check finite instances. Not peer reviewed.

# 1. Why a single approximation matters

Let parties 1 and 2 share a symbol with 7 possible values. Parties 3 and 4 share another such symbol. The target is one when both pairs agree and zero otherwise. Each cut in Figure 1 gives an identity matrix of order 49. We want a *single* array that lowers both ranks to 17. When parties 3 and 4 trade sides, the second row digit trades places with the second column digit. A matrix of small rank can acquire full rank under this operation.

\begin{figure}[h!]
\centering
% Exact drawing for two labels of size 7. Edges join the two copies.
\begin{tikzpicture}[x=1cm,y=1cm,every node/.style={font=\small},
party/.style={circle,draw=ink,fill=white,inner sep=1pt,minimum size=6.5mm},
edge/.style={line width=1.3pt,draw=ink},split/.style={dashed,draw=water,line width=0.8pt}]
\foreach \shift/\first/\second/\which/\result in {0/3/4/13\mid24/H,6.25/4/3/14\mid23/H^{\Gamma_{\{2\}}}} {
  \begin{scope}[xshift=\shift cm]
  \fill[water!10,rounded corners=3pt] (-2.05,-0.92) rectangle (-0.10,0.92);
  \fill[ink!9,rounded corners=3pt] (0.10,-0.92) rectangle (2.05,0.92);
  \draw[split] (0,-0.92)--(0,0.92);
  \draw[edge] (-1.35,0.44)--(1.35,0.44);
  \draw[edge,double=white,double distance=1.6pt,line width=1pt] (-1.35,-0.44)--(1.35,-0.44);
  \node[party] at (-1.35,0.44) {1};
  \node[party] at (1.35,0.44) {2};
  \node[party] at (-1.35,-0.44) {\first};
  \node[party] at (1.35,-0.44) {\second};
  \node at (0,1.22) {$\which$};
  \node at (0,-1.28) {$\operatorname{rank}(\result)=17$};
  \end{scope}
}
\end{tikzpicture}
\caption{The two exact cuts in the opening example. Single and double lines represent different 7-symbol labels. The matrix $H$ of Section 4 keeps rank 17 when the second digit is exchanged.}
\end{figure}

Take dyadic denominator exponent $b=224$ and modulus exponent $q=119$. Here $q/(b+q)=17/49$. Each label contributes only a factor 7, yet together they supply the required 49. At relative error tolerance $1/98$, Theorem 1 gives the two ranks in Figure 1. The third balanced cut puts each pair on one side and has target rank one.


## 1.1 Prior results and the point of departure

OpenAI [1, Section 2] bounds the rank of each flattening under a norm error and a divisible error. Pullagurla [2] determined the exact one-cut minimum in a small-error interval and proved a necessary condition for several cuts to attain equality. The difficulty is to construct a matrix for the common labels when the denominator factors across several of them. Table 1 summarizes the dyadic results. In that table $p$ is the reduced denominator, $R$ the common product and $M$ a matrix coefficient bound that can exceed one.

\begin{table}[h!]
\centering\small
\begin{tabular}{@{}p{.21\linewidth}p{.35\linewidth}p{.37\linewidth}@{}}
\toprule
Source & Setting & Conclusion\\
\midrule
{[1]}, Section 2 & One cut, relative error below one & A rank lower bound with both errors.\\
{[2]}, Theorems 4--5 & Original interval (2), $\ell=2$ & $p\mid R$ necessary. Sufficient for primes, powers of two, $p\le 13$ and further cases.\\
{[3]}, Theorems 2a--b & $p=2^e r$ with $r$ prime, or specified products involving $3$ & Sufficiency in (2) for $2^e r$. Some other cases use $M$ times the lower endpoint.\\
{[4]}, Theorems 1--5 and Section 5 & One final digit or a cyclotomic factorization, with finite checks & A signed construction for one digit. Theorem 2: $p\mid R$ is necessary and sufficient in (2) for $p=2^es$ with $s$ prime. Several families, with $49$ the first denominator left unchecked in that account.\\
Theorem 1 here & Every $p$ in (2), every prime base & $p\mid R$ is necessary and sufficient. The construction needs only the lower endpoint.\\
\bottomrule
\end{tabular}
\caption{Simultaneous equality for products of shared indices. The lower endpoint in the last row has no coefficient multiplier.}
\end{table}

For several primes, [3, Theorem 3b] uses the Chinese remainder theorem to lift local matrix factorizations. Section 6 uses the same principle on products of site vectors, with different choices of active symbols at different primes. This explains how a binary label can saturate all cuts at base $20$ even though no label has a common split.

For ordinary tensor rank, [3, Theorem 1b] studies a single label shared by several parties and a triangle of three binary pair labels. Theorem 12 below treats arbitrary bipartite graphs and a class of hypergraphs. It extends the one-cut limit of [2, Theorem 2] by writing the factors separately at every site.

The unsigned frame is the burst-erasure construction of Hollmann and Tolhuizen [8]. See also the cyclic index codes of Vaddi and Rajan [5]. We use the signed form in [4] and couple consecutive ranks to preserve optimality under **every subset** of digit exchanges. This uses the error model of [1] without its self-application argument.

Nilsson [9, Lemma 8] gives the Smith-form test for matrix lifts and [10, Theorem 2] bounds scores across several cuts. The preprint [11] sharpens the one-cut lower bound in [1]. Gao [12] studies how closely a single matrix can be approximated under a rank constraint, a denominator and divisible corrections. None of these treats exact equality for a single approximation shared by several requested cuts, which is our question.

We searched arXiv, Zenodo, GitHub and the web on 16 December 2026 and again on 23 December 2026, for the model in words as well as for the titles of [1]--[4]. OpenAlex and GitHub rate limits restricted the citation searches; the archive lists the queries, channels and failures. We found no earlier proof of sufficiency of $p\mid R$ for every denominator. This is not a claim of priority.


# 2. Results

There are $h\ge 2$ parties and finitely many labels. Label $e$ has an alphabet of size $s_e\ge 2$ and a nonempty support $S_e$ of parties. Each party in $S_e$ has its own slot for $e$. Distinct labels use separate slots. The tensor $Y$ is one when all copies of each label agree and zero elsewhere. A cut $A$ is an unordered bipartition into nonempty sides. It gives a matrix $Y_A$ by grouping the indices on each side. Write
$$
N=\|Y\|_F^2=\prod_e s_e,\qquad n_A=\rk Y_A=\prod_{e\text{ split by }A}s_e.
$$
Indeed, deleting inconsistent rows and columns gives an all-ones matrix tensored with $I_{n_A}$. Unless specified, ranks are over $\Q$.

Fix a prime $\ell$ and positive integers $b,q$. Put $d=\gcd(b,q)$ and write $\rho=q/(b+q)=a/p$ in lowest terms. Thus $b=d(p-a)$ and $q=da$. A feasible approximation satisfies
$$
Y=Z+G+E,\quad \ell^b Z\ \text{integral},\quad G\in\ell^q\Z\ \text{entrywise},
\quad \|E\|_F\le\epsilon\sqrt N. \tag{1}
$$
A cut is **saturated** if $\rk Z_A=\rho n_A$ exactly. Let $\F$ be any nonempty set of cuts, $L=\max_{A\in\F}n_A$. A label is common if every cut in $\F$ splits its support into the same two nonempty sets, allowing reversal. Define $R=\prod_{e\text{ common}}s_e$, with empty product one.

**Theorem 1 (simultaneous equality).** If
$$
\window\le\epsilon\le\frac1{2\sqrt{NL}}, \tag{2}
$$
one feasible $Z$ saturates every cut in $\F$ if and only if $p\mid R$. The necessary direction uses only the upper bound in (2). The construction uses only the lower bound and works for every integer base $\ell\ge2$.

Here and below (2) is an assumption, and may define an empty interval. Under its upper bound, for each $A\in\F$ we have $\rk Z_A\ge\lceil\rho n_A\rceil$ by Section 4. When $p\nmid n_A$, equality at that rounded integer is a different question.

**The lower bound holds only on requested cuts.** The proof of $\rk Z_A\ge\lceil\rho n_A\rceil$ uses $n_A\le L$ in (8), and the bound can fail for a cut outside $\F$. Let one label with $251$ symbols be shared by parties 1 and 2, let party 3 carry no label, and take $\F=\{12\mid3\}$, $\ell=877$, $b=1$, $q=251$ and $\epsilon=1/(2\sqrt{251})$. Then $N=251$, $L=1$ and (2) holds. On the unrequested cut $13\mid2$ the target is $I_{251}$ and $\lceil\rho n\rceil=251$, since $\rho n=251^2/252=250+\tfrac{1}{252}$. The program `verify/outside.py` constructs integer matrices $B$ and $B'$ of order $251$ with $\det B=877^{252}$, $\|B-877I\|_F^2=183886<877^2/4$, $B'\equiv B$ modulo $877^{252}$, $\det B'=0$, and a nonzero minor of order $250$ in $B'$. Then $Z=B'/877$, $G=(B-B')/877$ and $E=I-B/877$ form a feasible approximation (1) of $Y$, and its flattening on $13\mid2$ has rank $250$.

For a list of radices $s_1,\ldots,s_k\ge2$ let $P=\prod s_i$. Order words lexicographically, numbering them $0,\ldots,P-1$. For a matrix $B$ on the words let $B\pt{J}$ exchange the row and column digits for each $j\in J$. Set
$$
\EE_z(B)=\sum_{i<j}|B_{ij}|^2z^{j-i}.
$$

**Theorem 2 (integer matrices for every digit exchange).** For $1\le t\le P$ there is an integer matrix $B$ with diagonal one and $B_{ij}=0$ if $(j-i)\bmod P>P-t$, such that every $B\pt{J}$ has rank $t$ over every field. If the radices are primes in nondecreasing order, the same construction gives $\EE_z(B)\le Pz/(1-z)$ for all $0<z\le1/4$.


## 2.1 What is optimal about the matrices?

Complement each digit in $J$ on *both* indices of $B\pt{J}$, sending digit $x$ to $s_j-1-x$. A swapped and complemented digit contributes its original difference to column minus row. Thus the relabelled matrix again has diagonal one and cyclic width $P-t$. This argument applies to **every** matrix with the prescribed zeros. The leading $t$ by $t$ block in the relabelled order is unit upper triangular. Hence each exchange has rank at least $t$ over each field. Theorem 2 simultaneously achieves all these lower bounds.

There is also an integral factorization. After relabelling write the top left block as $U$. The first $t$ columns times $U^{-1}$ times the first $t$ rows recover the entire matrix by equality of rational rank. All factors are integral. Consequently over any nonzero commutative ring with identity the least inner dimension of a two-matrix factorization is $t$. Reduction modulo a maximal ideal gives the lower bound. For one-sided neighboring index coding [5], broadcast the $t$ entries obtained by applying the first $t$ rows to the message vector. A receiver reconstructs its row value by the factorization, then subtracts contributions from the next $P-t$ symbols around the cycle to recover its own symbol. The broadcast map can depend on the exchange.

# 3. Constructing two consecutive ranks

Table 2 gives the proof structure. The important choice is to retain **two** prefix matrices whose ranks differ by one. They need not have common row spaces or column spaces.

\begin{table}[h!]
\centering\small
\begin{tabular}{@{}p{.26\linewidth}p{.64\linewidth}@{}}
\toprule
Step & Role in the proof\\
\midrule
Lemmas 3 and 4 & Split the final digit into complementary ranks over every field.\\
Sections 3.2 and 3.3 & Combine adjacent prefix ranks and control the cyclic width and weighted error. This proves Theorem 2.\\
Section 4 & Insert the matrix on common digits and prove the converse by integral minors. This proves Theorem 1.\\
Section 5 & Count the cuts and give a graph decision problem.\\
Section 6 & Apply Section 4 prime by prime, then lift local products.\\
Section 7 & Use (4) with and without signs to study prefix ranks.\\
Section 8 & Separate all digit factors and tile the alphabets to obtain the ordinary rank formula.\\
\bottomrule
\end{tabular}
\caption{Dependencies of the results. The converse in Section 4 is independent of the matrix construction.}
\end{table}

**Lemma 3 (complementary ranks).** Over any field, let $A,B$ be square matrices of the same size. Let $M,W$ have order $s$, with $M+W$ invertible and $\rk M+\rk W=s$. Then
$$
\rk(A\otimes M+B\otimes W)=(\rk A)(\rk M)+(\rk B)(\rk W). \tag{3}
$$

*Proof.* Factor $M=UV$ and $W=XY$ through spaces of dimensions $\rk M$ and $\rk W$. The square matrices $[U\ X]$ and $[V^\top\ Y^\top]^\top$ are invertible because their product is $M+W$. Their inverses on the last factor turn $M,W$ into the two complementary coordinate projections. This gives $\rk M$ copies of $A$ and $\rk W$ copies of $B$ after permuting rows and columns. $\square$


## 3.1 One digit and the first upper diagonal

**Lemma 4 (one digit).** For $0<r<s$ there exists a matrix $M_r$ of order $s$ with entries $0,\pm1$, diagonal one, cyclic width at most $s-r$ and rank $r$ over every field. Write $M_r=U_r+L_r$ for its upper triangular part, including the diagonal, and its strictly lower part. Then $\rk L_r=s-r$ over every field. We can also arrange that the ordinary first upper diagonal has entries in $\{0,1\}$, with $(M_r)_{0,1}=1$ whenever $\gcd(s,r)=1$. Also $M_1$ is the all-ones matrix.

*Proof.* We recall the frame in [4, Theorem 1] and establish the additional first-diagonal condition. Form an $r$ by $s$ matrix $F(s,r)$ starting with an identity block. At $s=r$ take $I_r$. For $s\ge 2r$ prepend $I_r$ to $F(s-r,r)$. For $r<s<2r$ put $k=s-r$, write $F(s,k)=[I_k\ D]$ and take $[I_r\ {-D^\top}]$. The recursion decreases $s$ or, at fixed $s$, decreases $r$. Taking entrywise absolute values gives the frame of [8, Definition 2.5 and Theorem 2.6].

Every square minor belongs to $\{0,\pm1\}$ and every cyclic window of $r$ consecutive columns has determinant $\pm1$. In the padding step, expansion in identity columns gives the minor assertion. Windows starting in the added block are permutations of the standard basis. Old windows crossing the end meet a copy of the same identity. In the dual step, first take $[-D^\top\ I_r]$ and then rotate columns. Its maximal minors are, up to sign, the complementary maximal minors of $[I_k\ D]$, by expansion in the identity columns on both sides. Complements of cyclic intervals are cyclic intervals. Smaller minors reduce to minors of $D$ in the same way.

Let $u_i$ denote the columns cyclically. Row $i$ of the desired matrix evaluates the linear form taking value one at $u_i$ and zero at $u_{i-1},\ldots,u_{i-r+1}$ on all columns. Cramer's rule gives entries in $\{0,\pm1\}$. These zeros give the width. The submatrix on the first $r$ rows and columns forms a unit upper triangular block and the rows lie in the frame row space. This proves the rank assertion over every field. The first $r$ rows of $L_r$ vanish. Since $U_r=M_r-L_r$ is invertible, $\rk L_r=s-r$.

Suppose $\gcd(s,r)=1$. Some cyclic list of $r+1$ consecutive columns still contains a basis when the penultimate column is deleted. The same holds for deleting the second column, possibly in a different list. To prove both statements together, start at $r=1$. For $r>1$ in the padding step $s>2r$, and each old cyclic list of length $r+1$ occurs in the enlarged frame. In the dual step the complement of such a deleted list is a list of length $k+1$ with the other deletion. For instance the complement of $\{0,\ldots,r\}\mathbin{\backslash}\{r-1\}$ is $\{r-1,\ldots,s-1\}\mathbin{\backslash}\{r\}$. Coprimality is preserved in both steps.

By Cramer's rule the penultimate deletion gives a nonzero cyclic entry $(i,i+1)$. Rotate both indices to move one such entry to $(0,1)$. Finally conjugate by diagonal signs chosen successively to make the nonwrapping first upper diagonal nonnegative. For $r=1$ the frame already consists of ones. $\square$


## 3.2 The recursion, the rank and the width

For each $0\le t<P$ we construct a pair $C_t,C_{t+1}$ of the stated ranks, allowing the zero matrix at rank zero. Matrices in different calls need not coincide. With no digits the pair is $[0],[1]$. Append a digit of size $s$ to a prefix of size $Q$, so $P=Qs$. Write $t=ms+r$ with $0\le r<s$. Recursively obtain prefix matrices $B,A$ of ranks $m,m+1$ and put $\Delta=A-B$. For $k\in\{r,r+1\}$ use
$$
\begin{aligned}
T_0&=B\otimes I_s,\qquad T_s=A\otimes I_s,\\
T_k&=A\otimes U_k+\Delta\otimes L_k
     =A\otimes M_k+B\otimes(-L_k)\quad(0<k<s). 
\end{aligned}\tag{4}
$$
Set $C_{ms+k}=T_k$ with one possible sign adjustment. When $0<r<s-1$ and $(M_k)_{s-1,0}=-1$, conjugate $T_k$ by the diagonal whose entry on word $us+x$ is $(-1)^u$. No adjustment is made for an endpoint pair.

**Rank.** For interior $k$, Lemma 4 makes $M_k,-L_k$ complementary in the sense of Lemma 3. Exchanging prefix digits applies the same partial transpose to $A$ and $B$. Exchanging the last digit transposes both local factors. The hypotheses of Lemma 3 therefore still hold, giving
$$
(m+1)k+m(s-k)=ms+k.
$$
The sign adjustment multiplies an entry by $(-1)^{u+v}$, unchanged by any digit exchanges since they preserve $u+v$. Thus the adjustment still acts by conjugation. For $k=0,s$ the ranks follow directly. Every positive-rank output has diagonal one.

**Width.** Consider row $us+x$ and column $vs+y$. Put $j=(v-u)\bmod Q$. For $0<k<s$ a nonzero entry with $x\le y$ has $j\le Q-m-1$ and $y-x\le s-k$. Hence its cyclic offset $js+y-x$ is at most $P-ms-k$. For $x>y$ we have $x-y\ge k$ and $j\le Q-m$. If $j>0$ these give the required bound. If $j=0$ the diagonal of $\Delta$ vanishes unless $m=0$. In that case the wrapped offset $P+y-x$ is at most $P-k$. At the endpoints only equal final digits occur, so the prefix width suffices.

**Example.** At $P=49$, $t=17$, the two seven-symbol prefix ranks are $2,3$. The last digit uses $M_3$ and $-L_3$ of ranks $3,4$. Thus every exchange gives $3\cdot3+2\cdot4=17$. Figure 2 shows the two supports. The signs will matter only for the norm estimate.

\begin{figure}[h!]
\centering
\input{figures/support.tex}
\caption{Exact nonzero entries of the integer matrix in (4) for $P=49,t=17$ and of its second-digit exchange. Each square block has side 7. Dark cells are nonzero, with sign and magnitude suppressed.}
\end{figure}


## 3.3 Controlling the weighted error

For either member $C$ of a pair and the difference $D=C_{t+1}-C_t$, we first prove, for ordinary positive offsets $h$ within the matrix,
$$
|C_{i,i+h}|\le \max(1,h-1),\qquad |D_{i,i+1}|\le1. \tag{5}
$$
Use induction from the scalar pair. Within a last-digit block, first upper entries are zero or one. Across a block boundary an interior matrix gives the prefix first difference times $(M_k)_{s-1,0}$, up to sign. If both matrices are interior, the sign adjustment changes this multiplier to its absolute value for both. If one is an endpoint, its boundary entry is zero. This proves both claims at offset one. At larger offsets an endpoint uses at most one prefix entry. In (4) with $x\le y$ we either use a diagonal entry of $A$ or a positive prefix offset at most $h$. With $x>y$ the prefix offset is $j=\lceil h/s\rceil$. For $j=1$ use the difference bound. For $j\ge2$ the bound is $2(j-1)\le h-1$ since $h\ge (j-1)s+1$. This proves (5).

Now suppose the digits are nondecreasing primes. For either member $C$ and the pair difference $D$ we prove
$$
\EE_z(C)\le Pz/(1-z)\quad(0<z\le1/4),\qquad
\EE_z(D)\le Pz/(1-z)\quad(0<z\le4^{-s}). \tag{6}
$$
For the empty prefix both energies vanish at every $z$. For a new digit $s$, all three prefix energies of $A,B,\Delta$ at $z^s$ are bounded by $Qz^s/(1-z^s)$ by induction, since $s$ is at least the preceding prime.

For each fixed $x,y$ the entries of each new member come, up to signs, from a single choice among $A,B,\Delta$ or are zero. The chosen prefix diagonal is bounded by one in absolute value. Summing separately over equal prefixes and increasing prefixes gives at most
$$
 Q\sum_{x<y}z^{y-x}+
 Q\sum_{x,y}z^{y-x}\frac{z^s}{1-z^s}=\frac{Pz}{1-z}. \tag{7}
$$
For each fixed $x$, the exponents on the left enumerate the positive integers once. If $r=0$, the difference in (4) uses $A$ strictly above the local diagonal and $\Delta$ on or below it, since $M_1$ is all ones. If $r=s-1>0$, it uses $A\otimes(I_s-U_r)-\Delta\otimes L_r$. In both cases (7) also bounds $D$.

For $0<r<s-1$, the two entries from local position $(0,1)$ coincide in every diagonal block by Lemma 4. Thus at least $Q$ first upper entries of $D$ vanish. From (5),
$$
\EE_z(D)\le (P-Q)z+4P\sum_{h\ge2}(h-1)^2z^h
=(P-Q)z+4Pz^2\frac{1+z}{(1-z)^3}.
$$
Here $s\ge3$ and $0<z\le4^{-s}$. Since $s4^{-s}\le3/64$, we have $4sz(1+z)/(1-z)^3<1$. The last term is at most $Qz$. This proves (6) and completes Theorem 2. $\square$


# 4. Proof of Theorem 1

## 4.1 Construction on shared digits

Suppose $p\mid R$. Factor the common alphabets into prime digits by arbitrary bijections. Select digits of product $p$ from them and order the selected digits by nondecreasing size. Orient their two groups of copies using a fixed cut of $\F$. On these digits require agreement within each group, but replace equality across groups by the matrix
$$
H_{ij}=\ell^{d(i-j)}B_{ij}
$$
from Theorem 2 for $P=p,t=a$. In other words, use zero if some group is internally inconsistent, and use $H_{ij}$ on the two resulting words $i,j$. Retain all original equality constraints on unselected digits. This defines a single $Z$.

Each cut in $\F$ sees some $H\pt{J}$ on the selected digits with zero padding. After the exchange, $i-j$ becomes a difference of two word scores with the same digit weights, negated on $J$. Thus $H\pt{J}$ differs from $B\pt{J}$ by invertible row and column scalings. For block-circulant matrices and base two this is [4, Theorem 3, part 2]. The unselected factors have rank $n_A/p$, giving total rank $an_A/p$.

When $i<j$, the width gives $j-i\le p-a$ at nonzeros. This yields denominator dividing $\ell^b$. When $i>j$ a nonzero requires $i-j\ge a$, so the entry is divisible by $\ell^q$. Put the negative lower triangle in $G$ and the negative upper triangle in $E$, with the same constraints on other slots. Each word pair has $N/p$ extensions to these slots. By (6), at $z=\ell^{-2d}\le1/4$,
$$
\frac{\|E\|_F^2}{N}=\frac{\EE_z(B)}{p}\le\frac1{\ell^{2d}-1}.
$$
This proves sufficiency even for a composite integer base. Primality will be used in the converse.

## 4.2 Rigidity at equality

We give the argument of [2, Sections 3.5--3.6] with a prime base. Put $C=Y-E=Z+G$. Fix a requested cut $A\in\F$ with $n=n_A\le L$. For a square submatrix of order $m\le n$ whose target rows have norms at most one, the determinant changes from $Y_A$ to $C_A$ by at most
$$
\prod_{i=1}^m(1+\|E_i\|_2)-1\le
\exp(\sqrt m\|E\|_F)-1\le e^{1/2}-1<1. \tag{8}
$$
Here $E_i$ are the restricted rows. Expand in rows and use Hadamard's inequality. The same holds for columns.

If $\rk Z_A\le\rho n$, all minors of order $n$ of $C_A$ are integers. In the row expansion of $Z_A+G_A$, terms using $j>\rk Z_A$ rows of $Z_A$ vanish. Every remaining term belongs to $\ell^{q(n-j)-bj}\Z$ with nonnegative exponent. With strict inequality in the rank hypothesis, the exponent is positive.


A valid row has all copies of each label on its side consistent. Its type consists of the values on the labels split by $A$. Use the same conventions for columns. Choose one valid row and column per type in matching order. The target restriction is $I_n$. Under $\rk Z_A\le \rho n$, the corresponding matrix $T$ in $C_A$ has determinant one by (8) and integrality. This rules out strict inequality and proves the stated rank lower bound.

At equality replace one representative row at a time by any row $w$. The restricted target rows still have norm at most one. Hence each replacement determinant equals its target by (8) and integrality, with repeated rows giving zero directly. Cramer's rule shows that $w$ restricted to representative columns equals the row of its type in $T$ if valid and vanishes otherwise. The transposed argument holds for columns. A valid row may itself be chosen as a representative, so every entry with an invalid column and valid row vanishes. The corresponding assertion holds with the two sides interchanged.

Finally replace both the representative row and column of the same type by an invalid pair. The new determinant vanishes by the same argument. It equals their intersection entry times the complementary principal minor up to sign. This minor is nonzero by (8), including the empty minor. Thus **every nonzero entry of $C$ is valid on both sides of each saturated cut in $\F$**.

## 4.3 The common product is necessary

Assume all cuts in $\F$ are saturated. For the fixed cut $A$, a split label that is not common has two groups of copies that must agree even across $A$. Indeed, some other requested cut puts a member of each group together on one side. Consequently $T$ is block diagonal after reordering, with $n/R$ blocks of size $R$ indexed by values of the noncommon split labels.

For each such block $H'$ we have $0<\det H'<2$ by (8). Each determinant is a rational with denominator a power of $\ell$. Its $\ell$-adic valuation is nonpositive, since a positive valuation would make it a positive integer at least $\ell$. The product is one. Hence every valuation is zero and every determinant is one.

Apply the Smith-form argument of [9, Lemma 8] to the integer matrix $\ell^b H'$. Its Smith diagonal entries have nonnegative $\ell$-adic valuations summing to $bR$. At most $bR/(b+q)$ of them can be at least $b+q$. Thus at least $\lceil\rho R\rceil$ entries per block have valuation below $b+q$.

Apply all these blockwise integer unimodular row and column operations to the representative restriction of $\ell^b Z_A$. It agrees modulo $\ell^{b+q}$ with the diagonalized $\ell^b T$. On all selected positions divide each selected row by the corresponding power of $\ell$ in its diagonal entry. The resulting selected square submatrix is integral and invertible modulo $\ell$, hence has full rational rank. We obtain
$$
\rho n=\rk Z_A\ \ge\ (n/R)\lceil\rho R\rceil.
$$
Therefore $\rho R$ is integral, which is exactly $p\mid R$. $\square$


# 5. Counting saturated cuts

Take $L$ over **all** cuts and assume (2). A nonempty label set $J$ is admissible if $p\mid\prod_{e\in J}s_e$ and some cut splits every support in $J$. Join two parties when they occur in the same selected support. Let $c(J)$ count the resulting connected components, including isolated parties.

**Corollary 5 (maximum count).** The largest number of cuts saturated by one feasible tensor is
$$
\max_{J\ \mathrm{admissible}} 2^{c(J)-1}, \tag{9}
$$
where the empty maximum is zero.

*Proof.* Given a cut splitting every support in $J$, keep its bipartition on each selected support up to reversal. Two assignments with this property differ by a constant binary flip on each selected support. The flips must coincide on intersecting supports, so they are constant on each component. Conversely every component flip preserves all prescribed splits. The selected supports ensure both sides remain nonempty. Identifying complementary assignments gives exactly $2^{c(J)-1}$ cuts, simultaneously attainable by Theorem 1. Conversely, for any nonempty family of saturated cuts, take its common labels for $J$. Theorem 1 makes $J$ admissible, and the family lies in the set just counted. $\square$

**Corollary 6 (complexity for graph inputs).** Let a simple bipartite graph have $h\ge2$ vertices and $m$ edges, with a label of size seven on the endpoints of each edge. Given the graph and $1\le k\le h/2$, set
$$
 p=7^{k^2},\qquad a=(p-1)/2,\qquad d=3m+2,\qquad
 q=da,\qquad b=d(p-a),\qquad \epsilon=1/(2\cdot7^m).
$$
At base two, some feasible tensor saturates at least $2^{h-2k}$ cuts if and only if the graph contains $K_{k,k}$. This decision problem on the graph and $k$ is NP-complete.

*Proof.* The fraction is reduced. Since $L=N=7^m$ and $4^d-1\ge4N^2$, (2) holds. Every edge subset is split by the graph bipartition. By (9) we need at least $k^2$ selected edges with $h-c(J)\le2k-1$. A copy of $K_{k,k}$ works. Conversely, let the nontrivial selected components have $u_i+1$ vertices. They satisfy $\sum_i u_i=h-c(J)$ and have at most $\sum_i\lfloor(u_i+1)^2/4\rfloor$ edges by bipartiteness. The function $f(u)=(u+1)^2/4$ is strictly superadditive for positive integers, since $f(u+v)-f(u)-f(v)=(2uv-1)/4$. Thus $k^2$ edges require one component on $2k$ vertices, with both parts of size $k$ and every possible edge present.

This is the balanced complete bipartite subgraph problem [6, Section 1]. A vertex certificate suffices and the parameters have polynomial binary length. The graph specifies the tensor implicitly. The statement concerns this input model, without listing the tensor entries. $\square$


# 6. What changes when the base has several primes?

For a single cut the closest earlier results with composite moduli are [3, Theorem 3a], a determinant lower bound for arbitrary moduli over rings of integers, and [3, Theorem 3d], explicit upper constructions over $\Z$ for coprime moduli. Keep (1) but replace $\ell$ throughout by an integer $g\ge2$. Write $g=g_1\cdots g_v$ where the $g_j$ are the full powers of the distinct primes dividing $g$. Call a label *universally split* if every cut in $\F$ splits it, possibly in different ways. Write $U$ for the product of sizes of the universally split labels that are not common. The full product over universally split labels is $RU$.

**Theorem 7 (arbitrary bases at high precision).** Assume $\epsilon\le1/(2\sqrt{NL})$. Simultaneous saturation implies $p\mid RU$. If also $d\ge g^{aR}$, it implies $p\mid R$. Thus for fixed label data, base, cut family and reduced fraction, the criterion of Theorem 1 holds in the corresponding interval (2) for all sufficiently large $d$.

*Proof.* The row expansion, determinant comparisons and support argument in Section 4.2 hold for base $g$. A further consequence of the same proof is useful. On valid rows and columns, $C_A$ depends only on the two types. Indeed, the row replacement argument gives this on representative columns. Include any given valid row among the representatives of its type, then use column replacement with these representatives.

As in Section 4.3, at nonzero entries of $C$ all labels except common ones agree in every copy. If a label is unsplit by some requested cut, changing its consistent value does not affect the types at that cut. Thus at a fixed requested cut of rank $n$ the representative matrix $T$ consists of $U$ blocks $H_x$ of order $R$, one for each word $x$ of the universally split noncommon labels, with the whole list repeated $n/(RU)$ times. All block determinants are in $(0,2)$ and their product over one list is one.

Fix a prime $\lambda\mid g$ and write $e=v_\lambda(g)$. In the Smith form of $g^bT$, at most $\rho n$ entries have valuation less than $(b+q)e$. Otherwise the row-division argument in Section 4.3, now modulo $\lambda$, gives a larger rank. The valuations sum to $bne=(n-\rho n)(b+q)e$. They must therefore be zero on exactly $\rho n$ entries and equal to $(b+q)e$ on the rest. This argument also works on the concatenated Smith diagonals taken block by block, without sorting them.

Let $k_{jx}$ count valuation-zero entries in $g^b H_x$ for the prime of $g_j$. Then $\sum_x k_{jx}=\rho RU$, so $p\mid RU$. No other primes divide any of the integer block determinants, since the product over one list is $g^{bRU}$. Consequently
$$
\det H_x=\left(\frac{g^{aR}}{\prod_j g_j^{p k_{jx}}}\right)^d. \tag{10}
$$
If some determinant exceeds one, its inner ratio is at least $M/(M-1)$ with $M=g^{aR}$. At $d\ge M$ this gives a determinant greater than two by the binomial theorem. Thus all determinants equal one by the product condition. Comparing prime valuations in (10) gives $pk_{jx}=aR$, hence $p\mid R$. Sufficiency follows from Section 4.1. $\square$


## 6.1 An exact criterion with no common label

**Theorem 8 (finite precision when $R=1$).** For an arbitrary base $g\ge2$, suppose $R=1$ and $\epsilon\le1/(2\sqrt{NL})$. A single feasible tensor saturates all requested cuts exactly when $r=\rho U$ is integral and there are subsets $J_x\subseteq\{1,\ldots,v\}$, one per universally split word, with each $j$ in exactly $r$ of them and
$$
\frac1U\sum_x(1-c_x)^2\le\epsilon^2,\qquad
 c_x=\frac{g^q}{\prod_{j\in J_x}g_j^{b+q}}. \tag{11}
$$

*Proof.* Necessity follows from (10) with scalar blocks, setting $J_x=\{j:k_{jx}=1\}$. Now $C$ is zero off the consistent positions and equals $c_x$ on the $N/U$ positions extending $x$, giving exactly (11).

For sufficiency work first only on the universally split labels. Let $P_x$ be the product of the coordinate vectors specifying word $x$ at each site, using scalar one at a site with no such label. Put $w_x=g^bc_x$, an integer. For each $j$ work modulo $g_j^{b+q}$. The tensor $\sum_x w_xP_x$ is then a sum of $r$ products of site vectors, since all terms with $j\notin J_x$ vanish. Absorb each coefficient into its first factor and order these $r$ products arbitrarily for each $j$. Use the Chinese remainder theorem independently on each entry of each site vector in each product position. The resulting sum $T'$ of $r$ integer products satisfies
$$
 T'\equiv \sum_x w_xP_x\pmod {g^{b+q}}.
$$
Tensor $g^{-b}T'$ with the untouched label factors to define $Z$. Use $C$ as above, $E=Y-C$ and $G=C-Z$. Congruence and (11) give feasibility. Each requested cut sees rank at most $r n_A/U=\rho n_A$. Section 4.2 forces equality. $\square$

**Corollary 9 (the binary case).** On a single two-symbol label shared by all $h\ge3$ parties, request at least two distinct cuts. For $b=q=1$, $g=m(m+1)$ and $m\ge4$, the least relative error for simultaneous saturation is
$$
\left(\frac{m^{-2}+(m+1)^{-2}}2\right)^{1/2}.
$$
The smallest integer base admitting saturation for this binary problem at relative error at most $1/4$, allowing any positive $b,q$, is $20$.

A base-two instance of the last assertion is [2, Computational result 8]: for three parties, alphabet size two and $b=q=3$, no feasible $Z$ within relative error $1/4$ has rank one on two cuts.

*Proof.* Integrality forces $b=q$. Here $R=1$, $U=2$, $r=1$. Each prime power is selected at exactly one symbol. Thus $g=uv$ with $u<v$ coprime, and the two values in (11) are $(v/u)^b$ and $(u/v)^b$. Error increases with $v/u>1$ and with $b$. Consecutive factors minimize the ratio at $g=m(m+1)$ and give the displayed error, below $1/4$ for $m\ge4$. A smaller error would also lie in the range of Theorem 8. If $g<20$ then $u\le3$ and $v/u\ge4/3$, giving error at least $5/(12\sqrt2)>1/4$. $\square$



# 7. Exact separation across a prefix of digits

A second way to flatten an operator groups the input and output of each digit together, as in tensor trains [7]. For a prefix of product $Q$ and a suffix of product $S$, where $QS=P$, let $b_S(B)$ be the rank of the matrix with entries $B_{uS+x,vS+y}$ at row $(u,v)$ and column $(x,y)$. Equivalently, $b_S$ is the least number of Kronecker products across this division whose sum is $B$. Indeed each rank-one term of this rearranged matrix becomes one Kronecker product upon reversing the rearrangement.

**Theorem 10 (minimum prefix ranks).** Fix any digit list and $1\le t\le P$. Over any field consider all matrices of diagonal one, cyclic width at most $P-t$ and rank $t$. At each nontrivial prefix division,
$$
\min_B b_S(B)=
\begin{cases}
1 & \text{if } t\le S\ \text{or } S\mid t,\\
2 & \text{otherwise}.
\end{cases} \tag{12}
$$
One integer matrix attains all these minima at once over every field and also has rank $t$ after every digit exchange. The matrix with the sign adjustments in Section 3, used for the weighted error guarantee, satisfies $b_S\le4$.

*Proof.* Suppose $B=X\otimes Y$ with factors of orders $Q,S$. All diagonal entries of each factor are nonzero. Write $u=\rk X$ and $v=\rk Y$, so $t=uv$. If $v=S$ then $S\mid t$. Otherwise the leading submatrix of $Y$ of order $v+1$ is singular. It has a nonzero strictly lower entry of gap at most $v$, since an upper triangular block with nonzero diagonal is invertible. Using any diagonal entry of $X$ gives the same lower gap in $B$. Every such gap must be at least $t$ by the width condition, so $t\le v\le S$.

To attain (12), omit all sign adjustments in (4). Section 3.2 still gives the width, diagonal and every rank after digit exchange. For $t=P$ take $I_P$. Otherwise, at any prefix the current pair has ranks $\lfloor t/S\rfloor$ and $\lfloor t/S\rfloor+1$. Every later step is a linear combination of these two prefix matrices tensored with suffix factors. Hence $b_S\le2$. When $t<S$ the first member is zero. When $S\mid t$ the remaining rank digits are zero, so the first member is tensored with $I_S$. These give equality in every case.

With the signs restored, every later sign on an index of the form $uW+w$ splits as $(-1)^{uW}(-1)^w$. Thus the prefix factors lie in the span of the two prefix matrices and their conjugates by $\operatorname{diag}((-1)^u)$. This proves the bound four. $\square$

This proof gives a direct entry algorithm. Read the digits of $t<P$, the row and the column from left to right. Start with $(0,1)$ and use (4) on the two entries at each step, retaining also the parity of the sum of the two prefix indices when the signs are used. With local tables available this takes a constant number of integer operations per digit. Entry magnitudes at most double at each step. The two versions are distinct. At $P=81$ with four ternary digits and $t=4$, the unadjusted matrix has first upper squared sum $86$ in the implementation. Its first offset alone exceeds $81z/(1-z)$ for $0<z<5/86$.



# 8. Ordinary tensor rank

The cut calculation also yields a decomposition across **individual sites**. Ordinary tensor rank is the least number of products of one vector per site summing to a tensor. For integer rank require these factors to be integral. Splitting one site into several tensor factors can increase the rank, so the matrix rank calculation alone would not give the following assertion.

**Theorem 11 (separate digit factors).** Regard the matrix of Theorem 2 as a tensor with one site for each row digit and one for each column digit. For either choice of signs in Section 7, the construction has ordinary tensor rank $t$ over the integers and over every field. The scaled matrix of Section 4.1 has the same ordinary rank over $\Q$.

*Proof.* The row versus column flattening gives the lower bound. The one-digit $M_k$ is an integral sum of $k$ products, using the invertible triangular minor as in Section 2.1. Its strictly lower part has at most $s-k$ nonzero rows, each giving one product. If the prefix pair decomposes into $m,m+1$ products, the right side of (4) therefore gives
$$
 (m+1)k+m(s-k)=ms+k
$$
products of individual digit vectors. The endpoints multiply the term count by $s$. Scalar ranks zero and one start the induction. The prefix sign $(-1)^u$ is a product of signs on individual digits, since $u$ is a sum of place values. The scale $g^{d(i-j)}$ likewise separates into a product over digits. This proves all assertions. $\square$

For any base $g\ge2$ consider model (1) with $g$ in place of $\ell$. Denote the minimum ordinary tensor rank of a feasible $Z$ by $R_\otimes$. The following conclusions hold for the rank of these rational arrays over $\Q$, $\mathbb R$ or $\mathbb C$. Write $P_2$ for the product of alphabet sizes of labels supported on exactly two parties. Assume **some cut splits every label**, so its target rank is $N$. For pair labels this is precisely bipartiteness.

**Theorem 12 (ordinary rank at finite and growing precision).**

1. If $p\mid P_2$ and $(g^{2d}-1)^{-1/2}\le\epsilon\le1/(2N)$ then $R_\otimes=\rho N$.
2. For fixed data with only pair labels, fixed reduced fraction $a/p$ and fixed $0<\epsilon\le1/(2N)$, we have $R_\otimes=\lceil\rho N\rceil$ for all sufficiently large $d$.
3. Along any sequence with $P_2\to\infty$, $q\to\infty$, $b\ge0$, $0<\epsilon<1$ and $\log(1/\epsilon)=o(q)$, we have
$$
 \frac{R_\otimes}{N}=(1-\epsilon^2)\frac{q}{b+q}+o(1). \tag{13}
$$
In particular, for fixed $\epsilon$ and $b/q\to\lambda<\infty$ the limit is $(1-\epsilon^2)/(1+\lambda)$. Part 3 allows $b=0$, although Section 2 assumes $b>0$; at $b=0$ the matrix $Z$ is integral. The number of sites and the supports can vary. The upper bounds need no cut splitting every label.


## 8.1 Proof of Theorem 12

For the first two parts, the minor argument of Section 4.2 on the specified cut gives the lower bound $\lceil\rho N\rceil$. For part 1 select pair-label digits of product $p$ and apply Theorem 11. Each selected digit has two single copies. Grouping factors belonging to the same party can only decrease the number of products required. Expanding the untouched labels as a sum over their consistent assignments gives $aN/p$ products. The error calculation is exactly that of Section 4.1.

For part 2 put $t=\lceil\rho N\rceil$. At $t=N$ use the original tensor. For $t=\rho N$ apply part 1 once $d$ is large. Otherwise use all $N$ pair-label assignments, refined into ordered prime digits, with the rank-$t$ matrix of Theorem 2. For $u=\lceil q/t\rceil$ we have $ut\ge q$ and eventually $u(N-t)\le b$. Indeed $bt-q(N-t)=d(pt-aN)$ grows without bound. Scaling by $g^{u(i-j)}$ therefore gives a permissible divisible error and denominator. The relative norm error is at most $(g^{2u}-1)^{-1/2}$, which tends to zero. Theorem 11 gives the asserted number of products.

For part 3 we include the single-cut lower bound of [1, Section 2] in the form needed here. Restrict to an identity of order $N$ on the specified cut. For $C=I-E$ on this restriction write $l=\rk C$. Its kernel gives $N-l\le\|E\|_F^2\le\epsilon^2N$. A nonzero minor of $C$ of order $l$ has absolute value at most $(1+\epsilon\sqrt{N/l})^l$ by the Frobenius norm and Hadamard's inequality. The row expansion bounds it below by $g^{ql-(b+q)R_\otimes}$ when $Z$ minimizes ordinary rank. Taking logarithms gives $R_\otimes/N\ge (1-\epsilon^2)\rho-O(1/(b+q))$, since $x\log_g(1+1/\sqrt x)$ is bounded for $0<x\le1$.

For the upper limit set $m=\lfloor\min(\sqrt{P_2},\sqrt{q/(1+\log_2(1/\epsilon))})\rfloor$. Eventually $m\ge2$. Partition the consistent assignments into Cartesian boxes as follows. Multiply entire pair alphabets up to product $Q<m$ just before the next alphabet of size $s$ reaches $Qs\ge m$. Partition this alphabet into groups of size $c=\lceil m/Q\rceil$, adding any remainder to the last full group. Fix the other labels individually. Each box has size $m\le n<4m$. Distinct boxes have disjoint **coordinate** supports even when the copies of the selected digits disagree, because a fixed label value or a group of values separates the boxes.

On a kept box take $u=\lfloor(b+q)/n\rfloor$ and $t=\min(n,\lceil q/u\rceil)$. Use the identity if $t=n$. Otherwise $ut\ge q$ and $u(n-t)\le b$, so the construction for part 2 applies on that box. Uniformly the relative squared errors are bounded by $\eta=(g^{2\lfloor q/(4m)\rfloor}-1)^{-1}=o(\epsilon^2)$ since $q/m\gg 1+\log_2(1/\epsilon)$ with ratio tending to infinity. Also
$$
 t/n\le q/(b+q-n)+1/m=\rho+o(1).
$$
For large $q$, drop whole boxes totaling between $(\epsilon^2-\eta)N-4m$ and $(\epsilon^2-\eta)N$ assignments by stopping before the next box would exceed the upper endpoint. Use zero there. Disjoint supports give total squared error at most $\epsilon^2 N$. Since $m=o(N)$, the kept fraction is $1-\epsilon^2+o(1)$. Adding the product counts proves (13). $\square$



# 9. Verification

Theorems 1, 2, 7, 8 and 10--12, Lemma 4 and Corollaries 5, 6 and 9 have paper proofs. Lemma 3 also has a Lean proof over an arbitrary field. Its statement in `lean/RankStep.lean` uses finite index types and the hypotheses displayed above (3). There is no separate challenge file. In the supplied Lean project run `lake env lean RankStep.lean` with Lean 4.37.0 and the Mathlib revision pinned in `lean/lakefile.toml`. The output for `SharedCuts.rankStep` lists only `propext`, `Classical.choice` and `Quot.sound`. The source contains no `sorry`, `admit`, `native_decide` or added axiom.

Run `python3 check.py`, `python3 stress.py`, `python3 bases.py`, `python3 train.py`, `python3 products.py` and `python3 outside.py` in `verify/`. With Python 3.9.6 on one Apple M5 Max core, allow about one minute in total. All arithmetic is exact: integers, fractions and binary elimination. Every printed line follows assertions that can fail, and each program refuses to run under `python -O`.

- `check.py` checks 465 local matrices and 1512 pairs from 58 lists of digits. It checks 31490 exchanged matrices over $\Q$ and $\mathbb F_2$ by integer elimination and binary elimination. These include every rank for the sorted prime factorizations of sizes two through fifty. It also certifies that the index maps realize all $2^k$ digit exchanges, each exactly once.
- `stress.py` checks 682 ranks of 139 scaled matrices using exact fractions, a separate tuple implementation of the exchange and centered residues. It checks a five-party tensor and small graph thresholds, and rejects six mutations: three altered witness entries and three damaged exchange maps. The two programs share the witness generator in `mixed.py`.
- `bases.py` compares 398 binary cases with a determinant search and checks 283 cuts of lifted tensors by direct elimination.
- `train.py` checks 1382 prefix ranks and evaluates entries for 640 seven-symbol digits.
- `products.py` expands 1447 ordinary decompositions and tests 9600 block parameters.
- `outside.py` checks the example after Theorem 1 by two independent exact determinant computations and rejects one mutation.

As a control, take the single-digit $M_2$ from Lemma 4 with $s=9$ in the implementation's order. Regrouping it into two ternary digits gives ranks $2,9,9,2$ for the four exchanges, whereas (4) gives four ranks of two. This illustrates the difference between a one-cut construction and simultaneous attainment. The programs check finite instances. None of the finite checks substitutes for an induction step, and no theorem depends on a computer search.

# 10. Scope and limits

- All statements except Lemma 3 are proved on paper only. They have been checked by AI referees and not by human experts, and the paper has not been peer reviewed.
- The conclusion concerns unrounded equality for one approximation on the requested cuts. The rank lower bound is not asserted for cuts outside $\F$, and it can fail there (Section 2). Simultaneous attainment of rounded minima when $p\nmid n_A$ is not treated.
- The general finite-precision case with several primes and $R>1$ is open here. Theorem 7 covers it only for $d\ge g^{aR}$.
- Sums of several tensors, each with its own assigned cut, form a different problem and are not treated.
- The construction can have entries of magnitude greater than one. Its weighted error bound suffices without an entrywise bound of one.
- The two-error model is that of [1], an unrefereed manuscript, with the dyadic base 2 replaced by a prime $\ell$ (Sections 2--5) or an integer $g$ (Sections 6 and 8). No theorem here uses a result of [1] without proof: the single-cut lower bound needed for Theorem 12 is proved in Section 8.1.
- The comparison with earlier work is with the sources listed and read. OpenAlex citation queries were incomplete on the search date.

**AI disclosure.** Text and code were produced with substantial help from AI systems; the author directed the work. OpenAI Codex developed the recursion, drafted the proofs and wrote the code. An AI referee of an earlier draft supplied the example after Theorem 1.


# References

\small
\raggedright

[1] OpenAI. [*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Manuscript dated 9 December 2026, source revision `0a7d702`, Sections 2 and 15.

[2] A. R. Pullagurla. *The minimum flattening rank under a small error and a 2-adically divisible error: exact values in an error window, the limiting law, and simultaneous attainment across cuts*. Zenodo v1, 2026. DOI [10.5281/zenodo.25135691](https://doi.org/10.5281/zenodo.25135691).

[3] A. R. Pullagurla. *Two-Error Ordinary Tensor Rank of $D_h(n)$ and $\langle 2,2,2\rangle$, Composite-Denominator Simultaneous Cuts, Dedekind $\mathcal O_K$ Steinitz Obstructions, and Ring-MPC / Modulo-ADC Thresholds (computer-assisted)*. Zenodo v1, 2026. DOI [10.5281/zenodo.25181257](https://doi.org/10.5281/zenodo.25181257).

[4] A. R. Pullagurla. *Simultaneous Composite Two-Error Tensor Cuts via Cyclotomic Companion Factorization and Exact Beyond-Flattening Tensor and Slice Rank Bounds (computer-assisted, Lean 4 core verified)*. Zenodo v1, 2026. DOI [10.5281/zenodo.25188615](https://doi.org/10.5281/zenodo.25188615).

[5] M. B. Vaddi and B. S. Rajan. *Optimal Scalar Linear Index Codes for One-Sided Neighboring Side-Information Problems*. [arXiv:1605.08998v2](https://arxiv.org/abs/1605.08998v2), 2016.

[6] R. Peeters. *The maximum edge biclique problem is NP-complete*. Discrete Applied Mathematics 131 (2003), 651--654. DOI [10.1016/S0166-218X(03)00333-0](https://doi.org/10.1016/S0166-218X(03)00333-0).

[7] I. V. Oseledets. *Tensor-Train Decomposition*. SIAM Journal on Scientific Computing 33 (2011), 2295--2317. DOI [10.1137/090752286](https://doi.org/10.1137/090752286).

[8] H. D. L. Hollmann and L. M. G. M. Tolhuizen. *Optimal codes for correcting a single (wrap-around) burst of erasures*. [arXiv:0712.2182v1](https://arxiv.org/pdf/0712.2182v1), 2007. Title as printed in the manuscript.

[9] W. Nilsson. [*Rank with unrestricted divisible errors*](https://certxiv.org/pdf/certxiv:2612.00081v1.pdf). Research Note 04, certxiv:2612.00081v1, December 2026.

[10] W. Nilsson. [*Simultaneous tensor cuts through logarithmic order*](https://certxiv.org/pdf/certxiv:2612.00078v1.pdf). Research Note 10, certxiv:2612.00078v1, December 2026.

[11] [*Rank bounds with a norm error and a divisible error*](https://github.com/huangliangmengdie/two-error-rank-bounds/tree/3ae9e7e28a8e79adeea21da1dea2c2b0605bc261). Research preprint, 13 December 2026. Repository revision `3ae9e7e`. No individual author is named.

[12] S. Gao. *Arithmetic Matrix Approximation and Rank-Constrained Lifts*. [arXiv:2612.36054](https://arxiv.org/abs/2612.36054), 2026.
