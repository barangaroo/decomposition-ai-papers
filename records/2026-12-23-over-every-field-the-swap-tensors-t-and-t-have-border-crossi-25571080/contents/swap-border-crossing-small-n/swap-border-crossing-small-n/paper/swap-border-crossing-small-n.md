---
lang: en
title-meta: "Over every field, the swap tensors T₆ and T₉ have border crossing rank at most 12 and 24 (computer-assisted)"
papersize: a4
fontsize: 10pt
geometry:
  - top=22mm
  - bottom=22mm
  - left=20mm
  - right=20mm
  - headheight=15pt
  - headsep=8mm
  - footskip=12mm
colorlinks: true
urlcolor: tealtext
linkcolor: tealtext
header-includes:
  - |
    \usepackage{tikz,pgfplots,booktabs,fancyhdr,array,amssymb}
    \pgfplotsset{compat=1.17}
    \definecolor{ink}{HTML}{132E46}
    \definecolor{tealtext}{HTML}{00675F}
    \definecolor{greytext}{HTML}{465F6D}
    \pagestyle{fancy}
    \fancyhf{}
    \renewcommand{\headrulewidth}{0pt}
    \fancyhead[L]{\small\sffamily\bfseries\color{tealtext}decomposition.ai\enspace / \enspace Tensor rank}
    \fancyhead[R]{\small\sffamily\color{greytext}Preprint, not peer reviewed \enspace 2026-12-23}
    \fancyfoot[L]{\small\sffamily\color{greytext}Border crossing rank of small swap tensors \enspace / \enspace Not peer reviewed}
    \fancyfoot[R]{\sffamily\bfseries\color{ink}\thepage}
    \setlength{\parskip}{4pt plus 1pt minus 1pt}
    \setlength{\parindent}{0pt}
    \newcommand{\labcap}[2]{{\small\sffamily\color{greytext}\textbf{\color{tealtext}#1}\enspace #2\par}}
    \newcommand{\SW}{\mathrm{SWAP}}
    \newcommand{\Pb}{\underline{P}}
    \newcommand{\gb}{\underline{g}}
    \newcommand{\F}{\mathbb{F}}
    \newcommand{\C}{\mathbb{C}}
    \newcommand{\Z}{\mathbb{Z}}
    \newcommand{\Q}{\mathbb{Q}}
    \newcommand{\eps}{\varepsilon}
    \raggedbottom
---

\begingroup\sffamily\bfseries\color{ink}\raggedright\fontsize{17}{21}\selectfont Over every field, the swap tensors $T_6$ and $T_9$ have border crossing rank at most 12 and 24 (computer-assisted)\par\endgroup
\vspace{3pt}
\begingroup\sffamily\normalsize\color{ink}with distance floors for a fixed number of Kronecker terms and a family of excluded Borel-fixed fibers\par\endgroup
\vspace{4pt}
\begingroup\sffamily\small\color{greytext}Aditya Reddy Pullagurla \enspace / \enspace decomposition.ai \enspace / \enspace 2026-12-23 \enspace / \enspace DOI 10.5281/zenodo.25571080 \enspace / \enspace Preprint, not peer reviewed\par\endgroup
\vspace{6pt}

**Abstract.** The crossing rank of the $N\times N$ swap tensor $T_N$ is the least $r+s$ such that $\SW_N$, the matrix of $x\otimes y\mapsto y\otimes x$, is a sum of $r$ Kronecker products and $s$ rank-one matrices; Naslund asked how fast it grows, and Peng, assuming an unrefereed OpenAI preprint, showed that it is $N^{\sqrt2+o(1)}$ [Peng26, OAI26]. We treat small $N$. Its border version $\Pb_{\F}(N)$ allows limits. We give an explicit identity over $\Z[\eps]$, with all coefficients in $\{-1,0,1\}$, showing $\Pb_{\F}(6)\le 12$ over every field (the best previous upper bound was $P(6)\le14$, by Green). A lifting theorem turns an exact splitting of $\SW_p$ into a border splitting of $\SW_{p+1}$. Applied to Green's integer $(8,8)$ design it gives $\Pb_{\F}(9)\le 24$ over every field (previously $25$); applied to the $\mathfrak{so}(2m)$ splitting it gives $\gb_{\F,2m+1}\bigl(\binom{2m}{2}\bigr)\le 2m+1$ for all $m$ (previously $2m+2$ for $m\ge3$); applied to Green's border certificate at $N=5$ it gives $\gb_{\F,6}(3)\le 11$ when $\operatorname{char}\F\ne2$ (previously $12$). Over $\C$, we prove that $\|T_N-K-Y\|_F\ge1$ whenever $K$ has at most $r$ Kronecker terms and $Y$ has rank below an explicit recursive threshold $D(N,N;r)$. This gives distance floors of order $N^2/r$ and five finite border trade-off bounds above those of Green and Bulgaru. Finally, in Green's Borel-fixed incidence framework we exclude every saturated base fiber with a strict top-row drop whose other missing slices have rank at least three; at $(n,r,s)=(5,3,5)$ this gives a self-contained proof of the exclusion of the fiber $x_{(2,1),(2,1,1,1)}$, which Green's research record obtained with the same syzygy. All identities and finite tables are checked by two independent exact Python programs. The proofs of the general statements are on paper and have been read by AI referees; this is a preprint, not peer reviewed.

# 1. Introduction and prior work

Let $\F$ be a field and $N\ge2$. Write $V_A,V_B,V_C,V_D$ for copies of $\F^N$ with bases $e_0,\dots,e_{N-1}$ and put
$$T_N=\sum_{a,b=0}^{N-1}e_a\otimes e_b\otimes e_a\otimes e_b .$$
Following Green [G7, §1.1], the *ordinary flattening* $X^\circ$ of $X\in V_A\otimes V_B\otimes V_C\otimes V_D$ has rows $(a,b)$ and columns $(c,d)$; the *crossed flattening* $X^\times$ has rows $(a,d)$ and columns $(c,b)$. After relabelling the modes $(a,b,c,d)\mapsto(a,b,d,c)$, $T_N$ becomes the swap matrix $\SW_N$ on $\F^N\otimes\F^N$, a tensor of crossed rank one becomes a Kronecker product $A\otimes B$, and a tensor of ordinary rank one becomes a rank-one matrix $uv^\top$; ranks, border ranks and Frobenius distances are unchanged. For $r,s\ge0$ put
$$J_{r,s}(\F)=\{K+Y:\ \operatorname{rank}K^\times\le r,\ \operatorname{rank}Y^\circ\le s\}.$$
The *crossing rank* is $P_{\F}(N)=\min\{r+s:T_N\in J_{r,s}(\F)\}$ and the *trade-off function* is $g_{\F,N}(r)=\min\{s:T_N\in J_{r,s}(\F)\}$. We write $\gb_{\F,N}(r)\le s$, and then $\Pb_{\F}(N)\le r+s$, if for some $d\ge0$ there are $A_k(t),B_k(t)\in\F[t]^{N\times N}$ $(k\le r)$ and $u_h(t),v_h(t)\in\F[t]^{N^2}$ $(h\le s)$ with
$$\sum_{k=1}^{r}A_k(t)\otimes B_k(t)+\sum_{h=1}^{s}u_h(t)v_h(t)^\top\equiv t^d\,\SW_N\pmod{t^{d+1}} . \tag{1}$$
We call (1) a *degree-$d$ border splitting of type $(r,s)$*. Such an identity puts $T_N$ in the Zariski closure of $J_{r,s}(\overline{\F})$; over $\C$ this closure equals the Euclidean closure, because $J_{r,s}(\C)$ is constructible [G7, §1.1; G8, §1.1]. Over a finite field the set $J_{r,s}(\F_q)$ is finite, so the border notion is necessarily the $\F_q[t]$-degeneration notion (1) (compare [OAI26, Cor. 6.2] and [Bul26, §2]).

Naslund [Nas20, Problem 12] asked whether $P(N)\ge N^{1+\eps}$ for some $\eps>0$ (as cited in [G7, §1.1] and [G8, §1.1]). The question is answered asymptotically, conditionally on an unrefereed preprint: Peng [Peng26, Cor. 2], using [OAI26, Thm. 4.1 and Cor. 6.2], showed $P_{\F}(N)=N^{\sqrt2+o(1)}$ over every field, and [OAI26, Cor. 6.2] states the same limit when membership in the Zariski closure is allowed (for the dimension sequences of its Theorem 4.1). Rossman and Zhu [RZ26] related multiquadratic sum-of-squares lower bounds to $\mathrm{VNC}^1\ne\mathrm{VNP}$. At small $N$ the strongest results we found are the following preprints, none of them refereed.

* *Exact upper bounds.* $P(3)=4$ [G4, Cor. 11]; $P(4)=7$ and $P(5)=11$ in characteristic $0$ [G1] (as cited in [G2, G7]); $P(6)\le 14$ [G2, Thm. 8.1(a)]; $P(7)\le16$ and $P(8)\le16$ over every field from integer $(8,8)$ clique designs, regular at $N=8$ [G2, Thm. 10.3 and App. B]; $P(9)\le25$ [G2, p. 9]; $g_6(3)\le12$ [G2, Thm. 8.1(c)]; and the $\mathfrak{so}(p)$ family $g_{p+1}\bigl(\binom p2\bigr)\le p+2$ for even $p\ge4$ [G2, Thm. 4.2]. Regular clique designs giving $P(N)\le 2N$ exist only for $N\in\{2,4,8\}$ [G2, Thm. 10.4].
* *Border upper bounds.* $\Pb(4)\le 6$ (Singh [Sin26], verified in [G2, App. A] and [G4, Cor. 12]); $\Pb_{\C}(5)\le 9$ from a degree-3 $(3,6)$ certificate [G7, Prop. 9.4 and App. A] (stated there over $\C$; its coefficients lie in $\Z[\frac12]$, so it holds whenever $\operatorname{char}\F\ne2$, which is our observation, checked in `check.py`); $\gb_{\F,5}(6)=3$ over every field from Bulgaru's Laurent $(3,6)$ witness [Bul26, Thm. 1.2]. For $N=6$ and $N=9$ we found no proved border bound below the exact bounds $14$ and $25$. Numerically, at $N=9$ a search found a border-type $(12,12)$ approximation and an inconclusive $(8,16)$ case [G2, §8, p. 9]. Earlier numerical evidence at $N=6$: [G2, §8, p. 8] reports that types $(6,7)$, $(7,6)$, $(4,11)$ and $(5,10)$ appear only as border-type limits, and Green's research notes [G8n, Session 266] report, from a gradient search that they call a numerical diagnostic, not a bound, that $\inf\|T_6-K-R\|$ converges toward $0$ for types $(6,6)$ and $(3,10)$ and plateaus for $(5,6)$, $(4,7)$ and $(3,9)$; the minimal budgets found there fit $\lfloor (N+1)^2/4\rfloor$ for $2\le N\le 6$, which predicts $\Pb_{\C}(6)=12$. Theorem 1 proves the $(6,6)$ case. If $(3,10)$ is a border type, Corollary 2.3 is not sharp.
* *Border lower bounds.* Over $\C$, $\Pb_{\C}(N)\ge 2N-2$, and every even–even split $(r,2N-2-r)$ is excluded [G4, Thm. 6 and Cor. 13], by an Euler-class argument following Kiem, Kye and Lee [KKL11]; the rectangular version is [G7, Prop. 3.3]. For fixed $r$: $\gb_{\C,N}(1)\ge\binom N2$ [G4, Thm. 1], $\gb_{\C,N}(2)\ge\lfloor N^2/4\rfloor$ [G4, Thm. 3], and $\gb_{\C,N}(r)\ge\lfloor 2N/(r+2)\rfloor^2$ conditional on the nonvanishing of a Chern number [G4, Thm. 4 and §2]. Over every field $K$, Bulgaru [Bul26, Thm. 1.2] proved $\gb_{K,N}(r)\ge p_+\lfloor N/p_+\rfloor^2$ with $p_+=2\lceil r/2\rceil+1$, and $\gb_{K,N}(2a)\ge 2N-1-2a$; these are algebraic bounds and give no distance floor. Asymptotically, conditionally on [OAI26], the border rank is at least $N^{\sqrt2-o(1)}$ (our deduction from [OAI26, Cor. 6.2], which allows Zariski closures, and the restriction step of [Peng26, Cor. 2]).
* *Borel-fixed reduction at $N=5$.* Green [G8, Thm. 2.4, Prop. 2.5, Thm. 5.1 and Table 1] reduced $T_5\in\overline{J_{3,5}(\C)}$ to the feasibility of $21$ Borel-fixed base fibers and excluded $11$ of them; $x_{(2,1),(2,1,1,1)}$ is one of the four saturated fibers left open. [G8, §9] reports its exclusion in a companion research record as conditional, not as a theorem of [G8]. Green's research record [G8r, Stages 1583–1584] already excludes $x_{(2,1),(2,1,1,1)}$ by essentially the argument of Theorem 4. The unique anchor pivots $I=\{3\}$, $J=\{1\}$ give a syzygy of rank at most $2$ that vanishes on the stable coordinates. A dimension count ($m'=5>k-h=4$) then excludes the chart for every graph sequence, with no rate assumption. The record works inside its Borel graph reduction, which [G8, Thm. 2.4] formalises. Green's research notes [G8n, Sessions 299–301] audit the resulting count of $12$ of $21$, with nine open fibers $\{3,21,111\}\times\{32,311,221\}$, and then the reduction itself. The record's final ledger, summarised in [G8, §9 and Table 2], lists $15$ of $21$ fibers as conditionally excluded, adding $(111,221)$, $(111,32)$ and $(111,311)$, and six open, $\{3,21\}\times\{32,311,221\}$. The ledger also credits the exclusion of $(21,2111)$ to a later, independent rank certificate [G8r, Stage 2184]. [G8, §9] adds that a perturbation step in the record's graph-cover criterion must be checked separately. Theorem 4(b)(1) is a self-contained proof of the Stage 1584 exclusion in the incidence framework of [G8, §2]. At $(n,r,s)=(5,3,5)$, Theorem 4(a) falls within the general criterion of [G8r, Stage 1583]; Theorem 4(a) outside $(n,r,s)=(5,3,5)$ and the family in (b)(2) for odd $n\ge7$ are new as far as we found.

*Search.* We found no earlier proof of $\Pb_{\F}(6)\le12$, $\Pb_{\F}(9)\le24$, $\gb_{\F,6}(3)\le11$, $\gb_{\F,2m+1}\bigl(\binom{2m}{2}\bigr)\le 2m+1$ for $m\ge3$, the five finite bounds marked in Table 3, Theorem 4(a) outside $(n,r,s)=(5,3,5)$, or the exclusions of Theorem 4(b)(2) for odd $n\ge7$. We searched arXiv, OpenAlex (including works citing [G2] and [G8]), zbMATH Open, TheoremSearch, Zenodo (including all records by E. Green and C. Bulgaru to 23 December 2026), GitHub (repositories, code, and google-deepmind/formal-conjectures issues and pull requests) and the Hexagon preprint server, on 2026-12-23; several arXiv and zbMATH queries failed and are listed in the archived search log. This is not a claim of priority.

\begin{figure}[tp]
\centering
\begin{tikzpicture}
\input{figures/fig1.tex}
\end{tikzpicture}\par
\raggedright
\labcap{Figure 1.}{Exact values. (A) Bounds on the crossing rank for $3\le N\le9$: the border lower bound $2N-2$ [G4, Cor. 13]; the exact upper bounds [G1, G2]; the border upper bounds known before this paper [Sin26, G4, G7] (equal to the exact bounds for $N\ge6$); and the bounds of Theorem 1 and Corollary 2.1. (B) Coefficients of $N^2$ in lower bounds on $\gb_{\C,N}(r)$ for $1\le r\le10$: Bulgaru's algebraic bound $1/(2\lceil r/2\rceil+1)$ [Bul26, Thm. 1.2], Green's conditional curve $4/(r+2)^2$ [G4, §2], and the distance floors of Theorem 3: $1/(2r+1)$, $(4r-3)/(2(4r^2-2r-1))$ and $D(160,160;r)/160^2$. Drawn by \texttt{paper/figures/make\_figure.py} from exact formulas.}
\vspace{14pt}
\centering
\footnotesize
\renewcommand{\arraystretch}{1.15}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{2.4cm}>{\raggedright\arraybackslash}p{4.9cm}>{\raggedright\arraybackslash}p{5.2cm}>{\raggedright\arraybackslash}p{2.6cm}@{}}
\toprule
Quantity & Strongest earlier result & This paper & Setting\\
\midrule
$\Pb_{\F}(6)$ & $P(6)\le14$ [G2, Thm. 8.1(a)]; $\Pb_{\C}(6)\ge10$ [G4, Cor. 14] & $\le 12$, type $(6,6)$, degree 1 (Theorem 1) & every field\\
$\Pb_{\F}(9)$ & $P(9)\le25$ [G2, p. 9] & $\le 24$, type $(8,16)$, degree 1 (Corollary 2.1) & every field\\
$\gb_{\F,2m+1}\bigl(\binom{2m}2\bigr)$ & $\le 2m+2$ for $m\ge3$ [G2, Thm. 4.2]; $\gb_{\F,5}(6)=3$ [G7, Bul26] & $\le 2m+1$ for all $m\ge1$ (Corollary 2.2) & every field\\
$\gb_{\F,6}(3)$ & $g_6(3)\le12$ [G2, Thm. 8.1(c)] & $\le 11$, degree 5 (Corollary 2.3) & $\operatorname{char}\F\ne2$\\
$\gb_{\C,N}(r)$, order $N^2$ & $p_+\lfloor N/p_+\rfloor^2\sim N^2/(2\lceil r/2\rceil+1)$, no distance floor [Bul26, Thm. 1.2]; conditional $4N^2/(r+2)^2$ [G4, Thm. 4] & distance floor $\Phi\ge1$ for $s<\lceil (N^2-2r^2+r)/(2r+1)\rceil$; constant $(4r-3)/(2(4r^2-2r-1))$ for $r\ge2$ (Theorem 3(b)) & $\C$\\
$\gb_{\C,N}(r)$, finite & $12$ at $(7,2)$; $11,13,20,20$ at $(8,3),(9,3),(11,3),(12,3)$ [G4, Bul26] & $13$; $12,15,21,25$, with $\Phi\ge1$ (Theorem 3(a), Table 3) & $\C$\\
Split $(r,2N-2-r)$, $r$ odd & excluded for $N\ge 3r+6$ (our deduction from [Bul26, Thm. 1.2]) & $\Phi\ge1$ for $N\ge3r$, and for $N=3r-1$ when $3\le r\le31$ (Theorem 3(c)) & $\C$\\
Fibers of $T_5\in\overline{J_{3,5}}$ & $11$ of $21$ excluded [G8, Thm. 5.1]; $15$ of $21$, including $x_{(2,1),(2,1,1,1)}$, conditionally in Green's record [G8, §9; G8r] & $x_{(2,1),(2,1,1,1)}$, self-contained proof of the exclusion in [G8r, Stage 1584]; a family for all $n\ge5$, new for odd $n\ge7$ (Theorem 4) & $\C$\\
\bottomrule
\end{tabular}\par
\raggedright
\labcap{Table 1.}{Results proved here against the strongest earlier results we found. $\Phi$ is the Frobenius distance of Theorem 3. All earlier results cited are unrefereed preprints or research records.}
\end{figure}

Theorem 1 is an explicit block construction. Theorem 2 lifts splittings from $\SW_p$ to $\SW_{p+1}$ (and from $\SW_p,\SW_q$ to $\SW_{p+q}$) by a rank-$p$ factorization of the cross block; it is a border version of Green's block lemma [G2, Lem. 4.1]. A lift through an invertible combination $\sum_k\beta_kA_k$ is considered in [G2, §7], which states the condition needed to lift Singh's splitting of $\SW_4$ and reports that it fails for Singh's tables. Theorem 3 combines a projected-pivot lemma (following [G7, Lem. 5.4]) with the Euler-class floor of [G4, Thm. 6] and [G7, Prop. 3.3]; both are proved here. Theorem 4 uses the rank-at-most-two syzygy of [G8, Thm. 4.2, eq. (9)] in the saturated case, where no moving quotient is needed; Green's research record [G8r, Stages 1583–1584] uses the same syzygy, with the same unique anchor pivots, to exclude $x_{(2,1),(2,1,1,1)}$.

# 2. Results

**Theorem 1.** *For every field $\F$ there are $A_k(\eps),B_k(\eps)\in\Z[\eps]^{6\times6}$ and $u_h(\eps),v_h(\eps)\in\Z[\eps]^{36}$ $(0\le k,h\le5)$, all of degree at most one with every coefficient in $\{-1,0,1\}$, such that*
$$\sum_{k=0}^{5}A_k(\eps)\otimes B_k(\eps)+\sum_{h=0}^{5}u_h(\eps)v_h(\eps)^\top\equiv\eps\,\SW_6\pmod{\eps^2}.$$
*Hence $\Pb_{\F}(6)\le12$ and $\gb_{\F,6}(6)\le6$ over every field, including $\F_2$.*

**Theorem 2.** *(a) Let $R$ be a commutative ring with $1$. Suppose $\SW_p=\sum_{k=1}^{r_1}A_k\otimes B_k+E_p$ and $\SW_q=\sum_{k=1}^{r_2}A'_k\otimes B'_k+E_q$ over $R$, with $E_p,E_q$ given as sums of $c_1$ and $c_2$ outer products. Put $m=\min(r_1,r_2)$. If $K_{\mathrm{sh}}=\sum_{k=1}^{m}A_k\otimes B'_k$ is invertible over $R$, then $\SW_{p+q}$ has a degree-1 border splitting of type $(\max(r_1,r_2),\,c_1+c_2+pq)$ over $R[\eps]$.*

*(b) Suppose $\SW_p=\sum_{k=1}^{r}A_k\otimes B_k+\sum_{h=1}^{c}u_hv_h^\top$ over $R$. If for some nonempty $S\subseteq\{1,\dots,r\}$ and signs $\sigma_k\in\{\pm1\}$ the matrix $K=\sum_{k\in S}\sigma_kA_k$ is invertible over $R$, then $\SW_{p+1}$ has a degree-1 border splitting of type $(r,c+p)$ over $R[\eps]$. For $R=\Z$ the identity holds over every field.*

*(c) Let $\F$ be a field and let (1) hold for $N=p$ with type $(r,c)$ and degree $d$. If for some nonempty $S$ and signs $\sigma_k$ the matrix $K(t)=\sum_{k\in S}\sigma_kB_k(t)$ is invertible over $\F((t))$, let $P=\max\bigl(0,-\min_{i,j}\operatorname{ord}_t(K(t)^{-1})_{ij}\bigr)$, $b=\max(1,P-d+1)$ and $D=b+d$. Then $\SW_{p+1}$ has a degree-$D$ border splitting of type $(r,c+p)$ over $\F[t]$. The same holds with the roles of $A_k$ and $B_k$ exchanged.* (Conjugating (1) by $\SW_p$ maps each $A_k\otimes B_k$ to $B_k\otimes A_k$, fixes $t^d\SW_p$ and preserves the number of outer products, so the two cases are equivalent.) Theorem 2 is a border form of [G2, Lem. 4.1]; a lift through an invertible combination of the $A_k$ is considered in [G2, §7], where the condition fails for Singh's tables.

**Corollary 2.1.** *Theorem 2(b) over $\Z$, applied to Green's regular $(8,8)$ clique design [G2, Thm. 10.3 and App. B] with $S=\{0,1\}$ and $\sigma_0=\sigma_1=1$, gives a degree-1 $(8,16)$ border splitting of $\SW_9$ over $\Z[\eps]$ with all coefficients in $\{-1,0,1\}$. Hence $\Pb_{\F}(9)\le24$ and $\gb_{\F,9}(8)\le16$ over every field.*

**Corollary 2.2.** *For every $m\ge1$, Theorem 2(b) over $\Z$ applied to the $\mathfrak{so}(2m)$ splitting of $\SW_{2m}$, with $r=\binom{2m}2$, $c=1$ and $K=J_{2m}=\sum_{i<m}(E_{2i,2i+1}-E_{2i+1,2i})$, gives a degree-1 border splitting of $\SW_{2m+1}$ of type $\bigl(\binom{2m}2,2m+1\bigr)$ over $\Z[\eps]$ with all coefficients in $\{-1,0,1\}$. Hence $\gb_{\F,2m+1}\bigl(\binom{2m}2\bigr)\le 2m+1$ over every field.* For $m\ge3$ this is one less than $2m+2$ [G2, Thm. 4.2]. For $m=2$ the value $\gb_{\F,5}(6)=3$ is already known [G7, Prop. 9.4; Bul26, Thm. 1.2], and the corollary only supplies a degree-1 certificate with coefficients in $\{-1,0,1\}$ for the $(6,5)$ border limit noted in [G2, Rem. 3.2].

**Corollary 2.3.** *Theorem 2(c) applied to Green's degree-3 $(3,6)$ certificate at $N=5$ [G7, Prop. 9.4 and App. A] with $S=\{1,2,3\}$ and all $\sigma_k=1$ gives a degree-5 $(3,11)$ border splitting of $\SW_6$ over $\Z[\tfrac12][t]$. Hence $\gb_{\F,6}(3)\le11$ for every field with $\operatorname{char}\F\ne2$.*

For Theorem 3 work over $\C$. For $n,m\ge1$ let $T_{n,m}=\sum_{a<n,\,b<m}e_a\otimes e_b\otimes e_a\otimes e_b\in\C^n\otimes\C^m\otimes\C^n\otimes\C^m$ and
$$\Phi(n,m;r,s)=\inf\bigl\{\|T_{n,m}-K-Y\|_F:\ \operatorname{rank}K^\times\le r,\ \operatorname{rank}Y^\circ\le s\bigr\}.$$
Put $c^{(t)}_{r,s}=[x^t](1-x)^r(1+x)^s$ and $E(n,m;r)=\max(0,n+m-2-r)+\mathbf 1\bigl[n+m-2-r\ge0\text{ and }c^{(m-1)}_{r,n+m-2-r}\ne0\bigr]$. Define $D(n,m;r)=0$ if $n\le0$ or $m\le0$, and for $n,m\ge1$ let $D(n,m;r)$ be the largest of: $E(n,m;r)$; the values
$$m-\min(k_A,k_B)+D(n-1,\,m-k_A-k_B;\,r)$$
over all $0\le k_A,k_B\le\min(r,m)$ with $(r-k_A)(m-k_A)+(r-k_B)(m-k_B)\le n-1$; and the values
$$n-\min(k_A,k_B)+D(n-k_A-k_B,\,m-1;\,r)$$
over all $0\le k_A,k_B\le\min(r,n)$ with $(r-k_A)(n-k_A)+(r-k_B)(n-k_B)\le m-1$.

**Theorem 3.** *(a) For all $n,m,r\ge1$ and $0\le s<D(n,m;r)$, $\Phi(n,m;r,s)\ge1$. In particular $\gb_{\C,N}(r)\ge D(N,N;r)$, and $\gb_{\C,7}(2)\ge13$, $\gb_{\C,8}(3)\ge12$, $\gb_{\C,9}(3)\ge15$, $\gb_{\C,11}(3)\ge21$, $\gb_{\C,12}(3)\ge25$.*

*(b) (i) For all $N,r\ge1$, $\Phi(N,N;r,s)\ge1$ whenever $s<\lceil(N^2-2r^2+r)/(2r+1)\rceil$; the proof uses only Lemma 3.1 below. (ii) For $r\ge2$ there is an explicit threshold $s_{\mathrm{RD}}(N,r)\le D(N,N;r)$ (given in the proof) with $\liminf_{N\to\infty}s_{\mathrm{RD}}(N,r)/N^2\ge(4r-3)/(2(4r^2-2r-1))$. This constant exceeds $1/(2r+1)$ for $r\ge2$ and $4/(r+2)^2$ for $r\ge4$.*

*(c) For $r\ge2$ and $N\ge2r$, $\Phi(N,N;r,s)\ge1$ for all $s\le 3N-4r-2$. Hence for every odd $r\ge3$ and every $N\ge3r$, $\|T_N-K-Y\|_F\ge1$ for every split of type $(r,2N-2-r)$; the same holds at $N=3r-1$ whenever $c^{(r-1)}_{r,3r-4}\ne0$, which is the case for every odd $r$ with $3\le r\le31$.*

Bulgaru's bound [Bul26, Thm. 1.2] has the larger asymptotic constant $1/(2\lceil r/2\rceil+1)$ but no distance floor. It excludes $(r,2N-2-r)$ for $N\ge3r+6$ (our deduction; Bulgaru does not state this); it does not for odd $r\ge11$ and $N\in[3r,3r+5]$, where $p_+\lfloor N/p_+\rfloor^2=4r+8<5r-2\le2N-2-r$, nor at $N=3r-1$ for odd $r$ with $13\le r\le31$, nor at $N\in\{8,9,13,14\}$ $(r=3)$, $\{18,19,20\}$ $(r=5)$, $\{23,24,25,26\}$ $(r=7)$, $\{28,\dots,32\}$ $(r=9)$. Theorem 3(c) covers these cases.

For Theorem 4 we use Green's incidence framework [G8, §2]. Let $A,B,D\cong\C^n$ $(n\ge3)$ with bases $a_i,b_j,d_k$, $V=A\otimes B\otimes D$, $X=\operatorname{Gr}(r,A\otimes D)\times\operatorname{Gr}(s,A\otimes B)$, and for $x=(E,F)\in X$ let $L(x)=E\boxtimes B+F\otimes D\subseteq V$, where $E\boxtimes B$ is the image of $E\otimes B$ under $A\otimes D\otimes B\cong V$. Let $d$ be the largest value of $\dim L(x)$ on $X$, $U=\{x:\dim L(x)=d\}$, and $H=\operatorname{span}\{a_i\otimes\sum_jb_j\otimes d_j: i<n\}$.

*Definition (following [G8, Def. 2.2]).* A point $x_0\in X$ is *feasible* if there are $x_j\in U$ with $x_j\to x_0$ and $L(x_j)\to W$ in $\operatorname{Gr}(d,V)$ for some $W\supseteq H$; such a sequence is *realizing*.

For partitions $\lambda\vdash r$ and $\mu\vdash s$ in the $n\times n$ square, padded to length $n$, put $E_\lambda=\operatorname{span}\{a_i\otimes d_k:k\ge n-\lambda_i\}$, $F_\mu=\operatorname{span}\{a_i\otimes b_j:j<\mu_i\}$, $x_{\lambda,\mu}=(E_\lambda,F_\mu)$, $W_0=L(x_{\lambda,\mu})$, $h_0=\sum_i\lambda_i\mu_i$ and $m=\#\{i:\lambda_i+\mu_i<n\}$.

**Lemma 4.1.** *(following [G8, Lem. 2.1]) $d\le n(r+s)$, with equality if $\lceil r/n\rceil+\lceil s/n\rceil\le n$.*

**Lemma 4.2.** *(following [G8, Lem. 2.3, Prop. 2.5 and Lem. 6.1]) (i) If $x_j\to x_0$ and $L(x_j)\to W$, then $L(x_0)\subseteq W$. (ii) $\dim W_0=n(r+s)-h_0$ and $\dim(W_0+H)=n(r+s)-h_0+m$. (iii) If $d=n(r+s)$, $h_0=m$ and $x_{\lambda,\mu}$ is feasible with limit $W$, then $W=W_0+H$.*

**Theorem 4.** *Assume $d=n(r+s)$. (a) Suppose $x_{\lambda,\mu}$ satisfies (1) $h_0=m$; (2) $\lambda_0>\lambda_1$ and $\mu_0>\mu_1$; (3) $n-\lambda_i-\mu_i\ge3$ for every $i\ge1$ with $\lambda_i+\mu_i<n$. Then $x_{\lambda,\mu}$ is not feasible.*

*(b) (1) At $(n,r,s)=(5,3,5)$ the fiber $x_{(2,1),(2,1,1,1)}$ is not feasible. (2) For every $n\ge5$ and $(r,s)=(n-2,n)$, the fiber $x_{(2,1^{n-4}),(2,1^{n-2})}$ is not feasible.*

*Remark 4.3.* Theorem 4 and Lemmas 4.1–4.2 are statements about the incidence framework and do not depend on other results. The interpretation for the crossing problem rests on Green's unrefereed preprint [G8, version 2.1]: by [G8, Thm. 2.4], $T_5\in\overline{J_{3,5}(\C)}$ if and only if some $x_{\lambda,\mu}$ at $(5,3,5)$ is feasible, and by [G8, Thm. 5.1] eleven of the $21$ base points are not feasible. With Theorem 4(b)(1), a self-contained proof of the exclusion in [G8r, Stage 1584], the count proved in [G8] and here becomes $12$ of $21$. The nine that remain are the saturated pairs $(111,221)$, $(111,32)$, $(111,311)$ (here $\lambda_0=\lambda_1$, so hypothesis (2) fails) and the six pairs with $h_0>m$. Green's research record also excludes the three saturated pairs, conditionally [G8, §9 and Table 2], leaving six: $\{3,21\}\times\{32,311,221\}$ [G8r, Stage 2252 ledger]. The split $(n-2,n)$ of Theorem 4(b)(2) has total $2n-2$. For even $n$ it is even–even, so $T_n$ is not in the closure by [G4, Cor. 13], and then by [G8, Thm. 2.4] no fiber at $(n,n-2,n)$ is feasible; the new content of Theorem 4(b)(2) is odd $n$, where the split is odd–odd and the Euler class of [G4, Thm. 6] vanishes.

\begin{center}
\footnotesize
\renewcommand{\arraystretch}{1.12}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{3.0cm}>{\raggedright\arraybackslash}p{6.0cm}>{\raggedright\arraybackslash}p{2.6cm}>{\raggedright\arraybackslash}p{3.0cm}@{}}
\toprule
Statement & Uses & Proved in & Checked by\\
\midrule
Theorem 1 & block algebra over $\Z[\eps]$ & §3.1 & check.py, stress.py\\
Theorem 2(a)–(c) & factorization of the cross block & §3.2 & check.py (instances)\\
Corollary 2.1 & Theorem 2(b); design of [G2, App. B] & §3.2 & check.py, stress.py\\
Corollary 2.2 & Theorem 2(b) & §3.2 & check.py, stress.py ($m\le4$)\\
Corollary 2.3 & Theorem 2(c); certificate of [G7, App. A] & §3.2 & check.py, stress.py\\
Lemma 3.1 & Weyl's inequality, Schur complement & §3.3 & paper\\
Lemma 3.2 & Chern classes on $\mathbb P^{n-1}\times\mathbb P^{m-1}$ [MS74]; recurrence of [G4, Lem. 5] & §3.3 & paper\\
Theorem 3(a) & Lemmas 3.1, 3.2; Eagon–Northcott [EN62, BV88]; projective dimension theorem [Har77] & §3.3 & check.py, stress.py (Table 3)\\
Theorem 3(b) & Theorem 3(a); part (i) uses Lemma 3.1 only & §3.3 & check.py (schedules)\\
Theorem 3(c) & Theorem 3(a), Lemma 3.2 & §3.3 & check.py (coefficients)\\
Lemmas 4.1, 4.2 & coordinate subspaces, Grassmannian limits & §3.4 & check.py (dimensions)\\
Theorem 4 & Lemmas 4.1, 4.2; syzygy of [G8, Thm. 4.2] (for (b)(1), as in [G8r, Stage 1584]) & §3.4 & check.py, stress.py\\
\bottomrule
\end{tabular}
\end{center}
\labcap{Table 2.}{Proof map. The programs check the finite identities, tables and coordinate dimensions; they do not check the general arguments.}

# 3. Proofs

## 3.1 Proof of Theorem 1

Write $\Z^6=U\oplus W$ with $U=\Z^2\otimes\Z^2$ (coordinates $0,1,2,3$, index $2a+r$) and $W=\Z^2$ (coordinates $4,5$). Let
$$J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad P_0=\begin{pmatrix}I_2\\0\end{pmatrix},\qquad P_1=\begin{pmatrix}0\\I_2\end{pmatrix}\in\Z^{4\times2},$$
let $N_0,\dots,N_3$ be the matrix units $E_{00},E_{01},E_{10},E_{11}$ of $\Z^{2\times2}$, and $\widetilde N_k=J_2N_k^\top J_2$ (for $N=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$, $\widetilde N=\left(\begin{smallmatrix}-d&b\\c&-a\end{smallmatrix}\right)$). Define, for $k=0,1,2,3$ and $a=0,1$,
$$A_k=\eps\begin{pmatrix}J_2\otimes\widetilde N_k&0\\0&N_k\end{pmatrix},\quad B_k=\begin{pmatrix}(J_2\otimes\widetilde N_k)^\top&0\\0&N_k^\top\end{pmatrix},\qquad A_{4+a}=B_{4+a}=\begin{pmatrix}0&P_a\\ \eps P_a^\top&0\end{pmatrix}.$$
Let $M=\sum_{k=0}^5A_k\otimes B_k$ and $R=\eps\SW_6-M\pmod{\eps^2}$. Decompose $(\Z^6)^{\otimes2}=(U\otimes U)\oplus(W\otimes W)\oplus(U\otimes W)\oplus(W\otimes U)$.

1. *Block $(W\otimes W)\times(W\otimes W)$.* Only the four constant channels contribute, giving $\eps\sum_kN_k\otimes N_k^\top=\eps\SW_2$. So $R=0$ there.
2. *Rows in $U\otimes U$, columns in $(W\otimes W)\oplus(U\otimes U)$.* At order $1$ only the diverging channels contribute, on $(U\otimes U)\times(W\otimes W)$: $-\sum_aP_a\otimes P_a=-\omega_2\otimes I_4$, where $\omega_2=e_0\otimes e_0+e_1\otimes e_1$ and indices are ordered $((a,b),(r,s))$. At order $\eps$, on $(U\otimes U)\times(U\otimes U)$ only the constant channels contribute, $\sum_k(J_2\otimes\widetilde N_k)\otimes(J_2\otimes\widetilde N_k)^\top=(J_2\otimes J_2^\top)\otimes\SW_2$, because $N\mapsto\widetilde N$ permutes the four matrix units up to sign. Entrywise, $\SW_2-J_2\otimes J_2^\top=\omega_2\omega_2^\top$. Hence $R=\eps(\omega_2\omega_2^\top)\otimes\SW_2$ on $(U\otimes U)\times(U\otimes U)$. For $(r,s)\in\{0,1\}^2$ put
$$u^{(r,s)}=e_r\otimes e_s+e_{2+r}\otimes e_{2+s},\qquad v^{(r,s)}=-e_{4+r}\otimes e_{4+s}+\eps\bigl(e_s\otimes e_r+e_{2+s}\otimes e_{2+r}\bigr).$$
Then $\sum_{r,s}u^{(r,s)}v^{(r,s)\top}$ equals $-\omega_2\otimes I_4$ on $(U\otimes U)\times(W\otimes W)$, $\eps(\omega_2\omega_2^\top)\otimes\SW_2$ on $(U\otimes U)\times(U\otimes U)$, and $0$ elsewhere.
3. *Rows and columns in $(U\otimes W)\oplus(W\otimes U)$.* All order-1 entries vanish. At order $\eps$: on $(U\otimes W)\times(W\otimes U)$, $\SW_6-\sum_aP_a\otimes P_a^\top$ has entry $\delta_{a,c}J_2[r,w]J_2[s,w']$ at $((2a+r,4+w),(4+w',2c+s))$; on $(W\otimes U)\times(U\otimes W)$ the entry at $((4+w,2b+r),(2d+s,4+w'))$ is $\delta_{b,d}J_2[r,w]J_2[s,w']$; on $(U\otimes W)\times(U\otimes W)$ the constant channels give $+J_2[a,d]J_2[r,w]J_2[s,w']$, using $\sum_k(\widetilde N_k)_{r,s}(N_k^\top)_{w,w'}=J_2[r,w]J_2[w',s]=-J_2[r,w]J_2[s,w']$; on $(W\otimes U)\times(W\otimes U)$ they give $-J_2[b,c]J_2[r,w]J_2[s,w']$. Grouping the outer indices, the remainder is
$$\begin{pmatrix}I_2&J_2\\-J_2&I_2\end{pmatrix}\otimes\psi\phi^\top=\begin{pmatrix}I_2\\-J_2\end{pmatrix}\begin{pmatrix}I_2&J_2\end{pmatrix}\otimes\psi\phi^\top,$$
since $-J_2^2=I_2$; here $\psi(r,w)=J_2[r,w]$ and $\phi(s,w')=J_2[s,w']$. For $t\in\{0,1\}$ put
$$u_{4+t}=\eps\sum_{r,w}J_2[r,w]\Bigl(e_{2t+r}\otimes e_{4+w}-\sum_bJ_2[b,t]\,e_{4+w}\otimes e_{2b+r}\Bigr),$$
$$v_{4+t}=\sum_{s,w'}J_2[s,w']\Bigl(e_{4+w'}\otimes e_{2t+s}+\sum_dJ_2[t,d]\,e_{2d+s}\otimes e_{4+w'}\Bigr).$$
Then $u_4v_4^\top+u_5v_5^\top$ equals the remainder at order $\eps$ and vanishes at order $1$.
4. *Remaining blocks.* On $(W\otimes W)\times(U\otimes U)$ the diverging channels contribute $\eps^2\sum_aP_a^\top\otimes P_a^\top$; all other cross-sector entries are $0$.

Thus the six Kronecker terms and the six outer products $u^{(r,s)}v^{(r,s)\top}$, $u_{4+t}v_{4+t}^\top$ sum to $\eps\SW_6$ modulo $\eps^2$ over $\Z[\eps]$, with all coefficients in $\{-1,0,1\}$. Reducing modulo the characteristic gives the identity over $\F[\eps]$ for every field. $\square$

## 3.2 Proofs of Theorem 2 and Corollaries 2.1–2.3

*Proof of Theorem 2(a).* Write $R^{p+q}=U\oplus W$ with $\dim U=p$, $\dim W=q$, $r=\max(r_1,r_2)$. Put $a_k=\operatorname{diag}(A_k,\eps A'_k)$, $b_k=\operatorname{diag}(\eps B_k,B'_k)$ for $k\le m$; $a_k=\operatorname{diag}(\eps A_k,0)$, $b_k=\operatorname{diag}(B_k,0)$ for $m<k\le r_1$; and $a_k=\operatorname{diag}(0,\eps A'_k)$, $b_k=\operatorname{diag}(0,B'_k)$ for $m<k\le r_2$. On $U\otimes U$ the remainder $\eps\SW_{p+q}-\sum_ka_k\otimes b_k$ is $\eps E_p$; on $W\otimes W$ it is $\eps E_q$. Identify $W\otimes U$ with $U\otimes W$ by $w\otimes u\mapsto u\otimes w$; then $\SW_{p+q}$ acts on $(U\otimes W)\oplus(W\otimes U)$ as $\begin{pmatrix}0&I\\I&0\end{pmatrix}$ and the remainder is
$$R_{\mathrm{cross}}=\begin{pmatrix}-K_{\mathrm{sh}}&\eps I_{pq}\\\eps I_{pq}&-\eps^2L_{\mathrm{sh}}\end{pmatrix},\qquad L_{\mathrm{sh}}=\textstyle\sum_{k\le m}A'_k\otimes B_k \text{ (after the identification)}.$$
The $pq$ outer products $Y_{\mathrm{cross}}=\begin{pmatrix}-K_{\mathrm{sh}}\\\eps I\end{pmatrix}\begin{pmatrix}I&-\eps K_{\mathrm{sh}}^{-1}\end{pmatrix}$ agree with $R_{\mathrm{cross}}$ modulo $\eps^2$. With $\eps E_p$ and $\eps E_q$ this gives $c_1+c_2+pq$ outer products. $\square$

*Proof of Theorem 2(b).* Write $R^{p+1}=U\oplus W$, $U=R^p$, $W=R$, and pick $k_0\in S$. Put $a_{k_0}=\operatorname{diag}(A_{k_0},\sigma_{k_0}\eps)$, $b_{k_0}=\operatorname{diag}(\eps B_{k_0},\sigma_{k_0})$; $a_k=\operatorname{diag}(A_k,0)$, $b_k=\operatorname{diag}(\eps B_k,\sigma_k)$ for $k\in S$, $k\ne k_0$; and $a_k=\operatorname{diag}(\eps A_k,0)$, $b_k=\operatorname{diag}(B_k,0)$ for $k\notin S$. The remainder $\eps\SW_{p+1}-\sum_ka_k\otimes b_k$ is $\eps E_p=\sum_h(\eps u_h)v_h^\top$ on $U\otimes U$, and $\eps(1-\sigma_{k_0}^2)=0$ on $W\otimes W$. On $(U\otimes W)\oplus(W\otimes U)\cong R^p\oplus R^p$ it is
$$\begin{pmatrix}-K&\eps I_p\\\eps I_p&-\sigma_{k_0}\eps^2B_{k_0}\end{pmatrix}\equiv\begin{pmatrix}-K\\\eps I_p\end{pmatrix}\begin{pmatrix}I_p&-\eps K^{-1}\end{pmatrix}\pmod{\eps^2},$$
a sum of $p$ outer products over $R[\eps]$ because $K^{-1}\in R^{p\times p}$. $\square$

*Proof of Theorem 2(c).* Pick $k_0\in S$ and put $a_{k_0}=\operatorname{diag}(t^bA_{k_0},\sigma_{k_0})$, $b_{k_0}=\operatorname{diag}(B_{k_0},\sigma_{k_0}t^D)$; $a_k=\operatorname{diag}(t^bA_k,\sigma_k)$, $b_k=\operatorname{diag}(B_k,0)$ for $k\in S$, $k\ne k_0$; $a_k=\operatorname{diag}(t^bA_k,0)$, $b_k=\operatorname{diag}(B_k,0)$ for $k\notin S$. Let $R=t^D\SW_{p+1}-\sum_ka_k\otimes b_k$. On $U\otimes U$, $R\equiv t^b\sum_hu_hv_h^\top\pmod{t^{D+1}}$ because $b+d=D$. On $W\otimes W$, $R=t^D-\sigma_{k_0}^2t^D=0$. On $(U\otimes W)\oplus(W\otimes U)$,
$$R_{\mathrm{cross}}=\begin{pmatrix}-\sigma_{k_0}t^{D+b}A_{k_0}&t^DI_p\\t^DI_p&-K(t)\end{pmatrix}\equiv\begin{pmatrix}0&t^DI_p\\t^DI_p&-K(t)\end{pmatrix}\pmod{t^{D+1}},$$
since $b\ge1$. As $D-P=b+d-P\ge1$, every term of the Laurent series $-t^DK(t)^{-1}$ has degree at least $1$; let $Q(t)\in t\,\F[t]^{p\times p}$ be its truncation at degree $D$. Then $Q(t)(-K(t))\equiv t^DI_p$ and $Q(t)\,t^DI_p\equiv0$ modulo $t^{D+1}$, so
$$Y_{\mathrm{cross}}=\begin{pmatrix}Q(t)\\I_p\end{pmatrix}\begin{pmatrix}t^DI_p&-K(t)\end{pmatrix}$$
is a sum of $p$ outer products agreeing with $R_{\mathrm{cross}}$ modulo $t^{D+1}$. $\square$

*Proof of Corollary 2.1.* In [G2, App. B], $a_0=E_{07}-E_{12}-E_{45}+E_{64}$, $a_1=-E_{21}+E_{30}-E_{53}+E_{76}$, $b_k=a_k^\top$ $(0\le k\le7)$, and $E_8=\SW_8-\sum_ka_k\otimes b_k$ is a sum of $8$ rank-one terms with disjoint supports and entries in $\{-1,0,1\}$. The matrix $K=a_0+a_1$ has one entry $\pm1$ in each row and column (rows $0,1,4,6$ go to columns $7,2,5,4$ and rows $2,3,5,7$ to columns $1,0,3,6$), so it is a signed permutation matrix with $K^{-1}=K^\top$. Theorem 2(b) with $R=\Z$, $S=\{0,1\}$, $k_0=0$ gives the claim. $\square$

*Proof of Corollary 2.2.* For $0\le a<b<2m$ let $s_{ab}=E_{ab}-E_{ba}$. Entrywise, $\sum_{a<b}s_{ab}\otimes(-s_{ab})=\SW_{2m}-\omega_{2m}\omega_{2m}^\top$ with $\omega_{2m}=\sum_ie_i\otimes e_i$: the pair $\{i,j\}$ contributes $+1$ at $((i,j),(j,i))$ and $-1$ at $((i,i),(j,j))$ for $i\ne j$, and nothing at $((i,i),(i,i))$. So $r=\binom{2m}2$ and $c=1$. With $S=\{(0,1),(2,3),\dots,(2m-2,2m-1)\}$ and $\sigma=+1$, $K=J_{2m}$ satisfies $K^{-1}=J_{2m}^\top$. Theorem 2(b) over $\Z$ gives the claim. $\square$

*Proof of Corollary 2.3.* For the certificate of [G7, Prop. 9.4 and App. A], $K(t)=B_1+B_2+B_3$ has entries in $\Z[\tfrac12][t]$ and
$$\det K(t)=2t^6(t^3-t^2+1)(4t^3-8t^2-1),$$
checked by Gauss–Jordan inversion over $\Q((t))$ in check.py and by the 120-term Leibniz expansion with the adjugate in stress.py. The factor $(t^3-t^2+1)(4t^3-8t^2-1)$ has constant term $-1$, so $2(t^3-t^2+1)(4t^3-8t^2-1)$ is a unit in $\Z[\tfrac12][[t]]$. Every entry of $\operatorname{adj}K(t)$ is divisible by $t^2$, so $K^{-1}$ has pole order $P=6-2=4$, and every coefficient of $Q(t)$ has denominator dividing $8$. Theorem 2(c) with $d=3$, $P=4$, $b=2$, $D=5$ gives the claim. $\square$

## 3.3 Proof of Theorem 3

**Lemma 3.1.** *(projected pivot; following [G7, Lem. 5.4]) Let $0\le p\le s$, $M\in\C^{d_1\times d_2}$, and let $\C^{d_1}=R\oplus X$, $\C^{d_2}=R'\oplus X'$ be orthogonal decompositions with $\dim R=\dim R'=p$. Suppose $M[R,X']=0$, $M[X,R']=0$, $\sigma_{\min}(M[R,R'])\ge\mu>0$ and $\operatorname{dist}_F(M[X,X'],\{\operatorname{rank}\le s-p\})\ge f\ge0$. Then $\operatorname{dist}_F(M,\{\operatorname{rank}\le s\})\ge\min(\mu,f)$.*

*Proof.* For $p=0$ there is nothing to prove. Let $p\ge1$, $m_0=\min(\mu,f)$, and suppose $\operatorname{rank}Y\le s$ with $E=Y-M$, $\|E\|_F<m_0$. Put $x=\|E[R,R']\|_F$, $u=\|E[X,R']\|_F$, $v=\|E[R,X']\|_F$, $y=\|E[X,X']\|_F$; then $x,y<m_0$. By Weyl's inequality $P_Y=Y[R,R']$ has $\sigma_{\min}(P_Y)\ge\mu-x>0$, so it is invertible and the Schur complement $S_Y=Y[X,X']-Y[X,R']P_Y^{-1}Y[R,X']$ has rank $\operatorname{rank}Y-p\le s-p$. Since $Y[X,R']=E[X,R']$ and $Y[R,X']=E[R,X']$,
$$f\le\|M[X,X']-S_Y\|_F=\|E[X,R']P_Y^{-1}E[R,X']-E[X,X']\|_F\le y+\frac{uv}{\mu-x}.$$
Hence $uv\ge(m_0-x)(m_0-y)>0$ and $\|E\|_F^2\ge x^2+y^2+2uv\ge m_0^2+(x+y-m_0)^2\ge m_0^2$, a contradiction. $\square$

**Lemma 3.2.** *(Euler-class floor; following [G4, Thm. 6] and [G7, Prop. 3.3]) Let $n,m\ge1$, $r,s\ge0$. If $r+s\le n+m-3$, or if $r+s=n+m-2$ and $c^{(m-1)}_{r,s}\ne0$, then $\Phi(n,m;r,s)\ge1$.*

*Proof.* Let $\operatorname{rank}K^\times\le r$ and $\operatorname{rank}Y^\circ\le s$, and write
$$K[a,b,c,d]=\sum_{i=1}^{r}A_i[a,d]\,B_i[c,b],\qquad Y[a,b,c,d]=\sum_{h=1}^{s}X_h[a,b]\,Z_h[c,d]\qquad(A_i,B_i,X_h,Z_h\in\C^{n\times m}).$$
For $u\in\C^n$, $v\in\C^m$ let $w=u\otimes v\otimes\bar u\otimes\bar v$ and use the Hermitian pairing $\langle Z,w\rangle=\sum Z[a,b,c,d]\,\overline{w[a,b,c,d]}=\sum Z[a,b,c,d]\,\bar u_a\bar v_bu_cv_d$. Then
$$\langle T_{n,m},w\rangle=\|u\|^2\|v\|^2,\qquad\langle Y,w\rangle=\sum_h(\bar u^\top X_h\bar v)(u^\top Z_hv),\qquad\langle K,w\rangle=\sum_i(\bar u^\top A_iv)(u^\top B_i\bar v).$$
Let $\mathbb P=\mathbb P^{n-1}\times\mathbb P^{m-1}$, with $H^*(\mathbb P;\Z)=\Z[\alpha,\beta]/(\alpha^n,\beta^m)$, where $\alpha,\beta$ are the first Chern classes of $\mathcal O(1)$ pulled back from the two factors. The map $(u,v)\mapsto u^\top Z_hv$ is bilinear, hence a section of $\mathcal L=\mathcal O(1)\boxtimes\mathcal O(1)$, with $c_1(\mathcal L)=\alpha+\beta$. The map $(u,v)\mapsto u^\top B_i\bar v$ is linear in $u$ and conjugate-linear in $v$, hence a continuous section of $\mathcal L'=\mathcal O(1)\boxtimes\overline{\mathcal O(1)}$; a conjugate line bundle has the negative first Chern class, so $c_1(\mathcal L')=\alpha-\beta$. Together these give a continuous section of $\mathcal E=\mathcal L^{\oplus s}\oplus\mathcal L'^{\oplus r}$, a complex bundle of rank $r+s$ whose top Chern class is, by the Whitney sum formula,
$$e(\mathcal E)=(\alpha+\beta)^s(\alpha-\beta)^r=\sum_{t=0}^{r+s}c^{(t)}_{r,s}\,\alpha^{r+s-t}\beta^t .$$
This class is nonzero exactly when $c^{(t)}_{r,s}\ne0$ for some $t$ with $\max(0,r+s-n+1)\le t\le\min(m-1,r+s)$. From $(1-x^2)f'=\bigl((s-r)-(r+s)x\bigr)f$ for $f=(1-x)^r(1+x)^s$ one gets $(t+1)c_{t+1}=(s-r)c_t-(r+s-t+1)c_{t-1}$ [G4, Lem. 5], so two consecutive coefficients never both vanish (descending would give $c_0=0$, but $c_0=1$). If $r+s\le n+m-3$: for $n=1$ the window is $\{r+s\}$ and $c^{(r+s)}_{r,s}=(-1)^r$; if $m=1$ or $r+s\le n-1$ the window contains $t=0$; otherwise the window $[r+s-n+1,\min(m-1,r+s)]$ has at least two elements. If $r+s=n+m-2$ the window is $\{m-1\}$. In all cases $e(\mathcal E)\ne0$.

If the section vanished nowhere, the Euler class of the underlying oriented real bundle, which equals the top Chern class, would vanish [MS74, §§9 and 14] (as cited in [G7]). So there are unit vectors $u,v$ with $u^\top Z_hv=0$ and $u^\top B_i\bar v=0$ for all $h,i$. Then $\langle T_{n,m}-K-Y,w\rangle=1$ and $\|w\|_F=1$, and the Cauchy–Schwarz inequality gives $\|T_{n,m}-K-Y\|_F\ge1$. $\square$

*Proof of Theorem 3(a).* Induct on $n+m$. Lemma 3.2 gives $\Phi(n,m;r,s)\ge1$ for $s<E(n,m;r)$. Let $k_A,k_B\le\min(r,m)$ with $c_A+c_B\le n-1$, where $c_A=(r-k_A)(m-k_A)$, $c_B=(r-k_B)(m-k_B)$. Write $K^\times=\sum_{i=1}^r\operatorname{vec}(A_i)\operatorname{vec}(B_i)^\top$ with $A_i,B_i\in\C^{n\times m}$.

*Step 1 (a pivot vector).* For $v\in\C^n$ let $M_A(v)=[A_1^\top v\mid\cdots\mid A_r^\top v]$ and $\widetilde M_B(v)=[\overline{B_1}^\top v\mid\cdots\mid\overline{B_r}^\top v]$, $m\times r$ matrices of linear forms. Let $D_A=\{[v]:\operatorname{rank}M_A(v)\le k_A\}$ and $D_B=\{[v]:\operatorname{rank}\widetilde M_B(v)\le k_B\}$ in $\mathbb P^{n-1}$. If $k_A=\min(r,m)$ then $c_A=0$ and $D_A=\mathbb P^{n-1}$. Otherwise the ideal $I_A$ of $(k_A+1)$-minors is generated in degree $k_A+1\ge1$, and by the Eagon–Northcott height bound (the ideal of $(t+1)$-minors of a $p\times q$ matrix of linear forms has every minimal prime of height at most $(p-t)(q-t)$ [EN62]; see [BV88]) every minimal prime $\mathfrak p\supseteq I_A$ has height at most $c_A\le n-1<n$; so $\mathfrak p$ is properly contained in the irrelevant ideal and $Z_A=V(\mathfrak p)\subseteq D_A$ is a nonempty projective variety of dimension at least $n-1-c_A$. Likewise there is $Z_B\subseteq D_B$ of dimension at least $n-1-c_B$. Since $\dim Z_A+\dim Z_B\ge n-1$, the projective dimension theorem (two projective varieties in $\mathbb P^{n-1}$ whose dimensions sum to at least $n-1$ meet [Har77]) gives a unit $v_0$ with $[v_0]\in Z_A\cap Z_B$. With $M_B(v_0)=\overline{\widetilde M_B(v_0)}=[B_1^\top\bar v_0\mid\cdots\mid B_r^\top\bar v_0]$, we have $\operatorname{rank}M_A(v_0)\le k_A$ and $\operatorname{rank}M_B(v_0)\le k_B$.

*Step 2 (rotation and compression).* Choose $U\in U(n)$ with $0$-th row $v_0^\top$. The map $U\otimes I\otimes\overline U\otimes I$ fixes $T_{n,m}$, preserves both ranks and the Frobenius norm, and sends $A_i\mapsto UA_i$, $B_i\mapsto\overline UB_i$; row $0$ of $UA_i$ is $v_0^\top A_i$ and row $0$ of $\overline UB_i$ is $v_0^*B_i$. Let $M=(T_{n,m}-K')^\circ$. The block $M_{00}=I_m-K'_{00}$ has $(K'_{00})_{bd}=(M_B(v_0)M_A(v_0)^\top)_{bd}$, so $\operatorname{rank}K'_{00}\le\min(k_A,k_B)$. With $p=m-\min(k_A,k_B)$, $I_m-K'_{00}$ is the identity on a $p$-dimensional subspace, so $\sigma_p(I_m-K'_{00})\ge1$. Let $R$, $R'$ be spanned by $e_0\otimes\ell_t$, $e_0\otimes r_t$ $(t\le p)$ for the top $p$ left and right singular vectors. Let $W_{\mathrm{ext}}=\ker M_A(v_0)^\top\cap\ker M_B(v_0)^*$, of dimension at least $m'=\max(0,m-k_A-k_B)$. If $s<p$, compressing to $R\times R'$ gives distance at least $\sqrt{p-s}\ge1$. If $s\ge p$ and $m'>0$, take an orthonormal $w_1,\dots,w_{m'}\in W_{\mathrm{ext}}$ and $X=X'=\operatorname{span}\{e_{a'}\otimes w_\alpha:1\le a'\le n-1\}$. Then $M[R,X']=0$ because $w_\alpha\in\ker M_A(v_0)^\top$, $M[X,R']=0$ because $w_\alpha\in\ker M_B(v_0)^*$, and on $X\times X'$, $T^\circ_{n,m}$ compresses to $T^\circ_{n-1,m'}$ and $K'^\circ$ to $\widetilde K^\circ$ with $\operatorname{rank}\widetilde K^\times\le r$. Compression does not increase rank or Frobenius norm, so Lemma 3.1 gives
$$\operatorname{dist}_F\bigl(T_{n,m}-K,\{\operatorname{rank}^\circ\le s\}\bigr)\ge\min\bigl(1,\Phi(n-1,m';r,s-p)\bigr).$$
For $p\le s<p+D(n-1,m';r)$ we have $n-1,m'\ge1$ and $0\le s-p<D(n-1,m';r)$, so induction gives $\Phi(n,m;r,s)\ge1$. Exchanging the roles of the two pairs of factors gives the second branch. Evaluating the recursion gives Table 3. $\square$

*Proof of Theorem 3(b).* (i) Take $(k_A,k_B)=(r,r)$; then $c_A=c_B=0$ and any unit $v_0$ works, so no height bound is used. A side-$A$ step maps $(n,m)\mapsto(n-1,m-2r)$ with gain $m-r$, a side-$B$ step maps $(n,m)\mapsto(n-2r,m-1)$ with gain $n-r$. Write $N=(2r+1)t+q$ with $0\le q\le2r$; put $u=t$ if $q\le r$ and $u=t+1$ otherwise. Do $t$ side-$A$ steps, then $u$ side-$B$ steps. After phase 1, $n_1=N-t$, $m_1=t+q\ge u$, and every phase-1 step had $m\ge2r$; the gain is $P_1=t(N-rt)$. In phase 2, $n\ge2r+q\ge2r$ at each step if $q\le r$; if $q\ge r+1$, $n\ge q>r$ at the last step and $n>2r$ before; the gain is $P_2=u(N-t-ru)$. If $q\le r$, $(2r+1)(P_1+P_2)=N^2-q^2\ge N^2-r^2$. If $r+1\le q\le2r$, $(2r+1)(P_1+P_2)=N^2-h(q)$ with $h(q)=q^2-(2r+1)q+r(2r+1)$, convex and symmetric about $r+\tfrac12$, so $h(q)\le h(2r)=2r^2-r$. In both cases $(2r+1)(P_1+P_2)\ge N^2-2r^2+r$, and $D(N,N;r)\ge P_1+P_2$.

(ii) Let $r\ge2$, $t=\bigl\lfloor\frac{2r-1}{4r^2-2r-1}N\bigr\rfloor$. Do $t$ side-$A$ steps with $(k_A,k_B)=(r-1,r)$ and then $u=\lfloor(N-t)/(2r)\rfloor$ side-$B$ steps with $(r,r)$. At step $j<t$, $(n_j,m_j)=(N-j,N-(2r-1)j)$; the condition for $(r-1,r)$ is $m_j-r+1\le n_j-1$, true since $m_j-n_j\le0\le r-2$; and $m_t\ge\frac{2r-2}{4r^2-2r-1}N\ge0$, so $m_j\ge2r-1$ for $j<t$. After phase 1, $2rm_t-n_t=(2r-1)N-(4r^2-2r-1)t\ge0$, so $m_t\ge u$ and all phase-2 steps are valid. The total gain is
$$s_{\mathrm{RD}}(N,r)=t\Bigl(N-(r-1)-\frac{(2r-1)(t-1)}2\Bigr)+u(N-t-ru)\le D(N,N;r).$$
With $\alpha=\frac{2r-1}{4r^2-2r-1}$, $t=\alpha N+O(1)$ and $u=\frac{1-\alpha}{2r}N+O(1)$, so $\liminf s_{\mathrm{RD}}/N^2\ge\alpha-\frac{2r-1}2\alpha^2+\frac{(1-\alpha)^2}{4r}=\frac{4r-3}{2(4r^2-2r-1)}$. Finally $(4r-3)(2r+1)-2(4r^2-2r-1)=2r-1>0$, and $(4r-3)(r+2)^2-8(4r^2-2r-1)=4r^3-19r^2+20r-4$, which is $28$ at $r=4$ and positive for $r\ge5$. $\square$

*Proof of Theorem 3(c).* For $r\ge2$, $N\ge2r$, take one side-$A$ step with $(k_A,k_B)=(r-1,r)$; it is valid since $N-r+1\le N-1$. Then $p=N-r+1$, $n'=N-1$, $m'=N-2r+1\ge1$. If $s<p$, Step 2 gives $\Phi\ge1$. If $s\ge p$, put $s'=s-p$; Lemma 3.2 gives $\Phi(n',m';r,s')\ge1$ when $r+s'\le n'+m'-3$, that is, $s\le3N-4r-2$. For $N\ge3r$, $3N-4r-2\ge2N-2-r$. At $N=3r-1$ and $s=5r-4$: $n'=3r-2$, $m'=r$, $s'=3r-4$ and $r+s'=n'+m'-2$, so Lemma 3.2 applies when $c^{(r-1)}_{r,3r-4}\ne0$; exact evaluation gives a nonzero value for every odd $3\le r\le31$ (for example $c^{(2)}_{3,5}=-2$, $c^{(4)}_{5,11}=-50$). For odd $r\ge11$ and $N\in[3r,3r+5]$, $2(r+2)<3r\le N<3(r+2)$ gives $\lfloor N/(r+2)\rfloor=2$ and $p_+\lfloor N/p_+\rfloor^2=4r+8<5r-2\le2N-2-r$; at $N=3r-1$ and odd $r\ge13$, $4r+8<5r-4$. $\square$

\begin{center}
\footnotesize
\renewcommand{\arraystretch}{1.08}
\begin{tabular}{@{}rcccc@{}}
\toprule
$N$ & $r=1$: $D$ / earlier & $r=2$: $D$ / earlier (G, B) & $r=3$: $D$ / earlier (G, B) & $r=4$: $D$ / earlier (G, B)\\
\midrule
3 & 3 / 3 & 3 / 3 (3, 3) & 1 / 1 (1, 0) & 1 / 1 (1, 0)\\
4 & 6 / 6 & 5 / 5 (5, 3) & 3 / 3 (3, 0) & 3 / 3 (3, 0)\\
5 & 10 / 10 & 7 / 8 (7, 8) & 5 / 5 (5, 5) & 5 / 5 (5, 5)\\
6 & 15 / 15 & 10 / 12 (9, 12) & 7 / 7 (7, 5) & 7 / 7 (7, 5)\\
7 & 21 / 21 & \textbf{13} / 12 (12, 12) & 9 / 9 (9, 5) & 9 / 9 (9, 5)\\
8 & 28 / 28 & 16 / 16 (16, 12) & \textbf{12} / 11 (11, 5) & 11 / 11 (11, 5)\\
9 & 36 / 36 & 20 / 27 (20, 27) & \textbf{15} / 13 (13, 5) & 13 / 13 (13, 5)\\
10 & 45 / 45 & 25 / 27 (25, 27) & 18 / 20 (16, 20) & 15 / 20 (15, 20)\\
11 & 55 / 55 & 30 / 30 (30, 27) & \textbf{21} / 20 (17, 20) & 17 / 20 (17, 20)\\
12 & 66 / 66 & 35 / 48 (36, 48) & \textbf{25} / 20 (19, 20) & 20 / 20 (19, 20)\\
\bottomrule
\end{tabular}
\end{center}
\labcap{Table 3.}{The values $D(N,N;r)$ of Theorem 3(a) (lower bounds on $\gb_{\C,N}(r)$ with $\Phi\ge1$), against $\max(\mathrm G,\mathrm B)$. G is the strongest unconditional bound of [G4]: $\binom N2$ for $r=1$; $\max(\lfloor N^2/4\rfloor,2N-3)$ for $r=2$; $2N-5$ for $r=3$, with $16$ at $(10,3)$ from $n_{10,4,4,3}=9900\ne0$; $2N-5$ for $r=4$ [G4, Cor. 7], and $1$ at $(3,4)$ from [G4, Thm. 6]. B is Bulgaru's bound $p_+\lfloor N/p_+\rfloor^2$ together with $\gb_{K,5}(2)\ge8$ [Bul26, Thm. 1.2]; B omits Bulgaru's parity bound $\gb_{K,N}(2a)\ge 2N-1-2a$ because G already contains it, so $\max(\mathrm G,\mathrm B)$ is unaffected. Bold entries exceed $\max(\mathrm G,\mathrm B)$. All $40$ values of $D$ are computed by both programs.}

## 3.4 Proofs of Lemmas 4.1, 4.2 and Theorem 4

*Proof of Lemma 4.1.* $\dim E\boxtimes B=nr$ and $\dim F\otimes D=ns$, so $d\le n(r+s)$. If $\lceil r/n\rceil+\lceil s/n\rceil\le n$, choose $E$ spanned by $r$ coordinate vectors $a_i\otimes d_k$ with $i$ in a set $I_E$ of $\lceil r/n\rceil$ rows, and $F$ spanned by $s$ coordinate vectors $a_i\otimes b_j$ with $i$ in a disjoint set $I_F$ of $\lceil s/n\rceil$ rows. Then $E\boxtimes B$ and $F\otimes D$ are coordinate subspaces of $V$ supported in the disjoint row sets $I_E$ and $I_F$, so their sum is direct and $\dim L(E,F)=n(r+s)$. (For $(n,r,s)=(5,3,5)$ and $(n,n-2,n)$, $5\le n\le9$, check.py computes these ranks exactly.) $\square$

*Proof of Lemma 4.2.* (i) Let $x_j=(E_j,F_j)\to(E_0,F_0)$. For $e\in E_0$ there are $e_j\in E_j$ with $e_j\to e$; then $e_j\boxtimes b\in L(x_j)$ tends to $e\boxtimes b$, which therefore lies in $W$. The same holds for $F_0\otimes D$, so $L(x_0)\subseteq W$.

(ii) $E_\lambda\boxtimes B$ and $F_\mu\otimes D$ are the coordinate subspaces on $\{(i,j,k):k\ge n-\lambda_i\}$ and $\{(i,j,k):j<\mu_i\}$, of sizes $nr$ and $ns$; in row $i$ they share $\lambda_i\mu_i$ coordinates. So $W_0$ is the coordinate subspace on $\Sigma_0=\{(i,j,k):k\ge n-\lambda_i\text{ or }j<\mu_i\}$ and $\dim W_0=|\Sigma_0|=n(r+s)-h_0$. Let $V_1$ be the coordinate subspace on the complement of $\Sigma_0$ and $\tilde h_i\in V_1$ the projection of $a_i\otimes\sum_jb_j\otimes d_j$; it has entries $1$ at $(i,j,j)$ for $\mu_i\le j<n-\lambda_i$ and $0$ elsewhere. So $\tilde h_i\ne0$ exactly when $\lambda_i+\mu_i<n$, and in block $i$ it is a diagonal matrix of rank $n-\lambda_i-\mu_i$. The nonzero $\tilde h_i$ lie in distinct rows, hence are independent, and $W_0+H=W_0\oplus H_1$ with $H_1=\operatorname{span}\{\tilde h_i\}$ of dimension $m$.

(iii) A realizing sequence has $W\supseteq H$ and, by (i), $W\supseteq W_0$. Since $\dim W=d=n(r+s)=\dim(W_0+H)$ when $h_0=m$, $W=W_0+H$. $\square$

*Proof of Theorem 4(a).* Suppose $x_j=(E_j,F_j)\in U$ is realizing for $x_{\lambda,\mu}$, with limit $W$. By Lemma 4.2(iii), $W=W_0\oplus H_1$; since $W_0$ is the coordinate subspace on $\Sigma_0$ and $H_1\subseteq V_1$, $W\cap V_1=H_1$. Let $\rho:V\to\C^{\Sigma_0}$ be restriction of coordinates, so $V_1=\ker\rho$. Since $W\supseteq W_0$, $\rho|_W$ is onto; surjectivity is an open condition on $\operatorname{Gr}(d,V)$, so $\rho|_{L(x_j)}$ is onto for large $j$, and $K_j=L(x_j)\cap V_1$ has dimension $d-|\Sigma_0|=h_0$. Any limit of a subsequence of $(K_j)$ in the compact Grassmannian $\operatorname{Gr}(h_0,V_1)$ lies in $W\cap V_1=H_1$, which has dimension $h_0=m$; hence $K_j\to H_1$. (This extends [G8, Lem. 6.1] from $n=5$ to all $n$.)

Since $\lambda_0>\lambda_1\ge0$ and $\mu_0>\mu_1\ge0$, put $k_0=n-\lambda_0$ and $j_0=\mu_0-1$. Then $(0,k_0)$ is a pivot cell of $E_\lambda$ with $k_0<n-\lambda_i$ for all $i\ge1$, and $(0,j_0)$ is a pivot cell of $F_\mu$ with $j_0\ge\mu_i$ for all $i\ge1$. Since $E_j\to E_\lambda$, projection of $E_j$ to the pivot coordinates of $E_\lambda$ is an isomorphism for large $j$, so $E_j$ has a unique vector $\epsilon$ with $\epsilon(0,k_0)=1$ and $\epsilon=0$ at the other pivot cells $(i',k')$, $k'\ge n-\lambda_{i'}$. Likewise $F_j$ has a unique $\zeta$ with $\zeta(0,j_0)=1$ and $\zeta=0$ at the other pivot cells $(i',j')$, $j'<\mu_{i'}$. Following the construction of [G8, Thm. 4.2, eq. (9)], let $\nu_i=\epsilon(i,\cdot)^\top$, $\xi_i=\zeta(i,\cdot)^\top\in\C^n$ and
$$\sigma_j=-\epsilon\boxtimes\xi_0+\zeta\otimes\nu_0\in L(x_j).$$

1. *$\sigma_j\ne0$.* As $\dim L(x_j)=n(r+s)=\dim(E_j\boxtimes B)+\dim(F_j\otimes D)$, the sum is direct. Since $\epsilon\ne0$ and $\xi_0(j_0)=1$, the component $-\epsilon\boxtimes\xi_0$ is nonzero.
2. *Blocks.* The $n\times n$ block of $\sigma_j$ in row $i$ is $\sigma_j^{(i)}=\xi_i\nu_0^\top-\xi_0\nu_i^\top$. It has rank at most $2$, and $\sigma_j^{(0)}=0$.
3. *$\sigma_j\in K_j$.* Let $(i,j',k')\in\Sigma_0$ with $i\ge1$. If $j'<\mu_i$, then $j'<\mu_i\le\mu_1\le j_0<\mu_0$, so $(i,j')$ and $(0,j')$ are pivot cells of $F_\mu$ other than $(0,j_0)$; thus $\xi_i(j')=\xi_0(j')=0$ and $\sigma_j^{(i)}(j',k')=0$. If $k'\ge n-\lambda_i$, then $k'\ge n-\lambda_1>k_0$, so $(i,k')$ and $(0,k')$ are pivot cells of $E_\lambda$ other than $(0,k_0)$; thus $\nu_i(k')=\nu_0(k')=0$. With $\sigma_j^{(0)}=0$ this gives $\rho(\sigma_j)=0$.
4. *Limit.* Let $\hat{\sigma}_j=\sigma_j/\|\sigma_j\|\in K_j$ and pass to a subsequence with $\hat{\sigma}_j\to\hat{\sigma}_\infty$. Since $K_j\to H_1$, $\hat{\sigma}_\infty=\sum_{i:\lambda_i+\mu_i<n}c_i\tilde h_i$ with $\|\hat{\sigma}_\infty\|=1$. Block $0$ of $\hat{\sigma}_\infty$ is $0$, so $c_0=0$ if $\lambda_0+\mu_0<n$. For $i\ge1$ with $\lambda_i+\mu_i<n$, block $i$ of $\hat{\sigma}_\infty$ is $c_i\tilde h_i^{(i)}$, a limit of matrices of rank at most $2$; since the vanishing of all $3\times3$ minors is a closed condition, it has rank at most $2$, while $\tilde h_i^{(i)}$ has rank $n-\lambda_i-\mu_i\ge3$ by hypothesis (3). So $c_i=0$ for all $i$ and $\hat{\sigma}_\infty=0$, a contradiction. $\square$

*Proof of Theorem 4(b).* (1) $n=5$, $\lambda=(2,1,0,0,0)$, $\mu=(2,1,1,1,0)$: $\lceil3/5\rceil+\lceil5/5\rceil=2\le5$, so $d=40=n(r+s)$ by Lemma 4.1; $h_0=4+1=5=m$; $\lambda_0>\lambda_1$, $\mu_0>\mu_1$; and $5-\lambda_i-\mu_i=3,4,4,5$ for $i=1,2,3,4$. Apply part (a). This is the exclusion of [G8r, Stage 1584], whose pivots $I=\{3\}$, $J=\{1\}$ are $k_0=3$ and $j_0=1$ here. (2) For $n\ge5$, $r=n-2$, $s=n$, $\lambda=(2,1^{n-4},0,0,0)$, $\mu=(2,1^{n-2},0)$: $\lceil r/n\rceil+\lceil s/n\rceil=2\le n$ gives $d=2n(n-1)$; $h_0=4+(n-4)=n$ and $m=n$, since $\lambda_0+\mu_0=4<n$ and $\lambda_i+\mu_i\le2<n$ for $i\ge1$; $\lambda_0=\mu_0=2>1=\lambda_1=\mu_1$; and $n-\lambda_i-\mu_i\ge n-2\ge3$ for $i\ge1$. Apply part (a). $\square$

# 4. Verification

The archive contains two programs in `verify/` that use only the Python standard library and exact integer and rational arithmetic. They share no code, and each refuses to run under `python3 -O`. From the unzipped archive:

```
cd verify
python3 -I -B check.py            # about 0.5 s
python3 -I -B check.py --base     # under 0.1 s
python3 -I -B check.py --mutate   # under 0.1 s
python3 -I -B stress.py           # about 0.3 s
```

Times are for one core of an Apple M5 Max with Python 3.15.3. The four runs end with lines that begin, in order, with

```
[EXACT_VERIFICATION_OK]      (check.py)
[BASE_CONTROL_OK]            (check.py --base)
[ALL_5_MUTATIONS_REJECTED]   (check.py --mutate)
[ALL_STRESS_TESTS_OK]        (stress.py)
```

Each is printed only after all assertions of that run have passed; the full lines are in the archive's README.

*check.py* verifies all $1{,}296$ entries of the identities of Theorem 1 and Corollary 2.3, all $6{,}561$ entries of Corollary 2.1, all $(2m+1)^4$ entries of Corollary 2.2 for $1\le m\le4$, with coefficient sets and denominators and separate checks over $\F_2[\eps]$; the construction of Theorem 2(a) on $(p,q)\in\{(2,2),(2,3)\}$ and on a non-commuting instance with $(p,q,r_1,r_2)=(2,3,2,3)$; the schedules of Theorem 3(b) for $1\le r\le25$, $1\le N\le120$ (part (i)) and $2\le r\le50$, $1\le N\le80$ (part (ii)); the $40$ cells of Table 3 and their comparison with G and B; $c^{(r-1)}_{r,3r-4}$ for odd $3\le r\le31$ and the strip where Bulgaru's bound does not apply; for Theorem 4, the exact dimensions of $W_0$ and $W_0+H$ for all $21$ pairs at $(5,3,5)$ (exactly four are saturated, and only $x_{(2,1),(2,1,1,1)}$ satisfies the hypotheses of Theorem 4(a)), the coordinate ranks of Lemma 4.1, and, at a rational point for $n\in\{5,7,9\}$, that the syzygy vanishes on $\Sigma_0$ and on block $0$ and that every $3\times3$ minor of blocks $1,\dots,n-1$ vanishes. `--base` checks small cases with known answers, and `--mutate` checks that 5 corrupted inputs (one per theorem and one for Lemma 4.1) are rejected.

*stress.py* recomputes the identities of Theorem 1 and Corollaries 2.1–2.2 by matrix-free evaluation on all basis vectors over $\Z[\eps]$ and $\F_p[\eps]$ for $p\in\{2,3,5,7\}$, from separately transcribed factor lists; recomputes $\det K(t)$ and $\operatorname{adj}K(t)$ for Corollary 2.3 by the Leibniz formula and checks the $(3,11)$ identity modulo $t^6$; recomputes Table 3 by an unpruned top-down recursion over all pairs $(k_A,k_B)$; repeats the Theorem 4 checks at $20$ rational points for each $n\in\{5,6,7,8,9\}$; confirms that the syzygy leaves $\Sigma_0$ at the pair $(111,221)$, where hypothesis (2) fails; rejects 7 corrupted inputs; and confirms the `-O` refusal of both programs.

Neither program checks the general arguments of Theorems 2, 3 and 4; these are proved in Section 3. Figure 1 is regenerated by `python3 make_figure.py` in `paper/figures/` (about 3 s), which also recomputes the $r\le4$ rows of Table 3. The archive's `logs/` hold the output of a run from a fresh unzip.

# 5. Scope and limits

* *Open cases.* $\Pb_{\C}(5)\in\{8,9\}$, $\Pb_{\C}(6)\in[10,12]$, $\Pb_{\C}(7)\in[12,16]$, $\Pb_{\C}(8)\in[14,16]$ and $\Pb_{\C}(9)\in[16,24]$ remain open. Theorem 4 does not apply to the three saturated pairs $(111,221)$, $(111,32)$, $(111,311)$ or to the six pairs with $h_0>m$. Green's research record also excludes the three saturated pairs, conditionally [G8, §9 and Table 2], leaving six.
* *Fields.* Theorem 1 and Corollaries 2.1 and 2.2 hold over every field; Corollary 2.3 needs $\operatorname{char}\F\ne2$; Theorems 3 and 4 are over $\C$.
* *Asymptotics.* Bulgaru's algebraic constant $1/(2\lceil r/2\rceil+1)$ [Bul26, Thm. 1.2] exceeds the constants of Theorem 3(b) for $r\ge2$; what Theorem 3 adds is the distance floor $\Phi\ge1$ and the elementary proof of part (b)(i). Neither result improves $\Pb_{\C}(N)\ge2N-2$ when $r$ grows with $N$. Conditionally on [OAI26], the crossing rank grows as $N^{\sqrt2+o(1)}$ [Peng26, Cor. 2], and so does its border version (by our deduction from [OAI26, Cor. 6.2] and [Peng26, Cor. 2]; see Section 1).
* *Theorem 3(c) at $N=3r-1$.* This case is proved for odd $r\le31$ only, by exact evaluation of $c^{(r-1)}_{r,3r-4}$.
* *Results of other authors used.* (1) The $(8,8)$ design of [G2, App. B] and the $(3,6)$ certificate of [G7, App. A] are inputs to Corollaries 2.1 and 2.3; both are rechecked by the programs, so the corollaries do not depend on the correctness of those preprints. (2) Remark 4.3 (the count $12$ of $21$ and its meaning for $T_5\in\overline{J_{3,5}(\C)}$) rests on [G8, Thm. 2.4 and Thm. 5.1], version 2.1, an unrefereed preprint; Theorem 4 itself does not. (3) The comparisons in Tables 1 and 3 use [G2, G4, G7, G8, G8r, Bul26], all unrefereed preprints or research records, read in the versions listed in the references; the numerical evidence of [G8n] and [G2, §8] is cited for context and is not used in any proof. (4) Theorem 3 uses textbook results: the Eagon–Northcott height bound [EN62; BV88], the projective dimension theorem [Har77], and properties of Chern and Euler classes [MS74] (as cited in [G7]).
* *Sources not read in full by us.* [Nas20], [KKL11], [EN62], [MS74], [G1] and [Sin26] are cited through the statements quoted in [G2, G4, G7, G8]; [BV88] and [Har77] are cited for standard textbook results, stated in words, without theorem numbers, because we could not check the numbering in these books.
* *Status of the proofs.* The arguments for Theorems 2, 3 and 4 and Lemmas 3.1, 3.2, 4.1 and 4.2 are on paper. They were read by AI referees and have not been formalised in Lean or peer reviewed. The finite claims are checked by two independent exact programs.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[BV88] W. Bruns and U. Vetter, *Determinantal Rings*, Lecture Notes in Mathematics 1327, Springer, 1988.

[Bul26] C. Bulgaru, *Rank Costs of the Tensor Swap and Its Secant Loci*, Hexagon preprint 2612.00814v4, December 2026, <https://hexagonmath.org/2612.00814v4>; verification archive on Zenodo, doi:10.5281/zenodo.24976756 (version 6.0.0: doi:10.5281/zenodo.25471508).

[EN62] J. A. Eagon and D. G. Northcott, *Ideals defined by matrices and a certain complex associated with them*, Proc. Roy. Soc. London Ser. A 269 (1962), 188–204.

[G1] E. Green, *Splitting the swap: structural lower bounds for Naslund's crossing problem, and P(5) = 11*, Zenodo, 2026, doi:10.5281/zenodo.24490592.

[G2] E. Green, *Splitting the swap, II: rank trade-off curves, explicit constructions, and $P(6)\le14$*, Zenodo, 24 November 2026, doi:10.5281/zenodo.24515800.

[G4] E. Green, *Singular-value bounds for the swap minus Kronecker products, and border crossing rank: $\underline{P}(N)\ge 2N-2$*, Zenodo, 27 November 2026, doi:10.5281/zenodo.24583539.

[G7] E. Green, *An inverse-core theorem for border crossing decompositions of the $5\times5$ swap tensor*, version 1.2, Zenodo, December 2026, doi:10.5281/zenodo.24847772.

[G8] E. Green, *Rate-uniform obstructions for mixed-flattening border decompositions, with applications to Naslund's crossing problem*, version 2.1, Zenodo, December 2026, doi:10.5281/zenodo.24988778.

[G8n] E. Green, *Research Notes, Part 2 (from 30 Nov 2026)*, Sessions 266 and 299–301; a file in the Zenodo record doi:10.5281/zenodo.24988778 (version 2.1, 8 December 2026).

[G8r] E. Green, *Naslund border crossing rank P(5): research record, Stages 1230–2373*, Zenodo, December 2026, doi:10.5281/zenodo.24984928, Stages 1583–1584, Stage 2184 and the Stage 2252 ledger.

[Har77] R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977.

[KKL11] Y.-H. Kiem, S.-H. Kye and J. Lee, *Existence of product vectors and their partial conjugates in a pair of spaces*, J. Math. Phys. 52 (2011), 122201, doi:10.1063/1.3663835.

[MS74] J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76, Princeton University Press, 1974.

[Nas20] E. Naslund, *The partition rank of a tensor and k-right corners in $\F_q^n$*, J. Combin. Theory Ser. A 174 (2020), 105190.

[OAI26] OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint, 24 November 2026, https://github.com/openai/math.

[Peng26] X. Peng, *Restricted partition rank of products of diagonal tensors*, Hexagon preprint 2611.01470, version 1, 30 November 2026, <https://hexagonmath.org/2611.01470v1>.

[RZ26] B. Rossman and D. Zhu, *Multiquadratic sum-of-squares lower bounds imply $\mathrm{VNC}^1\ne\mathrm{VNP}$*, ITCS 2026, LIPIcs 362, 113:1–113:22; arXiv:2512.01227v1.

[Sin26] A. Singh, *Lower bounds for Naslund's crossing problem*, Lean 4 repository, https://github.com/Arth-Singh/crossing-lower-bounds.
