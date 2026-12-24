**Abstract.** We give an explicit set of $325$ words in $\mathbb Z_9^4$, no two of which are confusable over the $9$-cycle channel. Hence the fourth strong power of the $9$-cycle has independence number $\alpha(C_9^{\boxtimes4})\ge325$. The best lower bound we found in the literature was $324=4\cdot81$, the product of the maximum independent sets of $C_9$ and $C_9^{\boxtimes3}$, which goes back to Baumert et al. (1971). It is the value listed for this power in the tables of Codenotti, Gerace and Resta (2003) and of Mathew and Östergård (2017), and the value that program searches with large language models reproduced. Together with the upper bound $352$ of an earlier record of ours, $325\le\alpha(C_9^{\boxtimes4})\le352$. The new set does not improve the known lower bound $81^{1/3}$ on the Shannon capacity of $C_9$, because $325^{1/4}<81^{1/3}$. The set is maximal, only the identity among the automorphisms of $C_9^{\boxtimes4}$ maps it to itself, and it shares at most $35$ words with any image of the product code under these automorphisms. It was found by iterated local search. Two independent exact programs check it: one compares all $52{,}650$ pairs of words, the other verifies that the $325$ corresponding cubes of side two are disjoint in the $9\times9\times9\times9$ torus. A stress file rejects every tested corrupted certificate. Computer-assisted; preprint, not peer reviewed.

# Introduction {#sec-intro}

Let $C_9$ be the cycle on $\mathbb Z_9$, in which $s$ and $t$ are adjacent when $s-t\equiv\pm1\pmod 9$. Its $n$-th strong power $C_9^{\boxtimes n}$ has vertex set $\mathbb Z_9^n$, and two distinct words $u,v$ are adjacent when $u_i-v_i\in\{-1,0,1\}\pmod 9$ for every coordinate $i$. An independent set of $C_9^{\boxtimes n}$ is a zero-error code of length $n$ for a channel whose confusability graph is $C_9$, and the Shannon capacity is $\Theta(C_9)=\lim_n\alpha(C_9^{\boxtimes n})^{1/n}$ [Sha56]. Equivalently, $\alpha(C_9^{\boxtimes n})$ is the largest number of $n$-dimensional cubes of side two that can be packed in the $n$-dimensional torus of side $9$ [Bau71, p. 97]. Lovász's bound gives $\Theta(C_9)\le\vartheta(C_9)=9\cos(\pi/9)/(1+\cos(\pi/9))\approx4.3601$ [Lov79], and $\alpha(C_9^{\boxtimes3})=81$ gives $\Theta(C_9)\ge81^{1/3}\approx4.3267$. Bohman, Holzman and Natarajan conjecture that $\Theta(C_9)=81^{1/3}$ [BHN13, p. 4].

For the fourth power the best lower bound we found in the literature is $324$. It is the product $\alpha(C_9)\,\alpha(C_9^{\boxtimes3})=4\cdot81$ given by the product construction of Baumert et al. [Bau71, Corollary 3]. The same value appears in the table of Codenotti, Gerace and Resta, whose local search improved many other entries [CGR03, Table 1], in the table of Mathew and Östergård, which gives the range $324$–$361$ [MO17, Table 1], and in the program searches of Romera-Paredes et al. and of Zhai et al., which state that they match the best known sizes for $C_9^{\boxtimes n}$, $3\le n\le7$ [RP24; Zha25, Section 3.2]. Bohman, Holzman and Natarajan announce an unpublished proof of $\alpha(C_9^{\boxtimes4})\le350$ [BHN13, p. 4], and an earlier record of ours proves $\alpha(C_9^{\boxtimes4})\le352$ by exact linear-programming certificates [Pul26].

**Theorem 1 (computer-assisted).** The set $S\subset\mathbb Z_9^4$ of $325$ words listed in the file `verify/c9_power4_325.json` of the archive is independent in $C_9^{\boxtimes4}$. Hence $\alpha(C_9^{\boxtimes4})\ge325$.

*Remark.* With the upper bound of [Pul26], $325\le\alpha(C_9^{\boxtimes4})\le352$. That upper bound comes from an earlier record of ours, which is not peer reviewed; it is not proved in this note.

The proof is an exhaustive check, done by two programs that use different formulations (Section \ref{sec-proof}). Table 1 places the result among the known bounds. The new lower bound has no consequence for $\Theta(C_9)$: $325^{1/4}\approx4.2459<81^{1/3}$, and a code of length four beats $81^{1/3}$ only if it has at least $351$ words, since $350<81^{4/3}<351$. Theorem 1 does show that the product code is not a largest code of length four, and Proposition 2 below shows that the new code is far from every copy of it.

\begin{table}[h]
\centering
\small
\begin{tabular}{rllll}
\toprule
$n$ & lower & source & upper & source\\
\midrule
1 & 4 & & 4 & \\
2 & 18 & [Bau71, Fig. 1] & 18 & [Bau71, Fig. 1]\\
3 & 81 & [Bau71, Fig. 1] & 81 & [Bau71, Lemma 2]\\
4 & 324 & [Bau71, Cor. 3]; [CGR03]; [MO17] & 361 & [Lov79]; [MO17]\\
4 & \textbf{325} & \textbf{Theorem 1} & 352 & [Pul26] (350 announced [BHN13])\\
5 & 1458 & [Bau71, Cor. 3]; [MO17] & 1547 & [Pul26]\\
6 & 6561 & [Bau71, Cor. 3] & 6784 & [Pul26]\\
\bottomrule
\end{tabular}
\caption*{\textbf{Table 1.} Bounds on $\alpha(C_9^{\boxtimes n})$. The values for $n\le3$ are exact. For $n\ge4$ the earlier lower bounds are products (Corollary 3 of [Bau71]); $361=\lfloor\vartheta(C_9)^4\rfloor$. For $n=5,6$ the code $S$ gives only $\alpha\ge4\cdot325=1300$ and $\alpha\ge325\cdot18=5850$, below the products. The announced bound $350$ is unpublished; [Pul26] is an earlier record of ours, not peer reviewed.}
\end{table}

# The packing formulation {#sec-lemma}

For a word $w\in\mathbb Z_9^4$ let $Q(w)=\{w+e:e\in\{0,1\}^4\}\subset\mathbb Z_9^4$, the cube of $16$ cells with lower corner $w$ (this is the cell description of [Bau71, p. 100]).

**Lemma 1.** Two distinct words $u,v\in\mathbb Z_9^4$ are adjacent in $C_9^{\boxtimes4}$ if and only if $Q(u)\cap Q(v)\neq\emptyset$. Hence $S$ is independent if and only if the $|S|$ cubes $Q(w)$, $w\in S$, are pairwise disjoint, which holds if and only if their union has $16|S|$ cells.

*Proof.* $Q(u)\cap Q(v)\ne\emptyset$ if and only if $\{u_i,u_i+1\}\cap\{v_i,v_i+1\}\ne\emptyset$ in $\mathbb Z_9$ for every $i$. For residues $a,b$ the sets $\{a,a+1\}$ and $\{b,b+1\}$ share an element exactly when $a=b$, $a=b+1$ or $a+1=b$, that is, when $a-b\in\{-1,0,1\}$ modulo $9$. Hence the cubes meet if and only if every coordinate difference lies in $\{-1,0,1\}$, which is adjacency for distinct words. The second statement follows, because each cube has $16$ distinct cells. $\square$

# Proof of Theorem 1 {#sec-proof}

The certificate lists $325$ words with coordinates in $\{0,\dots,8\}$. Two programs check it, and they share no code.

- `check_pairs.py` checks that the words are distinct and that for each of the $\binom{325}{2}=52{,}650$ pairs some coordinate difference lies in $\{2,\dots,7\}$ modulo $9$. This is the definition of independence.
- `check_cubes.py` marks the $16$ cells of every cube $Q(w)$ in an array indexed by the $6{,}561$ cells of the torus and checks that no cell is marked twice; by Lemma 1 this is equivalent to independence. It never compares two words directly. The $325$ cubes cover 5,200 of the $6{,}561$ cells.

Both programs end with an assertion that the set has more than $4\cdot81=324$ words. $\square$

The stress file `stress.py` checks independence a third time, by closed-neighbourhood bit masks. It also checks Lemma 1 on all pairs of residues and on $20{,}000$ random pairs of words. It confirms that the product code passes the independence part of both programs and is refused only because it has $324$ words. Finally, both programs must reject $46$ corrupted certificates: a repeated word, $40$ words replaced by a neighbour of another word ($20$ of them across the wrap-around $8\to0$), coordinates $9$ and $-1$, a wrong $N$, a wrong $m$, and $S$ with one word removed. The bit-mask method must also reject all $6{,}236$ one-word extensions of $S$. Every program refuses to run under `python -O`.

# Structure of the new code {#sec-structure}

Let $G$ be the group of maps of $\mathbb Z_9^4$ that permute the coordinates and then apply $x\mapsto\pm x+t$ ($t\in\mathbb Z_9$) in each coordinate; $|G|=24\cdot18^4=2{,}519{,}424$. Every element of $G$ is an automorphism of $C_9^{\boxtimes4}$, and different elements are different maps: the image of the zero word determines the translations, and the images of the unit vectors then determine the coordinate permutation and the signs. Hence $|G|=2{,}519{,}424$ maps. By a theorem of Mathew and Östergård the automorphism group of $C_9^{\boxtimes4}$ is isomorphic to the wreath product $D_9\wr S_4$ of order $18^4\cdot24$ [MO17, Theorem 2.3], so $G$ is the whole automorphism group. Let $P=\{0,2,4,6\}\times L$ with $L=\{(a,b,2a+4b):a,b\in\mathbb Z_9\}$; this is a product code with $324$ words. The code $L$ is independent in $C_9^{\boxtimes3}$ and has $81=\alpha(C_9^{\boxtimes3})$ words, and $\{0,2,4,6\}$ is a maximum independent set of $C_9$.

**Proposition 2 (computer-assisted).**
(a) For each coordinate $i$ the slice sizes $|\{w\in S:w_i=x\}|$, $x=0,\dots,8$, are
$36,38,34,39,34,34,38,34,38$ ($i=1$); $36,34,38,36,38,34,36,36,37$ ($i=2$); $35,40,32,40,31,39,33,38,37$ ($i=3$); $38,35,38,37,36,38,33,37,33$ ($i=4$).
(b) Every one of the $6{,}236$ words outside $S$ is adjacent to at least one word of $S$, so $S$ is a maximal independent set. The numbers of outside words adjacent to exactly $r$ words of $S$ are $10, 627, 1502, 1696, 1368, 725, 225, 68, 13, 2$ for $r=1,\dots,10$, and $0$ for larger $r$. For $P$ the nonzero numbers are $162, 243, 2916, 972, 1458, 486$ for $r=1,2,3,4,6,8$. In both $S$ and $P$, each code word is the only neighbour of at most one outside word.
(c) The identity is the only element of $G$ that maps $S$ to itself. Exactly $972$ elements of $G$ map $P$ to itself.
(d) The images of $P$ under $G$ are $2{,}592$ sets, and each of them shares at most $35$ words with $S$.

*Proof.* Exhaustive computation by `check_structure.py`: (a) and (b) by counting, (c) by testing all $|G|$ elements, (d) by listing the images as the sets $\{w:w_j\in A',\ (w_i)_{i\ne j}\in L'\}$ where $j$ is a coordinate, $A'$ is one of the $9$ images of $\{0,2,4,6\}$ and $L'$ is one of the $72$ images of $L$; the count $4\cdot9\cdot72=2{,}592=|G|/972$ is checked against (c). Part (c) and the bound in (d) are recomputed in `stress.py` for $4{,}000$ random elements of $G$ applied directly. $\square$

Call an outside word a private neighbour of the code word that is its only neighbour in the code. By part (b) no word of $S$ or of $P$ has two private neighbours, so neither code can be enlarged by removing one word and inserting two; in this sense both are local maxima for the swaps used in Section \ref{sec-search}. Part (d) shows that $S$ is not a modification of a copy of the product: at most $35$ of its $325$ words lie in any copy.

\begin{figure}[h]
\centering
\begin{tikzpicture}
\begin{scope}[xshift=0.000cm]
\fill[black!3] (0,0) rectangle (6.075,6.075);
\draw[black!25,line width=0.2pt] (0.675,0) -- (0.675,6.075);
\draw[black!25,line width=0.2pt] (0,0.675) -- (6.075,0.675);
\draw[black!25,line width=0.2pt] (1.350,0) -- (1.350,6.075);
\draw[black!25,line width=0.2pt] (0,1.350) -- (6.075,1.350);
\draw[black!25,line width=0.2pt] (2.025,0) -- (2.025,6.075);
\draw[black!25,line width=0.2pt] (0,2.025) -- (6.075,2.025);
\draw[black!25,line width=0.2pt] (2.700,0) -- (2.700,6.075);
\draw[black!25,line width=0.2pt] (0,2.700) -- (6.075,2.700);
\draw[black!25,line width=0.2pt] (3.375,0) -- (3.375,6.075);
\draw[black!25,line width=0.2pt] (0,3.375) -- (6.075,3.375);
\draw[black!25,line width=0.2pt] (4.050,0) -- (4.050,6.075);
\draw[black!25,line width=0.2pt] (0,4.050) -- (6.075,4.050);
\draw[black!25,line width=0.2pt] (4.725,0) -- (4.725,6.075);
\draw[black!25,line width=0.2pt] (0,4.725) -- (6.075,4.725);
\draw[black!25,line width=0.2pt] (5.400,0) -- (5.400,6.075);
\draw[black!25,line width=0.2pt] (0,5.400) -- (6.075,5.400);
\draw[black!60,line width=0.4pt] (0,0) rectangle (6.075,6.075);
\fill[blue!70!black] (0.000,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,0.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,0.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,1.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,0.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,0.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,1.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,1.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,2.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,2.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,2.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,3.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,3.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,3.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,3.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,3.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,4.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,4.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,5.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,5.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,4.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,5.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,5.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,5.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,0.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,0.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,1.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,0.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,0.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,1.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,1.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,2.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,2.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,2.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,3.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,3.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,3.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,3.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,3.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,4.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,4.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,5.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,5.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,4.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,5.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,5.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.800,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,5.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,0.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,0.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,1.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,0.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,0.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,1.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,1.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,2.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,2.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,2.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,3.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,3.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,3.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,3.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,3.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,4.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,4.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,5.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,5.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,4.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.850,5.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,5.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,5.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,0.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,0.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,1.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,0.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,0.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,1.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,1.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,2.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,2.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,2.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,3.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,3.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,3.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,3.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,3.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,4.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,4.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,5.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,5.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,4.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,5.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.275,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,5.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,5.625) rectangle +(0.075,0.075);
\node[below] at (3.038,-0.05) {\small product code $P$, 324 words};
\end{scope}
\begin{scope}[xshift=7.075cm]
\fill[black!3] (0,0) rectangle (6.075,6.075);
\draw[black!25,line width=0.2pt] (0.675,0) -- (0.675,6.075);
\draw[black!25,line width=0.2pt] (0,0.675) -- (6.075,0.675);
\draw[black!25,line width=0.2pt] (1.350,0) -- (1.350,6.075);
\draw[black!25,line width=0.2pt] (0,1.350) -- (6.075,1.350);
\draw[black!25,line width=0.2pt] (2.025,0) -- (2.025,6.075);
\draw[black!25,line width=0.2pt] (0,2.025) -- (6.075,2.025);
\draw[black!25,line width=0.2pt] (2.700,0) -- (2.700,6.075);
\draw[black!25,line width=0.2pt] (0,2.700) -- (6.075,2.700);
\draw[black!25,line width=0.2pt] (3.375,0) -- (3.375,6.075);
\draw[black!25,line width=0.2pt] (0,3.375) -- (6.075,3.375);
\draw[black!25,line width=0.2pt] (4.050,0) -- (4.050,6.075);
\draw[black!25,line width=0.2pt] (0,4.050) -- (6.075,4.050);
\draw[black!25,line width=0.2pt] (4.725,0) -- (4.725,6.075);
\draw[black!25,line width=0.2pt] (0,4.725) -- (6.075,4.725);
\draw[black!25,line width=0.2pt] (5.400,0) -- (5.400,6.075);
\draw[black!25,line width=0.2pt] (0,5.400) -- (6.075,5.400);
\draw[black!60,line width=0.4pt] (0,0) rectangle (6.075,6.075);
\fill[blue!70!black] (0.450,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,2.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.075,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.225,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.375,5.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.000,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.150,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.300,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.450,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.525,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.600,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,0.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.900,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.975,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.050,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.125,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.900,0.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.900,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.050,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.200,0.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.200,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.275,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.050,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.900,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.125,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.200,2.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.275,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.675,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.675,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.825,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.900,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.050,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.200,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.825,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.125,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.900,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.125,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.275,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.275,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.750,4.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.050,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.125,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.275,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (0.825,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.350,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.500,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.650,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,4.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,5.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.425,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.575,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.725,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,5.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.875,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (1.950,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.025,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.025,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.175,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.250,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.025,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.175,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.175,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.325,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.325,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.550,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.100,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.325,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.625,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.175,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.100,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.250,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.325,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.625,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.625,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.625,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.100,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.100,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.250,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.550,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.625,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.025,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.100,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.100,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.175,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.325,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.625,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.475,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.700,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,2.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.225,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,3.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,3.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.775,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,5.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (2.925,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.000,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.075,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.150,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.300,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.600,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.450,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.450,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.600,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.525,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.600,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.675,1.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,1.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.525,3.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.600,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,2.850) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.525,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,3.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.450,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.900,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.975,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.375,5.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.525,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (3.750,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,0.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,0.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,2.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.650,2.025) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.125,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,4.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.425,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.500,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.050,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.200,5.550) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.350,5.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.575,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,0.975) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.950,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.325,0.675) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.725,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,1.500) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.950,1.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.100,1.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.100,1.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.250,1.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.950,2.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.100,2.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,3.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.025,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.175,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.325,3.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,3.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.950,3.375) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.025,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.175,3.600) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.175,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.325,3.750) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.950,4.575) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.025,4.800) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.025,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.175,4.950) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.325,5.100) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.800,5.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (4.950,5.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.100,6.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.175,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.325,5.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.325,5.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.400,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.475,0.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.475,0.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.625,0.075) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.625,0.225) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.775,0.300) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.775,0.450) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,0.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.550,1.200) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.700,1.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.775,0.825) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,0.900) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,1.050) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.850,1.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.400,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.550,2.475) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.625,2.625) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,2.250) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,2.400) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.400,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.400,2.925) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.550,3.000) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.700,3.150) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.775,2.700) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,2.775) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.550,3.525) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.475,4.350) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.625,4.425) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.775,4.650) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.850,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (6.000,4.125) rectangle +(0.075,0.075);
\fill[blue!70!black] (6.000,4.275) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.400,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.475,4.875) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.550,4.725) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.775,5.175) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.925,5.325) rectangle +(0.075,0.075);
\fill[blue!70!black] (5.625,5.775) rectangle +(0.075,0.075);
\node[below] at (3.038,-0.05) {\small new code $S$, 325 words};
\end{scope}
\end{tikzpicture}
\caption*{\textbf{Figure 1.} The product code $P$ (left, $324$ words) and the new code $S$ (right, $325$ words), drawn on the $81\times81$ grid that shows the word $(w_1,w_2,w_3,w_4)$ as the cell in column $9w_1+w_3$ and row $9w_2+w_4$. Thin lines separate the $9\times9$ blocks with fixed $(w_1,w_2)$. In $P$ the occupied blocks are the columns $w_1\in\{0,2,4,6\}$; $S$ meets $77$ of the $81$ blocks. Drawn by \texttt{paper/figures/make\_fig1.py} from the certificate.}
\end{figure}

# How the code was found {#sec-search}

We ran iterated local search for maximum independent sets in the style of Andrade, Resende and Werneck [ARW12]: greedy completion, swaps that remove one word and insert two, and random forced insertions with undo, on the $6{,}561$-vertex graph $C_9^{\boxtimes4}$. Four of $24$ runs from random starts, each of $30$ to $240$ seconds on one CPU core, reached $325$ words; none reached $326$. The four $325$-word sets are different (they have $2$, $4$, $8$ and $10$ private neighbours); we publish the one with $10$. Six runs started from a $324$-word product code stayed at $324$ for $60$ seconds each. The program (`search/ls_mis.cpp`), the logs of these runs and the four $325$-word sets are in the archive, and `search/summarize_runs.py` checks the statements about our runs in this paragraph and the next against the saved logs and sets. The runs use wall-clock budgets and random seeds, so running the program again does not reproduce them step by step. The search is not part of the evidence for Theorem 1, which rests only on the certificate and the checks.

The earlier searches we know of could not, or did not, produce such a set. Mathew and Östergård prescribe a nontrivial group of automorphisms for the code [MO17, Section 2], while $S$ has none by Proposition 2(c). The program searches reported sizes $81,324,1458,6561,26244$ for $3\le n\le7$, exactly the product values [Zha25, Section 3.2]. Codenotti, Gerace and Resta used a local search with simulated annealing and tabu rules [CGR03, Section 4.1]; their Table 1 lists $324$ for this power without marking it as improved, and they do not say whether the search was run on it. In our runs the same kind of search beat the product only at $n=4$. At $n=5$ and $n=6$ runs of $900$ seconds from random starts stayed well below the products ($1373<1458$ in $10$ runs, $5623<6561$ in $4$ runs).

# Earlier work and search {#sec-search-earlier}

We searched for any independent set of size at least $325$ in $C_9^{\boxtimes4}$ on 24 December 2026. The channels were arXiv (through its search interface, because the API queries of our automated sweep were refused by rate limits), OpenAlex with Semantic Scholar and Crossref fallbacks (one of six queries failed) and the works citing [MO17], [Zha25] and de Boer, Buys and Zuiddam (arXiv:2404.16763), a theorem-statement index (TheoremSearch), zbMATH Open, Zenodo (by title and by relevance), GitHub (repositories, code, and issues and pull requests, including google-deepmind/formal-conjectures), the Hexagon catalogue, OEIS, the optimization-constants repository of T. Tao and a general web search. We read Table 1 and Section 4 of [CGR03], Table 1 and Section 2 of [MO17], Table 5 of Itty et al. [Itt26] (no $C_9$ entry), the $C_9$ statement in the repository of [RP24], Section 3.2 of [Zha25], the thesis of S. Polak (arXiv:2005.02945, no value for $C_9^{\boxtimes4}$), and the 2026 preprints of Buys, Polak and Zuiddam (arXiv:2607.29681), Gao (arXiv:2607.27869) and Tandon (arXiv:2608.30273), which treat other cycles. Natarajan's thesis, cited in [BHN13], could not be consulted. We found no independent set of $C_9^{\boxtimes4}$ with more than $324$ words. The archive contains the dated search log. This is not a claim of priority.

# Scope and limits {#sec-scope}

- Theorem 1 is a lower bound. It does not determine $\alpha(C_9^{\boxtimes4})$, and it does not change the known bounds on $\Theta(C_9)$ or on $\alpha(C_9^{\boxtimes n})$ for $n\ne4$.
- The proofs of Theorem 1 and Proposition 2 are exhaustive computations; Lemma 1 is proved by hand and also tested by code. Nothing is formalised in a proof assistant.
- The upper bound $352$ in the Remark after Theorem 1 is taken from our earlier record [Pul26] and is not re-checked here; the bound $350$ of [BHN13] is unpublished.
- Whether $326$ or more words are possible is open; the local search found no such set.
- The paper was written with substantial help from AI systems; the author directed the work and checked the result. It is not peer reviewed.

# References

- [ARW12] D. V. Andrade, M. G. C. Resende and R. F. Werneck, Fast local search for the maximum independent set problem, J. Heuristics 18 (2012), 525–547, doi:10.1007/s10732-012-9196-4.
- [Bau71] L. D. Baumert, R. J. McEliece, E. Rodemich, H. C. Rumsey, Jr., R. Stanley and H. Taylor, A combinatorial packing problem, in Computers in Algebra and Number Theory (SIAM-AMS Proc. 4), Amer. Math. Soc., Providence, RI (1971), 97–108, <https://math.mit.edu/~rstan/pubs/pubfiles/17.pdf>.
- [BHN13] T. Bohman, R. Holzman and V. Natarajan, On the independence numbers of the cubes of odd cycles, Electron. J. Combin. 20(3) (2013), P10, doi:10.37236/2598.
- [CGR03] B. Codenotti, I. Gerace and G. Resta, Some remarks on the Shannon capacity of odd cycles, Ars Combin. 66 (2003), 243–257, <https://combinatorialpress.com/article/ars/Volume%20066/volume-66-paper-19.pdf>.
- [Itt26] N. Itty, C. D. Rosin, C. Carstensen and D. Reichman, Improved lower bounds for the Shannon capacity of odd cycles, arXiv:2607.21517v2 (2026). Not refereed.
- [Lov79] L. Lovász, On the Shannon capacity of a graph, IEEE Trans. Inf. Theory 25 (1979), 1–7, doi:10.1109/TIT.1979.1055985.
- [MO17] K. A. Mathew and P. R. J. Östergård, New lower bounds for the Shannon capacity of odd cycles, Des. Codes Cryptogr. 84 (2017), 13–22, doi:10.1007/s10623-016-0194-7; arXiv:1504.01472v1 (the version read).
- [Pul26] A. R. Pullagurla, Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length $2^d+1$ and for powers of the nine-cycle, Zenodo (2026), doi:10.5281/zenodo.25557889. Not peer reviewed.
- [RP24] B. Romera-Paredes et al., Mathematical discoveries from program search with large language models, Nature 625 (2024), 468–475, doi:10.1038/s41586-023-06924-6; the statement on $C_9$ is in the notebook cyclic_graphs/cyclic_graphs.ipynb of <https://github.com/google-deepmind/funsearch/tree/cc53f274237d7ab05c19df939edbc1f9616a7c19>.
- [Sha56] C. E. Shannon, The zero error capacity of a noisy channel, IRE Trans. Inf. Theory 2 (1956), 8–19, doi:10.1109/TIT.1956.1056798.
- [Zha25] Y. Zhai et al., X-evolve: solution space evolution powered by large language models, arXiv:2508.07932v1 (2025). Not refereed.
