---
title: "An order-7 flag-algebra upper bound on the Turán density of $K_5^{(4)}$: $\\pi(K_5^{(4)}) < 0.69888$ (computer-assisted)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-04 · doi:10.5281/zenodo.24832680 · Preprint, not peer reviewed"
geometry: margin=2.5cm
---

# Abstract

We prove the computer-assisted upper bound
$$\pi(K_5^{(4)}) \le \frac{880\,588\,589\,950\,229}{1\,260\,000\,000\,000\,000} < \frac{2184}{3125} = 0.69888$$
on the Turán density of the complete 4-uniform hypergraph $K_5^{(4)}$ on 5 vertices. Since $t(5,4) = 1 - \pi(K_5^{(4)})$ for the Turán density of $(5,4)$-systems, this gives $t(5,4) \ge 941/3125 = 0.30112$. This is an upper bound only; the value of $\pi(K_5^{(4)})$ remains open. Giraud's construction gives the lower bound $\pi(K_5^{(4)}) \ge 11/16 = 0.6875$. The strongest upper bound we found in the literature is $\pi(K_5^{(4)}) \le 1 - 807/\binom{18}{4} = 751/1020 \approx 0.736275$, which Sidorenko (arXiv:2009.12955v2, Section 2) derived from Markström's bound $T(17,5,4) \ge 627$. Our bound is lower by $23839/637500 \approx 0.037395$, and the interval for $\pi(K_5^{(4)})$ becomes $[0.6875, 0.69888]$.
The method is Razborov's flag-algebra semidefinite method at order 7 (types of sizes 1, 3 and 5; no degree or stability constraints). The dual certificate is a list of 162 integer vectors that define seven positive semidefinite matrices. Two independently written C++17 programs evaluate the resulting functional in exact 128-bit integer arithmetic on all 3,908,438 isomorphism classes of $K_5^{(4)}$-free 4-graphs on 7 vertices, and a pure-Python program cross-checks the evaluation on sample graphs with exact rational sums over all $7! = 5040$ vertex orderings. The averaging lemma that turns this finite check into a density bound is proved on paper (Section 3), not in a proof assistant.

# 1. Introduction and prior work

A 4-graph $H = (V,E)$ has $E \subseteq \binom{V}{4}$. Let $K_5^{(4)}$ be the complete 4-graph on 5 vertices (5 edges). Let $\operatorname{ex}(n, K_5^{(4)})$ be the largest number of edges of a $K_5^{(4)}$-free 4-graph on $n$ vertices, and let
$$\pi(K_5^{(4)}) = \lim_{n\to\infty} \operatorname{ex}(n, K_5^{(4)})\Big/\binom{n}{4}$$
be its Turán density. Taking complements, the Turán number $T(n,5,4) = \binom{n}{4} - \operatorname{ex}(n,K_5^{(4)})$ is the smallest number of 4-sets of an $n$-set such that every 5-set contains one of them, and $t(5,4) = \lim_n T(n,5,4)/\binom{n}{4} = 1 - \pi(K_5^{(4)})$.

**Known bounds.** Sidorenko (arXiv:2009.12955v2, Section 1) notes that no value $t(k,r)$ with $k > r > 2$ is known, and that Giraud's construction gives $t(5,4) \le 5/16$, that is $\pi(K_5^{(4)}) \ge 11/16$ (Giraud 1990, as cited in Sidorenko 2021). Pikhurko, Yang and Zhu (arXiv:2610.11757v2, Section 1) state that $11/16$ is conjectured to be the value. For the upper bound, Markström (2009) determined $T(n,5,4)$ for $n \le 16$ and proved $T(17,5,4) \ge 627$ (as stated in Sidorenko 2021, Section 2), which gives $\pi(K_5^{(4)}) \le 1 - 627/\binom{17}{4} = 1753/2380 \approx 0.736555$. Sidorenko (arXiv:2009.12955v2, Section 2) observes that $T(18,5,4) \ge \lceil 18 \cdot 627/14 \rceil = 807$, hence $t(5,4) \ge 807/\binom{18}{4} > 0.2637$, which is $\pi(K_5^{(4)}) \le 751/1020 \approx 0.736275$. Gao, Kuang, Pikhurko and Wang (arXiv:2608.23967v1, Section 1) and Pikhurko, Yang and Zhu (arXiv:2610.11757v2, Section 1) state this bound, attributing it to Sidorenko (Section 2). Balogh, Clemen and Lidický (arXiv:2108.10406v3, section "Further Discussion") and Li, Ma, Wang, Zhang and Zhu (arXiv:2606.12133v1, Section 1) quote Markström's $1753/2380$ as the best known upper bound.

**Method.** We use Razborov's flag-algebra semidefinite method (Razborov 2007; Razborov 2010 for its use on 3-graph Turán problems). Flag-algebra bounds for 3-graph Turán densities with exact integer certificates were given earlier, for example by Baber in his thesis (2011); we found no earlier flag-algebra computation for $K_5^{(4)}$.

**Prior-work search (2026-12-04).** We searched arXiv (listing search for "K_5^4", "K_5^{(4)}", "Turán (5,4)", "t(5,4)", "Turán systems", "Turán density" with "4-uniform" or "flag algebra", "Sidorenko Turán", "Markström Turán"); the works citing Markström (2009) and Sidorenko (2021) in Semantic Scholar (22 and 3 citing records) and OpenAlex (20 and 2 citations; the OpenAlex citing-work lists could not be retrieved on that date because of an API quota); Zenodo (queries "Turán", "Turan density", "K_5^4", "flag algebra", "Turán systems", "complete 4-graph", "hypergraph Turán", including the Turán records posted between 19 November and 4 December 2026, none of which concerns $K_5^{(4)}$); Baber's thesis; the Flagmatic example and certificate files; and the web. We found no upper bound on $\pi(K_5^{(4)})$ below $751/1020$. This is not a claim of priority.

| Source | Lower bound on $\pi(K_5^{(4)})$ | Upper bound on $\pi(K_5^{(4)})$ |
|---|---|---|
| Giraud (1990), as cited in Sidorenko (2021) | $11/16 = 0.6875$ | |
| Markström (2009) | | $1753/2380 \approx 0.736555$ |
| Sidorenko (2021, Section 2) | | $751/1020 \approx 0.736275$ |
| Theorem 1 (this paper) | | $< 0.69888$ (exact value in Theorem 1) |

# 2. Result

**Theorem 1 (computer-assisted).**
$$\pi(K_5^{(4)}) \le \frac{880\,588\,589\,950\,229}{1\,260\,000\,000\,000\,000} \approx 0.6988798333 < \frac{2184}{3125} = 0.69888 .$$
Consequently $t(5,4) = 1 - \pi(K_5^{(4)}) \ge 941/3125 = 0.30112$.

The proof combines Lemma 1 (Section 3, proved on paper) with Computational result 2.

**Computational result 2 (exact integer arithmetic, two independent programs).** Let $\mathcal{F}_7$ be the set of isomorphism classes of $K_5^{(4)}$-free 4-graphs on 7 vertices. Then $|\mathcal{F}_7| = 3{,}908{,}438$, these classes contain $19{,}199{,}206{,}747$ labelled 4-graphs on $[7]$, and for the functional $\Phi$ defined in Section 3 by the certificate,
$$\max_{H \in \mathcal{F}_7} 2520 \cdot 10^{12} \cdot \Phi(H) = 1{,}761{,}177{,}179{,}900{,}458, \qquad\text{so}\qquad \max_{H} \Phi(H) = \frac{880\,588\,589\,950\,229}{1\,260\,000\,000\,000\,000}.$$

# 3. Proof

**Setting.** Let $H_n$ be a $K_5^{(4)}$-free 4-graph on $n \ge 7$ vertices. For a 7-vertex 4-graph $H$ let $\rho(H) = |E(H)|/35$. Averaging over all $\binom{n}{7}$ induced 7-vertex subgraphs $H \subset H_n$ gives $\mathbb{E}_H[\rho(H)] = |E(H_n)|/\binom{n}{4}$ by double counting. Every induced subgraph is $K_5^{(4)}$-free, so it lies in $\mathcal{F}_7$.

**Blocks.** For a type $\sigma$ (a $K_5^{(4)}$-free 4-graph on the labelled set $[k]$) and flag size $m$ with $2m - k = 7$ we use:

- $b = 0$: $(k,m) = (1,4)$. One type; $d_0 = 2$ flags (the 4-set is an edge or not); automorphism group of order 1.
- $b = 1$: $(k,m) = (3,5)$. One type (3 vertices carry no 4-edge); $d_1 = 23$ flags (the 31 $K_5^{(4)}$-free edge patterns on 5 vertices up to swapping the two unlabelled vertices: 15 fixed patterns and 8 swapped pairs); automorphism group $S_3$.
- $b = 2,\dots,6$: $(k,m) = (5,6)$. The $K_5^{(4)}$-free 4-graphs on 5 vertices are determined up to isomorphism by their number of edges $t \in \{0,1,2,3,4\}$; type $\sigma_t$ has automorphism group of order $120, 24, 12, 12, 24$. The flag dimensions are $d_2,\dots,d_6 = 1024, 960, 904, 854, 809$.

For each block $b$ and each 7-vertex 4-graph $H$ let $M_b(H)$ be the $d_b \times d_b$ matrix whose $(F, F')$ entry is the probability, over a uniformly random ordering $(v_1,\dots,v_7)$ of $V(H)$, that $H[v_1..v_k]$ is the type $\sigma$ of block $b$ (as a labelled graph), $H[v_1..v_k, v_{k+1}..v_m]$ is the flag $F$, and $H[v_1..v_k, v_{m+1}..v_7]$ is the flag $F'$. For symmetric positive semidefinite matrices $Q_b$ put
$$\Phi(H) = \rho(H) + \sum_{b=0}^{6} \langle Q_b, M_b(H) \rangle .$$

**Lemma 1.** For every $b$ and every positive semidefinite $Q_b$, $\mathbb{E}_{H \subset H_n}\langle Q_b, M_b(H)\rangle \ge -O_b(1/n)$, where the average is over induced 7-vertex subgraphs.

*Proof.* For an injective map $\theta: [k] \to V(H_n)$ whose image induces $\sigma$, let $X_\theta \in \mathbb{R}^{d_b}$ have entries $(X_\theta)_F$ = the fraction of $(m-k)$-sets $A \subseteq V(H_n) \mathbin{\backslash} \theta([k])$ for which $H_n[\theta, A]$ is the flag $F$. Since $Q_b$ is positive semidefinite, $X_\theta^{\top} Q_b X_\theta \ge 0$. Expand $X_\theta^{\top} Q_b X_\theta$ as an average over ordered pairs $(A,B)$ of such sets. Pairs with $A \cap B \ne \emptyset$ form a fraction $O(1/n)$ of all pairs and contribute $O_b(1/n)$ in absolute value. For disjoint pairs, $\theta([k]) \cup A \cup B$ is a uniformly random 7-set together with a uniformly random ordering of it, so averaging over all injective $\theta$ (with weight 0 when $\theta$ does not induce $\sigma$) gives exactly $\mathbb{E}_{H}\langle Q_b, M_b(H)\rangle$. Hence
$$\mathbb{E}_{H}\langle Q_b, M_b(H)\rangle = \frac{1}{n(n-1)\cdots(n-k+1)} \sum_{\theta} X_\theta^{\top} Q_b X_\theta + O_b(1/n) \ge -O_b(1/n). \qquad\square$$

**Proof of Theorem 1.** By the setting and Lemma 1,
$$\frac{|E(H_n)|}{\binom{n}{4}} = \mathbb{E}_H[\rho(H)] \le \mathbb{E}_H[\Phi(H)] + O(1/n) \le \max_{H \in \mathcal{F}_7} \Phi(H) + O(1/n).$$
Take $H_n$ extremal and let $n \to \infty$; Computational result 2 gives the bound. $\square$

**The certificate and integer form.** Let $S = 10^6$. The certificate stores integer vectors $u_{b,r} \in \mathbb{Z}^{d_b}$ (162 vectors in total) and sets $Q_b = S^{-2}\sum_r u_{b,r}u_{b,r}^{\top}$, which is positive semidefinite by construction; no eigenvalue computation is needed. Let $\widetilde{Q}_b = \sum_{g \in \operatorname{Aut}(\sigma_b)} g\, Q^{\mathbb{Z}}_b\, g^{\top}$ with $Q^{\mathbb{Z}}_b = S^2 Q_b$. Grouping the $5040$ orderings of $[7]$ by the unordered split (type vertices, first flag set, second flag set) gives
$$\Phi^{\mathbb{Z}}(H) := 2520\, S^2\, \Phi(H) = 72 S^2 |E(H)| + 36 \sum_{70\ \text{splits}} (\widetilde{Q}_0)_{F,F'} + 4 \sum_{105\ \text{splits}} (\widetilde{Q}_1)_{F,F'} + \sum_{21\ \text{splits}} (\widetilde{Q}_{2+t})_{F,F'},$$
where the weights come from $72/5040 = 36/2520$ for $b = 0$ ($2 \cdot 3! \cdot 3!$ orderings per split), $8/5040 = 4/2520$ per root ordering for $b = 1$, and $2/5040 = 1/2520$ per root automorphism for $b = 2,\dots,6$; the $|E(H)|/35 = 72|E(H)|/2520$ term gives the first summand. Each split contributes only when the type vertices induce the block's type. $\Phi^{\mathbb{Z}}(H)$ is an integer, and $\Phi(H) \le p/q$ is checked as $q\,\Phi^{\mathbb{Z}}(H) \le 2520\, S^2 p$. The certificate states the bound $698880/1000000 = 2184/3125$; the verifiers also report the exact maximum.

# 4. Verification

Archive layout: `data/K54_turan_order7_certificate.json` (the certificate, integers only), `verify/` (sources), `run_all.sh`, `logs/`. Requirements: `clang++` with C++17 and `__int128`, `nm`, and Python 3.9 or later (standard library only). Command, from the unpacked archive:

```
bash run_all.sh
```

It runs three stages and stops at the first non-zero exit status.

1. `verify/independent_cleanroom_verifier.py` (the author's harness; the file name is historical) checks that `verify/verify_k54_exact.cpp` contains no floating-point types or literals, compiles it with `-Wall -Wextra -Werror` and checks with `nm -u` that no `libm` symbol is linked; parses the certificate with a parser that rejects any non-integer number; runs the C++ program, which enumerates the 122 isomorphism classes of $K_5^{(4)}$-free 4-graphs on 6 vertices and the 3,908,438 classes on 7 vertices from scratch, checks $\sum_{H} 5040/|\operatorname{Aut}(H)| = 19{,}199{,}206{,}747$ against a direct count of one-vertex extensions, and evaluates $\Phi^{\mathbb{Z}}$ on every class (exit status non-zero if any class exceeds the bound); recomputes $\Phi$ on 8 test graphs by summing over all 5040 orderings with Python `fractions.Fraction` and requires exact agreement; and requires that 6 corrupted certificates are rejected (bound $11/16$; bound $698879/10^6$; a dropped $(5,6)$ block; a dropped $(3,5)$ block; one altered factor entry; a float literal).
2. `verify/cleanroom_verify_k54.cpp` was written separately, during an internal review, sharing no code with the program above. It counts the $K_5^{(4)}$-free labelled 4-graphs on $[7]$ by brute force over all $2^{35}$ edge sets (result $19{,}199{,}206{,}747$), enumerates the isomorphism classes with a different extension order and a different canonical form, recomputes every flag index and group action from the definitions, evaluates $\Phi^{\mathbb{Z}}$ on all classes, and evaluates $\Phi$ literally over 5040 orderings with the unsymmetrised $Q_b$ on 120 graphs. Its exit status is 0 only if all counts and comparisons hold.
3. `verify/cleanroom_tamper_k54.py` builds 10 corrupted certificates (including the exact maximum with numerator decreased by 1, $880588589950228/1260000000000000$) and requires that both C++ programs reject each one.

Output of the run kept in `logs/` (12 threads, Apple M5 Max, 18 cores, 128 GiB RAM, Apple clang 21.0.0, Python 3.9.6): stage 1 took 21.0 s, stage 2 took 15.0 s (of which 8.9 s for the $2^{35}$ count), stage 3 took 53.7 s; total 91 s. Both programs report `n_violators=0` and `max_phi_int=1761177179900458`; all 6 and all 10 corrupted certificates were rejected. Last line printed by `run_all.sh`: `ALL THREE STAGES EXITED WITH STATUS 0`.

**What the code checks and what it does not.** The code checks the finite statement of Computational result 2: completeness of the enumeration of $\mathcal{F}_7$, and $\Phi(H) \le 2184/3125$ (with the exact maximum) for every $H \in \mathcal{F}_7$, in exact integer arithmetic. It does not check Lemma 1 or the passage from the finite inequality to the density bound (Section 3), and it does not check that the definition of $M_b$ used in the code matches the flag-algebra convention beyond the literal 5040-ordering cross-checks. The certificate was found with a numerical semidefinite-programming search; only the final integer certificate is checked, and the search code is not part of the archive.

# 5. Scope and limits

- Theorem 1 is an upper bound. The value of $\pi(K_5^{(4)})$ is open; the interval is now $[11/16, 0.69888]$, of length $569/50000 = 0.01138$.
- The statement is asymptotic. We give no explicit $n_0$ beyond which $\operatorname{ex}(n,K_5^{(4)})/\binom{n}{4} < 0.69888$.
- Lemma 1 is proved on paper and has not been formalised. It is the standard averaging argument of Razborov's method; outside checking of Section 3 against the code's definition of $M_b$ is welcome.
- The certificate uses types of sizes 1, 3 and 5 only, with no degree-regularity or stability constraints, and a reduced set of factor vectors; a larger order-7 or an order-8 computation may give a smaller bound.
- Unread sources: Giraud (1990) and Markström (2009) were not read in full; their results are stated as given in Sidorenko (arXiv:2009.12955v2, Sections 1–2). Razborov (2007, 2010) are cited for the method without theorem numbers.
- The independent C++ verifier and the tamper script were written for this project; their only change for this archive is that the tamper script locates files relative to its own directory instead of through absolute paths.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

1. R. Baber, *Some results in extremal combinatorics*, PhD thesis, University College London, 2011. https://discovery.ucl.ac.uk/id/eprint/1306175/
2. J. Balogh, F. C. Clemen, B. Lidický, *Hypergraph Turán problems in $\ell_2$-norm*, arXiv:2108.10406v3.
3. J. Gao, P. Kuang, O. Pikhurko, Y. Wang, *An improved bound on the minimum size of Turán $(r+1,r)$-systems*, arXiv:2608.23967v1 (2026).
4. G. R. Giraud, *Remarques sur deux problèmes extrémaux*, Discrete Mathematics 84 (1990) 319–321. DOI: 10.1016/0012-365X(90)90138-8 (as cited in Sidorenko 2021).
5. H. Li, J. Ma, T. Wang, Y. Zhang, T. Zhu, *On a hypergraph Turán problem of Balogh–Bohman–Bollobás–Zhao*, arXiv:2606.12133v1 (2026).
6. K. Markström, *Extremal hypergraphs and bounds for the Turán density of the 4-uniform $K_5$*, Discrete Mathematics 309 (2009) 5231–5234. DOI: 10.1016/j.disc.2009.03.035.
7. O. Pikhurko, J. Yang, X. Zhu, *Turán densities of hypergraph augmentations*, arXiv:2610.11757v2 (2026).
8. A. A. Razborov, *Flag algebras*, Journal of Symbolic Logic 72 (2007) 1239–1282. DOI: 10.2178/jsl/1203350785.
9. A. A. Razborov, *On 3-hypergraphs with forbidden 4-vertex configurations*, SIAM Journal on Discrete Mathematics 24 (2010) 946–963. DOI: 10.1137/090747476.
10. A. Sidorenko, *On Turán numbers of the complete 4-graphs*, Discrete Mathematics 344 (2021) 112544. DOI: 10.1016/j.disc.2021.112544; arXiv:2009.12955v2.
