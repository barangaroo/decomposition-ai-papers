---
title: "Deterministic dictionaries in polynomial space have constant amortized time only for short or very long keys (cell-probe lower bounds verified in Lean)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "December 16, 2026 · doi:10.5281/zenodo.25279391 · Preprint, not peer reviewed"
geometry: margin=2.3cm
fontsize: 10pt
monofont: DejaVuSansMono.ttf
monofontoptions:
  - Scale=0.85
header-includes:
  - \usepackage{tikz}
  - \usetikzlibrary{patterns}
  - \usepackage{booktabs}
  - \usepackage{longtable}
  - \usepackage{amssymb}
  - \setlength{\emergencystretch}{3em}
  - \usepackage[htt]{hyphenat}
  - \renewcommand{\_}{\BreakableUnderscore}
  - \usepackage{etoolbox}
  - \AtBeginEnvironment{verbatim}{\footnotesize}
---

# Abstract

A deterministic membership structure stores a dynamic set of at most $N$ keys of $w$ bits in $S$ memory cells of $w$ bits and answers lookups exactly; its cost is the number of cells it reads or writes (Yao's cell-probe model). Yingchareonthawornchai and Zuzic [YZ26] proved that with $S = O(N)$ cells such a structure needs $\Omega(\log\log\log N)$ amortized probes per operation when $w = 2\lceil\log_2 N\rceil$, and they list as open (§7 of [YZ26]) the question, which they attribute to Sundar (1991), of constant amortized time in space polynomial in $N$. We show that for every constant $c > 1$ and $S \le N^c$ cells, no deterministic membership structure has constant amortized time when $w/\log_2 N \to \infty$ and $\log_2 w/\log_2 N \to 0$; quantitatively, some sequence of $m \in [N, 2N]$ insertions and lookups costs
$$\Omega\Bigl(\min\Bigl(\tfrac{w - \log_2 N}{(c-1)\log_2 N},\ \log\log\tfrac{\min(\log_2 N,\ w - \log_2 N)}{\log_2 w}\Bigr)\Bigr)$$
probes per operation. With matching constructions this gives an exact criterion: in space $N^c$, constant amortized time is possible if and only if $w = O(\log N)$ or $w = N^{\Omega(1)}$. The same method gives $\Omega(\min(1/\varepsilon, \log\log\log N))$ probes per operation in space $N^{1+\varepsilon}$ with $w = 2\lceil\log_2 N\rceil$, uniformly in $\varepsilon \in (0, 1/16]$, which matches the $O(1/\varepsilon)$ trie for each fixed $\varepsilon < 1/4$ and improves the $\Omega(\log\log(1/\varepsilon))$ of [YZ26, Corollary 6.6]; and an exact criterion for constant-time deterministic dynamic filters (approximate membership with no false negatives and at most $\delta 2^w$ false positives). The method replaces the replay lemma of [YZ26] (Lemma 4.3), whose advice grows with $S$, by a variant that writes into the advice only the cells changed since a fixed baseline memory, read through a fixed public family of random cell samples; space then enters the induction only as a factor $C^L$ with $C = S/N$. Version 2 adds five groups of lower bounds proved with the same method (Section 5): randomized structures with constant-probe lookups and $O(N)$ cell changes in polynomial space need $\Omega(\log N)$ random bits (or Shannon entropy) when the word length is between a large multiple of $\log N$ and $N^{o(1)}$; a model in which key length, cell width and a free internal memory of up to $\sqrt N$ bits are separate parameters, which includes external memory with blocks of $N^{o(1)}$ bits; lower bounds on the failure probability of randomized structures with unlimited randomness, for example $2^{-(\log_2 N)^{25061}}$ for linear-space structures with 2-probe lookups and $2^{-(\log_2 N)^{O(1)}}$ for polylogarithmic cells and long keys; and, for structures whose lookups read memory in $k$ parallel rounds, amortized bounds of order $(\log\log N/\log\log\log N)^{1/k}$ when cells have $(\log N)^{O(1)}$ bits, keys at least $(1+\Omega(1))\log_2 N$ bits and space at most $N\cdot 2^{O(\log N/\log\log N)}$, which exceed the $\log\log\log N$ of [YZ26] for these structures (for one round and no internal memory, known static non-adaptive lower bounds already give more). All lower bounds are formalised in Lean 4 (89 declarations in 26 files, 42,134 lines, axioms `propext`, `Classical.choice`, `Quot.sound` only), building on the formalization that accompanies [YZ26]. The upper bounds and the transfer to random-access machines are proved on paper only; two of the constructions are also run as cell-probe simulations. This is a preprint, not peer reviewed.

# 1. Introduction and prior work

**The model.** We use the cell-probe model exactly as in [YZ26, §2]: memory is $S \ge 1$ cells holding words of $w$ bits, the set holds at most $N \ge 2$ keys from $\mathcal{W} = \{0,1\}^w$, the initial memory is arbitrary (free preprocessing), and each operation $\mathrm{Insert}(x)$, $\mathrm{Lookup}(x)$ and, where stated, $\mathrm{Delete}(x)$ is a deterministic decision tree that reads and writes cells. A *delete-free distinct sequence* consists of insertions of pairwise distinct keys and lookups, with at most $N$ insertions. The cost of a sequence is the total number of reads and writes. Lower bounds in this model hold for programs on a random-access machine (Proposition 8).

**Prior results.** [YZ26, Theorem 1.1] shows that with $O(N)$ cells and $w = 2\lceil\log_2 N\rceil$ some sequence of at most $2N$ insertions and lookups costs $\Omega(N\log\log\log N)$ probes. [YZ26, Theorem 1.3] extends this to every $w \ge \log_2 N$ in linear space: with the headroom $\Phi = \min(\log_2 N, w - \log_2 N)/\log_2 w$, constant amortized time is possible if and only if $\Phi = O(1)$. With more space, [YZ26, Corollary 6.6] gives $\Omega(\log\log(1/\varepsilon))$ probes per operation for $N^{1+\varepsilon}$ cells and small constant $\varepsilon$, while a trie achieves $O(1/\varepsilon)$ [YZ26, §7]. The proof of [YZ26] needs $C = S/N \le \beta$ for its base parameter $\beta$, which is at most a small power of $N$; it does not reach polynomial space $S = N^c$. [YZ26, §7, "Space"] states: for longer keys, the question that Sundar posed in 1991 asks for constant amortized time in space polynomial in $N$, and it remains open. We cite Sundar's paper [Sun91] only as cited in [YZ26]; we have not read it.

**This paper.** Theorem 3 answers that question for every constant $c > 1$: in space $N^c$, deterministic constant amortized time is possible exactly when $w = O(\log N)$ or $w = N^{\Omega(1)}$. Corollary 2 replaces the $\Omega(\log\log(1/\varepsilon))$ of [YZ26, Corollary 6.6] by $\Omega(\min(1/\varepsilon, \log\log\log N))$. Theorem 4 gives the corresponding criterion for deterministic dynamic filters. Table 1 places these next to the results of [YZ26]. Section 5 (new in version 2) applies the method to randomized structures (Theorems 10, 11 and 13), to a model with separate key, cell and internal-memory sizes (Theorem 12), and to lookups that read memory in a bounded number of parallel rounds (Theorem 14); Table 2 lists these results.

**Method and credit.** The argument is that of [YZ26]: an adversary game against a "player", a pinning lemma, a chase and replay of snapshots, and an induction on lookup depth. We change one step. The replay lemma [YZ26, Lemma 4.3] reveals the contents of a random sample of about $4pS$ cells, so its advice grows linearly in $S$. Our Delta-Replay lemma (Lemma 5, Figure 1) fixes a baseline memory $M_{\mathrm{base}}$ and a public family of samples $Z_1, \dots, Z_K$ chosen once by the probabilistic method; the advice names one sample $Z_\alpha$ and reveals only the cells of $Z_\alpha$ that differ from $M_{\mathrm{base}}$. Since the player's memory after a short history differs from its starting memory in at most $W$ cells, the advice is $O(pWw)$ bits instead of $O(pSw)$, and the restriction $C \le \beta$ disappears. Space then appears only as the factor $C^L$ in the size condition on the universe (Theorem 6), which is what Theorems 3 and 4 trade against $w$. The formal proof extends the Lean 4 formalization that accompanies [YZ26] (Section 5).

**Search.** We found no earlier proof of the statements of Corollary 2, Theorem 3 or Theorem 4 (arXiv, the Zenodo/DataCite index, GitHub including repositories and code mentioning arXiv:2612.15100 or the Lean namespace `CellProbeMembership`, and web search, on December 16, 2026; OpenAlex rate-limited the automated search that day, and a manual OpenAlex lookup listed no citing works of [YZ26]). The closest hits treat other regimes: key-value dictionaries reduced to [YZ26], and succinct dynamic dictionaries near the information-theoretic space bound. For the results of Section 5 we also searched arXiv, the Zenodo/DataCite index and GitHub on December 16, 2026 for lower bounds on random bits, failure probability, external-memory and non-adaptive or bounded-adaptivity dynamic dictionaries (OpenAlex was rate-limited again). The closest works are discussed in Section 5: [Kus22] for random bits and failure probability, external-memory membership lower bounds [VZ13, WYZ09, IP12, YiZ10] for Theorem 12(b), and static non-adaptive lower bounds [LPPPYZ24] for parallel lookups. This is not a claim of priority.

```{=latex}
\begin{figure}[t]
\centering
% Figure 1 (schematic): the Delta-Replay advice. Drawn with TikZ; no data.
\begin{tikzpicture}[x=0.62cm,y=0.62cm,font=\footnotesize]
  \def\n{18}
  % row labels
  \node[anchor=east] at (-0.3,3.5) {$M_{\mathrm{base}}$ (fixed)};
  \node[anchor=east] at (-0.3,2.0) {$M^{(0)}$ (current)};
  \node[anchor=east] at (-0.3,0.5) {public sample $Z_\alpha$};
  % cells
  \foreach \i in {0,...,17} {
    \draw (\i,3) rectangle ++(1,1);
    \draw (\i,1.5) rectangle ++(1,1);
  }
  % W_0 = cells where M^(0) differs from M_base: hatched
  \foreach \i in {2,5,6,11,15} {
    \fill[pattern=north east lines] (\i,1.5) rectangle ++(1,1);
    \draw (\i,1.5) rectangle ++(1,1);
  }
  % Z_alpha: dots under the sampled cells
  \foreach \i in {1,5,8,12,15,17} {
    \fill (\i+0.5,0.5) circle (0.16);
    \draw[densely dotted] (\i+0.5,0.75) -- (\i+0.5,1.5);
  }
  % Z_alpha intersect W_0: revealed in the advice (thick frame)
  \foreach \i in {5,15} {
    \draw[line width=1.6pt] (\i,1.5) rectangle ++(1,1);
  }
  % legend
  \begin{scope}[shift={(0,-1.4)}]
    \fill[pattern=north east lines] (0,0) rectangle ++(0.8,0.8); \draw (0,0) rectangle ++(0.8,0.8);
    \node[anchor=west] at (0.9,0.4) {$W_0$: changed since $M_{\mathrm{base}}$ ($|W_0|\le W$)};
    \fill (11.4,0.4) circle (0.16);
    \node[anchor=west] at (11.7,0.4) {$Z_\alpha$: read from $M_{\mathrm{base}}$ for free};
  \end{scope}
  \begin{scope}[shift={(0,-2.6)}]
    \draw[line width=1.6pt] (0,0) rectangle ++(0.8,0.8);
    \node[anchor=west] at (0.9,0.4) {$Z_\alpha\cap W_0$: the only cell contents written into the advice (about $4pW$ cells, not $pS$)};
  \end{scope}
\end{tikzpicture}
\caption{Schematic of the Delta-Replay advice (Lemma 5). Top: a fixed baseline memory; middle: the current memory, which differs from it on the hatched set $W_0$ of at most $W$ cells; bottom: one sample $Z_\alpha$ from a public family fixed in advance. A replayed lookup bypasses every read of a cell of $Z_\alpha$: cells of $Z_\alpha \mathbin{\backslash} W_0$ are read from $M_{\mathrm{base}}$, and only the framed cells $Z_\alpha \cap W_0$ are written into the advice. Cell count and positions are illustrative.}
\end{figure}
```

```{=latex}
\begin{table}[t]
\centering\small
\caption{Deterministic dynamic membership: amortized probes per operation on some sequence of at most $2N$ operations. Entries for [YZ26] are read in arXiv:2612.15100v1. Upper bounds marked ``paper'' are proved here on paper only; lower bounds of this paper are formalised in Lean 4.}
\begin{tabular}{@{}llll@{}}
\toprule
Source & Space $S$ & Word length $w$ & Amortized probes \\
\midrule
{[YZ26]}, Thm 1.1 & $O(N)$ & $2\lceil\log_2 N\rceil$ & $\Omega(\log\log\log N)$ \\
{[YZ26]}, Thm 1.3 & $O(N)$ & any $w \ge \log_2 N$ & $O(1)$ iff $\Phi = O(1)$; else $\Omega(\log\log\Phi)$ \\
{[YZ26]}, Cor 6.6 & $\le N^{1+\varepsilon}$ & $2\lceil\log_2 N\rceil$ & $\Omega(\log\log(1/\varepsilon))$, small const.\ $\varepsilon$ \\
trie, as in [YZ26, §7] & $N^{1+\varepsilon}$ & $2\lceil\log_2 N\rceil$ & $O(1/\varepsilon)$ \\
{[YZ26]}, §7 & $N^{O(1)}$ & longer keys & open (question attributed to Sundar 1991) \\
\midrule
Cor.~2 (here) & $\le N^{1+\varepsilon}$ & $2\lceil\log_2 N\rceil$ & $\Omega(\min(1/\varepsilon, \log\log\log N))$, $\varepsilon \le 1/16$ \\
Thm 3 (here) & $\le N^{c}$, $c>1$ & $w/\log N \to\infty$, $w = N^{o(1)}$ & $\omega(1)$; rate in Thm 3(a) \\
Thm 3(c) (here, paper) & $\le N^{c}$ & $O(\log N)$ or $N^{\Omega(1)}$ & $O(1)$ \\
Thm 4 (here) & $CN$ & filters, error $\delta$ & $O(1)$ iff $\Psi = O(1)$ \\
\bottomrule
\end{tabular}
\end{table}
```

# 2. Results

Throughout, $A_0 := 4$, $A_L := 40A_{L-1}^2 = \tfrac{1}{40}\,160^{2^L}$, $c_0 := 2^{15}$ and $\beta_0 := c_0^3$, as in [YZ26]. For a memory $M$, a set $X \subseteq \mathcal{W}$ and $\delta \in [0,1)$, a structure is *$\delta$-valid for $X$ on $M$* if $\mathrm{Lookup}(x)$ run on $M$ answers 1 for every $x \in X$ and for at most $\delta 2^w$ keys $x \notin X$. A *deterministic $\delta$-filter* is $\delta$-valid for the current set at every step of every valid sequence, including the start; $\delta = 0$ is exact membership. A structure with $S$ cells embeds into $CN$ cells with $C := \max(1, \lceil S/N\rceil)$.

**Theorem 1** (trade-off for any space and any error; Lean form). Let $N \ge 16$, $w \ge \lceil\log_2 N\rceil + 2$, an integer $C \ge 1$, $S = CN$, $\delta \ge 0$ and $\Lambda := 1 + \delta 2^w/N$. Let $d \ge 1$ and let $\beta \ge \max(10^6, w)$ be an integer with $\beta^{E(d)} \le N$ and $C^d\beta^{E(d)}\Lambda N \le 2^w$, where $E(d) :=$ `depthExp d` $\le 128^{2^d}$ is the explicit exponent defined in `Solution/Defs.lean` ($E(1) = 199$, $E(2) = 25059$). No bound $C \le \beta$ is assumed. Let $\mathcal{D}$ use $S$ cells and any initial memory.
(a) If after every sequence of at most $N$ distinct insertions $\mathcal{D}$ is $\delta$-valid and every lookup makes at most $d$ probes, and $\beta \ge 10^6\cdot 21^d$, then some sequence of at most $N$ distinct insertions changes cells more than $\lfloor\beta/(10^6\cdot21^d)\rfloor N$ times.
(b) Let $t_{\mathrm{ins}}, t_{\mathrm{look}} \ge 0$ with $\lfloor 2t_{\mathrm{look}}\rfloor + 1 = d$, starting from the all-zero memory. If on every delete-free distinct sequence of $m \in [N,2N]$ operations $\mathcal{D}$ is $\delta$-valid at every step and makes at most $t_{\mathrm{ins}}m_{\mathrm{ins}} + t_{\mathrm{look}}m_{\mathrm{look}}$ probes, then $t_{\mathrm{ins}} > \beta/(10^7(d+1)21^d) - 2$.

This is the statement of `theorem1a_delta_amq_cell_changes` (a) and `theorem1b_delta_amq_amortized_query` (b) (Appendix A); `theorem1a_delta_amq_worst_case_query` is a variant of (a) for sequences ending in lookups. The paper proof in Section 4 follows [YZ26] and gives the same statements with the constants of [YZ26]: $2A_d$ in place of $E(d)$, $21^d$ and $2(d+1)21^d$ in place of $10^6\cdot21^d$ and $10^7(d+1)21^d$, $\beta \ge \max(\beta_0, w)$, $N \ge 2$, $w \ge \lceil\log_2 N\rceil$ and real $C \ge 1$; we call this the *$A_d$-form* of Theorem 1. We do not compare $E(d)$ with $2A_d$, so neither form is derived from the other. The paper proofs of Corollary 2, Theorem 3(a), (b) and Theorem 4(a) use the $A_d$-form; their Lean proofs use the Lean form.

**Corollary 2** (space $N^{1+\varepsilon}$). Let $w = 2\lceil\log_2 N\rceil$ and $S \le N^{1+\varepsilon}$, and consider deterministic exact membership structures.
(a) For constants $\varepsilon, \eta > 0$ with $\varepsilon < 1 - \eta$ and $d := \lfloor(1-\eta)/\varepsilon\rfloor$, for all large $N$, a structure whose lookups make at most $d$ probes changes cells more than $N^{1 + \eta/(4A_d)}$ times on some sequence of at most $N$ distinct insertions.
(b) For constants $\varepsilon \in (0,1/4)$ and $\eta \in (0, 1-2\varepsilon)$, for all large $N$, every structure errs or makes more than $\frac{d-1}{2}m$ probes on some delete-free distinct sequence of $m \in [N,2N]$ operations, where $d = \lfloor(1-\eta)/\varepsilon\rfloor \ge 2$.
(c) There is an absolute $N_0$ such that for all $N \ge N_0$, all $\varepsilon \in (0, 1/16]$ and all $S \le N^{1+\varepsilon}$, every structure errs or makes more than $\min\bigl(\tfrac12\log_2\log_2\tfrac{\log_2 N}{\log_2 w} - \tfrac52,\ \tfrac{1}{8\varepsilon} - \tfrac32\bigr)\cdot m$ probes on some delete-free distinct sequence of $m \in [N,2N]$ operations.

Part (c) is $\Omega(\min(1/\varepsilon, \log\log\log N))$ probes per operation. In Lean, parts (a) and (b) hold with $E(d)$ in place of $A_d$ (`cor2a_superlinear_space_cell_changes`, `cor2b_superlinear_space_sharp_amortized`), and part (c) is `cor2c_superlinear_space_uniform` as stated.

**Theorem 3** (polynomial space). Fix a constant $c > 1$ and consider deterministic exact membership structures with $S \le N^c$ cells of $w \ge \lceil\log_2 N\rceil$ bits.
(a) If $w/\log_2 N \to \infty$ and $\log_2 w/\log_2 N \to 0$, then for every constant $T$ and all large $N$, every structure errs or makes more than $Tm$ probes on some delete-free distinct sequence of $m \in [N, 2N]$ operations; this also holds, with an arbitrary additive start-up credit and from an arbitrary initial memory, on sequences of any length $m \ge m_0 \ge N$ with deletions. Quantitatively, if $N \ge 16$, $w \ge \lceil\log_2 N\rceil + 2$, $w \ge 10^7(\log_2 w)^7$, $Q := \min(\log_2 N, w - \log_2 N)/\log_2 w \ge 2^{64}$ and $(w - \log_2 N)/((c-1)\log_2 N + 1) \ge 8$, then every structure errs or makes more than
$$\min\Bigl(\tfrac12\log_2\log_2 Q - \tfrac52,\ \ \tfrac14\,\tfrac{w - \log_2 N}{(c-1)\log_2 N + 1} - \tfrac32\Bigr)\cdot m$$
probes on some delete-free distinct sequence of $m \in [N,2N]$ operations.
(b) Fix an integer $d \ge 1$ and $\eta > 0$. If eventually $w \ge ((c-1)d + 1 + \eta)\log_2 N$ and $\log_2 w/\log_2 N \to 0$, then for all large $N$, a structure whose lookups make at most $d$ probes changes cells more than $N^{1 + \min(1,\eta)/(4A_d)}$ times on some sequence of at most $N$ distinct insertions, from any initial memory.
(c) If $w \le K\log_2 N$ for a constant $K \ge 1$, or $w \ge N^{1/K}$, then for every $N \ge 2$ there is a deterministic structure with at most $\lfloor N^c\rfloor$ cells that performs insertions, deletions and lookups in $O_{c,K}(1)$ amortized probes per operation on sequences of any length.

So for each constant $c > 1$, space $N^c$ admits deterministic constant amortized time if and only if $w = O(\log N)$ or $w = N^{\Omega(1)}$. We expect part (b) to be sharp up to $\eta\log_2 N$ bits, by a trie with a root array of $\Theta(N^c)$ cells and $d-1$ levels of branching $\Theta(N^{c-1})$; we do not prove this here. In Lean, part (a) is `thm3a_poly_space_superconstant`, `thm3a_poly_space_quantitative` and `thm3a_poly_space_long_with_deletions`; part (b) is `thm3b_poly_space_sharp_d_probe_cell_changes` with $E(d)$ in place of $A_d$. Part (c) is proved on paper only.

**Theorem 4** (deterministic filters). Let $N \ge 2$, $w \ge \lceil\log_2 N\rceil$, $S = CN$ with $1 \le C < 2^w/N$, and $\delta \in [0,1)$. Put $\log_2 M := \min(w - \log_2 N, \log_2(1/\delta))$ (with $\log_2(1/0) = \infty$) and
$$\Psi := \min\Bigl(\frac{\log_2 N}{\log_2 w},\ \frac{\log_2 M}{\log_2(Cw)}\Bigr).$$
(a) If $\Psi \to \infty$, then for every constant $T$ and all large $N$, every deterministic $\delta$-filter with $CN$ cells fails $\delta$-validity or makes more than $Tm$ probes on some delete-free distinct sequence of $m \in [N,2N]$ operations. In particular, with $S \le CN$ for a constant $C$ and $w = 2\lceil\log_2 N\rceil$, this holds whenever $\delta = (\log_2 N)^{-\omega(1)}$.
(b) If $\Psi \le K$ for a constant $K \ge 1$, there is a deterministic $\delta$-filter with $O_K(CN)$ cells that performs every valid sequence of at most $2N$ insertions (of absent keys), deletions (of present keys) and lookups with $O_K(1)$ amortized probes per operation.

In Lean, part (a) is `thm4a_amq_headroom_superconstant` (for $C = C(N)$, $\delta = \delta(N)$ with $\Psi \to\infty$), with the explicit rate `thm4a_amq_quantitative`, the linear-space rate `thm4a_amq_linear_space_quantitative` ($\frac12\log_2\log_2 Q - \frac52$ probes per operation) and `thm4a_amq_linear_space_polylog_barrier`. Part (b) is proved on paper only. With $S = O(N)$ and $w = 2\lceil\log_2 N\rceil$, part (b) gives constant time for $\delta = (\log_2 N)^{-O(1)}$, so the threshold for linear-space deterministic filters is at $\delta = 1/\mathrm{polylog}(N)$.

# 3. The Delta-Replay lemma and the induction

We use the definitions of [YZ26, §2] for schemes (Definition 2.2: a family of read-only trees $R^v_x$ of depth $L$ on a key set $U$, indexed by advice strings $v$ of $B$ bits, with active sets $F(v)$ of density $\rho$), $\Lambda$-valid states (Definition 2.3), $\mathrm{agree}(v,v')$, the first cell $a(x,v)$ read by $R^v_x$, and players (Definition 2.5). $\mathrm{dist}(M, M')$ is the number of cells where $M$ and $M'$ differ.

**Lemma 5** (Delta-Replay). Let $w \ge 4$ and $1 \le S \le 2^w$, and let $\mathcal{S}$ be a scheme of depth $L \ge 1$ on $U \subseteq \mathcal{W}$ with $B$ bits of advice and density $\rho \in (0,1]$ whose active trees begin with a read. Fix $M_{\mathrm{base}} \in \mathcal{W}^S$, an integer $r \ge 10/\rho$ and reals $D, W \ge 1$ with $B, r, D, W \le 2^w$. There is a scheme $\mathcal{S}'$ of depth $L-1$ on $U$ with density $\rho/3$ and at most
$$B' := (r+1)B + c_0\Bigl(\frac{W}{\rho r} + D\Bigr)w$$
bits of advice, depending only on $\mathcal{S}$, $M_{\mathrm{base}}$, $r$, $D$, $W$, such that: for every $X$, $\Lambda \ge 1$ and states $(M^{(0)}, v^{(0)}), \dots, (M^{(r)}, v^{(r)})$ of $\mathcal{S}$ with (a) $\mathrm{dist}(M_{\mathrm{base}}, M^{(0)}) \le W$ and $\sum_{j=1}^r \mathrm{dist}(M^{(j-1)}, M^{(j)}) \le D$, (b) $\mathrm{agree}(v^{(i)}, v^{(j)}) < \rho|U|/(4(r+1)^2)$ for $i < j$, and (c) each $(M^{(j)}, v^{(j)})$ $\Lambda$-valid for $X$, some advice $v'$ makes $(M^{(0)}, v')$ an $(r+1)\Lambda$-valid state of $\mathcal{S}'$ for $X$.

*Proof.* Put $p := 10/(\rho(r+1)) \le 1$, $W_1 := \lfloor W\rfloor$, $m := \lfloor 4pW\rfloor$, $d_0 := \lfloor D\rfloor$.

*Step 1: a public family of samples.* Let $\mathcal{I}$ be the set of pairs $(\mathbf{v}, W_0)$ with $\mathbf{v} = (v^{(0)}, \dots, v^{(r)})$ satisfying (b) and $W_0 \subseteq [S]$, $|W_0| \le W_1$. There are at most $2^{(r+1)B}$ tuples and at most $\sum_{k \le W_1}\binom{S}{k} \le (W_1+1)S^{W_1} \le 2^{w(W_1+1)+1}$ sets, so $|\mathcal{I}| \le 2^{(r+1)B + w(W_1+1)+1}$. Let $K := \lfloor(r+1)B\rfloor + w(W_1+1) + 3$, so $|\mathcal{I}|2^{-K} < 1/2$. Draw $Z_1, \dots, Z_K \subseteq [S]$ independently, each containing each cell independently with probability $p$. Fix $(\mathbf{v}, W_0) \in \mathcal{I}$ and one draw $Z_\alpha$. (1) As in [YZ26, Lemma 4.3]: with $I(x) := \{j : x \in F(v^{(j)})\}$, at least $\frac12\rho|U|$ keys have $|I(x)| \ge \frac12\rho(r+1)$; by (b), fewer than $\binom{r+1}{2}\rho|U|/(4(r+1)^2) < \frac18\rho|U|$ keys have $a(x,v^{(i)}) = a(x,v^{(j)})$ for some $i < j$ in $I(x)$; so more than $\frac38\rho|U|$ keys are *good* (many active indices, distinct first cells). A good key misses $Z_\alpha$ with probability at most $(1-p)^{\rho(r+1)/2} \le e^{-5} < 1/100$, so by Markov's inequality, with probability more than $3/4$ fewer than $1/25$ of the good keys miss $Z_\alpha$, and then more than $\frac{24}{25}\cdot\frac38\rho|U| > \frac13\rho|U|$ keys $x$ have $x \in F(v^{(j)})$ and $a(x,v^{(j)}) \in Z_\alpha$ for some $j$. (2) $\mathbb{E}|Z_\alpha \cap W_0| = p|W_0| \le pW$, so by Markov's inequality $\Pr[|Z_\alpha \cap W_0| > 4pW] \le 1/4$ (and it is $0$ if $W_0 = \emptyset$); since $|Z_\alpha \cap W_0|$ is an integer, $|Z_\alpha\cap W_0| \le 4pW$ iff $|Z_\alpha\cap W_0| \le m$. A draw fails (1) or (2) with probability less than $1/2$, all $K$ draws fail with probability less than $2^{-K}$, and a union bound over $\mathcal{I}$ leaves probability less than $1/2$ that some pair has no good index. Fix a family $\mathcal{Z} = (Z_1, \dots, Z_K)$ in which every $(\mathbf{v}, W_0) \in \mathcal{I}$ has an index $\alpha$ satisfying (1) and (2).

*Step 2: the scheme $\mathcal{S}'$.* An advice string $v'$ is either a fallback $\bot$ (active set $U$, constant-0 trees of depth 0) or a quadruple $(\alpha, \mathbf{v}, f, \Delta)$: an index $\alpha \le K$, a tuple $\mathbf{v} = (v_0, \dots, v_r)$, a partial map $f : [S] \rightharpoonup \mathcal{W}$ with $|\mathrm{dom} f| \le m$, and a partial map $\Delta : [S] \times \{1, \dots, r\} \rightharpoonup \mathcal{W}$ with $|\mathrm{dom}\,\Delta| \le d_0$. For a cell $z$ and $j \le r$ let $\mathrm{val}_j(z)$ be $\Delta(z, i^*)$ for the largest $i^* \le j$ with $(z, i^*) \in \mathrm{dom}\,\Delta$, if any; otherwise $f(z)$ if $z \in Z_\alpha \cap \mathrm{dom} f$; otherwise $M_{\mathrm{base}}(z)$ if $z \in Z_\alpha$; otherwise undefined. Let $F'(v')$ be the set of $x \in U$ with $x \in F(v_j)$ and $a(x, v_j) \in Z_\alpha$ for some $j$, and admit $v'$ only if $|F'(v')| \ge \rho|U|/3$. For $x \in F'(v')$ let $j(x)$ be the least such $j$, and obtain $R^{v'}_x$ from $R^{v_{j(x)}}_x$ by bypassing each read of a cell $z$ with $\mathrm{val}_{j(x)}(z)$ defined. The root read is bypassed, so the depth is at most $L-1$. $F'$ and $R^{v'}$ depend only on $v'$, $\mathcal{S}$, $\mathcal{Z}$ and $M_{\mathrm{base}}$. Counting with $S, B, r, D, W \le 2^w$ and $w \ge 4$: $K \le 2^{2w+2}$; at most $2^{(r+1)B}$ tuples; at most $(m+1)(S2^w)^m \le 2^{w+3}2^{8pWw}$ maps $f$ (using $m \le 4W \le 2^{w+2}$); at most $(d_0+1)(Sr2^w)^{d_0} \le 2^{w+1}2^{3wD}$ maps $\Delta$. Hence $|V'| \le 2^{(r+1)B + 8pWw + 3wD + 4w + 7}$. Since $8pWw \le 80Ww/(\rho r)$ and $4w + 7 \le 6wD$, the excess over $(r+1)B$ is at most $80(W/(\rho r) + D)w \le c_0(W/(\rho r) + D)w$, so $|V'| \le 2^{B'}$.

*Step 3: simulation.* Given states with (a)–(c), let $W_0 := \{z : M^{(0)}(z) \ne M_{\mathrm{base}}(z)\}$; by (a), $(\mathbf{v}, W_0) \in \mathcal{I}$. Take $\alpha$ from Step 1, $f := M^{(0)}$ on $Z_\alpha \cap W_0$, and $\Delta(z, j) := M^{(j)}(z)$ whenever $M^{(j)}(z) \ne M^{(j-1)}(z)$; by (a), $|\mathrm{dom}\,\Delta| \le d_0$. For every $z$ and $j$: if $\mathrm{val}_j(z) = \Delta(z, i^*)$ then $z$ did not change between steps $i^*$ and $j$, so $\mathrm{val}_j(z) = M^{(j)}(z)$; otherwise $M^{(j)}(z) = M^{(0)}(z)$, and $\mathrm{val}_j(z)$ equals $f(z) = M^{(0)}(z)$ on $Z_\alpha \cap W_0$, equals $M_{\mathrm{base}}(z) = M^{(0)}(z)$ on $Z_\alpha \mathbin{\backslash} W_0$, and is undefined off $Z_\alpha$, where $R^{v'}_x$ reads $M^{(0)}(z) = M^{(j)}(z)$. So $R^{v'}_x(M^{(0)}) = R^{v^{(j(x))}}_x(M^{(j(x))})$ for every $x \in F'(v')$. By (c), every $x \in X \cap F'(v')$ answers 1, and the keys answering 1 lie in the union of $r+1$ sets of size at most $\Lambda N$. $\square$

Lean proves Lemma 5 as `probe1_resolution_delta_collapse` (Appendix A) in a form with different constants: it assumes $w \ge 24$ and $p \le 1/8$, bounds the advice by $\lceil 8pWw + (r+1)B + 3Dw + 5w\rceil$, and allows the $j$-th snapshot to be valid for any superset $X_j \supseteq X$.

**Theorem 6** (the induction with any space; Lean form). Let $L \ge 0$ and $a, b, c, \lambda, k_C \ge 0$ be integers, and put $e := \mathrm{eMax}(L, a, b, c, \lambda)$, $d_B := \mathrm{dParam}(L, a, b)$ and $e_H := \mathrm{eParam}(L, a, b)$, explicit exponents defined by recursion on $L$ in `Solution/Defs.lean` and `Solution/Params.lean`. Let $N \ge 16$, $w \ge \lceil\log_2 N\rceil + 2$, integers $C, T' \ge 1$, $S = CN$, an integer $\beta \ge \max(10^6, w, 10^6\cdot21^L T')$ and a real $\Lambda_0 \ge 1$ with $\beta^{e} \le N$ and $N C^{k_C + L}\Lambda_0\beta^{e} \le 2^w$. Let $\mathcal{S}$ be a scheme of depth $L$ on $U \subseteq \mathcal{W}$ over $S$ cells with $B$ bits of advice and density $\rho$, where $\beta^{-a} \le \rho \le 1$, $B \le N/\beta^{d_B}$ and $|U| \ge 2^w/(C^{k_C}\beta^{c})$. Let $1 \le N' \le N$ with $N' \ge N/\beta^{b}$, $1 \le \Lambda \le \Lambda_0\beta^{\lambda}$, and let $X_0$ with $|X_0| + N' \le N$ and a $\Lambda$-valid initial state for $X_0$ be given. Then for every player there is a valid history of at most $\beta^{e_H}$ batches after some prefix of which the player's state is not $\Lambda$-valid, or on which the player's total cost exceeds $T'N'$.

This is `inductive_depth_lower_bound` (Appendix A). We explain the argument in the notation of [YZ26], where it reads as follows (the *$A_L$-form*): for integers $N \ge 2$, $w \ge 1$, $L \ge 0$, $s \ge 1$, reals $T, C \ge 1$ with $S = CN$ an integer, and an integer $\beta \ge \max(\beta_0, w, 21^L T)$ (no bound $C \le \beta$), a scheme of depth $L$ on $U$ with $B$ bits of advice and density $\rho$, $\Lambda \ge 1$ and $|X_0| + N' \le N$, $N' \ge 1$, satisfying (H1) $\rho \ge \beta^{-s}$ and $N' \ge N/\beta^s$, (H2) $B \le N/\beta^{A_L s}$, (H3') $N \ge \beta^{2A_L s}$ and $|U| \ge C^L\beta^{2A_L s}\Lambda N$, no player survives all histories of at most $\beta^{A_L s}$ batches. In the Lean form the two conditions on $|U|$ and $2^w$ together give $|U| \ge N C^{L}\Lambda_0\beta^{e - c}$, the counterpart of (H3').

*Proof of the $A_L$-form.* This is a proof relative to [YZ26]: we follow the proof of [YZ26, Theorem 5.1] (which is itself formalised in the ancillary Lean files of [YZ26]) and give in full only the steps that change; every other step is that of [YZ26] verbatim. The Lean form is proved formally by `inductive_depth_lower_bound`, also by induction on $L$, with its own exponents $e$, $d_B$, $e_H$. For $L = 0$, (H3') is (H3) of [YZ26] and [YZ26, Lemma 3.1] applies. For $L \ge 1$ write $A := A_{L-1}$, so $A_L = 40A^2$, and suppose a player survives all histories of at most $\beta^{40A^2s}$ batches. Let $M_{\mathrm{base}} := M_\emptyset$, the player's memory for the empty history (each recursive use fixes its own). Use the parameters of [YZ26, Table 2]: $r = \beta^{4As}$, $\varepsilon = \rho/(4(r+1)^2)$, $n = \lfloor N/\beta^{8As}\rfloor$, $D = 20Trn$, $q = \lfloor N/\beta^{22A^2s}\rfloor$, $u = \varepsilon q|U|/(Sw)$, and in addition $W := TN' \ge 1$. Since $2^w \ge |U| \ge \beta^{80A^2s} \ge c_0^3$, $w \ge 4$.

(N1) *Pinning* [YZ26, Lemma 4.2] is unchanged; its proof uses only $q \le S$. The bounds $1 \le q \le N \le S$, $\varepsilon \le \rho/2$ and $c_0w(B+w)/\varepsilon \le q$ do not involve $C$. With $S = CN$ and (H3'),
$$u = \frac{\varepsilon q|U|}{CNw} \ge \frac{\beta^{-s}}{16\beta^{8As}}\cdot\frac{N}{2\beta^{22A^2s}}\cdot\frac{C^L\beta^{80A^2s}\Lambda N}{CN\beta} \ge C^{L-1}\beta^{50A^2s}\Lambda N,$$
since $8A^2s \ge 8As + s + 2$ and $\beta > 32$; so $u \ge N \ge q \ge c_0w(B+w)/\varepsilon$.
(N2) *Inner use* [YZ26, Claim 5.2] at depth $L-1$, slack $20As$, cost $21T$: the conditions other than (H3') do not involve $C$. For (H3'), $|U^\circ| \ge u/c_0 \ge C^{L-1}\beta^{40A^2s}\Lambda N$.
(N3) *Delta-Replay.* Lemma 5 applies with $M_{\mathrm{base}} = M_\emptyset$ and $W = TN'$: $r \ge 10\beta^s \ge 10/\rho$, and from (H3') with $L \ge 1$, $S = CN \le C^LN < 2^w$, $W \le \beta N < 2^w$, and $r, D, B \le N < 2^w$.
*Completed chase* [YZ26, Claim 5.3]: for a short history $G$ the player survives, so $\mathrm{cost}(G) \le TN' = W$, and by the triangle inequality over the prefixes of $G$, $\mathrm{dist}(M_{\mathrm{base}}, M_G) \le \mathrm{cost}(G) \le W$. So (a)–(c) of Lemma 5 hold and give $v'$ with $(M_G, v')$ $(r+1)\Lambda$-valid in $\mathcal{S}'$.
(N4) *Outer use* [YZ26, §5.4] at depth $L-1$, slack $s+1$, cost $4T$, $\Lambda' := (r+1)\Lambda$. For (H2): $(r+1)B \le \frac13N/\beta^{A(s+1)}$; $c_0Ww/(\rho r) \le c_0\beta^{s+2-4As}N \le \frac13N/\beta^{A(s+1)}$ because $4As - s - 2 \ge A(s+1) + 1$ and $\beta > 3c_0$; $c_0Dw \le 20c_0\beta^{2-4As}N \le \frac13N/\beta^{A(s+1)}$. For (H3'): $N \ge \beta^{2A(s+1)}$ and $|U| \ge C^L\beta^{80A^2s}\Lambda N \ge C^{L-1}\beta^{2A(s+1)}\Lambda'N$, since $80A^2s \ge 2A(s+1) + 4As + 1$.
(N5) *Room* [YZ26, Claim 5.4] involves neither $C$ nor $S$.
The induction hypothesis at depth $L-1$ then contradicts survival, as in [YZ26]. $\square$


In the bookkeeping of [YZ26, §5.5] (arXiv:2612.15100v1), the bound $C \le \beta$ is used in (N1) to bound $u$, in (N3) to get $S = CN \le \beta N \le 2^w$, and in (N4) to bound the term $c_0Sw/(\rho r)$ of the advice of [YZ26, Lemma 4.3]. Lemma 5 replaces $S$ by $W$ in that term, and the factor $C^L$ in (H3') takes care of (N1) and (N3).

# 4. Proofs of the main results

Figure 2 shows which statement is used to prove which, and how each is checked.

**Lemma 7** (a floor of one half). Every deterministic exact membership structure with $N \ge 2$ errs or makes at least $m - 1 \ge m/2$ probes on one of two delete-free distinct sequences of length $m = N$.

*Proof.* Fix a key $x$. The tree of $\mathrm{Lookup}(x)$ does not depend on the memory. If it is a single leaf answering $b$, the structure errs on $N$ lookups of $x$ (if $b = 1$) or on $\mathrm{Insert}(x)$ followed by $N - 1$ lookups of $x$ (if $b = 0$). Otherwise every lookup of $x$ makes at least one probe, so $N$ lookups of $x$ cost at least $N$. $\square$

*Proof of Theorem 1 ($A_d$-form).* (a) As in [YZ26, Lemma 2.6 and Theorem 6.1(a)], with one change: on every memory $M_H$ reached by inserting $X_H$ ($|X_H| \le N$, including $H = \emptyset$), $\delta$-validity gives that $\mathrm{Lookup}(x)$, hence $R_x$ by [YZ26, Lemma 2.1], answers 1 on all of $X_H$ and on at most $|X_H| + \delta 2^w \le \Lambda N$ keys, so $(M_H, v_0)$ is $\Lambda$-valid. Apply the $A_L$-form of Theorem 6 with $L = d$, $s = 1$, $T = \beta/21^d$, $U = \mathcal{W}$, $B = 0$, $\rho = 1$, $X_0 = \emptyset$, $N' = N$; (H3') is the hypothesis $C^d\beta^{2A_d}\Lambda N \le 2^w$.
(b) Adapt [YZ26, Lemma 6.2] (cleaning). Let $k := \lceil t_{\mathrm{ins}}\rceil + 1$ and $N' := \lfloor(N-1)/k\rfloor$, and suppose $t_{\mathrm{ins}} \le \beta/(2(d+1)21^d) - 2$; then $2(d+1)k \le \beta/21^d$, $4k \le \beta$ and $N' \ge N/(4k) \ge N/\beta$. The cleaned player of [YZ26, Lemma 6.2] performs lookups that make more than $d$ probes until none remains, from the initial memory and after each batch. As there, fewer than $N$ cleaning lookups occur on any history of at most $N'$ insertions (otherwise a delete-free distinct prefix of length in $[N, 2N]$ costs more than $t_{\mathrm{ins}}m_{\mathrm{ins}} + t_{\mathrm{look}}m_{\mathrm{look}}$). So every history $H$ is reached by an operation trace $\Pi_H$ of length at most $2N - 2$. Padding $\Pi_H$ with lookups to length at least $N$ gives a delete-free distinct sequence on which the structure is $\delta$-valid at step $|\Pi_H|$, where memory and set are $M_H$ and $X_H$. As $M_H$ is clean, $R_x(M_H)$ equals the answer of $\mathrm{Lookup}(x)$ for every $x$, so $(M_H, v_0)$ is $\Lambda$-valid; $\mathrm{dist}(M_\emptyset, M_H) \le \mathrm{cost}(H)$ as before. The $A_L$-form of Theorem 6 with $L = d$, $s = 1$, $T = 2(d+1)k$ gives a contradiction. $\square$

*Proof of Corollary 2.* Embed into $CN$ cells with $C := \max(1, \lceil S/N\rceil) \le 2N^\varepsilon$; $2^w \ge N^2$. For $d = \lfloor(1-\eta)/\varepsilon\rfloor$, $C^d \le 2^dN^{1-\eta}$, so $2^w/(C^dN) \ge N^\eta/2^d$. Take $\beta := \lfloor(N^\eta/2^d)^{1/(2A_d)}\rfloor$, so $\beta^{2A_d} \le \min(N, 2^w/(C^dN))$ and $\beta = \Theta(N^{\eta/(2A_d)})$ for fixed $\varepsilon, \eta$. (a) For large $N$, $\beta \ge \max(\beta_0, w, 21^d)$ and $(\beta/21^d)N > N^{1+\eta/(4A_d)}$; apply the $A_d$-form of Theorem 1(a). (b) For $d \ge 2$ and large $N$, $\beta/(2(d+1)21^d) - 2 > (d-1)/2$; the $A_d$-form of Theorem 1(b) with $t_{\mathrm{ins}} = t_{\mathrm{look}} = (d-1)/2$. (c) Let $X := \log_2 N/\log_2 w$ and $d := \min(\lfloor 1/(2\varepsilon)\rfloor, \lfloor\frac12\log_2\log_2 X\rfloor - 4)$. We prove the bound $c_1\min(1/\varepsilon, \log_2\log_2 X)\cdot m$ for an absolute $c_1 > 0$; the explicit constants stated in Corollary 2(c) are those of the Lean proof. If $d < 2$, then $\varepsilon \le 1/16$ forces $\frac12\log_2\log_2 X < 6$, so the claimed bound is at most a constant times $m$ and Lemma 7 gives it for small $c_1$. If $d \ge 2$: $C^d \le 2^dN^{1/2}$; $2^d \le \frac1{16}\log_2 X$, so $N^{1/2}/2^d \ge N^{1/4}$ for large $N$; and $2A_d \le 2^{8\cdot2^d} \le \sqrt{X}$. Hence $\beta := \lfloor(N^{1/2}/2^d)^{1/(2A_d)}\rfloor \ge w^2$, and $2(d+1)21^d \le (\log_2 w)^6$ gives $\beta/(2(d+1)21^d) - 2 > (d-1)/2$. The $A_d$-form of Theorem 1(b) gives more than $\frac{d-1}{2}m$ probes. $\square$

*Proof of Theorem 3(a), (b).* Embed into $CN$ cells, $C \le 2N^{c-1}$. (b) If $w \ge ((c-1)d + 1 + \eta)\log_2 N$ then $2^w/(C^dN) \ge N^\eta/2^d$; with $\beta := \lfloor\min(N, N^\eta/2^d)^{1/(2A_d)}\rfloor$, which exceeds $\max(\beta_0, w, 21^d)$ for large $N$ since $w = N^{o(1)}$, the $A_d$-form of Theorem 1(a) gives more than $(\beta/21^d)N > N^{1+\min(1,\eta)/(4A_d)}$ changes. Arbitrary initial memory is allowed because Theorem 1(a) allows it. (a) Let $\Delta_w := w - \log_2 N$ and $Q := \min(\log_2 N, \Delta_w)/\log_2 w$. We prove the rate $\Omega(\min(\Delta_w/((c-1)\log_2 N), \log\log Q))$ stated in the abstract; the explicit constants in Theorem 3(a) are those of the Lean proof. If $Q < 2^{64}$ or $\Delta_w/((c-1)\log_2 N) < 8$, this rate is at most a constant and Lemma 7 gives it. Otherwise let $d$ be the largest integer with (i) $2A_d \le Q/8$ and (ii) $(c-1)d\log_2 N + d \le \frac12\Delta_w$; then $d = \Omega(\log\log Q)$ and $d = \Omega(\Delta_w/((c-1)\log_2 N))$. With $\beta := \max(\beta_0, w^2)$: $\beta^{2A_d} \le w^{4A_d} \le 2^{\frac12\min(\log_2 N, \Delta_w)} \le N$; $C^d\beta^{2A_d}N \le 2^{(c-1)d\log_2 N + d + \frac12\Delta_w + \log_2 N} \le 2^w$; and $2(d+1)21^d \le (\log_2 w)^6 < w^2$, so the $A_d$-form of Theorem 1(b) with $t_{\mathrm{ins}} = t_{\mathrm{look}} = (d-1)/2$ gives more than $\frac{d-1}{2}m$ probes. For long sequences with deletions and start-up credit, the round construction of [YZ26, Corollary 6.5] applies, since the bound holds from every initial memory. $\square$

*Proof of Theorem 3(c).* For $N$ below a constant $N_0(c,K)$, store $X$ in $N \le \lfloor N^c\rfloor$ cells without a count: for $w = 1$ ($N = 2$) one bit per key; for $w \ge 2$, $\emptyset \mapsto (0, \dots, 0)$, $\{0\} \mapsto (1, 0, \dots, 0)$, and any other $X$ as its elements in increasing order, padded with $\max X$ (a first cell larger than the second identifies $\{0\}$). Each operation rewrites the $N$ cells. For $N \ge N_0$:
(i) If $w \ge N^{1/K}$, the dynamic fusion trees of Pătraşcu and Thorup [PT14], as used in the proof of [YZ26, Theorem 1.3(b)], take $O(\log N/\log w) = O(K)$ time per operation in linear space on a random-access machine, hence $O(K)$ probes in $O(N) \le \lfloor N^c\rfloor$ cells.
(ii) If $w \le c\log_2 N$, a direct-address table of $2^w \le \lfloor N^c\rfloor$ cells takes one probe.
(iii) If $c\log_2 N < w \le K\log_2 N$, let $h := \lceil 2K/(c-1)\rceil \ge 2$ and $r_0 := \lceil w/h\rceil$, and take $N_0$ so large that $8h2^{r_0} \le N^{c-1}$ and the layout below fits in $\lfloor N^c\rfloor$ cells. The memory, all zero initially, holds a root block of $2^{r_0}$ cells, a pool of $2hN$ blocks of $2^{r_0}$ cells (at most $\frac14N^c$ cells), an array `live` of $N$ cells, a log `dirty` of $6hN$ cells and four counters `pool_top`, `live_count`, `dirty_count`, `op_count`. A key is cut into $h$ chunks of $r_0$ bits; internal cells hold 0 or $1 +$ a block index, and leaf cells hold 0 or $1 + j$ where `live[j]` is the key. Lookup descends $h$ levels. Insert increments `op_count`, descends, allocates missing blocks from the zero pool by incrementing `pool_top`, writes the leaf, appends the key to `live`, and appends each modified trie cell to `dirty`: $O(h)$ probes. Delete increments `op_count`, swaps the key's `live` slot with the last one, updates the moved key's leaf, and zeroes its own leaf: $O(h)$ probes. When `op_count` reaches $N$, a rebuild writes 0 to every cell listed in `dirty`, which restores the root and the pool to zero, resets the three counters other than `live_count`, and re-inserts `live[0..live_count-1]` with their current slots. An epoch allocates at most $2(h-1)N < 2hN$ blocks and logs at most $2hN < 6hN$ cells, and a rebuild costs $O(hN)$ probes per $N$ updates, so the amortized cost is $O(h) = O(K/(c-1))$ on sequences of any length. Since $2^w > N^c$, every address and counter fits in a word. $\square$

*Proof of Theorem 4(a).* Since $\Lambda = 1 + \delta2^w/N$, $2^w/(\Lambda N) = 2^w/(N + \delta2^w) \ge \frac12M$. Let $Q_M := \min(\log_2 N, \log_2 M)/\log_2 w$; then $\Psi \le Q_M$ and, for $C > 1$, $\Psi \le \log_2 M/\log_2 C$. When $\Psi$ exceeds a large absolute constant, let $d$ be the largest integer with $2A_d \le Q_M/8$ and $d\log_2 C + 1 \le \frac12\log_2 M$; then $d = \Theta(\min(\log_2 M/\log_2 C, \log\log Q_M)) \ge 2$. With $\beta := \max(\beta_0, w^2)$: $\beta^{2A_d} \le 2^{\frac12\min(\log_2 N, \log_2 M)} \le N$; $C^d\beta^{2A_d} \le 2^{d\log_2 C + \frac12\log_2 M} \le M/2 \le 2^w/(\Lambda N)$; and $\beta/(2(d+1)21^d) - 2 > (d-1)/2$. The $A_d$-form of Theorem 1(b) gives more than $\frac{d-1}{2}m$ probes. For $S \le CN$ with constant $C$, $w = 2\lceil\log_2 N\rceil$ and $\delta = (\log_2 N)^{-\omega(1)}$, $\log_2 M = \min(w - \log_2 N, \log_2(1/\delta)) = \omega(\log_2 w)$ and $\log_2 N/\log_2 w \to \infty$, so $\Psi \to \infty$. $\square$

*Proof of Theorem 4(b).* If $2^w \le 16KN$, a direct-address table of $2^w = O_K(N)$ cells is exact. Otherwise $w \ge \lceil\log_2 N\rceil + 2 \ge 3$, and one of three cases holds.
1. $\log_2 N/\log_2 w \le K$, i.e. $N \le w^K$: exact membership by dynamic fusion trees [PT14] in $O(N)$ cells and $O(K)$ time, as in Theorem 3(c)(i).
2. $(w - \log_2 N)/\log_2(Cw) \le K$. If $C \le w$, then $w \le \log_2 N + 2K\log_2 w$; for $w \le 2\log_2 N$, [YZ26, Proposition A.1] gives exact membership with $O_K(N)$ cells and $O_K(1)$ amortized probes on sequences of at most $2N$ operations; for $w > 2\log_2 N$, $w < 4K\log_2 w$ bounds $w$ and $N$ by constants. If $C > w$, then $w - \lceil\log_2 N\rceil \le 2K\log_2 C$; a trie with a root array of $2^{\lceil\log_2 N\rceil} < 2N$ cells and $h := \lceil(w - \lceil\log_2 N\rceil)/\lfloor\log_2 C\rfloor\rceil \le 4K + 1$ levels of blocks of $2^{\lfloor\log_2 C\rfloor} \le C$ cells, from a pool of $2hN$ blocks, is exact with $O_K(1)$ worst-case probes in $O_K(CN)$ cells over at most $2N$ operations.
3. $\log_2(1/\delta)/\log_2(Cw) \le K$ and $\log_2(1/\delta) < w - \log_2 N$. Keep only the top $w' := \lceil\log_2 N + \log_2(1/\delta)\rceil \le w$ bits $h(x)$ of each key. An occupied prefix covers $2^{w-w'} \le \delta2^w/N$ keys and at most $N$ prefixes are occupied, so at most $\delta2^w$ absent keys share an occupied prefix. Maintain the multiset $\{h(x) : x \in X\}$, so that deleting one of two keys with the same prefix lowers its multiplicity. (3a) If $C > w$: $\ell := w' - \lceil\log_2 N\rceil \le 2K\log_2 C + 1$; a trie with a root array of $2^{\lceil\log_2 N\rceil}$ cells and $\lceil\ell/\lfloor\log_2 C\rfloor\rceil \le 4K + 2$ levels of branching $2^{\lfloor\log_2 C\rfloor}$, whose deepest cells store the multiplicity of their prefix, uses $O_K(CN)$ cells and $O_K(1)$ worst-case probes. (3b) If $C \le w$: then $\log_2(1/\delta) \le K\log_2(Cw) \le 2K\log_2 w$, so $\ell := w' - t \le 2K\log_2 w + 1$ with $t := \lceil\log_2 N\rceil$. Split each prefix $y = h(x)$ into its first $t$ bits, the *bucket* ($2^t < 2N$ buckets), and its last $\ell$ bits, the *remainder*. If $\ell = 0$, one counter cell per bucket holds the multiplicity of the bucket. If $\ell \ge 1$, we adapt the proof of [YZ26, Proposition A.1] (case $2^\ell > w$) to multisets of remainders. Let $b := \lfloor(w - \lceil\log_2 w\rceil - 2)/\ell\rfloor$, let $g$ be the largest power of two with $g \le b$, and $h' := \lceil\ell/\log_2 g\rceil$. There is $w_0(K)$ such that for $w \ge w_0(K)$: $b \ge 4$ and $\log_2 g \ge \log_2 b - 1 \ge \frac12\log_2 w$, hence $h' \le \lceil(2K\log_2 w + 1)/(\frac12\log_2 w)\rceil \le 4K + 3$; if $w < w_0(K)$ then $N < 2^w$ is bounded by a constant depending on $K$ and an array of $N$ cells listing the multiset suffices. The initial memory is all zero. It has one *root cell* per bucket, a counter `top`, and a pool of $4K'N$ cells, $K' := 4K + 3$. A cell of depth $j < h'$ is a *leaf* or a *pointer*, distinguished by one bit. A leaf holds a number $k \le b$ and a list of $k$ remainders, repetitions allowed ($1 + \lceil\log_2 w\rceil + b\ell \le w - 1$ bits; the zero word is the empty leaf). A pointer holds the index of a block of $g$ consecutive pool cells, whose cells have depth $j+1$ and are indexed by the next $\log_2 g$ bits of the remainder (the last group padded with zeros). A cell of depth $h'$ corresponds to a single remainder and holds its multiplicity, a number at most $N$. Every operation descends from the root cell of its bucket along pointers to a leaf or a depth-$h'$ cell, in at most $h' + 1$ reads. A lookup answers 1 if the remainder occurs in the leaf, or if the multiplicity at depth $h'$ is positive. A deletion (of a present key, so its remainder occurs) removes one occurrence from the leaf, or decrements the multiplicity, with one write. An insertion increments the multiplicity at depth $h'$, or appends one occurrence to a leaf holding fewer than $b$ remainders, with one write. Otherwise it *splits* the full leaf: it reads and increments `top` (two probes), writes into the cell a pointer to the next block of $g$ pool cells, and distributes the $b + 1$ occurrences among the cells of the block with at most $g$ writes; a block cell that would receive more than $b$ occurrences is split in the same way at once, and a cell of depth $h'$ receives their number as its multiplicity. So the represented multiset is always $\{h(x) : x \in X\}$, and lookups answer 1 exactly for keys whose prefix is occupied. A split moves $b+1$ occurrences one level down, each occurrence is created by one insertion and moves down at most $h'$ levels, and there are at most $m \le 2N$ insertions, so there are at most $mh'/(b+1) < 2h'N/g$ splits, using fewer than $2h'N \le 4K'N$ pool cells. Block indices are less than $2h'N$; if $2^{w-1} \le 2h'N$ then $2^w \le 4h'N = O_K(N)$ and a direct-address table of $2^w$ bits is exact, and otherwise a block index fits in the $w-1$ bits of a pointer. An operation makes at most $h' + 2$ probes outside splits and a split at most $g + 3 \le 2g$, so the total is at most $(h'+2)m + 2g\cdot mh'/(b+1) < (3h'+2)m = O_K(m)$ probes, in $O_K(N) \le O_K(CN)$ cells. $\square$

**Proposition 8** (random-access machines). Let a deterministic program for a random-access machine with word length $w$ use $S$ words of memory and a constant number of registers. Then Corollary 2(c), Theorem 3(a) and Theorem 4(a) bound its running time from below, up to a constant factor.

*Proof.* The remark at the end of [YZ26, §6] shows that such a program with $O(N)$ words is a cell-probe structure whose probes are at most a constant times its steps: each step reads or writes a constant number of words, and for fixed $N$ and $w$ the program gives finite decision trees. The argument does not use $S = O(N)$; with registers stored in $O(1)$ extra cells it applies to $S$ words. A constant factor in the number of probes changes the bounds of Corollary 2(c), Theorem 3(a) and Theorem 4(a) by a constant factor. The fixed-$d$ statements (Theorem 1, Corollary 2(a), (b), Theorem 3(b)) count lookup probes exactly and are stated for the cell-probe model only. $\square$

```{=latex}
\begin{figure}[t]
\centering
\resizebox{\textwidth}{!}{% Figure 2: which statement feeds which, and how each is checked. Drawn with TikZ.
\begin{tikzpicture}[font=\footnotesize,
  box/.style={draw,rounded corners=2pt,align=center,inner sep=3pt,minimum width=3.1cm},
  lean/.style={box,line width=1.1pt},
  prose/.style={box,dashed},
  cited/.style={box,dotted},
  ->,>=stealth]
  \node[cited] (up) at (0,0) {Pinning lemma, stage, chase,\\ room claims, cleaning\\ {[YZ26]}, re-proved in Lean};
  \node[lean]  (L5) at (5.2,0.9) {Lemma 5\\ Delta-Replay};
  \node[lean]  (T6) at (5.2,-0.9) {Theorem 6\\ induction, factor $C^L$};
  \node[lean]  (T1) at (9.6,0) {Theorem 1\\ trade-off, any $C$, any $\delta$};
  \node[lean]  (C2) at (13.6,1.6) {Corollary 2\\ $S\le N^{1+\varepsilon}$};
  \node[lean]  (T3) at (13.6,0) {Theorem 3(a),(b)\\ $S\le N^{c}$};
  \node[lean]  (T4) at (13.6,-1.6) {Theorem 4(a)\\ filters};
  \node[prose] (UB) at (9.6,-2.6) {Theorem 3(c), Theorem 4(b)\\ constructions (paper + simulation)};
  \node[prose] (P8) at (18.0,0) {Proposition 8\\ RAM transfer};
  \draw (up) -- (T6); \draw (L5) -- (T6); \draw (T6) -- (T1);
  \draw (T1) -- (C2); \draw (T1) -- (T3); \draw (T1) -- (T4);
  \draw (UB) -- (T3); \draw (UB) -- (T4);
  \draw (T3) -- (P8); \draw (C2.east) -- (P8); \draw (T4.east) -- (P8);
  \node[prose] (L7) at (9.6,2.4) {Lemma 7\\ floor of one half};
  \draw (L7) -- (C2); \draw (L7) -- (T3);
  \begin{scope}[shift={(0,-3.9)}]
    \node[lean,minimum width=1.2cm] at (0.6,0) {~};  \node[anchor=west] at (1.4,0) {Lean 4 (kernel-checked)};
    \node[prose,minimum width=1.2cm] at (6.0,0) {~}; \node[anchor=west] at (6.8,0) {proved on paper only};
    \node[cited,minimum width=1.2cm] at (11.0,0) {~}; \node[anchor=west] at (11.8,0) {from {[YZ26]}};
  \end{scope}
\end{tikzpicture}}
\caption{Proof map. Arrows point from a statement to the statements that use it. Solid frames: formalised in Lean 4 (Lemma 5 as a variant with different constants); dashed: proved on paper only; dotted: steps of [YZ26] that the Lean development re-proves for general space.}
\end{figure}
```

# 5. Randomness, failure probability, external memory and parallel lookups

This section is new in version 2. Its five theorems are lower bounds, and each is stated in the form proved in Lean; the Lean names are given after each part, and Appendix A reproduces the statements. We outline the proofs; the Lean proofs are the complete proofs, and we do not give separate paper proofs. Throughout, $E(d)$ (`depthExp d`) is the exponent of Theorem 1 ($E(1) = 199$, $E(2) = 25059$), and
$$e_d := \frac{\min(2,\eta)}{8E(d)}.$$
The constants are far from optimal: for $d = 1$ the exponent $e_1$ is at most $1/796$.

**Randomized structures.** A *randomized structure with $R$ random bits* is a family $(\mathcal{D}_\sigma, M_\sigma)_{\sigma}$, $\sigma \in \{0, \dots, 2^R - 1\}$, of deterministic structures with initial memories; the seed $\sigma$ is uniform. More generally, $(\mathcal{D}_\omega, M_\omega)_{\omega\in\Omega}$ is indexed by a finite set $\Omega$ with a probability distribution $\mu$, whose Shannon entropy is $H(\mu) = \sum_{\mu(\omega)>0}\mu(\omega)\log_2(1/\mu(\omega))$ ($H(\mu) = R$ for the uniform distribution on $2^R$ seeds). For integers $d, B \ge 0$ and $\delta \ge 0$, a deterministic structure with initial memory $M$ is *$(d, \delta, B)$-good on* a list $ks$ of distinct keys if, after every prefix of $ks$ is inserted starting from $M$ (including the empty prefix), it is $\delta$-valid for the inserted set and every lookup makes at most $d$ probes, and the total number of cell changes along $ks$ is at most $B$. We write $\log_2 M_\delta := \min(w - \log_2 N, \log_2(1/\delta))$ ($= w - \log_2 N$ for $\delta = 0$), as in Theorem 4.

**Theorem 10** (random bits; Lean form). (a) Let $N \ge 16$, $w \ge \lceil\log_2 N\rceil + 2$, integers $C, K, d \ge 1$, $\delta \ge 0$, and an integer $\beta \ge \max(10^6, w, 10^6\cdot 21^d K)$ with $\beta^{E(d)} \le N$ and $N(KC)^d(1 + \delta 2^w/N)\beta^{E(d)} \le 2^w$. For any $K$ structures $\mathcal{D}_1, \dots, \mathcal{D}_K$ with $CN$ cells and any initial memories, some list of at most $N$ distinct keys is good for none of them, where good means $(d, \delta, \lfloor\beta/(10^6\cdot 21^dK)\rfloor N)$-good. [`thm5a_ensemble_cell_changes`]
(b) Fix reals $c \ge 1$, $\eta > 0$, an integer $d \ge 1$ and word lengths $w = w(N)$ with eventually $w \ge ((c-1)d + 1 + \eta)\log_2 N$, and $\log_2 w/\log_2 N \to 0$. There is $N_0$ such that for all $N \ge N_0$, $S \le N^c$, $R \ge 0$, $\gamma \in [0,1)$, real $T \ge 1$ and $\delta \in [0, N^{-((c-1)d+\eta)}]$ the following holds. If a randomized structure with $R$ random bits and $S$ cells has, for every list $ks$ of at most $N$ distinct keys, at most $\gamma 2^R$ seeds that are not $(d, \delta, \lfloor TN\rfloor)$-good on $ks$, then with $M_0 := \lfloor\gamma 2^R\rfloor + 1$:
$$N^{e_d} < M_0T, \qquad e_d\log_2 N < R + \log_2 T,$$
and, if $\gamma > 0$ and $T \le \frac12 N^{e_d}$, also $R > \log_2(1/\gamma) + e_d\log_2 N - \log_2 T - 1$. [`thm5b_random_bits_worst_case_lookup`]
(c) For every integer $C \ge 1$ there is $N_0$ such that for $N \ge N_0$, $w = 2\lceil\log_2 N\rceil$, $S \le CN$, $R \ge 0$, $\gamma \in [0,1)$, $T \ge 1$, $d \ge 1$ and $\delta \ge 0$: if the hypothesis of (b) holds and $Q_{\mathrm{rand}} := \min(\log_2 N, \log_2 M_\delta)/(\log_2(M_0T) + \log_2 w) \ge \max(2^{64}, (32\log_2 C)^2)$, then $d > \frac12\log_2\log_2 Q_{\mathrm{rand}} - 3$. [`thm5c_sublog_randomness_lookup_tradeoff`]
(d) Let $N \ge 16$, $w \ge \lceil\log_2 N\rceil + 2$, integers $C, K \ge 1$ with $2K \le N - 1$, reals $t, \delta \ge 0$, $d_t := \lfloor 4Kt\rfloor + 1$, and an integer $\beta \ge \max(10^6, w, 10^6\cdot 21^{d_t}\max(1, \lceil 2Kt\rceil))$ with $\beta^{E(d_t)} \le N$ and $N(KC)^{d_t}(1 + \delta 2^w/N)\beta^{E(d_t)} \le 2^w$. For any $K$ structures with $CN$ cells and any initial memories, there is one delete-free distinct sequence of $m \in [N, 2N]$ operations on which each of them fails $\delta$-validity at some step or makes more than $tm$ probes. With $\delta = 0$ the conclusion may be read as "answers some lookup wrongly or makes more than $tm$ probes", and then the factor $1 + \delta2^w/N$ is omitted. [`thm5d_ensemble_amortized_amq`, `thm5d_ensemble_amortized_exact`] Consequently, for every integer $C \ge 1$ there is $N_0$ such that for $N \ge N_0$, $w = 2\lceil\log_2 N\rceil$, $S \le CN$, $R \ge 0$, $\gamma \in [0,1)$ and $t \ge 0$: if a randomized exact membership structure with $R$ random bits has, on every delete-free distinct sequence of $m \in [N, 2N]$ operations, at most $\gamma 2^R$ seeds that answer some lookup wrongly or make more than $tm$ probes, then with $Q := \log_2 N/\log_2 w$,
$$\tfrac18\log_2\log_2 Q - 1 < M_0\max(t, 1),$$
and, if $\gamma > 0$ and $2\max(t,1) \le \frac18\log_2\log_2 Q - 1$, also $R > \log_2(1/\gamma) + \log_2\bigl((\frac18\log_2\log_2 Q - 1)/(2\max(t,1))\bigr)$. [`thm5d_random_bits_amortized_linear_space`]

So with $T = O(1)$ cell changes per insertion and $d$-probe lookups, part (b) requires $R \ge e_d\log_2 N - O(1)$ random bits, for every failure probability $\gamma < 1$. Part (d) says that a linear-space structure with constant amortized cost $t$ must have $\lfloor\gamma 2^R\rfloor + 1 = \Omega(\log\log\log N)$; in particular, for $\gamma > 0$ it needs $R \ge \log_2(1/\gamma) + \log_2\log_2\log_2\log_2 N - O(1)$ random bits.

*Proof outline.* (a) Place the $K$ memories side by side in $KCN$ cells, and let a player run all $K$ structures on the same insertions, freezing a structure (no further changes) the first time it stops being good; as advice the player names one structure that is good on the current list. This is a player for a scheme of depth $d$ with $\lceil\log_2 K\rceil$ bits of advice over $KCN$ cells, and the Lean form of Theorem 6 with $C$ replaced by $KC$ gives a history on which it fails, a contradiction. (b), (c) Every set of $M_0$ seeds contains a seed that is good on a given list, so (a) applies to any $M_0$ seeds with $K = M_0$ and a suitable $\beta$. (d) As (a), with the cleaning step of Theorem 1(b) applied to all $K$ copies at once ("clean and kill": a copy that answers a cleaning lookup wrongly or exceeds its probe budget is frozen); a potential argument bounds the number of cleaning lookups by $N - 1$. The consequence applies this to any $M_0$ seeds.

**Theorem 11** (entropy, per-query guarantees, expected cost, adaptive coins; Lean form). Let $c, \eta, d, w(N)$ be as in Theorem 10(b), and let $(\Omega, \mu)$ range over finite probability spaces. There is $N_0$ (depending on $c, \eta, d, w$ only) such that the following hold for $N \ge N_0$ and $S \le N^c$; in the statements marked "linear space", $C \ge 1$ is an integer, $N_0$ depends on $C$, $w = 2\lceil\log_2 N\rceil$, $S \le CN$ and $Q := \log_2 N/\log_2 w$.
(a) If $\gamma \in [0,1)$, $T \ge 1$, $\delta \in [0, N^{-((c-1)d+\eta)}]$, and for every list $ks$ of at most $N$ distinct keys the $\mu$-probability that $\mathcal{D}_\omega$ is not $(d, \delta, \lfloor TN\rfloor)$-good on $ks$ is at most $\gamma$, then $N^{e_d} < 2^{H(\mu)/(1-\gamma)}T$ and $(1-\gamma)(e_d\log_2 N - \log_2 T) < H(\mu)$. [`thm6a_shannon_entropy_worst_case_lookup`] Linear space: if on every delete-free distinct sequence of $m \in [N,2N]$ operations the probability that $\mathcal{D}_\omega$ answers a lookup wrongly or makes more than $tm$ probes is at most $\gamma$, then $\frac18\log_2\log_2 Q - 1 < 2^{H(\mu)/(1-\gamma)}\max(t,1)$. [`thm6a_shannon_entropy_amortized_linear_space`]
(b) (*Per-query guarantees.*) Let $T_0 \ge 0$ and suppose that for every list $ks$ of at most $N$ distinct keys: the expected number of cell changes along $ks$ is at most $T_0N$; after every prefix of $ks$, every key not yet inserted has probability at most $\frac16N^{-((c-1)d+1+\eta)}$ that its lookup answers 1 or makes more than $d$ probes; and every inserted key has probability at most $1/(6N^2)$ that its lookup answers 0. Then $\frac16(e_d\log_2 N - \log_2(3\max(T_0,1))) < H(\mu)$, and for $R$ uniform random bits $e_d\log_2 N < R + \log_2(3\max(T_0,1))$. [`thm6b_per_query_whp_shannon_entropy`, `thm6b_per_query_whp_uniform_bits`] Linear space, $R$ uniform random bits, any $d \ge 1$: if the bound for keys not yet inserted is replaced by an arbitrary $\delta_q \ge 0$, and $Q_{pq} := \min(\log_2 N, \log_2 M_{\delta'})/(\log_2(M_0'T') + \log_2 w) \ge \max(2^{64}, (32\log_2 C)^2)$ with $M_0' := \lfloor\frac56 2^R\rfloor + 1$, $T' := 3\max(T_0,1)$ and $\delta' := 3(N+1)\delta_q$, then $d > \frac12\log_2\log_2 Q_{pq} - 3$. [`thm6b_per_query_sublog_tradeoff`]
(c) (*Expected cost*, linear space.) Let $\gamma_0 \in [0,1)$ and $t \ge 0$. If on every delete-free distinct sequence of $m \in [N, 2N]$ operations the probability of a wrong lookup answer is at most $\gamma_0$ and the expected number of probes is at most $tm$, then $\frac18\log_2\log_2 Q - 1 < 2^{2H(\mu)/(1-\gamma_0)}\max(2t/(1-\gamma_0), 1)$, and for $R$ uniform random bits $\frac18\log_2\log_2 Q - 1 < 2^{R}\max(2t/(1-\gamma_0), 1)$. [`thm6c_expected_amortized_shannon_entropy`, `thm6c_expected_amortized_uniform_bits`]
(d) (*Coins read on demand.*) Let the seeds be $\{0, \dots, 2^{R_{\max}} - 1\}$, uniform, and let $L(\omega, \cdot) \ge 0$ count the coins that seed $\omega$ uses on a list or sequence, with the consistency condition that two seeds agreeing in their $r$ low-order bits behave identically (goodness on the list, respectively correctness and probe count on the sequence) whenever $L(\omega, \cdot) \le r$. With $\gamma_0 \in [0,1)$, $T \ge 1$, $\delta$ as in (a) and $\bar R \ge 0$: if for every list $ks$ the fraction of seeds not $(d,\delta,\lfloor TN\rfloor)$-good is at most $\gamma_0$ and the mean of $L(\omega, ks)$ is at most $\bar R$, then $e_d\log_2 N < 2\bar R/(1-\gamma_0) + \log_2 T$ and $\frac{1-\gamma_0}{2}(e_d\log_2 N - \log_2 T) < \bar R$; $N_0$ does not depend on $R_{\max}$. [`thm6d_on_the_fly_worst_case_lookup`] Linear space: if on every delete-free distinct sequence of $m \in [N,2N]$ operations the fraction of seeds with a wrong lookup answer is at most $\gamma_0$, the mean number of probes is at most $tm$ and the mean of $L$ is at most $\bar R$, then $\frac18\log_2\log_2 Q - 1 < 2^{3\bar R/(1-\gamma_0)}\max(3t/(1-\gamma_0), 1)$. [`thm6d_on_the_fly_amortized_linear_space`]

For comparison, Kuszmaul [Kus22, §1] notes that $\tilde O(\log n)$ random bits suffice for constant-time operations with probability $1 - 1/\mathrm{poly}(n)$ (his budget rotated trie, and earlier Dietzfelbinger et al., as cited there). Theorem 11(b) shows that in our model, with per-query error probabilities below a sufficiently high inverse polynomial, $\Omega(\log N)$ random bits are necessary; we have not checked whether those constructions satisfy its hypotheses.

*Proof outline.* (a) The seeds of probability at least $2^{-H(\mu)/(1-\gamma)}$ number at most $2^{H(\mu)/(1-\gamma)}$ and have total probability more than $\gamma$ (`exists_heavy_subset_of_entropy`), so some one of them is good on any given list; apply Theorem 10(a), respectively 10(d), to them. (b) Cut every lookup off after $d$ probes, answering 1; this keeps insertions unchanged and creates no false negatives. By Markov's inequality, applied to the cell changes and to the numbers of wrong or slow lookups, a seed of the cut-off structure is then good on a given list, for a suitable error $\delta$, with probability at least $1/6$, and the argument of (a) applies with $\gamma = 5/6$. (c) and (d) reduce to the corresponding parts of (a) by Markov's inequality on probes and on coins used; under the consistency condition a seed's behaviour depends only on the coins it reads.

**A model with separate sizes.** For Theorems 12–14 a deterministic *$(u, b, S, M_{\mathrm{ram}})$-structure* stores keys of $u$ bits in $S$ cells of $b$ bits and has an internal memory of $M_{\mathrm{ram}}$ bits that is free to read and write. For each internal state and each operation it has a decision tree whose nodes read or write one cell (each costs one probe); the leaf gives the answer and the next internal state. $\delta$-validity counts false positives among all $2^u$ keys. With $C := \max(1, \lceil S/N\rceil)$ we put
$$W_{\mathrm{eff}} := \max(24,\ b,\ 2\lceil\log_2(CN+1)\rceil), \qquad H := \min(u - \log_2 N, \log_2(1/\delta)) - 1 \ \ (H := u - \log_2 N - 1 \text{ if } \delta = 0).$$
The external-memory model of Aggarwal and Vitter [AV88], with blocks of $B_{\mathrm{blk}}$ keys and an internal memory of $M_{\mathrm{ram}}$ bits, is the case $b = B_{\mathrm{blk}}u$, counting block transfers as probes. "Fails" on a sequence means: fails $\delta$-validity (exact membership when $\delta = 0$) at some step, or makes more than $Tm$ probes on the $m$ operations; initial memory and internal state are arbitrary.

**Theorem 12** (separate sizes and external memory; Lean form). (a) Let $N \ge 16$, $u, b, S \ge 1$, $M_{\mathrm{ram}} \le \sqrt N$, $\delta \in [0,1)$ and an integer $T \ge 1$, and suppose $R_{\mathrm{cell}} := \min(\log_2 N, H)/\log_2 W_{\mathrm{eff}} \ge 2^{64}$. If a structure does not fail on any delete-free distinct sequence of $m \in [N, 2N]$ operations, then
$$T > \min\Bigl(\tfrac14\log_2\log_2 R_{\mathrm{cell}} - 2,\ \ \tfrac14\,\frac{H}{\max(1, \log_2 C)}\Bigr).$$
[`thm7a_decoupled_amortized_lower_bound`]
(b) (*External memory.*) With $b = B_{\mathrm{blk}}u$, $1 \le S \le N$, $u \ge 2\lceil\log_2 N\rceil$, $M_{\mathrm{ram}} \le \sqrt N$, $\delta \le 1/N$ and $X := (\log_2 N - 1)/\log_2 W_{\mathrm{eff}}(B_{\mathrm{blk}}u, N) \ge 2^{64}$, the same hypothesis gives $T > \frac14\log_2\log_2 X - 2$. [`thm7b_external_memory_io_linear_blocks`] For a constant $c \ge 1$ and functions $u, B_{\mathrm{blk}}, S, M_{\mathrm{ram}}$ of $N$ with eventually $B_{\mathrm{blk}} \ge 1$, $1 \le S \le N^c$ and $M_{\mathrm{ram}} \le \sqrt N$, with $\log_2\max(2, B_{\mathrm{blk}}u)/\log_2 N \to 0$ and $u/\log_2 N \to \infty$: for every integer $T \ge 1$ and all large $N$, every exact membership structure fails on some delete-free distinct sequence of $m \in [N, 2N]$ operations. [`thm7b_external_memory_io_poly_blocks`]
(c) (*Large space or long keys.*) The conclusion of the second part of (b) also holds for functions $u, b, S, M_{\mathrm{ram}}$ with eventually $b \ge 1$, $M_{\mathrm{ram}} \le \sqrt N$ and $\log_2\max(2,b)/\log_2 N \to 0$, in either of two cases: $1 \le S \le 2^{f(N)}$ with $f \ge 0$, $\log_2\max(2,f)/\log_2 N \to 0$, $(u - \log_2 N)/\max(1,f) \to \infty$ and eventually $u \ge 2\log_2 N + 1$ [`thm7c_subexponential_space_impossibility`]; or $1 \le S \le N^c$ and $u/\log_2 N \to \infty$, with no upper bound on $u$ [`thm7c_unbounded_keys_impossibility`].
(d) (*$d$-probe lookups.*) Fix $c \ge 1$, $\eta > 0$ and $d \ge 1$. There is $N_0$ such that for $N \ge N_0$, $u \ge \lceil((c-1)d+1+\eta)\log_2 N\rceil$, $1 \le b \le N^{\min(1,\eta)/(4E(d))}$, $1 \le S \le N^c$, $M_{\mathrm{ram}} \le \sqrt N$, $\delta \in [0, N^{-((c-1)d+\eta)}]$, $T \ge 1$ and $\gamma \in [0,1)$: if, for every list of at most $N$ distinct keys, a deterministic structure is $(d, \delta, \lfloor TN\rfloor)$-good (now counting probes as above), then $T > N^{\min(1,\eta)/(8E(d))}$; if a randomized one, over a finite nonempty $(\Omega,\mu)$, is good with probability at least $1-\gamma$, then $\frac{\min(1,\eta)}{8E(d)}\log_2 N < \frac{H(\mu)}{1-\gamma} + \log_2 T$, and with $R$ uniform random bits $\frac{\min(1,\eta)}{8E(d)}\log_2 N < R + \log_2 T$. [`thm7d_decoupled_io_deterministic_sharp`, `thm7d_decoupled_io_shannon_entropy`, `thm7d_decoupled_io_uniform_bits`]

By (a), $T \to \infty$ whenever $\log_2 W_{\mathrm{eff}} = o(\min(\log_2 N, H))$ and $\log_2 C = o(H)$, for keys of any length and an internal memory of up to $\sqrt N$ bits. The first term of the minimum is $\Omega(\log\log\log N)$, as in [YZ26], when $R_{\mathrm{cell}} \ge (\log N)^{\Omega(1)}$, for example when $b$ and $\log_2 S$ are at most $(\log N)^{O(1)}$ and $H \ge (\log N)^{\Omega(1)}$; when this condition fails, (a) may give only a slower-growing bound.

Earlier external-memory lower bounds for membership study a different regime. Verbin and Zhang [VZ13, abstract] prove that if updates cost at most 0.9 I/Os amortized (any constant below 1), queries need $\Omega(\log_{b\log n}(n/m))$ I/Os, for any space and also for randomized structures, while with update cost $1 + o(1)$ hashing gives $O(1)$ queries; Wei, Yi and Zhang [WYZ09, abstract] study the same query-insertion trade-off for external hash tables, and Iacono and Pătraşcu [IP12, abstract] give matching bounds for updates in $O(\lambda/B)$ time. These bounds concern updates cheaper than one I/O; see also Yi and Zhang [YiZ10] (not read). Theorem 12(b) allows any constant number $T \ge 1$ of I/Os per operation and shows that deterministic structures still cannot have constant cost when keys have $\omega(\log N)$ bits, blocks have $B_{\mathrm{blk}}u = N^{o(1)}$ bits, $S \le N^c$ and $M_{\mathrm{ram}} \le \sqrt N$; it says nothing about randomized structures, where the bound of [VZ13] applies (for updates below one I/O).

*Proof outline.* The induction of Theorem 6 is redone in this model (`dec_inductive_depth_lower_bound`, Appendix A). Two changes make the key length disappear from the exponents. First, in the pinning step, cells whose set of first-probed keys is smaller than an $\varepsilon/(4S)$ fraction of the key set are discarded, where $\varepsilon$ is the density threshold of that step, so the number of dyadic size classes of these sets is $O(\log(S/\varepsilon))$, independent of the key length (`dec_dyadic_first_probe_hitting`). Second, the advice of Lemma 5 is written with cell and address widths $W_{\mathrm{eff}}$, not $u$. The internal memory is carried in the advice of the top-level scheme, which is why $M_{\mathrm{ram}}$ may be as large as $N/\beta^{d_B}$ for an explicit exponent $d_B$, and $\sqrt N$ in the statements. Parts (a)–(c) follow as Theorem 3(a) and 4(a) do, and part (d) as Theorem 10(b) does.

**Theorem 13** (failure probability with unlimited randomness; Lean form). Now $(\mathcal{D}_\omega, M_\omega, c_\omega)_{\omega\in\Omega}$ is indexed by an arbitrary probability space $(\Omega, \mu)$, and probabilities of events that need not be measurable are outer measures. A *per-operation failure probability $\gamma$* (with $d$ and $T$) means: for every list $ks$ of at most $M$ distinct keys and every key $x$, the probability that $\mathrm{Lookup}(x)$ after inserting $ks$ answers wrongly or makes more than $d$ probes is at most $\gamma$; and for every nonempty such $ks$, the probability that the last insertion of $ks$ changes more than $T$ cells is at most $\gamma$. An *amortized failure probability $\gamma$* (with $T$) means: for every delete-free distinct sequence of $m$ operations, in the stated range of $m$, with at most $M$ insertions, the probability that the structure fails (exact membership, $Tm$ probes) is at most $\gamma$.
(a) Let $M \ge 16$, $1 \le u_0 \le u$, $S \ge 1$, $d, T \ge 1$, $C_M := \max(1, \lceil S/M\rceil)$, and an integer $\beta \ge \max(10^6, W_{\mathrm{eff}}(b, C_MM), 10^6\cdot 21^d T)$ with $\beta^{E(d)} \le M$, $MC_M^d\beta^{E(d)} \le 2^{u_0}$ and $M_{\mathrm{ram}} \le M/\beta^{d_B(d)}$, where $d_B(d)$ = `dParam d 0 1` is explicit. A per-operation failure probability $\gamma$ satisfies $\gamma \ge \frac13 2^{-u_0(M+1)}$. If instead, for every list $ks$ of at most $M$ distinct keys, the probability of not being $(d, 0, TM)$-good on $ks$ is at most $\gamma$, then $\gamma \ge 2^{-(u_0M+1)}$. If instead $\beta \ge \max(10^6, W_{\mathrm{eff}}(b, C_MM), 10^6\cdot 21^{2T}\cdot 2T)$, $\beta^{E(2T)} \le M$, $MC_M^{2T}\beta^{E(2T)} \le 2^{u_0}$ and $M_{\mathrm{ram}} \le M/\beta^{d_B(2T)}$, then an amortized failure probability $\gamma$ for $m \in [M, 2M]$ satisfies $\gamma \ge 2^{-(2M(u_0+1)+1)}$. [`thm8a_unlimited_randomness_per_op_failure`, `thm8a_unlimited_randomness_seq_failure`, `thm8a_unlimited_randomness_amortized_failure`]
In (b)–(d), $M = N$, $M_{\mathrm{ram}} = 0$, and the bound holds for all $N \ge N_0$, where $N_0$ depends only on the fixed constants.
(b) Let $d \ge 3$, $C_0, T \ge 1$, $\kappa \in (1, d)$ and $\varepsilon > 0$. For $u \ge \lceil\kappa\log_2 N\rceil$, $1 \le b \le \max(\lceil\kappa\log_2 N\rceil, 2\lceil\log_2 N\rceil)$ and $1 \le S \le C_0N$, a per-operation failure probability $\gamma$ satisfies
$$\gamma \ge N^{-N^{\theta+\varepsilon}}, \qquad \theta := 1 - \frac{\kappa-1}{d-1}.$$
For $T \ge 2$ and $\kappa \in (1, 2T)$, an amortized failure probability $\gamma$ for $m \in [1, 2N]$ satisfies $\gamma \ge N^{-N^{1-(\kappa-1)/(2T-1)+\varepsilon}}$. [`thm8b_kuszmaul_scaling_per_op`, `thm8b_kuszmaul_scaling_amortized`]
(c) Let $C_0, T \ge 1$. For $u \ge 2\lceil\log_2 N\rceil$, $1 \le b \le 2\lceil\log_2 N\rceil$ and $1 \le S \le C_0N$, a per-operation failure probability with $d = 2$, and an amortized failure probability with $T = 1$ for $m \in [1, 2N]$, both satisfy $\gamma \ge 2^{-(\log_2 N)^{E(2)+2}} = 2^{-(\log_2 N)^{25061}}$. [`thm8c_two_probe_collapse`, `thm8c_amortized_one_collapse`]
(d) Let $c \ge 1$, $\eta > 0$ and $d, T \ge 1$, and $1 \le S \le N^c$. (1) If $a \ge 0$, $1 \le b \le (\log_2 N)^a$ and $u \ge \lceil(cd+\eta)\log_2 N\rceil$, a per-operation failure probability satisfies $\gamma \ge 2^{-(\log_2 N)^{\max(1,a)E(d)+2}}$; if $u \ge \lceil(2cT+\eta)\log_2 N\rceil$, an amortized failure probability for $m \in [1, 2N]$ satisfies $\gamma \ge 2^{-(\log_2 N)^{\max(1,a)E(2T)+2}}$. [`thm8d_polylog_long_keys_collapse`, `thm8d_polylog_long_keys_amortized`] (2) If $b(N) \ge 1$ with $\log_2 b/\log_2 N \to 0$ and eventually $u(N) \ge \lceil(cd+\eta)\log_2 N\rceil$, then for every $\alpha > 0$ and all large $N$, a per-operation failure probability satisfies $\gamma \ge N^{-N^\alpha}$. [`thm8d_subpoly_long_keys_collapse`] (3) If $b(N) \ge 1$ with $\log_2 b/\log_2 N \to 0$ and eventually $u(N) \ge \lceil((c-1)2T+1+\eta)\log_2 N\rceil$, then for all large $N$ an amortized failure probability for $m \in [N, 2N]$ satisfies $\gamma \ge N^{-(2((c-1)2T+1)+2\eta)N}$. [`thm8d_full_length_refutes_superexp`]

*Context.* Kuszmaul [Kus22, Theorem 2] constructs, for each constant $\epsilon > 0$, a randomized linear-space dictionary for $\Theta(\log n)$-bit keys whose operations take constant time with probability $1 - O(n^{-n^{1-\epsilon}})$. Theorem 13(b) says that in our model a structure whose lookups make at most $d$ probes and whose insertions change at most $T$ cells cannot have failure probability below $N^{-N^{\theta+\varepsilon}}$: for a fixed $d$ the exponent cannot approach 1. We have not checked how the number of probes of Kuszmaul's construction depends on $\epsilon$, or how exactly his model compares with ours. Kuszmaul also shows [Kus22, Lemma 3] that for $w = \Theta(\log n)$ a randomized linear-space dictionary with failure probability $1/n^{\epsilon n}$ yields a deterministic one with the same guarantees. Combining this with [YZ26, Theorem 1.1] (our combination; neither paper states it) rules out failure probability $1/n^{\epsilon n}$ in linear space for keys of $2\lceil\log_2 n\rceil$ bits. For such keys Theorem 13(d)(3) with $c = 1$ is weaker; its content is for longer keys. Kuszmaul notes that his Lemma 3 does not apply for $w = \omega(\log n)$, and conjectures that for such word sizes no sub-polynomial failure probability is possible [Kus22, §4, after Lemma 3]. Theorem 13(d)(1) shows, for polynomial space, cells of polylogarithmic width, $M_{\mathrm{ram}} = 0$ and lookups of at most $d$ probes, that the failure probability is at least $2^{-(\log_2 N)^{O(1)}}$; this is weaker than the conjecture, which asks for $1/\mathrm{poly}(N)$.

*Proof outline.* The union bound is that of [Kus22, Lemma 3]: if the failure probability is below $1/(\text{number of bad events})$, some $\omega$ avoids all of them, and $\mathcal{D}_\omega$ is a deterministic structure that is good on every sequence. The difference is in the count. Restrict the structure to the $2^{u_0}$ keys $\{0, \dots, 2^{u_0}-1\}$ and to $M \ll N$ insertions, with $C_M$ chosen so that $C_MM \ge S$. There are at most $2^{u_0M+1}$ such lists, and at most $3\cdot2^{u_0(M+1)}$ lookup and insertion events. Theorem 12's lower bound applied with $N := M$, key length $u_0$ and space factor $C_M$ then contradicts the existence of $\mathcal{D}_\omega$. In (b)–(d), $M$ and $u_0$ are chosen as small as the conditions of (a) allow: $M \approx N^\theta$ in (b), $M = (\log N)^{O(1)}$ in (c) and (d)(1), and $M = N$ in (d)(3).

**Lookups in parallel rounds.** In Theorem 14 the decision trees may read a list of cells at once (cost: the length of the list) and branch on all values read; writes cost 1 as before. A lookup tree has *at most $k$ read rounds* if every path from the root contains at most $k$ such reads, and has *round widths* $ws = (w_1, \dots, w_k)$ if the $i$-th read on every path reads at most $w_i$ cells and there are at most $k$ reads. The restriction applies to lookups only, for every internal state and key; insertions are arbitrary trees. The exponent $E_{\mathrm{par}}(ws)$ (`parDepthExp ws`) is explicit (Lean, `Solution/Parallel/Params.lean`), with
$$E_{\mathrm{par}}((1)) = 209,\quad E_{\mathrm{par}}((2)) = 4201,\quad E_{\mathrm{par}}((d)) \le (256(d+1))^{d+2},\quad E_{\mathrm{par}}((1,d)) \le (256(d+1))^{2d+4},$$
and $E_{\mathrm{par}}(d,\dots,d) \le (256(d+1))^{2(d+1)^k}$ for $k$ rounds of width $d$ [`parDepthExp_one_eq`, `parDepthExp_two_eq`, `parDepthExp_singleton_le`, `parDepthExp_one_adaptive_le`, `parDepthExp_replicate_le`]. By comparison, the bound for $E(d)$ is doubly exponential: $E(d) \le 128^{2^d}$.

**Theorem 14** (parallel lookups; Lean form). Let $N \ge 16$, $u, b, S \ge 1$, $M_{\mathrm{ram}} \le \sqrt N$, $\delta \in [0,1)$, real $T \ge 1$, and
$$R_{\mathrm{eff}} := \frac{\min(\log_2 N, H)}{\max(\log_2 W_{\mathrm{eff}}, 1)} \ge 2^{64}, \qquad R_{\mathrm{space}} := \frac{H}{\max(\log_2 C, 1)}.$$
(a) If every lookup tree has at most $k \ge 1$ read rounds and the structure does not fail on any delete-free distinct sequence of $m \in [N,2N]$ operations, then
$$T > \min\Bigl(\tfrac1{32}\Bigl(\frac{\log_2 R_{\mathrm{eff}}}{\log_2\log_2 R_{\mathrm{eff}}}\Bigr)^{1/k} - 1,\ \ \frac{R_{\mathrm{space}}}{16k} - 1\Bigr).$$
[`thm9a_k_round_parallel_amortized_lower_bound`, and the case $k = 1$: `thm9a_one_round_parallel_amortized_lower_bound`]
(b) If every lookup tree has at most two read rounds, the first reading at most one cell, the same hypothesis gives $T > \min(\frac1{32}\log_2 R_{\mathrm{eff}}/\log_2\log_2 R_{\mathrm{eff}} - 1,\ R_{\mathrm{space}}/16 - 1)$. [`thm9b_one_round_adaptive_amortized_lower_bound`]
(c) Fix $c \ge 1$, $\eta > 0$ and round widths $ws$ with $\sum ws \ge 1$. There is $N_0$ such that for $N \ge N_0$, $u \ge \lceil(c\sum ws + \eta)\log_2 N\rceil$, $1 \le b \le N^{\min(1,\eta)/(4E_{\mathrm{par}}(ws))}$, $1 \le S \le N^c$, $M_{\mathrm{ram}} \le \sqrt N$ and $T \ge 1$: if a deterministic structure, on every list of at most $N$ distinct keys, is exact after every prefix, has lookups of round widths $ws$ and makes at most $\lfloor TN\rfloor$ cell changes, then $T > N^{\min(1,\eta)/(8E_{\mathrm{par}}(ws))}$; if a randomized one over a finite nonempty $(\Omega, \mu)$ does so with probability at least $1-\gamma$, then $(1-\gamma)(\frac{\min(1,\eta)}{8E_{\mathrm{par}}(ws)}\log_2 N - \log_2 T) < H(\mu)$. [`thm9c_worst_case_deterministic_sharp`, `thm9c_worst_case_shannon_entropy`] For randomized structures with amortized cost, `thm9c_randomized_amortized_cleankill_tradeoff` (Appendix A) gives a trade-off between $T$, $H(\mu)$ and $\gamma$ under the lookup shapes of (a) with $k = 1$ or of (b).
(d) In the per-operation parts of Theorem 13(a), (c) and (d)(1), lookups of at most $d$ probes may be replaced by lookups of round widths $ws$, with $\sum ws$ in place of $d$ and $E_{\mathrm{par}}(ws)$ in place of $E(d)$. For two probes in one round, $ws = (2)$, this gives $\gamma \ge 2^{-(\log_2 N)^{E_{\mathrm{par}}((2))+2}} = 2^{-(\log_2 N)^{4203}}$ under the conditions of Theorem 13(c). [`thm9d_unlimited_randomness_par_per_op_failure`, `thm9d_two_probe_parallel_collapse`, `thm9d_polylog_long_keys_par_collapse`]

For $k$ fixed, (a) is $\Omega((\log\log N/\log\log\log N)^{1/k})$ when $R_{\mathrm{eff}} \ge (\log N)^{\Omega(1)}$ (for example $b, \log_2 S \le (\log N)^{O(1)}$ and $H \ge (\log N)^{\Omega(1)}$) and $H/\log_2 C = \Omega((\log\log N/\log\log\log N)^{1/k})$, for example in space $N\cdot 2^{O(\log N/\log\log N)}$ with $H = \Omega(\log N)$; under the same conditions with $k = 1$, the shape of (b) gives $\Omega(\log\log N/\log\log\log N)$. [YZ26, Theorem 1.1] gives $\Omega(\log\log\log N)$ for all deterministic structures; Theorem 14 improves this only for structures whose lookups have the stated shapes. Part (d) with $ws = (2)$ covers only lookups that read two cells in one round, a subclass of the 2-probe lookups of Theorem 13(c). For static sets and non-adaptive lookups, Larsen, Pagh, Persiano, Pitassi, Yeo and Zamir [LPPPYZ24, abstract] give a data structure with $O(\lg(u/n)/\lg(s/n))$ non-adaptive probes (universe size $u$, $n$ keys, $s$ words) and matching lower bounds for non-adaptive static membership in the deterministic setting; they note that with one round of adaptivity, hashing-based structures take constant time. (That paper supersedes and merges the earlier preprint of Persiano and Yeo [PY20], which is marked as superseded on arXiv.) With $M_{\mathrm{ram}} = 0$, a lookup with one read round reads the same cells for a given key whatever the memory holds, so repeating the lookup of a costliest key turns such a static bound into an amortized dynamic one. Hence for $k = 1$ and $M_{\mathrm{ram}} = 0$, Theorem 14(a) is much weaker than what follows from [LPPPYZ24] (this observation is ours). Theorem 14 says something new when the internal memory is nonempty (it may hold up to $\sqrt N$ bits, enough for a hash seed), for $k \ge 2$, and in part (b), where static structures with constant lookup cost exist.

*Proof outline.* In the induction of [YZ26] and Theorem 6, both recursive branches lower the lookup depth by one, so the exponent squares at each level. With parallel reads, the replay branch can remove the whole first round at once: a random set $Z$ of cells, with each cell included with probability $p_1 = (20/(\rho(r+1)))^{1/W}$, where $W$ is the width of the first round, contains all (at most $W$) cells of the first round of a key with probability at least $p_1^W$; the events for different snapshots are independent when their first-round cell sets are disjoint (`par_direct_round_delta_collapse`). Only the pinning branch lowers the first width by one. The recursion therefore lowers the first width one step at a time instead of squaring (`K_par_cons_le`), which makes $E_{\mathrm{par}}$ singly exponential in $d$ for one round (`par_inductive_depth_lower_bound`). For $k$ rounds, lookups are cut off at $L$ total probes, giving round widths $(L, \dots, L)$. Parts (a)–(c) then follow as Theorem 12 does, and (d) as Theorem 13 does.

```{=latex}
\begin{table}[t]
\centering\small
\caption{Lower bounds of Section 5 (all formalised in Lean 4). $R$: random bits; $H(\mu)$: entropy; $\gamma$: failure probability. Constants and exact hypotheses are in the theorems.}
\begin{tabular}{@{}p{2.1cm}p{5.4cm}p{6.3cm}@{}}
\toprule
Statement & Setting & Lower bound \\
\midrule
Thm 10(b) & $d$-probe lookups, $O(N)$ cell changes, $S \le N^c$ & $R + \log_2 T > e_d\log_2 N$ \\
Thm 10(d) & linear space, $w = 2\lceil\log_2 N\rceil$, amortized & $(\lfloor\gamma 2^R\rfloor + 1)\max(t,1) = \Omega(\log\log\log N)$ \\
Thm 11 & entropy, per-query, expected cost, coins on demand & as Thm 10 with $H(\mu)$ or mean coins \\
Thm 12(a) & key, cell, space, internal memory $\le\sqrt N$ separate & $T = \Omega(\log\log R_{\mathrm{cell}})$ or $\Omega(H/\log C)$ \\
Thm 12(b) & external memory, blocks of $N^{o(1)}$ bits, $u = \omega(\log N)$ & $\omega(1)$ block transfers per operation \\
Thm 13(b) & any randomness, $d$ probes, $\kappa\log_2 N$-bit keys & $\gamma \ge N^{-N^{1-(\kappa-1)/(d-1)+\varepsilon}}$ \\
Thm 13(c) & any randomness, 2 probes, linear space & $\gamma \ge 2^{-(\log_2 N)^{25061}}$ \\
Thm 13(d) & any randomness, long keys, polylog cells & $\gamma \ge 2^{-(\log_2 N)^{O(1)}}$ \\
Thm 14(a) & lookups in $k$ parallel rounds & $T = \Omega((\log R_{\mathrm{eff}}/\log\log R_{\mathrm{eff}})^{1/k})$ \\
Thm 14(b) & one read, then one parallel round & $T = \Omega(\log R_{\mathrm{eff}}/\log\log R_{\mathrm{eff}})$ \\
Thm 14(d) & any randomness, 2 probes in one round & $\gamma \ge 2^{-(\log_2 N)^{4203}}$ \\
\bottomrule
\end{tabular}
\end{table}
```

Table 2 summarises the section.

# 6. Verification

**Lean 4.** The archive's `lean/` folder is a Lean project (Lean 4.36.0, Mathlib commit `fc4f59e577fe`) of 26 files and 42,134 lines. It extends the Lean formalization in the ancillary files of arXiv:2612.15100v1 [YZ26], which is licensed CC BY 4.0. `lean/PROVENANCE.md` lists, for each file, whether it is new or modified from the ancillary file of the same name, with the number of changed lines. Of the ten files of version 1, `DeltaReplayTheorems.lean` is new and `CacheStruct.lean` is identical to the ancillary version. The others are modified: `DepthCollapse.lean` holds Lemma 5, `InductiveBound.lean` and `Params.lean` hold Theorem 6 with the factor $C^L$, and `Defs.lean` adds the definitions of $\delta$-validity. Version 2 adds 16 files: `RandomnessBounds.lean` (Theorem 10), `RealisticRandomness.lean` (Theorem 11), `Decoupled/*.lean` (seven files: the model with separate sizes, its induction, Theorems 12 and 13) and `Parallel/*.lean` (seven files: parallel reads, Theorem 14). Six of them redo an ancillary file of [YZ26] for the new models (`Decoupled/InductiveBound.lean`, for example, is adapted from `InductiveBound.lean`); `lean/PROVENANCE.md` names the source file and counts the changed lines. The files of version 1 are unchanged. The ancillary files' own target theorems (`Challenge.lean`) are not part of this project. The statements of the 89 declarations listed in `VerifyAxioms.lean` are reproduced from the sources in Appendix A. Commands, run from a fresh unzip with the Mathlib dependency built from a local cache:

```
cd lean && lake build                                       # 18,302 jobs, exit 0, about 154 s
lake env lean VerifyAxioms.lean                             # logs/axioms.log
lake env leanchecker Solution.DeltaReplayTheorems           # exit 0, 7 to 9 s
# likewise for Solution.RandomnessBounds, Solution.RealisticRandomness,
# Solution.Decoupled.Theorems, Solution.Decoupled.FailureProb,
# Solution.Parallel.Theorems, Solution.Parallel.FailureProb: each exit 0
```

Every one of the 89 declarations depends only on `propext`, `Classical.choice` and `Quot.sound` (two of them, the evaluations `parDepthExp_one_eq` and `parDepthExp_two_eq`, on none). The sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `extern` or `opaque` outside comments.

**What the Lean statements say.** They use the definitions in `Solution/Defs.lean`: a structure is a map from operations to finite read/write decision trees on $S$ cells of $w$ bits, and costs count every read and write. The amortized statements run from the all-zero initial memory; this loses nothing, because XOR-ing every cell with a fixed initial memory turns a structure with that initial memory into one with zero initial memory and the same probes. The cell-change statements (`*_cell_changes`) and `thm3a_poly_space_long_with_deletions` quantify over an arbitrary initial memory. Cell changes are counted per operation as the number of cells whose content differs before and after it, which is at most the number of writes. Where the paper states "for all large $N$", Lean gives an explicit $\exists N_0$. The Lean versions of Theorem 1 and of `thm4a_amq_quantitative` and `thm4a_amq_headroom_superconstant` take $S = CN$ with an integer $C \ge 1$; any $S$ embeds into $\lceil S/N\rceil N$ cells, and the other Lean statements of Sections 2–4 take an arbitrary $S$. In Section 5, the randomized statements over finite probability spaces use a function $\mu$ with nonnegative values summing to 1, and those of Theorem 13 use a Mathlib probability measure; the probability of a set of outcomes is the measure of that set, which for a non-measurable set is its outer measure. The appendix also lists supporting declarations of Section 5 (the inductions `dec_inductive_depth_lower_bound` and `par_inductive_depth_lower_bound`, the replay lemmas `dec_probe1_resolution_delta_collapse` and `par_direct_round_delta_collapse`, and others) whose statements are not discussed in the text.

**Computational result 9.** In exact cell-probe simulations, the trie of Theorem 3(c)(iii) answers every lookup correctly on 12,172 random operations with insertions and deletions over 4 parameter sets $(N, w, c, K)$, never exceeds $\lfloor N^c\rfloor$ cells, its pool or its log, and makes at most $(14h+14)m$ probes on $m$ operations; the filter of Theorem 4(b) case 3a has no false negatives and at most $\delta 2^w$ false positives at every one of 25 checkpoints where the whole universe was enumerated. This tests the constructions on small parameters and is not a proof of Theorem 3(c) or 4(b).

**Python.** `verify/verify.py` (exact integer and rational arithmetic, standard library only) checks the Lean sources and the archived `logs/axioms.log` as above (Lean itself is run by `reproduce.sh`, not by this script). It checks the parameter inequalities used in Lemma 5 and Theorem 6: the polynomial inequalities in $A \ge 4$, $s \ge 1$ for all such $A, s$, by expanding each difference in $A = 4 + a$, $s = 1 + \sigma$ and checking that all coefficients are nonnegative, and the others over stated ranges, and runs cell-probe simulations of the trie of Theorem 3(c)(iii) (4 parameter sets, 12,172 random operations with deletions, correct after every operation, within $\lfloor N^c\rfloor$ cells, without pool or log overflow, and with every nonzero trie cell listed in `dirty` after each rebuild), the bounded-$N$ encoding (25,934 sets, exhaustively for $w \le 4$) and the filter of Theorem 4(b) case 3a (worst-case false positives on 4,044 grid points; 25 false-positive counts over the whole universe during sequences with deletions of colliding keys). `verify/stress.py` recomputes these by other routes (raw-memory decoding of the trie, brute-force worst cases, integer logarithms) and checks boundary cases. It also confirms that 18 deliberate mutations are rejected, among them a rebuild that does not clear the trie, a filter with one prefix bit fewer, a filter that erases a prefix on deletion, injected `sorry`/`axiom`/`native_decide`, and an axioms log listing `sorryAx`. Both scripts refuse to run under `python -O`. Runtimes: `verify.py` 3.7 to 5.5 s (several runs), `stress.py` 0.37 to 0.6 s (Apple M5 Max, 18 cores, 128 GB, macOS 27.2.1). The simulations test the constructions on small parameters. They do not prove Theorem 3(c) or 4(b), and they do not cover case (3b) or the fusion trees.

# 7. Scope and limits

- The lower bounds are checked by the Lean kernel in the forms given in Appendix A: Theorem 1 as stated, Corollary 2, Theorem 3(a), (b) and Theorem 4(a), Theorem 6 as stated, a variant of Lemma 5 with different constants, and Theorems 10–14 as stated. For Theorems 10–14 the paper gives proof outlines only; the Lean proofs are the proofs. The paper's own proofs (including the $A_d$-form of Theorem 1 and the $A_L$-form of Theorem 6, which are proved relative to [YZ26]), the upper bounds Theorem 3(c) and Theorem 4(b), Lemma 7 and Proposition 8 are proved on paper only; they were checked by AI referees, not by peer review.
- The criterion "if and only if" in Theorems 3 and 4 combines the Lean lower bounds with the paper-only upper bounds.
- Theorem 3(c)(i) and Theorem 4(b) case 1 rely on the dynamic fusion trees of [PT14] as used in [YZ26]; we have not read [PT14]. We have not read Sundar's paper [Sun91]; the attribution of the polynomial-space question to it is that of [YZ26, §7].
- The lower bound in Theorem 3(a) is triple-logarithmic in the regime where the first term of the minimum is large, as in [YZ26]; for general structures we do not remove the squaring $A_L = 40A_{L-1}^2$, so the gap to the $O((\log\log N)^2/\log\log\log N)$ upper bound of [AT07] (as cited in [YZ26]) remains. Theorem 14 removes the squaring only for lookups that read memory in a bounded number of parallel rounds.
- The constants in Section 5 are very small (see $e_1$ at the start of Section 5 and the exponents in Theorems 13(c) and 14(d)); the theorems are about orders of growth, not about practical parameters.
- Theorem 13 concerns our model (cell probes, at most $d$ probes per lookup or amortized cost $T$, and $M_{\mathrm{ram}} = 0$ in parts (b)–(d)). We compare it with [Kus22] only through the statements quoted in Section 5. It does not prove Kuszmaul's conjecture that sub-polynomial failure probability is impossible for $w = \omega(\log n)$.
- Theorems 10–14 are lower bounds; we prove no matching upper bounds for them. We have read the relevant parts of [Kus22] (Sections 1 and 4, in the arXiv source), and only the abstracts of [PY20], [LPPPYZ24], [VZ13], [WYZ09] and [IP12]; [YiZ10] is cited as related work and not read; [AV88] is cited for the external-memory model only and not read.
- Fixed-$d$ statements are for the cell-probe model only (Proposition 8).
- Most Lean code comes from the ancillary formalization of [YZ26] (CC BY 4.0); `lean/PROVENANCE.md` gives the file-by-file account. The Lean project was built against a local copy of its Mathlib dependency at the pinned commit; a fresh machine needs `lake exe cache get` or a full Mathlib build.

# 8. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

[AV88] A. Aggarwal and J. S. Vitter. The input/output complexity of sorting and related problems. *Communications of the ACM* 31(9):1116–1127, 1988. doi:10.1145/48529.48535. Cited for the model; not read.

[AT07] A. Andersson and M. Thorup. Dynamic ordered sets with exponential search trees. *Journal of the ACM* 54(3), Article 13, 2007. doi:10.1145/1236457.1236460. Cited as in [YZ26].

[IP12] J. Iacono and M. Pătraşcu. "Using hashing to …" (title abbreviated; on the dictionary problem in external memory). arXiv:1104.2799v1 (SODA 2012). Abstract read only.

[Kus22] W. Kuszmaul. A hash table without hash functions, and how to get the most out of your random bits. arXiv:2209.06038v2, 2022 (FOCS 2022). Read: Sections 1 and 4.

[LPPPYZ24] K. G. Larsen, R. Pagh, G. Persiano, T. Pitassi, K. Yeo and O. Zamir. Optimal non-adaptive cell probe dictionaries and hashing. arXiv:2308.16042v2. Abstract read only.

[PY20] G. Persiano and K. Yeo. Tight static lower bounds for non-adaptive data structures. arXiv:2001.05053v3 (marked on arXiv as superseded by and merged with arXiv:2308.16042). Abstract read only.

[VZ13] E. Verbin and Q. Zhang. The limits of buffering: a tight lower bound for dynamic membership in the external memory model. *SIAM Journal on Computing* 42(1):212–229, 2013. doi:10.1137/110842211. Abstract read only.

[YiZ10] K. Yi and Q. Zhang. On the cell probe complexity of dynamic membership. In *Proc. 21st ACM-SIAM SODA*, 2010. doi:10.1137/1.9781611973075.12. Not read.

[WYZ09] Z. Wei, K. Yi and Q. Zhang. Dynamic external hashing: the limit of buffering. arXiv:0811.3062v1. Abstract read only.

[PT14] M. Pătraşcu and M. Thorup. Dynamic integer sets with optimal rank, select, and predecessor search. In *Proc. 55th IEEE FOCS*, pages 166–175, 2014. doi:10.1109/FOCS.2014.26. Cited as in [YZ26]; not read.

[Sun91] R. Sundar. A lower bound for the dictionary problem under a hashing model. In *Proc. 32nd IEEE FOCS*, pages 612–621, 1991. doi:10.1109/SFCS.1991.185427. Cited as in [YZ26]; not read.

[YZ26] S. Yingchareonthawornchai and G. Zuzic. Constant-time dynamic dictionaries need randomness. arXiv:2612.15100v1, 2026. Ancillary Lean files licensed CC BY 4.0.

\newpage

# Appendix A. Statements of the Lean declarations

Reproduced verbatim from `lean/Solution/` by the build script, in the order of `VerifyAxioms.lean`. Namespaces: `CellProbeMembership.Internal` for `Solution/*.lean`, `CellProbeMembership.Decoupled` for `Solution/Decoupled/`, `CellProbeMembership.Parallel` for `Solution/Parallel/`.

**`probe1_resolution_delta_collapse`**\
`Solution/DepthCollapse.lean`

```
theorem probe1_resolution_delta_collapse
    {N w S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ w))}
    (hw24 : 24 ≤ w)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ w)
    (hL : 1 ≤ L)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (st : CacheStruct w S L B ρ U)
    (hrr : st.IsRootReading)
    (hB_le : B ≤ 2 ^ w)
    (M_base : Mem w S)
    (r W dMax : ℕ)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ w)
    (hW : 1 ≤ W) (hW_le : W ≤ 2 ^ w)
    (hdMax : 1 ≤ dMax) (hdMax_le : dMax + 1 ≤ 2 ^ w)
    (hp1_le : 10 / (ρ * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 8) :
    let p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (w : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (w : ℝ) + 5 * (w : ℝ))
    ∃ stOut : CacheStruct w S (L - 1) bOut (ρ / 3) U,
      ∀ (X : Finset (Fin (2 ^ w))) (Λ : ℝ) (_hΛ : 1 ≤ Λ)
        (M : Fin (r + 1) → Mem w S) (v : Fin (r + 1) → Fin st.numCache)
        (Xj : Fin (r + 1) → Finset (Fin (2 ^ w))),
        hammingDist M_base (M ⟨0, by omega⟩) ≤ W →
        (∑ j : Fin r, hammingDist (M j.castSucc) (M j.succ)) ≤ dMax →
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeAgree hS (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        (∀ j : Fin (r + 1), X ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((r + 1 : ℕ) : ℝ) * Λ) X (M ⟨0, by omega⟩) vOut
```

**`inductive_depth_lower_bound`**\
`Solution/InductiveBound.lean`

```
theorem inductive_depth_lower_bound
    (L : ℕ) :
    ∀ {N w C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
      (hN : 16 ≤ N)
      (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
      (hC : 1 ≤ C)
      (hT' : 1 ≤ T')
      (hβ1 : 1000000 ≤ β)
      (hβw : w ≤ β)
      (hβT : 1000000 * 21 ^ L * T' ≤ β)
      (hΛ₀ : 1 ≤ Λ₀)
      (hβN : β ^ eMax L a b c lam ≤ N)
      (hβU : (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ * (β : ℝ) ^ eMax L a b c lam ≤ (2 : ℝ) ^ w)
      {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ w))}
      (st : CacheStruct w (C * N) L B ρ U)
      (N' : ℕ) (Λ : ℝ)
      (hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
      (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
      (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L a b)
      (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
      (hU : (2 : ℝ) ^ w / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
      (X_init : Finset (Fin (2 ^ w))) (hXinit : X_init.card + N' ≤ N)
      (M_init : Mem w (C * N)) (v_init : Fin st.numCache)
      (hInitValid : st.IsValidState N Λ X_init M_init v_init)
      (P : OnlinePlayer st X_init N' M_init v_init),
      ∃ H : List (Batch w),
        IsValidBatchSeq U X_init N' H ∧
        H.length ≤ β ^ eParam L a b ∧
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
            ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
                (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
         T' * N' < P.totalCost H)
```

**`contradiction_of_clean_amq_player`**\
`Solution/Endgame.lean`

```
theorem contradiction_of_clean_amq_player
    {N w C L T' β N' : ℕ} {Λ₀ : ℝ}
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hΛ₀ : 1 ≤ Λ₀)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * Λ₀ * (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ w)
    (hN'pos : 1 ≤ N')
    (hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ))
    (hN'hi : N' ≤ N)
    (R : Fin (2 ^ w) → ROTree w (C * N))
    (hDepth : ∀ x, (R x).depth ≤ L)
    (M₀ : Mem w (C * N))
    (step : List (Batch w) → Mem w (C * N) × ℕ)
    (hM₀ : ((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M₀ = true).card : ℝ) ≤
      Λ₀ * (N : ℝ))
    (hPlay : ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ N' H →
      (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        (∀ x ∈ seqSetState ∅ (H.take i), (R x).eval (step (H.take i)).1 = true) ∧
        (((Finset.univ.filter fun x : Fin (2 ^ w) =>
            (R x).eval (step (H.take i)).1 = true).card : ℝ) ≤ Λ₀ * (N : ℝ))) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
          (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
      ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ T' * N') :
    False
```

**`theorem1a_delta_amq_cell_changes`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem theorem1a_delta_amq_cell_changes
    (N w C d β : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (_hd : 1 ≤ d)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβ21 : 1000000 * 21 ^ d ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (D : MembershipStructure w (C * N))
    (M_init : Mem w (C * N))
    (hValid : ∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
      let M_end := (execSeqFrom D M_init ∅ (ks.map Op.insert)).1
      IsDeltaValid D δ M_end ks.toFinset ∧
      ∀ x : Fin (2 ^ w), (execTree M_end (D.tree (.lookup x))).2.2 ≤ d) :
    ∃ ks : List (Fin (2 ^ w)),
      ks.Nodup ∧ ks.length ≤ N ∧
      (β / (1000000 * 21 ^ d)) * N < cellChangesFrom D M_init (ks.map Op.insert)
```

**`theorem1a_delta_amq_worst_case_query`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem theorem1a_delta_amq_worst_case_query
    (N w C d β : ℕ) (δ tu : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hd : 1 ≤ d)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (htu0 : 0 ≤ tu)
    (htu : tu ≤ (β : ℝ) / (1000000 * (21 : ℝ) ^ d) - 2 * (d : ℝ) - 1)
    (D : MembershipStructure w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsTrailingLookupSeq seq ∧
      seq.length = N ∧
      ¬ CorrectlyExecutesDeltaAMQWorstCaseQuery D δ seq tu d
```

**`theorem1b_delta_amq_amortized_query`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem theorem1b_delta_amq_amortized_query
    (N w C β : ℕ) (δ tq tu : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hδ : 0 ≤ δ)
    (htq0 : 0 ≤ tq)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβN : β ^ depthExp (Nat.floor (2 * tq) + 1) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (Nat.floor (2 * tq) + 1) *
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp (Nat.floor (2 * tq) + 1) ≤ (2 : ℝ) ^ w)
    (htu0 : 0 ≤ tu)
    (htu : tu ≤ (β : ℝ) /
      (10000000 * ((Nat.floor (2 * tq) + 2 : ℕ) : ℝ) *
        (21 : ℝ) ^ (Nat.floor (2 * tq) + 1)) - 2)
    (D : MembershipStructure w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesDeltaAMQAsymmetric D δ seq tu tq
```

**`cor2a_superlinear_space_cell_changes`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem cor2a_superlinear_space_cell_changes
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hεη : ε < 1 - η) :
    let d : ℕ := Nat.floor ((1 - η) / ε)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
        ∀ D : MembershipStructure w S,
          ∀ M_init : Mem w S,
            (∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
              let M_end := (execSeqFrom D M_init ∅ (ks.map Op.insert)).1
              IsDeltaValid D 0 M_end ks.toFinset ∧
              ∀ x : Fin (2 ^ w), (execTree M_end (D.tree (.lookup x))).2.2 ≤ d) →
            ∃ ks : List (Fin (2 ^ w)),
              ks.Nodup ∧ ks.length ≤ N ∧
              (N : ℝ) ^ (1 + η / (4 * (depthExp d : ℝ))) <
                (cellChangesFrom D M_init (ks.map Op.insert) : ℝ)
```

**`cor2a_superlinear_space_worst_case`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem cor2a_superlinear_space_worst_case
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hεη : ε < 1 - η) :
    let d : ℕ := Nat.floor ((1 - η) / ε)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
        ∀ D : MembershipStructure w S,
          ∃ seq : List (Op w),
            IsValidSeq N w seq ∧
            IsTrailingLookupSeq seq ∧
            seq.length = N ∧
            ¬ CorrectlyExecutesWorstCaseQuery D seq
              ((N : ℝ) ^ (η / (4 * (depthExp d : ℝ)))) d
```

**`cor2b_superlinear_space_sharp_amortized`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem cor2b_superlinear_space_sharp_amortized
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hεη : 2 * ε < 1 - η) :
    let d : ℕ := Nat.floor ((1 - η) / ε)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
        ∀ D : MembershipStructure w S,
          ∃ seq : List (Op w),
            IsValidSeq N w seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesWithinAmortized D seq (((d - 1 : ℕ) : ℝ) / 2)
```

**`cor2c_superlinear_space_uniform`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem cor2c_superlinear_space_uniform :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 →
        ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
          ∀ D : MembershipStructure w S,
            ∃ seq : List (Op w),
              IsValidSeq N w seq ∧
              IsDeleteFreeDistinct seq ∧
              N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
              ¬ CorrectlyExecutesWithinAmortized D seq
                (min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2
                        (Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ))) - 5 / 2)
                     (1 / (8 * ε) - 3 / 2))
```

**`thm3a_poly_space_superconstant`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm3a_poly_space_superconstant
    (c : ℝ) (hc : 1 < c)
    (w : ℕ → ℕ)
    (hw_ratio : Filter.Tendsto
      (fun N : ℕ => (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop)
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0))
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∃ seq : List (Op (w N)),
            IsValidSeq N (w N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesWithinAmortized D seq T
```

**`thm3a_poly_space_quantitative`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm3a_poly_space_quantitative
    (c : ℝ) (hc : 1 < c) (N w S : ℕ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hw1 : 1000000 ≤ w)
    (hw7 : 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 ≤ (w : ℝ))
    (hS : (S : ℝ) ≤ (N : ℝ) ^ c)
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w : ℝ))
    (hRatio : 8 ≤ ((w : ℝ) - Real.logb 2 (N : ℝ)) / ((c - 1) * Real.logb 2 (N : ℝ) + 1))
    (D : MembershipStructure w S) :
    let Q : ℝ := min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w : ℝ)
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesWithinAmortized D seq
        (min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2)
             ((1 / 4 : ℝ) * (((w : ℝ) - Real.logb 2 (N : ℝ)) /
               ((c - 1) * Real.logb 2 (N : ℝ) + 1)) - 3 / 2))
```

**`thm3a_poly_space_long_with_deletions`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm3a_poly_space_long_with_deletions
    (c : ℝ) (hc : 1 < c)
    (w : ℕ → ℕ)
    (hw_ratio : Filter.Tendsto
      (fun N : ℕ => (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop)
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0))
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∀ M_init : Mem (w N) S,
            ∀ m₀ : ℕ, N ≤ m₀ →
              ∀ P_credit : ℝ,
                ∃ seq : List (Op (w N)),
                  IsValidSeq N (w N) seq ∧
                  m₀ ≤ seq.length ∧
                  let res := execSeqFrom D M_init ∅ seq
                  res.2.2.1 = false ∨ P_credit + T * (seq.length : ℝ) < (res.2.2.2 : ℝ)
```

**`thm3b_poly_space_sharp_d_probe_cell_changes`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm3b_poly_space_sharp_d_probe_cell_changes
    (c : ℝ) (hc : 1 < c) (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℕ → ℕ)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∀ M_init : Mem (w N) S,
            (∀ ks : List (Fin (2 ^ w N)), ks.Nodup → ks.length ≤ N →
              let M_end := (execSeqFrom D M_init ∅ (ks.map Op.insert)).1
              IsDeltaValid D 0 M_end ks.toFinset ∧
              ∀ x : Fin (2 ^ w N), (execTree M_end (D.tree (.lookup x))).2.2 ≤ d) →
            ∃ ks : List (Fin (2 ^ w N)),
              ks.Nodup ∧ ks.length ≤ N ∧
              (N : ℝ) ^ (1 + min 1 η / (4 * (depthExp d : ℝ))) <
                (cellChangesFrom D M_init (ks.map Op.insert) : ℝ)
```

**`thm3b_poly_space_sharp_d_probe`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm3b_poly_space_sharp_d_probe
    (c : ℝ) (hc : 1 < c) (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℕ → ℕ)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∃ seq : List (Op (w N)),
            IsValidSeq N (w N) seq ∧
            IsTrailingLookupSeq seq ∧
            seq.length = N ∧
            ¬ CorrectlyExecutesWorstCaseQuery D seq
              ((N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ)))) d
```

**`thm3b_poly_space_sharp_d_probe_amortized`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm3b_poly_space_sharp_d_probe_amortized
    (c : ℝ) (hc : 1 < c) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℕ → ℕ)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∃ seq : List (Op (w N)),
            IsValidSeq N (w N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesWithinAmortized D seq (((d - 1 : ℕ) : ℝ) / 2)
```

**`thm4a_amq_quantitative`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm4a_amq_quantitative
    (N w C : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hδ : 0 ≤ δ)
    (hw1 : 1000000 ≤ w)
    (hw7 : 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 ≤ (w : ℝ))
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) (amqLogM N w δ) / Real.logb 2 (w : ℝ))
    (hC_head : C = 1 ∨ 8 ≤ amqLogM N w δ / Real.logb 2 (C : ℝ))
    (D : MembershipStructure w (C * N)) :
    let M_log : ℝ := amqLogM N w δ
    let Q : ℝ := min (Real.logb 2 (N : ℝ)) M_log / Real.logb 2 (w : ℝ)
    let d₁ : ℕ := Nat.floor (Real.logb 2 (Real.logb 2 Q) - 3)
    let d₂ : ℕ := Nat.floor ((M_log / 2 - 1) / Real.logb 2 (C : ℝ))
    let d : ℕ := if C = 1 then d₁ else min d₁ d₂
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesDeltaAMQWithinAmortized D δ seq (((d - 1 : ℕ) : ℝ) / 2)
```

**`thm4a_amq_headroom_superconstant`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm4a_amq_headroom_superconstant
    (w C : ℕ → ℕ) (δ : ℕ → ℝ)
    (hvalid : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ C N ∧ 0 ≤ δ N ∧ Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N)
    (hΨ : Filter.Tendsto (fun N : ℕ => amqHeadroom N (w N) (C N) (δ N))
      Filter.atTop Filter.atTop)
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ D : MembershipStructure (w N) (C N * N),
        ∃ seq : List (Op (w N)),
          IsValidSeq N (w N) seq ∧
          IsDeleteFreeDistinct seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesDeltaAMQWithinAmortized D (δ N) seq T
```

**`thm4a_amq_linear_space_quantitative`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm4a_amq_linear_space_quantitative
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ δ : ℝ, 0 ≤ δ →
          let Q : ℝ := min (Real.logb 2 (N : ℝ)) (amqLogM N w δ) / Real.logb 2 (w : ℝ)
          max ((2 : ℝ) ^ (64 : ℕ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q →
          ∀ D : MembershipStructure w S,
            ∃ seq : List (Op w),
              IsValidSeq N w seq ∧
              IsDeleteFreeDistinct seq ∧
              N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
              ¬ CorrectlyExecutesDeltaAMQWithinAmortized D δ seq
                ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2)
```

**`thm4a_amq_linear_space_polylog_barrier`**\
`Solution/DeltaReplayTheorems.lean`

```
theorem thm4a_amq_linear_space_polylog_barrier
    (C : ℕ) (hC : 1 ≤ C) (δ : ℕ → ℝ)
    (hδpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < δ N)
    (hδ_super : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (1 / δ N) / Real.logb 2 (Real.logb 2 (N : ℝ)))
      Filter.atTop Filter.atTop)
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ D : MembershipStructure w (C * N),
        ∃ seq : List (Op w),
          IsValidSeq N w seq ∧
          IsDeleteFreeDistinct seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesDeltaAMQWithinAmortized D (δ N) seq T
```

**`thm5a_ensemble_cell_changes`**\
`Solution/RandomnessBounds.lean`

```
theorem thm5a_ensemble_cell_changes
    (N w C K d β : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (_hd : 1 ≤ d)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβK : 1000000 * 21 ^ d * K ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N)) :
    ∃ ks : List (Fin (2 ^ w)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ∀ i : Fin K,
        ¬ IsGoodOnInserts (D i) (M_init i) d δ ((β / (1000000 * 21 ^ d * K)) * N) ks
```

**`thm5b_random_bits_worst_case_lookup`**\
`Solution/RandomnessBounds.lean`

```
theorem thm5b_random_bits_worst_case_lookup
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ R : ℕ, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ (D : Fin (2 ^ R) → MembershipStructure (w N) S)
                (M_init : Fin (2 ^ R) → Mem (w N) S),
                (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                  ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                      ¬ IsGoodOnInserts (D σ) (M_init σ) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) ≤
                    γ * (2 : ℝ) ^ R) →
                let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
                let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
                (N : ℝ) ^ expD < (M₀ : ℝ) * T ∧
                expD * Real.logb 2 (N : ℝ) < (R : ℝ) + Real.logb 2 T ∧
                (0 < γ → T ≤ (1 / 2 : ℝ) * (N : ℝ) ^ expD →
                  Real.logb 2 (1 / γ) + expD * Real.logb 2 (N : ℝ) - Real.logb 2 T - 1 < (R : ℝ))
```

**`thm5c_sublog_randomness_lookup_tradeoff`**\
`Solution/RandomnessBounds.lean`

```
theorem thm5c_sublog_randomness_lookup_tradeoff
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ d : ℕ, 1 ≤ d →
              ∀ δ : ℝ, 0 ≤ δ →
                let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
                let Q_rand : ℝ :=
                  min (Real.logb 2 (N : ℝ)) (amqLogM N w δ) /
                    (Real.logb 2 ((M₀ : ℝ) * T) + Real.logb 2 (w : ℝ))
                max (((2 ^ 64 : ℕ) : ℝ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q_rand →
                ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
                  (M_init : Fin (2 ^ R) → Mem w S),
                  (∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
                    ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                        ¬ IsGoodOnInserts (D σ) (M_init σ) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) ≤
                      γ * (2 : ℝ) ^ R) →
                  (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_rand) - 3 < (d : ℝ)
```

**`thm5d_ensemble_amortized_exact`**\
`Solution/RandomnessBounds.lean`

```
theorem thm5d_ensemble_amortized_exact
    (N w C K β : ℕ) (t : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (h2K : 2 * K ≤ N - 1)
    (ht : 0 ≤ t)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      max 1 (Nat.ceil (2 * (K : ℝ) * t)) ≤ β)
    (hβN : β ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      (β : ℝ) ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ (2 : ℝ) ^ w)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ∀ i : Fin K, ¬ CorrectlyExecutesFromWithinAmortized (D i) (M_init i) seq t
```

**`thm5d_ensemble_amortized_amq`**\
`Solution/RandomnessBounds.lean`

```
theorem thm5d_ensemble_amortized_amq
    (N w C K β : ℕ) (δ t : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (h2K : 2 * K ≤ N - 1)
    (hδ : 0 ≤ δ)
    (ht : 0 ≤ t)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      max 1 (Nat.ceil (2 * (K : ℝ) * t)) ≤ β)
    (hβN : β ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ (2 : ℝ) ^ w)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ∀ i : Fin K, ¬ CorrectlyExecutesDeltaAMQFromWithinAmortized (D i) (M_init i) δ seq t
```

**`thm5d_random_bits_amortized_linear_space`**\
`Solution/RandomnessBounds.lean`

```
theorem thm5d_random_bits_amortized_linear_space
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
              (M_init : Fin (2 ^ R) → Mem w S),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    ¬ CorrectlyExecutesFromWithinAmortized (D σ) (M_init σ) seq t).card : ℝ) ≤
                  γ * (2 : ℝ) ^ R) →
              let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 < (M₀ : ℝ) * max t 1 ∧
              (0 < γ → 2 * max t 1 ≤ (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 →
                Real.logb 2 (1 / γ) +
                  Real.logb 2 (((1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1) / (2 * max t 1)) <
                  (R : ℝ))
```

**`exists_heavy_subset_of_entropy`**\
`Solution/RealisticRandomness.lean`

```
theorem exists_heavy_subset_of_entropy {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let τ : ℝ := shannonEntropy μ / (1 - γ)
    let S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
    γ < ∑ ω ∈ S_τ, μ ω ∧
    1 ≤ S_τ.card ∧
    (S_τ.card : ℝ) ≤ (2 : ℝ) ^ τ
```

**`thm6a_shannon_entropy_worst_case_lookup`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6a_shannon_entropy_worst_case_lookup
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
                ∀ (D : Ω → MembershipStructure (w N) S)
                  (M_init : Ω → Mem (w N) S),
                  (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                    (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                        ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks, μ ω) ≤ γ) →
                  let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
                  (N : ℝ) ^ expD < (2 : ℝ) ^ (shannonEntropy μ / (1 - γ)) * T ∧
                  (1 - γ) * (expD * Real.logb 2 (N : ℝ) - Real.logb 2 T) < shannonEntropy μ
```

**`thm6a_shannon_entropy_amortized_linear_space`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6a_shannon_entropy_amortized_linear_space
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
              ∀ (D : Ω → MembershipStructure w S)
                (M_init : Ω → Mem w S),
                (∀ seq : List (Op w),
                  IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                  N ≤ seq.length → seq.length ≤ 2 * N →
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      ¬ CorrectlyExecutesFromWithinAmortized (D ω) (M_init ω) seq t, μ ω) ≤ γ) →
                let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
                (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                  (2 : ℝ) ^ (shannonEntropy μ / (1 - γ)) * max t 1
```

**`thm6b_per_query_whp_shannon_entropy`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6b_per_query_whp_shannon_entropy
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ T₀ : ℝ, 0 ≤ T₀ →
          ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
            ∀ (D : Ω → MembershipStructure (w N) S)
              (M_init : Ω → Mem (w N) S),
              (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                (∑ ω : Ω, μ ω * (cellChangesFrom (D ω) (M_init ω) (ks.map Op.insert) : ℝ)) ≤ T₀ * (N : ℝ) ∧
                (∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ (w N)), x ∉ (ks.take t).toFinset →
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
                      (execTree M_t ((D ω).tree (.lookup x))).2.1 = true ∨
                        d < (execTree M_t ((D ω).tree (.lookup x))).2.2, μ ω) ≤
                    (1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η)))) ∧
                (∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      let M_t := (execSeqFrom (D ω) (M_init ω) ∅ ((ks.take t).map Op.insert)).1
                      (execTree M_t ((D ω).tree (.lookup x))).2.1 = false, μ ω) ≤
                    1 / (6 * ((N : ℝ) ^ (2 : ℕ))))) →
              let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
              (1 / 6 : ℝ) * (expD * Real.logb 2 (N : ℝ) - Real.logb 2 (3 * max T₀ 1)) <
                shannonEntropy μ
```

**`thm6b_per_query_whp_uniform_bits`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6b_per_query_whp_uniform_bits
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ R : ℕ, ∀ T₀ : ℝ, 0 ≤ T₀ →
          ∀ (D : Fin (2 ^ R) → MembershipStructure (w N) S)
            (M_init : Fin (2 ^ R) → Mem (w N) S),
            (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
              ((∑ σ : Fin (2 ^ R), (cellChangesFrom (D σ) (M_init σ) (ks.map Op.insert) : ℝ)) / (2 : ℝ) ^ R) ≤
                T₀ * (N : ℝ) ∧
              (∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ (w N)), x ∉ (ks.take t).toFinset →
                (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                    (execTree M_t ((D σ).tree (.lookup x))).2.1 = true ∨
                      d < (execTree M_t ((D σ).tree (.lookup x))).2.2).card : ℝ) / (2 : ℝ) ^ R) ≤
                  (1 / 6 : ℝ) * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + 1 + η)))) ∧
              (∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
                (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                    (execTree M_t ((D σ).tree (.lookup x))).2.1 = false).card : ℝ) / (2 : ℝ) ^ R) ≤
                  1 / (6 * ((N : ℝ) ^ (2 : ℕ))))) →
            (min 2 η / (8 * (depthExp d : ℝ))) * Real.logb 2 (N : ℝ) <
              (R : ℝ) + Real.logb 2 (3 * max T₀ 1)
```

**`thm6b_per_query_sublog_tradeoff`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6b_per_query_sublog_tradeoff
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ T₀ : ℝ, 0 ≤ T₀ →
          ∀ d : ℕ, 1 ≤ d →
            ∀ δ_q : ℝ, 0 ≤ δ_q →
              let M₀' : ℕ := Nat.floor ((5 / 6 : ℝ) * (2 : ℝ) ^ R) + 1
              let T' : ℝ := 3 * max T₀ 1
              let δ' : ℝ := 3 * ((N + 1 : ℕ) : ℝ) * δ_q
              let Q_pq : ℝ :=
                min (Real.logb 2 (N : ℝ)) (amqLogM N w δ') /
                  (Real.logb 2 ((M₀' : ℝ) * T') + Real.logb 2 (w : ℝ))
              max (((2 ^ 64 : ℕ) : ℝ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q_pq →
              ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
                (M_init : Fin (2 ^ R) → Mem w S),
                (∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
                  ((∑ σ : Fin (2 ^ R), (cellChangesFrom (D σ) (M_init σ) (ks.map Op.insert) : ℝ)) / (2 : ℝ) ^ R) ≤
                    T₀ * (N : ℝ) ∧
                  (∀ t : ℕ, t ≤ ks.length → ∀ x : Fin (2 ^ w), x ∉ (ks.take t).toFinset →
                    (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                        let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                        (execTree M_t ((D σ).tree (.lookup x))).2.1 = true ∨
                          d < (execTree M_t ((D σ).tree (.lookup x))).2.2).card : ℝ) / (2 : ℝ) ^ R) ≤ δ_q) ∧
                  (∀ t : ℕ, t ≤ ks.length → ∀ x ∈ (ks.take t).toFinset,
                    (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                        let M_t := (execSeqFrom (D σ) (M_init σ) ∅ ((ks.take t).map Op.insert)).1
                        (execTree M_t ((D σ).tree (.lookup x))).2.1 = false).card : ℝ) / (2 : ℝ) ^ R) ≤
                      1 / (6 * ((N : ℝ) ^ (2 : ℕ))))) →
                (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_pq) - 3 < (d : ℝ)
```

**`thm6c_expected_amortized_shannon_entropy`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6c_expected_amortized_shannon_entropy
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ), IsProbDist μ →
              ∀ (D : Ω → MembershipStructure w S)
                (M_init : Ω → Mem w S),
                (∀ seq : List (Op w),
                  IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                  N ≤ seq.length → seq.length ≤ 2 * N →
                  (∑ ω ∈ Finset.univ.filter fun ω : Ω =>
                      (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true, μ ω) ≤ γ₀ ∧
                  (∑ ω : Ω, μ ω * ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)) ≤
                    t * (seq.length : ℝ)) →
                let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
                (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                  (2 : ℝ) ^ (2 * shannonEntropy μ / (1 - γ₀)) * max (2 * t / (1 - γ₀)) 1
```

**`thm6c_expected_amortized_uniform_bits`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6c_expected_amortized_uniform_bits
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
              (M_init : Fin (2 ^ R) → Mem w S),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                (((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    (execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.1 ≠ true).card : ℝ) / (2 : ℝ) ^ R) ≤ γ₀ ∧
                ((∑ σ : Fin (2 ^ R), ((execSeqFrom (D σ) (M_init σ) ∅ seq).2.2.2 : ℝ)) / (2 : ℝ) ^ R) ≤
                  t * (seq.length : ℝ)) →
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                (2 : ℝ) ^ R * max (2 * t / (1 - γ₀)) 1
```

**`thm6d_on_the_fly_worst_case_lookup`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6d_on_the_fly_worst_case_lookup
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ R_max : ℕ, ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ R_bar : ℝ, 0 ≤ R_bar →
                ∀ (D : Fin (2 ^ R_max) → MembershipStructure (w N) S)
                  (M_init : Fin (2 ^ R_max) → Mem (w N) S)
                  (L : Fin (2 ^ R_max) → List (Fin (2 ^ (w N))) → ℕ),
                  (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                    ∀ r : ℕ, ∀ ω ω' : Fin (2 ^ R_max),
                      ω.1 % 2 ^ r = ω'.1 % 2 ^ r → L ω ks ≤ r →
                      (IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks ↔
                        IsGoodOnInserts (D ω') (M_init ω') d δ (Nat.floor (T * (N : ℝ))) ks)) →
                  (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                    (((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
                        ¬ IsGoodOnInserts (D ω) (M_init ω) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) /
                      (2 : ℝ) ^ R_max) ≤ γ₀ ∧
                    ((∑ ω : Fin (2 ^ R_max), (L ω ks : ℝ)) / (2 : ℝ) ^ R_max) ≤ R_bar) →
                  let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
                  expD * Real.logb 2 (N : ℝ) < 2 * R_bar / (1 - γ₀) + Real.logb 2 T ∧
                  ((1 - γ₀) / 2) * (expD * Real.logb 2 (N : ℝ) - Real.logb 2 T) < R_bar
```

**`thm6d_on_the_fly_amortized_linear_space`**\
`Solution/RealisticRandomness.lean`

```
theorem thm6d_on_the_fly_amortized_linear_space
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R_max : ℕ, ∀ γ₀ : ℝ, 0 ≤ γ₀ → γ₀ < 1 →
          ∀ t R_bar : ℝ, 0 ≤ t → 0 ≤ R_bar →
            ∀ (D : Fin (2 ^ R_max) → MembershipStructure w S)
              (M_init : Fin (2 ^ R_max) → Mem w S)
              (L : Fin (2 ^ R_max) → List (Op w) → ℕ),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                ∀ r : ℕ, ∀ ω ω' : Fin (2 ^ R_max),
                  ω.1 % 2 ^ r = ω'.1 % 2 ^ r → L ω seq ≤ r →
                  (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2 =
                    (execSeqFrom (D ω') (M_init ω') ∅ seq).2.2) →
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                (((Finset.univ.filter fun ω : Fin (2 ^ R_max) =>
                    (execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.1 ≠ true).card : ℝ) / (2 : ℝ) ^ R_max) ≤ γ₀ ∧
                ((∑ ω : Fin (2 ^ R_max), ((execSeqFrom (D ω) (M_init ω) ∅ seq).2.2.2 : ℝ)) /
                  (2 : ℝ) ^ R_max) ≤ t * (seq.length : ℝ) ∧
                ((∑ ω : Fin (2 ^ R_max), (L ω seq : ℝ)) / (2 : ℝ) ^ R_max) ≤ R_bar) →
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 <
                (2 : ℝ) ^ (3 * R_bar / (1 - γ₀)) * max (3 * t / (1 - γ₀)) 1
```

**`dec_dyadic_first_probe_hitting`**\
`Solution/Decoupled/FirstProbe.lean`

```
theorem dec_dyadic_first_probe_hitting
    {u bCell S L B k : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hk24 : 24 ≤ k)
    (hS : 0 < S)
    (st : DecCacheStruct u bCell S L B ρ U)
    (v₀ : Fin st.numCache)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ ρ / 2) (hρ_le : ρ ≤ 1)
    (h4S_le : 4 * (S : ℝ) / ε ≤ (2 : ℝ) ^ k)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ S)
    (hs_hyp : 400 * (k : ℝ) * ((B + k : ℕ) : ℝ) / ε ≤ (s : ℝ))
    (hu_hyp : 2 * ((B + k : ℕ) : ℝ) ≤
      ε * (ε * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)) / (512 * (k : ℝ))) :
    let uTarget : ℝ := ε * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)
    ∃ (Q : Finset (Fin S)) (U' : Finset (Fin (2 ^ u))),
      Q.card ≤ (k + 1) * s ∧
      U' ⊆ st.active v₀ ∧
      (1 / 2 : ℝ) * uTarget ≤ (U'.card : ℝ) ∧
      (U'.card : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * uTarget ∧
      (∀ x ∈ U', st.a1 hS v₀ x ∈ Q) ∧
      (∀ v : Fin st.numCache,
        ε * (U.card : ℝ) ≤ ((st.probeAgree hS v v₀).card : ℝ) →
        ε / (128 * (k : ℝ)) * uTarget ≤
          (((U' ∩ st.active v).filter (fun x => st.a1 hS v x ∈ Q)).card : ℝ))
```

**`dec_probe1_resolution_delta_collapse`**\
`Solution/Decoupled/DepthCollapse.lean`

```
theorem dec_probe1_resolution_delta_collapse
    {N u bCell wEff S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ wEff)
    (hL : 1 ≤ L)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (st : DecCacheStruct u bCell S L B ρ U)
    (hrr : st.IsRootReading)
    (hB_le : B ≤ 2 ^ wEff)
    (M_base : Mem bCell S)
    (r W dMax : ℕ)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ wEff)
    (hW : 1 ≤ W) (hW_le : W ≤ 2 ^ wEff)
    (hdMax : 1 ≤ dMax) (hdMax_le : dMax + 1 ≤ 2 ^ wEff)
    (hp1_le : 10 / (ρ * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 8) :
    let p₁ : ℝ := 10 / (ρ * ((r + 1 : ℕ) : ℝ))
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
    ∃ stOut : DecCacheStruct u bCell S (L - 1) bOut (ρ / 3) U,
      ∀ (X : Finset (Fin (2 ^ u))) (Λ : ℝ) (_hΛ : 1 ≤ Λ)
        (M : Fin (r + 1) → Mem bCell S) (v : Fin (r + 1) → Fin st.numCache)
        (Xj : Fin (r + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_base (M ⟨0, by omega⟩) ≤ W →
        (∑ j : Fin r, Internal.hammingDist (M j.castSucc) (M j.succ)) ≤ dMax →
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeAgree hS (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        (∀ j : Fin (r + 1), X ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((r + 1 : ℕ) : ℝ) * Λ) X (M ⟨0, by omega⟩) vOut
```

**`dec_inductive_depth_lower_bound`**\
`Solution/Decoupled/InductiveBound.lean`

```
theorem dec_inductive_depth_lower_bound
    (L : ℕ) :
    ∀ {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
      (hN : 16 ≤ N)
      (hC : 1 ≤ C)
      (hT' : 1 ≤ T')
      (hβ1 : 1000000 ≤ β)
      (hw24 : 24 ≤ wEff)
      (hbCell_le : bCell ≤ wEff)
      (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
      (hβwEff : wEff ≤ β)
      (hβT : 1000000 * 21 ^ L * T' ≤ β)
      (hΛ₀ : 1 ≤ Λ₀)
      (hβN : β ^ eMax L a b c lam ≤ N)
      (hβU : (N : ℝ) * (C : ℝ) ^ (kC + L) * Λ₀ * (β : ℝ) ^ eMax L a b c lam ≤ (2 : ℝ) ^ u)
      {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
      (st : DecCacheStruct u bCell (C * N) L B ρ U)
      (N' : ℕ) (Λ : ℝ)
      (hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
      (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
      (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L a b)
      (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
      (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
      (X_init : Finset (Fin (2 ^ u))) (hXinit : X_init.card + N' ≤ N)
      (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
      (hInitValid : st.IsValidState N Λ X_init M_init v_init)
      (P : DecOnlinePlayer st X_init N' M_init v_init),
      ∃ H : List (Batch u),
        IsValidBatchSeq U X_init N' H ∧
        H.length ≤ β ^ eParam L a b ∧
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
            ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
                (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
         T' * N' < P.totalCost H)
```

**`dec_ensemble_io_cell_changes`**\
`Solution/Decoupled/Theorems.lean`

```
theorem dec_ensemble_io_cell_changes
    (N u bCell wEff K C d T' B_cc β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hK : 1 ≤ K)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 ((K * C) * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ d * T' ≤ β)
    (hKB : K * B_cc ≤ T' * N)
    (hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam d 0 1)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ u)
    (D : Fin K → IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Fin K → Mem bCell (C * N))
    (c_init : Fin K → Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ∀ i : Fin K, ¬ IsIOGoodOnInserts (D i) (M_init i) (c_init i) d δ B_cc ks
```

**`dec_worst_case_io_lower_bound`**\
`Solution/Decoupled/Theorems.lean`

```
theorem dec_worst_case_io_lower_bound
    (N u bCell wEff C L T' β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L 0 1)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ u)
    (D : IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧ ¬ IsIOGoodOnInserts D M_init c_init L δ (T' * N) ks
```

**`dec_amortized_io_lower_bound`**\
`Solution/Decoupled/Theorems.lean`

```
theorem dec_amortized_io_lower_bound
    (N u bCell wEff C L N' T' β M_ram : ℕ) (δ tu tq : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hL : 1 ≤ L)
    (hN'pos : 1 ≤ N')
    (hN'hi : N' ≤ N - 1)
    (hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ))
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (htu0 : 0 ≤ tu)
    (htq0 : 0 ≤ tq)
    (hAmp : tu * (N' : ℝ) + tq * (N : ℝ) < ((L + 1 : ℕ) : ℝ) * (N : ℝ))
    (hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ))
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L 0 1)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ u)
    (D : IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesIODeltaAMQAsymmetricFrom D M_init c_init δ seq tu tq
```

**`dec_symmetric_amortized_io_lower_bound`**\
`Solution/Decoupled/Theorems.lean`

```
theorem dec_symmetric_amortized_io_lower_bound
    (N u bCell wEff C T β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT : 1 ≤ T)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (2 * T) 0 1)
    (hβN : β ^ depthExp (2 * T) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (2 * T) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ u)
    (D : IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)
```

**`thm7a_decoupled_amortized_lower_bound`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7a_decoupled_amortized_lower_bound
    (N u bCell S M_ram T : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hRcell :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / Real.logb 2 (W_eff : ℝ))
    (D : IOMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_cell : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / Real.logb 2 (W_eff : ℝ)
    let R_space : ℝ := decHeadroom N u δ / max 1 (Real.logb 2 (C : ℝ))
    min ((1 / 4 : ℝ) * Real.logb 2 (Real.logb 2 R_cell) - 2) ((1 / 4 : ℝ) * R_space) < (T : ℝ)
```

**`thm7b_external_memory_io_linear_blocks`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7b_external_memory_io_linear_blocks
    (N B_blk u S M_ram T : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hBblk : 1 ≤ B_blk)
    (hu : 2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u)
    (hS1 : 1 ≤ S)
    (hSN : S ≤ N)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδN : δ ≤ 1 / (N : ℝ))
    (hT : 1 ≤ T)
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      (Real.logb 2 (N : ℝ) - 1) / Real.logb 2 ((effWidth (B_blk * u) N : ℕ) : ℝ))
    (D : IOMembershipStructure u (B_blk * u) S M_ram)
    (M_init : Mem (B_blk * u) S) (c_init : Fin (2 ^ M_ram))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)) :
    let W_io : ℕ := effWidth (B_blk * u) N
    (1 / 4 : ℝ) * Real.logb 2 (Real.logb 2 ((Real.logb 2 (N : ℝ) - 1) /
      Real.logb 2 (W_io : ℝ))) - 2 < (T : ℝ)
```

**`thm7b_external_memory_io_poly_blocks`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7b_external_memory_io_poly_blocks
    (c : ℝ) (hc : 1 ≤ c) (u B_blk S M_ram : ℕ → ℕ)
    (hB_pos : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ B_blk N)
    (hb_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (max 2 ((B_blk N * u N : ℕ) : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hu_superlog : Filter.Tendsto (fun N : ℕ => (u N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop Filter.atTop)
    (hS_lo : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ S N)
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (N : ℝ) ^ c)
    (hMram : ∀ᶠ N : ℕ in Filter.atTop, (M_ram N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∀ T : ℕ, 1 ≤ T →
      ∀ᶠ N in Filter.atTop,
        ∀ (D : IOMembershipStructure (u N) (B_blk N * u N) (S N) (M_ram N))
          (M_init : Mem (B_blk N * u N) (S N)) (c_init : Fin (2 ^ M_ram N)),
          ∃ seq : List (Op (u N)),
            IsValidSeq N (u N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init 0 seq (T : ℝ)
```

**`thm7c_subexponential_space_impossibility`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7c_subexponential_space_impossibility
    (u bCell S M_ram : ℕ → ℕ) (f : ℕ → ℝ)
    (hf_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ f N)
    (hf_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (f N)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (bCell N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hu_dom : Filter.Tendsto (fun N : ℕ => ((u N : ℝ) - Real.logb 2 (N : ℝ)) / max 1 (f N))
      Filter.atTop Filter.atTop)
    (hu_min : ∀ᶠ N : ℕ in Filter.atTop, 2 * Real.logb 2 (N : ℝ) + 1 ≤ (u N : ℝ))
    (hS_lo : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ S N)
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (2 : ℝ) ^ (f N))
    (hb_pos : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hMram : ∀ᶠ N : ℕ in Filter.atTop, (M_ram N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∀ T : ℕ, 1 ≤ T →
      ∀ᶠ N in Filter.atTop,
        ∀ (D : IOMembershipStructure (u N) (bCell N) (S N) (M_ram N))
          (M_init : Mem (bCell N) (S N)) (c_init : Fin (2 ^ M_ram N)),
          ∃ seq : List (Op (u N)),
            IsValidSeq N (u N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init 0 seq (T : ℝ)
```

**`thm7c_unbounded_keys_impossibility`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7c_unbounded_keys_impossibility
    (c : ℝ) (hc : 1 ≤ c) (u bCell S M_ram : ℕ → ℕ)
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (bCell N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hu_superlog : Filter.Tendsto (fun N : ℕ => (u N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop Filter.atTop)
    (hS_lo : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ S N)
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (N : ℝ) ^ c)
    (hb_pos : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hMram : ∀ᶠ N : ℕ in Filter.atTop, (M_ram N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∀ T : ℕ, 1 ≤ T →
      ∀ᶠ N in Filter.atTop,
        ∀ (D : IOMembershipStructure (u N) (bCell N) (S N) (M_ram N))
          (M_init : Mem (bCell N) (S N)) (c_init : Fin (2 ^ M_ram N)),
          ∃ seq : List (Op (u N)),
            IsValidSeq N (u N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init 0 seq (T : ℝ)
```

**`thm7d_decoupled_io_shannon_entropy`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7d_decoupled_io_shannon_entropy
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (δ T γ : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ T →
          0 ≤ γ →
          γ < 1 →
          ∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ),
            IsProbDist μ →
            ∀ (D : Ω → IOMembershipStructure u bCell S M_ram)
              (M_init : Ω → Mem bCell S) (c_init : Ω → Fin (2 ^ M_ram)),
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                1 - γ ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
                  IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d δ
                    (Nat.floor (T * (N : ℝ))) ks), μ ω) →
              min 1 η / (8 * (depthExp d : ℝ)) * Real.logb 2 (N : ℝ) <
                shannonEntropy μ / (1 - γ) + Real.logb 2 T
```

**`thm7d_decoupled_io_uniform_bits`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7d_decoupled_io_uniform_bits
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram R : ℕ) (δ T γ : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ T →
          0 ≤ γ →
          γ < 1 →
          ∀ (D : Fin (2 ^ R) → IOMembershipStructure u bCell S M_ram)
            (M_init : Fin (2 ^ R) → Mem bCell S) (c_init : Fin (2 ^ R) → Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              (1 - γ) * ((2 ^ R : ℕ) : ℝ) ≤
                ((Finset.univ.filter (fun r : Fin (2 ^ R) =>
                  IsIOGoodOnInserts (D r) (M_init r) (c_init r) d δ
                    (Nat.floor (T * (N : ℝ))) ks)).card : ℝ)) →
            min 1 η / (8 * (depthExp d : ℝ)) * Real.logb 2 (N : ℝ) <
              (R : ℝ) + Real.logb 2 T
```

**`thm7d_decoupled_io_deterministic_sharp`**\
`Solution/Decoupled/Theorems.lean`

```
theorem thm7d_decoupled_io_deterministic_sharp
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (δ T : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ T →
          ∀ (D : IOMembershipStructure u bCell S M_ram)
            (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              IsIOGoodOnInserts D M_init c_init d δ (Nat.floor (T * (N : ℝ))) ks) →
            (N : ℝ) ^ (min 1 η / (8 * (depthExp d : ℝ))) < T
```

**`thm8a_unlimited_randomness_seq_failure`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8a_unlimited_randomness_seq_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram d T β : ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (_hd : 1 ≤ d)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ d * T ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ dParam d 0 1)
    (hβM : β ^ depthExp d ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ u₀)
    (D : Ω → IOMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFail : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ M →
      μ {ω : Ω | ¬ IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d 0 (T * M) ks} ≤
        ENNReal.ofReal γ) :
    (2 : ℝ) ^ (-( (u₀ * M + 1 : ℕ) : ℝ)) ≤ γ
```

**`thm8a_unlimited_randomness_per_op_failure`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8a_unlimited_randomness_per_op_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram d T β : ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (_hd : 1 ≤ d)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ d * T ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ dParam d 0 1)
    (hβM : β ^ depthExp d ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ d *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ u₀)
    (D : Ω → IOMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFailLkp : ∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ M →
      μ {ω : Ω |
          let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
          let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
          lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ)
    (hFailIns : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ M → ks ≠ [] →
      μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤ ENNReal.ofReal γ) :
    (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) ≤ γ
```

**`thm8a_unlimited_randomness_amortized_failure`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8a_unlimited_randomness_amortized_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram T β : ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ dParam (2 * T) 0 1)
    (hβM : β ^ depthExp (2 * T) ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ (2 * T) *
      (β : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ u₀)
    (D : Ω → IOMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFail : ∀ seq : List (Op u),
      IsValidSeq M u seq → IsDeleteFreeDistinct seq → M ≤ seq.length → seq.length ≤ 2 * M →
      μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
          0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) :
    (2 : ℝ) ^ (-((2 * M * (u₀ + 1) + 1 : ℕ) : ℝ)) ≤ γ
```

**`thm8b_kuszmaul_scaling_per_op`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8b_kuszmaul_scaling_per_op
    (d C₀ T : ℕ) (hd : 3 ≤ d) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T)
    (κ ε : ℝ) (hκ1 : 1 < κ) (hκd : κ < (d : ℝ)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil (κ * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ max (Nat.ceil (κ * Real.logb 2 (N : ℝ))) (2 * Nat.ceil (Real.logb 2 (N : ℝ))) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (N : ℝ) ^ (-(N : ℝ) ^ (1 - (κ - 1) / ((d : ℝ) - 1) + ε)) ≤ γ
```

**`thm8b_kuszmaul_scaling_amortized`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8b_kuszmaul_scaling_amortized
    (C₀ T : ℕ) (hC₀ : 1 ≤ C₀) (hT : 2 ≤ T)
    (κ ε : ℝ) (hκ1 : 1 < κ) (hκT : κ < ((2 * T : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil (κ * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ max (Nat.ceil (κ * Real.logb 2 (N : ℝ))) (2 * Nat.ceil (Real.logb 2 (N : ℝ))) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
              (N : ℝ) ^ (-(N : ℝ) ^ (1 - (κ - 1) / (((2 * T : ℕ) : ℝ) - 1) + ε)) ≤ γ
```

**`thm8c_two_probe_collapse`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8c_two_probe_collapse
    (C₀ T : ℕ) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ 2 * Nat.ceil (Real.logb 2 (N : ℝ)) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ 2 < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (depthExp 2 + 2)) ≤ γ
```

**`thm8c_amortized_one_collapse`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8c_amortized_one_collapse (C₀ : ℕ) (hC₀ : 1 ≤ C₀) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ 2 * Nat.ceil (Real.logb 2 (N : ℝ)) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (1 : ℝ)} ≤ ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (depthExp 2 + 2)) ≤ γ
```

**`thm8d_polylog_long_keys_collapse`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8d_polylog_long_keys_collapse
    (c a η : ℝ) (hc : 1 ≤ c) (ha : 0 ≤ a) (hη : 0 < η)
    (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (max 1 a * (depthExp d : ℝ) + 2)) ≤ γ
```

**`thm8d_polylog_long_keys_amortized`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8d_polylog_long_keys_amortized
    (c a η : ℝ) (hc : 1 ≤ c) (ha : 0 ≤ a) (hη : 0 < η)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil ((2 * c * (T : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → IOMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ seq : List (Op u),
                IsValidSeq N u seq → IsDeleteFreeDistinct seq →
                1 ≤ seq.length → seq.length ≤ 2 * N →
                μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                    0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (max 1 a * (depthExp (2 * T) : ℝ) + 2)) ≤ γ
```

**`thm8d_subpoly_long_keys_collapse`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8d_subpoly_long_keys_collapse
    (c η α : ℝ) (hc : 1 ≤ c) (hη : 0 < η) (hα : 0 < α)
    (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T)
    (u bCell : ℕ → ℕ)
    (hu : ∀ᶠ N : ℕ in Filter.atTop, Nat.ceil ((c * (d : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u N)
    (hb1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (bCell N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (S : ℕ), 1 ≤ S → (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
          0 ≤ γ →
          ∀ (D : Ω → IOMembershipStructure (u N) (bCell N) S 0)
            (M_init : Ω → Mem (bCell N) S)
            (c_init : Ω → Fin (2 ^ 0)),
            (∀ (ks : List (Fin (2 ^ u N))) (x : Fin (2 ^ u N)), ks.Nodup → ks.length ≤ N →
              μ {ω : Ω |
                  let res := execIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                  let lres := execIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                  lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨ d < lres.2.2.2} ≤ ENNReal.ofReal γ) →
            (∀ ks : List (Fin (2 ^ u N)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
              μ {ω : Ω | T < lastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                ENNReal.ofReal γ) →
            (N : ℝ) ^ (-(N : ℝ) ^ α) ≤ γ
```

**`thm8d_full_length_refutes_superexp`**\
`Solution/Decoupled/FailureProb.lean`

```
theorem thm8d_full_length_refutes_superexp
    (c η : ℝ) (hc : 1 ≤ c) (hη : 0 < η)
    (T : ℕ) (hT : 1 ≤ T)
    (u bCell : ℕ → ℕ)
    (hu : ∀ᶠ N : ℕ in Filter.atTop,
      Nat.ceil (((c - 1) * ((2 * T : ℕ) : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u N)
    (hb1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (bCell N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (S : ℕ), 1 ≤ S → (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
          0 ≤ γ →
          ∀ (D : Ω → IOMembershipStructure (u N) (bCell N) S 0)
            (M_init : Ω → Mem (bCell N) S)
            (c_init : Ω → Fin (2 ^ 0)),
            (∀ seq : List (Op (u N)),
              IsValidSeq N (u N) seq → IsDeleteFreeDistinct seq →
              N ≤ seq.length → seq.length ≤ 2 * N →
              μ {ω : Ω | ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω)
                  0 seq (T : ℝ)} ≤ ENNReal.ofReal γ) →
            (N : ℝ) ^ (-((2 * ((c - 1) * ((2 * T : ℕ) : ℝ) + 1) + 2 * η) * (N : ℝ))) ≤ γ
```

**`par_dyadic_first_probe_hitting`**\
`Solution/Parallel/FirstProbe.lean`

```
theorem par_dyadic_first_probe_hitting
    {u bCell S w₁ B k : ℕ} {rest : List ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hk24 : 24 ≤ k)
    (hS2 : 2 ≤ S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (v₀ : Fin st.numCache)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ ρ / 2) (hρ_le : ρ ≤ 1)
    (h4S_le : 4 * (S : ℝ) / (ε / ((w₁ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ k)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ S)
    (hs_hyp : 400 * (k : ℝ) * ((B + k : ℕ) : ℝ) / (ε / ((w₁ + 1 : ℕ) : ℝ)) ≤ (s : ℝ))
    (hu_hyp : 2 * ((B + k : ℕ) : ℝ) ≤
      (ε / ((w₁ + 1 : ℕ) : ℝ)) *
        ((ε / ((w₁ + 1 : ℕ) : ℝ)) * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)) /
        (512 * (k : ℝ))) :
    let W : ℕ := w₁ + 1
    let ε' : ℝ := ε / (W : ℝ)
    let uTarget : ℝ := ε' * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)
    ∃ (Q : Finset (Fin S)) (U' : Finset (Fin (2 ^ u))),
      Q.card ≤ W * (k + 1) * s ∧
      U' ⊆ st.active v₀ ∧
      (1 / 2 : ℝ) * uTarget ≤ (U'.card : ℝ) ∧
      (U'.card : ℝ) ≤ 2 * (W : ℝ) * ((k + 1 : ℕ) : ℝ) * uTarget ∧
      (∀ x ∈ U', (st.addrSet v₀ x ∩ Q).Nonempty) ∧
      (∀ v : Fin st.numCache,
        ε * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
        ε' / (128 * (k : ℝ)) * uTarget ≤
          (((U' ∩ st.active v).filter (fun x => (st.addrSet v x ∩ Q).Nonempty)).card : ℝ))
```

**`par_direct_round_delta_collapse`**\
`Solution/Parallel/DepthCollapse.lean`

```
theorem par_direct_round_delta_collapse
    {N u bCell wEff S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hS : 0 < S) (hS_le : S ≤ 2 ^ wEff)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hB_le : B ≤ 2 ^ wEff)
    (M_base : Mem bCell S)
    (r W dMax : ℕ)
    (hr : 1 ≤ r) (hr_le : r + 1 ≤ 2 ^ wEff)
    (hW : 1 ≤ W) (hW_le : W ≤ 2 ^ wEff)
    (hdMax : 1 ≤ dMax) (hdMax_le : dMax + 1 ≤ 2 ^ wEff)
    (hp1_le : parCollapseP1 w₁ r ρ ≤ 1 / 8) :
    let p₁ : ℝ := parCollapseP1 w₁ r ρ
    let bOut : ℕ := Nat.ceil (8 * p₁ * (W : ℝ) * (wEff : ℝ) +
      ((r + 1 : ℕ) : ℝ) * (B : ℝ) + 3 * (dMax : ℝ) * (wEff : ℝ) + 5 * (wEff : ℝ))
    ∃ stOut : ParCacheStruct u bCell S rest bOut (ρ / 3) U,
      ∀ (X : Finset (Fin (2 ^ u))) (Λ : ℝ) (_hΛ : 1 ≤ Λ)
        (M : Fin (r + 1) → Mem bCell S) (v : Fin (r + 1) → Fin st.numCache)
        (Xj : Fin (r + 1) → Finset (Fin (2 ^ u))),
        Internal.hammingDist M_base (M ⟨0, by omega⟩) ≤ W →
        (∑ j : Fin r, Internal.hammingDist (M j.castSucc) (M j.succ)) ≤ dMax →
        (∀ a b : Fin (r + 1), a < b →
          ((st.probeOverlap (v a) (v b)).card : ℝ) <
            ρ / (4 * ((r + 1 : ℕ) : ℝ) ^ 2) * (U.card : ℝ)) →
        (∀ j : Fin (r + 1), X ⊆ Xj j ∧ st.IsValidState N Λ (Xj j) (M j) (v j)) →
        ∃ vOut : Fin stOut.numCache,
          stOut.IsValidState N (((r + 1 : ℕ) : ℝ) * Λ) X (M ⟨0, by omega⟩) vOut
```

**`parDepthExp_two_eq`**\
`Solution/Parallel/Params.lean`

```
theorem parDepthExp_two_eq : parDepthExp [2] = 4201
```

**`parDepthExp_one_eq`**\
`Solution/Parallel/Params.lean`

```
theorem parDepthExp_one_eq : parDepthExp [1] = 209
```

**`K_par_cons_le`**\
`Solution/Parallel/Params.lean`

```
theorem K_par_cons_le (w : ℕ) (rest : List ℕ) :
    K_par (w :: rest) ≤ (128 * (w + 1)) ^ w * (K_par rest) ^ (w + 1)
```

**`K_par_singleton_le`**\
`Solution/Parallel/Params.lean`

```
theorem K_par_singleton_le (d : ℕ) : K_par [d] ≤ (256 * (d + 1)) ^ (d + 1)
```

**`parDepthExp_singleton_le`**\
`Solution/Parallel/Params.lean`

```
theorem parDepthExp_singleton_le (d : ℕ) : parDepthExp [d] ≤ (256 * (d + 1)) ^ (d + 2)
```

**`parDepthExp_one_adaptive_le`**\
`Solution/Parallel/Params.lean`

```
theorem parDepthExp_one_adaptive_le (d : ℕ) :
    parDepthExp [1, d] ≤ (256 * (d + 1)) ^ (2 * d + 4)
```

**`parDepthExp_pair_le`**\
`Solution/Parallel/Params.lean`

```
theorem parDepthExp_pair_le (c₁ d : ℕ) :
    parDepthExp [c₁, d] ≤ (256 * (c₁ + d + 1)) ^ ((c₁ + 1) * (d + 2))
```

**`K_par_replicate_le`**\
`Solution/Parallel/Params.lean`

```
theorem K_par_replicate_le (k d : ℕ) :
    K_par (List.replicate k d) ≤ (256 * (d + 1)) ^ (2 * (d + 1) ^ k - 1)
```

**`parDepthExp_replicate_le`**\
`Solution/Parallel/Params.lean`

```
theorem parDepthExp_replicate_le (k d : ℕ) :
    parDepthExp (List.replicate k d) ≤ (256 * (d + 1)) ^ (2 * (d + 1) ^ k)
```

**`par_inductive_depth_lower_bound`**\
`Solution/Parallel/InductiveBound.lean`

```
theorem par_inductive_depth_lower_bound
    (ws : List ℕ) :
    ∀ {N u bCell wEff C kC T' a b c lam β : ℕ} {Λ₀ : ℝ}
      (hN : 16 ≤ N)
      (hC : 1 ≤ C)
      (hT' : 1 ≤ T')
      (hβ1 : 1000000 ≤ β)
      (hw24 : 24 ≤ wEff)
      (hbCell_le : bCell ≤ wEff)
      (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
      (hβwEff : wEff ≤ β)
      (hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
      (hΛ₀ : 1 ≤ Λ₀)
      (hβN : β ^ parEMax ws a b c lam ≤ N)
      (hβU : (N : ℝ) * (C : ℝ) ^ (kC + ws.sum) * Λ₀ * (β : ℝ) ^ parEMax ws a b c lam ≤ (2 : ℝ) ^ u)
      {B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
      (st : ParCacheStruct u bCell (C * N) ws B ρ U)
      (N' : ℕ) (Λ : ℝ)
      (hN'pos : 1 ≤ N') (hN'lo : (N : ℝ) / (β : ℝ) ^ b ≤ (N' : ℝ)) (hN'hi : N' ≤ N)
      (hρlo : (β : ℝ)⁻¹ ^ a ≤ ρ) (hρhi : ρ ≤ 1)
      (hB : (B : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDParam ws a b)
      (hΛlo : 1 ≤ Λ) (hΛhi : Λ ≤ Λ₀ * (β : ℝ) ^ lam)
      (hU : (2 : ℝ) ^ u / ((C : ℝ) ^ kC * (β : ℝ) ^ c) ≤ (U.card : ℝ))
      (X_init : Finset (Fin (2 ^ u))) (hXinit : X_init.card + N' ≤ N)
      (M_init : Mem bCell (C * N)) (v_init : Fin st.numCache)
      (hInitValid : st.IsValidState N Λ X_init M_init v_init)
      (P : ParOnlinePlayer st X_init N' M_init v_init),
      ∃ H : List (Batch u),
        IsValidBatchSeq U X_init N' H ∧
        H.length ≤ β ^ parEParam ws a b ∧
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ H.length ∧
            ¬ st.IsValidState N Λ (seqSetState X_init (H.take i))
                (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∨
         T' * N' < P.totalCost H)
```

**`par_ensemble_io_cell_changes`**\
`Solution/Parallel/Theorems.lean`

```
theorem par_ensemble_io_cell_changes
    (N u bCell wEff K C : ℕ) (ws : List ℕ) (T' B_cc β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hK : 1 ≤ K)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 ((K * C) * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
    (hKB : K * B_cc ≤ T' * N)
    (hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : Fin K → ParMembershipStructure u bCell (C * N) M_ram)
    (M_init : Fin K → Mem bCell (C * N))
    (c_init : Fin K → Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ∀ i : Fin K, ¬ IsParIOGoodOnInserts (D i) (M_init i) (c_init i) ws δ B_cc ks
```

**`par_worst_case_io_lower_bound`**\
`Solution/Parallel/Theorems.lean`

```
theorem par_worst_case_io_lower_bound
    (N u bCell wEff C : ℕ) (ws : List ℕ) (T' β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ¬ IsParIOGoodOnInserts D M_init c_init ws δ (T' * N) ks
```

**`par_symmetric_amortized_lower_bound`**\
`Solution/Parallel/Theorems.lean`

```
theorem par_symmetric_amortized_lower_bound
    (N u bCell wEff C T β M_ram : ℕ) (ws : List ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT : 1 ≤ T)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (hWidths : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (extractTruncParROTree (2 * T) (fun _ => none) (D.tree c (.lookup x))).HasRoundWidths ws)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)
```

**`par_symmetric_amortized_lower_bound_rounds`**\
`Solution/Parallel/Theorems.lean`

```
theorem par_symmetric_amortized_lower_bound_rounds
    (N u bCell wEff C k T β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N) (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff) (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ (List.replicate k (2 * T)).sum * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp (List.replicate k (2 * T)))
    (hβN : β ^ parDepthExp (List.replicate k (2 * T)) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (List.replicate k (2 * T)).sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp (List.replicate k (2 * T)) ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds k)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧ IsDeleteFreeDistinct seq ∧ N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)
```

**`par_symmetric_amortized_lower_bound_oneAdaptive`**\
`Solution/Parallel/Theorems.lean`

```
theorem par_symmetric_amortized_lower_bound_oneAdaptive
    (N u bCell wEff C c₁ T β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N) (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff) (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ([c₁, 2 * T]).sum * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp [c₁, 2 * T])
    (hβN : β ^ parDepthExp [c₁, 2 * T] ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ ([c₁, 2 * T]).sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp [c₁, 2 * T] ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds 2)
    (hWidth1 : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (D.tree c (.lookup x)).HasIORound1WidthAtMost c₁)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧ IsDeleteFreeDistinct seq ∧ N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)
```

**`par_cleankill_ensemble_amortized_lower_bound`**\
`Solution/Parallel/Theorems.lean`

```
theorem par_cleankill_ensemble_amortized_lower_bound
    (N u bCell wEff K C T β M_ram : ℕ) (ws : List ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hK : 1 ≤ K)
    (h4K : 4 * K ≤ N)
    (hC : 1 ≤ C)
    (hT : 1 ≤ T)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 ((K * C) * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * (4 * K * T) ≤ β)
    (hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : Fin K → ParMembershipStructure u bCell (C * N) M_ram)
    (hWidths : ∀ (i : Fin K) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (extractTruncParROTree (4 * K * T) (fun _ => none) ((D i).tree c (.lookup x))).HasRoundWidths ws)
    (M_init : Fin K → Mem bCell (C * N)) (c_init : Fin K → Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ∀ i : Fin K, ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D i) (M_init i) (c_init i) δ seq (T : ℝ)
```

**`thm9a_k_round_parallel_amortized_lower_bound`**\
`Solution/Parallel/Theorems.lean`

```
theorem thm9a_k_round_parallel_amortized_lower_bound
    (N u bCell S M_ram k : ℕ) (δ T : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hk : 1 ≤ k)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1)
    (D : ParMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds k)
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1
    let R_space : ℝ := decHeadroom N u δ / max (Real.logb 2 (C : ℝ)) 1
    min ((1 / 32 : ℝ) * (Real.logb 2 R_eff / Real.logb 2 (Real.logb 2 R_eff)) ^ ((1 : ℝ) / (k : ℝ)) - 1)
      (R_space / (16 * (k : ℝ)) - 1) < T
```

**`thm9a_one_round_parallel_amortized_lower_bound`**\
`Solution/Parallel/Theorems.lean`

```
theorem thm9a_one_round_parallel_amortized_lower_bound
    (N u bCell S M_ram : ℕ) (δ T : ℝ)
    (hN : 16 ≤ N) (hu : 1 ≤ u) (hbCell : 1 ≤ bCell) (hS : 1 ≤ S)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hT : 1 ≤ T)
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1)
    (D : ParMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds 1)
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1
    let R_space : ℝ := decHeadroom N u δ / max (Real.logb 2 (C : ℝ)) 1
    min ((1 / 32 : ℝ) * (Real.logb 2 R_eff / Real.logb 2 (Real.logb 2 R_eff)) - 1)
      (R_space / 16 - 1) < T
```

**`thm9b_one_round_adaptive_amortized_lower_bound`**\
`Solution/Parallel/Theorems.lean`

```
theorem thm9b_one_round_adaptive_amortized_lower_bound
    (N u bCell S M_ram : ℕ) (δ T : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1)
    (D : ParMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds 2)
    (hWidth1 : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (D.tree c (.lookup x)).HasIORound1WidthAtMost 1)
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1
    let R_space : ℝ := decHeadroom N u δ / max (Real.logb 2 (C : ℝ)) 1
    min ((1 / 32 : ℝ) * (Real.logb 2 R_eff / Real.logb 2 (Real.logb 2 R_eff)) - 1)
      (R_space / 16 - 1) < T
```

**`thm9c_worst_case_shannon_entropy`**\
`Solution/Parallel/Theorems.lean`

```
theorem thm9c_worst_case_shannon_entropy
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (ws : List ℕ) (hws : 1 ≤ ws.sum) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (T_cell γ : ℝ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (parDepthExp ws : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          1 ≤ T_cell →
          0 ≤ γ →
          γ < 1 →
          ∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ),
            IsProbDist μ →
            ∀ (D : Ω → ParMembershipStructure u bCell S M_ram)
              (M_init : Ω → Mem bCell S) (c_init : Ω → Fin (2 ^ M_ram)),
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                1 - γ ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
                  IsParIOGoodOnInserts (D ω) (M_init ω) (c_init ω) ws 0
                    (Nat.floor (T_cell * (N : ℝ))) ks), μ ω) →
              (1 - γ) * (min 1 η / (8 * (parDepthExp ws : ℝ)) * Real.logb 2 (N : ℝ) -
                Real.logb 2 T_cell) < shannonEntropy μ
```

**`thm9c_worst_case_deterministic_sharp`**\
`Solution/Parallel/Theorems.lean`

```
theorem thm9c_worst_case_deterministic_sharp
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (ws : List ℕ) (hws : 1 ≤ ws.sum) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (T_cell : ℝ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (parDepthExp ws : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          1 ≤ T_cell →
          ∀ (D : ParMembershipStructure u bCell S M_ram)
            (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              IsParIOGoodOnInserts D M_init c_init ws 0 (Nat.floor (T_cell * (N : ℝ))) ks) →
            (N : ℝ) ^ (min 1 η / (8 * (parDepthExp ws : ℝ))) < T_cell
```

**`thm9c_randomized_amortized_cleankill_tradeoff`**\
`Solution/Parallel/Theorems.lean`

```
theorem thm9c_randomized_amortized_cleankill_tradeoff
    (N u bCell S M_ram : ℕ) (δ T γ : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (hμ : IsProbDist μ)
    (hMram :
      let K : ℕ := Nat.floor ((2 : ℝ) ^ (shannonEntropy μ / (1 - γ)))
      ((M_ram + Nat.clog 2 K : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ))
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let K : ℕ := Nat.floor ((2 : ℝ) ^ (shannonEntropy μ / (1 - γ)))
      let W'_eff : ℕ := effWidth bCell ((K * C) * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W'_eff : ℝ)) 1)
    (D : Ω → ParMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S) (c_init : Ω → Fin (2 ^ M_ram))
    (hShape :
      (∀ (ω : Ω) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), ((D ω).tree c (.lookup x)).HasIOReadRounds 1) ∨
      (∀ (ω : Ω) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
        ((D ω).tree c (.lookup x)).HasIOReadRounds 2 ∧ ((D ω).tree c (.lookup x)).HasIORound1WidthAtMost 1))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      1 - γ ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
        CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω) δ seq T), μ ω) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let K : ℕ := Nat.floor ((2 : ℝ) ^ (shannonEntropy μ / (1 - γ)))
    let W'_eff : ℕ := effWidth bCell ((K * C) * N)
    let R'_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W'_eff : ℝ)) 1
    (1 / 128 : ℝ) * (Real.logb 2 R'_eff / Real.logb 2 (Real.logb 2 R'_eff)) - 1 < (K : ℝ) * T ∨
    decHeadroom N u δ / 8 <
      ((4 * K * Nat.ceil T + 1 : ℕ) : ℝ) * (max (Real.logb 2 (C : ℝ)) 1 + shannonEntropy μ / (1 - γ))
```

**`thm9d_unlimited_randomness_par_per_op_failure`**\
`Solution/Parallel/FailureProb.lean`

```
theorem thm9d_unlimited_randomness_par_per_op_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M u₀ u bCell S M_ram T β : ℕ) (ws : List ℕ) (γ : ℝ)
    (hM : 16 ≤ M)
    (hu₀ : 1 ≤ u₀)
    (hu₀_le : u₀ ≤ u)
    (_hS : 1 ≤ S)
    (hT : 1 ≤ T)
    (hγ : 0 ≤ γ)
    (hβ1 : 1000000 ≤ β)
    (hβW : effWidth bCell (max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) * M) ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * T ≤ β)
    (hMram : (M_ram : ℝ) ≤ (M : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβM : β ^ parDepthExp ws ≤ M)
    (hβU : (M : ℝ) * ((max 1 (Nat.ceil ((S : ℝ) / (M : ℝ))) : ℕ) : ℝ) ^ ws.sum *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u₀)
    (D : Ω → ParMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S)
    (c_init : Ω → Fin (2 ^ M_ram))
    (hFailLkp : ∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ M →
      μ {ω : Ω |
          let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
          let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
          lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
            ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths ws} ≤ ENNReal.ofReal γ)
    (hFailIns : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ M → ks ≠ [] →
      μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤ ENNReal.ofReal γ) :
    (1 / 3 : ℝ) * (2 : ℝ) ^ (-((u₀ * (M + 1) : ℕ) : ℝ)) ≤ γ
```

**`thm9d_two_probe_parallel_collapse`**\
`Solution/Parallel/FailureProb.lean`

```
theorem thm9d_two_probe_parallel_collapse
    (C₀ T : ℕ) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          bCell ≤ 2 * Nat.ceil (Real.logb 2 (N : ℝ)) →
          1 ≤ S →
          S ≤ C₀ * N →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → ParMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
                      ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths [2]} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (parDepthExp [2] + 2)) ≤ γ
```

**`thm9d_polylog_long_keys_par_collapse`**\
`Solution/Parallel/FailureProb.lean`

```
theorem thm9d_polylog_long_keys_par_collapse
    (c a η : ℝ) (hc : 1 ≤ c) (_ha : 0 ≤ a) (hη : 0 < η)
    (ws : List ℕ) (hws : 1 ≤ ws.sum) (T : ℕ) (hT : 1 ≤ T) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S : ℕ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ a →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℝ),
            0 ≤ γ →
            ∀ (D : Ω → ParMembershipStructure u bCell S 0)
              (M_init : Ω → Mem bCell S)
              (c_init : Ω → Fin (2 ^ 0)),
              (∀ (ks : List (Fin (2 ^ u))) (x : Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                μ {ω : Ω |
                    let res := execParIOSeqFrom (D ω) (M_init ω) (c_init ω) ∅ (ks.map Op.insert)
                    let lres := execParIOTree res.1 ((D ω).tree res.2.1 (.lookup x))
                    lres.2.2.1 ≠ decide (x ∈ ks.toFinset) ∨
                      ¬ ((D ω).tree res.2.1 (.lookup x)).HasIORoundWidths ws} ≤ ENNReal.ofReal γ) →
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N → ks ≠ [] →
                μ {ω : Ω | T < parLastInsertCellChanges (D ω) (M_init ω) (c_init ω) ks} ≤
                  ENNReal.ofReal γ) →
              (2 : ℝ) ^ (-(Real.logb 2 (N : ℝ)) ^ (max 1 a * (parDepthExp ws : ℝ) + 2)) ≤ γ
```


