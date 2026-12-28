# Prior-Work Search of 26 December 2026 (Summary)

This file summarizes the dated ten-channel prior-work search carried out on 26 December 2026 before and during the investigation. Every plausible hit was screened by title and abstract, and every neighboring 2022--2026 paper was read in full where openly available (the hit-by-hit triage and the full machine-readable log are kept by the author and are not part of this archive). This file is a record of the search; it is not a claim of priority.

## Services Searched

1. **arXiv** (public API search across exact query phrases).
2. **OpenAlex** (keyword search, works citing three seed papers, and later works of the first authors of the three seed papers, with Semantic Scholar and Crossref fallbacks where rate-limited).
3. **TheoremSearch** (indexed theorem statements from arXiv preprints).
4. **zbMATH Open**.
5. **Zenodo** (records API and DataCite Zenodo index).
6. **DataCite repositories** (figshare, ResearchGate, Zenodo, and other DOI registrations).
7. **Palomar** (registry of Lean-backed mathematical claims).
8. **Hexagon** (`hexagonmath.org`, single-word search ranked by words matched).
9. **GitHub** (AI-math trackers, public repositories and forks, Lean repositories including README files, and code/Markdown search).
10. **Local corpus of 246 pinned public research repositories** (including `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`, `anthropics/crypto-notes` at `a9d52cd52f439085d5bcb306a8c318cd258878e9`, `anthropics/formal-math` at `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, and `ZIB-IOL/lemmata` at `9667ba70d01149d3e59acb6220e0ac04dd0e1eb8`).

All 55 sub-channel queries completed with **0 channel errors** and **0 prior-proof flags** (`500` total hits recorded in the machine-readable log).

## Queries and Seed Papers

Queries sent across the channels:
1. `"I/O complexity of softmax attention"`
2. `"algorithm-independent lower bound FlashAttention approximate attention"`
3. `"positively shifted matching PSD rank attention"`
4. `"adversarially robust streaming KV cache attention"`

Seed papers for citation and first-author later-works searches:
- B. Saha and C. Ye (ICML 2024, `arXiv:2402.07443v1`)
- P. A. Papp, A. Sobczyk, and A. Zouzias (NeurIPS 2026, `arXiv:2605.23751v2`)
- J. Y. Chen, Y. Feng, P. Indyk, M. Kapralov, E. Kochetkova, and B. Prokhorov (Jun 2026, `arXiv:2606.07205v1`)

## Hit Counts (26 December 2026)

| Service / Sub-Channel | Hits |
|---|---:|
| Later works of first authors of the three seed papers | 174 |
| Zenodo | 80 |
| OpenAlex / Crossref keyword search | 60 |
| Works citing the three seed papers (OpenAlex / Semantic Scholar) | 62 |
| Hexagon (`hexagonmath.org`) | 51 |
| TheoremSearch | 40 |
| DataCite repositories | 20 |
| zbMATH Open | 6 |
| Local corpus of pinned research repositories | 3 |
| Lean repositories (GitHub) | 3 |
| AI-math GitHub trackers | 1 |
| arXiv (exact phrases), Palomar, GitHub code/repos | 0 |
| **Total (55 sub-channel queries, 0 channel errors)** | **500** |

## Nearest Works Found and Delimitation

Every closely related 2022--2026 work identified in the sweep was read in full (arXiv LaTeX source or Zenodo PDF) and delimited explicitly:

- **Exact attention I/O:** T. Dao et al. (NeurIPS 2022, `arXiv:2205.14135v2`, Theorem 2 and Proposition 3) achieved $O(N^2 d^2/M)$ via FlashAttention and showed that no algorithm achieves $o(N^2d^2/M)$ for all $M \in [d, Nd]$. B. Saha and C. Ye (ICML 2024, `arXiv:2402.07443v1`, Theorems 3.1, 4.8, 4.17 and Section 5) proved lower bounds for fixed standard-MM DAGs and for algorithms over $\mathbb{F}_q$ with $q > N$ assuming explicit computation of all $N^2$ entries of $QK^\top$, leaving tight small-cache ($M \le d^2$) bounds open. X. Li et al. (`arXiv:2410.09397v2`) analyzed fixed standard-MM DAGs for backward passes. S. Mausberg (Oct 2026 v3, doi:10.5281/zenodo.23196152) removed the $QK^\top$-materialization assumption, proving $\mathrm{IO} \ge \frac{N(N-1)}{4M} - M$ for every $M$ for bounded programs over $+,-,\times,\div,\exp$ (Theorem 3.2 with Proposition 4.2), $\frac{1}{32}(Nd + N^2/M)$ for $M \ge d^2$ (Theorem 1.1), and $\frac{1}{16}(Nd + N^2 d^2/M)$ in the same range when, on a nonempty open execution path, every $\exp$ argument is a polynomial in the scores $q_i \cdot k_j$ (Theorem 5.5); Theorem 6.2 of that record (repository `paper/main.tex` L769--782) gives the I/O complexity of an auxiliary prefix vector obtained from a bilinear decomposition, not a bound for attention. None provides a small-cache ($M < d^2$) bound of order $d^{9/4}M^{-1/8}$ per block without $QK^\top$-materialization or an I/O lower bound for factorized 2-simplicial attention computed by real-analytic programs (`arXiv:2507.02754v1`).
- **Conic rank and positive features:** M. Nowicki (Aug 2026, doi:10.5281/zenodo.21876115) determined, for fixed $r \ge 1$ and $0 < \varepsilon < 1$ and up to constants depending on $r$ and $\varepsilon$, the worst case over logit matrices of interaction rank at most $r$ and projective interaction width at most $L$ of the nonnegative rank under entrywise relative error $\varepsilon$, namely $\Theta_{r,\varepsilon}(\min\{n_Q, n_K, (1+\sqrt L)^r\})$. Y. Sui, J. Zhang, and Y. Tang (`arXiv:2608.28150v2`) bounded the ordinary (signed) maximum-row-$\ell_1$ approximation rank $r_\varepsilon(A)$, $0 < \varepsilon < 1$, of a row-softmax matrix $A \in \mathbb{R}^{m \times N}$ with finite logits on a common positive support by $\min\{p, \dots\}$ with $p = \min(m, N)$, through a nonzero centred retained interaction $T$ of rank at most $r$ whose residual satisfies $\tau(T) < \varepsilon$ (their Theorem 1), and showed that the exponent $r/2$ is attained at fixed $r$ and $\varepsilon$ (their Proposition 2). V. Opazo (Aug 2026, `arXiv:2608.11427v2`) proved that one normalized nonnegative-kernel head needs feature dimension $2^{\Theta(m)}$ (signed features allowed) for a 3-token Min-IP task. None proves exponential PSD-rank barriers for attention, an exponential separation between approximate nonnegative rank and PSD rank on unmodified softmax attention at $B = O(1)$, or monotone-accumulator I/O lower bounds without materializing $P$.
- **Approximate and quantized attention:** J. Alman and Z. Song (NeurIPS 2023 `arXiv:2302.13214v2`, NeurIPS 2024 `arXiv:2402.04497v1`), S. Gupta et al. (ICLR 2026, `arXiv:2505.14840v1`), and B. Saha et al. (Mar 2026, `arXiv:2603.11332v1`) relied on SETH (whose failure would follow from the unrefereed October 2026 claims in `anthropics/formal-math@6bb031d7` and `openai/math@25d68c07` that ETH fails). X. Li (Nov 2026, `hexagon:2611.00132v1`) analyzed conditional bounds under LDOV; J. Quesnelle (Dec 2026, `hexagon:2612.01007v1`) proved a barrier for vector-by-vector gap embeddings of Disjointness. P. A. Papp, A. Sobczyk, and A. Zouzias (NeurIPS 2026, `arXiv:2605.23751v2`, Theorems 1.1--1.4 and Section 4) proved that the optimal I/O complexity of approximate attention is $\Theta(n d)$ when $M = \Omega(d r)$ (Theorem 1.1, algorithm-agnostic) and algorithm-specific $S$-partition lower bounds for the fixed Alman--Song DAG when $M = o(d r)$ (Theorems 1.2--1.4; Theorems 1.3--1.4 also assume $d \ge 5g$). The public repository `Llaminar/ml-research` (Track 93, file `docs/gqa_robust_atg_cuts.md` at commit 9beb34e28f20294208db0ed94f26cb166951da5a, Dec 12, 2026) bounded the rank of identity tables under Frobenius-only ($G=0$) error through a trace inequality. None gives the SETH-free, LDOV-free, fixed-DAG-free streaming-output I/O, circuit/DAM, multi-head rigidity, or two-error modular-wraparound rank bounds of Part III.
- **Streaming attention and KV-cache compression:** T. Haris and K. Onak (COLT 2025, `arXiv:2502.15955v1`), E. Kochetkova et al. (NeurIPS 2025, `arXiv:2502.07861v3`), E. Liberty, A. Andoni, and E. Kleiner (`arXiv:2605.05602v1`), J. Y. Chen et al. (`arXiv:2606.07205v1`, `arXiv:2610.35020v1`), O. I. Cohen (`arXiv:2609.06327v3`), J. He and D. Yu (`arXiv:2611.38381v2`, `arXiv:2612.10650v1`, `arXiv:2612.27765v1`), and A. Agrawal (Dec 11, 2026, doi:10.5281/zenodo.25107898) gave streaming and coreset bounds, mostly in the regime where $d$ is polylogarithmic in $n$. In particular, Agrawal (doi:10.5281/zenodo.25107898) gives a proof of randomized adaptive-input streaming bounds, addressing the question of Chen et al. (`arXiv:2606.07205v1`, Section 3); the record discloses that the proofs have not been independently verified. Accordingly, we excluded randomized adaptive upper bounds for polylogarithmic $d$ from our claims and focused Part IV on four other regimes: conditional constant-radius bit walls $\Omega(d^2\log(1/(d^4\varepsilon)))$, high key-dimension quadratic-precision bounds for pure KDE and $d_v=1$ attention, for-all and deterministic bounds at $n=1$, and the degrees of Taylor and Chebyshev--Bessel polynomial-moment sketches.

## Verdict

We found no earlier proof of the statements claimed as contributions among the 21 numbered statements of the paper (several of which assume unrefereed upstream claims, as stated in the paper) across the ten channels searched on 26 December 2026 (`500` hits, `0` channel errors, `0` prior-proof flags). All arXiv identifiers and DOIs cited above were checked with `cite_check.py` on 26 December 2026 (`0 NOT FOUND`, `0 UNCHECKED`). This is not a claim of priority.

## Addendum (27 December 2026): earlier results identified after the sweep

A later review identified classical or earlier results that the automated sweep did not surface; the paper now cites them and does not claim them:

- The order-two multivariate chain rule behind Lemma I.1: Licht, arXiv:2212.11893v3, Proposition 3.1; Neuenhofen, arXiv:1801.03614v2, equation (1d) and Theorem 2.2.
- Constant-temperature signed rank: Shannon's channel-coding theorem (doi:10.1002/j.1538-7305.1948.tb01338.x) gives the lower-bound exponent $1 - h_2(p)$ (signed rank at least $N^{1 - h_2(p) - o(1)}$), recorded in Theorem II.2, Part C(2), with the standard expurgation step.
- Constant-temperature nonnegative rank: Wyner's common information (doi:10.1109/TIT.1975.1055346) with the strong converse of Yu and Tan (doi:10.1109/TIT.2018.2806569, arXiv:1709.02168v3, Theorem 2) gives nonnegative-rank lower bounds with exponents larger than the exponent $\alpha_{\mathrm{hyp}}(\beta)$ of our nonnegative-rank lower bound at every inverse temperature $\beta > 0$ (Theorem II.2A(3), where the paper proves this comparison).
- Mausberg (doi:10.5281/zenodo.23196152) proves $N(N-1)/(4M) - M$ for every $M$ (Theorem 3.2 with Proposition 4.2), not only bounds for $M \ge d^2$.
