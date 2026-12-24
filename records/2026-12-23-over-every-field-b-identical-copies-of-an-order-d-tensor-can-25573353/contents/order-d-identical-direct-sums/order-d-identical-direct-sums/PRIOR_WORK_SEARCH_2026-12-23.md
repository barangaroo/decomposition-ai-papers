# Prior-work search log

Date: 23 December 2026. Result searched for: over every field and for every order d ≥ 3, tensors T with R(T^{⊕b}) ≤ b^{1/(d−1)+ε} R(T) (identical copies), the infimum 1/b over all orders, and the rank of the thin order-d star-contraction tensor over every field.

## Channels and queries

An automated search queried arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), TheoremSearch, zbMATH Open, Zenodo and GitHub repositories with these phrases:

- tensor rank of direct sum of identical copies
- weak Strassen direct sum conjecture identical tensors
- rank of T direct sum T less than twice the rank of T
- direct sum conjecture higher order tensors rank saving
- thin rectangular matrix multiplication rank over every field
- Kronecker product GHZ tensor rank multiplicativity

It also listed works citing, and later works by the first authors of, arXiv:1708.08578 (Chen–Friedland), arXiv:1712.08660 (Shitov), arXiv:2611.04502 (Jianze Li) and arXiv:2612.07975 (Lee). 450 hits in total.

By hand we also searched: the Zenodo records API (queries "direct sum" AND tensor AND rank; "identical copies" AND tensor; "Strassen" AND "direct sum"; newest first); all answers to MathOverflow question 444412 and MathOverflow questions matching "direct sum tensor rank" (Stack Exchange API); GitHub repository search for Strassen direct sum, WeakDirectSum and thin-matmul; web search for identical-copy direct sums of higher-order tensors and for the Hexagon preprint of Siyuan Li; and the arXiv abstract page of arXiv:2612.07975.

## Channels that failed

- The arXiv interface returned HTTP 429 (rate limit) for four of the six automated queries (the third to sixth phrases above) and for our hand queries to its API. We repeated these searches by web search restricted to arXiv content.
- The citing-works lookups went through the Crossref fallback, which matched unrelated records; we did not rely on them.
- The automated lookup found no author record for the later works of the first authors of arXiv:2611.04502 and arXiv:2612.07975.

## Relevant hits and verdicts

| Hit | Verdict |
|---|---|
| Chen–Friedland, arXiv:1708.08578v2 | States the restricted conjecture for identical copies (equations (5)–(6)); no saving shown. Cited as the source of the question. |
| Shitov, arXiv:1712.08660v1 | Two different summands, order 3, infinite fields. Does not treat identical copies. Cited. |
| Siyuan Li, Hexagon preprint 2612.04423v1 | Two different binary order-3 tensors. Does not treat identical copies. Cited. |
| MathOverflow 444412: answers of Shitov (518543, 9 Dec 2026) and Xie (519681, 14 Dec 2026); no later answers | Different summands (orders 4 and 3). Do not treat identical copies. Cited. |
| github.com/DrJinXIE/WeakDirectSum | Lean formalization of Xie's answer (different summands). Not prior work for this result. |
| Jianze Li, arXiv:2611.04502v1 | Bounds savings of two summands by rank excess, order 3. Not prior work for this result. Cited for Open Problem 8.1. |
| Lee, arXiv:2612.07975v2, and github.com/keewoolee/thin-matmul-lean | Thin matrix multiplication (order 3), rank Θ(N²) over every field for α < α₀. No direct sums and no higher orders. Not used by this result; cited for comparison. |
| Pullagurla, doi:10.5281/zenodo.25555845 (our earlier record) | Order 3 only; the square-root bound for identical copies is conditional on Lee's theorem; unconditional two-copy saving at prescribed rank. This note extends its method to every order and removes the hypothesis. Cited throughout. |
| Pullagurla, doi:10.5281/zenodo.25556156, 25555704, 25188925 (our earlier records) | Rank-one deletion, Waring savings of two cubic forms, additivity for small excess. Different questions. |
| All other hits | Unrelated (other meanings of direct sum, tensor decomposition software, quantum entanglement). |

## Added after the first referee report (24 December 2026)

The search above missed two papers that a referee pointed out. We read both at source (arXiv LaTeX sources; journal metadata from Crossref):

| Hit | Verdict |
|---|---|
| Christandl, Gesmundo, Michałek, Zuiddam, *Border rank non-additivity for higher order tensors*, arXiv:2007.05458v2; SIAM J. Matrix Anal. Appl. 42(2) (2021), 503–527 | Border-rank savings for two different summands at order 4 and higher, over ℂ. Construction 4 and Theorem 3.5: the order-4 star tensor of side n+1 plus a unit tensor of rank n³/4 (n even, Lemma 3.4) has border rank (n+1)³+1, from a grid sum minus the all-ones term, the template of our Proposition 5 (which at order 4 adds only a rank-2 unit tensor, so it is weaker there). Section 4.3: the dome tensor, which is our S_3(L;u). No identical copies. Cited. |
| Christandl, Zuiddam, *Tensor surgery and tensor rank*, arXiv:1606.04085v3; Comput. Complexity 28(1) (2019), 27–56 | Introduces the dome tensor. Lemma 4.2: ω(T(dome_{1,4})) = 12, i.e. S_3(L;L^{1/4}) has rank L^{3+o(1)} over ℂ, the case d = 4 of our exponent statement (8) over ℂ with a much larger exponent range. No identical copies. Cited. |
| Lee, arXiv:2612.07975v2, Sections 3–4 and Theorem 4.1 (read at source) | Reviews Schönhage's identity and Coppersmith's bound O(N² log² N) for thin matrix multiplication over fields with at least N elements. With this bound, applied over an extension field and followed by restriction of scalars over small finite fields, the case d = 3 of our Theorem 1 already follows over every field from our earlier record (polylogarithmic factors are absorbed into b^ε), and so does the polylogarithmic rank bound of our Theorem 2 at d = 3. Cited for these reviews. |

## Verdict

We found no earlier proof of Theorem 1 (or Theorems 3 and 4) for orders d ≥ 4, of the flag identity (Proposition 8), or of a rank bound for the thin star contraction with a polylogarithmic factor over every field for d ≥ 4. At d = 3 such a bound follows over every field from Coppersmith's bound and restriction of scalars, and with it Theorem 1 follows from our earlier record; there the proof given here is a self-contained alternative. At d = 4 the exponent statement (8) was known over ℂ (Christandl and Zuiddam). This is not a claim of priority.
