# Prior-work search log

Date: 23 December 2026 (two automated runs and hand searches), with additions of 24 December 2026. Results searched for: explicit correlation bounds between polynomials of any degree over F_p or F_{p^s} (p odd) and the phases e^{iθ·x} or coprime MOD_r on {0,1}^n; the exact value cos^n(π/m) at prime-power moduli; the near-grid/away-grid dichotomy; the corollary for AC0[p^s] circuits.

## Channels and queries

An automated search queried arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), TheoremSearch, zbMATH Open, Zenodo and GitHub repositories with these phrases:

- correlation degree d polynomials finite field modular counting
- polynomials mod p correlation MOD q exponential
- AC0[p] exponential correlation bound MOD_q
- Wilson inclusion matrix rank polynomial correlation
- correlation of low-degree polynomials with modular counting
- symmetric polynomials nearly optimal for modular counting
- polynomials over F_p correlation with MOD_m exponentially small degree
- AC0[p] circuits exponentially small correlation with MOD_q
- exponential sum polynomial mod p Hamming weight character Boolean cube

It also listed works citing, and later works by the first authors of, arXiv:2612.35411 (Hosseini–Viola) and arXiv:2609.28839 (Chattopadhyay, Hatami, Lee, Lovett, Tal, Viola). 271 hits in the first run and 347 in the second.

By hand we also searched: the Zenodo records API (queries "modular counting" AND polynomials; correlation AND "MOD_m"; Hosseini AND Viola AND correlation; newest first); GitHub repository search; web search for correlation bounds of polynomials over odd-prime fields with modular counting and for December 2026 preprints on the same question; and the full text of arXiv:2612.35411v1. The compiled PDF of arXiv:2612.35411v1 treats only F_2. Its arXiv source file main.tex, however, contains sections that are commented out of the PDF (re-read on 24 December 2026 from the e-print): "A direct proof of the general support bound" (a support lemma over any field, with a remark covering more general, including weighted, leading forms) and "Parity against polynomials over odd prime fields" (for odd p and M = pq, q the least power of p above d: |E e_M(kD)| ≤ cos^n(π/M) for D = |x| + qP(x) mod M, the Parity bound (cos(π/M)/cos(π/(2M)))^n, and a matching exp(−Θ_p(n/d²)) lower bound). An earlier version of this log said wrongly that the paper has no odd-prime material; we had read only the compiled PDF.

## Channels that failed

- Second run: the arXiv interface returned HTTP 429 (rate limit) for three queries (the seventh to ninth phrases above), and OpenAlex with its fallbacks returned HTTP 429 for the fifth phrase. The first run had no channel errors. We repeated the rate-limited searches by web search.
- The citing-works lookups for arXiv:2612.35411 and arXiv:2609.28839 went through the Crossref fallback, which matched unrelated records; the author lookups found no author record. We did not rely on these lists.

## Additional searches, 24 December 2026

- arXiv abstract page of 2612.35411: only version 1 (21 Dec 2026); its abstract mentions only F_2.
- Source files (e-print) of arXiv:2612.35411v1 and arXiv:2609.28839v2, read in full including commented-out text.
- Web search for talks or later versions of the Hosseini–Viola work on odd primes: none found.
- Zenodo records API and GitHub: no record or repository with the odd-prime bound.

## Relevant hits and verdicts

| Hit | Verdict |
|---|---|
| Hosseini–Viola, arXiv:2612.35411v1 (21 Dec 2026), compiled PDF | Cosine bound for polynomials over F_2 and uniform phases. Cited. |
| Hosseini–Viola, arXiv:2612.35411v1, source file main.tex, commented-out sections (not in the PDF) | Contain, for odd p, the uniform-weight case of this paper's Theorem 1, the Parity case of its Theorem 2 with a matching Θ_p(n/d²) lower bound, and a support lemma over any field; it also remarks that a MAJ∘MOD_p∘AND_d circuit computing Parity needs top fan-in exp(Ω_p(n/d²)). Partial prior work; credited in the abstract, Section 1, Table 1 and after Theorems 1 and 2. Not covered there: non-uniform phases, the full envelope, the near-grid lower bound for odd p, MOD_r with r ≥ 3, extension fields, the AC0[p^s] corollary. |
| Chattopadhyay, Hatami, Lee, Lovett, Tal, Viola, arXiv:2609.28839v2 | Exponential bounds for XOR of Majority over every field and for Parity over F_p (odd p). Does not cover MOD_r with r ≥ 3 or general phases. Cited and compared in Table 1. |
| Bourgain (2005); Green, Roy, Straubing (2005); Chattopadhyay (2007) | Exponentially small correlation for degree below c log n. Cited as the classical small-degree bounds. |
| Viola–Wigderson, Norms, XOR lemmas, and lower bounds for polynomials and protocols (2008) | Polynomials over F_2 against MOD_m (m odd), degree below c log n. Not prior work for this result. |
| Cai, Green, Thierauf, On the correlation of symmetric functions (1996); Barrington–Straubing (1994); Hansen, On modular counting with polynomials (CCC 2006) | Symmetric functions or representations of modular counting by polynomials. Different questions. |
| Green (2004); Green, Kreymer, Viola (2017); Ivanov, Pavlovic, Viola (2023) | Exact quadratic results over F_3 and F_2. Cited. |
| Zenodo: Correia, doi:10.5281/zenodo.25021478 (complex mod-five correlation at degree n−1); Yates, doi:10.5281/zenodo.25549749 (sums of squares and a Bernoulli sum modulo L) | Different questions. |
| All other hits | Unrelated (other meanings of correlation, counting polynomials over finite fields, physics). |

Apart from the commented-out sections of the Hosseini–Viola source, we found no earlier proof of the statements listed in the paper's prior-work paragraph. This is not a claim of priority.
