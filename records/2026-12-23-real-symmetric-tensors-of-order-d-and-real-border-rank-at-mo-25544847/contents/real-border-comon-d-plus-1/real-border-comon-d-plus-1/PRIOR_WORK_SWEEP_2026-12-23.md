# Prior-work search log for "Real symmetric tensors of order d and real border rank at most d+1 have equal ordinary and symmetric border rank"

Dates: 2026-12-13, 2026-12-14 (first searches) and 2026-12-23 (repeated after review).

Statement searched for: for every $d \ge 3$, $n \ge 1$ and real symmetric $T \in \operatorname{Sym}^d(\mathbb{R}^n)$, $\underline{R}_{\mathbb{R}}(T) \le d + 1 \implies \underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T)$; in particular the concise ternary case $n = 3$, $\underline{R}_{\mathbb{R}}(T) = d + 1$, which the companion preprint doi:10.5281/zenodo.25544780 leaves open.

## Channels and queries (2026-12-23)

Queries (each sent to arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub): "real border rank symmetric border rank"; "border Comon conjecture real"; "real symmetric tensor border rank equals symmetric border rank"; "Comon's conjecture border rank ternary forms real"; "real Waring border rank ternary quartic"; "symmetric border rank order plus one". Works citing, and later works of the first author of: Seigal arXiv:1801.05377, Mańdziuk–Ventura arXiv:2411.05721, Friedland arXiv:1505.00860, Banchi arXiv:1409.8447.

Channels that returned results: arXiv (all six queries), OpenAlex (five of six queries), TheoremSearch (all six), Zenodo (all six), GitHub (all six), OpenAlex works citing Seigal and Banchi, later works of Seigal.

Channels that failed on 2026-12-23 and how they were covered:

- zbMATH Open timed out or returned a proxy error for every query. The zbMATH REST API also failed when queried directly. Not covered on this date; the 2026-12-14 search did not use zbMATH either.
- OpenAlex (rate limit) for "Comon's conjecture border rank ternary forms real", for works citing Mańdziuk–Ventura and Friedland, and for later works of Mańdziuk, Friedland and Banchi. Semantic Scholar and OpenCitations were also rate limited or unavailable. Covered in part by direct arXiv API searches (below) and two web searches.

Manual searches on 2026-12-23: arXiv API `abs:"border rank" AND abs:Comon` (2 hits: Mańdziuk–Ventura 2411.05721; Hankel tensor decompositions 1706.03631), `abs:"symmetric border rank" AND abs:real` (1 hit: Seigal 1801.05377), `abs:"real border rank"` (1 hit: 2610.17565, real Waring rank and real border rank of biharmonic binary forms); web searches for "real border rank" with "symmetric border rank", ternary forms and Comon, and for the threshold $d + 1$.

## Relevant hits read

- Seigal, arXiv:1801.05377v1 (J. Symbolic Comput. 101 (2020) 304–317, doi:10.1016/j.jsc.2019.10.001), Proposition 4.6 (read in the TeX source): real border rank and real symmetric border rank coincide for all cubic surfaces of sub-generic real symmetric border rank. This contains the case $d = 3$, $n = 3$ of the statement above (and $d = 3$, $n = 4$ when the real symmetric border rank is at most four). Her proof treats real border ranks two and three and real symmetric border rank four. Its proof of the border-rank-three case reads Banchi's Tables 1 and 2 (arXiv:1409.8447v2); row 10 of Table 1 (the imaginary Fermat cubic $x^3 + y^3 + z^3 + 6xyz$) lists real border rank 3, whereas the real border rank is 4 (Remark 1 and Lemma 9 of the paper). The paper discusses this in Section 1.
- Seigal, arXiv:1801.05377v1, Theorem 1.5 and Corollary 1.6: complex border rank results for cubics; complex, not real.
- Friedland, arXiv:1505.00860v4, Theorem 8.3 (border rank two, over $\mathbb{R}$ and $\mathbb{C}$) and Conjecture 8.2; Buczyński–Landsberg arXiv:1111.7005, Corollary 1.10 as returned by TheoremSearch (Comon's conjecture for complex rank on the third secant variety; statement only, paper not read). Neither treats real border rank $d + 1$ in three variables.
- Mańdziuk–Ventura, arXiv:2411.05721v2: complex minimal border rank; cited in the paper.
- Wang–Seigal arXiv:2202.11740v2 (Theorem 1.9), Lovitz arXiv:2609.28292v1 (Theorem 1.1), J. Li arXiv:2611.13823v1 (Theorem 2.4): counterexamples to Comon's conjecture for rank (real and complex); about rank, not border rank. Cited in the paper.
- Ranestad–Seigal–Wang, arXiv:2409.01356 (real generalized trisecant lemma), and arXiv:2610.17565 (real border rank of biharmonic binary forms): not about the comparison of ordinary and symmetric border rank.
- Ballico (several 2011–2018 papers on symmetric rank, border rank and typical real rank) and Flavi (border rank of powers of ternary quadrics): titles and abstracts read; none compares real ordinary and real symmetric border rank in three variables.
- Zenodo: the author's own records doi:10.5281/zenodo.25287230 (a cubic in 90 variables with border ranks 91 and 92 over $\mathbb{C}$ and $\mathbb{R}$, computer-assisted, not peer reviewed) and doi:10.5281/zenodo.24864382 (complex cubics of border rank $n + 1$), both cited in the paper; the companion preprint doi:10.5281/zenodo.25544780. No other Zenodo record on the comparison.
- GitHub: no repository, pull request or issue proving the statement.

## Earlier searches (2026-12-13 and 2026-12-14)

arXiv API and e-print sources of the cited works; Zenodo; GitHub; the web; three registries of machine-checked or AI-produced mathematics (0 overlapping hits). OpenAlex reached its daily limit after individual record lookups. Seigal arXiv:1801.05377 was not found on these dates; it was found by the first independent review and confirmed by the 2026-12-23 search.

## Verdict

For $d = 3$ the ternary case is contained in Seigal's Proposition 4.6 (with the caveat on Banchi's row 10 above). For $d \ge 4$ we found no earlier proof of the ternary case $n = 3$, $\underline{R}_{\mathbb{R}}(T) = d + 1$, and no earlier proof of the full statement. zbMATH Open and the citers of Mańdziuk–Ventura and Friedland could not be searched on 2026-12-23. This is not a claim of priority.
