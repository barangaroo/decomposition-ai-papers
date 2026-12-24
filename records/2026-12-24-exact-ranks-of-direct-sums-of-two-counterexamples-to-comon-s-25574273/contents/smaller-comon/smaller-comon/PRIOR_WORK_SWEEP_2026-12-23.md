# Prior-work search log (version 2)

This log records the literature searches behind the prior-work statements of the paper. It lists the queries, the channels, the relevant hits with a plain verdict for each, and the channels that failed.

## Searches of 13 and 14 December 2026 (versions 1 and 2)

Channels on 13 December (version 1): arXiv, OpenAlex (including works citing arXiv:2609.28292 and arXiv:2610.01660 and later works of their authors), TheoremSearch, Zenodo, GitHub (repositories, forks, and pull requests and issues in both states of google-deepmind/formal-conjectures) and the general web. ResearchGate was not searched on 13 December. On 14 December, after version 1 was published, a MathOverflow answer by Y. Shitov (dated 9 December) led to his overview on ResearchGate, listed below.

Queries included: "Comon's conjecture", "smaller counterexample to Comon", "rank gap third order symmetric tensor", "Comon rank gap", "direct sums of Lovitz", "symmetric rank of direct sums", "Lovitz cubic", "two grids" with "Comon" and "tensor", 25 variables, symmetric adjoins and squares, and the minimum symmetric rank under adjoins.

Failed channel: the later-works lookup for the first authors of arXiv:2609.28292 and arXiv:2610.01660 was rate-limited (HTTP 429) on 13 December. Those author listings were then checked through the zbMATH Open and arXiv listings by hand.

Relevant hits and verdicts:

- Y. Shitov, arXiv:1705.08740v2. The adjoin method used here. Not the present result.
- B. Lovitz, arXiv:2609.28292v1, Theorem 1.1: a 27-variable rational example with ranks 55 and 56 over the rationals, reals and complexes. One summand of the present direct sums. Not the present result.
- J. Li, arXiv:2610.01660v1, Proposition 3.1 and Theorem 1.1: ordinary rank 55k for k copies of Lovitz's tensor and symmetric rank 56k for k = 2, 3 over the reals and complexes. Open Problem 7.1 asks about unbounded gaps in order three. Partial overlap with the case r = 0 of Theorem 1 over those fields. Not the full result.
- J. Li, arXiv:2610.14002 and arXiv:2610.24982 (upper bounds on the gap for real tensors). Different questions. Not the present result.
- J. Li, *Rank Additivity and Comon's Conjecture for Real Hankel Tensors*, arXiv:2611.13823v1 (10 November 2026), Theorem 2.4: a real Hankel tensor of order four in four variables with ordinary rank 10 and symmetric rank 11, and for k copies ranks 10k and 11k for every k, an exact gap of k. Verdict: a prior exact linear gap on copies, in order four over the reals. This hit appeared in the 13 December search, but its relevance was misjudged there (it was recorded as an upper-bound paper), and version 1 did not cite it. Corrected on 24 December after reading Theorem 2.4 at source; version 2 cites it. It does not give order-three ranks or the mixture formulas of Theorem 1.
- Y. Shitov, *Higher rank substitutions for tensor decompositions. II. Comon's conjecture*, ResearchGate preprint 2024, doi:10.13140/RG.2.2.17574.13125. As reported by Lovitz (arXiv:2609.28292v1, Section 1 and Table 1): order-three counterexamples of unspecified size over every infinite field of characteristic other than two and three. We could not read the preprint (automated access to ResearchGate is blocked). Verdict: prior order-three examples over those fields; Theorem 1 differs in giving exact ranks and in covering finite fields and characteristic three. Added on 24 December; version 2 cites it.
- J. Draisma, *Erratum: A counterexample to Comon's conjecture*, SIAM J. Appl. Algebra Geom. 8(1):225 (2024), doi:10.1137/23M1623781 (metadata checked on Crossref; the text was not accessible). Lovitz, Section 1, cites it for the error in the example of Shitov's 2017 paper. Version 2 cites it in place of the word "disputed".
- Y. Zhang, doi:10.5281/zenodo.24540510. Border ranks of Lovitz's cubic. A different question.
- A. R. Pullagurla, doi:10.5281/zenodo.24864802. Prescribed spans for one copy of Lovitz's tensor, and bounds for two. Extended by Theorem 1.
- Y. Shitov, *Illusions of stolen science. II. Mathematicians*, unreviewed overview, November 2026, doi:10.13140/RG.2.2.28780.94080, §5.9 (read, pp. 8–9). It reports a real nine-variable cubic tensor with ordinary rank at most 17 and Waring rank 18 over the reals and complexes, and for k copies a gap between the ceiling of k/2 and 3k. The construction is in the accompanying collection doi:10.13140/RG.2.2.23118.63048, which we could not read. Verdict: prior report of a smaller example and of a linear gap on copies. Version 1 of this record missed it, and version 2 credits it. It does not give the exact mixture formulas of Theorem 1, the minimum within the two-grid model of Theorem 2 or the prescribed-span formula.

## Search of 23 December 2026 (version 2 recheck)

Queries: "Comon's conjecture counterexample", "symmetric rank ordinary rank gap direct sum", "Comon rank gap", "symmetric tensor rank Waring rank direct sum additivity counterexample". Sources followed: works citing arXiv:2609.28292 and arXiv:2610.01660, and later works of their first authors.

Channels that answered: OpenAlex (with Crossref fallback), TheoremSearch, zbMATH Open (which lists arXiv mathematics preprints), Zenodo, GitHub repositories and forks, Lean repositories on GitHub, and a general web search.

Failed channel: the arXiv API returned HTTP 429 (rate limited) for all four queries and for hand queries made later the same day. arXiv preprints were covered through zbMATH Open's arXiv listings for "Comon" and "Comon rank gap", which showed no 2026 entries beyond those listed above, and through a web search for recent preprints on Comon's conjecture.

Relevant hits: none beyond those listed above. zbMATH Open lists Shitov's 2018 journal paper and Draisma's 2024 erratum, Lovitz arXiv:2609.28292, Li arXiv:2610.01660, arXiv:2610.14002, arXiv:2610.24982 and arXiv:2611.13823, Zheng–Huang–Song (2020, Comon's conjecture over arbitrary fields), Wang–Seigal (2023, lower bounds on real rank and symmetric rank) and Mańdziuk–Ventura (2026, minimal border rank Comon's conjecture). None of these determines the ranks in Theorem 1 or the minimum of Theorem 2. Zenodo and GitHub returned no related records. In google-deepmind/formal-conjectures no issue or pull request mentions Comon, and the one that mentions Lovitz concerns stabilizer rank, which is unrelated.

Verdict: no work located before or after version 1 claims or implies Theorem 1, Theorem 2 or Theorem 11. Shitov's §5.9 report remains the relevant earlier claim and is credited in the paper. This is a search report, not a claim of priority. It does not cover private work, unindexed repositories or every possible terminology.
