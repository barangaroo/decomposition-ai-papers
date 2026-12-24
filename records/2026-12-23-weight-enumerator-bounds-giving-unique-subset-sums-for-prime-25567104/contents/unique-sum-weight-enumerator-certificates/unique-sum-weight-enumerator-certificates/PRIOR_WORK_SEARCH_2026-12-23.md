# Search for prior work, 23 December 2026

Channels: arXiv (API), OpenAlex (with Crossref and Semantic Scholar fallbacks), TheoremSearch (theorem statements), zbMATH Open, Zenodo (records API), GitHub (repositories, forks, pull requests, issues, code), and works citing three source papers.

Queries (each run on every channel):

1. unique sum Alon-Jaeger-Tarsi weight enumerator
2. Alon-Jaeger-Tarsi conjecture group ring MacWilliams identity
3. weight enumerator bound linear code dual distance Krawtchouk unique sum
4. MDS codes minimize weight enumerator undetected error binomial moments
5. independent sets strong powers odd cycles linear codes cosets scaling
6. zonotope coset packing strong product odd cycle
7. permanent rank transpose Alon-Jaeger-Tarsi

Source papers (citing works and later works of the first author): arXiv:2107.03956 (Nagy–Pach), doi:10.1109/18.623147 (Abdel-Ghaffar), doi:10.1006/jcta.1998.2904 (Yu).

411 hits in total. Failed channels: zbMATH Open for queries 3 and 4 (HTTP 502); OpenAlex and its fallbacks for query 5 (rate limit); later works of the first authors of the three source papers (rate limit). By hand, the arXiv API was searched for abstracts containing "strong product", "odd cycle" and "independence"; "unique sum" and "weight enumerator"; and "Alon-Jaeger-Tarsi".

## Relevant hits and verdicts

- J. Nagy, P. P. Pach, The Alon–Jaeger–Tarsi conjecture via group ring identities, arXiv:2107.03956v1, doi:10.4171/jems/1640. Read (source). Proposition 1 links the conjecture to the group-ring element P(M); Theorem A proves the conjecture for 61 < p ≠ 79. Cited; no statement of our theorems.
- J. Nagy, P. P. Pach, On a group ring identity related to the Alon-Jaeger-Tarsi conjecture, arXiv:2604.26320v1. Abstract read: formulates a conjecture about two group-ring identities that would imply the conjecture. Cited; not our statements.
- Y. Yu, The permanent rank of a matrix, doi:10.1006/jcta.1998.2904. Read in DIMACS TR 98-42: Theorem 2.3 and Proposition 2.4 (the conjecture for n < 2^(p-2)). This implies non-vanishing of P(M) for n < 2^(p-2), so the consequence of our bounds for n ≤ p+1 is not new; stated in the paper.
- Z. Zeng, H. Liu, K. Ratnavelu, Closing the permanent-rank boundary for the Alon–Jaeger–Tarsi conjecture, doi:10.20944/preprints202608.1194.v1. Correction (23 December 2026, after review): the abstract has now been read. It states that the conjecture holds over F_p for every n ≤ 2^(p-2), extending Yu's n < 2^(p-2) via Yu's recurrence and a rigidity theorem of Kisley and Shader. Cited in the paper as an unrefereed preprint; it changes the stated known range but none of the paper's claims (the paper claims no case of the conjecture).
- K. A. S. Abdel-Ghaffar, A lower bound on the undetected error probability and strictly optimal codes, doi:10.1109/18.623147, and A. Ashikhmin, A. Barg, Binomial moments of the distance distribution, doi:10.1109/18.748994. Abstracts read. Lower bounds on the probability of undetected error of the kind in Proposition 9; cited, no novelty claimed for Proposition 9.
- S. C. Polak, A. Schrijver, New lower bound on the Shannon capacity of C7 from circular graphs, doi:10.1016/j.ipl.2018.11.006 (arXiv:1808.07438v2). Abstract: an independent set of size 367 in the fifth strong power of C7. Cited as the comparison for Table 4.
- N. Itty, C. D. Rosin, C. Carstensen, D. Reichman, Improved lower bounds for the Shannon capacity of odd cycles, arXiv:2607.21517v2. Abstract read: larger independent sets in strong powers of C7, C11, C13, C15. Our independent sets are not claimed to improve any bound; not needed for the comparison.
- A. Vesel, J. Žerovnik, The independence number of the strong product of odd cycles, doi:10.1016/s0012-365x(97)00156-8. Not read; not cited.
- P. Delsarte and V. I. Levenshtein, Association schemes and coding theory, doi:10.1109/18.720545 (added 23 December 2026, after review). Abstract read: survey of the linear-programming method in association schemes. Cited for the method behind the dual certificates. Delsarte's 1973 paper in Information and Control (doi:10.1016/s0019-9958(73)80007-5) could not be read (publisher page not accessible; no abstract in OpenAlex or Semantic Scholar); not cited.
- Our own records, doi:10.5281/zenodo.24887229 (energy criterion and the distance bound for a minimal zero) and doi:10.5281/zenodo.24553239 (classification of [12,6,6]_5 codes). Cited.
- Zenodo and GitHub: no record or repository states a weight-enumerator bound for unique sums, or the first-moment identity over scalings for strong powers of odd cycles.

Verdict: no earlier statement of the binomial-majorant theorem, the dual certificates, the census, or the splitting lemma was found. The lower bound of Proposition 9 is of a known type. This is not a claim of priority.
