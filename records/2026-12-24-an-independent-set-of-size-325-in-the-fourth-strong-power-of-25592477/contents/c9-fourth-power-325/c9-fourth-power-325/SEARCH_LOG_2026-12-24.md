# Search for earlier work, 24 December 2026

Question searched: is an independent set of size 325 or more in the fourth strong power of the 9-cycle, C₉^⊠4, already known (equivalently, a zero-error code of length 4 with at least 325 words for the 9-cycle channel, or a packing of at least 325 cubes of side two in the 9×9×9×9 torus)? Also: any lower bound on α(C₉^⊠4) above 324 stated anywhere.

## Queries (automated sweep)

1. independence number strong product nine-cycle fourth power
2. alpha(C_9^4)
3. Shannon capacity C9 lower bound
4. independent sets in strong powers of odd cycles
5. zero-error code 9-cycle channel four uses
6. Shannon capacity odd cycles new lower bounds

Works citing these papers, and later works of their first authors, were listed: arXiv:1504.01472 (Mathew and Östergård), arXiv:2404.16763 (de Boer, Buys and Zuiddam), arXiv:2508.07932 (Zhai et al.).

## Channels

| Channel | Result |
|---|---|
| arXiv API, queries 1–6 | query 1 ran (no hits); queries 2–6 failed (rate limit, HTTP 429); repeated through the arXiv search interface (below) |
| OpenAlex (Semantic Scholar and Crossref fallbacks), queries and citing works | 503 rows over all channels, almost all unrelated; query 2 failed (rate limit on all three services); the author lookups found no author record; relevant rows below |
| TheoremSearch (theorem statements) | no statement about C₉^⊠4; nearest hits concern circular graphs (Polak's thesis, arXiv:2005.02945) and complements of odd cycles |
| zbMATH Open | Mathew–Östergård (2017); Badalyan–Markosyan (2013) and Jurkiewicz–Kubale–Ocetkiewicz (2015) on cycle-powers; nothing on C₉^⊠4 |
| Zenodo, by relevance and by date, 10 queries each | odd-cycle records found: an upper bound for C₇^⊠4 (doi:10.5281/zenodo.23160075) and the author's earlier upper-bound records for C₉ powers (doi:10.5281/zenodo.25557883, 10.5281/zenodo.25557889); no lower bound for C₉^⊠4 |
| GitHub repositories (100 most relevant for "shannon capacity", sorted by date) | odd-cycle repositories concern C₇, C₁₁, C₁₃, C₁₅, C₁₉, C₂₅–C₃₁ and n ≡ 1 mod 4 with n ≥ 17; the one with a C₉ section states only α(C₉^⊠3) ≥ 81 |
| GitHub code search (14 queries for C₉ fourth power sets; three further queries refused by rate limits) | no hits on the question |
| GitHub issues and pull requests, including google-deepmind/formal-conjectures | formal-conjectures has issues and pull requests on the Shannon capacity of C₇ only; nothing on C₉ |
| Hexagon catalogue (hexagonmath.org), 7 queries | eight recent works on Shannon capacity; their full sources contain no statement on C₉ |
| OEIS (sequence and word searches) | no sequence 4, 18, 81, 324 or 1, 25, 108, 324; A003012 covers dimension 3 only |
| T. Tao's optimization-constants repository | page 9a is the capacity of C₇; no page or pull request for C₉ |
| Web search | Itty et al. (arXiv:2607.21517) and related C₇–C₁₅ work; nothing on C₉^⊠4 |

Repeated arXiv searches through the search interface, sorted by date: "Shannon capacity odd cycle" (6 results, newest arXiv:2608.30273), "strong product odd cycles" (8), "strong power cycle independent" (28), "Shannon capacity cycle" (20, newest arXiv:2612.33533 on C₇), "zero-error capacity cycle" (16). None states an independent set of C₉^⊠4 above 324.

## Sources read and verdicts

- Baumert, McEliece, Rodemich, Rumsey, Stanley, Taylor (1971), scan read: p. 97 (packing formulation), Fig. 1(e) (324 for p = 9, n = 4), Corollary 3 (product bound), Lemma 2 (upper bound). The source of 324.
- Codenotti, Gerace, Resta, Ars Combin. 66 (2003), 243–257, scan read in full: Section 4.1 describes a local search with simulated annealing and tabu rules; Table 1 lists 324 for C₉^⊠4 with no improvement mark, while many other entries were improved. Does not contain 325.
- Mathew and Östergård, arXiv:1504.01472v1 (Des. Codes Cryptogr. 84, 2017): Table 1 gives 324–361 for C₉^⊠4; Section 2 prescribes nontrivial (cyclic) automorphism groups; Theorem 2.3 gives the automorphism group of C_p^⊠d. Does not contain 325.
- Romera-Paredes et al. (Nature 625, 2024), repository notebook cyclic_graphs.ipynb: the C₉ program builds the best known sets for n = 3, …, 7, matching Mathew and Östergård. Does not contain 325.
- Zhai et al., arXiv:2508.07932v1, Section 3.2: sizes 81, 324, 1,458, 6,561, 26,244 for n = 3, …, 7, "matching the best known results". Does not contain 325.
- Itty, Rosin, Carstensen, Reichman, arXiv:2607.21517v2: Table 5 (individual powers) has entries for C₁₁^⊠4, C₁₃^⊠4, C₇^⊠6, C₁₅^⊠3 only; their repository has no C₉ file.
- Bohman, Holzman, Natarajan, Electron. J. Combin. 20(3) (2013), P10, p. 4: unpublished upper bound α(C₉^⊠4) ≤ 350 and the conjecture Θ(C₉) = 81^{1/3}. No lower bound above 324.
- Vesel (Comput. Math. Appl. 1998) and Vesel–Žerovnik (Discrete Math. 182, 1998), from their reviews: products of three cycles (C₅⊠C₇⊠C_{2k+1}, C₅⊠C₉⊠C_{2k+1}); no fourfold power.
- Polak, PhD thesis (arXiv:2005.02945), full text searched: circular graphs and C₇; no value for C₉^⊠4.
- Buys, Polak, Zuiddam (arXiv:2607.29681), Gao (arXiv:2607.27869), Tandon (arXiv:2608.30273), Zuiddam et al. (arXiv:2506.14654, abstract): other cycles or asymptotic results; no C₉ value.
- Not consulted: V. Natarajan's PhD thesis (Carnegie Mellon University), cited by Bohman, Holzman and Natarajan; no copy was found online.

No independent set of C₉^⊠4 with more than 324 words was found. Absence of a match is provisional.
