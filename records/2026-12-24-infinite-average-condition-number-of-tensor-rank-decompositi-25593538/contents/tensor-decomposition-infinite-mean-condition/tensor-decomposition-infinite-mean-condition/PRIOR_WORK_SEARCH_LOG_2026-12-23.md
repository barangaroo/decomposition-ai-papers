# Literature search log

Date: 23 December 2026. Object searched: the average (expected) condition number of the tensor rank decomposition (canonical polyadic decomposition) for random tensors; Gaussian identifiable tensors; the conjecture of Beltrán, Breiding and Vannieuwenhoven that this average is infinite in every generically identifiable format; joins of the tangential variety of a Segre variety with copies of the Segre variety.

## Queries

1. average condition number tensor rank decomposition
2. expected condition number canonical polyadic decomposition infinite
3. condition number tensor rank decomposition random tensor
4. Beltran Breiding Vannieuwenhoven conjecture average condition number
5. condition number CPD binary tensors

Key papers whose citing works and later works were requested: doi:10.1007/s10208-022-09551-1 and arXiv:1903.05527 (Beltrán, Breiding, Vannieuwenhoven).

## Channels

| Channel | Outcome |
|---|---|
| arXiv API, queries 1–5 | query 1 answered with no relevant hit; queries 2–5 failed (timeouts and HTTP 429) |
| OpenAlex with Crossref and Semantic Scholar fallback, queries 1–5 | queries 1, 2, 3, 5 answered; query 4 failed (HTTP 429). Relevant hits: Beltrán, Breiding, Vannieuwenhoven (doi:10.1007/s10208-022-09551-1); Breiding, Vannieuwenhoven, On the average condition number of tensor rank decompositions (doi:10.1093/imanum/drz026); Vannieuwenhoven, Condition numbers for the tensor rank decomposition (doi:10.1016/j.laa.2017.08.014) |
| Works citing doi:10.1007/s10208-022-09551-1 | the automatic query was rate limited; a separate OpenAlex lookup listed eight citing works, including Ballico, Bernardi and Santarsiero (Terracini locus for three points on a Segre variety), Oneto and Vannieuwenhoven (Hadamard–Hitchcock decompositions), Domanov and De Lathauwer (From computation to comparison of tensor decompositions), Klingler, Netzer and De las Cuevas (border ranks of positive and invariant decompositions) and Taveira Blomenhofer (Gaussian mixture separation). None proves an infinite average condition number in new formats |
| Later works of the first author | lookup failed (no author record returned) |
| TheoremSearch, queries 1–5 | answered; statements found are from arXiv:1903.05527v2 (the higher-rank theorem, its asymptotic corollary and Lemma 4.2), arXiv:1801.01673v3 (Corollary 1.1, Theorem 1.4) and arXiv:1604.00052v1; no statement covering the new formats |
| zbMATH Open | queries 2 and 3 answered (the journal versions of the two average-condition-number papers); queries 1, 4, 5 failed (HTTP 502) |
| Zenodo, queries 1–5 | answered; records on tensor decompositions found, none on the average condition number |
| GitHub repositories, forks and Lean repositories, queries 1–5 | answered; no repository with a statement about the average condition number of tensor decompositions |
| Web search (two queries) | results were arXiv:1903.05527, arXiv:1801.01673, arXiv:1604.00052, arXiv:1611.08117, arXiv:2106.13034 and talk slides; nothing from 2024–2026 on this question |
| Open problem collection, problem TR-05 (github.com/ajt60gaibb/OpenProblemsInNLA) | read; status "Partially resolved", last checked 2026-09-10, no later general proof listed |
| Papers read for the dimension statement | Ballico, arXiv:1708.01029v1 (Theorem 1.3: dimension of the join of the tangential variety with copies of a Segre variety with at least four factors under a partition inequality); Dewaele, Breiding, Vannieuwenhoven, arXiv:2106.13034v1 (invariance under Tucker compression; no statement about the average) |

## Verdict

The average condition number is proved infinite at rank two and, at higher ranks, under an additional identifiability hypothesis on a smaller format (arXiv:1903.05527v2, Theorems 1.5 and 1.6). For tensors whose rank-one terms have independent Gaussian factor vectors, a different model, the expected condition number of $n_1\times n_2\times2$ tensors is infinite (arXiv:1801.01673v2, Corollary 1.1). Ballico's Theorem 1.3 gives the dimension statement used in our criterion in some formats with at least four factors; we do not use it. No earlier statement was found of the criterion (Theorem 1) or of the three families (Theorems 2, 3, 4). Several channels failed on this date as listed. A search that finds nothing does not show that a result is new; this is not a claim of priority.
