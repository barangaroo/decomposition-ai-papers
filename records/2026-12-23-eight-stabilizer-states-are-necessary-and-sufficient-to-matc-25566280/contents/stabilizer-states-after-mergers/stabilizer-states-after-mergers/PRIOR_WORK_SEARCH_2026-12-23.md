# Literature search, 23 December 2026

**Question.** For the sixteen labelled parties and the subgroup code $C_*$ of Zibo Diao, *Gaussian Cuts for Finite Group Codes and a Sixteen-Party Separation* (Hexagon 2612.01834v1, §5), what is the smallest family of pure complex Pauli stabilizer states, fixed in advance and with arbitrary finite local dimensions, such that for every strict coarsening one member matches every flattening rank across cuts that are unions of blocks?

**Verdict.** We found no earlier lower bound over arbitrary stabilizer states for this question. The strongest result found is Diao's: eight binary codes suffice (Theorem C and §6), and eight is the minimum within his family of eighteen candidate codes; the last paragraph of his §6 states that the optimal number among arbitrary stabilizer realizations remains open. This is not a claim of priority.

## Sources read

* Zibo Diao (listed as ZiBo Diao), Hexagon 2612.01834v1, 14 December 2026, CC BY 4.0. Read Theorems A–C, §§4–6, Lemmas 4.1–4.3 and 5.1, Table 1 and the closing paragraph on printed page 10. The record lists one version, describes the text as primarily AI-generated, and states that no part has been checked by a human.
* Diao's supplementary proofs, repository diaozb/tcs-theory-forge, revision d6b81c6 (13 December 2026), §§17.1, 23.1 and 25.3. The repository's two later commits (18 December 2026) add an unrelated four-party paper and, by their description, correct the spelling of the author's name; the supplementary text `proof.md` is unchanged since d6b81c6.
* Shahram Khazaei, *Separating Abelian and Homomorphic Entropy Cones*, arXiv:2608.09543v1. Read Theorem 3 and equation (11) on page 3 (the Pálfy–Szabó containment in order-dual form). It concerns classical group entropy; it does not address stabilizer families after mergers.
* Jiankun Su, *Beyond Bipartite Cuts: The Geometry of Multipartite Entanglement Costs*, Hexagon 2612.05474v1, 21 December 2026. The only later work found that cites Diao's paper. It constructs code states that become locally unitarily equivalent after any merger and computes their preparation costs. It does not address the minimum number of stabilizer states for $C_*$.
* Xidan Song and Ruifeng Cao, arXiv:2610.18905v2: dimension restrictions and stabilizer entropy cones; a different question.

## Channels and queries

Queries (each sent to every channel below): "Gaussian Cuts for Finite Group Codes and a Sixteen-Party Separation"; "stabilizer states matching flattening ranks after merging parties"; "minimum number of stabilizer states covering coarsenings of a multipartite tensor"; "stabilizer entropy cone sixteen parties balanced inequality"; "Diao stabilizer coarsenings"; "group code cut rank stabilizer simulation lower bound"; "separating system stabilizer states pair mergers". Key papers for citation searches: arXiv:2608.09543 and arXiv:2610.18905.

| Channel | Result |
|---|---|
| arXiv (API) | no relevant hit; later works of Khazaei, Song and Cao listed by author and read by title, none on this question |
| OpenAlex (with Semantic Scholar and Crossref fallbacks) | 5 of 7 queries answered, no relevant hit; 2 queries and the two later-author lists failed with HTTP 429 (rate limit) and were replaced by the arXiv author queries above |
| OpenAlex citers of arXiv:2608.09543 and arXiv:2610.18905 | 1 and 25 citing works; none on this question |
| TheoremSearch (theorem statements) | no relevant statement |
| zbMATH Open | no relevant hit; one query failed with HTTP 502 |
| Zenodo (records and DataCite) | no relevant record |
| GitHub (repositories, forks, code, issues and pull requests, including google-deepmind/formal-conjectures) | Diao's repository found; two other repositories returned by the title query contain no reference to Diao's paper or to coarsenings |
| Hexagon (site search by identifier and by "stabilizer", "stabilizer states", "Diao", "coarsenings", "Gaussian cut", "flattening") | Diao's three papers; Su's paper (above); Hexagon 2612.02354v1 and 2612.05863v1 read for the terms Diao, coarsening, sixteen and merger, with no match |

Search date: 23 December 2026. An earlier search on 16 December 2026 (arXiv, OpenAlex, Zenodo via DataCite, GitHub code, forks, issues and pull requests, the web and Hexagon, including the Chinese terms of the supplement) found the same baseline.
