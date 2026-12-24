# Search for earlier work, 23 December 2026

This log records the search for earlier upper bounds on the independence numbers of strong powers of odd cycles that bears on the paper "Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle". It summarises an automated sweep (803 hits in total) and the hand searches that followed. An earlier search for the journal version was made on 4 and 5 December 2026 (arXiv, OpenAlex with citing works, Zenodo, web) with the same outcome.

## Queries

Phrases searched in every channel:

- independence number strong power nine-cycle upper bound
- Shannon capacity C9 upper bound alpha(C_9^4)
- independent sets strong powers odd cycles upper bound
- zero-error code nine-cycle fifth power
- strong product odd cycle 2^d+1 independence number
- Shannon capacity odd cycles
- Lovasz theta strong power cycle linear programming bound slices

Works citing, and later works of the first author of, these sources: Bohman–Holzman–Natarajan 2009 (doi:10.37236/264), Bohman–Holzman–Natarajan 2013 (doi:10.37236/2598), Mathew–Östergård 2017 (doi:10.1007/s10623-016-0194-7), Itty–Rosin–Carstensen–Reichman (arXiv:2607.21517).

## Channels

arXiv; OpenAlex (with Semantic Scholar and Crossref used when OpenAlex was rate-limited); TheoremSearch; zbMATH Open; Zenodo (records and DataCite); GitHub (repositories, code, issues and pull requests).

Failed channels: zbMATH Open failed on all six of its queries (timeouts and proxy errors), and zbmath.org also refused a direct request; the automatic list of later works of T. Bohman failed (rate limit). By hand: Crossref list of Bohman's works since 2013 (none on powers of odd cycles after the 2013 paper); web searches for upper bounds on α(C₉^⊠4) and for odd-cycle upper bounds posted in December 2026.

## Relevant hits and verdicts

- Bohman, Holzman, Natarajan (2009, 2013): classification of maximum independent sets of C_{k2^d+1}^⊠d; bounds for cubes C_{8n+5}^⊠3; an unpublished bound α(C₉^⊠4) ≤ 350 is announced (2009, p. 2; 2013, p. 4). Used and cited; the 350 is stronger than the paper's 352.
- The longer version of the 2013 paper (on Bohman's home page) and Natarajan's PhD thesis (Carnegie Mellon; cited in the 2013 paper, p. 3, for a proof that α(C_{8n+5}^⊠3) takes the value conjectured by Baumert et al. when 2n + 1 is prime): could not be obtained (the home page did not respond; no online copy of the thesis was found). They may contain the proof of 350.
- Bohman, "Packing cubes in a torus", Oberwolfach Report 1/2008, pp. 13–15, doi:10.4171/OWR/2008/01 — bounds for cubes C_{8n+5}^⊠3 and a classification of the independent sets of C_{4m+1}^⊠2 one word below the maximum (this covers C₉^⊠2); nothing about C₉^⊠4 or the bound 350.
- Mathew–Östergård (2017), Table 1: 324–361 for C₉^⊠4 and 1458–1575 for C₉^⊠5 (upper bounds from the Lovász number). Cited.
- Vesel (1998), Vesel–Žerovnik (1998, 2002), Badalyan–Markosyan (2013), Jurkiewicz–Kubale–Ocetkiewicz (2015), Jurkiewicz (2021): lower bounds or small products and cycle powers; no upper bound on α(C₉^⊠n), n = 4, 5, 6.
- Polak–Schrijver (2019), de Boer–Buys–Zuiddam (arXiv:2404.16763), Buys–Polak–Zuiddam (arXiv:2607.29681), Itty et al. (arXiv:2607.21517), Tandon (arXiv:2608.30273): lower bounds on Shannon capacities of odd cycles; no C₉ upper bounds.
- Dalai–Polyanskiy (arXiv:1508.03020): bounds for codes with a distance-dependent confusability graph, not the plain strong power.
- Hu–Tamo–Shayevitz (2018) and Gaar (2024): linear-programming and exact-subgraph methods; cited as methods, no bounds for these powers.
- Zenodo: an anonymous record (doi:10.5281/zenodo.23160075) proves α(C₇^⊠4) ≤ 112, nothing on C₉ (cited); Borovikov (doi:10.5281/zenodo.24484885), a conjecture without an upper bound (cited); Correia (doi:10.5281/zenodo.25261402), fractional Haemers bounds, no finite-power bound for odd cycles; Mergen (doi:10.5281/zenodo.25173074), barriers for rank methods (title read only).
- GitHub: repositories with lower bounds for other odd cycles (C₇, C₁₃, C₂₅–C₃₁ and similar); no upper bounds for C₉.

## Verdict

No earlier work found states any of the bounds α(C₉^⊠4) ≤ 352, α(C₉^⊠5) ≤ 1547, α(C₉^⊠6) ≤ 6784, the bound (p^d − p)/2 for p = 2^d + 1, or the translation-symmetry bound of Theorem 3. The only stronger value is the unpublished 350 for C₉^⊠4. This is a report of a search, not a claim of priority.
