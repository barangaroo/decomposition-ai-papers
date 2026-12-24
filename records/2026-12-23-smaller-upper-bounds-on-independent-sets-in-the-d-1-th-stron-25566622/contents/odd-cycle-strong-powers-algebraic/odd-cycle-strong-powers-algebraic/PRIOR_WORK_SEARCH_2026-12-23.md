# Search for earlier work, 23 December 2026

This log records the search for earlier upper bounds on the independence number of the strong power C_p^⊠(d+1), p = k·2ᵈ + 1 with k odd and d ≥ 3, and for stability results on near-maximum independent sets in C_{k2^m+1}^⊠m, that bear on the paper "Smaller upper bounds on independent sets in the (d+1)-th strong power of the cycle of length k·2ᵈ+1, k odd". It summarises an automated sweep (387 hits in total) and the hand searches that followed. An earlier search was made on 4 December 2026 (arXiv, the Semantic Scholar lists of works citing the two papers of Bohman, Holzman and Natarajan, Zenodo, web) with the same outcome.

## Queries

Phrases searched in every channel:

- independence number strong power odd cycle k 2^d+1 upper bound
- stability maximum independent sets powers of odd cycles
- independent sets strong powers odd cycles upper bound Baumert
- packing cubes discrete torus side 2 upper bound
- strong product odd cycle independence number hyperplane holes
- Shannon capacity odd cycles upper bound

Works citing, and later works of the first author of, Bohman–Holzman–Natarajan 2009 (doi:10.37236/264) and Bohman–Holzman–Natarajan 2013 (doi:10.37236/2598).

## Channels

arXiv; OpenAlex (with Semantic Scholar and Crossref used when OpenAlex was rate-limited); TheoremSearch; zbMATH Open; Zenodo (records and DataCite); GitHub (repositories, code, issues and pull requests). By hand: the arXiv API with short abstract queries ("odd cycles" with "strong product"; "powers of odd cycles"; "Shannon capacity" with "odd cycle"; "independence number" with "odd cycle" and "strong"), sorted by date; the Semantic Scholar lists of works citing the two papers of Bohman, Holzman and Natarajan (6 and 12 works); the search page of the Hexagon preprint server (hexagonmath.org) for "Shannon capacity", "odd cycle", "odd cycles", "strong power", "strong powers", "independence number" and "zero-error capacity".

Failed channels: OpenAlex (and its Semantic Scholar and Crossref fallbacks) was rate-limited for one of the six phrases and for the works citing the 2013 paper; the automatic citing-work list for the 2009 paper fell back to a title search that returned unrelated works; zbMATH Open returned proxy errors on two phrases; the automatic list of later works of the first author failed for both papers. The citing works were then listed by hand through Semantic Scholar (above).

## Relevant hits and verdicts

- Bohman, Holzman, Natarajan (2009): classification of the maximum independent sets of C_{k2^m+1}^⊠m; announces an unpublished bound α(C₉^⊠4) ≤ 350 (p. 2). Used and cited; the 350 is stronger than this paper's 358 for C₉^⊠4.
- Bohman, Holzman, Natarajan (2013): bounds for C_{8n+5}^⊠3 (the case D = 3 of the parity family, not treated here); the remark that the structural information needed in higher dimensions "could possibly be achieved inductively" (p. 4), which this paper carries out. Cited.
- Works citing the two papers (Semantic Scholar, 23 December 2026): lower bounds on Shannon capacities of odd cycles (arXiv:2607.21517, arXiv:2607.29681, Mathew–Östergård 2017), a survey (arXiv:2509.24600, which reports no upper bound for these powers), Jurkiewicz–Kubale–Ocetkiewicz 2015 (third powers of cycle powers), observations on the Lovász number (arXiv:2301.02820, arXiv:2310.19169), relative fractional independence numbers (Alipour–Gohari–Taziki, arXiv:2307.06155, Discrete Math. 2026; read: no upper bound on these powers below the bound of Baumert et al.), and unrelated topics. None gives an upper bound on α(C_{k2^d+1}^⊠(d+1)) below (k p^d − 3)/2.
- arXiv by hand: only lower-bound papers (arXiv:2607.21517, arXiv:2607.29681, arXiv:2608.30273) and older unrelated work.
- Hexagon: works on Shannon capacities of other graphs (complements of odd cycles, fraction graphs, constructions with prescribed capacities) and a C₇^⊠5 lower bound; no upper bound on strong powers of odd cycles of length k·2ᵈ + 1.
- Zenodo: an anonymous record proving α(C₇^⊠4) ≤ 112 (doi:10.5281/zenodo.23160075; another cycle length); no record on these graphs.
- GitHub: repositories with lower bounds for other odd cycles (C₇, C₁₁–C₃₁); no upper bounds for these graphs.
- The author's companion record "Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle" (to be published together with this one) proves α(C_p^⊠(d+1)) ≤ (p^d − p)/2 for k = 1 by the rigidity of maximum slices alone, and α(C₉^⊠4) ≤ 352 with computer assistance. The bound of this paper implies the first for every d ≥ 3; the second is stronger than this paper's 358 for C₉^⊠4.

## Verdict

Apart from the author's companion record described above, no earlier work found states an upper bound on α(C_p^⊠(d+1)), p = k·2ᵈ + 1, k odd, d ≥ 3, below the bound (k p^d − 3)/2 described by Bohman, Holzman and Natarajan as proved by Baumert et al., other than the unpublished 350 for C₉^⊠4. No earlier published stability theorem for near-maximum independent sets in C_{k2^m+1}^⊠m with m ≥ 3 was found; Bohman, Holzman and Natarajan mention unpublished stability results for C₉^⊠2 and C₉^⊠3 (2009, p. 2; 2013, p. 4), and a classification of the independent sets of C_{4m+1}^⊠2 one below the maximum is reported in T. Bohman, "Packing cubes in a torus", Oberwolfach Report 1/2008 (as described in the companion record; not read for this paper). This is a report of a search, not a claim of priority.
