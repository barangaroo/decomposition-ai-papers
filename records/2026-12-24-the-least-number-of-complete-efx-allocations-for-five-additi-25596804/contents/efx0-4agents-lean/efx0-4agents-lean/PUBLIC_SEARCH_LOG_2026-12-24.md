# Prior-work search for version 2, 24 December 2026

Question: is the exact least number of complete EFX₀ allocations for five agents and seven goods (equivalently, an instance with exactly five EFX₀ allocations when n = 5, m = n + 2) already known, and are there earlier explicit low-count profiles?

## Queries

Phrases: "minimum number of EFX allocations"; "number of EFX allocations n+2 goods"; "counting EFX allocations"; "EFX allocations five agents seven goods"; "Understanding EFX Allocations: Counting and Variants"; "envy-free up to any good few goods count allocations". Source paper: arXiv:2504.03951 (works citing it; later works of its first author).

## Channels and results

| Channel | Result |
|---|---|
| arXiv (title and abstract search) | Only Neoh and Teh, arXiv:2504.03951v1 (AAAI 2025), which gives the bounds n and n² at m = n + 2, instances with exactly n for n ≤ 4 (appendix, Remark 1), and 14 as the smallest count found for n = 5 (Section 6). Read in full for the statements used. |
| OpenAlex, with Crossref fallback | EFX papers on chores, approximation, graphs and existence; none counts EFX allocations. The channel for works citing arXiv:2504.03951 and for the first author's later works failed (HTTP 429, rate limit), as did one OpenAlex phrase query. |
| Hand search for later work of the source authors | Lim, Neoh and Teh, arXiv:2601.12849 (welfare and complexity with at most three surplus goods): abstract read, no counts of EFX allocations. |
| TheoremSearch | Existence theorems (arXiv:2507.09600, arXiv:2601.12849); no counting statement. |
| zbMATH Open | Proceedings volumes only. |
| Zenodo (API search, best match, five phrasings) | EFX records by other authors (MMS query complexity; complete EFX for values 1, 2, 3; rainbow cycle number); descriptions read, none counts EFX allocations. |
| GitHub repositories, README files and code search | M. Flanagan, github.com/mfflanag1/additive-efx-counting and github.com/mfflanag1/bitsandpieces (folder efx-exact-counts): working paper v1.0 (17 October 2026) with positive additive profiles having exactly n EFX₀ allocations at (4, 7), (5, 8), (6, 9) and exactly 4 at (4, 8), (4, 9), (4, 10), plus a finite computer-assisted lower bound for 4 × 7 profiles with entries in {1, 2, 3, 4}. README, manuscript source and file list read: no (5, 7) instance; the manuscript calls an infinite family at m = n + 2 not attempted. Version 2 credits these profiles. Other repositories (EFX existence notes, chores formalizations) do not count EFX allocations. Further code searches for five agents and seven goods: no hits. |
| Hexagon catalogue (hexagonmath.org, searches "EFX", "envy", "fair division") | EFX existence for three types of goods, bundle caps, abundance of goods, chores: abstracts read, none counts EFX allocations. |
| arXiv, existence results (added after the first draft) | The first draft's arXiv queries were about counting, and the arXiv API refused further queries that day (rate limit), so two December 2026 existence preprints were missed. An independent review of the draft found them with an arXiv search on EFX existence on 24 December 2026, and both were then read (abstract, model, definition of EFX and main theorem statements): G. Cui, Z. Wang, Z. Wei, arXiv:2612.20620v1 (13 December 2026), Theorem 1: complete EFX, all-goods deletion test, for monotone valuations with m ≤ n + 4; Y. Li, arXiv:2612.36871v1 (22 December 2026), Theorem 2: complete EFX for four agents with non-negative additive valuations and at most ten goods, partly computer-assisted, zero-valued goods included in the deletion test. Neither counts EFX allocations. They update the existence status (version 1 called four agents with ten goods open); they do not bear on the five-agent count. |
| Web search | Only Neoh and Teh for counting; Akrami et al., arXiv:2604.18216 (no EFX allocation for some weighted-coverage instances, three agents and eight goods, extending to all n ≥ 3 and m ≥ n + 5), which refutes Neoh and Teh's Conjecture 6.1 for monotone valuations. |

## Verdict

No earlier instance with exactly five EFX₀ allocations for five agents and seven goods was found. A later check of the 18 works that OpenAlex lists as citing Neoh and Teh (made during the independent review) found none that counts EFX allocations apart from version 1 of this record. Flanagan's four-agent profiles at m = 7, 8, 9, 10 precede those of version 1 of this record; version 2 says so. Not searched: conference proceedings outside these indexes, non-English sources.
