# Rectangular Zarankiewicz numbers z(m,n;2,2) from the complete Afzaly–McKay lists

z(m,n;2,2) is the largest number of ones in an m×n 0/1 matrix with no 2×2 all-ones submatrix. The method is the same as in `../bipartite-girth8-rect`, applied to Afzaly–McKay's family "b4" (bipartite graphs with no C4).

`exact_table.csv` lists 79 exact values for 3 ≤ m ≤ n and 17 ≤ m+n ≤ 62. All 79 pass independent verification.

The referee checked prior art, and most of these values are classical:
- 59 are read off the Afzaly–McKay lists. Most of them are also in Guy's tables.
- 15 of the 20 cells first labelled "new" are **already published with the same value**: Guy 1967, Damásdi–Héger–Szőnyi 2013, Kay 2016, and Tan 2022 (arXiv:2203.02283).
- **5 exact values were not found published:**

| (m,n) | z | lower bound | upper bound |
|---|---|---|---|
| (23,25) | 121 | already public (Borsik 2025 BSc thesis, Table 10) | new: complete list for N=48 has max 122 and no (23,25) graph. Tan/DHS had ≤ 125 |
| (24,26) | 129 | Borsik 2025 | new: N=50, max 130. Tan had ≤ 133 |
| (25,28) | 141 | Borsik 2025 | new: N=53, max 142 |
| (26,28) | 146 | Borsik 2025 | new: N=54, max 147 |
| (27,29) | 155 | Borsik 2025 | new: N=56, max 156 |

**Correction (23 Dec 2026).** (25,28), (26,28) and (27,29) are NOT new: their upper bounds follow from the integer Reiman bound and
min-degree deletion (see `../../RESULTS.md`). Thread zar-sweep also reports them as published in Damásdi–Héger–Szőnyi 2013, Cor. 3.19 (not re-read here).
Only (23,25) and (24,26) remain, and both now have proofs that do not use the Afzaly–McKay lists (`../../campaign/zar/`).
**Correction, 23 Dec 2026:** these two are correct and we found no printed source, but they are elementary: (23,25) has a short hand proof from Tan's values and (24,26) falls to one-sided counting. They are no longer counted as new (see `../../RESULTS.md`, section 0).

The new contribution is only the matching **upper bounds**. They are conditional on Afzaly–McKay's statement that their unmarked lists are complete; that statement is published as data, and their papers are "in preparation".

The verification log, `verification/VERIFY_independent.txt`, covers:
- the certificate checks;
- the re-downloaded data, which was byte-identical;
- the bipartition enumeration;
- per-cell prior-art status, with the sources searched (Guy's scan, DHS fonts, Kay, Tan's raw data, Borsik, OEIS, Zenodo, arXiv, GitHub).
