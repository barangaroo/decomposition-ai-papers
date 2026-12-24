# Search log for version 2 (24 December 2026)

This log records the search made for version 2 of the record (concept doi:10.5281/zenodo.25188924). It lists the queries, the channels, the hits that bear on the statements of the paper, and what we concluded. It is not a claim of priority.

## Queries

Phrases (each sent to every channel below):

1. Strassen rank additivity over every field
2. tensor rank of a direct sum over finite fields
3. direct sum conjecture rank excess gap bound
4. maximal rank of a x 3 x 3 tensors over finite fields
5. bilinear complexity of F2[x]/(x^4) multiplication modulo x^4 over GF(2)
6. binary symmetric tensor Waring rank Reed-Muller code
7. repletion digestion tensor rank minimum cover

Source papers whose citing works and later works of the first author were requested: arXiv:2611.04502 (Li), arXiv:1902.06582 (Buczyński, Postinghel, Rupniewski), arXiv:2209.11040 (Rupniewski); works from 2026 on.

## Channels

| Channel | Status on 24 December 2026 |
|---|---|
| arXiv API | answered; no hits for the phrases above beyond the papers already cited |
| OpenAlex | answered through the search tool's Crossref fallback; the lists of "citing works" were keyword matches, not citation lists, and were read only for relevant titles |
| TheoremSearch (theorem statements) | answered; returned statements of arXiv:1902.06582v2 (Theorem 1.2, Proposition 3.18, Corollary 4.16, Theorems 4.17 and 4.19) and unrelated additivity lemmas |
| zbMATH Open | answered; no relevant hit |
| Zenodo | answered; one relevant hit (the orbit catalogue below) |
| GitHub (repositories, Lean repositories, pull requests) | answered; one relevant hit (the repository below) |

Sources read by hand for this version: the arXiv versions 1902.06582v2, 2209.11040v1 and 2611.04502v1 (statements and proofs cited in the paper), arXiv:1206.5179v1, arXiv:2609.05648v1, arXiv:2505.09824v2 (the paragraph on known maximal ranks, which led us to the next source), Theorem 1 of doi:10.1080/03081087.2012.701299 (authors' copy), the README and arrays of doi:10.5281/zenodo.23725762, the README of the GitHub repository below, and version 2 of doi:10.5281/zenodo.25571820.

## Relevant hits and verdicts

| Source | What it contains | Verdict for this paper |
|---|---|---|
| A. R. Pullagurla, doi:10.5281/zenodo.25571820 (version 2, 23 December 2026) | Theorem 1: the one-element digestion rank formula of arXiv:2209.11040v1 (Lemma 6.3.3(i), Corollary 6.3.5(iv)) and the simultaneous formula of arXiv:1902.06582v2 (Lemma 4.15(i)) can fail over every field. Theorem 3: a deletion-free gap bound over every field. | Step 3 of the version 1 proof of Theorem 9 is not justified; version 2 proves Theorem 9 from Theorem 3 of this record. |
| M. R. Bremner, J. Hu, arXiv:1206.5179v1 (2012), Section 5 | Over F2: 55 nonzero orbits of 3x3x3 tensors under GL(3,2)^3 x S3, maximal rank 6, three orbits of rank 6. | Contains the orbit count of Computational result 8a; credited in version 2. |
| M. Lavrauw, A. Pavan, C. Zanella, Linear Multilinear Algebra 61(5) (2013), doi:10.1080/03081087.2012.701299 (Theorem 1, authors' copy) | Over any field, every 3x3x3 tensor has rank at most 6. | Contains the case a = 3 of Theorem 6; credited in version 2. |
| J. Yang, arXiv:2609.05648v1 (2026), Table 3 and Lemma 8 | Over F2, maximal ranks of a x 3 x 3 tensors for a = 1..9: 3, 5, 6, 6, 7, 8, 8, 8, 9; maximal rank 9 for 4x4x4; the hyperplane bound over any field. | Consistent with Theorem 6 (an upper bound over every field); cited in version 2. |
| K. Khoruzhii, P. Gelß, S. Pokutta, doi:10.5281/zenodo.23725762 (version 1.1, 28 October 2026; first version doi:10.5281/zenodo.23286416, 10 October 2026) | CP ranks (stated there to be minimal) of all 394,776 nonzero orbits of 4x4x4 tensors over F2 and all 55 nonzero orbits of 3x3x3 tensors over F2. | We read the arrays (not the code): exactly one 4x4x4 orbit has the slice-rank profile of the multiplication tensor of F2[x]/(x^4), and its stored rank is 8, the value of Theorem 10; the 3x3x3 ranks give three orbits of rank 6. Credited in version 2. |
| GitHub repository SatoriYoukai/strassen-f2-counterexample (created 12 December 2026) | By its README: two tensors over F2 of rank 2,960,893 each whose direct sum has rank at most 5,921,784, with Lean proofs. | Not checked by us. Far outside the range of Theorems 7 and 9; no conflict. Mentioned in version 2. |

No hit states Theorem 7, Theorem 9 or Corollary 11, and no hit repairs step 3 of the version 1 proof of Theorem 9.

## Added after the first referee pass and the citation check (24 December 2026)

| Source | What it contains | Verdict for this paper |
|---|---|---|
| M. Amy, M. Mosca, arXiv:1601.07363v2 (IEEE Trans. Inform. Theory 65 (2019)), Theorems 4.2 and 5.2 | Binary residues of phase-polynomial relations form RM(n-4,n)*; for rotations by 2*pi/2^k, RM(n-k-1,n)*. | Theorem 12(1) and the kernel in Proposition 14 are forms of this correspondence; credited. |
| L. E. Heyfron, E. T. Campbell, arXiv:1712.01557v3 | T-count optimization as symmetric rank of an order-3 signature tensor over F2; equivalence with Reed-Muller decoding attributed there to Seroussi and Lempel. | Credited with Theorem 12(1). |
| A. R. Mazumder, arXiv:2610.01024v3, Appendix A.4 (Fact 15) | The correspondence in the form of orthogonality to monomials of degree 1 to 3. | Cited. |
| X. Song, B. Zheng, R. Huang, SIAM J. Matrix Anal. Appl. 43(2) (2022), doi:10.1137/21M1431424 (abstract; finite-field values as stated in J. Yang, arXiv:2505.09824v2, Theorem 6) | Maximal rank of m x n x 2 tensors over every field. | Implies Proposition 2; credited. |
| J. Edmonds, D. R. Fulkerson, J. Res. NBS 69B (1965), Theorem 1c | Partition of a set into independent sets of several matroids. | Source of the matroid union step in Theorems 3 and 7 (replaces a citation of Edmonds' single-matroid partition paper). |
| C. Wang, arXiv:2603.07280v11, Section 1.2 | Lower bound 2N - k for multiplication modulo a polynomial with k irreducible factors (Winograd); evaluation-interpolation when 2N - 1 <= q + 1. | Source of rank 7 for K[x]/(x^4) over fields with at least 6 elements; version 1 had said 5 elements without a source. |
