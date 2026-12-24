# Prior-work search, 23 December 2026

Search for earlier proofs of the results in `paper/swap-border-crossing-small-n.pdf`: the border bounds for the swap tensor at N = 6 (at most 12 terms) and N = 9 (at most 24 terms) over every field, the so(2m) border family, the bound g(3) <= 11 at N = 6, the Frobenius distance floors for a fixed number of Kronecker terms (Table 3 of the paper), and the exclusion of the Borel-fixed fiber x_{(2,1),(2,1,1,1)} at (n, r, s) = (5, 3, 5) together with the family of Theorem 4.

## Channels and queries

An automated sweep (23 December 2026) queried arXiv, OpenAlex (with Crossref fallback), TheoremSearch, zbMATH Open, Zenodo and GitHub (repositories, forks and Lean repositories) with:

* "border crossing rank swap tensor"
* "Naslund crossing problem"
* "splitting the swap Kronecker products plus low rank"
* "swap tensor border rank upper bound dimension 6"
* "Borel-fixed fiber border crossing"
* "Frobenius distance swap minus Kronecker"

and listed the works citing, and the later works of the authors of, E. Green, doi:10.5281/zenodo.24515800 and doi:10.5281/zenodo.24988778. It returned 382 hits.

By hand on the same day:

* Zenodo API, newest first: all records with creator "Green, Evan" (10 records, latest 17 December 2026) and "Bulgaru, Cristian" (7 records, latest 21 December 2026); phrase searches "crossing rank", "swap tensor", "tensor swap", "border crossing", and "crossing problem" with Naslund.
* Hexagon preprint server (arXiv-compatible query interface): "swap tensor", Naslund, "crossing rank", "border crossing", "tensor swap", Kronecker with swap.
* GitHub: google-deepmind/formal-conjectures issues and pull requests mentioning "crossing" and "Naslund"; code search for "border crossing rank"; the repository EvanHGreen23/naslund-crossing-problem (README and commits through 15 December 2026).
* Zenodo files read in full: "Research Notes, Part 2 (from 30 Nov 2026).docx" in doi:10.5281/zenodo.24988778 (md5 c837067fa87c59749b9d0c5bb75771a6, as listed by Zenodo), and Stages 1583–1584, Stages 2251–2252 and the Stage 2252 ledger in Part 1 of 7 of doi:10.5281/zenodo.24984928 (md5 1e603eda6e873b072e2b02848a1bb11f).

## Failed channels

* arXiv: the queries "swap tensor border rank upper bound dimension 6", "Borel-fixed fiber border crossing" and "Frobenius distance swap minus Kronecker" timed out or were rate-limited; repeated by hand, the arXiv API returned empty responses. The other three arXiv queries returned no hits.
* zbMATH Open: the queries "swap tensor border rank upper bound dimension 6" and "Borel-fixed fiber border crossing" returned HTTP 502.

## Relevant hits and verdicts

| Work | What it contains | Verdict |
|---|---|---|
| E. Green, doi:10.5281/zenodo.24490592 | P(5) = 11 | Exact value at N = 5; cited. |
| E. Green, doi:10.5281/zenodo.24515800 (Splitting the swap, II) | P(6) <= 14, P(7), P(8) <= 16, P(9) <= 25, g_6(3) <= 12, so(p) family, (8, 8) design | Strongest earlier upper bounds; exact, not border. Our bounds are lower. Its design is an input to Corollary 2.1. Its block lemma (Lem. 4.1) is credited for Theorem 2, and its §7 is cited for the lifting condition it states and reports to fail for Singh's tables; its §8 reports border-type limits (6, 7), (7, 6), (4, 11), (5, 10) at N = 6 (p. 8) and a border-type (12, 12) approximation at N = 9 (p. 9), numerical, cited. |
| E. Green, doi:10.5281/zenodo.24524131 | P(N) >= 2N for N >= 5 (exact rank) | Lower bound on the exact rank; does not concern border upper bounds. |
| E. Green, doi:10.5281/zenodo.24539035 | Rank-method barriers | No border upper bounds at N = 6 or 9. |
| E. Green, doi:10.5281/zenodo.24583539 | Border lower bound 2N - 2; g(1), g(2); conditional Schubert bound | Earlier border lower bounds; used in Table 3. |
| E. Green, doi:10.5281/zenodo.24733069 | Statement of the dimension-five conjecture | No result at N = 6 or 9. |
| E. Green, doi:10.5281/zenodo.24847772 (version 1.2) | Inverse-core theorem at N = 5; (3, 6) border certificate; rectangular Euler-class floor | Its certificate is an input to Corollary 2.3; its Euler-class floor is reproved as Lemma 3.2 with credit. |
| E. Green, doi:10.5281/zenodo.24988778 (version 2.1, with the file "Research Notes, Part 2 (from 30 Nov 2026)") and research record doi:10.5281/zenodo.24984928 (Stages 1230–2373) | Preprint: Borel-fixed reduction at (5, 3, 5); 11 of 21 fibers excluded (Thm. 5.1); (21, 2111) not excluded there; §9 and Table 2 report 15 of 21 as conditionally excluded in the companion record, and say a perturbation step in the record's graph-cover criterion must be checked separately. Research notes, read in full: Session 266 (30 Nov 2026) runs a complex-Adam search for inf ||F_n − K − R||^2, "a numerical diagnostic, not a bound"; at n = 6 types (6, 6) and (3, 10) converge toward 0 and (5, 6), (4, 7), (3, 9) plateau; minimal budgets fit floor((n+1)^2/4) for n = 2 to 6; plateau values are not reliable lower bounds. Session 299 (3 Dec 2026) audits Stages 1583–1584 and finds the count 12 of 21 valid, conditional on the earlier Borel graph reduction, with nine open fibers {3, 21, 111} x {32, 311, 221}; Sessions 300–301 audit that reduction and the (3, 5) split reduction as valid. Research record, read at Stages 1583–1584 (Part 1 of 7): Stage 1583 builds the rank <= 2 syzygy F_a = x_a u_0^T − x_0 u_a^T with F_0 = 0 and proves the count k − h >= m' "without a pole or rate bound"; Stage 1584 excludes the chart p = (2, 1), q = (2, 1, 1, 1) with I = {3}, J = {1}, m' = 5 > k − h = 4, and states that this "Covers every graph sequence reaching this coordinate pair". The Stage 2252 ledger lists 15 of 21 fibers excluded, including (21, 2111) and (111, 221), (111, 32), (111, 311), and six open, {3, 21} x {32, 311, 221}, all conditional on the inherited reductions. | Theorem 4(b)(1) reproves the Stage 1584 exclusion (same pivots k_0 = 3, j_0 = 1, same rank <= 2 syzygy, equivalent dimension count); credited in the abstract, Section 1, Table 1, Remark 4.3 and the proof. At (n, r, s) = (5, 3, 5), Theorem 4(a) falls within the general criterion k − h >= m' of Stage 1583, which is set up for p a partition of 3 and q a partition of 5 only; Theorem 4(a) outside (n, r, s) = (5, 3, 5) and the family (b)(2) for odd n >= 7 are not in these records. The ledger also credits (21, 2111) to a later independent rank certificate (Stage 2184, read in the consolidated journal of Part 1 of 7). The numerical evidence of Session 266 and the 15 of 21 ledger are cited in the paper. |
| E. Green, doi:10.5281/zenodo.25218461 and doi:10.5281/zenodo.25317586 | Graph tensor conversion K_{3,3} to K_6; research archive | Different problem. |
| C. Bulgaru, Hexagon 2612.00814v4 (updated 22 December 2026) and Zenodo doi:10.5281/zenodo.25471508 | Border trade-off bound p_+ floor(N/p_+)^2 over every field; parity bound; order-5 values; asymptotic cost bounds | Algebraic lower bounds; compared in Tables 1 and 3. No border upper bound at N = 6 or 9, no distance floor, nothing on the Borel-fixed fibers. |
| A. Singh, github.com/Arth-Singh/crossing-lower-bounds | Lower bounds over every field; P(4) = 7 | Lower bounds only; its N = 4 border identity is cited through Green. |
| X. Peng, Hexagon 2611.01470v1 | Restricted partition rank of products of diagonal tensors; Cor. 2: P_F(n) = n^(√2+o(1)) over every field, using OpenAI's preprint (Thm. 4.1, Cor. 6.2) | Answers Naslund's growth question asymptotically (conditional on that preprint); cited in the introduction. No finite upper bounds at N = 6 or 9. |
| google-deepmind/formal-conjectures issue 8510 | Statement of Naslund's question; links to Green's records | No new result. |
| L. Eriksson, doi:10.5281/zenodo.24731850 | Asymptotic audit of the OpenAI spectral preprint | Asymptotic; no finite bounds. |
| J. Hopkins, doi:10.5281/zenodo.24992214 and doi:10.5281/zenodo.24992040 | Border rank of octonion multiplication; rank of the cross product | Different tensors. |

All other hits (border crossings in migration studies, unrelated tensor-rank and Kronecker-product papers) are unrelated.

## Conclusion

We found no earlier proof of: the border bound 12 at N = 6 or 24 at N = 9; the so(2m) border bound 2m + 1 for m >= 3; g(3) <= 11 at N = 6; the five finite border trade-off bounds marked in Table 3 or the distance floors of Theorem 3; Theorem 4(a) outside (n, r, s) = (5, 3, 5); or the exclusions of Theorem 4(b)(2) for odd n >= 7. Theorem 4(b)(1), the exclusion of the fiber (21, 2111), reproves Stage 1584 of Green's research record and is credited as such. This is not a claim of priority.
