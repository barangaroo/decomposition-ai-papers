# Prior-work search log, 23 December 2026

Paper: "Assuming OpenAI preprints, splitting the swap of kᴺ⊗kᴺ across two cuts needs total border rank above 2N for N ≥ 1,765,918" (three hypotheses taken from two OpenAI preprints).

## Queries

Automated sweep (arXiv, OpenAlex with Crossref fallback, TheoremSearch, zbMATH Open, Zenodo, GitHub repositories and Lean repositories), 384 hits:

- superlinear lower bound border crossing rank
- Euclidean spectral price crossing exponent
- two-wire crossing exponent frontier
- k-cut crossing elliptope
- block operator approximation swap register exchange
- explicit constant crossing rank swap lower bound finite N
- works citing, and later works by the first author of, doi:10.5281/zenodo.24731850 (Eriksson) and doi:10.5281/zenodo.24583539 (Green)

Targeted searches by hand:

- arXiv API: "crossing rank"; Naslund AND crossing; "swap" AND "Kronecker rank"; "spectral price"; "asymptotic spectrum" AND crossing; the abstract of arXiv:2611.38525v3 (Zhou) and its HTML version for "swap" and "crossing".
- Zenodo API: records of E. Green, L. Eriksson and C. Bulgaru; keyword queries "crossing rank", "Naslund crossing", "swap tensor", "spectral price crossing", "superlinear crossing swap", "Tate conjecture for divisors" OpenAI, "obstruction to exchange", "block approximation exchange swap".
- Hexagon: search for Naslund; the records hexagon:2612.00814 (versions 1–4) and hexagon:2611.01470v1, including their LaTeX sources.
- GitHub: repository search "Naslund crossing", "swap crossing rank", "border crossing rank", "spectral price crossing"; pull requests and issues of google-deepmind/formal-conjectures for "Naslund", "1701.04475" and "crossing_superlinear".
- The LaTeX sources of the two OpenAI preprints at github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.

## Channels that failed

- arXiv automated queries returned HTTP 429 for five of six queries; arXiv was searched by hand through its API instead (queries above).
- zbMATH Open returned HTTP 502 for two queries.
- One automated Zenodo query timed out; Zenodo was searched by hand through its API.

## Relevant hits and verdicts

| Work | What it contains | Bearing on this paper |
|:--|:--|:--|
| OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (24 Nov 2026) | Euclidean spectral prices (Thm 1.1), spectral flats (Thm 1.2), shifted crossing (Thm 4.1), mean width of a shared label (Thm 5.3), sum bound (Eq. 2.3), closure (Lem. 2.1), sharp common exponent for the dimension sequences of Thm 4.1 (Cor. 6.2) | Source of Hypotheses O1, O2. Asymptotic only; no finite-N bound on r + R |
| OpenAI, *The Tate conjecture for divisors in positive characteristic* (19 Dec 2026) | Obstruction to exchange (Lem. 2.12), constants by compactness (Cors. 2.14, 2.22), dimension argument for exact products | Source of Hypothesis O3 and of the definitions in Theorem 8. Constants not explicit |
| X. Peng, hexagon:2611.01470v1 (30 Nov 2026) | Cor. 2: P_F(n) = n^(√2+o(1)) from OpenAI Cor. 6.2, with a restriction step; Lem. A.1: vector lower bound for several cuts | Asymptotic growth known; Proposition 6 is the per-cut form of Lem. A.1 (credited). Not a finite-N bound |
| C. Bulgaru, hexagon:2612.00814v4 (22 Dec 2026); archive doi:10.5281/zenodo.25471508 | Thm 1.1 and Thm 19.1: N^√2 ≤ D̲_K(N) (sum of geometric means); Step 1 of the proof of Thm 19.1: square placement with two hubs, bound log₂C ≥ √2L − 2^(3/4)√L − 1 for a common bound C on both cut ranks; Thm 1.2: f_N(1) = f_N(2) = C(N,2), border bounds p₊⌊N/p₊⌋² and 2N − 1 − 2a | Same placement as Theorem 3, for the maximum of the two ranks; Theorem 3 bounds the sum (factor 2) and gives the threshold. Thm 1.2 is stronger than Theorem 5 for most (N, r) without ancillas (comparison in the paper) |
| L. Eriksson, doi:10.5281/zenodo.24731850 (1 Dec 2026) | Two-wire obstruction region R(t, u) (Thm 3.1) and three-wire Gram geometry (Thm 3.2), taking OpenAI's statements as inputs | Necessity half of Theorem 2 and the k = 3 lower bounds; credited |
| E. Green, doi:10.5281/zenodo.24490592, 24515800, 24524131, 24539035, 24583539, 24733069, 24847772, 24988778 (Nov–Dec 2026) | P(5) = 11; trade-off curves and P(N) ≤ 2N for N ∈ {2, 4, 8}; P_K(N) ≥ 2N for N ≥ 5; border P̲(N) ≥ 2N − 2; results at N = 5 | Strongest all-N lower bounds (linear); credited |
| B. Rossman and D. Zhu, arXiv:2512.01227v1 (ITCS 2026) | Lem. 3.15 and Prop. 3.16: PT-rank ≤ 2^(d−1) SoS in characteristic ≠ 2 (found in a later search, 23 Dec 2026) | With Hurwitz's theorem gives Proposition 4; credited |
| C. Bulgaru, hexagon:2612.00814v4, Lem. 3.1 and Prop. 3.4 (found in a later search) | Exact bound r(T) ≥ (m − a)b; p + q ≥ 2N − 2 on the border in every characteristic | Exact case of Theorem 5; credited. Border 2N − 2 over every field; cited |
| OpenAI Dec 2026, proof of Lem. 2.12 | Rectangle placement, row packing, routing, middle-segment error | Method of Theorem 8; credited |
| H. Zhou, arXiv:2611.38525v3 | Asymptotic spectral geometry; integral crossing pieces (Lem. 6.6) | Upper constructions; no lower bound on r + R |
| google-deepmind/formal-conjectures PR #8018 (merged 9 Dec 2026), issue #8510 | Naslund's question (Problem 12 of arXiv:1701.04475) formalized as open, with linear lower bounds | Question context; no superlinear proof in the repository |
| github.com/Arth-Singh/crossing-lower-bounds | Linear lower bounds P(n) ≥ 67n/49 and P(n) ≥ n + 3, P(4) = 7, in Lean | Weaker than Green's bounds |

No other hit concerned crossing decompositions of the swap or block approximation of exchange.

## Verdict

Accounting for the works above, we found no earlier proof of Theorems 2, 3, 5 (in its border form with ancillas), 7, 8 (as an explicit form of OpenAI's argument) or Corollary 9 as stated in the paper. Proposition 4 is known (Rossman–Zhu with Hurwitz). Theorem 3 is a factor-2 refinement, with an explicit threshold, of a bound whose method and asymptotic form are known. This is not a claim of priority.
