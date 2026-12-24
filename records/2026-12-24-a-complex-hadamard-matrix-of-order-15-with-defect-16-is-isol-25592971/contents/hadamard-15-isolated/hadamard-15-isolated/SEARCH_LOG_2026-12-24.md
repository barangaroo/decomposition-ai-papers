# Search for earlier work, 24 December 2026

Question: is it known whether the complex Hadamard matrix of order 15, H = I + wK − T with w = (5 + √−11)/6 (K the Kneser graph KG(6,2), T the triangular graph T(6)), or its complex conjugate, is isolated? These are the matrices with coefficients ((5 ± √−11)/6, −1, (5 ± √−11)/6) in the Bose–Mesner algebra of the line graph of the Petersen graph (Chan; Ikuta–Munemasa case (40); catalogue names A15C, A15D), equivalent by Chan's statement to Szöllősi's V15.

## Automated sweep (two runs on 24 December 2026)

Channels: arXiv API, OpenAlex (with Semantic Scholar and Crossref fallbacks), works citing arXiv:1102.5601, arXiv:1411.0057, arXiv:2611.20136 and arXiv:1001.3062 and later works of their first authors, TheoremSearch (theorem statements), zbMATH Open, Zenodo, GitHub (pull requests, issues, repositories, code, forks).

Queries: "isolated complex Hadamard matrix order 15"; "complex Hadamard matrix strongly regular graph Petersen line graph"; "defect of complex Hadamard matrix isolated"; "complex Hadamard matrices order 15"; "isolated complex Hadamard matrix nonzero defect"; "complex Hadamard matrix Bose-Mesner algebra".

Channels that failed: in the first run four arXiv queries returned HTTP 429 (rate limit); in the second run one arXiv query and three citation/author lookups timed out. The citer lists returned by the fallbacks were partly unrelated records. These channels were repeated by hand (below).

## Hand searches (24 December 2026)

- arXiv API: abstracts containing "isolated" and "Hadamard"; "Hadamard" and "Petersen"; "Hadamard" and "defect"; "order 15" and "Hadamard" (about 120 records read by title, relevant abstracts read).
- Zenodo API, by keyword and by relevance: "Hadamard AND Petersen", "Hadamard AND order 15", "complex Hadamard isolated", "Hadamard AND defect AND isolated", "Hadamard AND line graph", "Hadamard AND Positivstellensatz".
- GitHub: repositories, code and issues for "A15C hadamard", "complex hadamard isolated", "hadamard defect", "Petersen line graph hadamard", "V15 hadamard"; issues of google-deepmind/formal-conjectures mentioning Hadamard.
- Hexagon preprint catalogue (hexagonmath.org): "complex Hadamard", "Hadamard isolated", "Hadamard defect".
- Web search for the matrix, the line graph of the Petersen graph and isolation.
- Catalog of Complex Hadamard Matrices (Bruzda, Tadej, Życzkowski), version v.2026.11.28: entry A15Σ, appendix A, news page, list of all entries.

## Relevant items and verdicts

| Item | What it says about H | Verdict |
|---|---|---|
| F. Szöllősi, arXiv:1001.3062v2, (18) | constructs V15 (order 15, entries ±1, ±b, b = (−5+√−11)/6) | source of the matrix; no isolation statement |
| A. Chan, arXiv:1102.5601v2 (proof of Thm 3.4); Discrete Math. 2026, doi:10.1016/j.disc.2026.115297 (journal version not read) | lists four solutions for the Petersen line graph (item 3); the second is equivalent to V15 | no isolation statement in the arXiv version |
| T. Ikuta, A. Munemasa, arXiv:1411.0057v3, p. 17 | cases (39) and Thm 2 (vi) satisfy the span condition (isolated); (40) and (41) do not | isolation of (40) = H left open |
| Catalog of Complex Hadamard Matrices, entry A15Σ and appendix A | A15C, A15D have defect 16; "one cannot answer the question about isolation" | listed as undecided |
| S. Hall, R. Nicoară, arXiv:2611.20136v2 | isolated BH(13,6) matrix of defect 1; second-order lemma used here | different matrix; method source |
| T. Burdette, R. Nicoară, arXiv:2612.25699v3 | finitely many normalized three-entry matrices of order n when no real Hadamard matrix of order n exists | implies no three-entry family through H; does not decide isolation |
| T. Banica, S. Pineda Montoya, Zenodo 10.5281/zenodo.25581798 | McNulty–Weigert matrices of order 3q have defect zero for q ≥ 5 | different matrices (defect 0) |
| arXiv:2611.21871 (deformations of Fourier matrices) | obstructions for Fourier matrices | not about H |
| A. R. Pullagurla, Zenodo 10.5281/zenodo.24531563, Remark 4 | mentions a candidate certificate for this matrix and makes no claim about it | the present note checks that certificate independently |
| GitHub issues on the order-13 example (two repositories) | formalization of the Hall–Nicoară example | not about H |

No proof that H or its conjugate is isolated, and no continuous family through them, was found. This is not a claim of priority.
