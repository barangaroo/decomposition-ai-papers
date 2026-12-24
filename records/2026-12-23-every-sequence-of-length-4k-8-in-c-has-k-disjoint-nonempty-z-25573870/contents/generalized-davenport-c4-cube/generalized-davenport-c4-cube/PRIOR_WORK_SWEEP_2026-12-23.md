# Prior-work search log, 23 December 2026

Question: are the values $\mathsf D_k(C_4^3)=4k+8$ ($k\ge2$) and $\mathsf D_k(C_4\oplus C_{4n}\oplus C_{4n})=4(k+1)n+4$ ($n\ge1$, $k\ge2$) already proved or claimed anywhere?

## Channels and queries

- arXiv (API, full text, sorted by date): "generalized Davenport constant", "disjoint zero-sum subsequences", "multiwise Davenport", "k-wise Davenport", Davenport AND "rank three", "Davenport constant" AND C_4.
- OpenAlex, with Semantic Scholar and Crossref fallbacks: works citing Freeze–Schmid (arXiv:0905.4248, doi:10.1016/j.disc.2010.07.028), Girard–Schmid (arXiv:1806.07636, doi:10.1016/j.jnt.2018.08.016) and Yiu (arXiv:2609.04950); later works of their first authors.
- TheoremSearch, zbMATH Open, Zenodo (records API) and GitHub (repositories, code, pull requests, issues): "generalized Davenport constant C_4^3", "k-wise Davenport constant disjoint zero-sum subsequences rank three group", "D_k(C_4 + C_4 + C_4)", "disjoint zero-sum subsequences C_4 + C_4n + C_4n", "multiwise Davenport constant abelian 2-group".
- google-deepmind/formal-conjectures: pull requests and code for "Davenport" and "zero-sum".
- Hexagon (hexagonmath.org) search: "Davenport", "zero-sum".
- OEIS search: "generalized Davenport constant".
- Web search: "generalized Davenport constant D_k(C_4^3) 4k+8".

## Relevant hits and verdicts

- Freeze, Schmid, Discrete Math. 310 (2010), arXiv:0905.4248v2: lower bound $\mathsf D_k(C_4^3)\ge4k+8$ (Theorem 4.1), recursion (Proposition 3.1), quotient inequality (Theorem 3.6), known values (Remark 5.3: $C_2^3$, $C_3^3$). Does not determine $\mathsf D_k(C_4^3)$.
- Girard, Schmid, J. Number Theory 197 (2019), arXiv:1806.07636v2: $\mathsf D_0$, $k_{\mathsf D}$ for $C_2\oplus C_{2m}\oplus C_{2mn}$ (Theorem 3.4); rank-two values (Theorem 2.3). Method used for our second theorem.
- Yiu, arXiv:2609.04950v1 (September 2026, unrefereed): $\mathsf D_k(C_5^3)=5k+10$. Not about $C_4^3$.
- Yiu, arXiv:2612.32250v1 (19 December 2026, unrefereed): $\mathsf D_k(C_3^3)=3k+5$; $\mathsf D_2(C_{p^a}^3)$ for $p\ge5$; the lower bound $\mathsf D_k(C_{n_1}\oplus C_{n_2}\oplus C_{n_2})\ge(k+1)n_2+n_1-2+\lfloor n_1/2\rfloor$ (Lemma 9.1), which contains our general lower bound, proved with a different sequence; and $\mathsf D_k(C_{n_1}\oplus C_{n_1s}\oplus C_{n_1s})$ for $n_1$ in a set $\mathcal N$ that is shown to contain $2$, $3^b$, $2\cdot3^b$ (Theorem 9.6). It lists $C_2^3$, $C_3^3$, $C_5^3$ as the groups $C_n^3$ with $\mathsf D_k$ known for all $k\ge2$, and does not treat $C_4^3$. Verdict: does not contain our main theorem; credited in the paper for the lower bound and the transfer argument.
- Delorme, Ordaz, Quiroz, Discrete Math. 237 (2001): $\mathsf D_k(C_2^3)$. Not about $C_4^3$.
- Bhowmik, Halupczok, Schlage-Puchta, arXiv:0711.1262v2 (Integers 9 (2009)): an upper bound $\mathsf D_m(\mathbb Z_k^\ell)\le km+c(k,\ell)$ with an unspecified constant (Lemma 6, from the theorem-statement index). Not an exact value for $C_4^3$.
- Zenodo record doi:10.5281/zenodo.19211134 (Davenport constants for rank-3 groups): treats $\mathsf D(C_4^3)=10$ only.
- Other recent works found (Han–Zhang arXiv:2610.15102 on $\mathsf D(G)$; Yang–Li arXiv:2612.27052 on two zero-sum subsequences of different forms; Brescia arXiv:2612.37532 on metacyclic groups; Pop–Rad–Țurcaș arXiv:2611.20197 on $\mathsf D$ of rank-three groups): read at title or abstract level; none determines $\mathsf D_k(C_4^3)$ for $k\ge2$.
- formal-conjectures, GitHub, Hexagon, OEIS: no record of $\mathsf D_k(C_4^3)$.

## Failed or incomplete channels

- OpenAlex returned HTTP 429 (rate limit) for the citing works and later works of Freeze–Schmid and Girard–Schmid. The citing works of both papers were then listed by hand through Semantic Scholar (47 and 36 works; the 2024–2027 ones were checked by title and, where relevant, abstract). A Semantic Scholar query for the citing works of arXiv:2609.04950 was rate limited; the automatic fallback had listed two citing works (arXiv:2612.32250 and a Zenodo record on $\mathsf D(C_{35}^3)$).

## Verdict

No earlier determination of $\mathsf D_k(C_4^3)$ for $k\ge2$ or of $\mathsf D_k(C_4\oplus C_{4n}\oplus C_{4n})$ was found. The general lower bound is also in Yiu, arXiv:2612.32250v1, Lemma 9.1. This is not a claim of priority.
