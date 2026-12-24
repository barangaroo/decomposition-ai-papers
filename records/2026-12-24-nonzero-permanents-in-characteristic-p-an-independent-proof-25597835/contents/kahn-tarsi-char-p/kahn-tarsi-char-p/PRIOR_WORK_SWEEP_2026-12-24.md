# Prior-work search for version 2, 24 December 2026

Record: "Nonzero permanents in characteristic p", version 2 (a correction of version 1,
doi:10.5281/zenodo.25461795, 21 December 2026).

Question: earlier statements of the paper's Theorem 1 (the coefficient theorem of Wu and Yang,
arXiv:2612.29378v1, over fields of characteristic p under a bound on the excess of flats) and of
its Corollaries 3–6 (submatrices with nonzero permanent under Hall-type conditions, Kahn's
conjecture for [A A], and the two-matrix version for [A B], in characteristic p).

## 1. Automated searches

Queries (each sent to every channel below):

1. Kahn permanent conjecture positive characteristic
2. weighted permanent conjecture characteristic p
3. products of linear forms nonzero coefficient bounded exponents characteristic p flats
4. submatrix with nonzero permanent Hall condition prime characteristic
5. permanent rank of [A A] invertible matrix finite field
6. Alon Linial Meshulam two matrices permanent
7. Saxton condition permanental minor modulo p

Channels: arXiv API; OpenAlex (works matching each query, works citing arXiv:2612.29378, works
citing Yu, J. Combin. Theory Ser. A 85 (1999), doi:10.1006/jcta.1998.2904, works citing version 1
of this record, doi:10.5281/zenodo.25461795, and later works of the first author of each);
TheoremSearch (theorem statements); zbMATH Open; Zenodo (records API); Hexagon (hexagonmath.org,
one request per distinctive word); GitHub (repositories, forks, code, and pull requests and
issues of google-deepmind/formal-conjectures for `KahnPermanentConjecture`).

Total: 912 hits.

Failed or degraded channels, stated plainly: the Hexagon channel stopped at its per-run request
limit before query 7 (Saxton condition permanental minor modulo p), so query 7 got no Hexagon
results from the automated search; Section 2 covers it by hand (the words Saxton and permanental
were searched). OpenAlex answered some queries through its Crossref fallback. No other channel
returned an error.

Relevant hits and verdicts:

| Hit | Channel | Verdict |
|---|---|---|
| A. Jafari, M. J. Moghaddamzadeh, *On the support of a product of linear forms, weighted permanents and additive bases*, hexagon:2612.05078v1, 20 December 2026 | Hexagon | Theorem 4.3 contains Theorem 1 (connected flats, any field); Example 4.4 is Proposition 2(1); Corollaries 4.6, 4.8 and Theorem D(i) contain Corollaries 3, 4(1), 4(2), 5, 6. Cited; the correction of version 2. |
| A. Jafari, *The Alon–Jaeger–Tarsi conjecture and graded injectivity*, hexagon:2612.04439v1, 19 December 2026 | Hexagon | Products of bases modulo Q-th powers (exponents up to Q−1), not exponent bounds 1 or 2; cites Wu and Yang. Does not state Theorem 1 or the corollaries. |
| google-deepmind/formal-conjectures PR 11350 (open, 22 December 2026): Kahn's conjecture, variant in characteristic 2 | GitHub | Characteristic 2 only (permanent equals determinant). Mentioned in the paper. |
| google-deepmind/formal-conjectures PR 10661 (created 16 December, merged 19 December 2026 as commit cadec7f0): adds Kahn's permanent conjecture | GitHub | The problem file cited in the paper. |
| Other permanent preprints on Hexagon (Lieb's permanental dominance, Marcus block permanents, Chow rank of the permanent, Minc's conjectures, Alon–Tarsi Latin-square conjecture) | Hexagon | Different questions. |
| Zenodo records on permanental ideals (F-purity, Frobenius splitting of permanents) and other permanent inequalities | Zenodo | Different questions. |
| TheoremSearch hits (graph permanents modulo k+1, Frobenius–König, combinatorial Nullstellensatz, rank formulas over finite fields) | TheoremSearch | Not about Theorem 1 or the corollaries. |
| OpenAlex citers of arXiv:2612.29378 and of version 1 | OpenAlex | Unrelated works only (Crossref fallback). |
| Other hits | all | Not about the question. |

## 2. Searches by hand

Hexagon (hexagonmath.org/search, 50 results per word, titles and abstracts read), single words:
permanent, permanental, Kahn, Tarsi, Alon, Saxton, Wu, Yang, Yu, Peng, Jafari, Moghaddamzadeh,
weighted, flat, excess, linear, minor, matrices, characteristic, coefficient, logarithmic, Hall,
basis, bases, additive, Nullstellensatz.

Zenodo, records API: records of Q. Peng and of P. Wu (each about 480 records) filtered for
Kahn, Tarsi, linear forms and nowhere-zero; and free-text queries on Kahn and permanent.

Relevant hits and verdicts:

| Hit | Where | Verdict |
|---|---|---|
| hexagon:2612.05078v1 (Jafari, Moghaddamzadeh) | Hexagon, words permanent, Jafari, Moghaddamzadeh, minor, Saxton, Wu, excess | As in Section 1. Read in its PDF (version 1): Definition 4.1, Theorem 4.3, Example 4.4, Corollaries 4.6, 4.8, 4.9, Theorem D(i), Lemma 6.1, Proposition 6.2, Corollary 6.4, Section 8 (Proposition 8.6, Lemma 8.11, end of the proof of Theorem 4.3). |
| A. Jafari, *The strong Alon–Tarsi basis conjecture in prime characteristic*, hexagon:2612.04492v1, 19 December 2026 | Hexagon, words Tarsi, Jafari | Appendix A adapts the exchanges of Wu and Yang to characteristic p for a different statement (its Theorem 2.3) and excludes poles at λ = 0 one connected flat at a time; Section A.4 gives an example over 𝔽₅ where the hypothesis of Wu and Yang's Theorem 1.2 holds and its conclusion fails. Does not state Theorem 1 or the corollaries. Cited as related work. |
| A. Jafari, *Polynomial avoidance and basis deletion on the rational normal curve*, hexagon:2612.05135v1, 21 December 2026 | Hexagon, word Jafari | Products on the rational normal curve; not about Theorem 1 or the corollaries. |
| C. Lowen, D. G. Zhu, *The additive basis conjecture*, hexagon:2612.03562v1 | Hexagon, word Tarsi | Announcement on additive bases (exponents p−1). Not about the question. |
| Z. Zhou, hexagon:2612.03157v2 | Hexagon, word Tarsi | Already cited in version 1 (exponents p−1). |
| Q. Peng, P. Wu, *The Alon–Jaeger–Tarsi conjecture for primes at least 37*, doi:10.5281/zenodo.25056221, 10 December 2026 | Zenodo | Lemma 4.2 (with the second assertion of Lemma 4.3) gives Kahn's conjecture for n ≤ 4 in characteristic other than 2 and 3, which contains small cases of Corollary 4(1)–(2). Cited. |
| P. Wu, Q. Peng, *Fibre multiplicity and cube ideals in the Alon–Jaeger–Tarsi problem below 37*, doi:10.5281/zenodo.25063292, 11 December 2026 | Zenodo | Theorem 2.1 (proved by exhaustive computation) gives Kahn's conjecture for n = 5 over 𝔽₅ and 𝔽₇ and n = 6 over 𝔽₅. Cited. |
| P. Wu, Q. Peng, *Independent-face cohomology and the Alon–Jaeger–Tarsi conjecture over F₇*, doi:10.5281/zenodo.25417824, 19 December 2026 | Zenodo | Products of linear forms modulo p-th powers (exponents up to p−1); not exponent bounds 1 or 2. Not about the corollaries. |

## 3. Conclusion

Theorem 1, Proposition 2(1), Corollaries 3, 4(1), 4(2), 5 and 6, and the content of Lemmas 7, 9(1)
and 10 are contained in hexagon:2612.05078v1 (20 December 2026), one day before version 1 of
this record; small cases of Corollary 4(1)–(2) are contained in doi:10.5281/zenodo.25056221 and
doi:10.5281/zenodo.25063292. The searches behind version 1 did not cover Hexagon and did not
return the two Zenodo records. No statement of the paper is claimed as new. This log is not a
claim of priority.
