# Prior-work search, 2026-12-24

Question: is any result of the paper already known? In particular: a lower bound n³ for decompositions of ⟨n,n,n⟩ on which an abelian group of symmetries acts transitively; divisibility of the length for transitive factor-permuting cyclic symmetries; lower bounds for decompositions with a single-slot symmetry T(a,I,I) for general n.

## Channels and queries

Queries (in words): "symmetry group of a matrix multiplication decomposition"; "transitive abelian group orbit decomposition matrix multiplication tensor"; "invariant decomposition matrix multiplication tensor cyclic group lower bound"; "isotropy group stabilizer rank decomposition matrix multiplication"; "automorphism group of a bilinear algorithm for matrix multiplication"; "triple product property abelian group n^3"; and three queries on neighbouring questions (skew-symmetric rank of Lie algebra structure tensors; alternating rank of the Cartan 3-form; continuous families of matrix multiplication algorithms).

| Channel | What was searched | Result |
|---|---|---|
| arXiv (API) | the queries above | no hits on the questions |
| OpenAlex, with Semantic Scholar and Crossref fallbacks | the queries; works citing arXiv:2211.06485, arXiv:1508.01110, arXiv:1612.01527, arXiv:1801.00843; later works of their first authors | relevant hits listed below |
| TheoremSearch (theorem statements) | the queries | relevant hits listed below |
| zbMATH Open | the queries | nothing on symmetric decompositions beyond the papers below; some records showed no content for licence reasons |
| Zenodo (REST API and DataCite) | the queries | nothing on the questions (records on the rank of ⟨3,3,3⟩, cross products and other topics) |
| GitHub (repositories, code, pull requests, forks) | the queries | no relevant repository |

No channel failed. The OpenAlex queries were answered through the Semantic Scholar and Crossref fallbacks.

## Relevant hits, read

- Burichenko, arXiv:2211.06485v1, source read: Theorem 2 (over ℂ the symmetry group of a decomposition of ⟨3,3,3⟩ of length ≤ 22 embeds in S_l × S₃), Proposition 5 (eigenblock bound for an element fixing every term), Theorem 8 and Proposition 9 (no symmetry T(a,E,E), a ≠ E, for length ≤ 22). The single-slot argument of the paper extends his; credited. Journal version Mat. Zametki 119:2 (2026) 168–180 (Math. Notes 119:2, 203–213): abstract and first page read; it raises the embedding theorem to length ≤ 23; full text closed until May 2027, so we cannot say whether it states the bound 24 for T(a,E,E) over ℂ.
- Burichenko, Diskr. Mat. 36 (2024) 15–45, full text read (Russian): Theorem 1, the rank of ⟨2,3,3⟩ is 15 over every commutative ring; Section 1 lists r(m,n,1) = mn. Used in Corollary 5. Combined with his 2022 argument this already gives the bound 24 of Corollary 5 over ℂ; the paper says so.
- Burichenko, Diskr. Mat. 37 (2025) (truncated 4×2n matrices): title only; not about symmetric decompositions.
- Cohn and Umans, arXiv:math/0307321v2, source and v2 PDF read: Lemma 3.1 (as printed in the PDF), an abelian group realizing ⟨n,m,p⟩ has at least nmp elements because the product map is injective. Different setting (group algebras); Theorem 1 transfers the mechanism.
- Grochow and Moore, arXiv:1612.01527v2, source read: decompositions as group orbits; for every n a decomposition of length n³ − n + 1 (one orbit of n³ − n terms plus the identity term). No lower bound for transitive abelian actions.
- Grochow and Moore, arXiv:1708.09398v1, source read: Section 1 recalls the Cohn–Umans abelian bound and states that no direct relationship between orbit constructions and the Cohn–Umans approach is known.
- Li, Bao, Zhang, arXiv:2303.09754v2 (Linear Algebra Appl.), source searched (definitions and Theorem 3.14): local dimensions of Brent equations and a bound for automorphism groups of algorithms with a "D-property"; no bound of our kind.
- Chiantini, Ikenmeyer, Landsberg, arXiv:1610.08364v1 (statement of Theorem 6.4 as returned by TheoremSearch): the symmetry group of Strassen's decomposition, from Burichenko; consistent with the case n = 2.
- Moosbauer and Poole (flip graphs with symmetry, 2025), Chokaev (search for symmetric algorithms, 2020), Lysikov and Chokaev (2019): titles only; constructions and searches, no lower bounds of our kind.
- Our earlier record doi:10.5281/zenodo.25569336: ⟨3,3,3⟩ only; eigenblock lemma for prime-order elements, symmetries of prime order ≥ 17 excluded at length ≤ 23. The paper cites it and does not repeat it.

## Verdict

We found no earlier statement of Theorems 1, 2 and 4. Lemma 3 is the orbit computation in the proof of Burichenko's Proposition 9 (n = 3), written for every n. Corollary 5 over ℂ follows from Burichenko's two papers; its other fields and the attainment are added. This is not a claim of priority.
