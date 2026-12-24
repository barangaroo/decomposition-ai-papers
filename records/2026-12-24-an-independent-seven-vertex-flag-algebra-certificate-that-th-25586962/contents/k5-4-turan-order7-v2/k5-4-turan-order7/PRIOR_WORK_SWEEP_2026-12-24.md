# Literature search for version 2, 24 December 2026

Question: upper bounds on the Turán density π(K₅⁽⁴⁾) of the complete 4-uniform hypergraph on five
vertices (equivalently lower bounds on t(5,4) = 1 − π(K₅⁽⁴⁾)), in particular any bound at or below
the bound 0.69888 of this record, and limits of seven-vertex flag-algebra certificates.

## Channels and queries

An automated sweep was run on 24 December 2026 over arXiv, OpenAlex (with Semantic Scholar and
Crossref fallbacks), TheoremSearch, zbMATH Open, Zenodo and public GitHub repositories, with the
queries

- "Turán density K_5^(4)"
- "complete 4-graphs Turán density"
- "t(5,4) Turán"
- "Turán density complete 4-uniform hypergraph on five vertices"
- "flag algebra 4-graph Turán"
- "Turán (5,4)-systems"
- "Turán number T(n,5,4)"
- "pi(K_5^4) upper bound"
- "Giraud construction 11/16"

and, for each of A. Sidorenko, arXiv:2009.12955; K. Markström, doi:10.1016/j.disc.2009.03.035;
and B. Mérola Corrêa's Zenodo record, doi:10.5281/zenodo.23245169: the works citing it and the
first author's later works.

Channels that failed or were weak, and what was done by hand:

- The automated arXiv channel returned no hits for any query. We searched arXiv by hand: the API
  (field searches of abstracts and titles) and the listing search at arxiv.org/search ("Turán
  density K_5^{(4)}", "complete 4-graphs Turán", "Turán density 4-uniform flag algebra",
  "Turán t(5,4)", "Giraud construction Turán 4-graph").
- OpenAlex ran on its Crossref fallback; the citing-work lists it returned are mostly unrelated
  records. The later works of Markström could not be listed (HTTP 429 from the service).
- Zenodo: the automated channel uses relevance ranking. By hand we repeated the queries "K_5^(4)",
  "complete 4-graphs", "Turán density 4-uniform", "t(5,4)", "flag algebra Turán 4-graph",
  "Turán (5,4)" with both relevance and date sorting, and searched the fields title:Turán (the 100
  most recent records), description:"K_5^(4)" and description:"t(5,4)".
- GitHub: repository search for "turan K5 4-uniform" and "turan density K_5", and the commit and
  release history of github.com/brunomerola/turan4-certificates.
- The Hexagon preprint catalogue (hexagonmath.org), searched by hand for "Turán" (39 works); none
  concerns K₅⁽⁴⁾.

## Relevant hits and verdicts

- B. Mérola Corrêa, "Turán densities of complete 4-graphs: certificates, checkers and preprint",
  Zenodo, concept doi:10.5281/zenodo.23245169 (versions 1.0.1 of 8 October 2026,
  doi:10.5281/zenodo.23245170, to 1.1.0 of 23 October 2026, doi:10.5281/zenodo.23605788); repository
  github.com/brunomerola/turan4-certificates (last release v1.1.0, 23 October 2026). States
  π(K₅⁽⁴⁾) < 0.691600 by an exact seven-vertex flag-algebra certificate with separately written
  checkers (Theorem 2(a) of the preprint of 8 October 2026; Theorems 1.1 and 3.5(a) of the edition
  of 23 October 2026), and proves that no plain seven-vertex certificate gives a bound below
  0.6915987 (Theorem 1.5(b) of the later edition). Verdict: earlier and stronger than this record;
  it was missed by the search of version 1. Not rerun by us.
- L. Eriksson, Zenodo doi:10.5281/zenodo.24841251 (4 December 2026, created about four hours after
  version 1 of this record), Theorem 1.1: π(K₅⁽⁴⁾) ≤ 0.70702648. Verdict: later the same day and
  weaker. Not checked by us.
- L. Eriksson, Zenodo doi:10.5281/zenodo.24840621 (4 December 2026): a bound on π of K₅⁽⁴⁾ minus an
  edge. Verdict: a different hypergraph; not relevant to the bound here.
- T. Correia, Zenodo doi:10.5281/zenodo.25276366 (16 December 2026): bounds on the minimum-codegree
  Turán density, γ(K₅⁽⁴⁾) ≤ 429/625 (a different quantity), and (Theorem 2) an exact distribution
  showing that seven-vertex flag squares with a first-order vertex-stationarity condition cannot
  prove π(K₅⁽⁴⁾) < 0.69159; it states that it makes no claim of an improved bound on π. Verdict:
  no bound on π; a limit of the method. Not checked by us.
- C. Xiang, Zenodo doi:10.5281/zenodo.25101126 (12 December 2026): flag-algebra limits for weighted
  3-uniform Turán densities. Verdict: not about K₅⁽⁴⁾.
- A. Sidorenko, arXiv:2009.12955v2 (Discrete Math. 2021, doi:10.1016/j.disc.2021.112544),
  Section 2: π(K₅⁽⁴⁾) ≤ 751/1020 from Markström's T(17,5,4) ≥ 627. Verdict: earlier, weaker.
- The other hits (Turán problems for 3-graphs, tight cycles, the tetrahedron, codegree and
  ℓ₂-norm densities, Turán numbers of graphs, and unrelated records matching the word "Turán") do
  not bound π(K₅⁽⁴⁾).

## Conclusion

The strongest upper bound on π(K₅⁽⁴⁾) we found is Mérola Corrêa's 0.691600 (8 October 2026). We
found no upper bound below it. This is a report of our searches, not a claim of priority.
