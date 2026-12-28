# Literature search, 28 December 2026

Question: is there an earlier proof that complete multipartite graphs with at least three parts are Hoffman–London
(the path minimizes the number of homomorphisms from trees of each order), as asked in Problem 6.4 of Galvin,
Marmorino, McMillon, Nir and Redlich (arXiv:2512.23828v1, p. 31), in full or for the cases proved here: at most
four distinct part sizes; three, four, five or six parts; largest part at most a third of the vertices?

**Channels.** arXiv, OpenAlex (with Semantic Scholar and Crossref fallback), works citing arXiv:2512.23828, later
works of its first author, zbMATH Open, TheoremSearch (theorem statements), Zenodo, DataCite (figshare,
ResearchGate and other repositories), the Hexagon preprint server, the Palomar registry, GitHub (repositories,
code, issues and pull requests, including the public trackers the-omega-institute/trureturing and
FlareZ123/sniper) and a collection of about 230 public Lean and proof repositories. The automated sweep returned
559 hits. Two Zenodo queries timed out, and the automated citation channel fell back to keyword matching, so
Zenodo, the citing works and GitHub were also searched directly on the same day (below).

**Queries.** "Hoffman-London complete multipartite"; "Galvin Problem 6.4 Hoffman-London"; "paths minimize
homomorphisms from trees into complete multipartite graphs"; "weighted proper colorings of trees minimized by the
path"; "number of proper colorings of a tree with weighted colours path minimum"; "H-colorings trees complete
multipartite target". By hand: Zenodo for "Hoffman-London", "Hoffman London trees homomorphisms" and "complete
multipartite trees path minimizes"; GitHub issues, pull requests and code for "Hoffman-London", "Hoffman-London
multipartite", "complete multipartite Hoffman", "Problem 6.4 Galvin".

**Read by hand.**

- D. Galvin, P. Marmorino, E. McMillon, J. Nir, A. Redlich, arXiv:2512.23828v1 (only version on 28 December
  2026): Definition 1.3, Observation 2.3 (regular targets), Theorem 2.6 (complete bipartite targets), Section 5
  (targets on at most three vertices), Problem 6.4 and the remark after it (p. 31).
- Works citing arXiv:2512.23828 (OpenAlex, 2 works): S. Gaspers, arXiv:2611.01774 (local search; not about this
  question) and the author's own Zenodo record 10.5281/zenodo.25699339 (a different target). Semantic Scholar
  listed no citing works.
- Zenodo: the only record matching "Hoffman-London" is the author's record 10.5281/zenodo.25699339, on a
  different target graph.
- GitHub: trureturing issue 45990 and pull request 46009 concern Problem 6.2 of the same source; issue 46041
  concerns Problem 4.4 of a different paper (Galvin, McMillon, Nir, Redlich, arXiv:2510.18770v1). None concerns
  Problem 6.4. Code hits for "Hoffman-London" are bibliography files, mirrors of the source and a
  computational sweep of Problem 6.3 (odd paths). FlareZ123/sniper record "complete-bipartite-path-separation"
  concerns path separation numbers, not homomorphism counts.
- A research draft dated 17 December 2026, *Paths minimize every homogeneous two-state partition function on
  trees*, GitHub aadrianvv/kiwi-math-slopdrop, commit bb866af. While it was public it was read during this work
  and found to state the two-state result and its application to complete multipartite graphs with two distinct
  part sizes. On 28 December 2026 the repository returned HTTP 404 (web and API), so it was not reread for the
  paper. It overlaps the case of at most two distinct sizes.
- P. Csikvári, Z. Lin, arXiv:1307.6721v1, Theorem 3.1 (entropy lower bound for homomorphisms from trees), and the
  public note *Perron smoothing along terminal chains in tree–path domination* (GitHub blakestone-x/math, commit
  3455296): both use a Markov-chain representation and treat leaves separately, as in Section 3.2 of the paper.
  Neither treats complete multipartite targets.

**Conclusion.** Apart from the two-state draft (at most two distinct part sizes), no earlier proof of any of the
cases proved here was found. This is not a claim of priority.
