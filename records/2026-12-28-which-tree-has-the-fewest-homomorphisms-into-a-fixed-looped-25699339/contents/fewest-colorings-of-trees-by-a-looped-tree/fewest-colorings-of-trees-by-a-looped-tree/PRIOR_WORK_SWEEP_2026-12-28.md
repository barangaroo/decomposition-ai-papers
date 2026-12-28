# Literature search, 28 December 2026

Question: is there an earlier determination, for H = T̂(400,3,800) of Galvin, McMillon, Nir and Redlich
(arXiv:2510.18770v1), of the tree on n vertices with the fewest homomorphisms into H, or of the largest d_H(n)
such that every tree of diameter at most d_H(n) has at least as many homomorphisms into H as the path
(Problem 4.2 of that paper)?

**Channels.** arXiv, OpenAlex (with Semantic Scholar and Crossref fallback), works citing arXiv:2510.18770 and
arXiv:2512.23828, later works of their first author, zbMATH Open, TheoremSearch (theorem statements), Zenodo,
DataCite (figshare, ResearchGate and other repositories), the Hexagon preprint server, the Palomar registry,
GitHub (repositories, code, issues and pull requests, including public trackers of AI-produced mathematics) and a
collection of about 230 public Lean and proof repositories. Two automated sweeps on 28 December 2026 returned 495
and 726 hits; no channel reported an error. The automated citation channel fell back to keyword matching, so the
citing works were also listed directly: Semantic Scholar lists one work citing arXiv:2510.18770, namely
arXiv:2512.23828; a direct OpenAlex listing on the same day also returned arXiv:2611.01774 (S. Gaspers, on
local search), which does not concern minimizing trees.

**Queries.** "tree with fewest H-colorings"; "minimum number of homomorphisms from a tree into a fixed graph";
"path does not minimize homomorphism count among trees"; "Leontovich target graph minimizing tree";
"diameter threshold trees fewer colorings than the path"; "Galvin McMillon Nir Redlich"; "Leontovich graph
diameter"; "minimizing trees homomorphisms 400 3 800"; "Hoffman London eventual tree minimizers"; "Long paths need
not minimize H-colorings". GitHub code search for "400,3,800" and for "10866".

**Read by hand.**

- D. Galvin, E. McMillon, J. Nir, A. Redlich, arXiv:2510.18770v1: definitions of T(x,y,z) (p. 2), of T̂(x,y,z),
  E_n and the simple two-copy variant (p. 4), Theorem 1.4 (p. 4), and Section 4 (p. 15), which states that the
  minimizing tree for T̂(400,3,800) is open and poses Problem 4.2. Only v1 exists (checked 28 December 2026).
- D. Galvin, P. Marmorino, E. McMillon, J. Nir, A. Redlich, arXiv:2512.23828v1: title and abstract (targets for
  which paths minimize). It does not determine the minimizer for T̂(400,3,800).
- Google DeepMind, formal-papers-2025, Lean formalization of arXiv:2510.18770 at commit 2b76ada
  (StronglyLeontovich.lean, lines 394–481): eigenvalue intervals and the path and single-fork statements behind
  Theorem 1.4. No minimizer statement.
- GitHub repository aadrianvv/kiwi-math-slopdrop at commit bb866af (latest commit checked 28 December 2026):
  research drafts dated 17 December 2026, "Fixed primitive weighted targets: eventual structure of
  homomorphism-minimizing trees" (eventual structure for finite connected nonbipartite weighted targets that are not regular; Section 6 leaves this example
  unevaluated) and "A Perron-root tilt excludes small-diameter and high-degree minimizers" (a logarithmic lower
  bound on d_H(n) for this target; it states that it makes no optimal threshold claim), and the accompanying review
  report. Neither determines the minimizer or d_H(n).
- GitHub repository ou-school-repos/program-nir-turan-predictor, `scripts/leontovich.py`: numerical checks of other
  target graphs and thresholds; no exclusion over all trees.

**Other hits, judged from titles and abstracts.** Records on spectral colourability of graphs, continued fractions,
path counting complexity and long-run mean payoff matched words of the queries but concern other questions. A Zenodo
record matched by author names ("A coefficientwise shift rule for tree class-counting polynomials") has been removed
by Zenodo. Works on colourings of trees, mixing of colourings and Turán numbers of trees returned by the keyword
fallback concern other questions.

**Conclusion.** No earlier determination of the minimizing trees or of d_H(n) for T̂(400,3,800) was found. Indexing
gaps and unpublished work can affect priority; this is not a claim of priority.
