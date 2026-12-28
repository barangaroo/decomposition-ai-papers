# Literature search, 28 December 2026

Question: is there an earlier proof that, for every n and every even convex f on Rⁿ with 0 < ∫e^(−f) < ∞,
the deficit δ = 1 − (4ⁿ/(∫e^(−f) ∫e^(−f*)))^(1/2) bounds the mean midpoint gaps of f and f* linearly (that is,
Δ(f) + Δ(f*) ≤ C_n δ), or bounds linearly the L¹ distances of the two normalized densities to one extremizer and
its conjugate, or the distances of the lifted bodies {(x,s): f(x) − f(0) + |s| ≤ 1} to those of an extremizer?

**Channels.** arXiv, OpenAlex (with Semantic Scholar and Crossref used where OpenAlex limited requests),
works citing the arXiv record 2101.08065 and later works of its first author (both channels fell back to
Crossref keyword matching, so they are keyword searches rather than citation lists), zbMATH Open,
TheoremSearch (theorem statements), Zenodo, DataCite (figshare, ResearchGate and other repositories), the
Hexagon preprint server, the Palomar registry, GitHub (repositories and forks, code and Markdown files,
issues and pull requests, including public trackers of AI-produced mathematics and public result indexes)
and a collection of 230 public Lean and proof repositories. One automated sweep returned 358 hits, and no
channel reported an error.

**Queries.** "linear midpoint deficit functional Mahler"; "Aquila even functional Mahler"; "quantitative inverse
Santalo inequality log concave"; "sharp stability Hanner volume product".

**Direct checks, 28 December 2026.** The automated sweep did not return W. Aquila's manuscript, so the following
were checked by hand.

- The GitHub repository wrenaquila7-sys/papers: the only commit touching
  `papers/new-even-functional-mahler-equality/` is a0085552 (25 December 2026, "New paper: The equality cases of
  the even functional Mahler ..."). The manuscript at that commit still states the question answered here.
- GitHub repository searches for "functional Mahler" and "Mahler inequality", and README searches for
  "functional Mahler": no repository with a stability result for the even functional inequality.
- Zenodo: "functional Mahler" returned two records, J. Chen, doi:10.5281/zenodo.25481790 (21 December 2026),
  and an earlier record of the present author on the equality cases of the general functional Mahler inequality,
  doi:10.5281/zenodo.25183924 (14 December 2026). The searches Mahler AND stability, Mahler AND Hanner, and
  "volume product" AND Hanner returned no record on this question.

**Read by hand.**

- W. Aquila, manuscript of 25 December 2026 (commit a0085552a5614a942a8c3bc10775a4e91c5a45b4): Theorem 1 (equality
  cases), Theorem 2 (the square-root estimate with constant 1536(n+4)⁴), the Remark and question on p. 3, Sections 2
  and 4, Lemma 3. The manuscript states that its estimate does not bound a distance to the extremizers and asks
  whether the first power holds.
- J. Chen, doi:10.5281/zenodo.25481790: equation (3.2) and Remark 4.2 (negative powers; a stability estimate toward
  indicators). It does not treat the exponential weights.
- M. Fradelizi and M. Meyer, Adv. Math. 218 (2008), doi:10.1016/j.aim.2008.03.013: the lifting with a cube on p. 1434
  and the remarks on p. 1437.
- J. Kim, arXiv:1212.2544v1: Main theorem on p. 2 (convex bodies near Hanner polytopes).
- OpenAI, The symmetric Mahler conjecture and its equality cases (22 September 2026): Theorem 1.1 on p. 2.

**Other hits, judged from titles and abstracts.** Works of M. Fradelizi and E. Nakhle on the functional form of
Mahler's conjecture for even log-concave functions in dimension 2 and for even s-concave functions in dimensions 1
and 2; works on transport proofs and transport-entropy forms of functional inverse Santaló and Blaschke–Santaló
inequalities; works on stability of the Prékopa–Leindler inequality; functional John and Löwner conditions; and
surface area and curvature measures of log-concave functions. None states a stability estimate for the even
functional Mahler inequality. Thirteen leads from public GitHub result indexes (on topics such as distance products
in polygons, beta densities and projective products) concern other statements. TheoremSearch and the proof
repositories returned no statement of the estimate.

**Finding.** No earlier proof of a linear bound of the midpoint gaps by δ, of the L¹ bound for the two densities with
one extremizer, or of the two-sided bound for the lifted bodies was found. These searches cannot establish priority;
this is not a claim of priority.
