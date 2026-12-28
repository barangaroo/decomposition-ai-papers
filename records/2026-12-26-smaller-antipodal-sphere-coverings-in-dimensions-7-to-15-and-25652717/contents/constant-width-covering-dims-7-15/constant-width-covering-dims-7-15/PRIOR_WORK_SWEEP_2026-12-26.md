# Prior-work search, 26 December 2026

Object: origin-symmetric coverings of the sphere $\mathbb{S}^{d-1}$ with covering radius at most $\arccos\sqrt{(d-1)/(2d)}$ (the quantity $w_d$ of Bondarenko, Prymak and Radchenko), and upper bounds on the X-ray number, the illumination number and the covering number by smaller homothets of convex bodies of constant width, in dimensions 7 to 15.

## Channels and queries

Automated search on 26 December 2026 (424 hits, no channel reported an error): arXiv, OpenAlex (with all works citing arXiv:2011.06398 and the works of A. V. Bondarenko since 2021), TheoremSearch (theorem statements), zbMATH Open, Zenodo, DataCite (figshare and other repositories), Hexagon, GitHub repositories, code, issues and pull requests, and lists of results claimed with AI assistance. Queries:

- "Spherical coverings and X-raying convex bodies of constant width"
- "X-ray number convex bodies of constant width"
- "illumination number bodies of constant width"
- "origin-symmetric spherical covering"

By hand on the same day: the arXiv abstract pages of arXiv:2611.16775v1 (Tolmachev) and arXiv:2305.04485 (Glazyrin); a web search for improvements of the Bondarenko–Prymak–Radchenko bounds; the TeX source of arXiv:2011.06398v3 and arXiv:0903.4830v1; and the descriptions and papers of the author's earlier Zenodo records on bodies of constant width and on Borsuk numbers.

## What was found

- Bondarenko, Prymak and Radchenko, Canad. Math. Bull. 65 (2022), arXiv:2011.06398v3, Theorem 1: $w_7 \le 112$, $w_8 \le 240$, $w_9 \le 470$, $w_{10} \le 692$, $w_{11} \le 2024$, $w_{12} \le 3832$, $w_{13} \le 7074$, $w_{14} \le 11132$, $w_{15} \le 16442$. Section 3 states that covering radii for $5 \le n \le 10$ were computed exactly (over $\mathbb{Q}$ or a quadratic field) and otherwise in double-precision floating point; the SageMath code kept commented out in the v3 source uses `RDF` for $n \ge 11$. No later work found improves any of these nine bounds.
- Bezdek and Kiss, Canad. Math. Bull. 52 (2009), arXiv:0903.4830v1: Lemma 3.1 (reduction to antipodal coverings), Lemma 2.2 (Bezdek–Zamfirescu), Lemma 2.4; constructions for $d \le 6$.
- Pullagurla (doi:10.5281/zenodo.25544766) proves $X \le 45$, $I \le 90$ in $\mathbb{R}^7$ and $X \le 106$, $I \le 212$ in $\mathbb{R}^8$ for bodies of constant width, with directions depending on the body (randomly rotated line sets). Does not bound $w_7$, $w_8$ or treat $d \ge 9$.
- Pullagurla (doi:10.5281/zenodo.24877819, version 2) gives bounds on Borsuk numbers; for $14 \le n \le 24$ the same numbers bound the illumination number of bodies of constant width ($4067$ at $n = 14$, $5671$ at $n = 15$), with directions assigned to boundary patches of the body. Its bounds for $n = 6, 11, 12, 13$ concern Borsuk numbers only.
- Pullagurla (doi:10.5281/zenodo.24733815) gives an asymptotic exponential rate only; no bound for a fixed dimension.
- Tolmachev, arXiv:2611.16775v1: Borsuk numbers only (sphere coverings of a different kind); no bounds on $w_d$, X-ray or illumination numbers.
- Glazyrin, arXiv:2305.04485: lower bounds for the illumination number of bodies of constant width.
- Arman, Bondarenko and Prymak, Discrete Comput. Geom. (2024), doi:10.1007/s00454-024-00647-9, construct bodies of constant width with exponentially large illumination number (lower bounds).
- Schramm, Mathematika 35 (1988), explicit upper bound for the illumination number, as reproduced in arXiv:2011.06398v3, eq. (1): larger than the Bondarenko–Prymak–Radchenko bounds for $7 \le d \le 15$.
- Other hits (illumination of other classes of bodies, spherical bodies of constant width, the author's records in dimensions 3, 4, 5, unrelated uses of the words) do not bound $w_d$, $X$ or $I$ for bodies of constant width in dimensions 7 to 15.

## Verdict

We found no earlier proof of the bounds of Theorem 2 on $w_d$ for $7 \le d \le 15$, and no published upper bound on the X-ray or illumination number of bodies of constant width below Corollary 3 for $8 \le d \le 13$. For $d = 7$, $14$, $15$ smaller bounds with body-dependent directions exist (listed above). This is not a claim of priority.
