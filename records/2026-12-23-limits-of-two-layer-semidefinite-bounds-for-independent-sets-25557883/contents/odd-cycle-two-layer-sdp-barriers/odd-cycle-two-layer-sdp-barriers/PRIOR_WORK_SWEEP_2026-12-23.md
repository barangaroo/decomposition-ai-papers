# Search for earlier work, 23 December 2026

This is the public summary of the literature search for the paper *Limits of two-layer semidefinite bounds for independent sets in strong powers of the 7-cycle, with exact tests for the 9-cycle*. It lists the queries, the sources searched, the hits that were read and how each relates to the paper. Unrelated hits returned by the search engines (for example, papers on fuzzy graphs or on battery management that matched single words) are not listed.

## Queries (23 December 2026)

1. independence number strong power seven-cycle upper bound C7^4
2. Shannon capacity odd cycle semidefinite programming upper bound strong product
3. independence number strong product nine-cycle C9 fourth fifth power upper bound
4. Lovasz theta strengthening local slice constraints strong powers of cycles
5. alpha(C_7^4) <= 115

Citation searches: works citing Bohman, Holzman and Natarajan (doi:10.37236/2598) and works citing Buys, Polak and Zuiddam (arXiv:2607.29681), and later works by the first authors of both.

## Sources searched

| Source | Result |
|---|---|
| arXiv (API) | searched for all five queries |
| OpenAlex | searched for all five queries and for the citation searches above |
| TheoremSearch (theorem statements) | searched for all five queries |
| Zenodo | searched for all five queries; additional direct searches for "seven-cycle", "Shannon capacity" and "independence number strong product" |
| GitHub (public repositories, forks, Lean repositories) | searched for all five queries |
| zbMATH Open | **failed**: every query timed out or returned a proxy error; not covered |

## Hits read, and how they relate

| Work | What it contains | Relation to this paper |
|---|---|---|
| Anonymous, Zenodo doi:10.5281/zenodo.23160075 (5 Oct 2026, unrefereed) | claims computer-assisted proofs of α(C₇^⊠4) ≤ 112 and α(C₇^⊠5) ≤ 392; states that a specified degree-three relaxation cannot exclude sizes 109–112 | strongest claimed upper bounds for C₇^⊠4, C₇^⊠5; cited; not checked by us |
| Bohman, Holzman, Natarajan, Electron. J. Combin. 2013, doi:10.37236/2598 | α(C₉^⊠3) = 81 attributed to Hales and Baumert et al. (p. 3); unpublished α(C₉^⊠4) ≤ 350 (p. 4) | read pp. 2–4; cited |
| Lovász 1979; Hales 1973; Baumert et al. 1971 | theta function; projection bound; exact cubes | classical baselines; cited |
| Vesel–Žerovnik 2002; Mathew–Östergård 2017; Polak–Schrijver 2019; four 2026 arXiv preprints; Zenodo records by Abdul-Hadi (doi:10.5281/zenodo.25300144) and Allard (doi:10.5281/zenodo.24722101) | lower bounds on α(C₇^⊠n) and Θ(C₇) | lower bounds only; the paper notes that lower bounds have been raised and do not concern the upper bounds studied |
| Badalyan–Markosyan 2013; Jurkiewicz–Kubale–Ocetkiewicz 2015; Vesel 1998 | independence numbers of strong products of cycles and cycle powers | screened by title and abstract: other graphs (cycle powers, small products); not about the instances studied here |
| Bi and Tang 2019 (conic programming bounds on Shannon capacity); Polak 2020 thesis (arXiv:2005.02945) | general strengthenings of the theta function | screened by title and abstract: general methods, not applied to the two-layer construction |
| Zenodo record on tensor ranks and minrank with odd-cycle barriers (doi:10.5281/zenodo.25173074) | algebraic (rank-type) bounds | screened by title and abstract: rank-type methods, not this relaxation |

No earlier formulation of the colored two-layer relaxation was found, and no earlier statement of the barriers in Theorems 3–6.

## Added after review (23 December 2026)

An independent referee of the first draft found three relevant works that the search above had missed. They were read as stated and are cited in the paper:

| Work | What it contains | Relation to this paper |
|---|---|---|
| S. Polak, *Semidefinite programming bounds for Lee codes*, Discrete Math. 342 (2019), doi:10.1016/j.disc.2019.05.019, arXiv:1810.05066 (Section 4 and Table 2 read, arXiv v2) | a semidefinite bound from triples of codewords; for C₇^⊠n, n = 3, 4, 5 it gives 35.128, 119.537, 401.908 (pair bound 36.517, 121.152, 401.943); no new upper bound | closest earlier semidefinite bounds on the same graphs; compared in Section 1 |
| P. Wu and Q. Peng, Zenodo doi:10.5281/zenodo.24621250 (28 Nov 2026, v1.1.0, unrefereed; abstract read) | claims computer-assisted proofs of α(C₇^⊠4) ≤ 112 and α(C₇^⊠5) ≤ 392 | second record of the same claimed bounds; cited |
| S. Uthkarsha, Zenodo doi:10.5281/zenodo.25055228 (10 Dec 2026; abstract read) | a profile attaining the Lovász pair-relaxation bound on C₇^⊠4 and a certificate that three-point constraints obstruct equality there | related relaxation study; cited |

The search statement in the paper says that the first search missed these three works.
