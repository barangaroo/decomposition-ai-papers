# Literature search log

Date: 23 December 2026. Object searched: partitions of sets of diameter one in four-dimensional space into five parts of smaller diameter, for sets lying close to a two-dimensional plane, for sets containing an equilateral triangle of side one, for thin sets (slabs, cylinders), and covers of planar sets of diameter one by five sets of smaller diameter.

## Queries

1. Borsuk partition of sets close to a two-dimensional plane in four-space
2. set of diameter one in four dimensions near a plane partitioned into five parts of smaller diameter
3. Borsuk problem dimension four equilateral triangle five parts
4. covering planar sets of diameter one by five sets of smaller diameter
5. Borsuk partition thin sets slab cylinder

Key papers whose citing works were listed: arXiv:2210.12394 (Tolmachev, Protasov, Voronov), arXiv:2611.17375 (Chalmers), arXiv:2611.16775 (Tolmachev).

## Channels

| Channel | Outcome |
|---|---|
| arXiv API, queries 1–5 | failed (HTTP 429, rate limited) on 23 December 2026 |
| arXiv, by hand | read the arXiv search listing for "Borsuk" (all fields, newest first) from December 2026 back to September 2026: 38 entries; none concerns sets near a plane, thin sets or sets containing an equilateral triangle in dimension four |
| OpenAlex with Crossref and Semantic Scholar fallback, queries 1–5 | answered; no relevant hit |
| Citers of arXiv:2210.12394 | 11 works listed (Tolmachev 2611.16775; Voronov 2610.28828; Dumitrescu and Lángi 2610.24803; Tolmachev and Voronov 2605.19068; Bikeev and Raigorodskii 2508.14578 and its journal versions; Protasov, Tolmachev and Voronov on the flat torus; Zhang, Meng and Wu on Banach–Mazur distance; Bikeev 2023 on circumradius). Titles screened; none concerns sets near a plane in four dimensions |
| Citers of arXiv:2611.17375 and arXiv:2611.16775 | Xiang (Zenodo 25246006/25246007, circumradius conditions; different hypothesis), Petkov (dimensions six and eight), Chen (dimension seven) |
| TheoremSearch, queries 1–5 | answered; no relevant theorem statement |
| zbMATH Open | queries 1, 4, 5 answered with no relevant hit; queries 2 and 3 failed (HTTP 502); a manual query through the website was refused (HTTP 403) |
| Zenodo, queries 1–5 | answered. Relevant records: Xiang, doi:10.5281/zenodo.25246007 (five parts for squared circumradius at most 0.30922 or at least 0.36635); Yu, doi:10.5281/zenodo.24773425 and 24700352 (large circumradius); Yu, doi:10.5281/zenodo.25021397 (sets containing a near-regular simplex); Yu, doi:10.5281/zenodo.24991947 (working files; the files of this record are restricted and could not be read, so its content is unchecked). None of the readable records assumes closeness to a plane |
| GitHub repositories, forks and Lean repositories, queries 1–5 | answered; general collections of AI-assisted results were listed by keyword, none with a statement about sets near a plane |
| Web search | the results were the papers and records above |
| Public notes on the four-dimensional problem, GitHub repository Sager611/riemann, folder Borsuk, commit 56a9a3bf7212b8e417a60d2425806fe45167efa5 | read LEDGER.md, NOGO.md, PROGRESS.md, TREE.md and dims/n4.md in full. They treat contact configurations at circumradius 1/3, 0.369 and 3/8, finite spherical sets, a lens with four regular tetrahedral contacts and slabs about a hyperplane, and the radius window after Xiang's record. No statement assumes that the set lies close to a two-plane, and the case of three equilateral contacts at squared circumradius at most 1/3 is listed there as open. Different hypotheses from ours |
| Earlier record of the same author, doi:10.5281/zenodo.24829824 | five parts for squared circumradius at most 773/2500 and for sets in a cylinder about a line with squared circumradius 3/8; Theorem 4 bounds the circumradius of sets near a flat. No statement for sets near a two-plane |

## Source of the planar value 0.5953

Table 1 of arXiv:2210.12394v1 lists 0.5953 as a previously known upper bound without naming its source. The source is reference 19 of that paper: A. D. Tolmachev and D. S. Protasov, O pokrytii ploskikh mnozhestv, Doklady RAN. Matematika, Informatika, Protsessy Upravleniya 499 (2021) 44–48, doi:10.31857/S2686954321040147 (open access on mathnet.ru, paper danma188; read on 23 December 2026); English translation Covering planar sets, Doklady Mathematics 104 (2021) 196–199, doi:10.1134/S1064562421040141 (metadata of both confirmed on Crossref). Table 1 of the Russian original, row n = 5, gives the lower bound 0.5877, the old upper bound 0.6020 and the new upper bound 0.5953, with the universal covering system Ω6,2, Ω6,1.1, Ω6,1.2.1, Ω6,1.2.2, Ω6,1.2.3 (drawn in its Fig. 1); its reference 18 is github.com/Vosatorp/Partitions. That repository (last push 2 April 2021) has partitions only for four sets (files d5_omega6_{2,11,121,123}.json); there is no file for Ω6,1.2.2 and the paper gives no coordinates for it. From Fig. 1 alone, Ω6,1.2.2 has straight cuts at two opposite vertices and single tilted cuts at the other four, unlike the extra case of Lemma 6.

## Verdict

No earlier statement found of Theorem 2 (unit triangle in the closure, within 11/25 of its plane), of Propositions 3 and 4 (hexagon times disc), or of Theorem 1 as stated. Theorem 1 is an immediate consequence of the planar constant 0.5953 listed as previously known in Table 1 of arXiv:2210.12394v1, and is credited as such. A search that finds nothing does not show that a result is new; this is not a claim of priority.

## Files read for the reconstruction of the planar bound

SHA-256 of the files of https://github.com/Vosatorp/Partitions read on 22 December 2026 (original bytes):

    c03bc66aa2b0e82605310f5599f3dd6108ee29acbdff1a8c78ad0ab2a69a249f  d5_omega6_11.json
    ccc7c24a8b79896e8bc33da49395d72b1a6be6e26f7fc338d00c1c73252c5f64  d5_omega6_121.json
    538ac1198d3b5ded5998fcbf2e4c568e016cefa08949a87cca248bcba9c2f3f9  d5_omega6_123.json
    ce2e24a9bd7d3093d1e98ba7f7a6bf5184534dac22b2d07553855cc855ae1675  d5_omega6_2.json
    9ec6d627f841cc085c550807059449ae7b6522ee08443bb3a404856dcebcf690  README.md
    745573d37536a5d5843524fac6967d5a2a33a9508d469a8e172d021230743543  check.py
