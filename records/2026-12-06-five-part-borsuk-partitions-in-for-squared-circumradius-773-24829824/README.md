# Five-part Borsuk partitions in ℝ⁴ for squared circumradius ≤ 773/2500, and further five-part criteria (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829824.svg)](https://doi.org/10.5281/zenodo.24829824)

- **Read:** [borsuk-4d-low-radius.pdf](borsuk-4d-low-radius.pdf) · [web page](https://decomposition.ai/papers/borsuk-4d-low-radius/) · [Zenodo record](https://zenodo.org/records/24829824)
- **Cite:** [doi:10.5281/zenodo.24829824](https://doi.org/10.5281/zenodo.24829824) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** Borsuk's partition problem, four dimensions, circumradius, regular simplex cones, Jung's theorem, topological chromatic number, exact certificate, computer-assisted proof

## Abstract

We prove that every bounded set $K \subset \mathbb{R}^4$ of diameter $1$ that lies in a closed ball of squared radius $r \le 773/2500 = 0.3092$ can be partitioned into $5$ sets of diameter strictly less than $1$ (Theorem 1, computer-assisted). We also prove five-part partitions for further classes of diameter-$1$ sets in $\mathbb{R}^4$, each under its own extra hypothesis, and two auxiliary sharp inequalities. Sets with $773/2500 < r \le 2/5$ are not covered in general, and whether $b_4 = 5$ remains open. Preprint, not peer reviewed. This record: Zenodo record 24829824.

**Results.**

- Theorem 1: five parts whenever $R(K)^2 \le 773/2500$.

- Theorem 4 (proof): a compact set of diameter $D$ within distance $\rho$ of a $k$-flat $L$ has $(k+1)R^2 + \mathrm{dist}(c,L)^2 \le \rho^2 + kD^2/2$; so a diameter-$1$ set in a cylinder of radius $1/2$ has $R^2 \le 3/8$, sharp, with a description of the equality case. Theorem 5 (two independent programs): in $\mathbb{R}^4$ every such set with $R^2 = 3/8$ is covered by five balls of squared radius at most $24999/100000$; Corollary 6 extends this to $R^2 \ge 3/8 - \varepsilon$ with $\varepsilon$ not explicit.

- Theorem 7 (two programs): every diameter-$1$ set containing the ten edge midpoints of a regular $4$-simplex (scaled to diameter $1$), or meeting their $1/100$-neighbourhoods, has five parts; the intersection of the ten unit balls splits into five sets of diameter $< 39/40$.

- Corollary 8 (of Theorem 11, with a second, separate proof): five parts when the circumsphere carries five contacts forming a regular $4$-simplex and $R^2 \ge 8/25$.

- Theorem 10 (one archived program): five parts when the closed convex hull contains five points whose ten distances lie in one of twelve tabulated intervals, for example all at least $0.947$. Theorem 11: five parts when the closed convex hull contains a regular $4$-simplex of edge at least $12649\sqrt2/20000 \approx 0.89443$.

- Theorem 12 (proof, by the method of Bárány's proof of Schütte's theorem): if $G$ has no $\mathbb{Z}_2$-map from its box complex to $S^4$ (for example, a topologically $6$-chromatic Kneser, Schrijver or generalized Mycielski graph), every placement of $G$ in $\mathbb{R}^4$ with all distances at most $1$ has an edge of length at most $\sqrt{2/3}$; sharp.

- Proposition 13 (proof; attainment checked exactly for $n \le 8$): the sharp maximum of the third-largest squared radius of the smallest enclosing ball after deleting one of $n$ points of diameter at most $1$ in a ball of squared radius $r$.

**Background.** For all bounded sets in $\mathbb{R}^4$ the best published bound is $b_4 \le 6$ (Chalmers, arXiv:2611.17375; Tolmachev, arXiv:2611.16775), after $b_4 \le 7$ (Arman, Bondarenko, Prymak and Radchenko, arXiv:2610.39078) and $b_4 \le 8$ (Tolmachev and Voronov, arXiv:2605.19068). At small circumradius those papers give six or seven parts; a fixed regular-simplex cone partition gives five parts when $r < 3/10$ (Remark 1 of the paper). Five-part results for large $r$ have been posted as unreviewed Zenodo records by Yu and by Garman, and the ProofAtlas problem page lists a source-reported result for $r \ge 303/800$; Khalimonchik (unreviewed Zenodo record) treats convex bodies symmetric about a hyperplane. The contact-covariance bound in Theorem 4 is Lemma 6 of arXiv:2610.39078v1 (five contacts in $\mathbb{R}^4$), proved here for any number of contacts. We searched arXiv, Zenodo, Semantic Scholar citers of arXiv:2610.39078, arXiv:2611.17375 and arXiv:2611.16775 (all already cited; OpenAlex reports 2, 1 and 2 citing works but refused to list them because of its API limit, 4 to 6 December 2026) and the web on 4 and 5 December 2026 and found no earlier proof of these statements; this is not a claim of priority.

**Method.** For Theorem 1 the partition is a regular-simplex cone partition in an orientation $g \in \mathrm{SO}(4)$; the bad orientations have Haar measure less than $1$, by a three-phase exclusion along one-parameter rotation fibres. The required finite inequality over a $12$-dimensional box is certified by an exact-integer tree with $61{,}003$ nodes, $2{,}406$ leaves carrying a $17\times17$ positive-definite matrix, and $21{,}790{,}110$ three-dimensional interval leaves. Theorems 5, 7, 10 and 11 and Corollary 8 reduce to finite covering or polytope statements, which are checked by exact integer or rational subdivision and vertex enumeration.

**Verification.** Run `bash verify/run_all.sh --symbolic` (Part I) and `bash supplement/run_supplement.sh` (Part II) in the archive. Three separately written verifiers accept the Part I certificate, and all mutated and tampered certificates are rejected. For Part II, Theorems 5 and 7, both cases of the second proof of Corollary 8, Lemma 9 and the inner region of Theorem 11 are each checked by two separately written programs; Theorem 10 and the outer region of Theorem 11 by one archived program each; four mutation tests are rejected. The geometric reductions, Theorems 4 and 12 and Proposition 13 are proved in the paper and are not formalised.

**Scope and limits.** Not covered: general sets with $773/2500 < r \le 2/5$. Theorems 5 to 11 and Corollaries 6 and 8 need their stated extra hypotheses. The geometric reductions have been checked by internal reviewers, not by outside experts. Borsuk (1933), Jung (1901), Lassak (1982), Kahn and Kalai (1993), Schütte (1963) and arXiv:2605.19068 are cited for their main results and were not read. All code is the author's (MIT licence).

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [borsuk-4d-low-radius-v1.zip](borsuk-4d-low-radius-v1.zip) | 2,979,291 | `20188b677b084b450ee5005755d059ad` |
| [borsuk-4d-low-radius.pdf](borsuk-4d-low-radius.pdf) | 172,301 | `e8aab965bed6956e2eea6538add3a466` |

## How to cite

```bibtex
@misc{pullagurla_borsuk_4d_low_radius,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Five-part Borsuk partitions in ℝ⁴ for squared circumradius ≤ 773/2500, and further five-part criteria (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829824},
  url          = {https://doi.org/10.5281/zenodo.24829824}
}
```
