# Which tables of mapping degrees occur between closed manifolds? Program-listed tables occur exactly when they obey the constant-map, identity and composition conditions

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25713830.svg)](https://doi.org/10.5281/zenodo.25713830)

- **Read:** [composition-closed-tables-of-mapping-degrees.pdf](composition-closed-tables-of-mapping-degrees.pdf) · [web page](https://decomposition.ai/papers/composition-closed-tables-of-mapping-degrees/) · [Zenodo record](https://zenodo.org/records/25713830)
- **Cite:** [doi:10.5281/zenodo.25713830](https://doi.org/10.5281/zenodo.25713830) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Topology · Manifold Topology
- **Keywords:** mapping degree, degree of a map, self-maps of manifolds, realization problem, computably enumerable sets, multiplicative monoids, regular languages, malnormal subgroups, group algebras, permutation modules

## Abstract

For closed connected oriented manifolds $M,N$ of the same positive dimension let $D(M,N)$ be the set of degrees of all continuous maps $M\to N$. Constant maps, identities and composition force $0\in S_{ij}$, $1\in S_{ii}$ and $S_{ij}S_{jk}\subseteq S_{ik}$ for the table $S_{ij}=D(M_i,M_j)$, and every entry is computably enumerable by Löh and Uschold. We prove that these conditions (including the separate requirement $0\in S_{ij}$) are also sufficient for finite tables of computably enumerable sets: there are smooth closed connected oriented manifolds $M_i$ of dimension 17, or of any dimension $n\ge17$ with $n\equiv1\bmod4$, with $D(M_i,M_j)=S_{ij}$ for all ordered pairs simultaneously, all with the same fundamental group and integral homology groups. The same holds for countable tables listed by one program. For arbitrary countable tables we give the exact criterion, $0\in S_{ij}$ together with a condition on computably enumerable families of regular languages that we prove for tables over any computable monoid, and a halting-problem example showing that decidability of each entry does not suffice when the diagonal sets differ. One countable list of manifolds contains every realizable table as a sublist. Preprint, not peer reviewed.

**Consequences.** In each of these dimensions: one source manifold $M_0$ has the sets $D(M_0,N)$ equal to all computably enumerable sets containing 0; one sequence of targets $N_1,N_2,\dots$ admits, for every finite tuple of such sets, one source $M$ with $D(M,N_i)=A_i$; and every computably enumerable multiplicative submonoid of $\mathbb Z$ containing 0 is the set of self-map degrees of a closed manifold. These answer, for closed connected oriented manifolds of these dimensions, Questions 11.4, 11.7 and the first part of Question 11.6 of D. Ganz (Hexagon 2612.04005v1). The second part of Question 11.6, on compatible tuples of maps, is not treated.

**Background.** Neofytidis, Sun, Tian, Wang and Wang (Proc. Amer. Math. Soc., arXiv:2303.11922) state the realization problems for pairs and for self-maps and show that multiplicative closure with $0,1$ does not suffice. Löh and Uschold (arXiv:2202.03159) proved that degree sets are computably enumerable. Ganz (Hexagon 2612.04005v1) gave one aspherical 9-manifold target whose degree sets from all sources are exactly the computably enumerable sets containing 0. Ercan (Hexagon 2612.08436v1) realized $D(X)=\{0\}\cup(H\cap\mathbb Z)$ for computably enumerable subgroups $H$ of the nonzero rationals, sets closed under integral quotients, and the degrees between cyclic covers of one such manifold. Costoya, Muñoz and Viruel (arXiv:2301.13719) realized every finite set containing zero, and Costoya, Muñoz, Valverde-Morales and Viruel (arXiv:2607.27993) sets built from additive monoids, as single degree sets. We found no earlier proof of the table theorem, of the regular-language criterion or of the three consequences in a dated search (arXiv, OpenAlex attempted for citing and later works with Crossref keyword candidates and Semantic Scholar where it was rate limited, TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub, searched 28 December 2026). This is not a claim of priority.

**Method.** Two integral $2\times2$ matrices of determinant 5 encode the edges of a countable directed graph so that one integrality test on one row accepts exactly the products along directed paths, in any group of labels; every inverse letter left after cancellation adds a factor 5 to a denominator. The test is kept in one finite complex through malnormal embeddings (Wagner, arXiv:2404.00841), the finite idempotent diagrams and unit groups of group algebras of OpenAI's preprint on a universal group of type $F_\infty$, and the complete Hopfian groups of Bridson and Short (doi:10.1017/S0004972723001442). Split maps come from odd covers and a Moore space, and are placed on closed manifolds by thickening, doubling and gluing to $(T^m\#T^m\#\mathbb CP^{m/2})\times S^1$, where $m=n-1$. For the converse, a nonzero-degree map between two of the constructed manifolds lifts to their universal covers with degree $\pm1$, and this lift (the map itself need not be) is onto on fourth homology with $\mathbb F_2$ coefficients, and one character with values in $\overline{\mathbb F}_2^{\times}$ on a group of rational translations gives one functional that annihilates every translate of every sum over a finite forbidden orbit, while the identity coset has value 1. The circle-cover and permutation-module method follows Ercan; realizing a split map on a finite complex and transferring it to the double of a regular neighbourhood follows Henriksson (doi:10.5281/zenodo.24571309) and a later research note on Hopf's degree-one problem.

**Verification.** Five standard-library Python programs run in under 30 seconds on an Apple Silicon Mac. Two independently written programs check the path encoding on 42,129 cases, and the second of them also checks the exact denominators on 39,365 reduced words; two more check the one-vertex extension test of the regular-language criterion on 163,840 finite proposals by two methods; a stress file makes four deliberately wrong versions fail and checks that every program refuses to run without assertions. The programs check finite instances only.

**Scope and limits.** The realization is proved in dimensions $n\ge17$ with $n\equiv1\bmod4$; no least dimension is determined. Only the sets of degrees are prescribed, not homotopy classes or relations among maps. The proofs are on paper and were checked by AI referees and the author, not by peer review, and are not formalized. Two cited works were read in abstract only.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [composition-closed-tables-of-mapping-degrees.zip](composition-closed-tables-of-mapping-degrees.zip) | 408,871 | `5cd1b675201f667b726ae22cfea3cb0b` |
| [composition-closed-tables-of-mapping-degrees.pdf](composition-closed-tables-of-mapping-degrees.pdf) | 249,168 | `2c65a4313072f7bccbb7d7fbce023572` |

## How to cite

```bibtex
@misc{pullagurla_composition_closed_tables_of_mapping_degrees,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Which tables of mapping degrees occur between closed manifolds? Program-listed tables occur exactly when they obey the constant-map, identity and composition conditions},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25713830},
  url          = {https://doi.org/10.5281/zenodo.25713830}
}
```
