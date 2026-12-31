# Smaller antipodal sphere coverings in dimensions 7 to 15, and fewer fixed lines that X-ray every body of constant width (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25652717.svg)](https://doi.org/10.5281/zenodo.25652717)

- **Read:** [constant-width-covering-dims-7-15.pdf](constant-width-covering-dims-7-15.pdf) · [web page](https://decomposition.ai/papers/constant-width-covering-dims-7-15/) · [Zenodo record](https://zenodo.org/records/25652717)
- **Cite:** [doi:10.5281/zenodo.25652717](https://doi.org/10.5281/zenodo.25652717) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** bodies of constant width, X-ray number, illumination number, homothetic covering, spherical covering, covering radius, polar polytope, exact rational certificate, computer-assisted proof

## Abstract

Let $w_d$ be the smallest size of an origin-symmetric finite set $A \subset \mathbb{S}^{d-1}$ with spherical covering radius at most $\arccos\sqrt{(d-1)/(2d)}$. We prove $w_7 \le 98$, $w_8 \le 200$, $w_9 \le 330$, $w_{10} \le 524$, $w_{11} \le 990$, $w_{12} \le 2094$, $w_{13} \le 3510$, $w_{14} \le 8556$, $w_{15} \le 14620$ (Theorem 2). Consequently every convex body of constant width in $\mathbb{R}^d$, $d = 7, \dots, 15$, is X-rayed by one fixed set of $49, 100, 165, 262, 495, 1047, 1755, 4278, 7310$ lines and illuminated by $98, 200, 330, 524, 990, 2094, 3510, 8556, 14620$ directions, respectively, independent of the body (Corollary 3); since illumination and covering by smaller homothets are equivalent, the same numbers bound the covering number by smaller homothets. Computer-assisted, with exact rational certificates in all nine dimensions; preprint, not peer reviewed.

**Background.** By Lemma 3.1 of Bezdek and Kiss (Canad. Math. Bull. 52 (2009)), an origin-symmetric covering as above gives $X(W) \le |A|/2$ for every body $W$ of constant width. Bondarenko, Prymak and Radchenko (Canad. Math. Bull. 65 (2022), arXiv:2011.06398v3, Theorem 1) proved $w_d \le$ $112, 240, 470, 692, 2024, 3832, 7074, 11132, 16442$ for $d = 7, \dots, 15$, computing exactly for $d \le 10$ and in double-precision floating point for $d \ge 11$ (their Section 3). For $d = 8, \dots, 13$ the X-ray bounds $100, 165, 262, 495, 1047, 1755$ and the illumination bounds $200, 330, 524, 990, 2094, 3510$ are smaller than every upper bound for bodies of constant width that we found, including bounds with body-dependent directions. For $d = 7$, $14$, $15$ smaller body-dependent bounds exist in our earlier records ($X \le 45$, $I \le 90$ in $\mathbb{R}^7$, doi:10.5281/zenodo.25544766; $I \le 4067$ and $I \le 5671$ in $\mathbb{R}^{14}$, $\mathbb{R}^{15}$, doi:10.5281/zenodo.24877819); there the improvement is in $w_d$ and in line sets that work for all bodies at once. A dated search on 26 December 2026 (arXiv, OpenAlex with all works citing arXiv:2011.06398, TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub, the web) found no earlier proof of these bounds; this is not a claim of priority.

**Method.** Following Bondarenko, Prymak and Radchenko, the covering radius is read off the polar polytope on a Weyl chamber. Each set is a union of a few orbits of integer vectors under coordinate permutations and sign change; a rearrangement argument reduces each orbit to two inequalities on the chamber, rounding norms up gives a rational outer polytope with at most 27 inequalities, and two Farkas vectors certify boundedness. A vertex list is certified complete by a closed-neighbour criterion that needs no vertex-enumeration program. Because each covering radius is strictly below the threshold, the antipodal pairs give one line set that X-rays every body of constant width (Lemma 6).

**Verification.** `python3 verifier_exact.py --stress` (standard library, exact rationals: 10,705 vertices, 144,770 directed edges), `verifier_independent.py` (vertex enumeration with `lrs` and `normaliz`), `verify_cleanroom.py` (separately written, integer Bareiss elimination, all 30,922 points listed) and `stress.py` (exact two-sided bracket for the covering radius, each of the 46 orbits needed, random-direction sanity check) reject 22 corrupted inputs, refuse `python3 -O` and run in under five minutes in total on Apple Silicon. They check every finite statement of Theorem 2, not the prose proofs.

**Scope and limits.** Dimensions $d \le 6$ and $d \ge 16$ are not treated; no optimality is claimed. The proofs of the lemmas and theorems are on paper, checked by AI referees, not peer reviewed. Lemma 6 uses the facts from which Bezdek and Kiss derive their Lemma 3.1 (the spherical Jung theorem and the Bezdek–Zamfirescu lemma are used as cited there); the equivalence of illumination and homothetic covering is used as stated in Bezdek and Khan's survey (arXiv:1602.06040v2, Section 1). Code MIT, text and data CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [constant-width-covering-dims-7-15.zip](constant-width-covering-dims-7-15.zip) | 460,544 | `8907eac519d5d1f891b8651b45ce5c7b` |
| [constant-width-covering-dims-7-15.pdf](constant-width-covering-dims-7-15.pdf) | 147,812 | `69b80a671455b764b915192f6331b541` |

## How to cite

```bibtex
@misc{pullagurla_constant_width_covering_dims_7_15,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Smaller antipodal sphere coverings in dimensions 7 to 15, and fewer fixed lines that X-ray every body of constant width (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25652717},
  url          = {https://doi.org/10.5281/zenodo.25652717}
}
```
