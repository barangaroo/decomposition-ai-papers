# Four-dimensional sets of diameter one with squared circumradius between 0.3655 and 0.3665 split into five pieces of smaller diameter (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25596676.svg)](https://doi.org/10.5281/zenodo.25596676)

- **Read:** [borsuk-4d-circumradius-band.pdf](borsuk-4d-circumradius-band.pdf) · [web page](https://decomposition.ai/papers/borsuk-4d-circumradius-band/) · [Zenodo record](https://zenodo.org/records/25596676)
- **Cite:** [doi:10.5281/zenodo.25596676](https://doi.org/10.5281/zenodo.25596676) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** Borsuk problem, partition into sets of smaller diameter, four-dimensional Euclidean space, circumradius, computer-assisted proof, exact certificate

## Abstract

Let $K\subset\mathbb{R}^4$ have diameter $1$ and let $r$ be the squared radius of the smallest ball containing $K$. We prove, by an exact computer-assisted argument, that if $731/2000\le r\le 733/2000$ then $K$ is a union of at most five sets of squared diameter less than $0.999998$. Together with Xiang's theorem that five pieces suffice for $r\ge 7327/20000$ (Hexagon preprint 2612.02070v1, doi:10.5281/zenodo.25246007, Theorem 1.1; not peer reviewed), on which this corollary is conditional, five pieces suffice for every $r\ge 0.3655$. Borsuk's problem in dimension four remains open, and so does the window $0.30922<r<0.3655$. Preprint, not peer reviewed.

**Background.** Chalmers (arXiv:2611.17375v1, Theorem 1) and Tolmachev (arXiv:2611.16775v1), both preprints, proved that six pieces always suffice in $\mathbb{R}^4$. Five pieces are known for $r\le 773/2500$ (doi:10.5281/zenodo.24829824), $r\le 0.30922$ and $r\ge 0.36635$ (Xiang), and $r\ge0.373$ (Peng and Wu, doi:10.5281/zenodo.24895333 and version 3.1.0 of their code release). Xiang also shows that his ordered rule, applied to the whole contact lens, cannot reach $r=0.3655$. Searches on 24 December 2026 covered arXiv, OpenAlex and Semantic Scholar citers, TheoremSearch, zbMATH Open, Zenodo, GitHub repositories and code, the Hexagon repository, public notes on the four-dimensional problem on GitHub, and the web. We found no earlier statement of five pieces for all sets with $0.3655\le r<0.36635$. This is not a claim of priority.

**Method.** We follow Xiang's reduction: delete a contact point of least weight, bound its height by an inverse Gram estimate, place the other four contacts in the polar frame of Peng and Wu, and enclose a matrix series to sixth order. We add a sharper bound on the deficit mass of the retained contacts (a small linear program with explicit dual certificates), monotone bounds on the height of the omitted contact, and a cut that uses the width of the set itself: either the set lies on one side of a tilted plane, or a witness point fixes a distinguished label and gives three further linear cuts. The certificate has 107 parameter boxes, 26 of them with this tilted rule.

**Verification.** From the unpacked directory run `cd verify; python3 replay.py a`, `python3 replay.py b` and `python3 replay.py stress` (Python 3.10 or later with assertions, a C++17 compiler). Two exact programs derive every cut separately, one by double description with 128/256-bit integers and one by reconstructing vertices from plane triples, and check 424 chamber comparisons; their largest squared diameter bounds are $0.999986916$ and $0.999997485$, rounded. Both reject 23 corrupted certificates. Together the runs took about one minute on an Apple M5 Max. The programs check finite inequalities only; the geometric reductions are proved in the paper.

**Scope and limits.** The band has width $1/1000$ and the rule is not optimized. Some verification routines are adapted from Xiang's MIT-licensed code. The proofs on paper were checked by AI systems and have not been peer reviewed. The code is MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [borsuk-4d-circumradius-band.zip](borsuk-4d-circumradius-band.zip) | 173,741 | `a56366fedc605b2e3ac3063403829482` |
| [borsuk-4d-circumradius-band.pdf](borsuk-4d-circumradius-band.pdf) | 110,157 | `ffc21314273988901aa1ad77e1f60669` |

## How to cite

```bibtex
@misc{pullagurla_borsuk_4d_circumradius_band,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Four-dimensional sets of diameter one with squared circumradius between 0.3655 and 0.3665 split into five pieces of smaller diameter (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25596676},
  url          = {https://doi.org/10.5281/zenodo.25596676}
}
```
