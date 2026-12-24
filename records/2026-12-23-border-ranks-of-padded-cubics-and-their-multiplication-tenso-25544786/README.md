# Border ranks of padded cubics and their multiplication tensors (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544786.svg)](https://doi.org/10.5281/zenodo.25544786)

- **Read:** [padded-moments.pdf](padded-moments.pdf) · [web page](https://decomposition.ai/papers/padded-moments/) · [Zenodo record](https://zenodo.org/records/25544786)
- **Cite:** [doi:10.5281/zenodo.25544786](https://doi.org/10.5281/zenodo.25544786) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** symmetric border rank, tensor decomposition, apolarity, smoothability, cubic forms, Waring rank, osculating spaces

## Abstract

For a general complex cubic $f$ in $n\ge7$ variables and an additional variable $t$, the symmetric border rank of $t^{d-3}f$ is $1+\lceil(n+2)(n+3)/6\rceil$ for every $d\ge4$. The paper gives all smaller cases. From degree six, for any concise cubic, the answer equals the least length of a smoothable scheme containing its affine apolar scheme. This is also the symmetric border rank of two associated cubics and of the socle pairings on products of three or more factors. Preprint, not peer reviewed.

**Background.** Gałązka, Mańdziuk and Rupniewski (arXiv:2007.16203v3) give the symmetric cactus and border cactus ranks for concise cubics in at least two variables from degree five. The calculation for general cubics in six variables overlaps the companion paper (doi:10.5281/zenodo.25544782). Searches on 13 December 2026 included arXiv, Zenodo, GitHub and the web. OpenAlex supplied individual records but rate limited the initial citation queries. No priority is claimed.

**Method.** The construction preserves a dependence among squares in cubic interpolation, using a residual interpolation result of Brambilla and Ottaviani. The degree-four lower bound uses a limiting tangent space calculation and fifth moments.

**Verification.** In the extracted archive, run `python3 verify/check.py` and `python3 verify/stress.py`. Each took under 5 seconds on an Apple M5 Max. Two independent implementations use the primes $1009$ and $1013$.

**Scope and limits.** The ordinary border rank formula for general cubics applies in all degrees under consideration through seven variables and in a specified degree range above that. The programs check finite calculations. The general proofs are on paper. The original code is MIT licensed. The AI checks are not peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [padded-moments.zip](padded-moments.zip) | 209,179 | `6d548967bcbcc66db940c60f3345dff5` |
| [padded-moments.pdf](padded-moments.pdf) | 171,634 | `5961703462d2a752d35c92e1100b8eb8` |

## How to cite

```bibtex
@misc{pullagurla_padded_moments,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Border ranks of padded cubics and their multiplication tensors (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25544786},
  url          = {https://doi.org/10.5281/zenodo.25544786}
}
```
