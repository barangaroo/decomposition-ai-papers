# Constant-width bodies in dimensions 7 and 8 are X-rayed by 45 and 106 lines and illuminated by 90 and 212 directions (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544766.svg)](https://doi.org/10.5281/zenodo.25544766)

- **Read:** [constant-width-7d-8d-xray-illumination.pdf](constant-width-7d-8d-xray-illumination.pdf) · [web page](https://decomposition.ai/papers/constant-width-7d-8d-xray-illumination/) · [Zenodo record](https://zenodo.org/records/25544766)
- **Cite:** [doi:10.5281/zenodo.25544766](https://doi.org/10.5281/zenodo.25544766) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** bodies of constant width, X-ray number, illumination number, Hadwiger covering problem, spherical coverings, Haar measure, computer-assisted proof

## Abstract

We prove that every convex body $W$ of constant width satisfies $X(W)\le 45$ and $I(W)\le 90$ in $\mathbb{R}^7$, and $X(W)\le 106$ and $I(W)\le 212$ in $\mathbb{R}^8$, where $X$ is the X-ray number and $I$ the illumination number; by Boltyanski's theorem the covering number by smaller homothets satisfies $c(W)\le 90$ in $\mathbb{R}^7$ and $c(W)\le 212$ in $\mathbb{R}^8$. The proof is computer-assisted: a reduction proved on paper for every dimension $d\ge 4$, and two inequalities about explicit sets of 45 lines in $\mathbb{R}^7$ and 106 lines in $\mathbb{R}^8$, checked by two independent programs. Preprint, not peer reviewed.

**Background.** The strongest bounds we found were $X(W)\le 56$, $I(W)\le 112$ in $\mathbb{R}^7$ and $X(W)\le 120$, $I(W)\le 240$ in $\mathbb{R}^8$. They follow from the origin-symmetric spherical coverings $w_7\le 112$ and $w_8\le 240$ of Bondarenko, Prymak and Radchenko (Canad. Math. Bull. 65 (2022), arXiv:2011.06398v3, Theorem 1) through Lemma 3.1 of Bezdek and Kiss (Canad. Math. Bull. 52 (2009)). We found no upper bound below these (arXiv, OpenAlex including all works citing both papers, zbMATH Open, Zenodo, GitHub and TheoremSearch, searched 20 December 2026). This is not a claim of priority. For Borsuk's partition problem Tolmachev (arXiv:2611.16775v1, Theorem 2) proved $b(7)\le 45$ and $b(8)\le 89$; the covering bounds here give only $b(7)\le 90$ and $b(8)\le 212$.

**Method.** The method is the averaging argument of our earlier record for $\mathbb{R}^5$ (doi:10.5281/zenodo.24834848), used here with $d=7,8$. The line set is rotated by a Haar-random rotation. Normal cones of measure zero are handled by the covering condition $s_0(L)>\frac{d-2}{2(d-1)}$, weaker than the threshold $\frac{d-1}{2d}$ of the fixed-covering method, and normal cones of positive measure by the volume lower bound $2V^{(d)}(s)$ of Theorem 2 of that record, which holds for every $d\ge 4$. Proposition 4 of the paper reduces the theorem to two conditions: the hole probability $P_L(s_a)$ vanishes for one $s_a>\frac{d-2}{2(d-1)}$, and $P_L\big(\frac{d-1}{2d}\big)<2V^{(d)}(s_a)$. Figure 1 shows both conditions for the two line sets.

**Verification.** `verify/check.py` rebuilds both line sets from their definitions and compares them with the data files and their SHA-256, then runs two programs that share no code. The first works in integer arithmetic with outward rounding and certifies $s_0\in[0.417089147, 0.419269401]$ ($d=7$) and $s_0\in[0.428578218, 0.432743518]$ ($d=8$), with the volume comparison on 16 bands (worst ratios 0.0008 and 0.0104). The second, a separately written program by another AI instance, makes every pruning decision by an exact integer inequality and shows $P_L(0.4167)=0$ and $P_L(3/7)\le 2.780125\cdot10^{-7}$ ($d=7$), $P_L(0.4288)=0$ and $P_L(7/16)\le 3.105569\cdot10^{-8}$ ($d=8$); the final comparison with $2V^{(d)}$ is exact. `verify/stress.py` checks exact rational holes, a sampling sanity check and 14 mutations. Both run from a fresh unpacking in about five minutes on an Apple M5 Max (18 cores, macOS, Apple clang, Python 3) and refuse to run under `python3 -O`.

**Scope and limits.** The reduction (Proposition 4) and the monotonicity lemma are proved on paper and were read by other AI instances, not by specialists. The volume bound is taken from our earlier record, itself a preprint whose general-$d$ part is proved on paper. The second program adds the charged measures in double precision with a relative inflation of $10^{-6}$; its pruning decisions are exact. The bounds are not known to be sharp; dimension 6 and dimensions 9 and above are not treated. The integer certifier is the author's earlier code.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [constant-width-7d-8d-xray-illumination.pdf](constant-width-7d-8d-xray-illumination.pdf) | 149,944 | `04eeab6f638d7f7c03116b11707e8078` |
| [constant-width-7d-8d-xray-illumination.zip](constant-width-7d-8d-xray-illumination.zip) | 291,915 | `3fd45391aa2b7c12de90d43abaac59ee` |

## How to cite

```bibtex
@misc{pullagurla_constant_width_7d_8d_xray_illumination,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Constant-width bodies in dimensions 7 and 8 are X-rayed by 45 and 106 lines and illuminated by 90 and 212 directions (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25544766},
  url          = {https://doi.org/10.5281/zenodo.25544766}
}
```
