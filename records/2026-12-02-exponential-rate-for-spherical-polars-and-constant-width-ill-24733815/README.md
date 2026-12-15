# Exponential rate for spherical polars and constant-width illumination: base C_* < 1.204

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733815.svg)](https://doi.org/10.5281/zenodo.24733815)

- **Read:** [borsuk-polar-rate.pdf](borsuk-polar-rate.pdf) · [web page](https://decomposition.ai/papers/borsuk-polar-rate/) · [Zenodo record](https://zenodo.org/records/24733815)
- **Cite:** [doi:10.5281/zenodo.24733815](https://doi.org/10.5281/zenodo.24733815) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** Borsuk's problem, illumination, constant width, spherical polar, conic intrinsic volumes, spherical Blaschke-Lebesgue problem, computer-assisted proof, exact rational arithmetic

## Abstract

**Internal proof draft, not externally reviewed.** Let $F \subset \mathbb{S}^{n-1}$ be nonempty and compact with chord diameter at most $1+10^{-9}$, and let $F^+$ be its open positive polar. We show $\sigma(F^+) \ge c\, n^{-5/2} C_*^{-n}$ for $n \ge n_0$, uniformly in $F$, where $C_*^4 = X^2/[4q(1-q)] = 19270714761/9170560000$ with $X = 1.38819$, $q = 0.356$, so $1.203997240 < C_* < 1.203997241 < 1.204$. The constants $c$ and $n_0$ are not made explicit; all statements are asymptotic.

- **Uniform polar base.** $C_* < 1.204$ improves the uniform polar base $\sqrt{9536/6375} = 1.2230466619\ldots$ of note 2610-01v1 (curated by A. Prymak, marked fully checked). A shorter route (chord diameter $\le 1+10^{-8}$) gives $C^4 = 196756729/92115136$, $1.208925808 < C < 1.208925809$.

- **Illumination.** $\limsup_n I_{\mathrm{cw}}(n)^{1/n} \le C_*$ for the illumination number of convex bodies of constant width. The explicit base we found in the literature is Schramm's $\sqrt{3/2} = 1.22474\ldots$; 2610-01v1 implies $1.22305$ by the same reduction but states its theorem for $b(n)$ only.

- **Borsuk partitions.** $\limsup_n b(n)^{1/n} \le C_*$. This improves the curator-checked $1.22304666\ldots$ and is weaker than the unverified claim $1.166373221598\ldots$ of note 2610-02v1. It is not a Borsuk record.

- **Spherical Blaschke–Lebesgue.** $\liminf_n \sigma_n(2\pi/3) \ge C_*^{-1}/\sin(\pi/3) = 0.95905580\ldots$ (raw area rate $C_*^{-1} = 0.83056668\ldots$), against $\sqrt{8/9} = 0.942809\ldots$ in arXiv:2606.30960v2, Remark 5.5.

**Method.** The gnomonic projection, antipodal outer-shell pairing and one-coordinate lift are taken from note 2610-01v1. New here: the estimate of the projection event by conic intrinsic volumes (the McCoy–Tropp Steiner beta mixture), integration over the extra lifted coordinate, and a latitude-dependent pairing threshold.

**How to verify.** `python3 verify/run_all.py` (standard library, about 4 s) runs five exact rational checks of the scalar inequalities and constants: two for Theorem 2 (586 latitude intervals; 4872 latitude/coordinate boxes), two for Theorem 1, and a separately written verifier (65 adaptive intervals, 913 boxes, no square roots evaluated). Expected last line: `ALL FIVE EXACT CHECKS PASSED`. The geometric and probabilistic chain was checked by hand; a floating-point search over 120 random sets in dimensions 4–8 found no violation (not a proof).

**Limits.** The Stirling, beta-tail and cap-integration steps are sketched and support asymptotic statements only; no finite-$n$ bound for $b(n)$ is claimed. Literature search (1–2 December 2026): the aiomn list, arXiv (Borsuk, constant width, through November 2026), arXiv:2606.30960, 2611.16775, 2304.10418, 2305.04485, the teorth/optimizationproblems table and the openai/math preprint list; we found no stronger uniform polar, illumination or $\sigma(2\pi/3)$ bound. No external referee has read this draft.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [borsuk-polar-rate.pdf](borsuk-polar-rate.pdf) | 102,384 | `d6c18a406853991255f86cec8b1a2ec2` |
| [borsuk-polar-rate-v1.zip](borsuk-polar-rate-v1.zip) | 130,065 | `169d4300d684495af15dd5fad6397199` |

## How to cite

```bibtex
@misc{pullagurla_borsuk_polar_rate,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exponential rate for spherical polars and constant-width illumination: base C_* < 1.204},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24733815},
  url          = {https://doi.org/10.5281/zenodo.24733815}
}
```
