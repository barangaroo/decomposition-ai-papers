# What a phyllotaxis spiral looks like far out: every translation limit of nˢ·exp(2πinα), and the digits needed to realize lattices (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25567331.svg)](https://doi.org/10.5281/zenodo.25567331)

- **Read:** [spiral-translation-limits.pdf](spiral-translation-limits.pdf) · [web page](https://decomposition.ai/papers/spiral-translation-limits/) · [Zenodo record](https://zenodo.org/records/25567331)
- **Cite:** [doi:10.5281/zenodo.25567331](https://doi.org/10.5281/zenodo.25567331) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Dynamical Systems
- **Keywords:** phyllotaxis, Fermat spiral, Chabauty limits, translation limits, badly approximable numbers, continued fractions, Cantor sets, lattices, Diophantine approximation

## Abstract

For $s>0$ and real $\alpha$ let $X_s(\alpha)=\{n^s e^{2\pi i n\alpha}:n\ge1\}$; the case $s=1/2$ with the golden turn is Vogel's model of a sunflower head. A translation limit is a Chabauty–Fell limit of translates $X_s(\alpha)-z_j$ with $|z_j|\to\infty$. We list all translation limits for every $s$ and every $\alpha$. **Theorem 1:** at $s=1/2$ and irrational $\alpha$ they are the translates of rotations of lattices of covolume $\pi$ from an explicit family read off the continued fraction of $\alpha$, together with every line and the empty set exactly when $\alpha$ is not badly approximable; a union of parallel lines with positive finite spacing never occurs. **Theorem 3:** for $s\ne1/2$ the limits are planes, stacks of lines, lines, progressions, points or the empty set, and the spacings that occur form an interval whose end is an explicit function of $\liminf q^\tau\Vert q\alpha\Vert$. **Theorem 7:** for every integer $D\ge3$, one turn $\alpha$ with all continued-fraction digits at most $D$ has every lattice of area $\pi$ with shortest vector at least $\sqrt\pi\,\delta$ among its translation limits if and only if $\delta^4\ge4/(D^2+4D-1)$; for $D\ge4$ the accessible region is exact lattice by lattice (Theorem 6), and ceilings $1$ and $2$ fail for every family beyond the triangular lattice (Proposition 8). Preprint, not peer reviewed.

**Background and credit.** Akiyama (Nonlinearity 2020, arXiv:1904.10815) proved that $X_{1/2}(\alpha)$ is Delone iff $\alpha$ is badly approximable. Bacher (arXiv:1301.7568) gave the local affine-lattice model with area $\pi$. Tevet (arXiv:2506.22863; Combinatorics and Number Theory 2025) proved that the limits are translates of closed subgroups, listed the lattice limits for badly approximable $\alpha$, stated the rational case, and posed further questions, among them which limits occur for other irrational $\alpha$ (Tevet's computations suggested that unions of parallel lines occur), whether the lattices have covolume $\pi$, and whether every lattice of covolume $\pi$ occurs. The lattice list for badly approximable $\alpha$ is Tevet's, in other coordinates; the exclusion of stacks follows quickly from Bacher's linearization once the area is fixed; single-lattice realization can be deduced from Kleinbock and Rao (arXiv:2210.09299). The interval lemma for products is in the circle of Hall's method and of Astels's criteria (Ph.D. thesis, Waterloo 1999, hdl:10012/351); the same method reproduces Astels's description of $K_3+K_3$, which is therefore not included. We found no earlier statement of the list for irrational turns that are not badly approximable, of the list for $s\ne1/2$, or of the digit thresholds; we searched arXiv, OpenAlex citers, Crossref, zbMATH, Zenodo, GitHub and the web on 2026-12-23. This is not a claim of priority.

**Method.** A two-way chart compares the spiral near $x_n$ with the lattice $\{(k/(2\sqrt n),2\pi\sqrt n(k\alpha-m))\}$; fixed area forces every degenerating limit to be a single line. For $s\ne1/2$ one scalar function of time, minimized term by term, decides all cases. For the digit ceilings, accessibility becomes a product equation $R^2=(j+h+a)(k-j-h+b)$ in two continued fractions with digits at most $D$, realized by splicing digit blocks; a gap-cutting lemma for products of shifted Cantor sets gives the exact region for $D\ge4$, and two finite interval covers handle $D=3$.

**Verification.** In `verify/`, `python3 -B -I formulas.py` (0.2 s), `python3 -B stress.py` (1.4 s) and `bash three/run.sh` (about 6 s, 16 threads) on Apple M5 Max (18 CPU cores, arm64), Python 3.15.3, Apple clang 21. The first checks the closed-form inequalities in exact arithmetic; the second recomputes the necessity direction by exact lattice reduction, checks the splice construction and boundary cases, and rejects 8 deliberate corruptions; the third regenerates the two interval covers for $D=3$ (566863 and 2027 cells) and checks them with readers that do not use the search code, rejecting 14 corrupted proofs. They do not check the proofs on paper.

**Scope and limits.** Proofs are on paper; they were read by AI referees, not by human experts. For $D=3$ the exact accessible region lattice by lattice is not determined (the $D\ge4$ formula fails there). The collection result is a containment statement; the realizing spiral has further limits. Theorem numbers of cited works refer to the arXiv versions read.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [spiral-translation-limits.pdf](spiral-translation-limits.pdf) | 242,498 | `6829fe72c009cd34cb3642be395756ca` |
| [spiral-translation-limits.zip](spiral-translation-limits.zip) | 306,064 | `3116430a60ccb2744d9a4021ad9b306a` |

## How to cite

```bibtex
@misc{pullagurla_spiral_translation_limits,
  author       = {Pullagurla, Aditya Reddy},
  title        = {What a phyllotaxis spiral looks like far out: every translation limit of nˢ·exp(2πinα), and the digits needed to realize lattices (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25567331},
  url          = {https://doi.org/10.5281/zenodo.25567331}
}
```
