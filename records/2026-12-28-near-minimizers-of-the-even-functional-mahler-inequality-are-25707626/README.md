# Near-minimizers of the even functional Mahler inequality are linearly L¹-close to extremizers, with sharp exponent

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25707626.svg)](https://doi.org/10.5281/zenodo.25707626)

- **Read:** [even-functional-mahler-linear-stability.pdf](even-functional-mahler-linear-stability.pdf) · [web page](https://decomposition.ai/papers/even-functional-mahler-linear-stability/) · [Zenodo record](https://zenodo.org/records/25707626)
- **Cite:** [doi:10.5281/zenodo.25707626](https://doi.org/10.5281/zenodo.25707626) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Convex Geometry
- **Keywords:** functional Mahler inequality, inverse Santaló inequality, volume product, stability, Hanner polytopes, Legendre transform, log-concave functions, convex geometry

## Abstract

Let $f$ be an even convex function on $\mathbb{R}^n$, possibly taking the value $+\infty$, with $0<\int e^{-f}<\infty$, let $f^*$ be its Legendre transform, $M=\int e^{-f}\int e^{-f^*}$ and $\delta=1-\sqrt{4^n/M}$. Write $\rho_f=e^{-f}/\int e^{-f}$ and $\Delta(f)$ for the mean of $f(x)-2f(x/2)+f(0)$ under $\rho_f$. The $L^1$ distances below are those of the normalized densities $\rho_f$ and $\rho_{f^*}$. We prove that for every $n$ there is a finite constant $C_n$ such that, for some extremizer $h$ (in suitable linear coordinates $h(u,v)=\|u\|_H+\iota_K(v)$, where the Hanner bodies $H,K$ are invertible linear images of polytopes built from symmetric intervals by direct products and polars, and either factor may be absent), $\Delta(f)+\Delta(f^*)+\|\rho_f-\rho_h\|_1+\|\rho_{f^*}-\rho_{h^*}\|_1\le C_n\delta$. The power of $\delta$ cannot be increased, for the gaps or for the distances separately. As a corollary, the sum of the logarithmic inclusion distances of the lifted bodies $\{(x,s):f(x)-f(0)+|s|\le1\}$ of $f$ and $f^*$ from those of $h$ and $h^*$ is at most $C_n\delta$; conversely, if this sum is $r$ for some extremizer, then $\delta\le C_n r$ (neither distance alone controls $\delta$). Potentials are replaced by their lower semicontinuous closures, which changes them only on a null set and leaves $f^*$ unchanged; adding a constant to $f$ changes none of these quantities. The constant $C_n$ is not evaluated. Preprint, not peer reviewed.

**Background.** The inequality $M\ge 4^n$ follows from the symmetric Mahler theorem with equality cases (OpenAI, preprint of 22 September 2026, Theorem 1.1) by the cube lifting that goes back to M. Fradelizi and M. Meyer (Adv. Math. 2008, doi:10.1016/j.aim.2008.03.013). W. Aquila (manuscript of 25 December 2026, Theorems 1 and 2) classified the equality cases and proved $(\Delta(f)+\Delta(f^*))^2\le 1536(n+4)^4\delta$, showed by an example that no bound $\Delta(f)+\Delta(f^*)\le C\delta^p$ with $p>1$ can hold (equivalently, the square cannot be replaced by a power smaller than one), and asked whether the bound holds with $p=1$. For negative powers J. Chen (doi:10.5281/zenodo.25481790) gives a stability estimate toward indicators. We found no earlier proof of the linear bound (arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo, DataCite, Hexagon, Palomar, GitHub, and the repository of Aquila's manuscript, searched 28 December 2026); this is not a claim of priority.

**Method.** The proof compares lifted convex bodies in dimension $n+m$ with Aquila's polar volume bound, dividing by exact normalizing constants of the extremizers so that the comparison is exact for every split. A compactness argument and the local linear stability theorem of J. Kim (arXiv:1212.2544) align a bounded part of the epigraph with an extremizer. If the deviation of the sublevel volumes were much larger than $\delta$, its leading relative deviation would be concave in the logarithm of the level; averaging the height of a one-coordinate lift over a gamma distribution preserves the primal integral and randomly translates that logarithm with mean zero in the dual integral, and the resulting strict loss rules out every nonconstant deviation.

**Verification.** The proof is written on paper. Two separately written Python programs check, in exact rational arithmetic, the normalizing constants, the cancellation of first-order terms in the paired kernels and selected moments ($r=0,1,-1$) of the gamma mixtures used in the proof, for 90 splits and 720 lifts; a stress file requires 8 corrupted runs to fail, checks that both programs ran exactly the intended cases, and checks several exact examples. Everything runs in under 5 s on one core of an Apple M5 Max with the Python standard library. Commands and expected output are in the archive's README.

**Scope and limits.** The proof has been read by AI referees; it has not been peer reviewed or formalized in a proof assistant. It uses the symmetric Mahler theorem (OpenAI, preprint), Kim's theorem (arXiv version v1) and Aquila's unreviewed manuscript as stated in those sources. The constants $C_n$ and $c_n$ are not evaluated. Nothing is claimed for the functional inequality without symmetry.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [even-functional-mahler-linear-stability.pdf](even-functional-mahler-linear-stability.pdf) | 203,490 | `81db07573c764264a7151bfc2f935249` |
| [even-functional-mahler-linear-stability.zip](even-functional-mahler-linear-stability.zip) | 300,179 | `237f37ba969077f8493d8d955921e9f4` |

## How to cite

```bibtex
@misc{pullagurla_even_functional_mahler_linear_stability,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Near-minimizers of the even functional Mahler inequality are linearly L¹-close to extremizers, with sharp exponent},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25707626},
  url          = {https://doi.org/10.5281/zenodo.25707626}
}
```
