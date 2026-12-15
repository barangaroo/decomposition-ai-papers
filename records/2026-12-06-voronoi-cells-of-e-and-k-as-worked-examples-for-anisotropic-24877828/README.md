# Voronoi cells of E₈ and K₁₂ as worked examples for anisotropic surface area: Per(Vor(E₈)) = 8√2, quartic Wulff rigidity, and the 12-dimensional quartic convexity window

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877828.svg)](https://doi.org/10.5281/zenodo.24877828)

- **Read:** [kelvin-wulff-12d-v2.pdf](kelvin-wulff-12d-v2.pdf) · [web page](https://decomposition.ai/papers/kelvin-wulff-12d/) · [Zenodo record](https://zenodo.org/records/24877828)
- **Cite:** [doi:10.5281/zenodo.24877828](https://doi.org/10.5281/zenodo.24877828) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** Voronoi cell, lattice, E8 lattice, Coxeter-Todd lattice, surface area, Wulff shape, anisotropic perimeter, spherical designs, parallelohedra, isoperimetry, computer-assisted verification, root lattices, laminated lattices, Monte Carlo estimation

## Abstract

Novaga and Song (arXiv:2611.34898) showed that the least surface area of a convex translational tile of $\mathbb{R}^n$ approaches $\sqrt{2}$ times that of a ball of equal volume. This note records exact facts about lattice Voronoi cells in that setting, each a short consequence of classical results and presented as a worked example, not as a discovery, together with Monte Carlo estimates. Version 2 adds the exact values for $\mathbb{Z}^n$, $D_n$, $A_n$ in dimensions $8$ to $15$ and a Monte Carlo table in dimensions $8$ to $15$. Preprint, not peer reviewed.

- **A routine lemma: the quartic convexity window in $\mathbb{R}^{12}$.** $\Phi_\varepsilon(x)=|x|\bigl(1+\varepsilon(\sum_i u_i^4-\tfrac{3}{14})\bigr)$, $u=x/|x|$, is convex on $\mathbb{R}^{12}$ if and only if $\varepsilon\in[-\tfrac{7}{30},\tfrac{14}{45}]$. In the Karma–Rappel normalisation $1-3e+4e\sum_i n_i^4$ this is the classical fourfold-anisotropy threshold $|e|\le\tfrac{1}{15}$.
- **A worked example: $\operatorname{Per}(\operatorname{Vor}(E_8))=8\sqrt{2}$** at covolume $1$, so $R_{\mathrm{surf}}(E_8)=(384/\pi^4)^{1/8}=1.187043042019$.
- **Design rigidity.** The quartic anisotropic perimeter of $\operatorname{Vor}(RK_{12})$ equals $\operatorname{Per}_0(\operatorname{Vor}(K_{12}))$ for every $R\in SO(12)$ and every $\varepsilon$; the same holds for $\operatorname{Vor}(E_8)$ and harmonic perturbations of degree at most $7$.
- **New in version 2: $\mathbb{Z}^n$, $D_n$, $A_n$.** The Voronoi-relevant vectors of $D_n$ and $A_n$ are the roots (a short proof is included), so every facet lies at height $1/\sqrt2$ and, at covolume $1$, $R_{\mathrm{surf}}(D_n)=\sqrt2\,2^{1/n}\omega_n^{-1/n}$, $R_{\mathrm{surf}}(A_n)=\sqrt2\,(n+1)^{1/(2n)}\omega_n^{-1/n}$, $R_{\mathrm{surf}}(\mathbb{Z}^n)=2\,\omega_n^{-1/n}$; for example $R_{\mathrm{surf}}(D_{12})=1.462638280957$ and $R_{\mathrm{surf}}(A_{12})=1.536262427830$. Assuming the permutohedron description of $\operatorname{Vor}(A_n^*)$ gives a closed form for $A_n^*$ as well. These values are tabulated for $n=8,\dots,15$ and not claimed as new. The general-$n$ statements are a hand proof (roots) and an assumption (permutohedron, which we did not locate in a source we could read); the verifier checks them exhaustively only for $n=8$ and $9$, and the $A_n^*$ volume identity for $n=8,\dots,15$.

**Monte Carlo estimates (not proofs).** For $35$ lattices in dimensions $8$ to $15$ (laminated lattices $\Lambda_9$ to $\Lambda_{15}$ from the Nebe–Sloane catalogue, the duals only of those in dimensions $13$ to $15$, $K_{10}$, $K_{11}$, $K_{12}$, $D_n^+$, $A_n^*$, glue lattices of $A_n$) and the non-lattice packing $D_9^+$, two samplers ($10^6$ samples each: a cone-identity sampler with a lattice slicer and a uniform-direction ray sampler) give estimates that agree within $2.2$ combined standard errors in every row, and within $1.81$ standard errors of the exact values for $A_n^*$, $E_8$, $D_9$, $A_9$. Examples (sampler A, then B): $K_{12}$ $1.269915\pm0.000057$ and $1.269800\pm0.000089$; $D_{10}^+$ $1.224855\pm0.000068$ and $1.224948\pm0.000083$; $\Lambda_9$ $1.226931\pm0.000050$ and $1.227016\pm0.000086$; $D_9^+$ $1.203620\pm0.000035$ and $1.203605\pm0.000059$; $\Lambda_{15}^*$ $1.296851\pm0.000087$ and $1.297052\pm0.000109$. Computational observations, stated only where the gap exceeds $3$ combined standard errors for both samplers and only for the listed point sets: the lowest lattice estimate is $\Lambda_9$, $D_{10}^+$, $A_{11}[3]$, $K_{12}$, $(\Lambda_{13}^{\mathrm{mid}})^*$, $\Lambda_{14}^*$, $\Lambda_{15}^*$ in dimensions $9$ to $15$; $D_9^+$ lies below every $9$-dimensional lattice tested; each laminated lattice in dimensions $13$ to $15$ lies above its dual. The estimate for $D_{10}^+$ lies below every $9$-dimensional lattice tested, which we relate to a question of Milman recorded in version 2 of arXiv:2611.34898; this does not answer that question.

**Background.** The facets of $\operatorname{Vor}(K_{12})$ and an exact catalogue of its face classes are in Pook-Kolb, Allen and Agrell (arXiv:2211.01987); design properties are classical (Conway and Sloane; Delsarte, Goethals and Seidel). Searches of 2 and 5 December 2026 (arXiv, OpenAlex including works citing arXiv:2611.34898, Semantic Scholar, Zenodo, web) found no explicit table of Voronoi surface areas for lattices in dimensions $8$ to $16$; this is not a claim of priority.

**Verification.** `python3 verify/verify.py` (10 to 30 s) and `python3 verify/verify_exact_table.py` (one to two minutes) use the standard library and check the exact statements in rational arithmetic (coset classifications for $n=8,9$, moment identities with failing controls, closed forms, Abel’s identity behind the $A_n^*$ facet volumes). `python3 verify/rsurf_mc.py 1000000 1000000` (NumPy, about $93$ minutes on an Apple M5 Max) prints the Monte Carlo estimates and no verdict; it asserts the catalogue determinants, minimal norms and kissing numbers and the coverage of every class of $L/2L$. Logs of runs in a fresh copy of the archive are included.

**Scope and limits.** The window, the $E_8$ value and the $D_n$, $A_n$, $\mathbb{Z}^n$ values are not new mathematics. The Monte Carlo values are estimates; no exact surface area is given for those lattices, and no lattice is shown to minimise $R_{\mathrm{surf}}$ in any dimension. The two samplers share the list of Voronoi-relevant vectors. That the values lie below $\sqrt2$ is automatic from $R_{\mathrm{surf}}\le\Delta_{\mathrm{pack}}^{-1/n}$. Gram matrices of the laminated lattices and of $K_{10}$, $K_{11}$, $K_{12}$ are copied from the Nebe–Sloane Catalogue of Lattices.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [kelvin-wulff-12d-v2.zip](kelvin-wulff-12d-v2.zip) | 241,908 | `3e7e99696d6d432862261f0541dd1331` |
| [kelvin-wulff-12d-v2.pdf](kelvin-wulff-12d-v2.pdf) | 163,576 | `4c216c43ae765e96d28f3c5d24637550` |

## How to cite

```bibtex
@misc{pullagurla_kelvin_wulff_12d,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Voronoi cells of E₈ and K₁₂ as worked examples for anisotropic surface area: Per(Vor(E₈)) = 8√2, quartic Wulff rigidity, and the 12-dimensional quartic convexity window},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24877828},
  url          = {https://doi.org/10.5281/zenodo.24877828}
}
```
