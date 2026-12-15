# An exact rational lower bound e₀/J ≥ −0.545990 for the spin-½ pyrochlore Heisenberg antiferromagnet from an 18-site cluster with four-spin counterterms

**DOI:** [10.5281/zenodo.24618645](https://doi.org/10.5281/zenodo.24618645)  
**Zenodo record:** https://zenodo.org/records/24618645  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-28  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [pyrochlore-kagome-lower-bounds-v1.zip](pyrochlore-kagome-lower-bounds-v1.zip) (7,775,673 bytes, md5 `16511c4bdfc411ad11855ef3cfc3271d`)
- [pyrochlore-kagome-lower-bounds.pdf](pyrochlore-kagome-lower-bounds.pdf) (108,693 bytes, md5 `7ab2c2a25e23be5d43495b317eb22a6c`)

## Description

For the spin-$\tfrac12$ nearest-neighbour Heisenberg antiferromagnet $H = J\sum_{\langle ij\rangle}\mathbf S_i\cdot\mathbf S_j$ on the pyrochlore lattice, we prove that the ground-state energy per site in the thermodynamic limit satisfies $e_0/J \ge -54599/100000 = -0.545990$.
Baseline. The best prior rigorous bound we found is $-0.549832(8)$ (Kránitz and Penc, Z. Naturforsch. A 2026, arXiv:2601.07800), computed by its authors in floating point; the gain is $+0.003842$ per site. Numerical estimates of $e_0$ are near $-0.49$ (variational upper bound $-0.489472$), so most of the gap remains.
Method. An Anderson-type bound on one 18-site cluster (the “Crown*” of Kránitz and Penc) whose operator also contains two- and four-spin terms that cancel over the lattice. Positivity is certified in exact rational arithmetic in all $232$ $\mathrm{SU}(2)\times$symmetry blocks (largest $374\times 374$, total dimension $2^{18}$) by a Python verifier and a C++20 re-implementation of it. A Lean 4 package checks the integer positivity certificates for $137$ of the $232$ blocks; it does not connect them to the spin operator or the lattice.
Kagome (not an improvement). The same method on a 12-site kagome cluster gives an exactly certified $e_0/J \ge -0.464530$, which is weaker than $-0.454976$ of Misguich and Bernu (Phys. Rev. B 71, 014417, 2005). It is included only as a second test of the method.
What this does not show. It does not determine $e_0$; the bound is not optimal for this cluster (outer-pair symmetry imposed, no six-spin terms); the gain is measured against a floating-point value published by others; the two programs that check the physics share one design.
How to verify. Unzip and run bash verify/run_verify.sh (needs python3, a C++20 compiler and elan); expected last line == ALL CHECKS PASSED ==, 285 seconds on an Apple M5 Max. This note has not been refereed.
