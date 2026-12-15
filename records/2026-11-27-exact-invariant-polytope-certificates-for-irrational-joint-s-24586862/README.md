# Exact invariant-polytope certificates for irrational joint spectral radii, with a Lean 4 soundness theorem

**DOI:** [10.5281/zenodo.24586862](https://doi.org/10.5281/zenodo.24586862)  
**Zenodo record:** https://zenodo.org/records/24586862  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-27  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [jsr-exact-barabanov-certificates.pdf](jsr-exact-barabanov-certificates.pdf) (156,830 bytes, md5 `703fa5377633598e9e0cc9c7efa430e1`)
- [jsr-exact-barabanov-certificates-v1.zip](jsr-exact-barabanov-certificates-v1.zip) (319,371 bytes, md5 `6f487791798dac2cf954c1037234b4aa`)

## Description

The joint spectral radius (JSR) of matrices $A_0,\dots,A_{k-1}$ is $\rho=\lim_{N\to\infty}\max_{|w|=N}\|A_w\|^{1/N}$. The invariant-polytope method of Guglielmi and Protasov (arXiv:1106.3755) proves $\rho=\lambda$ by exhibiting a product $A_w$ with $\rho(A_w)^{1/|w|}=\lambda$ and a polytope $P$ with $A_jP\subseteq\lambda P$. When $\lambda$ is irrational, some of these inclusions hold with equality, so the certificate has to be checked in a number field.
- Certified: exact-arithmetic (no floating point) invariant-polytope certificates, with coordinates in a real number field $K$, for $14$ pairs of matrices whose JSR is an irrational algebraic number: $11$ pairs of rational matrices and $3$ pairs with entries in a real number field. Twelve use a real polytope; two use a conjugate-symmetric complex variant over $K[y]/(y^2+D)$. Every certificate is accepted by two verifiers (Python and C++) that share no code and use different exact-arithmetic methods, but follow the same certificate format.
- In Lean 4 with Mathlib: a theorem that a real certificate implies $\lim_N\max_{|w|=N}\|A_w\|_1^{1/N}=\inf_N\max_{|w|=N}\|A_w\|_1^{1/N}=\lambda$, soundness of an integer certificate checker, and $5$ of the $14$ pairs proved end to end in the Lean kernel without native_decide (golden-ratio pair, 4-point scheme with $\omega=3/32$, a binary $3\times 3$ pair, a 12-tap mask, Daubechies 4-tap).
- Not machine-checked: the other $9$ pairs are checked only by the two verifiers. The upper bound for the two complex certificates rests on a short lemma proved in the paper, not in Lean. Irreducibility of the minimal polynomials is checked by the verifiers, not in Lean. No Hölder or regularity exponent is proved. The identification of the matrices with named schemes and filters is by inspection.
- Previously known values: the method is classical and no priority is claimed. For $7$ of the $14$ pairs the value, or the structure that gives it, is in the literature (Floater–Muntingh arXiv:1209.2692 for the 8-point Dubuc–Deslauriers scheme, of which the 12-tap pair is $8$ times; Coons arXiv:1709.01987; Guglielmi–Protasov arXiv:1106.3755 and arXiv:1502.01192; Morris–Sidorov arXiv:1107.3506); one is partly in Nielsen arXiv:2607.09367. For the remaining $6$ (4-point scheme with $\omega=3/32$ and $1/12$, a binary $3\times 3$ pair, and three pairs constructed for this suite) we did not find the value in a limited literature search; we do not claim they are new.
Files: the paper (PDF) and a zip with the LaTeX source, the certificate suite (JSON, exact rationals), both verifiers and a one-command script (Python 3 standard library and a C++20 compiler), the Lean 4 sources with pinned toolchain and Mathlib commit, and logs of the verification and Lean build runs.
