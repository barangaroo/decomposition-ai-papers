# Exact Minimal-Depth Laws for Alternating Diagonal–Circulant and Diagonal–DFT Matrix Factorizations (Lean 4 and Computer-Assisted)

**DOI:** [10.5281/zenodo.24914419](https://doi.org/10.5281/zenodo.24914419)  
**Zenodo record:** https://zenodo.org/records/24914419  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-07  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [dft-circulant-minimal-depth.pdf](dft-circulant-minimal-depth.pdf) (184,900 bytes, md5 `6a210635695974dd7f7cb43635549234`)
- [dft-circulant-minimal-depth-v1.zip](dft-circulant-minimal-depth-v1.zip) (256,312 bytes, md5 `bb53e3455ea7e7fe9170f5e04e876796`)

## Description

We study the minimal number of factors in alternating products of diagonal and circulant $N\times N$ matrices, equivalently of diagonal phase masks interlaced with the $N$-point discrete Fourier transform $F_N$. Preprint, not peer reviewed.
- Theorem 1. For every $N\ge 1$, the $(N+1)$-factor alternating diagonal–circulant maps and the $(N+1)$-mask diagonal–DFT map are dominant onto $\mathrm{GL}_N(\mathbb{C})$: their images contain a Zariski-open dense subset. Since $N+1$ is the parameter-counting minimum, this is the exact generic depth; Huhtanen and Perämäki (2015) proved the generic bound $2N-1$. For $N\ge 4$ the proof reduces a Jacobian determinant at an explicit basepoint to $\det(-N(J_q-I_q))=-N^q(q-1)$, $q=\lfloor N/2\rfloor$, giving separable dominance also in characteristic $p\nmid N(q-1)$.
- Theorem 2. The unitary $(N+1)$-mask map $\mathbb{T}^{N(N+1)}\to U(N)$ has full real rank $N^2$ on a dense open set, so its image contains an open ball.
- Theorem 3. $L_{\min}(3,F_3)=5$: four masks do not reach every $U\in U(3)$ (an explicit Frobenius-distance obstruction around $H_2\oplus I_{N-2}$ for every $N\ge 3$), and every $U\in U(3)$ factors as $D_5F_3D_4F_3D_3F_3D_2F_3D_1$ (using the unitary Sinkhorn normal form of Idel and Wolf).
- Theorem 4. For every $N\ge 2$, $\max_{D_1,D_2}|\langle\psi_*|D_2F_ND_1F_N|0\rangle|^2 = 2/(N^2\sin^2(\pi/(2N)))$ for $|\psi_*\rangle=(|0\rangle+|1\rangle)/\sqrt2$, which is below $1$ for $N\ge 3$; three DFT layers prepare every pure state in $\mathbb{C}^3$.
- Theorem 5. Three DFT layers prepare every pure state in $\mathbb{C}^4$, with explicit closed-form masks.
Background. Schmid, Steinwandt, Müller-Quade, Rötteler and Beth (2000) showed that finite factorizations exist. Numerical work (Saygin et al. 2020; Pereira et al. 2025) suggested $N+1$ or $N+2$ masks; constructive bounds with identical DFT mixers include López Pastor–Lundeen–Marquardt (2021), Girouard–Quesada (2025), Álvarez-Vizoso–Barral (arXiv:2510.19397, $6\le L_{\min}(4,F_4)\le 7$) and Garbaravičius–Wolf (arXiv:2610.17826). A search of arXiv, OpenAlex, OpenCitations, Crossref, Zenodo and the web on 7 December 2026 found no earlier proof of Theorems 1–5. This is not a claim of priority.
Verification. Lean 4 (Mathlib) formalizes Theorems 4 and 5 end to end and the reduced block-matrix and trigonometric cores of Theorems 1 and 3 (40 theorems, no sorry, standard axioms only). Two Python verifiers check the algebraic and numerical steps with tamper tests: verify_t2_sympy.py (SymPy, exact) and verify_t2_stdlib.py (standard library). Both exit $0$ in under $15$ s.
Scope and limits. The differential reduction to the block matrices in Theorem 1, the boundary cases of Theorem 3, Chevalley's theorem, the inverse function theorem and the Idel–Wolf normal form are used on paper and not formalized. $L_{\min}(N,F_N)$ for $N\ge 4$ remains open.
