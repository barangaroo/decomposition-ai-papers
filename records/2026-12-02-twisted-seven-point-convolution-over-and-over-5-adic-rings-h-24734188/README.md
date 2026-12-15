# Twisted seven-point convolution over 𝔽₅ and over 5-adic rings has bilinear rank exactly 14, with notes on Frobenius-closed seven-bit Gold circuits and 𝔽₃[C₃ᵇ]

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734188.svg)](https://doi.org/10.5281/zenodo.24734188)

- **Read:** [twisted-convolution-rank14.pdf](twisted-convolution-rank14.pdf) · [web page](https://decomposition.ai/papers/twisted-convolution-rank14/) · [Zenodo record](https://zenodo.org/records/24734188)
- **Cite:** [doi:10.5281/zenodo.24734188](https://doi.org/10.5281/zenodo.24734188) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** bilinear complexity, tensor rank, cyclic convolution, finite fields, Galois rings, Chudnovsky interpolation, multiplicative complexity, almost bent functions, group algebras, computer-assisted proof

## Abstract

For every $\lambda \in \mathbb{F}_5^\times$, multiplication in $\mathbb{F}_5[X]/(X^7-\lambda)$ (cyclic convolution for $\lambda=1$, negacyclic for $\lambda=4$) has tensor rank and symmetric tensor rank exactly $14$ over $\mathbb{F}_5$.

- **Upper bound.** An explicit symmetric formula with $14$ products for each $\lambda$ (`f5_twisted_rank14.json`), checked on all $49$ basis pairs and $2000$ random pairs per twist, and on all $343$ tensor coefficients by a second program.

- **Lower bound.** $\mathbb{F}_5[X]/(X^7-\lambda) \cong \mathbb{F}_5 \times \mathbb{F}_{5^6}$ because $\mathrm{ord}_7(5)=6$; scalar additivity then gives rank $1+\mu_5(6)$. The value $\mu_5(6)=13$ is taken from our earlier record P-016 (doi:10.5281/zenodo.24553239) and is not reproved; its quick check was re-run ($25$ PASS, $0$ FAIL).

- **5-adic rings.** For $R=\mathbb{Z}/5^h$ ($h\ge1$), $R=\mathbb{Z}_5$, or any complete separated local ring with residue field $\mathbb{F}_5$, and every unit $\lambda$: $R[X]/(X^7-\lambda)$ has rank and symmetric rank exactly $14$, and the degree-six Galois ring $R[Z]/(\Phi_7)$ has rank $13$. The upper bound is an elliptic-curve interpolation on $y^2=x^3+3x$ lifted by Hensel's lemma; a separately written program built it as explicit matrices and checked all basis pairs modulo $5^h$ for $h\in\{1,2,3,4,6,12,20\}$.

Two smaller statements:

- In a normal basis of $\mathbb{F}_{2^7}$, a one-layer AND circuit for a quadratic almost bent map whose gate bank is closed under Frobenius needs at least $14$ ANDs; for $x^5$ on $\mathbb{F}_2[z]/(z^7+z+1)$ the minimum is exactly $14$. The lower bound is elementary: the Boyar–Find code bound $11$, rounded up to a multiple of $7$.

- Reducing the rational certificates of our record P-011 (doi:10.5281/zenodo.24530819) modulo $3$ gives $R(\mathbb{F}_3[C_3\times C_3])\le 21$ and $R(\mathbb{F}_3[C_3^3])\le 102$. These are upper bounds only.

**Known results, credited and not claimed.** Without the Frobenius condition, the seven-bit one-layer minimum $11$ for $x^5$ follows from Boyar and Find (TCS 2018, Corollary 1) and from Bolzer, Duval and Minier (IEEE TCAS-I 2026, Table X). They also report $11$ for $x^3$ and $x^9$. The rank $12$ over $\mathbb{Q}_5$ is an instance of Winograd's theorem.

**Limits.** The novelty of the main statements rests on $\mu_5(6)=13$ from P-016; given that value, they follow by the Chinese remainder theorem and scalar additivity. Morgera (1990) on cyclic convolution over finite fields was not read in full, so priority for the value $14$ is not fully excluded. The computations test the 5-adic construction only at the listed precisions; the statement for all $h$ and for $\mathbb{Z}_5$ rests on the proof.

**How to verify.** Run `python3 verify/verify.py --p011 zuiddam-w-state-ranks-certificates.zip`, where the zip is the certificate file of P-011. It needs only the Python standard library, uses exact arithmetic and takes about $30$ s. It runs the original replays and the clean-room checkers, and regenerates the certificate byte for byte.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [twisted-convolution-rank14-v1.zip](twisted-convolution-rank14-v1.zip) | 150,244 | `56036fc846f68100840e5a6bcd487e10` |
| [twisted-convolution-rank14.pdf](twisted-convolution-rank14.pdf) | 106,149 | `f5cf3de24805423b06e04ae0a5ef4173` |

## How to cite

```bibtex
@misc{pullagurla_twisted_convolution_rank14,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Twisted seven-point convolution over 𝔽₅ and over 5-adic rings has bilinear rank exactly 14, with notes on Frobenius-closed seven-bit Gold circuits and 𝔽₃[C₃ᵇ]},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24734188},
  url          = {https://doi.org/10.5281/zenodo.24734188}
}
```
