# Single-orbit spherical 7-designs on S⁶ (1,092 points) and S⁸ (2,448 points) and multi-orbit 9-designs from real Weil representations of PSL₂(𝔽ₚ) (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889422.svg)](https://doi.org/10.5281/zenodo.24889422)

- **Read:** [geo2-weil-7designs-s6-s8.pdf](geo2-weil-7designs-s6-s8.pdf) · [web page](https://decomposition.ai/papers/weil-single-orbit-7designs-s6-s8/) · [Zenodo record](https://zenodo.org/records/24889422)
- **Cite:** [doi:10.5281/zenodo.24889422](https://doi.org/10.5281/zenodo.24889422) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** spherical designs, 7-designs, 9-designs, Weil representation, PSL(2,p), Molien series, computer-assisted proof, exact arithmetic

## Abstract

For a prime $p \equiv 1 \pmod 4$, the even real Weil representation of $\mathrm{PSL}_2(\mathbb{F}_p)$ on $\mathbb{R}^{(p+1)/2}$ has an involution eigenspace $\mathrm{Fix}(J)$ of dimension $(p+3)/4$ on which an orbit has $|G| = p(p^2-1)/2$ points instead of $2|G|$. This preprint uses it to construct equal-weight spherical designs with exact algebraic certificates, and proves two structural results about the family.

- **Theorem 1 (Molien law).** Closed forms for $\dim\mathcal{H}_4^{G^*}$ and $\dim\mathcal{H}_6^{G^*}$ for all primes $p \ge 13$ with $p \equiv 1 \pmod 4$. The codimension $\dim\mathcal{H}_4^{G^*}+\dim\mathcal{H}_6^{G^*}-(p-1)/4$ is $0$ exactly for $p \in \{5,13,17\}$ and at least $1$ for $p \ge 29$.
- **Theorem 2.** The restricted harmonic invariants on $\mathrm{Fix}(J)$ have exact bases in $\mathbb{Z}[x_0,\dots,x_m]$.
- **Theorem 3 ($S^6$, $p=13$).** All complex $\mathrm{Fix}(J)$ single-orbit $7$-designs come from the $48$ roots of an irreducible degree-$48$ polynomial in $\mathbb{Z}[e_1]$; $16$ roots are real, giving exactly $8$ real orbits of $1{,}092$ points ($546$ antipodal lines). The strongest earlier explicit equal-weight $7$-design on $S^6$ that we found has $5{,}400$ points (Delchev and Yordanov, arXiv:2610.12767v1, Table 3).
- **Theorem 4 ($S^8$, $p=17$).** $12$ real orbits of $2{,}448$ points that are $7$-designs. Delchev and Yordanov give a $2{,}400$-point multi-orbit $7$-design on $S^8$, so this is not a smaller design; its distinction is that it is a single orbit. Completeness of the $12$ orbits is not proved.
- **Theorem 5.** Equal-weight $9$-designs: $2{,}184$ points on $S^6$ (two $\mathrm{PSL}_2(\mathbb{F}_{13})$ orbits) and $7{,}344$ points on $S^8$ (three $\mathrm{PSL}_2(\mathbb{F}_{17})$ orbits), plus the classical $60$-point $A_5$ design on $S^2$ as a baseline check.

**Checks.** Five certificates (25 designs in total) are checked in exact arithmetic by two independent verifiers (Python with python-flint and sympy; C++17 with no libraries), together with the symbolic Molien law for the $20$ primes $13 \le p < 200$ with $p \equiv 1 \pmod 4$ and $17$ corrupted certificates that both verifiers must reject. To run: unzip, `cd verify`, then `python3 verify_exact_python.py`, and compile and run `verify_exact_cpp.cpp` as in the README. Runtimes on an Apple M5 Max: about $9$ s (Python) and $42$ s (C++).

**What this does not show.** The proofs of Theorems 1 and 2 and the classical theorems they invoke (Molien, Banach fixed point, Bézout, projective dimension) are on paper and are not machine-checked. Global completeness is proved only at $p = 13$ for the $7$-design; for $p=17$ and for the $9$-designs only the listed orbits are certified. Unequal-weight $7$-designs with $182$ points on $S^6$ and $914$ points on $S^8$ are known (Nozaki and Sawa, arXiv:1204.1779v1; Mohammadpour and Waldron, arXiv:1912.07151v1); numerical designs can be smaller than group orbits. Not read in full: Delsarte–Goethals–Seidel (1977), Bannai–Damerell (1979/1980), Goethals–Seidel (1981) and Sidelnikov (1999). The prior-work search (arXiv, Crossref, web including site:zenodo.org; 2026-12-06) found no smaller explicit algebraic equal-weight $7$-design on $S^6$; OpenAlex and Zenodo APIs were unavailable that day, so this does not rule one out. The proofs and code were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

Related record by the same author, on a different construction: doi:10.5281/zenodo.24625972.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [geo2-weil-7designs-s6-s8-v1.zip](geo2-weil-7designs-s6-s8-v1.zip) | 402,171 | `64479d5629861f6a22bf2ee6d6fe3b21` |
| [geo2-weil-7designs-s6-s8.pdf](geo2-weil-7designs-s6-s8.pdf) | 184,268 | `55df0658cbc16966abbd1574db75ab81` |

## How to cite

```bibtex
@misc{pullagurla_weil_single_orbit_7designs_s6_s8,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Single-orbit spherical 7-designs on S⁶ (1,092 points) and S⁸ (2,448 points) and multi-orbit 9-designs from real Weil representations of PSL₂(𝔽ₚ) (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889422},
  url          = {https://doi.org/10.5281/zenodo.24889422}
}
```
