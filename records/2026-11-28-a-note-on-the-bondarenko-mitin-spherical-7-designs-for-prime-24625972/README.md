# A note on the Bondarenko–Mitin spherical 7-designs for primes p < 29

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24625972.svg)](https://doi.org/10.5281/zenodo.24625972)

- **Read:** [weil-7designs-small-primes.pdf](weil-7designs-small-primes.pdf) · [web page](https://decomposition.ai/papers/weil-7designs-small-primes/) · [Zenodo record](https://zenodo.org/records/24625972)
- **Cite:** [doi:10.5281/zenodo.24625972](https://doi.org/10.5281/zenodo.24625972) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** spherical designs, 7-designs, Weil representation, cubature, computer-assisted proof, exact arithmetic

## Abstract

A. Bondarenko and D. Mitin (arXiv:2611.26879, 19 November 2026) construct antipodal spherical $7$-designs $X_p \subset S^{p-1}$ with $42(p-1)(p+2)^2$ points for every prime $p \ge 29$, from eigenlines of Weil operators. The construction and its proof are theirs. This record adds three computations to it.

- **The primes $7 \le p \le 23$.** Their restriction $p \ge 29$ comes from one fixed height parameter, $h_1 = h_2 = h_3 = 5/(6p)$. With $h_1 = h_2 = h_3 = 9/256$ at $p = 7$, $1/44$ at $p = 11$ and $1/(2p)$ at $p = 13, 17, 19, 23$, the height equations have valid solutions and the same construction gives $7$-designs of the same size $42(p-1)(p+2)^2$.
- **The case $p = 5$.** With their polygon ratio $1:1:4$ no choice of heights works: the required moments satisfy $m_1 m_3 - m_2^2 < -4.74 \times 10^{-4} < 0$. The polygon totals $(21, 15, 42)$ give a $7$-design on $S^4$ with $2{,}868$ points.
- **Other polygon totals.** For $p \le 23$ other totals give fewer points than their formula, for example $8{,}310$ instead of $20{,}412$ on $S^6$.

The note also records that their Proposition 2 says the Weil eigenbases, weighted $(p-1)^2 : (p+1)^2 : 4p^2$, form a weighted complex projective $3$-design in $\mathbb{C}^{(p-1)/2}$; this is their result, restated.

How to verify: `python3 verify/verify.py` (standard library, about $30$ s) recomputes all height equations in exact arithmetic and checks the degree-$7$ moments of the designs on $S^4$, $S^6$, $S^{10}$ and $S^{12}$ exactly. An optional NumPy script rebuilds eight point sets and tests them numerically.

What this does not show: nothing about the asymptotic result of Bondarenko and Mitin, and the extension to six primes is a finite computation they may already know. For $p = 17, 19, 23$ the design property rests on their proof plus valid heights and on a numerical test. The point counts are far above the Delsarte–Goethals–Seidel bound; at $d = 23$ the bound $4{,}600$ is attained by a tight $7$-design (Bannai–Sloane 1981), against $385{,}286$ here. The included Lean 4 file proves only that valid heights exist (for height values that differ from the note's table except at $p = 11$) and the $p = 5$ statement; it does not formalise the designs. Neither the authors nor any specialist has seen this note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [weil-7designs-small-primes-v1.zip](weil-7designs-small-primes-v1.zip) | 179,705 | `9548184d8a067c34b4ca674cf5535043` |
| [weil-7designs-small-primes.pdf](weil-7designs-small-primes.pdf) | 105,720 | `ce7a2e98dba855b6ffbcfd91ac7cb192` |

## How to cite

```bibtex
@misc{pullagurla_weil_7designs_small_primes,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A note on the Bondarenko–Mitin spherical 7-designs for primes p < 29},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24625972},
  url          = {https://doi.org/10.5281/zenodo.24625972}
}
```
