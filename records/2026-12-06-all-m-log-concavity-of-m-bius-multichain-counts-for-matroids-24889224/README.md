# All-m log-concavity of Möbius multichain counts for matroids of rank ≤ 8, with a sharp rank-9 barrier for convex-hull methods

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889224.svg)](https://doi.org/10.5281/zenodo.24889224)

- **Read:** [comb8-dual-chow-logconcavity.pdf](comb8-dual-chow-logconcavity.pdf) · [web page](https://decomposition.ai/papers/matroid-dual-chow-logconcavity/) · [Zenodo record](https://zenodo.org/records/24889224)
- **Cite:** [doi:10.5281/zenodo.24889224](https://doi.org/10.5281/zenodo.24889224) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** matroid, Chow polynomial, dual Chow polynomial, log-concavity, Möbius function, weak Bruhat order, flag h-vector, computer-assisted proof

## Abstract

For a loopless matroid $M$ of rank $r$ with lattice of flats $\mathcal{L}(M)$, let $M_M(m) := |\mu_M|^m(\hat 0,\hat 1)$ be its unsigned Möbius multichain count. Bérczi, Coron, Eur and Li (arXiv:2610.17135v1) showed that a failure of log-concavity of the zeta multichain counts $Z_M(m)$ forces failure of log-concavity of the Chow polynomials of $M^{\oplus n}$ for large $n$. Theorem 1 below gives the dual statement: a failure of $M_M(m)^2 \ge M_M(m-1)M_M(m+1)$ would make the dual Chow polynomials $H^*_{M^{\oplus n}}$ and $F^*_{M^{\oplus n}}$ of Caiolo, Ferroni and Hoster (arXiv:2605.28474v1) fail log-concavity for large $n$, and so would refute their Conjecture 7.3.

- **Theorem 1.** $M_M(m) = \sum_{d=0}^{r-1}\beta_d(M)\binom{m+d}{r} = (-1)^r Z_M(-m)$, a classical consequence of Stanley's reciprocity and Rota's sign theorem, together with the direct-sum amplification of $[t^j]H^*_{M^{\oplus n}}$ and $[t^j]F^*_{M^{\oplus n}}$ by $M_M(j+1)^n$.
- **Theorem 2.** The normalized flag $h$-vector of every loopless rank-$r$ matroid lies in the projection of a totally unimodular Weak-Bruhat filter polytope $\mathcal{Q}_r$ (via the switching lemma of Nyman and Swartz, arXiv:math/0405535v2); log-concavity with margin $c$ on $\mathcal{Q}_r$ is equivalent to a nonnegative integer cover-edge flow.
- **Theorem 3 (computer-assisted).** For every loopless matroid of rank $r\le 8$ and every integer $m\ge 2$, $M_M(m)^2 > M_M(m-1)M_M(m+1)$. The proof combines exact integer Taylor positivity for $m\ge m_0(r)$, with $(m_0(3),\dots,m_0(8)) = (3,5,7,9,12,14)$, and 38 integer flow certificates for the remaining pairs $(r,m)$.
- **Theorem 4.** For every $r\ge 9$ the convex hull of the normalized flag $h$-vectors of rank-$r$ matroids contains vectors with $M(2)^2 < M(1)M(3)$; for example $\tfrac{61}{62}\bar\beta_{\mathrm{PG}(8,7)}+\tfrac{1}{62}\bar\beta_{B_9}$ has ratio $0.989322$. Hence no linear or convex-hull inequality on normalized flag $h$-vectors can prove log-concavity of $M_M$ at rank 9 or above, and rank 8 is the largest rank this method reaches. Whether $M_M(m)^2\ge M_M(m-1)M_M(m+1)$ holds for all matroids of rank $\ge 9$ is not decided here.
- **Theorem 5.** $F^*_M(x) = (1+x)H^*_M(x) + xH^*_{\mathrm{Tr}(M)}(x)$ for every loopless matroid $M$ of rank $r\ge 2$; a hyperplane-coalescence formula for $H^*$ and $F^*$ that extends the paving case of Liu, Wang and Xiao (arXiv:2611.40956v1) to all loopless matroids; and a rank-4 incidence identity. Conjecture 7.3 of Caiolo, Ferroni and Hoster is not proved for non-paving matroids.

**Checks.** Two independent exact verifiers (Python standard library; C++17 with `__int128_t` and a BigInt class) re-check the 38 certificates, the Taylor positivity for $r\le 8$, the finite witnesses of Theorem 4, and Theorems 1 and 5 on explicit small lattices, with no floating-point arithmetic. A mutation test feeds 12 corrupted certificates to both verifiers and all 12 are rejected. A Lean 4.36.0 file (no Mathlib, no `sorry`) proves the AM-GM and filter-telescoping steps, rank-2 log-concavity for all $m$, one hard-coded rank-3 instance, and the rank-8 and rank-9 chord statements. To run: unzip, then `bash run_all.sh` (about 4 s; the Lean layer needs Lean 4.36.0).

**What this does not show.** The verifiers check finite certificates and finite instances; the general proofs, including the containment of Theorem 2 and the $r\ge 21$ tail of Theorem 4, are on paper and are not machine-checked. The Lean file does not formalize $S_r$ or Weak-Bruhat order. The exploratory sweeps in Section 4 of the paper use scripts that are not in the archive and are not reproducible from it. Picard (1976) was not read in the original. The prior-work search (arXiv, OpenAlex, Zenodo, web; 2026-12-06) found no earlier proof of Theorems 1(3) or 2 to 5, which does not rule one out and is not a claim of priority. The proofs were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [comb8-dual-chow-logconcavity.pdf](comb8-dual-chow-logconcavity.pdf) | 167,582 | `7ad37a3f23a6718c6c5221d423997ac5` |
| [comb8-dual-chow-logconcavity-v1.zip](comb8-dual-chow-logconcavity-v1.zip) | 4,290,644 | `a3277a88294e9446bcaf2314cd77677e` |

## How to cite

```bibtex
@misc{pullagurla_matroid_dual_chow_logconcavity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {All-m log-concavity of Möbius multichain counts for matroids of rank ≤ 8, with a sharp rank-9 barrier for convex-hull methods},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889224},
  url          = {https://doi.org/10.5281/zenodo.24889224}
}
```
