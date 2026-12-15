# Every (q+1)-arc in PG(p, q) is a normal rational curve for primes p ≥ 5 and powers q of p with q ≥ 2p + 3, and Chowdhury's Conjecture 1.14 holds in characteristic 3

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-04 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24834840.svg)](https://doi.org/10.5281/zenodo.24834840)

- **Read:** [segre-arcs-p-plus-1.pdf](segre-arcs-p-plus-1.pdf) · [web page](https://decomposition.ai/papers/segre-arcs-p-plus-1/) · [Zenodo record](https://zenodo.org/records/24834840)
- **Cite:** [doi:10.5281/zenodo.24834840](https://doi.org/10.5281/zenodo.24834840) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** arcs in finite projective spaces, normal rational curve, MDS codes, generalized Reed-Solomon codes, Segre's problem, inclusion matrices, finite geometry, computer-assisted proof

## Abstract

For every prime $p \ge 5$ and every power $q$ of $p$ with $q \ge 2p+3$, every $(q+1)$-arc in $\mathrm{PG}(p,q)$ and in $\mathrm{PG}(q-p-1,q)$ is a normal rational curve; equivalently, every $[q+1,p+1]_q$ and $[q+1,q-p]_q$ linear MDS code is a generalized Reed–Solomon code (Theorem 1 and Corollary 1.1). The proof shows that the vector $v=(1^{p+1},0,\dots,0)^\top$ lies in the column space of Chowdhury's matrix $H_G^{\uparrow 1}$ for every $(p+1)$-dimensional arc $G$ of size $2p+1$ over any field of characteristic $p \ge 5$, and then applies Theorem 1.12 of Chowdhury (arXiv:1511.03623v3) and the duality theorem in Ball–Lavrauw (arXiv:1908.10772v2, Theorem 23). We also prove Conjecture 1.14 of Chowdhury (arXiv:1511.03623v3) for $p=3$ in all dimensions $k \le 4$ (Corollary 2.2: $k=4$ is Theorem 2, and $k \le 3$ follows from Chowdhury's Theorem 1.13), an anti-complementary reduction for $k=p+r$ (Theorem 3), and characteristic-$3$ statements on the rank of Chowdhury's matrices and on Fan's operator $D_2^{(1)}$ (arXiv:2610.03740v2) (Theorem 4). Theorems 1–4 are proved on paper; Computational Result 5 (an exhaustive check over $\mathrm{PG}(4,27)$ and a computation on Glynn's $10$-arc in $\mathrm{PG}(4,9)$) is computer-assisted. Preprint, not peer reviewed.

**Background.** Which $(q+1)$-arcs are normal rational curves is Segre's Problema $II_{r,q}$ (as stated in Ball–Lavrauw, arXiv:1908.10772v2, Section 1). For odd $q=p^h$ the classification was known for $k \le p$ (Ball 2012, doi:10.4171/JEMS/316; Chowdhury 2016), for $k \le \sqrt{q}-\sqrt{q}/p+1$ when $q$ is an even power of $p$ (Ball–Lavrauw 2018, doi:10.1016/j.jcta.2018.06.015), and for $k$ up to about $\tfrac12\sqrt{q}$ from planar-arc bounds (Hirschfeld–Korchmáros 1996, doi:10.1006/ffta.1996.0017; Voloch 1991). Ball and De Beule (2012, doi:10.1007/s10623-012-9658-6, arXiv:1201.5994v1) proved the MDS size bound $|S| \le q+1$ for $k \le 2p-2$ and non-prime $q$; their paper does not classify $(q+1)$-arcs, and Chowdhury states that classification for $k \le 2p-2$ as Conjecture 1.14. Fan (arXiv:2610.03740v2) proved the MDS size bound for $k \le B(p,q)$, linear in $q$, which is also a size bound. By our arithmetic from these bounds, the case $k=p+1$ of Corollary 1.1 was already known for $q=p^h$ with $h \ge 4$ even, and for $h \ge 3$ odd with $q \ne 125$; for those $q$ we give a different proof. The bound of Thas (1969) and Kaneta–Maruta (1989), $q > (4n-5)^2$ in $\mathrm{PG}(n,q)$ (as cited in Hirschfeld–Thas, arXiv:2503.06243v1, Theorem 5.4), does not reach these cases either. The cases we did not find in the literature are $q=p^2$ with $p \ge 7$ and $q=125$. The corollary also applies to $q=25$, which we do not count as new: Chao–Kaneta (2001, doi:10.1016/S0012-365X(00)00169-2, not read) treat $23 \le q \le 29$. We searched arXiv, OpenAlex, Zenodo and the web on 2026-12-04 and found no earlier proof of these cases or of Theorems 2–4; this is not a claim of priority.

**Method.** The proof of Theorem 1 uses the Frankl–Wilson $p$-rank formula for inclusion matrices to show that a certain linear functional is constant, reduces the column-space condition to solving a symmetric zero-diagonal matrix equation, and shows that this equation has a solution by a Fredholm-alternative case analysis valid for $k=p+1 \ge 6$. The framework is Chowdhury's (arXiv:1511.03623v3, Definitions 1.3 and 1.11, Theorem 1.12); Theorems 3 and 4 use Fan's inclusion operators (arXiv:2610.03740v2, Sections 2–4).

**Verification.** `bash verify/reproduce.sh` (C99 and Python 3 standard library; exact integer and finite-field arithmetic, no floating point) checks all $551{,}881$ projective points of $\mathrm{PG}(4,27)$ as extensions of a $7$-point normal rational curve ($123{,}608$ give $8$-arcs; the $21$ on a normal rational curve have rank $69$ and the other $123{,}587$ have full rank $70$), the polynomial identities over $\mathbb{F}_3[a,b,c,d]$ used in Theorem 2, the Glynn $10$-arc computation on all $10$ nine-subarcs, and finite-field instances of Theorems 1–4, and runs $7$ mutation tests that must fail; about 12 s on an Apple M5 Max, single thread. A separately written verifier (`verify/independent/`, C++17 and Python with SymPy) repeats these checks with different field polynomials, including all $3{,}060$ $7$-arcs extending a frame in $\mathrm{PG}(3,9)$; about 16 s. Both were rerun on a fresh unpacking of the archive. The code corroborates the theorems on specific fields; it does not check the proofs.

**Scope and limits.** The proofs of Theorems 1–4 are not formalized and need outside checking. Segre (1955), Glynn (1986), Roth–Lempel (1989), Voloch (1991), Hirschfeld–Korchmáros (1996, 1998), Thas (1969), Kaneta–Maruta (1989), Chao–Kaneta (2001), Ball (2012, 2018) and Ball–Lavrauw (2018) are cited as stated in Chowdhury (arXiv:1511.03623v3), Ball–Lavrauw (arXiv:1908.10772v2) Fan (arXiv:2610.03740v2) and Hirschfeld–Thas (arXiv:2503.06243v1); Ball–De Beule was read in its arXiv version. Chowdhury's Conjecture 1.14 remains open for $p \ge 5$ and $p+2 \le k \le 2p-2$. The OpenAlex list of works citing the key papers could not be retrieved on the search date (rate limit). All code was written for this work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [segre-arcs-p-plus-1-v1.zip](segre-arcs-p-plus-1-v1.zip) | 298,054 | `b51a7f869251f9adf1b5143e67e7fa50` |
| [segre-arcs-p-plus-1.pdf](segre-arcs-p-plus-1.pdf) | 224,595 | `60111dc7445ab851f99cab0edc0d4157` |

## How to cite

```bibtex
@misc{pullagurla_segre_arcs_p_plus_1,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Every (q+1)-arc in PG(p, q) is a normal rational curve for primes p ≥ 5 and powers q of p with q ≥ 2p + 3, and Chowdhury's Conjecture 1.14 holds in characteristic 3},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24834840},
  url          = {https://doi.org/10.5281/zenodo.24834840}
}
```
