# Worst-case network faults and almost bent functions: three-hop fault thresholds of Cayley graphs from APN maps

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734167.svg)](https://doi.org/10.5281/zenodo.24734167)

- **Read:** [network-faults-apn.pdf](network-faults-apn.pdf) · [web page](https://decomposition.ai/papers/network-faults-apn/) · [Zenodo record](https://zenodo.org/records/24734167)
- **Cite:** [doi:10.5281/zenodo.24734167](https://doi.org/10.5281/zenodo.24734167) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** APN functions, almost bent functions, Cayley graphs, fault tolerance, vertex connectivity, bounded-length paths, exclude multiplicity, Kloosterman sums, elliptic curves over finite fields, site percolation

## Abstract

Let $n\ge 3$ be odd, $q=2^n$, and let $f$ be an APN map on $\mathbb{F}_{2^n}$ with $f(0)=0$. The Cayley graph on $\mathbb{F}_2^{2n}$ whose steps are the nonzero points of $S=\{(x,f(x))\}$ has $q^2$ vertices and degree $q-1$. Its three-hop threshold $T$ is the least number of deleted vertices after which two surviving vertices are more than three steps apart. This record contains four statements, a short paper, a standard-library verifier and clean-room checking programs.

- **Theorem A (proved).** For every target $z\notin S$ the exact three-hop vertex cut is $3m(z)-i(z)$, where $m(z)$ counts triples of distinct points of $S$ with sum $z$ and $i(z)\in\{0,1\}$ records a two-step route. With the known characterization of almost bent (AB) maps by constant $m$ (van Dam and Fon-Der-Flaass 2003; Thornburgh, arXiv:2407.11783, Thm 2.5), which is cited and not reproved: the largest threshold over all such graphs is $q/2-2$ ($2$, $14$, $62$ at $n=3,5,7$); it is attained exactly when $f$ is AB; every other APN map gives at most $q/2-4$; edge-only and mixed vertex/edge thresholds take the same values. At $n=7$ the Gold graph on $16{,}384$ vertices survives any $61$ failures and the inverse-function graph any $52$.

- **Computational result B.** Exact minimum exclude multiplicities $e_{\min}$ of the inverse function: $21{,}724$, $87{,}140$, $349{,}042$ at $n=17,19,21$ (thresholds $65{,}172$, $261{,}420$, $1{,}047{,}126$). The rows $n=3,\dots,15$ reproduce Table 4 of Mihaila and Thornburgh (Cryptogr. Commun. 2026). The three new rows equal their Theorem 6.3 lower bound $\lceil (q-5-\max|K-1|)/6\rceil$, so their content is that this bound is attained at $n=17,19,21$.

- **Theorem C (proof outline).** For the reciprocal graph $\mathrm{Cay}(\mathbb{F}_q^2,\{(u,1/u)\})$ and every prime power $q\ge 13$: $-7/2\le T(q)-(q/2-\sqrt{q})<11/2$, so $(q/2-T(q))/\sqrt{q}\to 1$. The proof uses the existence theorems of Waterhouse (1969) and Voloch (1988), which were not re-derived. Exact $T(q)$ was computed for $96$ prime powers $q\ge 13$ (every one with $q\le 400$, and $q=529,625,729,841,961,1024,1331$); all lie inside the bound, the smallest deviation being $-3.5$ at $q=625$.

- **Theorem D (proved with the standard Janson/Harris method).** For reciprocal graphs, AB graphs and the affine-plane base graph of the zig-zag construction, retain vertices independently with probability $v$. If $qv^2=3\log q+\log\log q+c$, the number of surviving pairs at distance more than three converges to $\mathrm{Poisson}(\tfrac32 e^{-c})$, and the diameter is $3$ or $4$ with probability tending to $1$. The exact block law $B(f)=2f^3+3f^4-6f^5+2f^6$, $A(f)=f^2$ was checked against a physical brute force in $4192$ exact tests.

How to verify: `python3 verify/verify.py` (standard library only, about 4 minutes on a laptop; expected last line `ALL CHECKS PASSED`). The clean-room programs in `cleanroom/` (numpy, scipy) and their outputs are included.

Prior work and limits: a targeted literature search (2 December 2026; arXiv, IACR ePrint, web) found no prior statement of the cut identity, the AB extremal fault threshold, the $\sqrt{q}$ correction for reciprocal graphs, inverse-function $e_{\min}$ values beyond $n=15$, or the vertex-retention Poisson law; it was not exhaustive. Theorem A applies only to graphs from normalized APN maps in odd dimension. Theorem D is asymptotic and covers three hops only. The six-bit quadratic APN exclude multiplicities are not claimed here (Budaghyan, Carlet, Helleseth and Kaleyski, IEEE TIT 2020). No outside specialist has reviewed these results.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [network-faults-apn.pdf](network-faults-apn.pdf) | 115,980 | `0be00e5491101c83455e525028948920` |
| [network-faults-apn-v1.zip](network-faults-apn-v1.zip) | 218,313 | `4731a4be6d7f0f16d65d8b9879ff952c` |

## How to cite

```bibtex
@misc{pullagurla_network_faults_apn,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Worst-case network faults and almost bent functions: three-hop fault thresholds of Cayley graphs from APN maps},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24734167},
  url          = {https://doi.org/10.5281/zenodo.24734167}
}
```
