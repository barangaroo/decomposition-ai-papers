# Quantum LDPC codes on qudits of every prime dimension with near-linear distance and addressable transversal multi-controlled-Z gates, assuming unrefereed Tan–Zhu work

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571074.svg)](https://doi.org/10.5281/zenodo.25571074)

- **Read:** [qudit-ldpc-multicontrolled-z-all-primes.pdf](qudit-ldpc-multicontrolled-z-all-primes.pdf) · [web page](https://decomposition.ai/papers/qudit-ldpc-multicontrolled-z-all-primes/) · [Zenodo record](https://zenodo.org/records/25571074)
- **Cite:** [doi:10.5281/zenodo.25571074](https://doi.org/10.5281/zenodo.25571074) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** quantum LDPC codes, qudits, transversal gates, multi-controlled Z gate, CCZ gate, magic state distillation, product expansion, balanced product codes, chain rings, conditional result

## Abstract

**Conditional record.** Theorems 1 and 5 and Corollaries 2 and 3 assume three inputs: (I1) uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids in characteristic $p$, which holds if the statements and proofs of the unrefereed product-expansion manuscript of Tan and Zhu (November 2026, not on arXiv) outside its Lemma 4.1 and Theorem 4.9 are correct over an algebraically closed field of characteristic $p$ (the hypothesis of Corollary 3(2) of doi:10.5281/zenodo.25461804); (I2) the correctness of the steps of Tan and Zhu, arXiv:2611.23762v1 (unrefereed), used here unchanged; (I3) the distance results of Dinur, Lin and Vidick (arXiv:2402.07476v3), proved there in characteristic two, with the signs supplied here. Theorem 4 is unconditional.

Tan and Zhu (arXiv:2611.23762v1) construct triples of qubit quantum LDPC codes of length $N$ with distance $\Omega(N/\log^2 N)$ and at least $N^{1-\varepsilon}$ individually addressable logical CCZ gates realised by one fixed transversal layer of physical CCZ gates. We extend the construction to qudits of every prime dimension $p$ and to the gate $\mathrm{C}^{s-1}\mathrm{Z}_p$ for every $s \ge 3$: for every prime $p$, every $s\ge 3$ and every $0<\varepsilon<1$ there are, conditionally on (I1)–(I3), $s$-tuples of $\mathbb{F}_p$-qudit CSS codes with bounded stabilizer weight, $X$- and $Z$-distances $\Omega(N/(\log N)^{s-1})$, and at least $N^{1-\varepsilon}$ matched $s$-tuples of logical qudits on which any chosen subset of logical $\mathrm{C}^{s-1}\mathrm{Z}_p$ gates is applied by a subset of one fixed depth-one layer of physical gates (Theorem 1). For $s=3$ the codes give $\mathrm{CCZ}_p$ magic state distillation under ideal Clifford operations with overhead exponent at most $\varepsilon(1+o(1))$ (Corollary 3). We also prove, unconditionally, that product expansion with constant $\varrho$ over the residue field of a finite chain ring $R$ with $\pi^r=0$ gives product expansion over $R$ with constant $((1+\varrho^{-1})^r-1)^{-1}$ (Theorem 4), and, conditionally on (I1)–(I3), obtain the analogue of Theorem 1 on $\mathbb{Z}/p^r\mathbb{Z}$-qudits (Theorem 5).

Method: the proof follows Tan and Zhu step by step; Table 2 of the paper lists every step where characteristic two or three factors enter, with its replacement. For odd $p$ the group order $p^{fm}-1$ is even and their occupancy condition with $\log 3$ fails (exact witness $D=8$, $\delta=1/10$), so it is replaced by one with $\log 2$; Koszul signs are inserted in the cubical complexes, the cup products and the local-view complexes of Dinur, Lin and Vidick (arXiv:2402.07476v3); the normalisations $|H|^{-1}$ and $|K|^{-1}$ are kept; pairwise coprime field degrees come from a primorial progression; and the $\mathbb{F}_2$-trace is replaced by the $\mathbb{F}_p$-trace. Figure 1 of the paper is the map of these changes.

Verification: the proofs are on paper and were read by AI referees; they are not peer reviewed. Exact computations (integers, rationals, $\mathrm{GF}(p^d)$, $\mathbb{Z}/p^r\mathbb{Z}$, Galois rings) test the sign, normalisation and arithmetic identities on finite instances; a separately written stress file recomputes them and rejects 10 mutations. Run `python3 check_fields.py`, `python3 check_rings.py` and `python3 stress.py` in `verify/`; expected last lines are in the README.

Prior work (searched 23 December 2026): Golowich, Tamo and Zhu (arXiv:2609.27801v1) give constant-weight LDPC (subsystem) codes with addressable transversal $\mathrm{C}^{r-1}\mathrm{Z}$ on every prime-power alphabet at distance $n^{(1-\varepsilon)/r}$; Golowich and Lin (arXiv:2410.14662v1) at distance $N^{1/r}/\mathrm{polylog}\,N$ with polylogarithmic weight; Li, Li, Han and Liu (arXiv:2609.26691v3) report linear distance and linearly many addressable gates in characteristic two. We found no earlier statement of the main theorem; this is not a claim of priority.

Scope: the losses $(\log N)^{-(s-1)}$ in distance and $N^{-\varepsilon}$ in yield remain; logical qudits outside the matched tuples must start in $|0\rangle$; distillation is shown only for $s=3$. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [qudit-ldpc-multicontrolled-z-all-primes.pdf](qudit-ldpc-multicontrolled-z-all-primes.pdf) | 264,471 | `579effd6413fdc6e320b390ece05ce31` |
| [qudit-ldpc-multicontrolled-z-all-primes.zip](qudit-ldpc-multicontrolled-z-all-primes.zip) | 344,645 | `37c520c7a51dd1c1768040c0d2a3621b` |

## How to cite

```bibtex
@misc{pullagurla_qudit_ldpc_multicontrolled_z_all_primes,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Quantum LDPC codes on qudits of every prime dimension with near-linear distance and addressable transversal multi-controlled-Z gates, assuming unrefereed Tan–Zhu work},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25571074},
  url          = {https://doi.org/10.5281/zenodo.25571074}
}
```
