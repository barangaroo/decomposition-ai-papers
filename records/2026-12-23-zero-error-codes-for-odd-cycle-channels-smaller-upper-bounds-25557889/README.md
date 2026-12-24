# Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25557889.svg)](https://doi.org/10.5281/zenodo.25557889)

- **Read:** [odd-cycles-2d1-strong-power-bounds.pdf](odd-cycles-2d1-strong-power-bounds.pdf) · [web page](https://decomposition.ai/papers/odd-cycles-2d1-strong-power-bounds/) · [Zenodo record](https://zenodo.org/records/25557889)
- **Cite:** [doi:10.5281/zenodo.25557889](https://doi.org/10.5281/zenodo.25557889) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** Shannon capacity, zero-error codes, odd cycles, independence number, strong product, linear programming bound, nine-cycle, computer-assisted proof

## Abstract

We prove three upper bounds on the independence numbers of strong powers of odd cycles, that is, on the largest zero-error codes for channels whose confusability graph is an odd cycle. (1) For every $d\ge3$ and $p=2^d+1$, $\alpha(C_p^{\boxtimes(d+1)})\le(p^d-p)/2$, which is $2^{d-1}-1$ below the bound $(p^d-3)/2$ stated by Baumert et al. in 1971; for $d\ge4$ the Lovász bound is weaker than both (proof by hand). (2) $\alpha(C_9^{\boxtimes4})\le352$, $\alpha(C_9^{\boxtimes5})\le1547$ and $\alpha(C_9^{\boxtimes6})\le6784$ (computer-assisted). (3) An independent set of $C_9^{\boxtimes5}$ invariant under at least 81 translations has at most 1458 words, and 1458 is attained (computer-assisted); consequently a larger code has at most 27 translation symmetries. Preprint, not peer reviewed. A version of this paper was submitted to IEEE Transactions on Information Theory on 5 December 2026.

**Background.** Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor (A combinatorial packing problem, SIAM-AMS Proc. 4, 1971, Theorem 3) and Hales (J. Combin. Theory Ser. B 15, 1973) determined $\alpha(C_{2^d+1}^{\boxtimes d})=p^{d-1}$, and Bohman, Holzman and Natarajan (Electron. J. Combin. 16, 2009, N26, Theorem 2) classified the maximum independent sets. For the next power, slicing gives $(p^d-1)/2$ and Baumert et al. state, after proving the case $C_{13}^{\boxtimes3}$, the bound $(p^d-3)/2$ (p. 106). For the nine-cycle the previous published upper bounds are the integer parts $361$, $1575$ and $6870$ of $\vartheta(C_9)^n$ (Lovász 1979; the first two are listed in Table 1 of Mathew and Östergård, Des. Codes Cryptogr. 84, 2017); Bohman, Holzman and Natarajan announce an unpublished proof of $\alpha(C_9^{\boxtimes4})\le350$, which is stronger than our $352$. The best known codes have $324$, $1458$ and $6561$ words. We searched arXiv, OpenAlex (with citing works), Zenodo and the web on 4 and 5 December 2026, and arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub on 23 December 2026 (803 hits; zbMATH Open failed on all six of its queries and the automatic list of later works of the first author of the 2013 paper was rate-limited; we listed those later works by hand through Crossref). Apart from the unpublished 350 we found no upper bound below the Lovász floors for these powers and no improvement of the 1971 bound. This is not a claim of priority.

**Method.** Theorem 1: the window of an independent set on two consecutive values of one coordinate projects to an independent set of the $d$-th power; by the classification, a window of maximum size is a coset of a linear code with coefficients $\pm1,\pm2,\dots,\pm2^{d-1}$, and the projections onto pairs of coordinates show that three coordinate directions cannot all carry maximum windows, so some coordinate loses one word in each of its $p$ windows. Theorem 2: a linear programme in the averaged autocorrelation of a code combines nonnegativity of its Fourier transform (Delsarte-type inequalities, as in Schrijver's comparison of the Delsarte and Lovász bounds) with identities for every independent configuration on line slices and planar slices (the slices of Bohman, Holzman and Natarajan, in the spirit of exact subgraph constraints); exact rational dual certificates give the bounds $882358762021/2500000000\approx352.944$, $15479790808149/10^{10}\approx1547.979$ and $1356930740227/(2\cdot10^{8})\approx6784.654$. Theorem 3: a census of the subgroups of order 81 of $\mathbb{Z}_9^5$ and 645 exact dual certificates for fixed-size autocorrelation inequalities in the quotient graphs. Figure 1 of the paper shows a planar slice and the bounds side by side.

**Verification.** The archive contains the certificates and two independent exact verifiers for each computer-assisted statement (phase histograms and a table of 73,913,875 planar rows; and direct enumeration of all $9^n$ displacements in the real cubic field with a census of 411,346,408 planar representatives checked against an exact matrix trace). `cd verify; bash run_all.sh; python3 stress.py` runs everything; on an Apple M5 Max with Python 3.9.6, NumPy 2.0.2 and Apple clang 21.0.0 this took 67 s and 48 s. The stress file, which imports none of the verifiers, recomputes the slice identities of the method on 5 concrete codes, checks the certificate inequalities on the 26238048 slices that occur, tests boundary cases, and requires 39 corrupted certificates, data files and test variants to be rejected. Every Python script refuses to run under `python3 -O`.

**Scope and limits.** All results are upper bounds; none determines $\alpha(C_9^{\boxtimes n})$ for $n\ge4$ or the Shannon capacity of $C_9$. Theorem 1 uses the published classification of Bohman, Holzman and Natarajan, which is not re-proved or machine-checked; its general-$d$ argument is checked by hand and its cases $d=3,4$ by code. The linear identities of the programme and the reductions in Theorem 3 are proved in the paper, not by code. The longer version of the 2013 paper of Bohman, Holzman and Natarajan and Natarajan's thesis, the places where the unpublished 350 may be proved, could not be consulted. The paper was read by AI referees and has been submitted to a journal; it is not peer reviewed. If the paper is accepted, a new Zenodo version will point to the IEEE publication. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [odd-cycles-2d1-strong-power-bounds.pdf](odd-cycles-2d1-strong-power-bounds.pdf) | 180,362 | `0133f34a5d742cf19302e0547428bc8d` |
| [odd-cycles-2d1-strong-power-bounds.zip](odd-cycles-2d1-strong-power-bounds.zip) | 623,317 | `f2d21ddcb87861ebec75a282d17645cc` |

## How to cite

```bibtex
@misc{pullagurla_odd_cycles_2d1_strong_power_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25557889},
  url          = {https://doi.org/10.5281/zenodo.25557889}
}
```
