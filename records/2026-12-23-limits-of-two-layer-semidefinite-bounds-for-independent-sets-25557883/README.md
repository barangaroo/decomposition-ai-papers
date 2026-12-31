# Limits of two-layer semidefinite bounds for independent sets in strong powers of the 7-cycle, with exact tests for the 9-cycle (computer-assisted)

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25557883.svg)](https://doi.org/10.5281/zenodo.25557883)

- **Read:** [odd-cycle-two-layer-sdp-barriers.pdf](odd-cycle-two-layer-sdp-barriers.pdf) · [web page](https://decomposition.ai/papers/odd-cycle-two-layer-sdp-barriers/) · [Zenodo record](https://zenodo.org/records/25557883)
- **Cite:** [doi:10.5281/zenodo.25557883](https://doi.org/10.5281/zenodo.25557883) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** Shannon capacity, odd cycles, strong product, independence number, semidefinite programming, Lovász theta function, computer-assisted proof

## Abstract

A semidefinite relaxation of the independence number of the strong powers $C_7^{\boxtimes n}$ and $C_9^{\boxtimes n}$ couples the Delsarte–Lovász Fourier inequalities with the distribution of colored two-layer boxes, the slices of an independent set in two consecutive layers, and with the spectral inequality $\cos(\pi/p)I+\tfrac12A_{C_p}\succeq0$ of the odd cycle. On $C_7^{\boxtimes3}$ at threshold $T=34$, with added inequalities from integer embeddings of a graph on the 5-element halves of maximum independent sets of $C_7^{\boxtimes2}$, the relaxation has value at most $1385673187/40000000=34.641829675$, while the relaxation without colors has value at least $34.997200316$. For $p=7$ the relaxations do not improve the known bounds: exact rational primal solutions show values above $T$ for $(n,T)=(3,34),(4,115),(5,401)$ with all $\mathrm{Aut}(C_7^{\boxtimes2})$-invariant observables, and on $C_7^{\boxtimes4}$ four independent sets of $C_7^{\boxtimes3}$ give value $115.19391001\ldots>115$ for the three-dimensional slice linear program while satisfying the semidefinite constraint for every observable; so none of these relaxations proves $\alpha(C_7^{\boxtimes4})\le114$. For $p=9$ the value exceeds the test thresholds $348$, $1547$, $6784$ ($n=4,5,6$), which lie below the published bounds $361$, $1575$, $6870$; whether the relaxation improves those bounds is left open. Computer-assisted; preprint, not peer reviewed.

**Background.** The Lovász bound gives $\alpha(C_7^{\boxtimes4})\le121$, $\alpha(C_7^{\boxtimes5})\le401$ and $\alpha(C_9^{\boxtimes n})\le361,1575,6870$ for $n=4,5,6$ (Lovász, doi:10.1109/TIT.1979.1055985); the projection bound gives $\alpha(C_7^{\boxtimes4})\le115$; Bohman, Holzman and Natarajan (doi:10.37236/2598, p. 4) report an unpublished $\alpha(C_9^{\boxtimes4})\le350$. Two unrefereed Zenodo records (doi:10.5281/zenodo.23160075, doi:10.5281/zenodo.24621250) claim computer-assisted proofs of $\alpha(C_7^{\boxtimes4})\le112$ and $\alpha(C_7^{\boxtimes5})\le392$. The closest earlier semidefinite bounds on these graphs are Polak's triple-based bounds (Discrete Math. 2019, doi:10.1016/j.disc.2019.05.019, Table 2): $35.128$, $119.537$ and $401.908$ for $C_7^{\boxtimes n}$, $n=3,4,5$, which give no new upper bound; a Zenodo record by Uthkarsha (doi:10.5281/zenodo.25055228) studies pair and three-point relaxations on $C_7^{\boxtimes4}$. Our relaxation strengthens the Fourier bound differently, by local two-layer distributions; it also gives no new upper bound, and the paper proves that it cannot certify $\alpha<T$ at $T=34$, $115$ and $401$ for $C_7^{\boxtimes3}$, $C_7^{\boxtimes4}$ and $C_7^{\boxtimes5}$ with $\mathrm{Aut}(C_7^{\boxtimes2})$-invariant observables (at $T=115$ with every observable; at $T=34$ without the $H_5$ inequalities). Searches of arXiv, OpenAlex, TheoremSearch, Zenodo and GitHub on 23 December 2026 (zbMATH Open timed out) found no earlier formulation of this relaxation; three related records were added after an independent referee pointed them out. This is not a claim of priority.

**Method.** Exact pair-count equations for the colored boxes follow from Pascal's rule; the odd-cycle spectral inequality applied along the layers gives a positive semidefinite constraint for every map of boxes into a Hilbert space. The upper bound on $C_7^{\boxtimes3}$ is a weak-duality certificate with integer Gram factors checked over all 325,948 canonical boxes; the barriers are rational primal solutions with exact $LDL^\top$ factorizations at a rational lower bracket of $\cos(\pi/p)$.

**Verification.** From the unpacked archive run `c++ -O2 -std=c++17 check_cpp.cpp -o check_cpp && ./check_cpp certs`, `python3 check.py certs` and `python3 stress.py` in `verify/` (about 10 s (with compilation), 24 s and 2.3 min on an Apple M5 Max). `check.py` is an exact Python verifier and `check_cpp.cpp` a C++ port of it with its own big-integer arithmetic, so the two share one algorithm. The stress file recomputes independently the counts of sets, labelled boxes and maximum sets in $C_7^{\boxtimes2}$, the graph $H_5$ and its odd girth 21, the pair-count identities on random independent sets, and the whole linear program of the $C_7^{\boxtimes4}$ barrier, and checks that 23 corruptions are rejected.

**Scope and limits.** The barriers concern the relaxations and observable families defined in the paper, at the stated thresholds; for $C_9$ the thresholds are test values and the results do not bear on the published bounds. No barrier for arbitrary labelled observables is proved on $C_7^{\boxtimes3}$, $C_7^{\boxtimes5}$ or $C_9^{\boxtimes n}$. The parts checked only by the verifier and its port are named in the paper. The pair-count and spectral lemmas and weak duality are proved on paper and were read by AI referees, not by human experts. The records claiming 112 were not checked by us.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [odd-cycle-two-layer-sdp-barriers.pdf](odd-cycle-two-layer-sdp-barriers.pdf) | 133,929 | `006a1d75f0fb8dd74f111cfb3d4feb0d` |
| [odd-cycle-two-layer-sdp-barriers.zip](odd-cycle-two-layer-sdp-barriers.zip) | 227,728 | `592fd0a18afd67ecb55b28e73c226442` |

## How to cite

```bibtex
@misc{pullagurla_odd_cycle_two_layer_sdp_barriers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Limits of two-layer semidefinite bounds for independent sets in strong powers of the 7-cycle, with exact tests for the 9-cycle (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25557883},
  url          = {https://doi.org/10.5281/zenodo.25557883}
}
```
