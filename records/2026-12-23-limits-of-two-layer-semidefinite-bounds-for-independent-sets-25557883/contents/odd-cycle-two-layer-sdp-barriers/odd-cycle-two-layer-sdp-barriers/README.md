# Limits of two-layer semidefinite bounds for independent sets in strong powers of the 7-cycle, with exact tests for the 9-cycle (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. DOI 10.5281/zenodo.25557883. Preprint, not peer reviewed.

## What this archive contains

A semidefinite relaxation of the independence number of the strong powers C₇^⊠n and C₉^⊠n couples the Delsarte–Lovász Fourier inequalities with the distribution of colored two-layer boxes (slices of an independent set in two consecutive layers) and the spectral inequality cos(π/p) I + A/2 ⪰ 0 of the odd cycle. The paper proves, with exact rational certificates:

- Theorem 3: on C₇^⊠3 at threshold 34, with added inequalities from integer embeddings of a graph H₅ on halves of maximum independent sets of C₇^⊠2, the relaxation has value at most 1385673187/40000000 = 34.641829675, while the relaxation without colors (the uncolored planar-slice LP) has value at least 8749300079/250000000 = 34.997200316.
- Theorem 4: with all Aut(C₇^⊠2)-invariant observables the relaxation has value above T for (n, T) = (3, 34), (4, 115), (5, 401).
- Theorem 5: for C₉ the value exceeds the test thresholds T = 348 (n = 4, orbit observables), 1547 and 6784 (n = 5, 6, 30-dimensional histogram observables). These test values lie below the published bounds 361, 1575, 6870, so Theorem 5 does not decide whether the relaxation improves the published bounds.
- Theorem 6: on C₇^⊠4 four independent sets of C₇^⊠3 give value 285104927299/2475000000 = 115.19391001… > 115 for the three-dimensional slice LP, and satisfy the semidefinite constraint for every observable.

So none of these relaxations proves α(C₇^⊠4) ≤ 114. Two unrefereed Zenodo records (doi:10.5281/zenodo.23160075 and doi:10.5281/zenodo.24621250) claim computer-assisted proofs of α(C₇^⊠4) ≤ 112 by other means. Polak's triple-based semidefinite bounds (Discrete Math. 342 (2019), doi:10.1016/j.disc.2019.05.019) are 35.128, 119.537 and 401.908 for C₇^⊠n, n = 3, 4, 5; neither those bounds nor the relaxations here give a new upper bound.

| Path | Content |
|---|---|
| `paper/` | Markdown source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from the certificates. |
| `verify/certs/` | The four certificates (integers and rationals as integer pairs only). |
| `verify/check.py` | Exact verifier in Python (standard library, `int` and `Fraction`). |
| `verify/check_cpp.cpp` | C++17 port of `check.py` (same algorithm, own big-integer and rational arithmetic and JSON parser); it guards against arithmetic and language errors, not against an error in the shared algorithm. |
| `verify/stress.py` | Independent recomputations (Lemma 1 on random independent sets, transfer-matrix counts, the graph H₅ and its odd girth, orbit sizes, Lovász bounds, all of Theorem 6's linear program), 5 corruptions of its own inputs, and the 18 certificate corruptions of `verify/tamper.py`, each rejected by both verifiers. |
| `logs/` | Replay logs from a fresh unzip, including the refusal of `python3 -O`. |
| `PRIOR_WORK_SWEEP_2026-12-23.md` | Dated search for earlier work: queries, sources searched, what was found and how it relates. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only) and a C++17 compiler. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
c++ -O2 -std=c++17 -Wall -Wextra -Werror check_cpp.cpp -o check_cpp && ./check_cpp certs
python3 check.py certs
python3 stress.py
```

Expected last lines (times vary):

```
check_cpp: all checks held for the four certificates, in 6097 ms.
check.py: all assertions held for the four certificates, in 23s.
stress.py: all assertions held (23 mutations rejected)
```

On an Apple M5 Max (one thread) the three runs took about 10 s (with compilation), 24 s and 2.3 min. The programs check every finite enumeration, rational equation and exact LDLᵀ factorization behind Theorems 3–6. Lemmas 1 and 2, weak duality and the reduction from a relaxation value below T to α < T are proved on paper only.

Text and code were produced with substantial help from AI systems; the author directed the work.
