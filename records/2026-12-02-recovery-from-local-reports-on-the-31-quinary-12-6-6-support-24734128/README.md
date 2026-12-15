# Recovery from local reports on the 31 quinary [12,6,6]₅ supports: crosstab minima 7/9/12 under report loss, and related finite checks

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-02 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734128.svg)](https://doi.org/10.5281/zenodo.24734128)

- **Read:** [recovery-from-local-reports.pdf](recovery-from-local-reports.pdf) · [web page](https://decomposition.ai/papers/recovery-from-local-reports/) · [Zenodo record](https://zenodo.org/records/24734128)
- **Cite:** [doi:10.5281/zenodo.24734128](https://doi.org/10.5281/zenodo.24734128) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** marginal tables, contingency tables, linear codes, blocking sets, quantum marginal problem, k-uniform states, factorial designs, computer-assisted proof

## Abstract

The lab's census of bilinear multiplication algorithms over finite fields produced $31$ quinary linear codes $C\subset\mathbb{F}_5^{12}$ with parameters $[12,6,6]_5$, whose duals also have minimum distance $6$. This record asks how many local reports determine a global object supported on such a code.

- **Crosstab minima (Theorem).** A population is a nonnegative count table on $C$; a report is its full marginal on six of the twelve questions, chosen in advance; alternatives may use any of the $5^{12}$ response patterns. For each of the $31$ supports the minimum number of reports is $7$ with all reports intact, $9$ after one known loss and $12$ after two known losses; $12$ is also the minimum for one corrupted report at an unknown position, under the same semantics. Upper bounds: all $279$ single-deletion and $2{,}046$ pair-deletion lists of the supplied menus pass. Lower bounds: counting ($10\cdot 3124 = 31{,}240 < 2\cdot 15{,}624 = 31{,}248$ and two similar inequalities), the absence of an $[8,6,3]_5$ code, the Beutelspacher–Heim theorem on smallest nontrivial blocking sets and Blokhuis' bound $3(p+1)/2$, and a census of $5{,}192$ planes with at least $9$ normals containing $794$ covering nine-sets, all of syndrome distance exactly $2$.
- **Seven-site star (Theorem).** With $A=\{1,2,3,4,5,8\}$, the six reduced density matrices on $A\cup\{b\}$, $b\notin A$, determine every pure state with all $15{,}625$ codeword amplitudes nonzero, among all density matrices, on all $31$ supports; five seven-site reports never suffice. The menu shape is that of Jones and Linden (Phys. Rev. A 71, 012324, 2005) for generic states; this is a deterministic instance.
- **Zero amplitudes (Theorem).** With the star, a pure state is determined iff its nonzero amplitudes induce a connected subgraph of the Hamming graph $H(6,5)$, whose vertex connectivity is $24$ (classical). So any $23$ zero amplitudes are tolerated, and the $24$ neighbours of one codeword hide a phase.
- **Hidden labels (computation).** For the stored quadratic phases, all $924$ six-site marginals are diagonal on exactly $M_{16}$, $M_{25}$, $M_{30}$; there the $15{,}625$ orthogonal states with phase $Q(u)+\lambda\cdot u$ and the uniform classical mixture share all six-site marginals. This is standard stabilizer behaviour (Zhou 2008); only the list of supports is computed here.
- **63 code states (computation).** $31$ unphased, $31$ quadratic-phase and one rational-phase state are $5$-uniform and pairwise inequivalent under SLOCC and site permutations ($63$ distinct Schmidt-rank fingerprints). These are standard code constructions; $6$-uniform AME$(12,5)$ states exist (Bevins–Bidav, arXiv:2608.05781).
- **Factorial designs in one translation family (computation).** For $31$ two-level factors, $6$ batches of $1{,}024$ runs identify all $4{,}992$ coefficients up to three-factor interactions, in all $6\times 2$ field/pairing conventions; $6$ batches are necessary inside the family and counting gives $\ge 5$ for any design. For $127$ factors a $22$-batch design has rank $341{,}504$. The batch-loss frontier is $d(k)=\max\{0,\lfloor k/2\rfloor-2,k-16\}$ (exhaustive over $2^{31}$ label sets). The six-batch worst-group variance trace has optimum $13/4$ and worst value $19/4$ (units $\sigma^2/1024$). Generic designs with $4{,}992$ runs are also full rank; all claims are about this family.
- **Remark.** An elementary closed form for the variance difference of two step orders on a scalar quadratic with gradient and update noise, with certified values for the lab's D-054 schedules; no training claim.

How to verify: `cd verify && python3 verify.py` (standard library, about $1$ minute on an Apple M5 Max) prints `ALL CHECKS PASSED`. Clean-room NumPy/C verifiers in `verify/cleanroom/` (about $25$ minutes) add the plane census, exact block Schmidt ranks, the full precision distribution and the $2^{31}$ frontier search; re-runs of the original lab scripts are in `logs/replays/`.

Limits: the crosstab minima hold only when alternatives may use any response pattern; if the support is known in advance, one information-set report recovers the table. The lower bound $12$ depends on the cited blocking-set theorems. The quantum statements are finite checks on these $31$ supports, not new existence results. We found no prior statement of the crosstab minima in a web search on 2 December 2026 (closest: Kahle–Wenzel–Ay 2009 on marginal polytopes and linear codes); the search was not exhaustive. No specialist has reviewed these results.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [recovery-from-local-reports.pdf](recovery-from-local-reports.pdf) | 109,356 | `389c59717a0f1101baa66781d0f9a9cd` |
| [recovery-from-local-reports-v1.zip](recovery-from-local-reports-v1.zip) | 256,515 | `e7e0702bf59587f668e8888fbe9dbcfc` |

## How to cite

```bibtex
@misc{pullagurla_recovery_from_local_reports,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Recovery from local reports on the 31 quinary [12,6,6]₅ supports: crosstab minima 7/9/12 under report loss, and related finite checks},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24734128},
  url          = {https://doi.org/10.5281/zenodo.24734128}
}
```
