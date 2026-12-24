# An independent set of size 325 in the fourth strong power of the 9-cycle, one more than the product construction

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25592477.svg)](https://doi.org/10.5281/zenodo.25592477)

- **Read:** [c9-fourth-power-325.pdf](c9-fourth-power-325.pdf) · [web page](https://decomposition.ai/papers/c9-fourth-power-325/) · [Zenodo record](https://zenodo.org/records/25592477)
- **Cite:** [doi:10.5281/zenodo.25592477](https://doi.org/10.5281/zenodo.25592477) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** Shannon capacity, zero-error code, odd cycle, strong product, independence number, nine-cycle, packing cubes in a torus, computer-assisted proof

## Abstract

We give an explicit set of 325 words in $\mathbb{Z}_9^4$, no two of which are confusable over the 9-cycle channel (two distinct words are confusable when every coordinate differs by $0$ or $\pm1$ modulo $9$). Hence the fourth strong power of the 9-cycle has independence number $\alpha(C_9^{\boxtimes4})\ge325$ (Theorem 1, computer-assisted). Combined with the upper bound $352$ from an earlier record of the author (not peer reviewed, and not proved in this note), $325\le\alpha(C_9^{\boxtimes4})\le352$. The set is maximal, has exactly 10 outside words adjacent to only one of its words, is fixed by no automorphism of the graph other than the identity, and shares at most 35 words with any image of the product code under the automorphism group (Proposition 2, computer-assisted). The result does not improve the lower bound $81^{1/3}$ on the Shannon capacity of $C_9$, because $325^{1/4}<81^{1/3}$; a code of length four would need at least 351 words for that. Preprint, not peer reviewed.

**Background.** The best lower bound we found was $324=4\cdot81$, the product of maximum independent sets of $C_9$ and $C_9^{\boxtimes3}$ (Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor, A combinatorial packing problem, SIAM-AMS Proc. 4, 1971, Corollary 3). It is the value listed for this power by Codenotti, Gerace and Resta (Ars Combin. 66, 2003, Table 1), whose local search improved many other entries of their table, and by Mathew and Östergård (Des. Codes Cryptogr. 84, 2017, Table 1, range 324–361); the program searches of Romera-Paredes et al. (Nature 625, 2024) and Zhai et al. (arXiv:2508.07932) report that they match the best known sizes for $C_9^{\boxtimes n}$, $3\le n\le7$. Bohman, Holzman and Natarajan announce an unpublished upper bound of 350 and conjecture $\Theta(C_9)=81^{1/3}$ (Electron. J. Combin. 20(3), 2013, P10, p. 4). We searched arXiv, OpenAlex with citing works, a theorem-statement index, zbMATH Open, Zenodo, GitHub (including formal-conjectures issues and pull requests), the Hexagon catalogue, OEIS and the web on 24 December 2026, and found no independent set of this graph with more than 324 words; the arXiv API was rate-limited and the arXiv queries were repeated through its search interface, and Natarajan's thesis could not be consulted. This is not a claim of priority.

**Method.** The set was found by iterated local search (greedy completion, swaps that remove one word and insert two, random forced insertions) on the 6,561-vertex graph; four of 24 runs of 30–240 seconds reached 325 words and none reached 326. The search program and the logs of these runs are in the archive (the runs use wall-clock budgets and are not reproducible step by step); the search is not part of the evidence. A search that prescribes a nontrivial group of automorphisms, as Mathew and Östergård do, cannot produce this set, which has none. Figure 1 of the paper draws the product code and the new code side by side; Table 1 lists the known bounds on $\alpha(C_9^{\boxtimes n})$ for $n\le6$.

**Verification.** Two programs that share no code check the certificate: one compares all 52,650 pairs of words with the definition, the other checks that the 325 cubes of side two at the words are disjoint in the $9\times9\times9\times9$ torus, which is equivalent by Lemma 1 of the paper. A third program checks Proposition 2 exhaustively, including all 2,519,424 automorphisms. The stress file checks independence a third way, tests Lemma 1, and requires both checks to reject 46 corrupted certificates and the third method to reject all 6,236 one-word extensions. `cd verify; python3 check_pairs.py; python3 check_cubes.py; python3 check_structure.py; python3 stress.py` runs everything; each program takes under 10 seconds (Python 3, standard library). Every program refuses to run under `python3 -O`.

**Scope and limits.** Theorem 1 is a lower bound for the fourth power only; it does not determine $\alpha(C_9^{\boxtimes4})$ and does not change the known bounds on $\Theta(C_9)$. The upper bound 352 is cited from the earlier record (doi:10.5281/zenodo.25557889, not peer reviewed) and not re-checked here. Nothing is formalised in a proof assistant. Text and code were produced with substantial help from AI systems; the author directed the work and checked the result.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [c9-fourth-power-325.zip](c9-fourth-power-325.zip) | 224,268 | `d9fd6f881c0fb2cbdaff08b6317454d6` |
| [c9-fourth-power-325.pdf](c9-fourth-power-325.pdf) | 85,516 | `5e3ce28892171ff97bef66126320f702` |

## How to cite

```bibtex
@misc{pullagurla_c9_fourth_power_325,
  author       = {Pullagurla, Aditya Reddy},
  title        = {An independent set of size 325 in the fourth strong power of the 9-cycle, one more than the product construction},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25592477},
  url          = {https://doi.org/10.5281/zenodo.25592477}
}
```
