# Deterministic dictionaries in polynomial space have constant amortized time only for short or very long keys (cell-probe lower bounds verified in Lean)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25279391.svg)](https://doi.org/10.5281/zenodo.25279391)

- **Read:** [deterministic-dictionaries-polynomial-space.pdf](deterministic-dictionaries-polynomial-space.pdf) · [web page](https://decomposition.ai/papers/deterministic-dictionaries-polynomial-space/) · [Zenodo record](https://zenodo.org/records/25279391)
- **Cite:** [doi:10.5281/zenodo.25279391](https://doi.org/10.5281/zenodo.25279391) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algorithms and Data Structures · Data Structure Lower Bounds
- **Keywords:** cell-probe model, dynamic dictionary, membership, deterministic data structures, lower bounds, approximate membership, filters, polynomial space, randomness complexity, failure probability, external memory, bounded adaptivity, Lean 4, formal verification

## Abstract

Version 2. For every constant $c > 1$, a deterministic dynamic membership structure that stores at most $N$ keys of $w$ bits in $S \le N^c$ cells of $w$ bits cannot have constant amortized time in the cell-probe model when $w/\log_2 N \to \infty$ and $\log_2 w/\log_2 N \to 0$; with matching constructions (proved on paper), constant amortized time in space $N^c$ is possible if and only if $w = O(\log N)$ or $w = N^{\Omega(1)}$. The same method gives $\Omega(\min(1/\varepsilon, \log\log\log N))$ probes per operation for $N^{1+\varepsilon}$ cells and $w = 2\lceil\log_2 N\rceil$, and an exact criterion for constant-time deterministic dynamic filters. Preprint, not peer reviewed. 

**New in version 2** (Section 5 of the paper; lower bounds only, each formalised in Lean, with proof outlines in the paper). (i) Randomized structures whose lookups make at most $d$ probes and whose insertions make $O(N)$ cell changes in space $N^c$ need at least $e_d\log_2 N - O(1)$ random bits, or Shannon entropy, for an explicit (very small) constant $e_d$; linear-space amortized versions, per-query, expected-cost and coins-on-demand variants. (ii) A model in which key length, cell width, space and a free internal memory of up to $\sqrt N$ bits are separate parameters; it includes external memory with blocks of $N^{o(1)}$ bits, where deterministic structures need $\omega(1)$ block transfers per operation for keys of $\omega(\log N)$ bits. (iii) Failure probability of randomized structures with unlimited randomness: for example at least $2^{-(\log_2 N)^{25061}}$ in linear space with 2-probe lookups and $O(1)$ cell changes per insertion, and at least $2^{-(\log_2 N)^{O(1)}}$ for long keys and cells of polylogarithmic width; this is related to, but does not prove, a conjecture of Kuszmaul (arXiv:2209.06038). (iv) For deterministic structures whose lookups read memory in $k$ parallel rounds, amortized cost $\Omega((\log\log N/\log\log\log N)^{1/k})$ under the stated conditions (cells of polylogarithmic width, keys of at least $(1+\Omega(1))\log_2 N$ bits, space at most $N\cdot 2^{O(\log N/\log\log N)}$), which exceeds the $\Omega(\log\log\log N)$ of Yingchareonthawornchai and Zuzic for these structures only; for one round and no internal memory, known static non-adaptive lower bounds (Larsen, Pagh, Persiano, Pitassi, Yeo and Zamir, arXiv:2308.16042) already give more. Earlier external-memory lower bounds for membership (Verbin and Zhang, SICOMP 2013; Wei, Yi and Zhang; Iacono and Pătraşcu) concern updates cheaper than one I/O, and that of Verbin and Zhang also holds for randomized structures; (ii) instead allows $O(1)$ I/Os per update and is for deterministic structures only. 

**Background.** Yingchareonthawornchai and Zuzic (arXiv:2612.15100v1) proved $\Omega(\log\log\log N)$ amortized probes for deterministic membership with $O(N)$ cells and $w = 2\lceil\log_2 N\rceil$, a criterion for all $w$ in linear space, and $\Omega(\log\log(1/\varepsilon))$ for $N^{1+\varepsilon}$ cells. Their Section 7 states that the question of constant amortized time in space polynomial in $N$, which they attribute to Sundar (1991), remains open for longer keys. We found no earlier proof of the results above (arXiv, Zenodo/DataCite, GitHub, OpenAlex, web; searched December 16, 2026); this is not a claim of priority. 

**Method.** The argument is that of Yingchareonthawornchai and Zuzic, with the replay lemma replaced by a Delta-Replay lemma whose advice reveals only the sampled cells that changed since a fixed baseline memory, so that space enters the induction only as a factor $C^L$ with $C = S/N$. Version 2 redoes the induction for separate key, cell and internal-memory sizes, combines it with a union bound over a small sub-universe of keys for the failure-probability bounds, and, for parallel reads, removes a whole read round in one replay step, so that the exponent grows singly rather than doubly exponentially in the number of probes. 

**Verification.** Lean 4.36.0 with Mathlib fc4f59e577fe: 26 files, 42,134 lines; `lake build` (18,302 jobs), `lake env lean VerifyAxioms.lean` (all 89 declarations use only propext, Classical.choice, Quot.sound) and `leanchecker` on the seven top-level modules succeed; no sorry, admit, axiom or native_decide. The Lean statements are reproduced in Appendix A of the paper. Python scripts (standard library, exact arithmetic) check the Lean sources and axioms log, recompute the explicit exponents quoted in the paper, check the parameter inequalities of the paper proofs and simulate two constructions; a stress file rejects 18 deliberate mutations. Run `bash reproduce.sh`; on Apple M5 Max, 18 cores, 128 GB, macOS 27.2.1 `verify.py` takes 3.7 to 5.5 s (several runs), `stress.py` 0.37 to 0.6 s and the Lean build about 154 s with Mathlib prebuilt. 

**Scope and limits.** The upper bounds (Theorem 3(c), Theorem 4(b)), the transfer to random-access machines and the paper's own proofs were checked by AI referees, not by peer review; for Theorems 10–14 the Lean proofs are the only complete proofs. The constants in the new results are very small and the results are about orders of growth. Theorem 14 improves on the triple-logarithmic bound only for lookups in a bounded number of parallel rounds; for general structures the gap to the best known upper bound in linear space remains. Most of the Lean code of version 1, and parts of six files of version 2, come from the ancillary formalization of arXiv:2612.15100v1 (CC BY 4.0); `lean/PROVENANCE.md` gives the file-by-file account. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [deterministic-dictionaries-polynomial-space.zip](deterministic-dictionaries-polynomial-space.zip) | 865,190 | `362e83aec7965474e0339af1ee41b62f` |
| [deterministic-dictionaries-polynomial-space.pdf](deterministic-dictionaries-polynomial-space.pdf) | 294,380 | `9b9dcd9bdea232462253ac98b416a737` |

## How to cite

```bibtex
@misc{pullagurla_deterministic_dictionaries_polynomial_space,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Deterministic dictionaries in polynomial space have constant amortized time only for short or very long keys (cell-probe lower bounds verified in Lean)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25279391},
  url          = {https://doi.org/10.5281/zenodo.25279391}
}
```
