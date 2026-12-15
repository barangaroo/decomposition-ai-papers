# Complete EFX₀ allocations for four additive agents: a Lean 4 formalization for at most seven goods, of the four-distinct-favourites lemma for at most nine goods, and profiles with exactly four EFX₀ allocations for 5 ≤ m ≤ 10

**DOI:** [10.5281/zenodo.24615834](https://doi.org/10.5281/zenodo.24615834)  
**Zenodo record:** https://zenodo.org/records/24615834  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-28  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [efx0-4agents-lean-v1.zip](efx0-4agents-lean-v1.zip) (372,639 bytes, md5 `72fa1a670e18285b4ba2d9ae9bb0caec`)
- [efx0-4agents-lean.pdf](efx0-4agents-lean.pdf) (105,464 bytes, md5 `9aa074c924a37449bc1a1be4cc4e7159`)

## Description

We give a Lean 4.34.1 proof, without Mathlib, that every profile of non-negative integer additive valuations with four agents and $m \le 7$ goods has a complete $\mathrm{EFX}_0$ allocation (envy-free up to any good, zero-valued goods included). This is not a new theorem: it is the four-agent additive case of Mahara's theorem for $m \le n+3$ (Math. Oper. Res. 49 (2024), Theorem 3 of arXiv:2107.09901), and existence for four additive agents is known up to $m \le 9$ (Alkassar, Fouz and Mehlhorn, arXiv:2608.08590). We also formalize their Lemma 5 (four distinct favourite goods, $m \le 9$), which they left for future formalization. The kernel accepts both with the axioms propext, Classical.choice, Quot.sound only.
Computational result. For each $m = 5, \dots, 10$ we give a positive integer $4 \times m$ profile with exactly $4$ complete $\mathrm{EFX}_0$ allocations out of $4^m$, counted by exhaustive enumeration in three programs (two of which share a source). For $m = 5, 6$ this meets the lower bound $n = 4$ of Neoh and Teh (AAAI 2025, arXiv:2504.03951); for $m = 7, \dots, 10$ it is an upper bound on the minimum, consistent with their Conjecture 6.1 (at least $n$ EFX allocations). A seeded, non-uniform sample of $1{,}128{,}480$ profiles at $m = 10$ found none without an $\mathrm{EFX}_0$ allocation; $m = 10$ remains open.
What this does not show. No new existence theorem; no Lean existence result for all profiles with $m = 8, 9, 10$; no lower bound on the number of $\mathrm{EFX}_0$ allocations beyond Neoh and Teh's; the Lean statements are over integers (rationals after clearing denominators; the real case is not formalized); nothing about submodular or general valuations.
How to verify. Unzip and run bash verify/run_verify.sh (needs elan, python3, a C++20 compiler); expected last line == ALL CHECKS PASSED ==, about 72 seconds on an Apple M5 Max. bash verify/run_search.sh reruns the $m = 10$ sample (34 seconds). This note has not been refereed.
