# Complete EFX_0 allocations for four additive agents: Lean 4 formalization and profiles with exactly four EFX_0 allocations

Version 1, 2026-11-28. Aditya Reddy Pullagurla. Not refereed.

## What is here

- `paper/`: the note (LaTeX source and PDF).
- `lean/`: Lean 4.34.1 package `EFX4Lean`, no Mathlib. Main statements:
  - `exists_complete_efx0_4agents_m_le_7`: every non-negative integer additive profile with 4 agents and m ≤ 7 goods has a complete EFX_0 allocation. **This is a known theorem** (the n = 4 additive case of Mahara, Math. Oper. Res. 49 (2024), Theorem 3 of arXiv:2107.09901, m ≤ n+3). What is new is the machine-checked proof.
  - `four_distinct_favorites_efx0_le_9`: Lemma 5 of Alkassar–Fouz–Mehlhorn (arXiv:2608.08590) for m ≤ 9, which they left for future formalization. It covers only profiles where the four agents have distinct favourite goods.
  - A sound checker for case-split / Farkas certificates and 15 example regions (m = 5..10). The regions are examples and give no existence result for m = 8, 9, 10.
- `data/x76_efx_certs.json`: integer certificate file (profiles, survivor lists, region certificates).
- `verify/`: `verifier_v1_py.py` (Python), `verifier_v2_cpp.cpp` (a C++20 port of it, so not independent of V1), `count_efx0.py` (a separately written brute-force counter), `run_verify.sh`, `run_search.sh`.
- `search/m10_frontier_campaign.cpp`: seeded search over 1,128,480 profiles at m = 10.
- `logs/`: logs of our runs.

## Results, with their limits

1. Lean: m ≤ 7 existence and the four-distinct-favourites lemma for m ≤ 9 (above). Axioms: subset of `propext`, `Classical.choice`, `Quot.sound`. The audit covers 46 named declarations, of which 5 are tamper-rejection lemmas and 15 are kernel evaluations of region data; it is not a count of independent theorems. The rational version is stated for the integer matrix after clearing denominators; the real case is not formalized.
2. Computational: for each m = 5..10, a positive integer profile with exactly 4 complete EFX_0 allocations (plus a second m = 10 profile with zero entries), counted by exhaustive enumeration in all three programs. For m = 5, 6 this meets the lower bound n of Neoh–Teh (AAAI 2025); for m = 7..10 it is an upper bound on the minimum, consistent with their Conjecture 6.1. Lean checks only that the four listed m = 10 allocations are EFX_0, not that the other allocations are not.
3. Computational: 1,128,480 seeded profiles at m = 10, 0 without an EFX_0 allocation, minimum count 4 (611 profiles). The sample is not uniform; the printed "1,183,297,044,480 allocation checks" is nominal (profiles × 4^10, the enumeration prunes). The family named `F6_submodular_linearized_proj` is additive random data with some zeros, unrelated to submodular valuations. m = 10 existence remains open.

## How to verify

```
bash verify/run_verify.sh     # expected last line: == ALL CHECKS PASSED ==   (~80 s, Apple M5 Max)
bash verify/run_search.sh     # expected: TOTAL_EVALS=1128480 | ... | COUNTEREXAMPLES=0 | GLOBAL_MIN_EFX0=4 | FLOOR4_HITS=611 | ...
```

Code comments and printed messages in the programs come from the lab's first version and still use its earlier, stronger wording (for example "sharp minimum survivor floor"); the note and this README state what is shown.

## AI use

The Lean development, certificates and programs were produced by AI agents (Gemini, Google) in the author's lab. An independent review with Claude (Anthropic) checked the claims against the literature, wrote `count_efx0.py`, re-ran every check and rewrote the note and README.

## License

Code: MIT (see `LICENSE`). Paper and data: CC BY 4.0.
