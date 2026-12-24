# The least number of complete EFX₀ allocations for five additive agents and seven goods is five; four-agent Lean 4 proofs

Version 2, 24 December 2026 (version 1: 28 November 2026, doi:10.5281/zenodo.24615834). Aditya Reddy Pullagurla, decomposition.ai. Not refereed. This version's DOI: 10.5281/zenodo.25596804.

## What version 2 adds

- **Five agents, seven goods.** The least number of complete EFX₀ allocations (envy-free up to any good, zero-valued goods included) for five agents with additive valuations and seven goods is exactly 5. Lower bound: Neoh and Teh, *Understanding EFX allocations: counting and variants*, AAAI 2025 (arXiv:2504.03951), Theorem 3.8, for m = n + 2. They state it for monotone valuations, but their written proof uses an additive step, so for monotone valuations we claim only the upper bound 5. Upper bound: the positive integer profile in `data/five_seven.json` has exactly 5 complete EFX₀ allocations out of 5⁷ = 78,125, counted by two separately written exhaustive programs (`verify/count_five_seven.py`, `verify/count_five_seven_masks.py`). Neoh and Teh found such instances for n ≤ 4 and reported 14 as the smallest count they found for n = 5.
- **Correction of version 1's prior-work statement.** Version 1 said it knew of no earlier four-agent profile with exactly four EFX₀ allocations for m ≥ 7. M. Flanagan's public working paper and GitHub repositories (github.com/mfflanag1/additive-efx-counting, github.com/mfflanag1/bitsandpieces, folder `efx-exact-counts`) give such profiles at m = 7, 8, 9, 10, and count-n profiles at (5, 8) and (6, 9); they come first. His repository also states Lean kernel checks of the exact counts over all allocations at (4, 7), (4, 8), (4, 9), (5, 8) and (4, 10), stronger than this record's Lean check at m = 10 (four listed allocations only).
- **Existence status updated** with two December 2026 preprints: Cui, Wang and Wei, arXiv:2612.20620 (complete EFX₀ for monotone valuations with m ≤ n + 4), and Y. Li, arXiv:2612.36871 (four additive agents and at most ten goods, partly computer-assisted). Version 1 called four agents with ten goods open.
- **Status of Neoh and Teh's Conjecture 6.1** (at least n EFX allocations): false for general monotone valuations (Akrami et al., arXiv:2604.18216), open for additive valuations.
- File names, comments and printed banners no longer carry internal labels (`data/efx_certs.json`, `lean/audit_axioms.lean`); each Python verifier refuses to run with `python -O`. The Lean proofs and the certificate data are otherwise unchanged.

## What is here

- `paper/`: the note (LaTeX source, TikZ figure and PDF).
- `lean/`: Lean 4.34.1 package `EFX4Lean`, no Mathlib. `exists_complete_efx0_4agents_m_le_7`: every non-negative integer additive profile with 4 agents and m ≤ 7 goods has a complete EFX₀ allocation. **This is a known theorem** (the n = 4 additive case of Mahara, Math. Oper. Res. 49 (2024), Theorem 3 of arXiv:2107.09901); the machine-checked proof is what is new. `four_distinct_favorites_efx0_le_9`: Lemma 5 of Alkassar–Fouz–Mehlhorn (arXiv:2608.08590) for m ≤ 9 (only profiles where the four agents have distinct favourite goods). A sound checker for case-split / Farkas certificates and 15 example regions (m = 5..10), which give no existence result for m = 8, 9, 10.
- `data/efx_certs.json`: integer certificate file of version 1 (four-agent profiles, survivor lists, region certificates). `data/five_seven.json`: the 5 × 7 profile and its five EFX₀ allocations.
- `verify/`: `verifier_v1_py.py` and its C++20 port `verifier_v2_cpp.cpp` (not independent of each other), `count_efx0.py` (separate brute-force counter for the four-agent profiles), `count_five_seven.py` and `count_five_seven_masks.py` (two separate counters for the 5 × 7 profile), `stress.py`, `run_verify.sh`, `run_search.sh`.
- `search/m10_frontier_campaign.cpp`: seeded search over 1,128,480 profiles at m = 10 (version 1's archived search, not rerun and not a claim of this version; existence at m = 10 is claimed in Li's preprint, which supersedes it).
- `PUBLIC_SEARCH_LOG_2026-12-24.md`: the dated prior-work search for version 2.
- `logs/`: logs of the replay from a fresh unzip; `m10_search_v1.log` is version 1's archived search log (evidence only, not rerun).

## How to verify

```
bash verify/run_verify.sh                 # needs elan (Lean 4.34.1), python3, a C++20 compiler; last line: == ALL CHECKS PASSED ==
python3 -I verify/count_five_seven.py      # last line: FIVE-SEVEN COUNT PASS (5 of 78125)
python3 -I verify/count_five_seven_masks.py  # last line: MASK COUNT PASS (5)
python3 -I verify/stress.py                # last line: STRESS PASS (a few minutes)
bash verify/run_search.sh                  # optional, 16 threads: TOTAL_EVALS=1128480 | ... | GLOBAL_MIN_EFX0=4 | FLOOR4_HITS=611
```

Code comments and printed messages in the version 1 programs still use some of their first wording (for example "sharp minimum survivor floor"); the note and this README state what is shown.

## What this does not show

No new existence theorem; no exact value at m = n + 2 for n ≥ 6 (Neoh and Teh's bounds n and n² remain); no lower bound beyond Neoh and Teh's; for four agents and m = 7..10 the value 4 is an upper bound on the minimum, and Flanagan's examples come first.

## AI use

Text and code were produced with substantial help from AI systems. The author directed the work. The version 1 Lean development, certificates and programs were produced by AI agents (Gemini, Google); reviews and the version 2 additions were made with Claude (Anthropic).

## License

Code: MIT (see `LICENSE`). Paper and data: CC BY 4.0.
