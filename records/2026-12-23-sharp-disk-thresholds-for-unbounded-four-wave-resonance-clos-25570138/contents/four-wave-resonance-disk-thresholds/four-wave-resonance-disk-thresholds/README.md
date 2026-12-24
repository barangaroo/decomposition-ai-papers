# Sharp disk thresholds for unbounded four-wave resonance closure in a square periodic tank, with conditional finite-depth and mixed-dispersion results

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. DOI 10.5281/zenodo.25570138. Preprint, not peer reviewed.

## What this archive contains

On the square lattice of wavevectors of a periodic tank, start with every mode in the disk 0 < |k| ≤ s and repeatedly add the fourth mode of any exactly resonant four-wave interaction of deep-water gravity waves whose other three modes are present. The paper proves that the closure is finite for s < 64√2 and unbounded for s ≥ 64√2; if the resonant quartic coefficient of the water-wave Hamiltonian must also be nonzero, the threshold is 400√5 (Theorem D). Just below the thresholds the closures contain 27,288 and 2,519,652 modes. Further unconditional results: least reached radius 1 or 36 from thin far annuli (Theorem A); controllability and randomly forced dynamics of the exact quartic resonant system (Theorems C, P, Q); the exponential rate 2h of the frequency tolerance for unbounded closure at finite depth h (Theorems W, J); a uniquely tuned quartet at finite depth (Theorem I); finite classes for mixed gravity–capillary waves (Theorem M).

Conditional results: Theorems F, L, U, V, Corollary M′, the rigidity lemma and one case of Theorem R assume one or more of three unrefereed OpenAI preprints (dated 9 and 11 December 2026, added to github.com/openai/math on 12 December 2026) (Schanuel's conjecture, Theorem 1.1; The abc conjecture, Theorem B; Vojta's conjecture and strong Bombieri–Lang, Theorem A). The inputs are stated exactly in Section 12 of the paper and each conditional statement names the inputs it uses.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper. Figure 1 is TikZ code inside the source. |
| `verify/check.py` | Exact replay of the Theorem D witnesses; runs the two independent disk programs `verify-a.mjs` and `verify-b.mjs` (closure counts, finite exclusion, interval and finite-field coefficient tests, replication core of exactly 20 class-5 orbits, normalized bound 1/37778, chord-test integers below 2^53), the inward construction `verify-inverse.mjs` (Theorem A), the depth enclosures `verify-depth.mjs` and `verify-unique-depth.mjs` (Theorem I) and arithmetic examples of Section 10. |
| `verify/verify-width.py`, `verify/coefficient_series.py` | Laurent coefficients for Theorem W (symbolic and exact rational), integer tridents, parity bases and contact inequalities. |
| `verify/stress.py`, `verify/stress.mjs` | Refusal of `python -O`, base cases, three mutated controls, sixteen damaged witnesses that must be rejected for the intended reason, and permutation tests of all 1,005 forward rows. |
| `verify/witness.mjs`, `verify/method-a.mjs`, `verify/method-b.mjs` | The integer witness and the two independent implementations. |
| `verify/depth-enclosures.json`, `verify/inverse-checks.json` | Raw outputs recorded for inspection; not read by the checks. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-23.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 with SymPy, and Node.js (no packages). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 verify-width.py
python3 stress.py
```

On the development machine these take about 8, 1 and 4 seconds. Their last lines, printed only after all assertions hold, are

```
Replayed both disk tests, the inward construction, depth enclosures and arithmetic examples.
Contact tuples checked (92, 23)
Two permutations of every forward row checked by intervals and by finite-field projection.
```

## What is not checked by code

The reductions from the theorems to the finite computations, the limit arguments, the probability statements and all conditional deductions are written proofs in the paper. The two programs for Theorem D share the integer witness. The conditional statements depend on the three unrefereed inputs, which this work does not verify.
