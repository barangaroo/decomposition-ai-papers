# Plane colouring with arithmetic constraints

Certificates and verifiers for four statements about colouring subsets of the plane.
Start with `paper/plane-colouring-arithmetic.pdf` (6 pages). Author: Aditya Reddy Pullagurla, 2 December 2026.

| | Statement | Label | Certificate |
|---|---|---|---|
| (A) | With colours 1-5 avoiding distance 1 and colour 6 avoiding distance d, the plane is six-colourable for every d in [3023/10000, 757/2500] ∪ [783/2500, 6671/10000] = [0.3023, 0.3028] ∪ [0.3132, 0.6671] | Computational result (exact) | `x114/snapped/` |
| (B) | χ(Z × (Z + √11 Z), 30) = 4 while max_N χ(Z × √N Z, 30) = 3; hence χ(Q × Q(√11), 1) = 4 and χ(Q × R, 1) ≥ 4 | Theorem | `rational-horizontal/witness.json` |
| (C) | χ(Z × (√3 Z + √5 Z), 42) = 4; hence χ(Q × (√3 Q + √5 Q), 1) = 4 | Theorem | `rational-horizontal/distance-42-*.json` |
| (D) | A 6-chromatic unit-distance graph in Z[1/D][u_j, u_j^-1] (units u_j with rational traces, D = lcm of trace denominators) needs 30 \| D; χ(H_25) = 5 | Remark (method due to S. Galán) | `verify/cr_denominator_test.py` |

**Prior work for (A).** Published: [0.354, 0.657] (Mundinger, Pokutta, Spiegel, Zimmer, arXiv:2404.05509).
Unrefereed Zenodo record of 10 November 2026 (C. Crocker, doi:10.5281/zenodo.24098033): [0.32113, 0.39188] and
[0.655, 0.6719], so [0.32113, 0.6719] together with the published range. Relative to both, (A) adds
[0.3023, 0.3028] ∪ [0.3132, 0.32113). Our upper end 0.6671 is below 0.6719.

**Scope.** χ(Q × R, 1) = 4 is **not** proved; only the lower bound. For (C) the finite certificate is the proof
of the lower bound; the character-lemma argument in `notes/distance-42.md` was not independently checked.
(D) is a necessary condition only. No specialist has reviewed this package.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the note (`.tex`, `.pdf`) |
| `x114/snapped/snapped_00..05.json` | the six exact tiling certificates (rational lattice basis, tiles with rational vertices, colour-6 interval) |
| `x114/candidates/x6_cert_00..05_*.json` | the raw search output (45-digit decimals) from which the certificates were produced |
| `x114/verify_x6_exact.py` | the lab's exact verifier. **Takes the raw candidate format** (key `A`); on a snapped file it stops with `KeyError: 'A'`. With a second argument it writes the snapped certificate |
| `verify/cr_x6_tilings.py` | separately written exact verifier; takes the snapped certificates |
| `rational-horizontal/witness.json` | (B): 68 triples (x, y, z) for the points (x, 6y + z√11) at distance 30 (equivalently (x/30, (6y+z√11)/30) at distance 1), a 4-colouring, and a 3-colouring of each vertex-deleted subgraph |
| `rational-horizontal/distance-42-points.json`, `distance-42-colours.json` | (C): 101 triples (x, b, c) for the points (x, b√3 + c√5) at distance 42, and a 4-colouring |
| `rational-horizontal/verify.py`, `verify42.py` | the lab's checkers for (B) and (C) |
| `verify/cr_lattice_witnesses.py` | separately written checker for (B) and (C): regenerates all edges from exact integer conditions, exhausts 3-colourings by backtracking (and by CaDiCaL if `python-sat` is installed), checks vertex-criticality and the d = 42 lattice rule |
| `verify/cr_single_radical_and_h25.py` | single-radical bound χ(Z × √N Z, d) ≤ 3 for squarefree N ≤ 400, d ≤ 90; triangle in Z × √3 Z at d = 30; χ(H_25) ≥ 5 by an exact Hoffman bound (and CaDiCaL if available) |
| `verify/cr_denominator_test.py` | exhaustive finite-field checks for (D) at p = 2, 3, 5 and the Polymath trace denominators |
| `verify/run_all.py` | runs everything above |
| `notes/` | lab notes for (B), (C) and the denominator-test section for (D), with headers saying what was checked |
| `logs/gate/` | logs of the independent gate check of 2 December 2026 (re-runs of the lab verifiers and the clean-room verifiers, mutation tests, input hashes). Paths are lab-relative |
| `logs/package_run/` | logs of `run_all.py` on this package (2 December 2026); `summary.txt` is its console output |
| `SHA256SUMS` | hashes of every file |

## How to verify

```
python3 verify/run_all.py            # everything; prints one PASS line per check
python3 verify/run_all.py --quick    # (B), (C), (D) only, a few seconds
```
Expected last line: `ALL CHECKS PASSED in ... s`. The full run took 402 s (about 7 minutes) with two
parallel jobs on an Apple laptop. Python 3 standard library only; `pip install python-sat` adds the CaDiCaL checks.

Single checks:
```
cd rational-horizontal && python3 verify.py && python3 verify42.py distance-42-points.json distance-42-colours.json && cd ..
python3 verify/cr_lattice_witnesses.py
python3 verify/cr_single_radical_and_h25.py
python3 verify/cr_denominator_test.py
python3 verify/cr_x6_tilings.py x114/snapped/snapped_03.json       # one tiling, a few minutes
cd x114 && python3 verify_x6_exact.py candidates/x6_cert_03_M9_K6_interval_0.3212_0.3918.json
```

## Changes made when packaging

- `x114/snapped/*.json`: the `source` field (a local absolute path) was replaced by the relative path of the
  candidate. All other content is identical to the lab files and to the files regenerated in the gate re-run.
  The gate's `rerun_hashes.txt` therefore lists different hashes for these six files.
- `verify/cr_lattice_witnesses.py`: data path made relative; CaDiCaL check skipped if `python-sat` is missing.
- `verify/cr_single_radical_and_h25.py`: added the exact Hoffman-bound check for H_25 (standard library);
  CaDiCaL check skipped if `python-sat` is missing.
- `verify/run_all.py`, this README and the paper were written for the package.
- Logs: local absolute paths replaced by lab-relative paths.

## Licence

Text, data and certificates: CC BY 4.0. Code: MIT (`LICENSE-CODE`).
Programs and text were produced with substantial help from AI assistants, including Claude (Anthropic); the author directed the work.
