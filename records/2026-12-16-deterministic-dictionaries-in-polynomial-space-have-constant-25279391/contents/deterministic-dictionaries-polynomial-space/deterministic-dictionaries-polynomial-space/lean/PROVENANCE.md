# Provenance of the Lean sources

Upstream: ancillary files of S. Yingchareonthawornchai and G. Zuzic, *Constant-Time Dynamic Dictionaries Need Randomness*, arXiv:2612.15100v1 (folder `anc/`, licensed CC BY 4.0 like the paper). Upstream used Lean v4.37.0-rc1 with cslib-frontier; this project uses Lean v4.36.0 with Mathlib only.

Changed lines are counted with `diff` (lines removed plus lines added) against the upstream file of the same name in `anc/Solution/`. Files not listed under upstream are new. The ten files of version 1 are unchanged in version 2; the sixteen files marked "version 2" were added and import only Mathlib and the files of this project. Six of them are adapted from an upstream file, named in the table, whose argument they redo for the model with separate key, cell and internal-memory sizes or for parallel reads; changed lines are counted against that upstream file. Similarity screens found no substantial overlap between upstream files and the other ten, except as noted for `Decoupled/Defs.lean`. Upstream files `Bridge.lean`, `UpperBounds.lean`, `UpperBounds/`, `Challenge.lean` and `Solution.lean` are not included.

| File | Lines here | Upstream lines | Changed lines | Status |
|---|---|---|---|---|
| `Solution/CacheStruct.lean` | 231 | 231 | 0 | identical to upstream |
| `Solution/CleanState.lean` | 2040 | 1516 | 524 | modified from upstream |
| `Solution/Defs.lean` | 251 | 211 | 40 | modified from upstream |
| `Solution/DeltaReplayTheorems.lean` | 3270 | - | - | new (this work) |
| `Solution/DepthCollapse.lean` | 1315 | 1038 | 1093 | modified from upstream |
| `Solution/Endgame.lean` | 731 | 611 | 216 | modified from upstream |
| `Solution/FirstProbe.lean` | 1276 | 1276 | 4 | modified from upstream |
| `Solution/InductiveBound.lean` | 2281 | 2253 | 190 | modified from upstream |
| `Solution/Params.lean` | 1428 | 1403 | 403 | modified from upstream |
| `Solution/Prelims.lean` | 792 | 792 | 8 | modified from upstream |
| `Solution/RandomnessBounds.lean` | 3272 | - | - | new (this work, version 2) |
| `Solution/RealisticRandomness.lean` | 2252 | - | - | new (this work, version 2) |
| `Solution/Decoupled/Defs.lean` | 1367 | - | - | new (this work, version 2); about one fifth of its lines longer than 25 characters also occur in upstream `CleanState.lean` or `CacheStruct.lean` |
| `Solution/Decoupled/FirstProbe.lean` | 1165 | 1276 (`FirstProbe.lean`) | 1337 | adapted from upstream `Solution/FirstProbe.lean` (version 2) |
| `Solution/Decoupled/DepthCollapse.lean` | 1063 | 1038 (`DepthCollapse.lean`) | 1487 | adapted from upstream `Solution/DepthCollapse.lean` (version 2) |
| `Solution/Decoupled/Params.lean` | 928 | 1403 (`Params.lean`) | 1417 | adapted from upstream `Solution/Params.lean` (version 2) |
| `Solution/Decoupled/InductiveBound.lean` | 2268 | 2253 (`InductiveBound.lean`) | 733 | adapted from upstream `Solution/InductiveBound.lean` (version 2) |
| `Solution/Decoupled/Theorems.lean` | 2181 | - | - | new (this work, version 2) |
| `Solution/Decoupled/FailureProb.lean` | 3113 | - | - | new (this work, version 2) |
| `Solution/Parallel/Defs.lean` | 1151 | - | - | new (this work, version 2) |
| `Solution/Parallel/FirstProbe.lean` | 248 | - | - | new (this work, version 2) |
| `Solution/Parallel/DepthCollapse.lean` | 1283 | 1038 (`DepthCollapse.lean`) | 1803 | adapted from upstream `Solution/DepthCollapse.lean` (version 2) |
| `Solution/Parallel/Params.lean` | 1582 | - | - | new (this work, version 2) |
| `Solution/Parallel/InductiveBound.lean` | 2125 | 2253 (`InductiveBound.lean`) | 2332 | adapted from upstream `Solution/InductiveBound.lean` (version 2) |
| `Solution/Parallel/Theorems.lean` | 3480 | - | - | new (this work, version 2) |
| `Solution/Parallel/FailureProb.lean` | 1041 | - | - | new (this work, version 2) |
| `VerifyAxioms.lean`, `lakefile.toml`, `lake-manifest.json` | | - | - | new (this work) |

Changes in modified files are by the author of this archive (with AI assistance) and are released under CC BY 4.0, as is the upstream material.
