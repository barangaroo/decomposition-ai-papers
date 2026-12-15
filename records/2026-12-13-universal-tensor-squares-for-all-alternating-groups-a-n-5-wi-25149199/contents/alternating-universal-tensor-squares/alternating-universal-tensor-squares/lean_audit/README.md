# Lean 4 Audit Logs for the External Upstream Input (`OAI.Saxl.cyclic_saxl_conjecture`)

This archive does not contain a Lean 4 formalization of the new alternating-group theorems proved in this paper. The sole external non-classical theorem imported in the $n \ge 46$ proof is the cyclic staircase support theorem (`OAI.Saxl.cyclic_saxl_conjecture`, corresponding to Theorem 3.1 of OpenAI's unrefereed preprint *A Cyclic Polytabloid Proof of Saxl's Conjecture*, September 24, 2026).

## Archived Audit Files

To document our independent local verification of that external input on 2026-12-13, this directory preserves:

- `check_saxl.lean`: standalone `#check` and `#print axioms` driver importing `OAI.RepresentationTheory.Saxl.Main` from the Apache-2.0 upstream repository `openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (2026-12-12).
- `axioms.log`: verbatim output of `lean check_saxl.lean` under Lean `v4.34.1` (`mathlib4` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`), confirming that `OAI.Saxl.cyclic_saxl_conjecture` and seven related `OAI.Saxl.*` declarations depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, or `native_decide` across all 38 transitive `OAI.RepresentationTheory.Saxl.*` modules (7,558 LOC).
- `leanchecker_saxl_all38.log`: verbatim output of `leanchecker -v OAI.RepresentationTheory.Saxl` (Lean `v4.34.1`, exit code 0, 142.44 s wall time on Apple M5 Max), replaying all 38 `OAI.RepresentationTheory.Saxl.*` modules through the Lean kernel.

## Exact Definition-by-Definition Lean-to-Paper Match (Theorem 9)

All core primitives below in `OAI/RepresentationTheory/Saxl/Model.lean` are byte-for-byte identical to the challenge specification `ComparatorChallenges/Saxl.lean` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`:

| Paper object (Section 3.2) | Lean 4 declaration (`openai/math` commit `0a7d702ba`) | Exact mathematical match |
|---|---|---|
| $B_m$ (1-indexed staircase, size $N_m$) | `OAI.Saxl.staircase m` (`Model.lean:97`) | 0-indexed `{(i, j) : i + j < m}` of cardinality $N_m$. |
| $E_m^{\otimes B_m}$ with position $S_{B_m}$-action | `WordSpace n d` / `wordRep n d` (`Model.lean:14, 17`) | `(Fin n -> Fin d) -> C` with $g e_a = e_{a \circ g^{-1}}$. |
| $v_{C_m}$ (column-alternating tensor) | `polytabloid (stairTableau m)` (`Model.lean:68`, `StaircaseTensor.lean:85`) | `rowWord` (`Model.lean:50`) assigns row $i$, `columnGroup` (`Model.lean:55`) stabilizes column $j$, so columns alternate $\{0, \dots, m-1-j\}$ (matching $v_{C_m}$ up to 0/1 shift and fixed cell numbering). |
| $v_{R_m}$ (row-alternating tensor) | `polytabloid (stairRowTableau m)` (`StaircaseTensor.lean:75, 88`) | `stairRowTableau m = (stairTableau m).trans (staircaseSwap m)` swaps $(i, j) \mapsto (j, i)$; its `rowWord` assigns column $j$ and its `columnGroup` stabilizes row $i$, matching $v_{R_m}$. |
| $w_m = v_{R_m} \otimes v_{C_m}$ (regrouped by position) | `staircaseWord m` (`StaircaseTensor.lean:91`) | `wordTensor _ _ _ (polytabloid (stairRowTableau m) \otimes_C polytabloid (stairTableau m))`; `wordTensorIntertwiner` (`StaircaseTensor.lean:38, 62`) is an $S_{N_m}$-equivariant linear isomorphism. |
| $W_m = \mathbb{C}[S_{B_m}] w_m \subseteq S^{\rho_m} \otimes S^{\rho_m}$ | `staircaseCyclic m` (`StaircaseTensor.lean:94`) | `cyclic (wordRep _ _) (staircaseWord m)` (`Model.lean:26`); embedded injectively into `spechtRep (stairTableau m) \otimes spechtRep (stairTableau m)` by `staircaseToTensor m` (`CyclicTensor.lean:114`). |
| Theorem 9 ($S^\alpha \subset W_m$ for all $\alpha \vdash N_m$) | `OAI.Saxl.CyclicSaxlConjecture` (`CyclicTensor.lean:140`), proved by `OAI.Saxl.cyclic_saxl_conjecture` (`Main.lean:82`) | For every `m >= 1` and `mu : YoungDiagram` with `mu.card = (staircase m).card`, asserts a nonzero `Representation.IntertwiningMap` from `spechtRep (canonicalTableau mu hmu)` ($S^\mu$) into `(staircaseCyclic m).toRepresentation`. |

Note on interface auditing: the theorem statement of `OAI.Saxl.saxl_conjecture` (`Main.lean:88`) matches the challenge statement in `ComparatorChallenges/Saxl.lean` (whose stub replaces the proof with `sorry`) verbatim on the shared `Model.lean` definitions, whereas `OAI.Saxl.cyclic_saxl_conjecture` (`Main.lean:82`) is an internal proved theorem built directly on the same `Model.lean` definitions (`WordSpace`, `wordRep`, `polytabloid`, `spechtRep`, `staircase`) plus `StaircaseTensor.lean` and `CyclicTensor.lean`. Both declarations are checked directly in `axioms.log`.
