# Lean 4 Audit Logs and Definition-Faithfulness Check (`OAI.RepresentationTheory.VertexAlgebra`)

This archive does not contain a Lean 4 formalization of the new unitary vertex operator superalgebra (VOSA) theorems proved in this paper.

## Attribution and comparator boundary

OpenAI's unrefereed preprint *Strongly rational unitary vertex operator algebras and conformal nets* (September 25, 2026), its scope document `lean/docs/280.md`, and its comparator challenge `ComparatorChallenges/VertexAlgebraNet.lean` (`OAI.MinimalVertex.main`) all assume a **strongly rational** bosonic VOA (`IsStronglyRational`). They do not state a non-rational $C_2$-cofinite result in print.

Our non-rational $C_2$-cofinite VOSA results (Theorem 1 and Propositions 5--6) import **three internal Lean 4 lemmas** from `github.com/openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache-2.0):

1. `OAI.StronglyRationalVOA.CFTTypeVOA.UnitaryStructure.cklwStrongLocal_and_conformalNet` (`ConformalNetContinuation.lean:76`)
2. `OAI.StronglyRationalVOA.CFTTypeVOA.GradingRestrictedModule.UnitaryStructure.optimal_quasiPrimary_energyBound` (`ModuleOptimalEnergy.lean:59`)
3. `OAI.StronglyRationalVOA.CFTTypeVOA.GradingRestrictedModule.UnitaryStructure.current_linear_energyBound` (`ModuleCurrentEnergy.lean:16`)

Because `ComparatorChallenges/VertexAlgebraNet.lean` certifies only `main` (which calls `MainClauseOne.lean:13` `source_main_clause_one`, forwarding `hSR.2.2 : A.toVertexAlgebra.C2Cofinite`), and because `GradingRestrictedModule` and `GradingRestrictedModule.UnitaryStructure` (`ModuleEnergyModel.lean:12,61`) sit **outside** `ComparatorChallenges/VertexAlgebraNet.lean`, these three $C_2$-only lemmas were not vetted by the comparator. (When $V_{\bar 0}$ is strongly rational---as in Corollaries 2 and 3---the bosonic inputs appear directly in OpenAI's preprint Theorems 1.1 and 3.1 and Corollary 3.4.)

## Definition-by-definition faithfulness audit

Every structure appearing in the signatures of the three internal lemmas was checked line-by-line against `ComparatorChallenges/VertexAlgebraNet.lean`, `MinimalComparator.lean`, and standard VOA/VOSA references (`arXiv:1503.01260v4`, `arXiv:2103.16475v5`, `arXiv:2304.14263v3`):

| Lean 4 structure / predicate | Source location | Comparator status | Correspondence verified |
| :--- | :--- | :--- | :--- |
| `VertexAlgebra`, `C2Cofinite` | `VacuumMemNegative.lean:41-49` | Identical in `VertexAlgebraNet.lean:27-49` | Vacuum, creation, Jacobi identity, `FiniteDimensional ℂ (V ⧸ A.c2)` |
| `CFTTypeVOA` | `VacuumMemNegative.lean:116-137` | Identical in `VertexAlgebraNet.lean:97-118` | $\mathbb{N}$-grading, finite weight spaces, $V_0 = \mathbb{C}\Omega$, Virasoro, $L_{-1}$-translation |
| `CFTTypeVOA.UnitaryStructure` | `BlockGrowth.lean:416-430` | Identical in `VertexAlgebraNet.lean:161-175` | Antilinear involution `pct`, `‖A.vacuum‖ = 1`, invariant form |
| `CKLWStrongLocal`, `IrreducibleConformalNetStructure` | `GraphCommutants.lean:173`, `NetAxioms.lean:47` | Proven equivalent in `MinimalComparator.lean:573-674` | `CKLWStrongLocal_eq`, `intervalAlgebra_eq`, `netStructure_of_original` |
| `WeakModule` | `VacuumMemNegative.lean:75-79` | Identical in `VertexAlgebraNet.lean:72-76` | `StateField V W`, `vacuum_mode`, `ModuleJacobiIdentity` |
| `GradingRestrictedModule` | `ModuleEnergyModel.lean:12-20` | **Outside** `VertexAlgebraNet.lean` | Extends `WeakModule`; `grade : ℂ → Submodule`, internal sum, finite weight spaces, $L_0|_{W_z} = z$, `weights_bounded_below` |
| `GradingRestrictedModule.UnitaryStructure` | `ModuleEnergyModel.lean:61-67` | **Outside** `VertexAlgebraNet.lean` | `inner ℂ (mode M.fields a n x) y = inner ℂ x ((-1)^d • ∑ (j!)⁻¹ • mode M.fields ((L_1^j (U.pct a))) (2d - j - n - 2) y)` |

Specifically verified for the non-comparator module structures on $A = V_{\bar 0}$ acting on $W = V = V_{\bar 0} \oplus V_{\bar 1}$:
- Mathlib's `inner ℂ x y` is conjugate-linear in `x` and linear in `y`, matching $(\cdot \mid \cdot)$ in `arXiv:2304.14263v3`; scaling $a \mapsto \lambda a$ produces $\bar\lambda$ on both sides via `U.pct : V →ₛₗ[starRingEnd ℂ] V`, and for even $a \in (V_{\bar 0})_d$ ($d \in \mathbb{Z}_{\ge 0}$) we have $(-1)^{2d^2+d} = (-1)^d$.
- `physicalMode a d m := mode M.fields a (m + d - 1)` (`ModuleEnergyModel.lean:37`) equals $a_m$ (hence $a_0$ at $m = 0$); `energyShift := 1 + M.virasoroMode 0` (`ModuleEnergyModel.lean:39`) acts as $(1 + h)$ on $V_h$; `EnergyBand := {t : ℝ // 0 ≤ t ∧ t < 1}` (`ModuleBands.lean:10`) accommodates both $\tau = 0$ ($V_{\bar 0}$) and $\tau = \tfrac{1}{2}$ ($V_{\bar 1}$).

## Archived independent kernel verification logs (2026-12-13)

- `check_vosa.lean`: standalone `#check` and `#print axioms` driver importing `MainClauseOne`, `ConformalNetContinuation`, `ModuleOptimalEnergy`, and `ModuleCurrentEnergy`.
- `axioms.log`: verbatim output of `lake env lean check_vosa.lean` under Lean `v4.34.1`, confirming that all four audited declarations (`source_main_clause_one`, `cklwStrongLocal_and_conformalNet`, `optimal_quasiPrimary_energyBound`, and `current_linear_energyBound`) depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, or `native_decide` across all 143 modules, and confirming directly from the `#check` signatures that the three internal lemmas require only `C2Cofinite`.
- `leanchecker_vosa.log`: verbatim output of `lake env leanchecker` on all four modules (Lean `v4.34.1`, exit code `0`, `111.40 s` wall clock on Apple M5 Max).
