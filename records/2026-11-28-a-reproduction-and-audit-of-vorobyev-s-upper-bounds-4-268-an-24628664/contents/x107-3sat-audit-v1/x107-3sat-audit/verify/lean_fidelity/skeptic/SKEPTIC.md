# Skeptic review of the lean-fidelity audit (X-107)

Folder: `verify/lean_fidelity/skeptic`. I did not edit any lean-fidelity file and wrote nothing under `lit/`.

## What I re-ran or re-derived myself

1. **Source integrity.** The repo HEAD is `00681951` (tag v2.0.1). I ran `git hash-object` on all 250 tracked .lean/.toml/.json
   files and compared each with `HEAD:<path>`. None differ, and there are no untracked sources. The `lean/` tree
   at v1.0.0 is identical to HEAD (`git diff --stat v1.0.0 HEAD -- lean/` is empty), so the v1 Lean code is the v1 release.
   I used only read-only git commands. I did not run `git status`, which can write the index.
2. **Definitions.** I read `SatKUpper/Model.lean`, v1 `SatUpper/Model.lean`, `SatFinal/Endpoint.lean`,
   `SatFinal/PolynomialNumerics/Endpoint.lean`, v1 `Threshold.lean` and `SatUpper/Local.lean` line by line. The unfolding in
   FIDELITY.md is correct: an injective ordered triple, a Bool that is the falsifying value, Satisfiable = there is an
   assignment satisfying all clauses, and probability = #sat / #tuples over `Fin M -> legal clause`. `Local.lean` holds
   only real inequalities and no instances, and v1 and v2 have identical copies of it.
3. **Their Lean files recompiled from my folder** (`SanityV2.lean`, `FinalV2.lean`): rc=0, with the same `#check` and
   axiom output (`SanityV2.rerun.log`, `FinalV2.rerun.log`).
4. **Independent restatement, v2** (`SkepticV2.lean`, log `SkepticV2.log`). I wrote it without the author's names
   `Satisfiable`, `Violates`, `forget`, `LegalFormula` or `satisfiabilityProbability`, using the literal semantics
   "literal true iff sigma x != bit" and the real floor `⌊(853357/200000)·n⌋₊`. Results:
   - `probA_eq`: my probability equals `SatKUpper.Model.satisfiabilityProbability 3 n M` for all n, M.
   - `v2_independent`: my statement follows from the author's theorem.
   - `v2_independent_B`: the same limit under the **opposite** sign convention ("bit = true means a positive literal"),
     at `⌊(4.266785:ℝ)·n⌋₊`. This is proved through a sign-flip bijection (`probA_eq_probB`), so the meaning of the Bool
     cannot matter.
   - Non-vacuity checks: `probA_one`: P(n,1)=1 for **every** n ≥ 3, not just n=3. `probA_3_8_pos` and
     `probA_3_8_lt_one`: 0 < P(3,8) < 1, so the probability takes a value strictly between 0 and 1.
   - Every theorem depends only on `[propext, Classical.choice, Quot.sound]`.
5. **v1 final theorem axiom check.** lean-fidelity listed this as not done. Since then the main session's
   `lake build SatUpper` in `lit/repo/lean` has produced `SatUpper/Threshold.olean` (20:24). `SkepticV1.lean`, run with
   LEAN_PATH set to the v1 tree's own oleans, gives:
   - `#check`: `Tendsto (fun n => SatUpper.satisfiabilityProbability n (1067*n/250)) atTop (nhds 0)`.
   - `#print axioms` on `satisfiabilityProbability_4268_tendsto_zero` and on `upperBound_4268`:
     `[propext, Classical.choice, Quot.sound]`.
   - `v1_independent`: the same limit for my own unfolded probability at `⌊(4.268:ℝ)·n⌋₊`, with the same axioms.
6. **Re-elaboration of the top source files** from copies in `recheck/`: SatFinal/Endpoint, PolynomialNumerics/Endpoint,
   SatKUpper/Model and the v2 SatUpper/Model. All give rc=0 with no errors. This checks only those files against the
   imported oleans. It is not a rebuild of the chain.
7. **Grep audit redone** (`grep_audit.py` strips comments first; output in `grep_audit.out`). File counts are 61 and 166,
   which is correct. Searched for: axiom, sorry, admit, native_decide, ofReduceBool, implemented_by, extern, unsafe,
   opaque, macro, elab, syntax, notation, partial, initialize, csimp, #eval, run_cmd and import Lean. There are none in
   either tree. set_option: only maxHeartbeats 0 and maxRecDepth 100000, in 3 files in v1 and 81 in v2, all under
   PolynomialNumerics. Every `instance` and the single `attribute [instance]` is an `IsProbabilityMeasure`. The
   lakefile has no extra args, and the manifests and toolchains are identical.
8. **Exact small counts in Python** (`count_check.py`, Fractions and integers): 48 legal clauses for n=3. Each clause
   forbids exactly one assignment, and each assignment is forbidden by exactly 6 clauses. Brute force gives M=1 48/48 and
   M=2 2304/2304. The n=3, M=8 unsatisfiable fraction is 8!·6^8/48^8 = 315/131072, which confirms their unproved remark.

## Refuted or corrected details (none changes the verdict)

- **`decide +kernel` count in v2 is 89, not 88.** `grep -o` and my comment-stripped count both give 89 occurrences in 80
  files, for example ScalarChecks.lean has 6, including an inline one at line 25. All are in SatFinal/PolynomialNumerics.
  The v1 count of 2 is correct.
- **"There are no deriving instances."** This is true only for Model and Local as scoped. `SatKUpper/TaylorExponential.lean:16`
  has `deriving DecidableEq, Repr` on a new structure `State`. It is harmless, because it is a new type and overrides no
  standard instance. The summary line "Nothing overrides Decidable or Fintype" still holds.
- **The v1 final theorem was not checked by them.** This is now closed: its axioms are standard (item 5).
- **"v1 has no build in the repo"** was true when they ran. It is now out of date because the main session has built v1.

## Independence concerns

- `FinalV2.lean`'s "statement I typed myself" reuses the author's constant `SatKUpper.Model.satisfiabilityProbability`,
  so it only shows that the `#check` output matches. The independence comes from their separate `#print` unfolding plus
  `SanityV2` (`satisfiable_iff`). My `SkepticV2`/`SkepticV1` restatements avoid the author's names entirely and close this.
- Every axiom check, theirs and mine, trusts oleans produced by the main session's lake builds. Lean does not re-check
  imported oleans with the kernel. No lean4checker or replay was run, and no tool was downloaded. A full independent
  rebuild of the 166 v2 files and 61 v1 files was not done. The heavy `decide +kernel` numerics files were therefore
  checked once, by the author's build, and not again here.
- The equivalence of the ordered-triple model with the paper's "choose three distinct variables" (an unordered set) is
  argued on paper: each unordered signed clause has exactly 6 ordered representatives, and satisfiability does not
  depend on order. It is not proved in Lean. The same holds for the with-replacement versus distinct-clauses model
  transfer, which no one proves.

## Verdict on the lean-fidelity result

The main claims stand: the statements are faithful, they are not vacuous, the axioms are standard, v1 and v2 use the same
model, and the README and paper match apart from the stated cosmetic issues. Two small corrections: the v2
`decide +kernel` count is 89, and the "no deriving" wording is too broad. The gap on the v1 final theorem is now closed.
