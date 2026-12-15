# X-107 Lean statement-fidelity audit (v1 4.268 and v2 4.266785)

Repo: `lit/repo` (read-only). Paths below are relative to it. Test files are in this folder.

## 1. Final statements, unfolded to Mathlib primitives

### v1: `lean/SatUpper/Threshold.lean`
```
theorem SatUpper.satisfiabilityProbability_4268_tendsto_zero :
  Filter.Tendsto (fun n : ℕ => satisfiabilityProbability n (1067*n/250)) atTop (nhds 0)
```
It is proved as `upperBound_4268 : CandidateUpperBound`, and `CandidateUpperBound` unfolds by
definition, with `clauseCount n := 1067*n/250`, to the same proposition.
Definitions, all in `lean/SatUpper/Model.lean` (my test prints them back with `#print`):

* `Assignment n := Fin n → Bool`.
* `Clause n := {v : Fin 3 → Fin n // Function.Injective v} × (Fin 3 → Bool)`. This is an ordered
  triple of pairwise distinct variables plus a sign vector. There are n(n-1)(n-2)·8 such clauses.
  This is proved in Lean for every n (`card_clause`).
* `Formula n M := Fin M → Clause n`. An ordered M-tuple with no distinctness constraint, so
  repeated clauses are allowed. There are (8·n(n-1)(n-2))^M formulas (`card_formula`).
* `Violates σ c := ∀ j : Fin 3, σ (c.1.val j) = c.2 j`. The Bool is the **falsifying** value.
  Literal j is `x_{v j}` when the sign is false and `¬x_{v j}` when it is true. Lean proves
  `¬Violates σ c ↔ ∃ j, σ(v j) = !(sign j)` (`not_violates_iff`), which says a clause is
  satisfied iff some literal is true.
* `Satisfies σ F := ∀ i, ¬Violates σ (F i)`.
* `Satisfiable F := ∃ σ, Satisfies σ F`. This is the standard definition, neither stronger nor
  weaker.
* `satisfiabilityProbability n M := #{F : Formula n M | Satisfiable F} / #(Formula n M)` in ℝ,
  with the filter decided classically. This is exactly the uniform probability on M-tuples of
  legal clauses, which is the iid uniform law on legal clauses.

### v2: `bound-4266785/lean/SatFinal/Endpoint.lean`
```
theorem SatFinal.satisfiabilityProbability_tendsto_zero :
  Filter.Tendsto (fun n : ℕ => SatKUpper.Model.satisfiabilityProbability 3 n (853357*n/200000)) atTop (nhds 0)
```
`FinalV2.lean` re-elaborated this against a statement I typed myself. `#check` printed exactly the
form above. `#print axioms` gives only `[propext, Classical.choice, Quot.sound]`.
Definitions, all in `SatKUpper/Model.lean`, with k = 3:

* `Clause k n := Fin k → Fin n × Bool`.
* `LegalClause k n := {c // Function.Injective (fun j => (c j).1)}`.
* `LegalFormula k n M := Fin M → LegalClause k n`.
* `Violates σ c := ∀ j, σ (c j).1 = (c j).2`. This is an `abbrev`, with the same falsifying-sign
  convention as v1.
* `Satisfiable F := ∃ σ, ∀ i, ¬Violates σ (F i)`.
* `forget F i := (F i).val`.
* `satisfiabilityProbability k n M := #{F : LegalFormula k n M | Satisfiable (forget F)} / #(LegalFormula k n M)`.
* `UpperBound k α := Tendsto (fun n => satisfiabilityProbability k n ⌊α*n⌋₊) atTop (nhds 0)`.
  The author's `clause_count` rewrites `⌊(853357/200000)·n⌋₊` to `853357*n/200000`.

`FiniteUniformLaw`, `Ground/Minimum` and `Ground/Formula` are **not** used by either final
statement. They appear only inside the proofs: `law A` is the counting measure divided by
card A, and `GroundMinimum.value` is `Finset.univ.inf'`. They define nothing that the statements
depend on.

### Same model? Yes, and Lean proves it (`SanityV2.lean`)
* `legalEquiv n : LegalClause 3 n ≃ SatUpper.Clause n`. The inverse laws hold by `rfl`.
* `sat_iff_v1` holds by `Iff.rfl`.
* `prob_eq_v1 (n M) : SatKUpper.Model.satisfiabilityProbability 3 n M = SatUpper.satisfiabilityProbability n M`
  holds for **all** n and M, including n < 3.
* `FinalV2.lean` then derives `v2_final_in_v1_model`: the v1 probability function, evaluated at
  853357n/200000 clauses, tends to 0. It also derives `v2_final_floor`, the same limit at
  ⌊(4.266785:ℝ)·n⌋₊ clauses.

Caveat: `SatKUpper.Model` imports `SatUpper.Model` from the v2 tree. That copy differs from v1's
`lean/SatUpper/Model.lean` only in `clauseCount` (4267n/1000) and its docstring (see the diff in
§4). The definitions of `Satisfiable` and `satisfiabilityProbability` are textually identical.
To check v1 itself, I compiled a byte-identical copy of v1 `Model.lean` (`V1Model.lean`). It
builds against the identical `SatUpper.Local` (checked with `cmp`).

### Clause count, and n < 3
* `1067*n/250` and `853357*n/200000` are natural-number division, which is floor division.
  Lean proves `⌊(4.268:ℝ)·n⌋₊ = 1067*n/250` and `⌊(4.266785:ℝ)·n⌋₊ = 853357*n/200000`
  (`clause_count` in both test files), starting from the decimal literals.
* For n < 3, `Clause n` is empty. With M ≥ 1 the ratio is 0/0, which Lean defines as 0. Lean
  proves `prob_2_1 = 0` and `prob_n_0 = 1` (the empty formula). Only finitely many n are
  affected, so the limit is unchanged. For n ≥ 3 the denominator is positive.

### Hidden hypotheses or easier statement?
None. Both final theorems have no hypotheses and no typeclass arguments. `Satisfiable` has the
standard strength. Lean proves P = 1 for (n, M) = (3, 1) and (3, 2), so the predicate is not
too strong. The 8-pattern formula is unsatisfiable and each of its 7-subsets is satisfiable, so
it is not too weak either.

## 2. Sanity tests (all compile; axioms are only propext, Classical.choice, Quot.sound)
`SanityV1.lean` (v1 model) and `SanityV2.lean` (v2 model) prove the following. Logs are in
`*.log`.

* (a) The single clause (x0∨x1∨x2) is satisfiable, and the all-false assignment violates it.
* (b) The 8 clauses on (0,1,2) with all sign patterns are unsatisfiable. Every 7 of them are
  satisfiable.
* (c) For n=3, M=1, the probability is exactly 1 (48/48). For n=3, M=2 (v1), it is exactly 1
  (2304/2304, brute-forced by `decide`). For n=2, M=1 it is 0, and for M=0 it is 1.
* A repeated-variable clause is not legal.
* v1 and v2 probabilities are equal (`prob_eq_v1`).
* Not done: an exact count with both satisfiable and unsatisfiable formulas, for example
  n=3, M=8, where the count of unsatisfiable formulas is 8!·6^8 out of 48^8. Lean does not
  prove it; `decide` is infeasible at that size.

Build method: plain `lean` on my files, with LEAN_PATH pointing at the oleans in
`bound-4266785/lean/.lake`. I did not run lake. Imported oleans are **not** re-checked by the
kernel. `#print axioms` therefore trusts that the main session's build produced them from these
sources.

## 3. Grep audit (everything outside `.lake`; v1 has 61 .lean files, v2 has 166)
* `axiom`, `sorry`, `admit`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `implemented_by`,
  `extern`, `unsafe`, `opaque`, `macro`, `macro_rules`, `elab`, `syntax`, `notation`, `run_cmd`,
  `#eval`, `partial`, `import Lean`, `irreducible_def`, `initialize`: **no hits** in either tree.
* `decide +kernel`: 2 uses in v1 (NumericalMoments.lean, NumericalEnclosure.lean) and 88 in v2
  (all in SatFinal/PolynomialNumerics/*). These are kernel evaluation, not `ofReduceBool`, and
  add no axiom. Plain `decide`: 4 uses in v1 and 2 in v2, on tiny facts such as `2 ≠ 0`.
* `set_option`: `maxHeartbeats 0` and `maxRecDepth 100000` only. v1 has them in 3 files
  (NumericalMoments, NumericalLogs, NumericalEnclosure). v2 has them in 81 files, all under
  SatFinal/PolynomialNumerics. There are no debug, `pp`, or `trace` options and no
  `autoImplicit` changes.
* Instances: every `instance` declares `IsProbabilityMeasure ...`, which is Prop-valued and
  harmless. `attribute [instance] CoinLaw.probability` (SatKUpper/Sampling.lean:19) is also an
  `IsProbabilityMeasure` field. There are no `Decidable`, `Fintype`, `DecidableEq` or
  `deriving` instances in Model or Local. The model's `Fintype` and `Decidable` instances come
  from Mathlib.
* lakefile.toml has no `moreLeanArgs` and no plugins. The lake-manifest.json files of v1 and v2
  are identical: official leanprover-community packages, mathlib tag v4.24.0.

## 4. Claims versus formal statements
| Claim (paper §1 / READMEs) | Formal | Verdict |
|---|---|---|
| "three distinct variables" | `Function.Injective` on the 3 positions | match |
| "chosen uniformly" (unordered) | uniform on ordered injective triples | match: each unordered set has exactly 6 orderings, so the law on signed sets is uniform |
| "negate each independently with prob 1/2" | uniform on `Fin 3 → Bool` | match. The Bool is the falsifying value, which does not matter for fair signs |
| "independently" / iid clauses | uniform on `Fin M → Clause` (a product) | match |
| "Repeated clauses are allowed" | no distinctness across `Fin M` | match |
| ⌊4.268n⌋, ⌊853357n/200000⌋ | Nat division | match (Lean proves it equals the real floor) |
| "unsatisfiable w.h.p." (probability → 1) | P(satisfiable) → 0 | equivalent, because for n ≥ 3 the two probabilities sum to 1 |

Mismatches and loose ends (none affects the final statements):
1. v1 `Model.lean` docstring on `CandidateUpperBound` says "This is a proposition, NOT a proved
   theorem". The docstring is stale: Threshold.lean proves it.
2. The v2 tree ships a **modified** copy of v1's SatUpper. In it,
   `SatUpper.clauseCount n := 4267*n/1000`, its docstring reads "floor(4.267 n)", and
   `SatUpper.CandidateUpperBound` refers to 4.267. In v2 that proposition appears only as the
   conclusion of conditional theorems (Obligations.lean, LegalConditioning.lean). It is not
   proved unconditionally, and the v2 final theorem does not use it. A reader who quotes
   `SatUpper.CandidateUpperBound` from the v2 tree would be quoting a different density. Five
   other shared files also differ: Obligations, WitnessVertex, TrialFields, Witness,
   Direct/Finite. Model.lean diff:
   ```
   < /-- Exactly floor(4.268 n), computed in natural-number arithmetic. -/
   < def clauseCount (n : ℕ) : ℕ := 1067 * n / 250
   > /-- Exactly floor(4.267 n), computed in natural-number arithmetic. -/
   > def clauseCount (n : ℕ) : ℕ := 4267 * n / 1000
   ```
3. The model is the "with repetition" variant (an iid tuple). The other common model, which
   picks M distinct clauses without replacement, is not covered. The paper states the
   repetition model explicitly, so this is not a mismatch with the claim, but it is worth
   noting when comparing to the literature. Transferring the result between the two models
   is standard folklore. I did not check it here, and neither the paper nor the Lean
   development proves it.
4. v1 has no build in the repo (`lean/.lake` holds only packages), so I did not re-elaborate or
   axiom-check the v1 final theorem itself. Only its model definitions were compiled and tested.
