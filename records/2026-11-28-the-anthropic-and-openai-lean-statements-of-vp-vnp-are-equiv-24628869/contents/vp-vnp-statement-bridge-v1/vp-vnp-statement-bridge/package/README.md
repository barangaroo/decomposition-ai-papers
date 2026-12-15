# A Lean bridge between the two VP ≠ VNP formalisations

Status: **draft, not published.** Referee, prior-work search and second kernels done 2026-11-28 (see `../LAB.md`).

On 23–24 Nov 2026 Anthropic (`anthropics/formal-math`, folder `vp-vnp`) and OpenAI (`openai/math`) each published a Lean 4 proof that VP ≠ VNP. The two developments use different definitions of arithmetic circuits, VP and VNP, and state the separation differently. This package proves in Lean, with the standard axioms only, that the two definitions give the same classes and that the two headline statements are equivalent (`separation_iff_openai`).

## Prior work (searched 2026-11-28)

- **The class equivalences are not new.** MoralityLabAI/EvalMath, "CPF-02" (commits `0bf8eff2`–`4c3859e6`, 24–25 Nov 2026; `lean/FeedbackChannel/CPF02/`, write-up `paper/cpf02_canonical_circuit_bridge.md`) proves `IsVP ↔ VP` and `IsVNP ↔ VNP` against copies of both labs' statement files, with a sharper gate bound (C_O ≤ C_A ≤ 4·C_O + 2) than the `5 s + 1` here. Its copy of Anthropic's file changes one line (`coeff d q` → `q.coeff d`), and it targets Lean 4.34.1 / Mathlib `d13f23b`. Not rebuilt by us.
- **An indirect route exists for the classes.** OpenAI's `OAI/Computability/VPVNP/ComplexityLib` relates OpenAI's classes to cslib-frontier's, and cslib-frontier PR #7974 (merged 26 Nov) relates cslib-frontier's to Anthropic's (`separation_iff`). The two halves sit at different library revisions and have not been composed in one build.
- **Not found anywhere:** a Lean proof relating the two headline statements in either direction. CPF-02's own write-up says its bridges "prove neither endpoint".
- Searched: GitHub (both repos' issues and PRs, code search), cslib-frontier, Palomar `recent.json` (last 200 entries only), arXiv, the blogs of Aaronson, Fortnow and Kalai (posts, not comments). Not reachable: Lean Zulip (login), X.

What this package adds, given the above: (i) both implications between the headline statements, `separation_of_openai` and `openai_of_separation`; (ii) everything stated against byte-identical upstream files on Anthropic's own pin; (iii) acceptance by two independent kernels (NanoDa, con-ron) on a port. It does not add the class equivalences as such.

## What is proved

The two upstream statement files are used unmodified:

| File | Copied from | sha256 |
|---|---|---|
| `Upstream/AnthropicStatement.lean` | `anthropics/formal-math` `vp-vnp/Statement.lean`, commit `11b6c7e` | `f090345dafa13c7629ff0c0737bb1c2fe5d60e8b2d08372281cbb2e65b506ffd` |
| `Upstream/OpenAIVPVNP.lean` | `openai/math` `lean/ComparatorChallenges/VPVNP.lean`, commit `0e87537` | `61ec766b6419dbfd942001c29aa2756aab4d8290a6fedaaa46637eb297d2eb98` |

For every field `F` (theorems in `VPVNPBridge/`):

1. `computes_A_to_O`: a circuit with `s` gates in Anthropic's sense (`Statement.Computes f s`) gives a table of `s` binary gates in OpenAI's sense (`Project.Computes s f`).
2. `computes_O_to_A`: `s` OpenAI binary gates give an Anthropic circuit with at most `5 * s + 1` gates. The overhead is because Anthropic counts variables and constants as gates and has no subtraction gate (`a - b` is built as `a + (-1) * b`). This is an upper bound, not claimed to be tight.
3. `isVP_iff`: for every family `p` (index `n`, finite variable type `σ n`), `Project.IsVP p ↔ ⟨σ, p⟩ ∈ Statement.VP F`.
4. `isVNP_iff`: the same for `Project.IsVNP` and `Statement.VNP F`.
5. `separation_of_openai`: OpenAI's headline statement (`∀ F, IsVP ≠ IsVNP` on families whose `n`-th variable type is `Fin n × Bool`) implies Anthropic's `Statement.Separation` (`VP F ⊂ VNP F` for every field, any variable types).
6. `openai_of_separation` (`Converse.lean`): Anthropic's `Statement.Separation` implies OpenAI's headline statement.
7. `separation_iff_openai`: the two headline statements are equivalent.

Items 3 and 4 hold for every sequence of finite variable types `σ`, and every Anthropic `Family` is of the form `⟨σ, p⟩`, so the two formalisations define the same VP and the same VNP over every field.

Item 6 is the padding step. OpenAI's statement fixes the variable type at index `n` to `Fin n × Bool`, so a VNP family that is not in VP, with arbitrary variable types, has to be moved. Its `n`-th polynomial goes to index `k n = (n + 1) ^ (a + 1) + a`, where `n ^ a + a` bounds its number of variables, with the variables renamed injectively into `Fin (k n) × Bool`. Every other index `m` repeats the copy from the largest `n` with `k n ≤ m` when its variables fit, and is `0` otherwise. Membership in VNP carries over because every bound moves to an index no smaller than before. Non-membership in VP carries over because the original polynomial is recovered from the padded one by setting the extra variables to `0`, and `n ↦ s (k n)` is polynomially bounded.

Items 5–7 take each lab's statement as a hypothesis. They use neither lab's proof: OpenAI's `vp_ne_vnp` is `sorry` in the challenge file used here and is not referred to, and Anthropic's proof is not imported here.

## Composed with Anthropic's proof (`../compose/`)

`../compose/` builds Anthropic's whole `vp-vnp` development (324 source files, about 73k lines, byte-identical to `anthropics/formal-math` commit `11b6c7e`) together with the bridge, on the same pin, and proves

```lean
theorem openai_statement_from_anthropic (F : Type u) [Field F] :
    (Project.IsVP : Project.Family F (fun n => Fin n × Bool) → Prop) ≠ Project.IsVNP :=
  VPVNPBridge.openai_of_separation Solution.separation F
```

Its type is the same term as OpenAI's `OAI.Computability.VPVNP.Standalone.vp_ne_vnp` (`Expr` equality checked: `same type: true`), and it depends on `[propext, Classical.choice, Quot.sound]` only. So OpenAI's headline statement, exactly as OpenAI states it, has a Lean proof from Anthropic's proof. Build: 6 min 3 s on an Apple M5 Max with Mathlib already built (`../compose/build.log`). In `../compose/` the bridge imports Anthropic's own `Statement` module instead of the copy, which is the only change to the bridge sources there.

This composed result is checked by the Lean 4.33.1 kernel only; NanoDa and con-ron were not run on it (that would need Anthropic's development ported to Lean ≥ 4.35). Anthropic's repository enables NanoDa for its own comparator check (`comparator.json`), which we did not rerun. It inherits whatever is wrong with Anthropic's proof, if anything is.

## What this does not show

- **VP ≠ VNP is not proved here.** The package proves that two hypotheses are equivalent; `../compose/` only transfers Anthropic's proof. The equivalence is stated for "every field" on both sides; a field-by-field version is true by the same proofs but is not stated as a theorem.
- **The padding is standard.** Re-indexing a family by padding is a routine argument; what we found no earlier instance of (search of 2026-11-28, sources listed under Prior work) is only the formal link between the two headline statements.
- **Nothing about the proofs themselves.** Apart from `../compose/`, which rebuilds Anthropic's proof unchanged, the package checks statements only. It does not rebuild OpenAI's proof and does not judge the mathematics of either proof.
- **OpenAI's statement is elaborated in Anthropic's environment.** OpenAI's file is compiled here on Lean 4.33.1 and Mathlib `0df444a` (Anthropic's pin); OpenAI's own repository uses Lean 4.34.1 and Mathlib `d13f23b`. The text is unchanged, but its meaning in OpenAI's environment is not checked here.
- **Not the quantitative bounds.** Anthropic's `MainTheorem` (more than `m ^ (c (log₂ m)^(1/3))` gates for the Hamiltonian-cycle polynomial and the permanent) and OpenAI's bound are not compared. Only the class-level statements are.
- **Not the approximate classes.** `Statement.VPBar`, `Approximates` and `SeparationClosure` are not used.
- **Second-kernel run is on a port.** NanoDa and con-ron ship only with Lean ≥ 4.35, so they checked a copy built on Lean 4.35.0-rc2 and Mathlib `0653561`. That copy changes one line in `AnthropicStatement.lean` (inside `Approximates`, which the bridge does not use) and two lines in `VNP.lean`, because Mathlib renamed the coefficient accessor. So the upstream files are byte-identical only in this folder, not in `../kernel2`, and the Lean 4.33.1 build itself was replayed only by `leanchecker`. Diffs: `../kernel2/upstream_patch.diff`, `../kernel2/bridge_port.diff`.

## How to verify

```bash
./reproduce.sh
```

Expected: the two hashes above; `Build completed successfully`; each of the seven theorems `depends on axioms: [propext, Classical.choice, Quot.sound]`; `PASS`. The only `sorry` warning comes from `Upstream/OpenAIVPVNP.lean`, which is OpenAI's challenge file with `sorry` in place of its proof; no theorem here refers to that declaration (the axiom lists above contain no `sorryAx`).

Toolchain `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (the pin of `anthropics/formal-math/vp-vnp`). On an Apple M5 Max with Mathlib already built: `lake build` about 4.5 min.

Checks run on 2026-11-28 (logs in this folder and `../kernel2/`):

| Check | Result |
|---|---|
| Lean 4.33.1 kernel (`lake build`) + `#print axioms` | pass, standard axioms only, 7 theorems (`axioms.txt`) |
| `leanchecker VPVNPBridge` (Lean 4.33.1) | exit 0, no other output (`leanchecker.log`); supporting only |
| Outside referee (Claude subagent, clean rebuild in a copy) | statement of `openai_of_separation` is the same `Expr` as OpenAI's `vp_ne_vnp` type; construction sound; wording caveats applied |
| con-ron `--verified` on the 4.35 port, closure of the seven theorems | accepted 20,364 declarations, exit 0 (`../kernel2/conron.log`) |
| NanoDa on the same export, axioms restricted to the three standard ones | checked 21,619 declarations, no errors, exit 0 (`../kernel2/nanoda.log`) |

Export sha256: `0a3b4b4290439bdc727805ee3b45dd9a404f317a6103ff79651a7a591ce4a41f` (120 MB, not kept; regenerate in `../kernel2` with `lake env leanexport VPVNPBridge -- <the seven names>`).

## Licences

`Upstream/AnthropicStatement.lean` is Apache-2.0 (Anthropic, header kept). `Upstream/OpenAIVPVNP.lean` is Apache-2.0 (the `openai/math` repository's `LICENSE`). The `VPVNPBridge/` files are the lab's.
