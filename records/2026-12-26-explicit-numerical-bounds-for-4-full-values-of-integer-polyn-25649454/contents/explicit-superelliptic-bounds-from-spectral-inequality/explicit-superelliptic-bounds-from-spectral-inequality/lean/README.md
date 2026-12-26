# Upstream Lean check: `Global Shape.Local`

The theorems of the paper assume one upstream statement, the cyclic spectral inequality
`OAI.NumberTheory.Beal.Cyclic.Global Shape.Local` of the `openai/math` release (unrefereed).
`GlobalAxioms.lean` builds it exactly as `lean/OAI/NumberTheory/Beal/Main.lean:36` of that
release does, `global_of_spectral @Spectral.inequality localBridge`, and prints its axioms.
This is the only machine-checked part of the paper; Lemmas 1–8 and Theorems 1–3 are proved
on paper only and are not formalized.

The file is not a standalone Lean package. It imports three modules of the `openai/math` Lean
library and is checked inside that project:

```bash
git clone https://github.com/openai/math.git openai-math
cd openai-math && git checkout 25d68c071b4859f800ddbe07a3d51f37830104d2
cd lean                      # toolchain leanprover/lean4:v4.34.1 (file lean-toolchain)
lake exe cache get
lake build OAI.NumberTheory.Beal.SpectralBound.Inequality \
  OAI.NumberTheory.Beal.Cyclic.LocalEstimate \
  OAI.NumberTheory.Beal.Cyclic.Bridge
lake env lean /path/to/this/archive/lean/GlobalAxioms.lean
```

Expected output (as in `axioms.log`), exit code 0:

```
'globalLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
Global : LocalPred → Prop
```

`axioms.log` records two runs on 26 December 2026 with identical output (a copy is in
`logs/axioms.log`). In the local build tree used for the second run, `lake` reported local
changes in three dependency packages (`genl`, `tate-curves-theta`, `iut`); no file under
`lean/OAI/` of the release imports these packages. `GlobalAxioms.lean` contains no `sorry`,
`admit`, `native_decide` or `axiom`.

SHA-256 of `GlobalAxioms.lean`: `6565ab0f6303ba1861d4fc034ede94166dee36b1db18216adc12b3830879d4cf`.

What the check shows: the statement `Global Shape.Local` (whose hypotheses (H1)–(H9) and
conclusion the paper quotes in Section 2.2) is a theorem of the pinned Lean library using only
the standard axioms. It does not check that the paper instantiates the statement correctly;
that step is in the paper's prose (Lemmas 4–7).
