# Lean file for Lemma 1 (homogeneous tripod atlas)

`TripodExtract.lean` proves `TripodExtract.sharp_tripod`: for every prime `p` there is an
atlas on the tripod over `AlgebraicClosure (ZMod p)` that is homogeneous, whose shared-label
price is `dStar (a 0) (a 1) (a 2)` at every positive arm triple `a`, and which transports every
three-leg tensor from the origin at cost at most `sum_i a_i log2 |leg i|`. This is Lemma 1 of
the paper. The other lemmas and theorems of the paper are proved on paper only.

The file is not a standalone Lean package. It imports four modules of the Lean library of
`openai/math` and is checked inside that project:

```bash
git clone https://github.com/openai/math.git openai-math
cd openai-math && git checkout 25d68c071b4859f800ddbe07a3d51f37830104d2
cd lean                      # toolchain leanprover/lean4:v4.34.1 (file lean-toolchain)
lake exe cache get           # as documented in lean/ComparatorChallenges/README.md
lake build OAI.LinearAlgebra.MatrixExponent.FieldFormula \
  OAI.LinearAlgebra.MatrixExponent.Valued.Shared \
  OAI.LinearAlgebra.MatrixExponent.Prices.Motion.Tripod \
  OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Geometry.Ray
lake env lean /path/to/this/archive/lean/TripodExtract.lean
```

Expected output: the four lines of `axioms.log`, each
`... depends on axioms: [propext, Classical.choice, Quot.sound]`, and exit code 0.
`axioms.log` records our runs of 2026-12-25 and 2026-12-26 (identical output; a copy is in
`logs/axioms.log`). The file contains no `sorry`, `admit`, `native_decide` or new `axiom`.

SHA-256 of `TripodExtract.lean`: `61604ceb67e6e5ae433f618612d0aaae32df84a6636c4f2d7ece1517b35a03aa`.

Provenance and licence: the section marked "Copy of the private upstream
`Rectangle.StarTripod.face_zero`" is a renamed copy (`face_zero'`) of that lemma from
`openai/math` (`lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Face/Contact.lean`, lines
743-781), proof text unchanged, Apache License 2.0. The rest of the file is the author's work.
The file as a whole is distributed under the Apache License 2.0 (see `../LICENSE`).
