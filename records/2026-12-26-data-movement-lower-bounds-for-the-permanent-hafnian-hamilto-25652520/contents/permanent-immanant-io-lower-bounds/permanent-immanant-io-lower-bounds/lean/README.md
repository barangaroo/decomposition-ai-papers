# Lean file behind the tripod functional used in Theorems 2a and 2b

`TripodExtract.lean` proves `TripodExtract.sharp_tripod`: for every prime `p` there is an
atlas on the tripod over `AlgebraicClosure (ZMod p)` that is homogeneous, whose shared-label
price is `dStar (a 0) (a 1) (a 2)` at every positive arm triple `a`, and which transports every
three-leg tensor from the origin at cost at most `sum_i a_i log2 |leg i|`. The statement has
no hypothesis other than `[Fact p.Prime]`. It is Lemma 1 of the earlier preprint
doi:10.5281/zenodo.25643113, from which the present paper takes the tripod functional
(Lemmas 1-5 there; a variant of its Lemma 6 is proved in the paper). The file is the same file as in that record (same SHA-256). It is included
here so that the dependency of Theorems 2a and 2b can be checked without the earlier archive.
No other statement of the present paper is formalized.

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
`axioms.log` records our run of 2026-12-26 (a copy is in `logs/axioms.log`). The file contains
no `sorry`, `admit`, `native_decide` or new `axiom`.

How the existence of the atlas is obtained: the upstream theorem `Leaves.tripod` turns a
witness `t : Leaves F E Y` into the atlas, and upstream such a witness appears only inside the
proof by contradiction of `Valued.contact_of_not_shared`. The file proves the existence of the
witness as a separate theorem (`exists_leaves`, by contradiction, using the same upstream
lemmas) and the failure of shared pricing over `AlgebraicClosure (ZMod p)` (`not_shared`).
`#print axioms` above covers the whole dependency chain, including the upstream declarations.

SHA-256 of `TripodExtract.lean`: `61604ceb67e6e5ae433f618612d0aaae32df84a6636c4f2d7ece1517b35a03aa`.

Provenance and licence: the section marked "Copy of the private upstream
`Rectangle.StarTripod.face_zero`" is a renamed copy (`face_zero'`) of that lemma from
`openai/math` (`lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Face/Contact.lean`, lines
743-781), proof text unchanged, Apache License 2.0. The rest of the file is the author's work.
The file as a whole is distributed under the Apache License 2.0 (see `../LICENSE`).
