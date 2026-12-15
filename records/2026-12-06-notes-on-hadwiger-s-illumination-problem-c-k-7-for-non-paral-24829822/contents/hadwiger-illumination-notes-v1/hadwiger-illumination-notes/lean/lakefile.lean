import Lake
open Lake DSL

package hadwiger_3d where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

-- Supporting modules (unchanged; provenance in README.md)
lean_lib Solution where
  globs := #[.submodules `Solution]

-- Audited interface: statements only, Mathlib definitions only
lean_lib Hadwiger3DC7Challenge where
  roots := #[`Hadwiger3DC7Challenge]

-- Proofs
lean_lib SharpNearCube3D where
  roots := #[`SharpNearCube3D]

lean_lib SharpHighMeanWidth3D where
  roots := #[`SharpHighMeanWidth3D]

@[default_target]
lean_lib Hadwiger3DC7Solution where
  roots := #[`Hadwiger3DC7Solution]
