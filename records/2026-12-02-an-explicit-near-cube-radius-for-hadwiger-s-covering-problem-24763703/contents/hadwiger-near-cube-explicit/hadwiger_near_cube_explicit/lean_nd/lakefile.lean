import Lake
open Lake DSL

package hadwiger_nd where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

lean_lib NearCubeNdChallenge where
  roots := #[`NearCubeNdChallenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

lean_lib NearCubeNdSolution where
  roots := #[`NearCubeNdSolution]
