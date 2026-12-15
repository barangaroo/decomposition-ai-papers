import Lake
open Lake DSL

package hadwiger_3d where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

lean_lib Challenge where
  roots := #[`Challenge]

lean_lib ChallengeAudit where
  roots := #[`ChallengeAudit]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

lean_lib LassakChallenge where
  roots := #[`LassakChallenge]

lean_lib LassakSolution where
  roots := #[`LassakSolution]

lean_lib CubeCover where
  roots := #[`CubeCover]
