import Lake
open Lake DSL

package constant_width_5d where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

lean_lib ConstantWidth5dX12Challenge where
  roots := #[`ConstantWidth5dX12Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

lean_lib ConstantWidth5dX12Solution where
  roots := #[`ConstantWidth5dX12Solution]
