import Lake
open Lake DSL

package EFX4Lean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib EFX4Lean
