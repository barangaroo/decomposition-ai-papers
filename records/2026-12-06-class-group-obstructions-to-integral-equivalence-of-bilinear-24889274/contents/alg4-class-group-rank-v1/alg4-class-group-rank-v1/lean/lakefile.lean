import Lake
open Lake DSL

package Alg4Lean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Alg4Lean
