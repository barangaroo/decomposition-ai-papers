import Lake
open Lake DSL

package Alg2Lean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Alg2Lean
