import Lake
open Lake DSL

package X60Lean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib X60Lean
