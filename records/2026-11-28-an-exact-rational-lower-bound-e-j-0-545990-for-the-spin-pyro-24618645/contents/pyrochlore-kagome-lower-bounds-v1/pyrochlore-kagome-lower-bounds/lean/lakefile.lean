import Lake
open Lake DSL

package X82SpinBounds where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib X82SpinBounds
