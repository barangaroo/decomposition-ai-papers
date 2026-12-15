import Lake
open Lake DSL

package P2Laws where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib P2Laws
