import Lake
open Lake DSL

package GenomicSep where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib GenomicSep
