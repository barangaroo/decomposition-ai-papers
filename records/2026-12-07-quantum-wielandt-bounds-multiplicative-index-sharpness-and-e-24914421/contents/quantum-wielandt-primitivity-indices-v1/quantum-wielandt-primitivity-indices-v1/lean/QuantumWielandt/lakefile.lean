import Lake
open Lake DSL

package quantum_wielandt where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

@[default_target]
lean_lib QuantumWielandt where
  roots := #[`QuantumWielandt]
