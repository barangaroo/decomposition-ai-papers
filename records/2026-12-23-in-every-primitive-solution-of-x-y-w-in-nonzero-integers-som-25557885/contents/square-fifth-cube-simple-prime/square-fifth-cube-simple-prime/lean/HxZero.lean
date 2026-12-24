/- Adapted from openai/math, d8a83e95f2784780115951f4e26343f0de305676,
   lean/OAI/NumberTheory/Beal/Edwards/Verify.lean. Apache License 2.0.
   Local variant for a 2-full Hessian. See adapt.py for changes. -/
module

public import HxSearch

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

public section

namespace OAI.NumberTheory.Beal.Edwards.Simple.Search

set_option Elab.async false
set_option maxHeartbeats 3000000

theorem zero_verified : loop 300 (fun i => zeroCase (i+1)) = true := by decide +kernel

end OAI.NumberTheory.Beal.Edwards.Simple.Search
