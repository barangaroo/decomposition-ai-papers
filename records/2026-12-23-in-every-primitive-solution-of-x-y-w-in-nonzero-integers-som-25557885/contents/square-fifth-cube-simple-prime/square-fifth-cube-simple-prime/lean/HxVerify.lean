/- Adapted from openai/math, d8a83e95f2784780115951f4e26343f0de305676,
   lean/OAI/NumberTheory/Beal/Edwards/Verify.lean. Apache License 2.0.
   Local variant for a 2-full Hessian. See adapt.py for changes. -/
module

public import HxZero
public import HxBatch
public import HxSlice0
public import HxSlice1
public import HxSlice2
public import HxSlice3
public import HxSlice4
public import HxSlice5
public import HxSlice6
public import HxSlice7
public import HxSlice8
public import HxSlice9
public import HxSlice10
public import HxSlice11
public import HxSlice12
public import HxSlice13
public import HxSlice14
public import HxSlice15
public import HxSlice16
public import HxSlice17
public import HxSlice18
public import HxSlice19
public import HxSlice20

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

public section

namespace OAI.NumberTheory.Beal.Edwards.Simple.Search

set_option Elab.async false
set_option maxHeartbeats 3000000

theorem nonzero_verified : loop 768 (fun i => nonzeroCase (i+1)) = true := by
  have h : batch 0 768 = true :=
    (@join 0 536 232 (@join 0 511 25 (@join 0 394 117 (@join 0 358 36 (@join 0 294 64 (@join 0 191 103 (@join 0 184 7 (@join 0 161 23 (@join 0 124 37 (@join 0 99 25 (@join 0 80 19 (@join 0 63 17 (@join 0 56 7 (@join 0 54 2 (@join 0 24 30 (@join 0 18 6 (@join 0 9 9 (@join 0 6 3 (@join 0 5 1 (@join 0 1 4 slice_0 slice_1) slice_2) slice_3) slice_4) slice_5) slice_6) slice_7) slice_8) slice_9) slice_10) slice_11) slice_12) slice_13) slice_14) slice_15) slice_16) slice_17) slice_18) slice_19) slice_20)
  unfold batch at h
  exact h

end OAI.NumberTheory.Beal.Edwards.Simple.Search
