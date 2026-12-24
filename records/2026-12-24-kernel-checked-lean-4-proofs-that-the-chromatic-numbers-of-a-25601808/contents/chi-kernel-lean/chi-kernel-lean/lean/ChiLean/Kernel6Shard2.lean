import ChiLean.Kernel6Data
namespace ChiLean
theorem kernel6_vshard_2_ok :
    btreeAll (checkVertex 6 200 5193857194000 kernel6FTree kernel6VTree) kernel6VShard2 = true := by
  decide +kernel
end ChiLean
