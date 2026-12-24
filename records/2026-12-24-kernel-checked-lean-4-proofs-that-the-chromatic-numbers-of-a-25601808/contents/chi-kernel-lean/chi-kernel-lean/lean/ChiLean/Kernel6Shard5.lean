import ChiLean.Kernel6Data
namespace ChiLean
theorem kernel6_vshard_5_ok :
    btreeAll (checkVertex 6 200 5193857194000 kernel6FTree kernel6VTree) kernel6VShard5 = true := by
  decide +kernel
end ChiLean
