import ChiLean.Kernel7Data
namespace ChiLean
theorem kernel7_vshard_50_ok :
    btreeAll (checkVertex 7 4998 223928523156756479780880 kernel7FTree kernel7VTree) kernel7VShard50 = true := by
  decide +kernel
end ChiLean
