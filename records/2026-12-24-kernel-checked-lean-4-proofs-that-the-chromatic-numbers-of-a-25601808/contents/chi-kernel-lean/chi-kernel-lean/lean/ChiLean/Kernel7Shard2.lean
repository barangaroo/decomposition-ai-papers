import ChiLean.Kernel7Data
namespace ChiLean
theorem kernel7_vshard_2_ok :
    btreeAll (checkVertex 7 4998 223928523156756479780880 kernel7FTree kernel7VTree) kernel7VShard2 = true := by
  decide +kernel
end ChiLean
