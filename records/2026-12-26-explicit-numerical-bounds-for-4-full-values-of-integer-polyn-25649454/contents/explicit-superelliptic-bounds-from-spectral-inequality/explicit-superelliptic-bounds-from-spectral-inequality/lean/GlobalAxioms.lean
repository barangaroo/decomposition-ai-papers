import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
theorem globalLocal : Global Shape.Local := global_of_spectral @Spectral.inequality localBridge
#print axioms globalLocal
#check @Global
