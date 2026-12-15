import X56JSR.KernelChecker
import X56JSR.AlgebraicBarabanov
import X56JSR.CertData
import X56JSR.IrrationalInstances

/-!
# X56JSR: invariant-polytope certificates for the joint spectral radius

Prints the axioms used by each main theorem. The expected output is
`[propext, Classical.choice, Quot.sound]` for the real-analysis theorems and `[propext]`
for the Boolean checker evaluations by `decide`.
-/

#print axioms X56JSR.algebraic_barabanov_jsr_exact
#print axioms X56JSR.elliptic_plane_lower_bound
#print axioms X56JSR.irrational_of_noProjRootMod
#print axioms X56JSR.soundness_of_checkBarabanovCert
#print axioms X56JSR.certEulerM3_kernel_ok
#print axioms X56JSR.certDGL4ptW3_32_kernel_ok
#print axioms X56JSR.certBJPCap3D_kernel_ok
#print axioms X56JSR.certCDF3_5Wavelet_kernel_ok
#print axioms X56JSR.certDaubechiesDB2_kernel_ok
#print axioms X56JSR.tamper_euler_m3_reducible_rejected
#print axioms X56JSR.euler_m3_irrational_jsr
#print axioms X56JSR.dgl_4pt_w3_32_irrational_jsr
#print axioms X56JSR.bjp_cap_3d_irrational_jsr
#print axioms X56JSR.cdf_3_5_wavelet_irrational_jsr
#print axioms X56JSR.daubechies_db2_irrational_jsr
