import X56JSR.AlgebraicBarabanov
import X56JSR.CertData

/-!
# Kernel-Decided Irrational Joint Spectral Radius Instances & Tamper Rejections (`0 native_decide`)

Applies `soundness_of_checkBarabanovCert` (`X56JSR.AlgebraicBarabanov`) to five canonical
irrational-JSR benchmarks checked directly in the Lean 4 kernel via `decide`:

1. **`euler_m3_irrational_jsr`**: Stern–Brocot / 3-Digit Binary Partition `{0,1}`-matrices
   (`d = 2, L = 2`, $\lambda = \frac{1+\sqrt{5}}{2} \notin \mathbb{Q}$, multi-vertex boundary ties).
2. **`dgl_4pt_w3_32_irrational_jsr`**: Dyn–Gregory–Levin 4-Point Interpolatory Subdivision
   ($\omega = 3/32$, `d = 4, L = 2`, degree-4 irrational $\lambda$, $16384\lambda^4 - \dots - 27 = 0$).
3. **`bjp_cap_3d_irrational_jsr`**: Blondel–Jungers–Protasov 3D Constrained `{0,1}` Capacity Pair
   (`d = 3, L = 2`, degree-6 irrational $\lambda$, $\lambda^6 - 2\lambda^4 - \lambda^2 + 1 = 0$).
4. **`cdf_3_5_wavelet_irrational_jsr`**: Cohen–Daubechies–Feauveau `CDF(3, 5)` 6D Rational
   Biorthogonal Dual Wavelet (`d = 6, L = 1` twin-root, $4096\lambda^3 - 1792\lambda^2 - 868\lambda + 125 = 0$).
5. **`daubechies_db2_irrational_jsr`**: Orthogonal Daubechies `db2` ($D_4$) Hölder Regularity
   Cascade over $\mathbb{Q}(\sqrt{3})$ (`d = 2`, $\lambda = \frac{1+\sqrt{3}}{4} \notin \mathbb{Q}$).
6. **Kernel Tamper Rejection (`tamper_euler_m3_bad_poly_rejected`)**: Kernel `decide` rejects a
   tampered reducible polynomial certificate.
-/

namespace X56JSR

open Filter Topology

/-! ## 1. Pure-Kernel `decide` Certificate Verifications (`[propext]` / 0 Axioms!) -/

theorem certEulerM3_kernel_ok : checkBarabanovCert certEulerM3 = true := by
  decide

theorem certDGL4ptW3_32_kernel_ok : checkBarabanovCert certDGL4ptW3_32 = true := by
  decide

theorem certBJPCap3D_kernel_ok : checkBarabanovCert certBJPCap3D = true := by
  decide

theorem certCDF3_5Wavelet_kernel_ok : checkBarabanovCert certCDF3_5Wavelet = true := by
  decide

theorem certDaubechiesDB2_kernel_ok : checkBarabanovCert certDaubechiesDB2 = true := by
  decide

/-- Tamper test: replacing `x^2 - x - 1` by reducible `x^2 - 4` is rejected by kernel `decide`! -/
theorem tamper_euler_m3_reducible_rejected :
    checkBarabanovCert { certEulerM3 with pZ := [-4, 0, 1], lamPZ := [-4, 0, 1] } = false := by
  decide

/-! ## 2. End-to-End Real Irrational JSR & Barabanov Invariance Theorems -/

theorem euler_m3_irrational_jsr :
    ∃ (hd : NeZero certEulerM3.d) (hk : NeZero certEulerM3.k) (_ : NeZero certEulerM3.mVerts)
      (α lam : ℝ),
      polyEvalR [-1, -1, 1] lam = 0 ∧ 0 < lam ∧ Irrational lam ∧
      (∀ j x, x ∈ SymPolytope (realVertOfCert certEulerM3 α) →
        (realMatOfCert certEulerM3 α j).mulVec x ∈
          (fun y ↦ lam • y) '' SymPolytope (realVertOfCert certEulerM3 α)) ∧
      Tendsto (fun N : ℕ ↦
        (@maxWordNorm certEulerM3.d certEulerM3.k hd hk (realMatOfCert certEulerM3 α) (N + 1)) ^
          (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) := by
  obtain ⟨hd, hk, hm, α, lam, _, _, _, _, _, hpos, hroot, hirr, _, hinv, _, htend⟩ :=
    soundness_of_checkBarabanovCert certEulerM3 certEulerM3_kernel_ok
  exact ⟨hd, hk, hm, α, lam, hroot, hpos, hirr, hinv, htend⟩

theorem dgl_4pt_w3_32_irrational_jsr :
    ∃ (hd : NeZero certDGL4ptW3_32.d) (hk : NeZero certDGL4ptW3_32.k)
      (_ : NeZero certDGL4ptW3_32.mVerts) (α lam : ℝ),
      polyEvalR [-27, -144, -480, -1536, 16384] lam = 0 ∧ 0 < lam ∧ Irrational lam ∧
      (∀ j x, x ∈ SymPolytope (realVertOfCert certDGL4ptW3_32 α) →
        (realMatOfCert certDGL4ptW3_32 α j).mulVec x ∈
          (fun y ↦ lam • y) '' SymPolytope (realVertOfCert certDGL4ptW3_32 α)) ∧
      Tendsto (fun N : ℕ ↦
        (@maxWordNorm certDGL4ptW3_32.d certDGL4ptW3_32.k hd hk
          (realMatOfCert certDGL4ptW3_32 α) (N + 1)) ^
          (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) := by
  obtain ⟨hd, hk, hm, α, lam, _, _, _, _, _, hpos, hroot, hirr, _, hinv, _, htend⟩ :=
    soundness_of_checkBarabanovCert certDGL4ptW3_32 certDGL4ptW3_32_kernel_ok
  exact ⟨hd, hk, hm, α, lam, hroot, hpos, hirr, hinv, htend⟩

theorem bjp_cap_3d_irrational_jsr :
    ∃ (hd : NeZero certBJPCap3D.d) (hk : NeZero certBJPCap3D.k)
      (_ : NeZero certBJPCap3D.mVerts) (α lam : ℝ),
      polyEvalR [1, 0, -1, 0, -2, 0, 1] lam = 0 ∧ 0 < lam ∧ Irrational lam ∧
      (∀ j x, x ∈ SymPolytope (realVertOfCert certBJPCap3D α) →
        (realMatOfCert certBJPCap3D α j).mulVec x ∈
          (fun y ↦ lam • y) '' SymPolytope (realVertOfCert certBJPCap3D α)) ∧
      Tendsto (fun N : ℕ ↦
        (@maxWordNorm certBJPCap3D.d certBJPCap3D.k hd hk
          (realMatOfCert certBJPCap3D α) (N + 1)) ^
          (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) := by
  obtain ⟨hd, hk, hm, α, lam, _, _, _, _, _, hpos, hroot, hirr, _, hinv, _, htend⟩ :=
    soundness_of_checkBarabanovCert certBJPCap3D certBJPCap3D_kernel_ok
  exact ⟨hd, hk, hm, α, lam, hroot, hpos, hirr, hinv, htend⟩

theorem cdf_3_5_wavelet_irrational_jsr :
    ∃ (hd : NeZero certCDF3_5Wavelet.d) (hk : NeZero certCDF3_5Wavelet.k)
      (_ : NeZero certCDF3_5Wavelet.mVerts) (α lam : ℝ),
      polyEvalR [125, -868, -1792, 4096] lam = 0 ∧ 0 < lam ∧ Irrational lam ∧
      (∀ j x, x ∈ SymPolytope (realVertOfCert certCDF3_5Wavelet α) →
        (realMatOfCert certCDF3_5Wavelet α j).mulVec x ∈
          (fun y ↦ lam • y) '' SymPolytope (realVertOfCert certCDF3_5Wavelet α)) ∧
      Tendsto (fun N : ℕ ↦
        (@maxWordNorm certCDF3_5Wavelet.d certCDF3_5Wavelet.k hd hk
          (realMatOfCert certCDF3_5Wavelet α) (N + 1)) ^
          (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) := by
  obtain ⟨hd, hk, hm, α, lam, _, _, _, _, _, hpos, hroot, hirr, _, hinv, _, htend⟩ :=
    soundness_of_checkBarabanovCert certCDF3_5Wavelet certCDF3_5Wavelet_kernel_ok
  exact ⟨hd, hk, hm, α, lam, hroot, hpos, hirr, hinv, htend⟩

theorem daubechies_db2_irrational_jsr :
    ∃ (hd : NeZero certDaubechiesDB2.d) (hk : NeZero certDaubechiesDB2.k)
      (_ : NeZero certDaubechiesDB2.mVerts) (α lam : ℝ),
      polyEvalR [-3, 0, 1] α = 0 ∧ Irrational α ∧
      polyEvalR [-1, -4, 8] lam = 0 ∧ 0 < lam ∧ Irrational lam ∧
      (∀ j x, x ∈ SymPolytope (realVertOfCert certDaubechiesDB2 α) →
        (realMatOfCert certDaubechiesDB2 α j).mulVec x ∈
          (fun y ↦ lam • y) '' SymPolytope (realVertOfCert certDaubechiesDB2 α)) ∧
      Tendsto (fun N : ℕ ↦
        (@maxWordNorm certDaubechiesDB2.d certDaubechiesDB2.k hd hk
          (realMatOfCert certDaubechiesDB2 α) (N + 1)) ^
          (1 / ((N + 1 : ℕ) : ℝ))) atTop (nhds lam) := by
  obtain ⟨hd, hk, hm, α, lam, _, _, hα_root, hα_irr, _, hpos, hroot, hirr, _, hinv, _, htend⟩ :=
    soundness_of_checkBarabanovCert certDaubechiesDB2 certDaubechiesDB2_kernel_ok
  exact ⟨hd, hk, hm, α, lam, hα_root, hα_irr, hroot, hpos, hirr, hinv, htend⟩

end X56JSR
