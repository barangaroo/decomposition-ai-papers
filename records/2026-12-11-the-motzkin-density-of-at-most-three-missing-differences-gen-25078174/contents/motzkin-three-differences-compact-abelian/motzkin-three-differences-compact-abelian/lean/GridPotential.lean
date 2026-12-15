import Basic
import BalancedSigns

open scoped BigOperators

namespace CompactAbelianHaralambis

/-!
### Lemma 4.2 (Lattice-grid potential on `ℤ²`) and Proposition 3 (Finite two-generator abelian lemma)
-/

section IntSum

/-- Signed integer sum from `0` to `n`:
    `∑_{s=0}^{n-1} h(s)` for `n ≥ 0`, and `-∑_{s=n}^{-1} h(s)` for `n < 0`. -/
def intSum (h : ℤ → ℤ) (n : ℤ) : ℤ :=
  if 0 ≤ n then ∑ i ∈ Finset.range n.toNat, h (i : ℤ)
  else - ∑ i ∈ Finset.range (-n).toNat, h (n + (i : ℤ))

@[simp]
lemma intSum_zero (h : ℤ → ℤ) : intSum h 0 = 0 := by
  simp [intSum]

lemma intSum_add_one (h : ℤ → ℤ) (n : ℤ) : intSum h (n + 1) = intSum h n + h n := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [intSum, hn, hn1, ↓reduceIte]
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hto, Finset.sum_range_succ]
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    rw [hcast]
  · push Not at hn
    by_cases hn1 : n + 1 = 0
    · have hnm1 : n = -1 := by omega
      subst hnm1
      simp [intSum]
    · have hneg1 : ¬ (0 ≤ n + 1) := by omega
      simp only [intSum, hn.not_ge, hneg1, ↓reduceIte]
      have hto : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      rw [hto, Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range (-(n + 1)).toNat, h (n + ((i + 1 : ℕ) : ℤ)) =
          ∑ i ∈ Finset.range (-(n + 1)).toNat, h (n + 1 + (i : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1; push_cast; ring
      rw [hshift]
      simp only [Nat.cast_zero, add_zero]
      omega

lemma intSum_sub_one (h : ℤ → ℤ) (n : ℤ) : intSum h (n - 1) = intSum h n - h (n - 1) := by
  have := intSum_add_one h (n - 1)
  rw [sub_add_cancel] at this
  omega

lemma intSum_congr {h₁ h₂ : ℤ → ℤ} (heq : ∀ s, h₁ s = h₂ s) (n : ℤ) :
    intSum h₁ n = intSum h₂ n := by
  unfold intSum
  split_ifs <;> simp [heq]

lemma intSum_sub (h₁ h₂ : ℤ → ℤ) (n : ℤ) :
    intSum (fun s => h₁ s - h₂ s) n = intSum h₁ n - intSum h₂ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [intSum_add_one, intSum_add_one, intSum_add_one, ih]; ring
  | pred k ih =>
    rw [intSum_sub_one, intSum_sub_one, intSum_sub_one, ih]; ring

lemma intSum_telescope (F : ℤ → ℤ) (n : ℤ) :
    intSum (fun s => F (s + 1) - F s) n = F n - F 0 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [intSum_add_one, ih]; ring
  | pred k ih =>
    rw [intSum_sub_one, ih, sub_add_cancel]; ring

lemma intSum_parity (h b : ℤ → ℤ) (hpar : ∀ s, h s % 2 = (1 + b s + b (s + 1)) % 2) (n : ℤ) :
    intSum h n % 2 = (n + b 0 + b n) % 2 := by
  induction n using Int.induction_on with
  | zero => simp; omega
  | succ k ih =>
    rw [intSum_add_one]
    have h1 := hpar (k : ℤ)
    omega
  | pred k ih =>
    rw [intSum_sub_one]
    have h1 := hpar (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1 + 1) = -(k : ℤ) by ring] at h1
    omega

end IntSum

section GridPotential

/-- **Lemma 4.2:** Lattice-grid potential on `ℤ²` from edge weights `(g₀, g₁)`. -/
def gridPotential (g₀ g₁ : ℤ → ℤ → ℤ) (k z : ℤ) : ℤ :=
  intSum (fun s => g₀ s 0) k + intSum (fun u => g₁ k u) z

@[simp]
lemma gridPotential_zero_zero (g₀ g₁ : ℤ → ℤ → ℤ) : gridPotential g₀ g₁ 0 0 = 0 := by
  simp [gridPotential]

lemma gridPotential_step_y (g₀ g₁ : ℤ → ℤ → ℤ) (k z : ℤ) :
    gridPotential g₀ g₁ k (z + 1) - gridPotential g₀ g₁ k z = g₁ k z := by
  unfold gridPotential
  rw [intSum_add_one]
  ring

lemma gridPotential_step_x (g₀ g₁ : ℤ → ℤ → ℤ)
    (hsq : ∀ k z, g₀ k z + g₁ (k + 1) z = g₁ k z + g₀ k (z + 1)) (k z : ℤ) :
    gridPotential g₀ g₁ (k + 1) z - gridPotential g₀ g₁ k z = g₀ k z := by
  unfold gridPotential
  rw [intSum_add_one]
  have hdiff : intSum (fun u => g₁ (k + 1) u) z - intSum (fun u => g₁ k u) z =
      g₀ k z - g₀ k 0 := by
    rw [← intSum_sub]
    have hcongr : intSum (fun u => g₁ (k + 1) u - g₁ k u) z =
        intSum (fun u => g₀ k (u + 1) - g₀ k u) z := by
      apply intSum_congr
      intro u
      have := hsq k u
      omega
    rw [hcongr, intSum_telescope]
  linarith

lemma gridPotential_translate_of_periodic (g₀ g₁ : ℤ → ℤ → ℤ)
    (hsq : ∀ k z, g₀ k z + g₁ (k + 1) z = g₁ k z + g₀ k (z + 1))
    (v₀ v₁ : ℤ)
    (hp₀ : ∀ k z, g₀ (k + v₀) (z + v₁) = g₀ k z)
    (hp₁ : ∀ k z, g₁ (k + v₀) (z + v₁) = g₁ k z) (k z : ℤ) :
    gridPotential g₀ g₁ (k + v₀) (z + v₁) - gridPotential g₀ g₁ k z =
      gridPotential g₀ g₁ v₀ v₁ := by
  -- First shift `z` from `0` to `z`, then `k` from `0` to `k`.
  have hz : ∀ k' z', gridPotential g₀ g₁ (k' + v₀) (z' + v₁) - gridPotential g₀ g₁ k' z' =
      gridPotential g₀ g₁ (k' + v₀) v₁ - gridPotential g₀ g₁ k' 0 := by
    intro k' z'
    induction z' using Int.induction_on with
    | zero => simp
    | succ u ih =>
      have h1 := gridPotential_step_y g₀ g₁ (k' + v₀) ((u : ℤ) + v₁)
      have h2 := gridPotential_step_y g₀ g₁ k' (u : ℤ)
      have h3 := hp₁ k' (u : ℤ)
      rw [show ((u : ℤ) + 1) + v₁ = ((u : ℤ) + v₁) + 1 by ring]
      linarith
    | pred u ih =>
      have h1 := gridPotential_step_y g₀ g₁ (k' + v₀) (-(u : ℤ) - 1 + v₁)
      have h2 := gridPotential_step_y g₀ g₁ k' (-(u : ℤ) - 1)
      have h3 := hp₁ k' (-(u : ℤ) - 1)
      rw [show -(u : ℤ) - 1 + v₁ + 1 = -(u : ℤ) + v₁ by ring] at h1
      rw [show -(u : ℤ) - 1 + 1 = -(u : ℤ) by ring] at h2
      linarith
  rw [hz k z]
  induction k using Int.induction_on with
  | zero => simp
  | succ s ih =>
    have h1 := gridPotential_step_x g₀ g₁ hsq ((s : ℤ) + v₀) v₁
    have h2 := gridPotential_step_x g₀ g₁ hsq (s : ℤ) 0
    have h3 : g₀ ((s : ℤ) + v₀) (0 + v₁) = g₀ (s : ℤ) 0 := hp₀ (s : ℤ) 0
    rw [zero_add] at h3
    rw [show ((s : ℤ) + 1) + v₀ = ((s : ℤ) + v₀) + 1 by ring]
    linarith
  | pred s ih =>
    have h1 := gridPotential_step_x g₀ g₁ hsq (-(s : ℤ) - 1 + v₀) v₁
    have h2 := gridPotential_step_x g₀ g₁ hsq (-(s : ℤ) - 1) 0
    have h3 : g₀ (-(s : ℤ) - 1 + v₀) (0 + v₁) = g₀ (-(s : ℤ) - 1) 0 := hp₀ (-(s : ℤ) - 1) 0
    rw [zero_add] at h3
    rw [show -(s : ℤ) - 1 + v₀ + 1 = -(s : ℤ) + v₀ by ring] at h1
    rw [show -(s : ℤ) - 1 + 1 = -(s : ℤ) by ring] at h2
    linarith

lemma gridPotential_parity (g₀ g₁ b : ℤ → ℤ → ℤ)
    (hp₀ : ∀ k z, g₀ k z % 2 = (1 + b k z + b (k + 1) z) % 2)
    (hp₁ : ∀ k z, g₁ k z % 2 = (1 + b k z + b k (z + 1)) % 2) (k z : ℤ) :
    gridPotential g₀ g₁ k z % 2 = (k + z + b 0 0 + b k z) % 2 := by
  unfold gridPotential
  have h1 := intSum_parity (fun s => g₀ s 0) (fun s => b s 0) (fun s => hp₀ s 0) k
  have h2 := intSum_parity (fun u => g₁ k u) (fun u => b k u) (fun u => hp₁ k u) z
  omega

end GridPotential

/-! ### Finite-group character factorization & lower bound for `κ_H(D)` -/

section FiniteGroupChar

/-- Every character `χ : H →+ AddCircle (1 : ℝ)` on a finite abelian group `H` of order `m`
    factors through `zmodToAddCircle m`. -/
lemma finite_char_factors_zmod {H : Type*} [AddCommGroup H] [Fintype H]
    (χ : H →+ AddCircle (1 : ℝ)) :
    ∃ φ : H →+ ZMod (Fintype.card H),
      ∀ y : H, χ y = @zmodToAddCircle (Fintype.card H) ⟨Fintype.card_ne_zero⟩ (φ y) := by
  let m := Fintype.card H
  have : NeZero m := ⟨Fintype.card_ne_zero⟩
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  -- For each `y : H`, `m • χ y = 0` in `AddCircle 1`, so `χ y = ↑(k / m)` for a unique `k ∈ ZMod m`.
  have hex : ∀ y : H, ∃ r : ZMod m, χ y = zmodToAddCircle m r := by
    intro y
    have hmy : m • χ y = 0 := by
      rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
    induction hz : χ y using QuotientAddGroup.induction_on with
    | H x =>
      have hmx : ((m * x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have : m • (x : AddCircle (1 : ℝ)) = ((m * x : ℝ) : AddCircle (1 : ℝ)) := by
          change ((m • x : ℝ) : AddCircle (1 : ℝ)) = _
          rw [nsmul_eq_mul]
        rw [← this, ← hz, hmy]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (quotientAddGroup_mk_eq_zero.mp hmx)
      have hxk : (m : ℝ) * x = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
      have hx : x = (k : ℝ) / (m : ℝ) := by field_simp [hm_ne] at hxk ⊢; linarith
      refine ⟨(k : ZMod m), ?_⟩
      change (x : AddCircle (1 : ℝ)) = (((((k : ZMod m).val : ℝ) / (m : ℝ)) : ℝ) : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      have hkm : ((k : ZMod m).val : ℤ) = k % (m : ℤ) := ZMod.val_intCast k
      refine ⟨-(k / (m : ℤ)), ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      have hdiv : (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) = k := Int.mul_ediv_add_emod k (m : ℤ)
      have hdivR : (m : ℝ) * ((k / (m : ℤ) : ℤ) : ℝ) + ((k : ZMod m).val : ℝ) = (k : ℝ) := by
        have : ((m : ℤ) * (k / (m : ℤ)) + ((k : ZMod m).val : ℤ) : ℤ) = k := by omega
        exact_mod_cast this
      rw [hx]
      field_simp [hm_ne]
      linarith
  -- `zmodToAddCircle m` is injective.
  have hinj : Function.Injective (zmodToAddCircle m) := by
    intro a b hab
    change ((((a.val : ℝ) / (m : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      ((((b.val : ℝ) / (m : ℝ)) : ℝ) : AddCircle (1 : ℝ)) at hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨k, hk⟩ := hab
    have hkeq : -(a.val : ℝ) / (m : ℝ) + (b.val : ℝ) / (m : ℝ) = (k : ℝ) := by
      simpa [zsmul_eq_mul, neg_div] using hk.symm
    have hdiff : (b.val : ℝ) - (a.val : ℝ) = (k : ℝ) * (m : ℝ) := by
      field_simp [hm_ne] at hkeq; linarith
    have hdiffZ : (b.val : ℤ) - (a.val : ℤ) = k * (m : ℤ) := by exact_mod_cast hdiff
    have ha : a.val < m := a.val_lt
    have hb : b.val < m := b.val_lt
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul] at hdiffZ
    have hval : a.val = b.val := by omega
    exact ZMod.val_injective m hval
  let φfun : H → ZMod m := fun y => (hex y).choose
  have hφ : ∀ y : H, χ y = zmodToAddCircle m (φfun y) := fun y => (hex y).choose_spec
  refine ⟨{
    toFun := φfun
    map_zero' := hinj (by rw [← hφ 0, map_zero, map_zero])
    map_add' := fun x y => hinj (by rw [← hφ (x + y), map_add, hφ x, hφ y, map_add])
  }, hφ⟩

/-- On any finite abelian group `H`, for every character `χ : H →+ AddCircle (1 : ℝ)` and finite
    `D : Finset H`, there exists a `D`-avoiding subset `A : Finset H` with
    `|A| / |H| ≥ charMinDist D χ`. -/
lemma finite_exists_avoids_ge_charMinDist
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (D : Finset H) (hD : D.Nonempty) (χ : H →+ AddCircle (1 : ℝ)) :
    ∃ A : Finset H, AvoidsFin D A ∧
      charMinDist D χ ≤ (A.card : ℝ) / (Fintype.card H : ℝ) := by
  classical
  let m := Fintype.card H
  have : NeZero m := ⟨Fintype.card_ne_zero⟩
  obtain ⟨φ, hφ⟩ := finite_char_factors_zmod χ
  -- Let `Q = card (φ.range)` (a positive divisor of `m`).
  let R : AddSubgroup (ZMod m) := φ.range
  let Q := Fintype.card R
  have hQpos : 0 < Q := Fintype.card_pos
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hQdvd : Q ∣ m := by
    have hmul : Fintype.card R * R.index = Fintype.card (ZMod m) := by
      simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_mul_index R
    rw [ZMod.card] at hmul
    exact ⟨R.index, hmul.symm⟩
  let d := m / Q
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (Fintype.card_pos) hQdvd) hQpos
  have hQd : d * Q = m := Nat.div_mul_cancel hQdvd
  -- Every element `r ∈ R` satisfies `d ∣ r.val` (because `Q • r = 0` in `ZMod m`).
  have hd_dvd : ∀ r : ZMod m, r ∈ R → d ∣ r.val := by
    intro r hr
    have hQr : Q • (⟨r, hr⟩ : R) = 0 := card_nsmul_eq_zero (x := (⟨r, hr⟩ : R))
    have hQr' : Q • r = 0 := congr_arg Subtype.val hQr
    have hmod : (Q * r.val) % m = 0 := by
      have h1 : ((Q * r.val : ℕ) : ZMod m) = 0 := by
        simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hQr'
      exact (ZMod.natCast_eq_zero_iff (Q * r.val) m).mp h1 |> Nat.mod_eq_zero_of_dvd
    have hdvd_m : m ∣ Q * r.val := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : Q * d ∣ Q * r.val := (mul_comm Q d ▸ hQd).symm ▸ hdvd_m
    exact (mul_dvd_mul_iff_left hQpos.ne').mp hdvd2
  -- Define the surjective homomorphism `ψ : H →+ ZMod Q` by `y ↦ ((φ y).val / d : ZMod Q)`.
  have hval_lt : ∀ y : H, (φ y).val / d < Q := by
    intro y
    have hlt : (φ y).val < m := (φ y).val_lt
    rw [← hQd] at hlt
    exact Nat.div_lt_of_lt_mul hlt
  have hψ_compat : ∀ y : H, zmodToAddCircle m (φ y) = zmodToAddCircle Q (((φ y).val / d : ℕ) : ZMod Q) := by
    intro y
    have hdv : d ∣ (φ y).val := hd_dvd (φ y) ⟨y, rfl⟩
    have hmul : d * ((φ y).val / d) = (φ y).val := Nat.mul_div_cancel' hdv
    have hvalQ : (((φ y).val / d : ℕ) : ZMod Q).val = (φ y).val / d :=
      ZMod.val_natCast_of_lt (hval_lt y)
    change ((((φ y).val : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      ((((((φ y).val / d : ℕ) : ZMod Q).val : ℝ) / (Q : ℝ) : ℝ) : AddCircle (1 : ℝ))
    rw [hvalQ]
    congr 1
    have hQdR : (d : ℝ) * (Q : ℝ) = (m : ℝ) := by exact_mod_cast hQd
    have hmulR : (d : ℝ) * (((φ y).val / d : ℕ) : ℝ) = ((φ y).val : ℝ) := by exact_mod_cast hmul
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := H)).ne'
    field_simp [hmR, hQR]
    nlinarith
  have hinjQ : Function.Injective (zmodToAddCircle Q) := by
    intro a b hab
    change ((((a.val : ℝ) / (Q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      ((((b.val : ℝ) / (Q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) at hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨k, hk⟩ := hab
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have hkeq : -(a.val : ℝ) / (Q : ℝ) + (b.val : ℝ) / (Q : ℝ) = (k : ℝ) := by
      simpa [zsmul_eq_mul, neg_div] using hk.symm
    have hdiff : (b.val : ℝ) - (a.val : ℝ) = (k : ℝ) * (Q : ℝ) := by
      field_simp [hQR] at hkeq; linarith
    have hdiffZ : (b.val : ℤ) - (a.val : ℤ) = k * (Q : ℤ) := by exact_mod_cast hdiff
    have ha : a.val < Q := a.val_lt
    have hb : b.val < Q := b.val_lt
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul] at hdiffZ
    exact ZMod.val_injective Q (by omega)
  let ψ : H →+ ZMod Q := {
    toFun := fun y => (((φ y).val / d : ℕ) : ZMod Q)
    map_zero' := by simp
    map_add' := fun x y => hinjQ (by
      rw [← hψ_compat (x + y), map_add, map_add, hψ_compat x, hψ_compat y, ← map_add])
  }
  -- `ψ` is surjective because `|ψ.range| = |φ.range| = Q = |ZMod Q|`.
  have hψ_surj : Function.Surjective ψ := by
    have hcard_range : Fintype.card ψ.range = Q := by
      -- Map `R → ψ.range` bijectively via `zmodToAddCircle`.
      have hbij : ∃ e : R ≃ ψ.range, True := by
        refine ⟨Equiv.ofBijective (fun r => ⟨((r.1.val / d : ℕ) : ZMod Q), by
          obtain ⟨y, hy⟩ := r.2
          exact ⟨y, by simp [ψ, hy]⟩⟩) ⟨?_, ?_⟩, trivial⟩
        · intro r₁ r₂ h
          ext
          obtain ⟨y₁, hy₁⟩ := r₁.2
          obtain ⟨y₂, hy₂⟩ := r₂.2
          have hval : ((r₁.1.val / d : ℕ) : ZMod Q) = ((r₂.1.val / d : ℕ) : ZMod Q) :=
            congr_arg Subtype.val h
          have h1 : (r₁.1.val / d : ℕ) = (r₂.1.val / d : ℕ) := by
            have := congr_arg ZMod.val hval
            rw [ZMod.val_natCast_of_lt (by rw [← hy₁]; exact hval_lt y₁),
                ZMod.val_natCast_of_lt (by rw [← hy₂]; exact hval_lt y₂)] at this
            exact this
          have hm1 : d * (r₁.1.val / d) = r₁.1.val := Nat.mul_div_cancel' (hd_dvd r₁.1 r₁.2)
          have hm2 : d * (r₂.1.val / d) = r₂.1.val := Nat.mul_div_cancel' (hd_dvd r₂.1 r₂.2)
          have hveq : r₁.1.val = r₂.1.val := by rw [← hm1, ← hm2, h1]
          exact ZMod.val_injective m hveq
        · rintro ⟨z, y, rfl⟩
          exact ⟨⟨φ y, ⟨y, rfl⟩⟩, rfl⟩
      obtain ⟨e, _⟩ := hbij
      exact (Fintype.card_congr e).symm
    have htop : ψ.range = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_range, ZMod.card]
    intro z
    have hz : z ∈ ψ.range := htop.symm ▸ trivial
    exact hz
  -- Let `K := min_{g ∈ D} min (ψ g).val (Q - (ψ g).val)`.
  let K : ℕ := D.inf' hD (fun g => min (ψ g).val (Q - (ψ g).val))
  have hK_le_min : ∀ g ∈ D, K ≤ min (ψ g).val (Q - (ψ g).val) := fun g hg =>
    Finset.inf'_le _ hg
  have hK_eq_min : (K : ℝ) / (Q : ℝ) = charMinDist D χ := by
    have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    apply le_antisymm
    · apply le_charMinDist hD
      intro g hg
      rw [hφ g, hψ_compat g]
      change (K : ℝ) / (Q : ℝ) ≤ circDistT (zmodToAddCircle Q (ψ g))
      rw [circDistT_zmodToAddCircle]
      apply div_le_div_of_nonneg_right _ hQposR.le
      exact_mod_cast hK_le_min g hg
    · obtain ⟨g₀, hg₀, hKg₀⟩ := Finset.exists_mem_eq_inf' hD (fun g => min (ψ g).val (Q - (ψ g).val))
      calc charMinDist D χ ≤ circDistT (χ g₀) := charMinDist_le hg₀
        _ = circDistT (zmodToAddCircle Q (ψ g₀)) := by
            rw [hφ g₀, hψ_compat g₀]; rfl
        _ = ((min (ψ g₀).val (Q - (ψ g₀).val) : ℕ) : ℝ) / (Q : ℝ) := circDistT_zmodToAddCircle _
        _ = (K : ℝ) / (Q : ℝ) := by rw [← hKg₀]
  have hKQ : K ≤ Q := by
    obtain ⟨g₀, hg₀⟩ := hD
    have h1 : K ≤ (ψ g₀).val := le_trans (hK_le_min g₀ hg₀) (min_le_left _ _)
    have h2 : (ψ g₀).val < Q := (ψ g₀).val_lt
    omega
  -- Define `A := { y : H | (ψ y).val < K }`.
  let A : Finset H := Finset.univ.filter (fun y => (ψ y).val < K)
  refine ⟨A, ?_, ?_⟩
  · -- `A` is `D`-avoiding by `levelSet_avoids`.
    have hav := levelSet_avoids D ψ K (fun g hg => by
      rw [circDistT_zmodToAddCircle]
      have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
      exact div_le_div_of_nonneg_right (by exact_mod_cast hK_le_min g hg) hQposR.le)
    intro x hx y hy
    exact hav x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
  · -- Every fiber of `ψ` has the same cardinality `d = m / Q`, so `A.card = K * d`.
    have hfiber_card : ∀ r : ZMod Q, (Finset.univ.filter (fun y : H => ψ y = r)).card =
        (Finset.univ.filter (fun y : H => ψ y = 0)).card := by
      intro r
      obtain ⟨g, hg⟩ := hψ_surj r
      apply Finset.card_bij (fun y _ => y - g)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_sub, hy, hg, sub_self]
      · intro y₁ _ y₂ _ heq
        exact sub_left_inj.mp heq
      · intro y hy
        refine ⟨y + g, ?_, add_sub_cancel_right y g⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_add, hy, zero_add, hg]
    have hsum_all : Q * (Finset.univ.filter (fun y : H => ψ y = 0)).card = m := by
      have hpart : m = ∑ r : ZMod Q, (Finset.univ.filter (fun y : H => ψ y = r)).card := by
        change (Finset.univ : Finset H).card = _
        rw [← Finset.card_biUnion]
        · congr 1; ext y; simp
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro y h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simp_rw [hfiber_card] at hpart
      rw [Finset.sum_const, Finset.card_univ, ZMod.card Q, smul_eq_mul] at hpart
      exact hpart.symm
    have h0_eq : (Finset.univ.filter (fun y : H => ψ y = 0)).card = d := by
      have : Q * (Finset.univ.filter (fun y : H => ψ y = 0)).card = Q * d := by
        rw [hsum_all, mul_comm Q d, hQd]
      exact Nat.eq_of_mul_eq_mul_left hQpos this
    let S : Finset (ZMod Q) := Finset.univ.filter (fun r : ZMod Q => r.val < K)
    have hScard : S.card = K := by
      have hinj : Set.InjOn (fun k : Fin K => (k.1 : ZMod Q))
          ((Finset.univ : Finset (Fin K)) : Set (Fin K)) := by
        intro a _ b _ hab
        ext
        dsimp only at hab
        have ha : (a.1 : ZMod Q).val = a.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le a.2 hKQ)
        have hb : (b.1 : ZMod Q).val = b.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le b.2 hKQ)
        have := congr_arg ZMod.val hab
        omega
      have hSeq : S = Finset.univ.image (fun k : Fin K => (k.1 : ZMod Q)) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr; exact ⟨⟨r.val, hr⟩, ZMod.natCast_zmod_val r⟩
        · rintro ⟨k, rfl⟩
          rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le k.2 hKQ)]
          exact k.2
      rw [hSeq, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
    have hAcard : A.card = K * d := by
      have hpart : A.card = ∑ r ∈ S, (Finset.univ.filter (fun y : H => ψ y = r)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext y; simp [A, S]
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro y h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simp_rw [hfiber_card, h0_eq] at hpart
      rw [Finset.sum_const, hScard, smul_eq_mul] at hpart
      exact hpart
    rw [← hK_eq_min, hAcard]
    have hQdR : (d : ℝ) * (Q : ℝ) = (m : ℝ) := by exact_mod_cast hQd
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := H)).ne'
    change (K : ℝ) / (Q : ℝ) ≤ ((K * d : ℕ) : ℝ) / (m : ℝ)
    push_cast
    rw [div_le_div_iff₀ (by exact_mod_cast hQpos) (by exact_mod_cast (Fintype.card_pos (α := H)))]
    nlinarith

/-- On any finite abelian group `H`, `kappa D` is attained by a character `χ : H →+ AddCircle 1`. -/
lemma finite_kappa_attained {H : Type*} [AddCommGroup H] [Fintype H]
    (D : Finset H) :
    ∃ χ : H →+ AddCircle (1 : ℝ), charMinDist D χ = kappa D := by
  classical
  let m := Fintype.card H
  have : NeZero m := ⟨Fintype.card_ne_zero⟩
  have : Finite (H →+ ZMod m) :=
    Finite.of_injective (fun f : H →+ ZMod m => (f : H → ZMod m)) DFunLike.coe_injective
  -- Characters of `H` factor through `H →+ ZMod m`, which is finite.
  have hfin : (Set.range (charMinDist D)).Finite := by
    let F : (H →+ ZMod m) → ℝ := fun φ => charMinDist D ((zmodToAddCircle m).comp φ)
    have hsub : Set.range (charMinDist D) ⊆ Set.range F := by
      rintro _ ⟨χ, rfl⟩
      obtain ⟨φ, hφ⟩ := finite_char_factors_zmod χ
      refine ⟨φ, ?_⟩
      dsimp only [F]
      congr 1
      ext y
      exact (hφ y).symm
    exact (Set.finite_range F).subset hsub
  have hne : (Set.range (charMinDist D)).Nonempty := ⟨charMinDist D 0, 0, rfl⟩
  have hmem : kappa D ∈ Set.range (charMinDist D) :=
    hfin.isClosed.csSup_mem hne hfin.bddAbove
  exact hmem

end FiniteGroupChar

/-! ### Proof of Proposition 3: Finite Two-Generator Abelian Lemma -/

section Prop3

/-- Surjective case of Proposition 3: when `H = ⟨a, b⟩`, every `{a, b}`-avoiding set
    `A : Finset H` satisfies `|A| / |H| ≤ κ_H({a, b})`. -/
lemma finite_two_generator_le_kappa_of_surj
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a b : H) (ha : a ≠ 0) (hb : b ≠ 0)
    (hsurj : Function.Surjective (fun p : ℤ × ℤ => p.1 • a + p.2 • b))
    (A : Finset H) (hA : AvoidsFin ({a, b} : Finset H) A) :
    (A.card : ℝ) / (Fintype.card H : ℝ) ≤ kappa ({a, b} : Finset H) := by
  classical
  let m := Fintype.card H
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  -- Step 1: Dual defect multigraph on vertices `H`, edges `H × Fin 2`.
  let u : H × Fin 2 → H := fun e => if e.2 = 0 then e.1 else e.1 - a
  let v : H × Fin 2 → H := fun e => if e.2 = 0 then e.1 - b else e.1
  let isDef : H × Fin 2 → Prop := fun e =>
    if e.2 = 0 then e.1 ∉ A ∧ e.1 + a ∉ A else e.1 ∉ A ∧ e.1 + b ∉ A
  let S : Finset (H × Fin 2) := Finset.univ.filter isDef
  let ind : H → ℤ := fun y => if y ∈ A then 1 else 0
  have hdef_ind₀ : ∀ y : H,
      (if (y, (0 : Fin 2)) ∈ S then (1 : ℤ) else 0) = 1 - ind y - ind (y + a) := by
    intro y
    have hnotboth : ¬ (y ∈ A ∧ y + a ∈ A) := by
      rintro ⟨h1, h2⟩
      exact hA (y + a) h2 y h1 (by simp)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isDef, ↓reduceIte, ind]
    by_cases h1 : y ∈ A <;> by_cases h2 : y + a ∈ A <;> simp_all
  have hdef_ind₁ : ∀ y : H,
      (if (y, (1 : Fin 2)) ∈ S then (1 : ℤ) else 0) = 1 - ind y - ind (y + b) := by
    intro y
    have hnotboth : ¬ (y ∈ A ∧ y + b ∈ A) := by
      rintro ⟨h1, h2⟩
      exact hA (y + b) h2 y h1 (by simp)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isDef, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, ind]
    by_cases h1 : y ∈ A <;> by_cases h2 : y + b ∈ A <;> simp_all
  -- Exact incidence lists at every square `y : H`:
  have hu_set : ∀ y : H, Finset.univ.filter (fun e : H × Fin 2 => u e = y) =
      {(y, (0 : Fin 2)), (y + a, (1 : Fin 2))} := by
    intro y
    ext ⟨z, i⟩
    fin_cases i
    · simp [u]
    · simp [u, sub_eq_iff_eq_add]
  have hv_set : ∀ y : H, Finset.univ.filter (fun e : H × Fin 2 => v e = y) =
      {(y + b, (0 : Fin 2)), (y, (1 : Fin 2))} := by
    intro y
    ext ⟨z, i⟩
    fin_cases i
    · simp [v, sub_eq_iff_eq_add]
    · simp [v]
  have hpair_ne₀ : ∀ y : H, (y, (0 : Fin 2)) ≠ (y + a, (1 : Fin 2)) :=
    fun y h => absurd (congr_arg Prod.snd h) (by decide : (0 : Fin 2) ≠ 1)
  have hpair_ne₁ : ∀ y : H, (y + b, (0 : Fin 2)) ≠ (y, (1 : Fin 2)) :=
    fun y h => absurd (congr_arg Prod.snd h) (by decide : (0 : Fin 2) ≠ 1)
  -- Every square `y : H` has even defect degree.
  have heven : ∀ y : H, Even ((S.filter (fun e => u e = y)).card +
                              (S.filter (fun e => v e = y)).card) := by
    intro y
    have hfilt_u : S.filter (fun e => u e = y) =
        ({(y, (0 : Fin 2)), (y + a, (1 : Fin 2))} : Finset (H × Fin 2)).filter (· ∈ S) := by
      rw [← hu_set y]; ext e; simp [and_comm]
    have hfilt_v : S.filter (fun e => v e = y) =
        ({(y + b, (0 : Fin 2)), (y, (1 : Fin 2))} : Finset (H × Fin 2)).filter (· ∈ S) := by
      rw [← hv_set y]; ext e; simp [and_comm]
    have hcu : ((S.filter (fun e => u e = y)).card : ℤ) =
        (if (y, (0 : Fin 2)) ∈ S then 1 else 0) + (if (y + a, (1 : Fin 2)) ∈ S then 1 else 0) := by
      rw [hfilt_u, Finset.card_filter, Finset.sum_pair (hpair_ne₀ y)]
      push_cast; split_ifs <;> simp
    have hcv : ((S.filter (fun e => v e = y)).card : ℤ) =
        (if (y + b, (0 : Fin 2)) ∈ S then 1 else 0) + (if (y, (1 : Fin 2)) ∈ S then 1 else 0) := by
      rw [hfilt_v, Finset.card_filter, Finset.sum_pair (hpair_ne₁ y)]
      push_cast; split_ifs <;> simp
    have htotZ : ((S.filter (fun e => u e = y)).card + (S.filter (fun e => v e = y)).card : ℤ) =
        4 - 2 * (ind y + ind (y + a) + ind (y + b) + ind (y + a + b)) := by
      rw [hcu, hcv, hdef_ind₀ y, hdef_ind₁ (y + a), hdef_ind₀ (y + b), hdef_ind₁ y]
      have hcomm : y + b + a = y + a + b := by abel
      rw [hcomm]
      ring
    have hevZ : Even (((S.filter (fun e => u e = y)).card + (S.filter (fun e => v e = y)).card : ℕ) : ℤ) := by
      refine ⟨2 - (ind y + ind (y + a) + ind (y + b) + ind (y + a + b)), ?_⟩
      push_cast
      omega
    obtain ⟨k, hk⟩ := hevZ
    exact ⟨k.toNat, by omega⟩
  -- Step 2: Apply Lemma 4.1 to obtain balanced signs `σ` and edge weights `f₀, f₁`.
  obtain ⟨σ, hσpm, hσbal⟩ := exists_balanced_signs_finset u v S heven
  let f₀ : H → ℤ := fun y => if (y, (0 : Fin 2)) ∈ S then σ (y, (0 : Fin 2)) else 0
  let f₁ : H → ℤ := fun y => if (y, (1 : Fin 2)) ∈ S then σ (y, (1 : Fin 2)) else 0
  have hf_sq : ∀ y : H, f₀ y + f₁ (y + a) = f₁ y + f₀ (y + b) := by
    intro y
    have hbal := hσbal y
    have hfilt_u : S.filter (fun e => u e = y) =
        ({(y, (0 : Fin 2)), (y + a, (1 : Fin 2))} : Finset (H × Fin 2)).filter (· ∈ S) := by
      rw [← hu_set y]; ext e; simp [and_comm]
    have hfilt_v : S.filter (fun e => v e = y) =
        ({(y + b, (0 : Fin 2)), (y, (1 : Fin 2))} : Finset (H × Fin 2)).filter (· ∈ S) := by
      rw [← hv_set y]; ext e; simp [and_comm]
    rw [hfilt_u, hfilt_v, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_pair (hpair_ne₀ y), Finset.sum_pair (hpair_ne₁ y)] at hbal
    change (f₀ y + f₁ (y + a)) - (f₀ (y + b) + f₁ y) = 0 at hbal
    omega
  have hf₀_abs : ∀ y : H, |f₀ y| = 1 - ind y - ind (y + a) := by
    intro y
    rw [← hdef_ind₀ y]
    dsimp only [f₀]
    by_cases hmem : (y, (0 : Fin 2)) ∈ S
    · simp only [hmem, ↓reduceIte]
      rcases hσpm _ hmem with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [hmem]
  have hf₁_abs : ∀ y : H, |f₁ y| = 1 - ind y - ind (y + b) := by
    intro y
    rw [← hdef_ind₁ y]
    dsimp only [f₁]
    by_cases hmem : (y, (1 : Fin 2)) ∈ S
    · simp only [hmem, ↓reduceIte]
      rcases hσpm _ hmem with h1 | h1 <;> rw [h1] <;> norm_num
    · simp [hmem]
  have hf₀_par : ∀ y : H, f₀ y % 2 = (1 + ind y + ind (y + a)) % 2 := by
    intro y
    have hab := hf₀_abs y
    have hpar_abs : f₀ y % 2 = |f₀ y| % 2 := by
      rcases le_or_gt 0 (f₀ y) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; omega
    rw [hpar_abs, hab]; omega
  have hf₁_par : ∀ y : H, f₁ y % 2 = (1 + ind y + ind (y + b)) % 2 := by
    intro y
    have hab := hf₁_abs y
    have hpar_abs : f₁ y % 2 = |f₁ y| % 2 := by
      rcases le_or_gt 0 (f₁ y) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; omega
    rw [hpar_abs, hab]; omega
  -- Step 3: Pull back to `ℤ²` and build `Φ = gridPotential g₀ g₁`.
  let π : ℤ × ℤ →+ H := {
    toFun := fun p => p.1 • a + p.2 • b
    map_zero' := by simp
    map_add' := fun p q => by simp [add_zsmul]; abel
  }
  let g₀ : ℤ → ℤ → ℤ := fun k z => f₀ (π (k, z))
  let g₁ : ℤ → ℤ → ℤ := fun k z => f₁ (π (k, z))
  have hg_sq : ∀ k z, g₀ k z + g₁ (k + 1) z = g₁ k z + g₀ k (z + 1) := by
    intro k z
    dsimp only [g₀, g₁]
    have h1 : π (k + 1, z) = π (k, z) + a := by
      change (k + 1) • a + z • b = (k • a + z • b) + a
      rw [add_zsmul, one_zsmul]; abel
    have h2 : π (k, z + 1) = π (k, z) + b := by
      change k • a + (z + 1) • b = (k • a + z • b) + b
      rw [add_zsmul, one_zsmul]; abel
    rw [h1, h2]
    exact hf_sq (π (k, z))
  let Φ : ℤ → ℤ → ℤ := gridPotential g₀ g₁
  -- Periodicity of `Φ` along `ker π`:
  have hΦ_trans : ∀ (v : ℤ × ℤ), π v = 0 → ∀ k z : ℤ,
      Φ (k + v.1) (z + v.2) - Φ k z = Φ v.1 v.2 := by
    intro v hv k z
    apply gridPotential_translate_of_periodic g₀ g₁ hg_sq v.1 v.2
    · intro k' z'
      dsimp only [g₀]
      have : π (k' + v.1, z' + v.2) = π (k', z') := by
        change π ((k', z') + v) = π (k', z')
        rw [map_add, hv, add_zero]
      rw [this]
    · intro k' z'
      dsimp only [g₁]
      have : π (k' + v.1, z' + v.2) = π (k', z') := by
        change π ((k', z') + v) = π (k', z')
        rw [map_add, hv, add_zero]
      rw [this]
  have hΦ_add : ∀ (v w : ℤ × ℤ), π v = 0 → π w = 0 →
      Φ (v.1 + w.1) (v.2 + w.2) = Φ v.1 v.2 + Φ w.1 w.2 := by
    intro v w _ hw
    have := hΦ_trans w hw v.1 v.2
    omega
  have hΦ_zsmul : ∀ (n : ℤ) (v : ℤ × ℤ), π v = 0 →
      Φ (n * v.1) (n * v.2) = n * Φ v.1 v.2 := by
    intro n v hv
    have hneg : ∀ w : ℤ × ℤ, π w = 0 → Φ (-w.1) (-w.2) = -Φ w.1 w.2 := by
      intro w hw
      have h0 := hΦ_add (-w.1, -w.2) w (by change π (-w) = 0; rw [map_neg, hw, neg_zero]) hw
      simp only [neg_add_cancel] at h0
      have h00 : Φ 0 0 = 0 := gridPotential_zero_zero g₀ g₁
      omega
    induction n using Int.induction_on with
    | zero => simp [Φ]
    | succ k ih =>
      have hk : π ((k : ℤ) • v) = 0 := by rw [map_zsmul, hv, smul_zero]
      have h1 := hΦ_add ((k : ℤ) * v.1, (k : ℤ) * v.2) v hk hv
      rw [show ((k : ℤ) + 1) * v.1 = (k : ℤ) * v.1 + v.1 by ring,
          show ((k : ℤ) + 1) * v.2 = (k : ℤ) * v.2 + v.2 by ring, h1, ih]
      ring
    | pred k ih =>
      have hk : π ((-(k : ℤ)) • v) = 0 := by rw [map_zsmul, hv, smul_zero]
      have hmv : π (-v) = 0 := by rw [map_neg, hv, neg_zero]
      have h1 := hΦ_add ((-(k : ℤ)) * v.1, (-(k : ℤ)) * v.2) (-v.1, -v.2) hk hmv
      have h2 := hneg v hv
      rw [show (-(k : ℤ) - 1) * v.1 = (-(k : ℤ)) * v.1 + (-v.1) by ring,
          show (-(k : ℤ) - 1) * v.2 = (-(k : ℤ)) * v.2 + (-v.2) by ring, h1, ih, h2]
      ring
  -- Parity of `Φ` on `ker π`:
  have hΦ_par : ∀ v : ℤ × ℤ, π v = 0 → Φ v.1 v.2 % 2 = (v.1 + v.2) % 2 := by
    intro v hv
    have h := gridPotential_parity g₀ g₁ (fun k z => ind (π (k, z)))
      (fun k z => by
        dsimp only [g₀]
        have h1 : π (k + 1, z) = π (k, z) + a := by
          change (k + 1) • a + z • b = (k • a + z • b) + a; rw [add_zsmul, one_zsmul]; abel
        rw [h1]; exact hf₀_par (π (k, z)))
      (fun k z => by
        dsimp only [g₁]
        have h2 : π (k, z + 1) = π (k, z) + b := by
          change k • a + (z + 1) • b = (k • a + z • b) + b; rw [add_zsmul, one_zsmul]; abel
        rw [h2]; exact hf₁_par (π (k, z)))
      v.1 v.2
    have hv0 : π (v.1, v.2) = π (0, 0) := by
      change π v = π 0; rw [hv, map_zero]
    rw [hv0] at h
    change gridPotential g₀ g₁ v.1 v.2 % 2 = _
    omega
  -- Step 4: Lagrange splitting on `Λ₂ = ker π` (`m • p ∈ Λ₂` for all `p : ℤ²`).
  have hker_m0 : π ((m : ℤ), 0) = 0 := by
    change (m : ℤ) • a + (0 : ℤ) • b = 0
    rw [zero_zsmul, add_zero, natCast_zsmul, card_nsmul_eq_zero]
  have hker_0m : π (0, (m : ℤ)) = 0 := by
    change (0 : ℤ) • a + (m : ℤ) • b = 0
    rw [zero_zsmul, zero_add, natCast_zsmul, card_nsmul_eq_zero]
  let β : ℤ × ℤ → ℤ := fun v => (Φ v.1 v.2 - v.1 - v.2) / 2
  have h2β : ∀ v : ℤ × ℤ, π v = 0 → 2 * β v = Φ v.1 v.2 - v.1 - v.2 := by
    intro v hv
    have hpar := hΦ_par v hv
    dsimp only [β]; omega
  let α₀ : ℝ := (β ((m : ℤ), 0) : ℝ) / (m : ℝ)
  let α₁ : ℝ := (β (0, (m : ℤ)) : ℝ) / (m : ℝ)
  let w₀ : ℝ := 1 + 2 * α₀
  let w₁ : ℝ := 1 + 2 * α₁
  have hm_w₀ : (m : ℝ) * w₀ = (Φ (m : ℤ) 0 : ℝ) := by
    have h2 := h2β ((m : ℤ), 0) hker_m0
    dsimp only at h2
    have h2R : (2 : ℝ) * (β ((m : ℤ), 0) : ℝ) = (Φ (m : ℤ) 0 : ℝ) - (m : ℝ) := by
      have : (2 * β ((m : ℤ), 0) : ℤ) = Φ (m : ℤ) 0 - (m : ℤ) := by omega
      exact_mod_cast this
    dsimp only [w₀, α₀]
    field_simp [hm_posR.ne']
    linarith
  have hm_w₁ : (m : ℝ) * w₁ = (Φ 0 (m : ℤ) : ℝ) := by
    have h2 := h2β (0, (m : ℤ)) hker_0m
    dsimp only at h2
    have h2R : (2 : ℝ) * (β (0, (m : ℤ)) : ℝ) = (Φ 0 (m : ℤ) : ℝ) - (m : ℝ) := by
      have : (2 * β (0, (m : ℤ)) : ℤ) = Φ 0 (m : ℤ) - (m : ℤ) := by omega
      exact_mod_cast this
    dsimp only [w₁, α₁]
    field_simp [hm_posR.ne']
    linarith
  have hα_int : ∀ v : ℤ × ℤ, π v = 0 → (v.1 : ℝ) * α₀ + (v.2 : ℝ) * α₁ = (β v : ℝ) := by
    intro v hv
    -- Compare `Φ (m * v.1) (m * v.2)` two ways!
    have hL : Φ ((m : ℤ) * v.1) ((m : ℤ) * v.2) = (m : ℤ) * Φ v.1 v.2 := hΦ_zsmul (m : ℤ) v hv
    have hR1 : Φ (v.1 * (m : ℤ)) 0 = v.1 * Φ (m : ℤ) 0 := by
      simpa [mul_zero] using hΦ_zsmul v.1 ((m : ℤ), 0) hker_m0
    have hR2 : Φ 0 (v.2 * (m : ℤ)) = v.2 * Φ 0 (m : ℤ) := by
      simpa [mul_zero] using hΦ_zsmul v.2 (0, (m : ℤ)) hker_0m
    have hker1 : π (v.1 * (m : ℤ), 0) = 0 := by
      have heq : (v.1 * (m : ℤ), (0 : ℤ)) = v.1 • ((m : ℤ), (0 : ℤ)) := by ext <;> simp
      rw [heq, map_zsmul, hker_m0, smul_zero]
    have hker2 : π (0, v.2 * (m : ℤ)) = 0 := by
      have heq : ((0 : ℤ), v.2 * (m : ℤ)) = v.2 • ((0 : ℤ), (m : ℤ)) := by ext <;> simp
      rw [heq, map_zsmul, hker_0m, smul_zero]
    have hR := hΦ_add (v.1 * (m : ℤ), 0) (0, v.2 * (m : ℤ)) hker1 hker2
    rw [add_zero, zero_add, hR1, hR2] at hR
    have hEq : (m : ℤ) * Φ v.1 v.2 = v.1 * Φ (m : ℤ) 0 + v.2 * Φ 0 (m : ℤ) := by
      rw [← hL, mul_comm (m : ℤ) v.1, mul_comm (m : ℤ) v.2, hR]
    have h2v := h2β v hv
    have h2m0 := h2β ((m : ℤ), 0) hker_m0
    have h20m := h2β (0, (m : ℤ)) hker_0m
    dsimp only at h2m0 h20m
    have hβ_eq : (m : ℤ) * β v = v.1 * β ((m : ℤ), 0) + v.2 * β (0, (m : ℤ)) := by
      have : 2 * ((m : ℤ) * β v) = 2 * (v.1 * β ((m : ℤ), 0) + v.2 * β (0, (m : ℤ))) := by
        linear_combination (m : ℤ) * h2v - v.1 * h2m0 - v.2 * h20m + hEq
      omega
    have hβ_eqR : (m : ℝ) * (β v : ℝ) =
        (v.1 : ℝ) * (β ((m : ℤ), 0) : ℝ) + (v.2 : ℝ) * (β (0, (m : ℤ)) : ℝ) := by
      exact_mod_cast hβ_eq
    dsimp only [α₀, α₁]
    field_simp [hm_posR.ne']
    linarith
  -- Descend `(k, z) ↦ ↑(k * α₀ + z * α₁)` along `π` to a character `χ : H →+ AddCircle (1 : ℝ)`.
  let sec : H → ℤ × ℤ := Function.surjInv hsurj
  have hsec : ∀ y : H, π (sec y) = y := fun y => Function.surjInv_eq hsurj y
  have hχ_wd : ∀ p q : ℤ × ℤ, π p = π q →
      ((((p.1 : ℝ) * α₀ + (p.2 : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ)) =
       (((q.1 : ℝ) * α₀ + (q.2 : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ))) := by
    intro p q hpq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    have hker : π (q - p) = 0 := by rw [map_sub, hpq, sub_self]
    refine ⟨β (q - p), ?_⟩
    have := hα_int (q - p) hker
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at this
    simp only [zsmul_eq_mul, mul_one]
    linarith
  let χ : H →+ AddCircle (1 : ℝ) := {
    toFun := fun y => (((((sec y).1 : ℝ) * α₀ + ((sec y).2 : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ)))
    map_zero' := by
      have := hχ_wd (sec 0) (0, 0) (by rw [hsec 0]; simp [π])
      simpa using this
    map_add' := fun x y => by
      have := hχ_wd (sec (x + y)) (sec x + sec y) (by rw [hsec, map_add, hsec, hsec])
      rw [this]
      change (((((sec x).1 + (sec y).1 : ℤ) : ℝ) * α₀ + (((sec x).2 + (sec y).2 : ℤ) : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ)) = _
      rw [← QuotientAddGroup.mk_add]
      congr 1; push_cast; ring
  }
  have hχ_a : χ a = (α₀ : AddCircle (1 : ℝ)) := by
    have h10 : π (1, 0) = a := by simp [π]
    have := hχ_wd (sec a) (1, 0) (by rw [hsec a, h10])
    change (((((sec a).1 : ℝ) * α₀ + ((sec a).2 : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ))) = _
    rw [this]; simp
  have hχ_b : χ b = (α₁ : AddCircle (1 : ℝ)) := by
    have h01 : π (0, 1) = b := by simp [π]
    have := hχ_wd (sec b) (0, 1) (by rw [hsec b, h01])
    change (((((sec b).1 : ℝ) * α₀ + ((sec b).2 : ℝ) * α₁ : ℝ) : AddCircle (1 : ℝ))) = _
    rw [this]; simp
  -- Step 5: Bijection-sum evaluation for `i = 0` and `i = 1`.
  have hsum_f₀ : ∑ y : H, f₀ y = Φ (m : ℤ) 0 := by
    have hker_each : ∀ y : H, π ((sec y).1 + 1 - (sec (y + a)).1, (sec y).2 - (sec (y + a)).2) = 0 := by
      intro y
      have hadd : π ((sec y).1 + 1, (sec y).2) = y + a := by
        have hp : ((sec y).1 + 1, (sec y).2) = sec y + (1, 0) := by ext <;> simp
        rw [hp, map_add, hsec y]; simp [π]
      have hsub : ((sec y).1 + 1 - (sec (y + a)).1, (sec y).2 - (sec (y + a)).2) =
          ((sec y).1 + 1, (sec y).2) - sec (y + a) := by ext <;> simp
      rw [hsub, map_sub, hadd, hsec (y + a), sub_self]
    have hstep : ∀ y : H, f₀ y = Φ (sec (y + a)).1 (sec (y + a)).2 - Φ (sec y).1 (sec y).2 +
        Φ ((sec y).1 + 1 - (sec (y + a)).1) ((sec y).2 - (sec (y + a)).2) := by
      intro y
      have h1 : f₀ y = Φ ((sec y).1 + 1) (sec y).2 - Φ (sec y).1 (sec y).2 := by
        have := gridPotential_step_x g₀ g₁ hg_sq (sec y).1 (sec y).2
        dsimp only [Φ, g₀] at this ⊢
        rw [hsec y] at this
        exact this.symm
      have h2 := hΦ_trans ((sec y).1 + 1 - (sec (y + a)).1, (sec y).2 - (sec (y + a)).2) (hker_each y)
        (sec (y + a)).1 (sec (y + a)).2
      rw [show (sec (y + a)).1 + ((sec y).1 + 1 - (sec (y + a)).1) = (sec y).1 + 1 by ring,
          show (sec (y + a)).2 + ((sec y).2 - (sec (y + a)).2) = (sec y).2 by ring] at h2
      linarith
    have hcancel : ∑ y : H, (Φ (sec (y + a)).1 (sec (y + a)).2 - Φ (sec y).1 (sec y).2) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hbij : ∑ y : H, Φ (sec (y + a)).1 (sec (y + a)).2 = ∑ y : H, Φ (sec y).1 (sec y).2 :=
        Equiv.sum_comp (Equiv.addRight a) (fun y => Φ (sec y).1 (sec y).2)
      rw [hbij, sub_self]
    have hsum_hom : ∀ (T : Finset H) (v : H → ℤ × ℤ), (∀ y ∈ T, π (v y) = 0) →
        ∑ y ∈ T, Φ (v y).1 (v y).2 = Φ (∑ y ∈ T, (v y).1) (∑ y ∈ T, (v y).2) := by
      intro T v hv
      induction T using Finset.induction_on with
      | empty => simp [Φ]
      | insert x T hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
        rw [ih (fun y hy => hv y (Finset.mem_insert_of_mem hy))]
        have hkerT : π (∑ y ∈ T, (v y).1, ∑ y ∈ T, (v y).2) = 0 := by
          have : (∑ y ∈ T, (v y).1, ∑ y ∈ T, (v y).2) = ∑ y ∈ T, v y := by
            ext <;> simp [Prod.fst_sum, Prod.snd_sum]
          rw [this, map_sum]
          exact Finset.sum_eq_zero (fun y hy => hv y (Finset.mem_insert_of_mem hy))
        exact (hΦ_add (v x) (∑ y ∈ T, (v y).1, ∑ y ∈ T, (v y).2) (hv x (Finset.mem_insert_self x T)) hkerT).symm
    have hsum_v1 : ∑ y : H, ((sec y).1 + 1 - (sec (y + a)).1) = (m : ℤ) := by
      have hbij : ∑ y : H, (sec (y + a)).1 = ∑ y : H, (sec y).1 :=
        Equiv.sum_comp (Equiv.addRight a) (fun y => (sec y).1)
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hbij]
      ring
    have hsum_v2 : ∑ y : H, ((sec y).2 - (sec (y + a)).2) = 0 := by
      have hbij : ∑ y : H, (sec (y + a)).2 = ∑ y : H, (sec y).2 :=
        Equiv.sum_comp (Equiv.addRight a) (fun y => (sec y).2)
      rw [Finset.sum_sub_distrib, hbij, sub_self]
    calc ∑ y : H, f₀ y
        = ∑ y : H, ((Φ (sec (y + a)).1 (sec (y + a)).2 - Φ (sec y).1 (sec y).2) +
            Φ ((sec y).1 + 1 - (sec (y + a)).1) ((sec y).2 - (sec (y + a)).2)) :=
          Finset.sum_congr rfl (fun y _ => hstep y)
      _ = (∑ y : H, (Φ (sec (y + a)).1 (sec (y + a)).2 - Φ (sec y).1 (sec y).2)) +
          (∑ y : H, Φ ((sec y).1 + 1 - (sec (y + a)).1) ((sec y).2 - (sec (y + a)).2)) :=
          Finset.sum_add_distrib
      _ = 0 + Φ (∑ y : H, ((sec y).1 + 1 - (sec (y + a)).1)) (∑ y : H, ((sec y).2 - (sec (y + a)).2)) := by
          rw [hcancel, hsum_hom Finset.univ (fun y => ((sec y).1 + 1 - (sec (y + a)).1, (sec y).2 - (sec (y + a)).2))
            (fun y _ => hker_each y)]
      _ = Φ (m : ℤ) 0 := by rw [zero_add, hsum_v1, hsum_v2]
  have hsum_f₁ : ∑ y : H, f₁ y = Φ 0 (m : ℤ) := by
    have hker_each : ∀ y : H, π ((sec y).1 - (sec (y + b)).1, (sec y).2 + 1 - (sec (y + b)).2) = 0 := by
      intro y
      have hadd : π ((sec y).1, (sec y).2 + 1) = y + b := by
        have hp : ((sec y).1, (sec y).2 + 1) = sec y + (0, 1) := by ext <;> simp
        rw [hp, map_add, hsec y]; simp [π]
      have hsub : ((sec y).1 - (sec (y + b)).1, (sec y).2 + 1 - (sec (y + b)).2) =
          ((sec y).1, (sec y).2 + 1) - sec (y + b) := by ext <;> simp
      rw [hsub, map_sub, hadd, hsec (y + b), sub_self]
    have hstep : ∀ y : H, f₁ y = Φ (sec (y + b)).1 (sec (y + b)).2 - Φ (sec y).1 (sec y).2 +
        Φ ((sec y).1 - (sec (y + b)).1) ((sec y).2 + 1 - (sec (y + b)).2) := by
      intro y
      have h1 : f₁ y = Φ (sec y).1 ((sec y).2 + 1) - Φ (sec y).1 (sec y).2 := by
        have := gridPotential_step_y g₀ g₁ (sec y).1 (sec y).2
        dsimp only [Φ, g₁] at this ⊢
        rw [hsec y] at this
        exact this.symm
      have h2 := hΦ_trans ((sec y).1 - (sec (y + b)).1, (sec y).2 + 1 - (sec (y + b)).2) (hker_each y)
        (sec (y + b)).1 (sec (y + b)).2
      rw [show (sec (y + b)).1 + ((sec y).1 - (sec (y + b)).1) = (sec y).1 by ring,
          show (sec (y + b)).2 + ((sec y).2 + 1 - (sec (y + b)).2) = (sec y).2 + 1 by ring] at h2
      linarith
    have hcancel : ∑ y : H, (Φ (sec (y + b)).1 (sec (y + b)).2 - Φ (sec y).1 (sec y).2) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hbij : ∑ y : H, Φ (sec (y + b)).1 (sec (y + b)).2 = ∑ y : H, Φ (sec y).1 (sec y).2 :=
        Equiv.sum_comp (Equiv.addRight b) (fun y => Φ (sec y).1 (sec y).2)
      rw [hbij, sub_self]
    have hsum_hom : ∀ (T : Finset H) (v : H → ℤ × ℤ), (∀ y ∈ T, π (v y) = 0) →
        ∑ y ∈ T, Φ (v y).1 (v y).2 = Φ (∑ y ∈ T, (v y).1) (∑ y ∈ T, (v y).2) := by
      intro T v hv
      induction T using Finset.induction_on with
      | empty => simp [Φ]
      | insert x T hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
        rw [ih (fun y hy => hv y (Finset.mem_insert_of_mem hy))]
        have hkerT : π (∑ y ∈ T, (v y).1, ∑ y ∈ T, (v y).2) = 0 := by
          have : (∑ y ∈ T, (v y).1, ∑ y ∈ T, (v y).2) = ∑ y ∈ T, v y := by
            ext <;> simp [Prod.fst_sum, Prod.snd_sum]
          rw [this, map_sum]
          exact Finset.sum_eq_zero (fun y hy => hv y (Finset.mem_insert_of_mem hy))
        exact (hΦ_add (v x) (∑ y ∈ T, (v y).1, ∑ y ∈ T, (v y).2) (hv x (Finset.mem_insert_self x T)) hkerT).symm
    have hsum_v1 : ∑ y : H, ((sec y).1 - (sec (y + b)).1) = 0 := by
      have hbij : ∑ y : H, (sec (y + b)).1 = ∑ y : H, (sec y).1 :=
        Equiv.sum_comp (Equiv.addRight b) (fun y => (sec y).1)
      rw [Finset.sum_sub_distrib, hbij, sub_self]
    have hsum_v2 : ∑ y : H, ((sec y).2 + 1 - (sec (y + b)).2) = (m : ℤ) := by
      have hbij : ∑ y : H, (sec (y + b)).2 = ∑ y : H, (sec y).2 :=
        Equiv.sum_comp (Equiv.addRight b) (fun y => (sec y).2)
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hbij]
      ring
    calc ∑ y : H, f₁ y
        = ∑ y : H, ((Φ (sec (y + b)).1 (sec (y + b)).2 - Φ (sec y).1 (sec y).2) +
            Φ ((sec y).1 - (sec (y + b)).1) ((sec y).2 + 1 - (sec (y + b)).2)) :=
          Finset.sum_congr rfl (fun y _ => hstep y)
      _ = (∑ y : H, (Φ (sec (y + b)).1 (sec (y + b)).2 - Φ (sec y).1 (sec y).2)) +
          (∑ y : H, Φ ((sec y).1 - (sec (y + b)).1) ((sec y).2 + 1 - (sec (y + b)).2)) :=
          Finset.sum_add_distrib
      _ = 0 + Φ (∑ y : H, ((sec y).1 - (sec (y + b)).1)) (∑ y : H, ((sec y).2 + 1 - (sec (y + b)).2)) := by
          rw [hcancel, hsum_hom Finset.univ (fun y => ((sec y).1 - (sec (y + b)).1, (sec y).2 + 1 - (sec (y + b)).2))
            (fun y _ => hker_each y)]
      _ = Φ 0 (m : ℤ) := by rw [zero_add, hsum_v1, hsum_v2]
  -- Step 6: Triangle inequality -> `|w₀|, |w₁| ≤ 1 - 2δ` -> `‖χ(a)‖, ‖χ(b)‖ ≥ δ`.
  have hsum_ind : ∑ y : H, ind y = (A.card : ℤ) := by
    simp [ind]
  have hsum_abs₀ : ∑ y : H, |f₀ y| = (m : ℤ) - 2 * (A.card : ℤ) := by
    simp_rw [hf₀_abs, Finset.sum_sub_distrib]
    have hshift : ∑ y : H, ind (y + a) = ∑ y : H, ind y :=
      Equiv.sum_comp (Equiv.addRight a) ind
    rw [hshift, hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hsum_abs₁ : ∑ y : H, |f₁ y| = (m : ℤ) - 2 * (A.card : ℤ) := by
    simp_rw [hf₁_abs, Finset.sum_sub_distrib]
    have hshift : ∑ y : H, ind (y + b) = ∑ y : H, ind y :=
      Equiv.sum_comp (Equiv.addRight b) ind
    rw [hshift, hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hbd₀ : |Φ (m : ℤ) 0| ≤ (m : ℤ) - 2 * (A.card : ℤ) := by
    rw [← hsum_f₀, ← hsum_abs₀]
    exact Finset.abs_sum_le_sum_abs _ _
  have hbd₁ : |Φ 0 (m : ℤ)| ≤ (m : ℤ) - 2 * (A.card : ℤ) := by
    rw [← hsum_f₁, ← hsum_abs₁]
    exact Finset.abs_sum_le_sum_abs _ _
  set δ : ℝ := (A.card : ℝ) / (m : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hw₀_le : |1 + 2 * α₀| ≤ 1 - 2 * δ := by
    have hR : |(m : ℝ) * w₀| ≤ (m : ℝ) - 2 * (A.card : ℝ) := by
      rw [hm_w₀]
      exact_mod_cast hbd₀
    rw [abs_mul, abs_of_pos hm_posR] at hR
    have hmul : |w₀| * (m : ℝ) ≤ (m : ℝ) - 2 * (A.card : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hm_posR).mpr hmul
    have heq : ((m : ℝ) - 2 * (A.card : ℝ)) / (m : ℝ) = 1 - 2 * δ := by
      dsimp only [δ]; field_simp [hm_posR.ne']
    rw [heq] at hdiv
    exact hdiv
  have hw₁_le : |1 + 2 * α₁| ≤ 1 - 2 * δ := by
    have hR : |(m : ℝ) * w₁| ≤ (m : ℝ) - 2 * (A.card : ℝ) := by
      rw [hm_w₁]
      exact_mod_cast hbd₁
    rw [abs_mul, abs_of_pos hm_posR] at hR
    have hmul : |w₁| * (m : ℝ) ≤ (m : ℝ) - 2 * (A.card : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hm_posR).mpr hmul
    have heq : ((m : ℝ) - 2 * (A.card : ℝ)) / (m : ℝ) = 1 - 2 * δ := by
      dsimp only [δ]; field_simp [hm_posR.ne']
    rw [heq] at hdiv
    exact hdiv
  have hdist_a : δ ≤ circDistT (χ a) := by
    rw [hχ_a, circDistT_coe]
    exact circDist_ge_of_abs_one_add_two_mul_le hδ_nonneg hw₀_le
  have hdist_b : δ ≤ circDistT (χ b) := by
    rw [hχ_b, circDistT_coe]
    exact circDist_ge_of_abs_one_add_two_mul_le hδ_nonneg hw₁_le
  refine le_trans ?_ (charMinDist_le_kappa ({a, b} : Finset H) χ)
  apply le_charMinDist (by simp : ({a, b} : Finset H).Nonempty)
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact hdist_a
  · exact hdist_b

/-- **Proposition 3 (General finite abelian group, upper bound):**
    For EVERY finite abelian group `H` and EVERY `a, b ∈ H \ {0}` (not assuming `H = ⟨a, b⟩`),
    every `{a, b}`-avoiding subset `A : Finset H` satisfies `|A| / |H| ≤ κ_H({a, b})`. -/
theorem finite_two_generator_le_kappa
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a b : H) (ha : a ≠ 0) (hb : b ≠ 0)
    (A : Finset H) (hA : AvoidsFin ({a, b} : Finset H) A) :
    (A.card : ℝ) / (Fintype.card H : ℝ) ≤ kappa ({a, b} : Finset H) := by
  classical
  let K : AddSubgroup H := AddSubgroup.closure ({a, b} : Set H)
  have haK : a ∈ K := AddSubgroup.subset_closure (by simp)
  have hbK : b ∈ K := AddSubgroup.subset_closure (by simp)
  let a' : K := ⟨a, haK⟩
  let b' : K := ⟨b, hbK⟩
  have ha' : a' ≠ 0 := fun h => ha (congr_arg Subtype.val h)
  have hb' : b' ≠ 0 := fun h => hb (congr_arg Subtype.val h)
  -- `ℤ × ℤ → K` is surjective.
  have hsurjK : Function.Surjective (fun p : ℤ × ℤ => p.1 • a' + p.2 • b') := by
    intro ⟨x, hx⟩
    have hmem : x ∈ (AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b : AddSubgroup H) := by
      have hle : K ≤ AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b := by
        rw [AddSubgroup.closure_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hza | hzb
        · rw [hza]; exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)
        · rw [hzb]; exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b)
      exact hle hx
    rw [AddSubgroup.mem_sup] at hmem
    obtain ⟨u, hu, v, hv, rfl⟩ := hmem
    obtain ⟨p₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    obtain ⟨p₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    exact ⟨(p₁, p₂), rfl⟩
  -- Every character of `K` extends to `H`, so `κ_K({a', b'}) ≤ κ_H({a, b})`.
  have hkappa_le : kappa ({a', b'} : Finset K) ≤ kappa ({a, b} : Finset H) := by
    apply kappa_le
    intro ψ
    obtain ⟨χ, hχ⟩ := extend_char_of_finite_quotient K ψ
    refine le_trans ?_ (charMinDist_le_kappa ({a, b} : Finset H) χ)
    apply le_charMinDist (by simp : ({a, b} : Finset H).Nonempty)
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hga | hgb
    · rw [hga, show χ a = ψ a' from hχ a']; exact charMinDist_le (by simp)
    · rw [hgb, show χ b = ψ b' from hχ b']; exact charMinDist_le (by simp)
  -- Decompose `A` across cosets `c : H ⧸ K` and apply the surjective theorem to each coset.
  have hcoset_le : ∀ c : H ⧸ K,
      ((A.filter (fun x => QuotientAddGroup.mk x = c)).card : ℝ) ≤
      kappa ({a', b'} : Finset K) * (Fintype.card K : ℝ) := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H r =>
      let B : Finset K := Finset.univ.filter (fun k : K => r + k.1 ∈ A)
      have hB_av : AvoidsFin ({a', b'} : Finset K) B := by
        intro x hx y hy hdiff
        have hxA : r + x.1 ∈ A := (Finset.mem_filter.mp hx).2
        have hyA : r + y.1 ∈ A := (Finset.mem_filter.mp hy).2
        have hsub : (r + x.1) - (r + y.1) = (x - y).1 := by
          change (r + x.1) - (r + y.1) = x.1 - y.1; abel
        apply hA (r + x.1) hxA (r + y.1) hyA
        rw [hsub]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff ⊢
        rcases hdiff with h | h
        · exact Or.inl (congr_arg Subtype.val h)
        · exact Or.inr (congr_arg Subtype.val h)
      have hB_card : (A.filter (fun x => (QuotientAddGroup.mk x : H ⧸ K) = QuotientAddGroup.mk r)).card =
          B.card := by
        apply Finset.card_bij (fun x hx => ⟨x - r, by
          have hq := (Finset.mem_filter.mp hx).2
          have := QuotientAddGroup.eq.mp hq
          have : -x + r ∈ K := this
          have hneg := K.neg_mem this
          simpa [neg_add, sub_eq_add_neg, add_comm] using hneg⟩)
        · intro x hx
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [add_sub_cancel] using (Finset.mem_filter.mp hx).1
        · intro x₁ _ x₂ _ heq
          have : x₁ - r = x₂ - r := congr_arg Subtype.val heq
          exact sub_left_inj.mp this
        · intro k hk
          refine ⟨r + k.1, ?_, by ext; simp⟩
          simp only [Finset.mem_filter]
          refine ⟨(Finset.mem_filter.mp hk).2, ?_⟩
          rw [QuotientAddGroup.eq]
          have : -(r + k.1) + r = -k.1 := by abel
          rw [this]
          exact K.neg_mem k.2
      rw [hB_card]
      have hle := finite_two_generator_le_kappa_of_surj a' b' ha' hb' hsurjK B hB_av
      have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
      exact (div_le_iff₀ hKpos).mp hle
  -- Sum over all cosets `c : H ⧸ K`.
  have hsumA : (A.card : ℝ) = ∑ c : H ⧸ K,
      ((A.filter (fun x => (QuotientAddGroup.mk x : H ⧸ K) = c)).card : ℝ) := by
    have hnat : A.card = ∑ c : H ⧸ K,
        (A.filter (fun x => (QuotientAddGroup.mk x : H ⧸ K) = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hcard_mul : (Fintype.card (H ⧸ K) : ℝ) * (Fintype.card K : ℝ) = (Fintype.card H : ℝ) := by
    have h1 : Fintype.card K * Fintype.card (H ⧸ K) = Fintype.card H := by
      have := AddSubgroup.card_mul_index K
      rw [AddSubgroup.index_eq_card] at this
      simpa [Nat.card_eq_fintype_card] using this
    exact_mod_cast (mul_comm _ _).trans h1
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  rw [div_le_iff₀ hHpos]
  calc (A.card : ℝ)
      = ∑ c : H ⧸ K, ((A.filter (fun x => (QuotientAddGroup.mk x : H ⧸ K) = c)).card : ℝ) := hsumA
    _ ≤ ∑ _c : H ⧸ K, kappa ({a', b'} : Finset K) * (Fintype.card K : ℝ) :=
        Finset.sum_le_sum (fun c _ => hcoset_le c)
    _ = kappa ({a', b'} : Finset K) * ((Fintype.card (H ⧸ K) : ℝ) * (Fintype.card K : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = kappa ({a', b'} : Finset K) * (Fintype.card H : ℝ) := by rw [hcard_mul]
    _ ≤ kappa ({a, b} : Finset H) * (Fintype.card H : ℝ) :=
        mul_le_mul_of_nonneg_right hkappa_le hHpos.le

/-- **Proposition 3 (Exact equality for finite two-generator abelian groups):**
    For every finite abelian group `H` and `a, b ∈ H \ {0}`, the maximum density of an
    `{a, b}`-avoiding subset of `H` equals `κ_H({a, b})`. -/
theorem finite_two_generator_eq_kappa
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (a b : H) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ A : Finset H, AvoidsFin ({a, b} : Finset H) A →
      (A.card : ℝ) / (Fintype.card H : ℝ) ≤ kappa ({a, b} : Finset H)) ∧
    (∃ A : Finset H, AvoidsFin ({a, b} : Finset H) A ∧
      (A.card : ℝ) / (Fintype.card H : ℝ) = kappa ({a, b} : Finset H)) := by
  refine ⟨fun A hA => finite_two_generator_le_kappa a b ha hb A hA, ?_⟩
  obtain ⟨χ, hχ⟩ := finite_kappa_attained ({a, b} : Finset H)
  obtain ⟨A, hA, hge⟩ := finite_exists_avoids_ge_charMinDist ({a, b} : Finset H) (by simp) χ
  rw [hχ] at hge
  exact ⟨A, hA, le_antisymm (finite_two_generator_le_kappa a b ha hb A hA) hge⟩

end Prop3

end CompactAbelianHaralambis
