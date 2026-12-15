import VPVNPBridge.Gates

/-! # The two definitions of VP agree

`isVP_iff`: for every field `F` and every indexed family `p`, OpenAI's `Project.IsVP p` holds iff
the same family, bundled as an Anthropic `Statement.Family`, lies in `Statement.VP F`.
-/

open MvPolynomial

namespace VPVNPBridge

universe u

open OAI.Computability.VPVNP.Valiant

variable {F : Type u} [Field F] {σ : Type}

theorem computes_A_mono {f : MvPolynomial σ F} {s t : ℕ} (h : Statement.Computes f s)
    (hst : s ≤ t) : Statement.Computes f t := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  refine ⟨fun m => if m < s then l m else C 0, fun m hm => ?_, k, lt_of_lt_of_le hk hst,
    by simp [hk]⟩
  by_cases hms : m < s
  · rcases hl m hms with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, by simp [hms, h]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [hms, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simp [hms, hi.trans hms, hj.trans hms, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simp [hms, hi.trans hms, hj.trans hms, h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hms]⟩)

theorem le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := pow_pos (show 0 < 2 by norm_num) k
    rw [pow_succ]
    omega

/-- OpenAI's "eventually at most `A * n ^ d`" is Anthropic's "always at most `n ^ a + a`". -/
theorem pb_iff (f : ℕ → ℕ) :
    Project.PolynomiallyBounded f ↔ ∃ a : ℕ, ∀ n, f n ≤ n ^ a + a := by
  constructor
  · rintro ⟨A, d, N, h⟩
    refine ⟨(Finset.range N).sup f + A + d, fun n => ?_⟩
    by_cases hn : n < N
    · have h0 : f n ≤ (Finset.range N).sup f :=
        Finset.le_sup (f := f) (Finset.mem_range.mpr hn)
      omega
    · have h1 := h n (Nat.le_of_not_lt hn)
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · have hpow : n ^ d ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
        have h3 : A * n ^ d ≤ A * 1 := Nat.mul_le_mul_left A hpow
        omega
      · have hA : A ≤ n ^ ((Finset.range N).sup f + A) :=
          calc A ≤ 2 ^ A := le_two_pow A
            _ ≤ n ^ A := Nat.pow_le_pow_left h2 A
            _ ≤ n ^ ((Finset.range N).sup f + A) :=
              Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : A * n ^ d ≤ n ^ ((Finset.range N).sup f + A) * n ^ d :=
          Nat.mul_le_mul_right (n ^ d) hA
        rw [← pow_add] at h3
        omega
  · rintro ⟨a, h⟩
    refine ⟨a + 1, a, 1, fun n hn => (h n).trans ?_⟩
    have h1 : 1 ≤ n ^ a := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem pb_affine {s : ℕ → ℕ} (h : Project.PolynomiallyBounded s) :
    Project.PolynomiallyBounded (fun n => 5 * s n + 1) := by
  obtain ⟨A, d, N, h⟩ := h
  refine ⟨5 * A + 1, d, max N 1, fun n hn => ?_⟩
  have h1 := h n (le_trans (le_max_left _ _) hn)
  have h2 : 1 ≤ n ^ d :=
    Nat.one_le_pow _ _ (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  show 5 * s n + 1 ≤ (5 * A + 1) * n ^ d
  nlinarith

theorem bound_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) : n ^ a + a ≤ n ^ b + b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; exact le_rfl
      · have h1 : (0 : ℕ) ^ 0 = 1 := pow_zero 0
        have h2 : (0 : ℕ) ^ b = 0 := zero_pow hb
        omega
    · have h1 : (0 : ℕ) ^ a = 0 := zero_pow ha
      have h2 : (0 : ℕ) ^ b = 0 := zero_pow (by omega)
      omega
  · have := Nat.pow_le_pow_right hn hab
    omega

/-- An indexed family in OpenAI's sense, bundled as a family in Anthropic's sense. -/
abbrev bundle (σ : ℕ → Type) [∀ n, Fintype (σ n)] (p : Project.Family F σ) : Statement.Family F :=
  { vars := σ, poly := p }

/-- The two definitions of VP agree on every family, over every field. -/
theorem isVP_iff (σ : ℕ → Type) [∀ n, Fintype (σ n)] (p : Project.Family F σ) :
    Project.IsVP p ↔ bundle σ p ∈ Statement.VP F := by
  constructor
  · rintro ⟨⟨hc, hd⟩, s, hs, hcomp⟩
    obtain ⟨a1, h1⟩ := (pb_iff _).mp hc
    obtain ⟨a2, h2⟩ := (pb_iff _).mp hd
    obtain ⟨a3, h3⟩ := (pb_iff _).mp (pb_affine hs)
    refine ⟨a1 + a2 + a3, fun n => ⟨?_, ?_, ?_⟩⟩
    · exact (h1 n).trans (bound_mono n (by omega))
    · exact (h2 n).trans (bound_mono n (by omega))
    · exact computes_A_mono (computes_O_to_A _ _ (hcomp n))
        ((h3 n).trans (bound_mono n (by omega)))
  · rintro ⟨a, h⟩
    exact ⟨⟨(pb_iff _).mpr ⟨a, fun n => (h n).1⟩, (pb_iff _).mpr ⟨a, fun n => (h n).2.1⟩⟩,
      fun n => n ^ a + a, (pb_iff _).mpr ⟨a, fun n => le_rfl⟩,
      fun n => computes_A_to_O _ _ (h n).2.2⟩

end VPVNPBridge

