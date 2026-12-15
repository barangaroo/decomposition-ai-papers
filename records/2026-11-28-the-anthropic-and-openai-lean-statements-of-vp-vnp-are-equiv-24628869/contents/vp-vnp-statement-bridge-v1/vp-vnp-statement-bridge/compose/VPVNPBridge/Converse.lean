import VPVNPBridge.Separation

/-! # Anthropic's `Separation` implies OpenAI's headline statement

`openai_of_separation`: from `Statement.Separation` (for every field, `VP F ⊂ VNP F`, families with
arbitrary finite variable types), derive OpenAI's `vp_ne_vnp` statement (for every field,
`IsVP ≠ IsVNP` on families whose `m`-th variable type is `Fin m × Bool`).

Padding: a family `p` in VNP but not in VP is moved to the indices `k n = (n + 1) ^ (a + 1) + a`,
with its variables renamed injectively into `Fin (k n) × Bool`; every other index `m` repeats
the copy from index `j m`, the largest `n` with `k n ≤ m`, when its variables fit, and is `0`
otherwise.
-/

open MvPolynomial

namespace VPVNPBridge

universe u

open OAI.Computability.VPVNP.Valiant

/-! ### Polynomial bounds -/

theorem pb_comp {s k : ℕ → ℕ} (hs : Project.PolynomiallyBounded s)
    (hk : Project.PolynomiallyBounded k) (hkn : ∀ n, n ≤ k n) :
    Project.PolynomiallyBounded (fun n => s (k n)) := by
  obtain ⟨A, d, N, hA⟩ := hs
  obtain ⟨B, e, M, hB⟩ := hk
  refine ⟨A * B ^ d, e * d, max N M, fun n hn => ?_⟩
  have h1 : s (k n) ≤ A * k n ^ d := hA _ ((le_max_left _ _).trans (hn.trans (hkn n)))
  have h2 : k n ≤ B * n ^ e := hB _ ((le_max_right _ _).trans hn)
  calc s (k n) ≤ A * k n ^ d := h1
    _ ≤ A * (B * n ^ e) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)
    _ = A * B ^ d * n ^ (e * d) := by rw [mul_pow, ← pow_mul]; ring

theorem pb_comp_le {c j : ℕ → ℕ} (hc : Project.PolynomiallyBounded c) (hj : ∀ n, j n ≤ n) :
    Project.PolynomiallyBounded (fun n => c (j n)) := by
  obtain ⟨a, ha⟩ := (pb_iff c).mp hc
  refine (pb_iff _).mpr ⟨a, fun n => (ha (j n)).trans ?_⟩
  have := Nat.pow_le_pow_left (hj n) a
  omega

theorem pb_add {f g : ℕ → ℕ} (hf : Project.PolynomiallyBounded f)
    (hg : Project.PolynomiallyBounded g) : Project.PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := (pb_iff f).mp hf
  obtain ⟨b, hb⟩ := (pb_iff g).mp hg
  refine (pb_iff _).mpr ⟨a + b + 2, fun n => ?_⟩
  have h1 := ha n
  have h2 := hb n
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have p1 : n ^ a ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    have p2 : n ^ b ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    omega
  · have hn0 : 0 < n := by omega
    have e1 : n ^ a * 2 ≤ n ^ (a + b + 2) :=
      calc n ^ a * 2 ≤ n ^ a * n ^ (b + 2) := by
            refine Nat.mul_le_mul_left _ ((by omega : 2 ≤ n).trans ?_)
            simpa using Nat.pow_le_pow_right hn0 (by omega : 1 ≤ b + 2)
        _ = n ^ (a + b + 2) := by rw [← pow_add]; ring_nf
    have e2 : n ^ b * 2 ≤ n ^ (a + b + 2) :=
      calc n ^ b * 2 ≤ n ^ b * n ^ (a + 2) := by
            refine Nat.mul_le_mul_left _ ((by omega : 2 ≤ n).trans ?_)
            simpa using Nat.pow_le_pow_right hn0 (by omega : 1 ≤ a + 2)
        _ = n ^ (a + b + 2) := by rw [← pow_add]; ring_nf
    omega

theorem pb_id_pow (a : ℕ) : Project.PolynomiallyBounded (fun n => n ^ a + a) :=
  (pb_iff _).mpr ⟨a, fun _ => le_rfl⟩

theorem pb_const_mul (c : ℕ) {f : ℕ → ℕ} (hf : Project.PolynomiallyBounded f) :
    Project.PolynomiallyBounded (fun n => c * f n) := by
  obtain ⟨A, d, N, h⟩ := hf
  exact ⟨c * A, d, N, fun n hn => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h n hn)⟩

theorem pb_id : Project.PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun n _ => by simp⟩

/-- The reindexing map. -/
def kk (a n : ℕ) : ℕ := (n + 1) ^ (a + 1) + a

theorem kk_strictMono (a : ℕ) : StrictMono (kk a) := by
  intro x y h
  have := Nat.pow_lt_pow_left (by omega : x + 1 < y + 1) (by omega : a + 1 ≠ 0)
  unfold kk; omega

theorem le_kk (a n : ℕ) : n ≤ kk a n := by
  have : n + 1 ≤ (n + 1) ^ (a + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : 1 ≤ a + 1)
  unfold kk; omega

theorem bound_le_kk (a n : ℕ) : n ^ a + a ≤ kk a n := by
  have h1 : n ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  have h2 : (n + 1) ^ a ≤ (n + 1) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold kk; omega

theorem pb_kk (a : ℕ) : Project.PolynomiallyBounded (kk a) := by
  refine ⟨2 ^ (a + 1) + a, a + 1, 1, fun n hn => ?_⟩
  have h1 : (n + 1) ^ (a + 1) ≤ (2 * n) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ n ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
  have h3 : (2 * n) ^ (a + 1) = 2 ^ (a + 1) * n ^ (a + 1) := mul_pow _ _ _
  show (n + 1) ^ (a + 1) + a ≤ (2 ^ (a + 1) + a) * n ^ (a + 1)
  nlinarith

/-- The left inverse of `kk a`: the largest `n ≤ m` with `kk a n ≤ m` (or `0`). -/
noncomputable def jj (a m : ℕ) : ℕ := Nat.findGreatest (fun n => kk a n ≤ m) m

theorem jj_le (a m : ℕ) : jj a m ≤ m := Nat.findGreatest_le m

theorem jj_kk (a n : ℕ) : jj a (kk a n) = n := by
  have hP := Nat.findGreatest_spec (P := fun n' => kk a n' ≤ kk a n) (le_kk a n) le_rfl
  exact le_antisymm ((kk_strictMono a).le_iff_le.mp hP) (Nat.le_findGreatest (le_kk a n) le_rfl)

/-! ### The padded family -/

theorem computes_zero {F τ : Type*} [Field F] (s : ℕ) : Project.Computes s (0 : MvPolynomial τ F) :=
  ⟨fun _ => 0, Or.inr (Or.inl ⟨0, map_zero _⟩), fun _ =>
    ⟨C 0, C 0, Or.inr (Or.inl ⟨0, rfl⟩), Or.inr (Or.inl ⟨0, rfl⟩), Or.inl (by simp)⟩⟩

theorem rename_eval_bits {F : Type u} [Field F] {α β W : Type} (e : α → β) (b : W → F)
    (G : MvPolynomial (α ⊕ W) F) :
    rename e (eval₂Hom C (Sum.elim X fun i => C (b i)) G) =
      eval₂Hom C (Sum.elim X fun i => C (b i)) (rename (Sum.map e id) G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    congr 1
    cases v <;> simp

section Pad

variable {F : Type u} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Index `m` can hold the copy from index `jj a m`. -/
def Fits (σ : ℕ → Type) [∀ n, Fintype (σ n)] (a m : ℕ) : Prop :=
  Fintype.card (σ (jj a m)) ≤ Fintype.card (Fin m × Bool)

/-- An injective renaming of the variables at index `jj a m` into `Fin m × Bool`. -/
noncomputable def emb {a m : ℕ} (h : Fits σ a m) : σ (jj a m) ↪ Fin m × Bool :=
  Classical.choice (Function.Embedding.nonempty_of_card_le h)

theorem fits_kk {a : ℕ} (hc : ∀ n, Fintype.card (σ n) ≤ n ^ a + a) (n : ℕ) :
    Fits σ a (kk a n) := by
  unfold Fits
  rw [jj_kk, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have := (hc n).trans (bound_le_kk a n)
  omega

open Classical in
/-- The padded family, with variables `Fin m × Bool` at index `m`. -/
noncomputable def pad (p : Project.Family F σ) (a : ℕ) :
    Project.Family F (fun m => Fin m × Bool) := fun m =>
  if h : Fits σ a m then rename (emb h) (p (jj a m)) else 0

theorem pad_degree_le (p : Project.Family F σ) (a m : ℕ) :
    (pad p a m).totalDegree ≤ (p (jj a m)).totalDegree := by
  unfold pad
  split_ifs with h
  · exact totalDegree_rename_le _ _
  · simp

/-- Not in VP after padding, if not in VP before. -/
theorem not_isVP_pad (p : Project.Family F σ) (a : ℕ)
    (hc : ∀ n, Fintype.card (σ n) ≤ n ^ a + a) (hP : Project.PFamily p)
    (hnp : ¬ Project.IsVP p) : ¬ Project.IsVP (pad p a) := by
  rintro ⟨_, s, hs, hcomp⟩
  apply hnp
  refine ⟨hP, fun n => s (kk a n), pb_comp hs (pb_kk a) (le_kk a), fun n => ?_⟩
  have hf := fits_kk hc n
  have key : ∀ m (h : Fits σ a m), Project.Computes (s m) (p (jj a m)) := by
    intro m h
    have hm := hcomp m
    have hpad : pad p a m = rename (emb h) (p (jj a m)) := by unfold pad; rw [dif_pos h]
    rw [hpad] at hm
    have := computes_O_subst (killCompl (emb h).injective).toRingHom
      (fun c => by simp) (fun j => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killCompl, aeval_X]
        split_ifs
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨0, map_zero _⟩) hm
    simpa [killCompl_rename_app] using this
  have := key (kk a n) hf
  rwa [jj_kk] at this

/-- In VNP after padding, if in VNP before. -/
theorem isVNP_pad (p : Project.Family F σ) (a : ℕ) (hp : Project.IsVNP p) :
    Project.IsVNP (pad p a) := by
  classical
  obtain ⟨⟨hcard, hdeg⟩, W, instW, g, hW, ⟨⟨hgcard, hgdeg⟩, sg, hsg, hgcomp⟩, hsum⟩ := hp
  refine ⟨⟨?_, ?_⟩, fun m => W (jj a m), fun m => instW (jj a m),
    fun m => if h : Fits σ a m then rename (Sum.map (emb h) id) (g (jj a m)) else 0,
    pb_comp_le hW (jj_le a), ⟨⟨?_, ?_⟩, fun m => sg (jj a m), pb_comp_le hsg (jj_le a),
      fun m => ?_⟩, fun m => ?_⟩
  · refine pb_mono (pb_const_mul 2 pb_id) fun m => ?_
    simp [Fintype.card_prod, mul_comm]
  · exact pb_mono (pb_comp_le hdeg (jj_le a)) (pad_degree_le p a)
  · refine pb_mono (pb_add (pb_const_mul 2 pb_id) (pb_comp_le hgcard (jj_le a))) fun m => ?_
    simp [Fintype.card_sum, Fintype.card_prod, mul_comm]
  · refine pb_mono (pb_comp_le hgdeg (jj_le a)) fun m => ?_
    show (dite _ _ _ : MvPolynomial _ F).totalDegree ≤ _
    split_ifs with h
    · exact totalDegree_rename_le _ _
    · simp
  · show Project.Computes _ (dite _ _ _)
    split_ifs with h
    · exact computes_O_subst (rename (Sum.map (emb h) id)).toRingHom (fun c => by simp)
        (fun j => Or.inl ⟨Sum.map (emb h) id j, by simp⟩) (hgcomp (jj a m))
    · exact computes_zero _
  · show pad p a m = _
    unfold pad
    split_ifs with h
    · rw [hsum (jj a m), map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := rename_eval_bits (F := F) (⇑(emb h)) (fun i => if y i then (1 : F) else 0)
        (g (jj a m))
      rw [this]
      congr 1
      simp only [dif_pos h]
    · simp [h]

end Pad

/-! ### The headline statements -/

/-- Anthropic's `Separation` implies OpenAI's headline statement. -/
theorem openai_of_separation (h : Statement.Separation.{u}) :
    ∀ (F : Type u) [Field F],
      (Project.IsVP : Project.Family F (fun n => Fin n × Bool) → Prop) ≠ Project.IsVNP := by
  intro F _ heq
  obtain ⟨f, hfVNP, hfVP⟩ := Set.exists_of_ssubset (h F)
  cases f with
  | mk vars poly =>
    have hp : Project.IsVNP poly := (isVNP_iff vars poly).mpr hfVNP
    have hnp : ¬ Project.IsVP poly := fun hv => hfVP ((isVP_iff vars poly).mp hv)
    obtain ⟨a, ha⟩ := (pb_iff _).mp hp.1.1
    have hq := isVNP_pad poly a hp
    rw [← heq] at hq
    exact not_isVP_pad poly a ha hp.1 hnp hq

/-- The two headline statements are equivalent. -/
theorem separation_iff_openai :
    Statement.Separation.{u} ↔
      ∀ (F : Type u) [Field F],
        (Project.IsVP : Project.Family F (fun n => Fin n × Bool) → Prop) ≠ Project.IsVNP :=
  ⟨openai_of_separation, separation_of_openai⟩

end VPVNPBridge
