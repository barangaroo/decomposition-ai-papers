import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The abelian directed inequality behind the merger bound

A direct proof in the lattice of coordinate images of the balanced inequality of
Z. Diao, Hexagon 2612.01834v1, §4.2, Lemma 4.3, based on the subgroup inequality
of S. Khazaei. We work with sums of finite abelian subgroups and truncate just
one of them by intersection. The Pauli-to-subgroup identification is on paper.
-/

namespace MergerCover.GroupScore

variable {G : Type*} [AddCommGroup G]
local notation "Sub" => AddSubgroup G
noncomputable section

variable [Finite G]

def bits (A : Sub) : ℝ := Real.log (Nat.card A) / Real.log 2
def cost (A B : Sub) : ℝ := bits A - bits (A ⊓ B)

omit [Finite G] in
theorem card_identity (A B : Sub) :
    Nat.card (A ⊓ B : Sub) * Nat.card (A ⊔ B : Sub) = Nat.card A * Nat.card B := by
  have low := AddSubgroup.relIndex_inf_mul_relIndex (⊥ : Sub) B A
  rw [bot_inf_eq, AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left,
    inf_comm] at low
  have high := AddSubgroup.relIndex_mul_relIndex (⊥ : Sub) B (A ⊔ B) bot_le le_sup_right
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left,
    AddSubgroup.relIndex_sup_right] at high
  calc
    _ = Nat.card (A ⊓ B : Sub) * (Nat.card B * B.relIndex A) := by rw [high]
    _ = (Nat.card (A ⊓ B : Sub) * B.relIndex A) * Nat.card B := by
      rw [mul_assoc, mul_comm (B.relIndex A) _]
    _ = _ := by rw [low]

theorem pos_card (A : Sub) : (0 : ℝ) < Nat.card A :=
  Nat.cast_pos.mpr Nat.card_pos

theorem valuation (A B : Sub) :
    bits (A ⊓ B) + bits (A ⊔ B) = bits A + bits B := by
  unfold bits
  rw [← add_div, ← add_div, ← Real.log_mul (pos_card _).ne' (pos_card _).ne',
    ← Real.log_mul (pos_card _).ne' (pos_card _).ne', ← Nat.cast_mul, ← Nat.cast_mul,
    card_identity]

theorem mono {A B : Sub} (h : A ≤ B) : bits A ≤ bits B := by
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (pos_card A) (Nat.cast_le.mpr (AddSubgroup.card_le_of_le h)))
    (Real.log_nonneg (by norm_num))

theorem cost_sup (A B : Sub) : cost A B = bits (A ⊔ B) - bits B := by
  unfold cost
  linarith only [valuation A B]

theorem left_mono (C : Sub) {A B : Sub} (h : A ≤ B) : cost A C ≤ cost B C := by
  rw [cost_sup, cost_sup]
  exact sub_le_sub (mono (sup_le_sup_right h C)) le_rfl

theorem right_anti (C : Sub) {A B : Sub} (h : A ≤ B) : cost C B ≤ cost C A :=
  sub_le_sub_left (mono (inf_le_inf_left C h)) _

theorem triangle (A B C : Sub) : cost A C ≤ cost A B + cost B C := by
  have h := right_anti A (le_sup_left : B ≤ B ⊔ C)
  have l := mono (sup_le_sup_left (le_sup_right : C ≤ B ⊔ C) A)
  rw [cost_sup A (B ⊔ C)] at h
  rw [cost_sup A C, cost_sup B C]
  linarith only [h, l]

theorem meet (A B C : Sub) : cost (A ⊓ C) (B ⊓ C) ≤ cost A B := by
  have m := left_mono B (inf_le_left : A ⊓ C ≤ A)
  have e : (A ⊓ C) ⊓ (B ⊓ C) = (A ⊓ C) ⊓ B := by
    rw [← inf_assoc]
    exact inf_eq_left.mpr (inf_le_left.trans inf_le_right)
  unfold cost at m ⊢
  rwa [e]

theorem join (A B C : Sub) : cost (A ⊔ C) (B ⊔ C) ≤ cost A B := by
  have m := right_anti A (le_sup_left : B ≤ B ⊔ C)
  rw [cost_sup A (B ⊔ C)] at m
  rw [cost_sup (A ⊔ C), sup_assoc, sup_eq_right.mpr (le_sup_right : C ≤ B ⊔ C)]
  exact m

theorem meet_two (A B C D : Sub) :
    cost (A ⊓ B) (C ⊓ D) ≤ cost A C + cost B D := by
  apply (triangle (A ⊓ B) (C ⊓ B) (C ⊓ D)).trans
  exact add_le_add (meet A C B) (by rw [inf_comm C B, inf_comm C D]; exact meet B D C)

theorem join_two (A B C D : Sub) :
    cost (A ⊔ B) (C ⊔ D) ≤ cost A C + cost B D := by
  apply (triangle (A ⊔ B) (C ⊔ B) (C ⊔ D)).trans
  exact add_le_add (join A C B) (by rw [sup_comm C B, sup_comm C D]; exact join B D C)


theorem subadd (A B C : Sub) : cost A (B ⊓ C) ≤ cost A B + cost A C := by
  simpa only [inf_idem] using meet_two A A B C

/-- Mutual information expressed by log orders of sums of subgroups. -/
def cmi (V P Q : Sub) : ℝ :=
  bits (P ⊔ V) + bits (Q ⊔ V) - bits V - bits (P ⊔ Q ⊔ V)

theorem row (V P Q : Sub) : cost (P ⊓ Q) V ≤ cmi V P Q := by
  have contained : (P ⊓ Q) ⊔ V ≤ (P ⊔ V) ⊓ (Q ⊔ V) :=
    le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
  have val := valuation (P ⊔ V) (Q ⊔ V)
  have eq : (P ⊔ V) ⊔ (Q ⊔ V) = P ⊔ Q ⊔ V := by
    rw [sup_sup_sup_comm, sup_idem]
  rw [eq] at val
  rw [cost_sup]
  unfold cmi
  linarith only [val, mono contained]

theorem replace_node (V P Q P' Q' : Sub) :
    cost (P' ⊓ Q') V ≤ cost P' P + cost Q' Q + cmi V P Q :=
  (triangle (P' ⊓ Q') (P ⊓ Q) V).trans (add_le_add (meet_two P' Q' P Q) (row V P Q))

omit [Finite G] in
/-- With C below B, clipping A at B removes exactly the marginal of A over B. -/
theorem clip (A B C : Sub) (h : C ≤ B) :
    cost (A ⊓ B) C = cost A C - cost A B := by
  have eq : A ⊓ B ⊓ C = A ⊓ C := by rw [inf_assoc, inf_eq_right.mpr h]
  unfold cost
  rw [eq]
  abel

omit [Finite G] in
theorem same (A B X Y : Sub) (hx : X ≤ B) (hy : Y ≤ B) :
    cost X (Y ⊔ (A ⊓ B)) = cost X (Y ⊔ A) := by
  have e : X ⊓ (Y ⊔ (A ⊓ B)) = X ⊓ (Y ⊔ A) := by
    apply le_antisymm
    · exact inf_le_inf_left X (sup_le_sup_left inf_le_left Y)
    · intro v hv
      obtain ⟨x, hx', y, hy', rfl⟩ := AddSubgroup.mem_sup.mp hv.2
      refine AddSubgroup.mem_inf.mpr ⟨hv.1, AddSubgroup.mem_sup.mpr ⟨x, hx', y, ?_, rfl⟩⟩
      exact AddSubgroup.mem_inf.mpr ⟨hy', by
        simpa only [add_sub_cancel_left] using B.sub_mem (hx hv.1) (hy hx')⟩
  unfold cost
  rw [e]

def pair (X Y Z W : Sub) : Sub := (X ⊔ W) ⊓ (Y ⊔ Z)

omit [Finite G] in
theorem cross {X Y Z W : Sub} {x y z w : G} (hx : x ∈ X) (hy : y ∈ Y)
    (hz : z ∈ Z) (hw : w ∈ W) (e : x + z = y + w) :
    x - w ∈ pair X Y Z W := by
  refine AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩
  · exact AddSubgroup.mem_sup.mpr ⟨x, hx, -w, W.neg_mem hw, (sub_eq_add_neg _ _).symm⟩
  · refine AddSubgroup.mem_sup.mpr ⟨y, hy, -z, Z.neg_mem hz, ?_⟩
    calc
      _ = (y + w) - z - w := by abel
      _ = _ := by rw [← e]; abel

omit [Finite G] in
/-- The dual form of the subgroup containment. A single common vector provides
all six pair witnesses at once. Finiteness is unnecessary here. -/
theorem containment (X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Sub) :
    X₁ ⊓ (Y₁ ⊔ ((X₂ ⊔ Y₂) ⊓ (X₃ ⊔ Y₃) ⊓ (X₄ ⊔ Y₄))) ≤
      ((((pair X₁ X₂ Y₁ Y₂ ⊔ pair X₃ X₄ Y₃ Y₄) ⊓
        (pair X₁ X₃ Y₁ Y₃ ⊔ pair X₂ X₄ Y₂ Y₄)) ⊔ pair X₂ X₃ Y₂ Y₃) ⊓
        (X₄ ⊔ Y₁)) ⊔ Y₄ := by
  intro u₁ h
  obtain ⟨y, hy, t, ht, eq⟩ := AddSubgroup.mem_sup.mp h.2
  have h₁ := h.1
  have h₁' := Y₁.neg_mem hy
  have e₁ : u₁ + -y = t := by rw [← eq]; abel
  obtain ⟨u₂, h₂, v₂, h₂', e₂⟩ := AddSubgroup.mem_sup.mp ht.1.1
  obtain ⟨u₃, h₃, v₃, h₃', e₃⟩ := AddSubgroup.mem_sup.mp ht.1.2
  obtain ⟨u₄, h₄, v₄, h₄', e₄⟩ := AddSubgroup.mem_sup.mp ht.2
  have p₁₂ := cross h₁ h₂ h₁' h₂' (e₁.trans e₂.symm)
  have p₃₄ := cross h₃ h₄ h₃' h₄' (e₃.trans e₄.symm)
  have p₁₃ := cross h₁ h₃ h₁' h₃' (e₁.trans e₃.symm)
  have p₂₄ := cross h₂ h₄ h₂' h₄' (e₂.trans e₄.symm)
  have p₂₃ := cross h₂ h₃ h₂' h₃' (e₂.trans e₃.symm)
  have p₁₄ := cross h₁ h₄ h₁' h₄' (e₁.trans e₄.symm)
  refine AddSubgroup.mem_sup.mpr ⟨u₁ - v₄, ?_, v₄, h₄', sub_add_cancel _ _⟩
  refine AddSubgroup.mem_inf.mpr ⟨?_, (AddSubgroup.mem_inf.mp p₁₄).2⟩
  refine AddSubgroup.mem_sup.mpr ⟨(u₁ - v₄) + (u₂ - v₃), ?_,
    -(u₂ - v₃), AddSubgroup.neg_mem _ p₂₃, by abel⟩
  refine AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩
  · refine AddSubgroup.mem_sup.mpr ⟨_, p₁₂, _, p₃₄, ?_⟩
    calc
      _ = u₁ + (u₃ + v₃) - v₂ - v₃ - v₄ := by abel
      _ = _ := by rw [e₃, ← e₂]; abel
  · exact AddSubgroup.mem_sup.mpr ⟨_, p₁₃, _, p₂₄, by abel⟩

theorem endpoint (D D₀ X Y Z J A : Sub)
    (inc : X ⊓ (Y ⊔ J) ≤ D₀ ⊔ Z) :
    cost X (D ⊔ Z) ≤ cost D₀ D + cost A J + cost X (Y ⊔ A) := by
  have one : cost X (D₀ ⊔ Z) ≤ cost X (Y ⊔ J) :=
    sub_le_sub_left (mono (le_inf inf_le_left inc)) _
  have two : cost (Y ⊔ A) (Y ⊔ J) ≤ cost A J := by
    rw [sup_comm Y, sup_comm Y]
    exact join A J Y
  linarith only [one, two, triangle X (D₀ ⊔ Z) (D ⊔ Z), join D₀ D Z,
    triangle X (Y ⊔ A) (Y ⊔ J)]

/-- Diao's score for subgroup sums, before the balancing correction. -/
theorem unbalanced
    (X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ A Q₁₂ Q₃₄ Q₁₃ Q₂₄ Q₂₃ C D : Sub) :
    cost X₁ (D ⊔ Y₄) ≤
      cmi Q₁₂ (X₁ ⊔ Y₂) (X₂ ⊔ Y₁) + cmi Q₃₄ (X₃ ⊔ Y₄) (X₄ ⊔ Y₃) +
      cmi Q₁₃ (X₁ ⊔ Y₃) (X₃ ⊔ Y₁) + cmi Q₂₄ (X₂ ⊔ Y₄) (X₄ ⊔ Y₂) +
      cmi Q₂₃ (X₂ ⊔ Y₃) (X₃ ⊔ Y₂) +
      cmi C (Q₁₂ ⊔ Q₃₄) (Q₁₃ ⊔ Q₂₄) + cmi D (C ⊔ Q₂₃) (X₄ ⊔ Y₁) +
      cost A (X₂ ⊔ Y₂) + cost A (X₃ ⊔ Y₃) + cost A (X₄ ⊔ Y₄) + cost X₁ (Y₁ ⊔ A) := by
  let a := pair X₁ X₂ Y₁ Y₂
  let b := pair X₃ X₄ Y₃ Y₄
  let c := pair X₁ X₃ Y₁ Y₃
  let d := pair X₂ X₄ Y₂ Y₄
  let e := pair X₂ X₃ Y₂ Y₃
  let f := (a ⊔ b) ⊓ (c ⊔ d)
  let g := (f ⊔ e) ⊓ (X₄ ⊔ Y₁)
  let J := (X₂ ⊔ Y₂) ⊓ (X₃ ⊔ Y₃) ⊓ (X₄ ⊔ Y₄)
  have ha : cost a Q₁₂ ≤ _ := row Q₁₂ (X₁ ⊔ Y₂) (X₂ ⊔ Y₁)
  have hb : cost b Q₃₄ ≤ _ := row Q₃₄ (X₃ ⊔ Y₄) (X₄ ⊔ Y₃)
  have hc : cost c Q₁₃ ≤ _ := row Q₁₃ (X₁ ⊔ Y₃) (X₃ ⊔ Y₁)
  have hd : cost d Q₂₄ ≤ _ := row Q₂₄ (X₂ ⊔ Y₄) (X₄ ⊔ Y₂)
  have he : cost e Q₂₃ ≤ _ := row Q₂₃ (X₂ ⊔ Y₃) (X₃ ⊔ Y₂)
  have hf : cost f C ≤ _ :=
    (replace_node C (Q₁₂ ⊔ Q₃₄) (Q₁₃ ⊔ Q₂₄) (a ⊔ b) (c ⊔ d)).trans
      (add_le_add (add_le_add
        ((join_two a b _ _).trans (add_le_add ha hb))
        ((join_two c d _ _).trans (add_le_add hc hd))) le_rfl)
  have hg : cost g D ≤ _ :=
    (triangle g ((C ⊔ Q₂₃) ⊓ (X₄ ⊔ Y₁)) D).trans
      (add_le_add ((meet _ _ _).trans
        ((join_two f e C Q₂₃).trans (add_le_add hf he))) (row D _ _))
  have hJ : cost A J ≤ _ := (subadd A ((X₂ ⊔ Y₂) ⊓ (X₃ ⊔ Y₃)) (X₄ ⊔ Y₄)).trans
    (add_le_add (subadd A _ _) le_rfl)
  have fin := endpoint D g X₁ Y₁ Y₄ J A (containment X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄)
  linarith only [fin, hg, hJ]

/-- The complete balanced score is nonnegative on logarithmic subgroup sums.
B can be any subgroup containing all eight primary subgroups. -/
theorem balanced
    (X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ A Q₁₂ Q₃₄ Q₁₃ Q₂₄ Q₂₃ C D B : Sub)
    (h₁ : X₁ ⊔ Y₁ ≤ B) (h₂ : X₂ ⊔ Y₂ ≤ B) (h₃ : X₃ ⊔ Y₃ ≤ B) (h₄ : X₄ ⊔ Y₄ ≤ B) :
    cost X₁ (D ⊔ Y₄) + 3 * cost A B ≤
      cmi Q₁₂ (X₁ ⊔ Y₂) (X₂ ⊔ Y₁) + cmi Q₃₄ (X₃ ⊔ Y₄) (X₄ ⊔ Y₃) +
      cmi Q₁₃ (X₁ ⊔ Y₃) (X₃ ⊔ Y₁) + cmi Q₂₄ (X₂ ⊔ Y₄) (X₄ ⊔ Y₂) +
      cmi Q₂₃ (X₂ ⊔ Y₃) (X₃ ⊔ Y₂) +
      cmi C (Q₁₂ ⊔ Q₃₄) (Q₁₃ ⊔ Q₂₄) + cmi D (C ⊔ Q₂₃) (X₄ ⊔ Y₁) +
      cost A (X₂ ⊔ Y₂) + cost A (X₃ ⊔ Y₃) + cost A (X₄ ⊔ Y₄) + cost X₁ (Y₁ ⊔ A) := by
  have h := unbalanced X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ (A ⊓ B) Q₁₂ Q₃₄ Q₁₃ Q₂₄ Q₂₃ C D
  rw [clip A B _ h₂, clip A B _ h₃, clip A B _ h₄,
    same A B X₁ Y₁ (le_sup_left.trans h₁) (le_sup_right.trans h₁)] at h
  linarith only [h]

end
end MergerCover.GroupScore

#print axioms MergerCover.GroupScore.balanced
