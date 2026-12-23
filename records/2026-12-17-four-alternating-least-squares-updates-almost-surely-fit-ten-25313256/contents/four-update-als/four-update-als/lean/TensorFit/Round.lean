import TensorFit.Frames

/-!
# A full iteration in latent coordinates

The constant c weights the matching preparation and reset, b weights each
ordinary group in a marked update, and a weights the additional support.
The parameters may vary more generally provided the indicated inverses exist.
-/

noncomputable section
namespace TensorFit
open Matrix

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The weighted columns of the extra support on the h slice. -/
def extra (H D A : Matrix I I K) (e : I) (c a : K) (v : I → K) : Matrix I I K :=
  a • swapped H (frame Dᵀ c A) e v

/-- The vector retained at this support, whose third factor has h coordinate t. -/
def keep (H D A : Matrix I I K) (e : I) (t c a : K) (v : I → K) : I → K :=
  t⁻¹ • (extra H D A e c a v).col e

/-- The frame after averaging, excluding the extra support at the replaced position. -/
def mix (H D A : Matrix I I K) (e : I) (c b a : K) (v : I → K) : Matrix I I K :=
  frame D b (frame Dᵀ c A) + omitColumn (extra H D A e c a v) e

/-- The local nonvanishing conditions in one marked solve. -/
structure Ready (H D A : Matrix I I K) (e : I) (t c a : K) (v : I → K) : Prop where
  prior : IsUnit A.det
  prepared : IsUnit (frame Dᵀ c A).det
  selected : IsUnit ((frame Dᵀ c A).updateCol e v).det
  nonzero : keep H D A e t c a v ≠ 0

lemma Ready.col {H D A : Matrix I I K} {e : I} {t c a : K} {v : I → K}
    (h : Ready H D A e t c a v) {b s : K} (hs : b = s * c) :
    (mix H D A e c b a v).col e = s • A.col e := by
  unfold mix
  rw [restore_frame h.prior h.prepared hs]
  ext i
  simp [Matrix.col, omitColumn]

lemma Ready.extract {G H A : Matrix I I K} {e : I} {t c a : K} {v : I → K}
    (h : Ready H (H - t • G) A e t c a v) (hc : c ≠ 0) :
    Extract G H (A.col e) t (keep H (H - t • G) A e t c a v) := by
  have fit : A * (frame (H - t • G)ᵀ c A)ᵀ = c • (H - t • G) := by
    simpa only [transpose_mul, transpose_transpose, transpose_smul] using
      congrArg Matrix.transpose (frame_fit (H - t • G)ᵀ c h.prior)
  refine extract_from_frames (b := c⁻¹) (c := t⁻¹ * a) ?_ h.selected ?_ h.nonzero
  · rw [fit, inv_smul_smul₀ hc]
  · rw [← smul_smul]
    rfl

/-- Pair of current slices, left P frame and right Q frame. -/
structure State (I K : Type*) where
  G : Matrix I I K
  H : Matrix I I K
  P : Matrix I I K
  Q : Matrix I I K

namespace State

variable (S : State I K) (e : I) (t c b a : K) (v : I → K)

def D := S.H - t • S.G

def left := keep S.H (S.D t) S.P e t c a v

def right := keep S.Hᵀ (S.D t)ᵀ S.Q e t b a (S.left e t c a v)

def tmpP := mix S.H (S.D t) S.P e c b a v

def tmpQ := mix S.Hᵀ (S.D t)ᵀ S.Q e b b a (S.left e t c a v)

/-- Two alternating solves with the same parameter, at the end and start of a round. -/
def reset (D A : Matrix I I K) (b c : K) := frame D c (frame Dᵀ b A)

/-- From just before the right preparation to the corresponding point of the next round.
The Q restoration includes the next preparation on Q, whose parameter is the old t. -/
def advance : State I K where
  G := dropTerm S.G 1 (S.left e t c a v) (S.right e t c b a v)
  H := dropTerm S.H t (S.left e t c a v) (S.right e t c b a v)
  P := reset (S.D t) (S.tmpP e t c b a v) b c
  Q := reset (S.D t)ᵀ (S.tmpQ e t c b a v) c c

/-- All tests needed on the two h groups in this round. -/
structure Valid : Prop where
  hL : Ready S.H (S.D t) S.P e t c a v
  hR : Ready S.Hᵀ (S.D t)ᵀ S.Q e t b a (S.left e t c a v)
  p₀ : IsUnit (S.tmpP e t c b a v).det
  p₁ : IsUnit (frame (S.D t)ᵀ b (S.tmpP e t c b a v)).det
  q₀ : IsUnit (S.tmpQ e t c b a v).det
  q₁ : IsUnit (frame ((S.D t)ᵀ)ᵀ c (S.tmpQ e t c b a v)).det

variable {S e t c b a v}

lemma Valid.seeds (h : S.Valid e t c b a v) (hc : c ≠ 0) (hb : b ≠ 0) :
    (S.advance e t c b a v).P.col e = S.P.col e ∧
      (S.advance e t c b a v).Q.col e = S.Q.col e := by
  have hp := h.hL.col (b := b) (s := b / c) (div_mul_cancel₀ _ hc).symm
  have hq := h.hR.col (b := b) (s := 1) (one_mul _).symm
  change (S.tmpP e t c b a v).col e = _ at hp
  change (S.tmpQ e t c b a v).col e = _ at hq
  have colsmul (r : K) (U : Matrix I I K) : (r • U).col e = r • U.col e := rfl
  simp only [advance, reset]
  rw [restore_frame h.p₀ h.p₁ (div_mul_cancel₀ c hb).symm,
    restore_frame h.q₀ h.q₁ (one_mul c).symm, colsmul, hp, one_smul, hq, one_smul, smul_smul]
  have hcancel : c / b * (b / c) = 1 := by field_simp
  simp [hcancel]

lemma Valid.extracts (h : S.Valid e t c b a v) (hc : c ≠ 0) (hb : b ≠ 0) :
    Extract S.G S.H (S.P.col e) t (S.left e t c a v) ∧
      Extract S.Gᵀ S.Hᵀ (S.Q.col e) t (S.right e t c b a v) := by
  refine ⟨h.hL.extract hc, ?_⟩
  have r := h.hR
  unfold right
  rw [D, transpose_sub, transpose_smul] at r ⊢
  exact r.extract hb

end State
end TensorFit
