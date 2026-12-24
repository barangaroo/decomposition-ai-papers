import Ed9Packets

/-! Finite content of homogeneous coordinates and of their square roots. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

structure Clean (p : Nat.Primes) (X Y : PadicAlgCl p.val) : Prop where
  left : VBound p.val X 0
  right : VBound p.val Y 0
  cap : ∀ d : ℝ, VBound p.val X d → VBound p.val Y d → d ≤ 2*ram p

variable {p : Nat.Primes} {x b c r a V X Y : PadicAlgCl p.val} {m v : ℝ}

lemma Clean.pad (c : Clean p X Y) {s t : PadicAlgCl p.val} (hs : s^2=X) (ht : t^2=Y)
    (hx : X ≠ 0) (hy : Y ≠ 0) :
    0 ≤ square.padMin s t ∧ square.padMin s t ≤ ram p := by
  have A := vExact_padVal (show s ≠ 0 by rintro rfl; simp_all)
  have B := vExact_padVal (show t ≠ 0 by rintro rfl; simp_all)
  have S := A.pow 2
  have T := B.pow 2
  rw [hs,Nat.cast_ofNat] at S
  rw [ht,Nat.cast_ofNat] at T
  simp only [padMin,n,Nat.cast_ofNat,div_self (show (2:ℝ) ≠ 0 by norm_num),one_mul]
  constructor
  · exact le_min (by linarith [S.bound_iff.mp c.left]) (by linarith [T.bound_iff.mp c.right])
  · have h := c.cap (2*min (padVal s) (padVal t))
      (S.bound.mono (by linarith [min_le_left (padVal s) (padVal t)]))
      (T.bound.mono (by linarith [min_le_right (padVal s) (padVal t)]))
    linarith

lemma sqrt_integral (h : VBound p.val (x^2) 0) : VBound p.val x 0 := by
  by_cases hn : x=0
  · rw [hn]; exact VBound.zero
  have a := vExact_padVal hn
  have d := (a.pow 2).bound_iff.mp h
  rw [Nat.cast_ofNat] at d
  exact a.bound.mono (by linarith)

namespace Data

variable (F : Data p x b c r m v)
include F

lemma rv : VExact p.val r (v/2) := by
  have f := F.cv.val
  rw [←F.sq] at f
  simpa using f.of_pow (by decide)

lemma vr : 0 ≤ v := F.cv.val.bound_iff.mp F.c0.val

lemma rx0 : VBound p.val (r+x) 0 :=
  (F.rv.bound.mono (by linarith [F.vr])).add F.x0.val

lemma rx_exact (hv : 0 < v) : VExact p.val (r+x) 0 := by
  rw [add_comm]
  exact (F.xu hv).val.add_of_lt F.rv.bound (by linarith)

lemma clean5 : Clean p (r+x) (2*r) := by
  have e := (ram_bounds p).1
  have h := (two p).mul F.rv
  refine ⟨F.rx0,h.bound.mono (by linarith [F.vr]),?_⟩
  intro d l u
  rcases F.vr.eq_or_lt with f|f
  · linarith [h.bound_iff.mp u]
  · linarith [(F.rx_exact f).bound_iff.mp l]

lemma clean9 (ha : a^2=r) (hV : V^2=2*(r+x)) :
    Clean p (2*V) (2*a+V) := by
  have e := (ram_bounds p).1
  have av : VExact p.val a (v/2/2) := by
    have h := F.rv
    rw [←ha] at h
    simpa using h.of_pow (by decide)
  have j := (two p).mul av
  have h : VBound p.val V 0 := by
    apply sqrt_integral (p:=p)
    rw [hV]
    exact ((two p).bound.mul F.rx0).mono (by linarith)
  refine ⟨((two p).bound.mul h).mono (by linarith),
    (j.bound.mono (by linarith [F.vr])).add h,?_⟩
  intro d l u
  rcases F.vr.eq_or_lt with f|f
  · have g : VBound p.val V (d-ram p) := by
      apply (two p).cancel_left
      rwa [show ram p + (d-ram p)=d by ring]
    have k := (u.mono (show d-ram p ≤ d by linarith)).sub g
    rw [add_sub_cancel_right] at k
    linarith [j.bound_iff.mp k]
  · have k := (two p).mul (F.rx_exact f)
    rw [←hV] at k
    have q := ((two p).mul (k.of_pow (by decide))).bound_iff.mp l
    rw [Nat.cast_ofNat] at q
    linarith

end Data

end OAI.NumberTheory.Beal.Cyclic.Nine
