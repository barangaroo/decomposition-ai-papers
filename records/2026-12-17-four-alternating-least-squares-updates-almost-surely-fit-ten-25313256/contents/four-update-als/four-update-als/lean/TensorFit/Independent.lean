import TensorFit.Interpolation

/-!
# Independence at exactly twice the number of poles minus one

For a chosen mark, split all other marks into two equal sets. The nodal
polynomials of the two sets are realized by linear functionals on the
first and second vectors. Their product isolates the chosen mark.
-/

noncomputable section
namespace TensorFit
open Finset Polynomial

variable {I J K : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {d a b : I → K} {t : J → K} {x y : J → I → K}

omit [Fintype J] [DecidableEq J] in
lemma eval_as_functional
    (hd : Function.Injective d) (hsep : ∀ j i, t j ≠ d i)
    (ha : ∀ i, a i ≠ 0) (hx : ∀ j, Direction d a (t j) (x j))
    (f : K[X]) (hf : f.degree < ↑(#(univ : Finset I))) :
    ∃ u : I → K, ∀ j, ∃ c : K, c ≠ 0 ∧ ∑ i, u i * x j i = c * f.eval (t j) := by
  refine ⟨fun i ↦ f.eval (d i) / rowWeight d a i, fun j ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := (hx j).factor hd (hsep j)
  refine ⟨c, hc, ?_⟩
  have hf' := congrArg (eval (t j)) (Lagrange.eq_interpolate hd.injOn hf)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hf'
  rw [hf', mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hn := rowWeight_ne hd ha i
  rw [he, cardEval]
  field_simp

omit [DecidableEq I] [DecidableEq J] in
lemma annihilate {z : J → K} (hz : ∀ i k, ∑ j, z j * (x j i * y j k) = 0)
    (u v : I → K) : ∑ j, z j * ((∑ i, u i * x j i) * ∑ k, v k * y j k) = 0 := by
  have h (i : I) : ∑ j, z j * (x j i * ∑ k, v k * y j k) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k _ ↦ ?_
    calc
      _ = v k * ∑ j, z j * (x j i * y j k) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hz, mul_zero]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ ↦ ?_
  calc
    _ = u i * ∑ j, z j * (x j i * ∑ k, v k * y j k) := by
      simp only [mul_sum]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
      ring
    _ = 0 := by rw [h, mul_zero]

omit [DecidableEq I] in
lemma split_marks (hsize : Fintype.card J = 2 * (Fintype.card I - 1) + 1)
    (hpos : 0 < Fintype.card I) (j : J) :
    ∃ s u : Finset J, #s < Fintype.card I ∧ #u < Fintype.card I ∧ j ∉ s ∧ j ∉ u ∧
      ∀ k, k ≠ j → k ∈ s ∨ k ∈ u := by
  let a := (univ : Finset J).erase j
  have ha : #a = 2 * (Fintype.card I - 1) := by
    rw [show a = univ.erase j from rfl, card_erase_of_mem (mem_univ _), card_univ, hsize]
    omega
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (show Fintype.card I - 1 ≤ #a by omega)
  have hj : j ∉ a := notMem_erase _ _
  refine ⟨s, a \ s, by omega, ?_, fun h ↦ hj (hs h), fun h ↦ hj (sdiff_subset h), ?_⟩
  · rw [card_sdiff_of_subset hs]
    omega
  intro k hk
  by_cases h : k ∈ s
  · exact Or.inl h
  exact Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hk, mem_univ _⟩, h⟩)

theorem independent_pairs (hd : Function.Injective d) (ht : Function.Injective t)
    (hsep : ∀ j i, t j ≠ d i)
    (hsize : Fintype.card J = 2 * (Fintype.card I - 1) + 1)
    (hpos : 0 < Fintype.card I)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hx : ∀ j, Direction d a (t j) (x j)) (hy : ∀ j, Direction d b (t j) (y j))
    {z : J → K} (hz : ∀ i k, ∑ j, z j * (x j i * y j k) = 0) : z = 0 := by
  ext j
  obtain ⟨s, u, hs, hu, js, ju, both⟩ := split_marks hsize hpos j
  have deg (v : Finset J) (hv : #v < Fintype.card I) :
      (Lagrange.nodal v t).degree < ↑(#(univ : Finset I)) := by
    rw [Lagrange.degree_nodal, card_univ]
    exact_mod_cast hv
  obtain ⟨p, hp⟩ := eval_as_functional hd hsep ha hx _ (deg s hs)
  obtain ⟨q, hq⟩ := eval_as_functional hd hsep hb hy _ (deg u hu)
  have eq := annihilate hz p q
  rw [sum_eq_single j] at eq
  · obtain ⟨c, hc, ec⟩ := hp j
    obtain ⟨b, hb', eb⟩ := hq j
    rw [ec, eb] at eq
    have nz (v : Finset J) (hv : j ∉ v) : (Lagrange.nodal v t).eval (t j) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node (fun i hi h ↦ hv ((ht h).symm ▸ hi))
    exact (mul_eq_zero.mp eq).resolve_right
      (mul_ne_zero (mul_ne_zero hc (nz s js)) (mul_ne_zero hb' (nz u ju)))
  · intro k _ hk
    rcases both k hk with hs | hu
    · obtain ⟨c, _, he⟩ := hp k
      rw [he, Lagrange.eval_nodal_at_node hs, mul_zero, zero_mul, mul_zero]
    obtain ⟨c, _, he⟩ := hq k
    rw [he, Lagrange.eval_nodal_at_node hu, mul_zero, mul_zero, mul_zero]
  simp

end TensorFit
