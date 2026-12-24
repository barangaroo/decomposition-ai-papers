/-
  DavenportC4CubeSolution.lean
  Standalone Lean 4 (no external dependencies; checked with Lean 4.36.0)
  formalization of the exact generalized Davenport constants:
    - D_1(C_4^3) = 10, eta(C_4^3) = 22
    - D_k(C_4^3) = 4k + 8  for all k >= 2
    - D_k(C_4 x C_{4 * 2^a} x C_{4 * 2^a}) = 4(k + 1)2^a + 4  for all a >= 0, k >= 2
    - General lower bound for C_m x C_{mn} x C_{mn} (all m >= 2, n >= 1, k >= 2)
    - General C_4 x C_{4n} x C_{4n} theorem (given rank-2 D_k(C_n^2) <= (k+1)n - 1)
    - Upper-bound tower for C_{4^a}^3 and C_{2 * 4^a}^3 (all a >= 1, k >= 2)
-/

namespace DavenportC4Cube

/-! ## Section 1: Finite Abelian Group Infrastructure and Definitions -/

class AbGrp (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  neg_add_cancel : ∀ a : G, add (neg a) a = zero

theorem AbGrp.add_zero {G : Type} [AbGrp G] (a : G) : AbGrp.add a AbGrp.zero = a := by
  rw [AbGrp.add_comm, AbGrp.zero_add]

theorem AbGrp.add_neg_cancel {G : Type} [AbGrp G] (a : G) : AbGrp.add a (AbGrp.neg a) = AbGrp.zero := by
  rw [AbGrp.add_comm, AbGrp.neg_add_cancel]

theorem AbGrp.add_left_comm {G : Type} [AbGrp G] (a b c : G) :
    AbGrp.add a (AbGrp.add b c) = AbGrp.add b (AbGrp.add a c) := by
  rw [← AbGrp.add_assoc, AbGrp.add_comm a b, AbGrp.add_assoc]

theorem AbGrp.neg_zero {G : Type} [AbGrp G] : AbGrp.neg (AbGrp.zero (G := G)) = AbGrp.zero := by
  have h := AbGrp.neg_add_cancel (G := G) AbGrp.zero
  rw [AbGrp.add_zero] at h
  exact h

theorem AbGrp.neg_add {G : Type} [AbGrp G] (a b : G) :
    AbGrp.neg (AbGrp.add a b) = AbGrp.add (AbGrp.neg a) (AbGrp.neg b) := by
  have h1 : AbGrp.add (AbGrp.add (AbGrp.neg a) (AbGrp.neg b)) (AbGrp.add a b) = AbGrp.zero := by
    rw [AbGrp.add_assoc, AbGrp.add_left_comm (AbGrp.neg b) a b, ← AbGrp.add_assoc (AbGrp.neg a) a,
        AbGrp.neg_add_cancel, AbGrp.zero_add, AbGrp.neg_add_cancel]
  have h2 := congrArg (fun x ↦ AbGrp.add x (AbGrp.neg (AbGrp.add a b))) h1
  simp only [AbGrp.zero_add] at h2
  rw [AbGrp.add_assoc, AbGrp.add_neg_cancel, AbGrp.add_zero] at h2
  exact h2.symm

def sumList {G : Type} [AbGrp G] : List G → G
  | [] => AbGrp.zero
  | x :: xs => AbGrp.add x (sumList xs)

theorem sumList_nil {G : Type} [AbGrp G] : sumList ([] : List G) = AbGrp.zero := rfl

theorem sumList_cons {G : Type} [AbGrp G] (x : G) (xs : List G) :
    sumList (x :: xs) = AbGrp.add x (sumList xs) := rfl

theorem sumList_append {G : Type} [AbGrp G] (xs ys : List G) :
    sumList (xs ++ ys) = AbGrp.add (sumList xs) (sumList ys) := by
  induction xs with
  | nil => simp [sumList, AbGrp.zero_add]
  | cons x xs ih => simp [sumList, ih, AbGrp.add_assoc]

theorem sumList_perm {G : Type} [AbGrp G] {xs ys : List G} (h : xs.Perm ys) :
    sumList xs = sumList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l => simp [sumList, AbGrp.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_flatten {G : Type} [AbGrp G] (Us : List (List G)) :
    sumList Us.flatten = sumList (Us.map sumList) := by
  induction Us with
  | nil => rfl
  | cons u us ih => simp [sumList_append, sumList, ih]

/-- A sequence S (represented as a List up to permutation) contains k pairwise disjoint
    nonempty zero-sum subsequences. -/
def HasKDisjointZeroSums {G : Type} [AbGrp G] (S : List G) (k : Nat) : Prop :=
  ∃ Us : List (List G),
    Us.length = k ∧
    (∀ U ∈ Us, U ≠ [] ∧ sumList U = AbGrp.zero) ∧
    ∃ rem : List G, (Us.flatten ++ rem).Perm S

/-- A sequence S contains a nonempty zero-sum subsequence of length at most `bound`. -/
def HasShortZeroSum {G : Type} [AbGrp G] (S : List G) (bound : Nat) : Prop :=
  ∃ U : List G,
    U ≠ [] ∧ U.length ≤ bound ∧ sumList U = AbGrp.zero ∧
    ∃ rem : List G, (U ++ rem).Perm S

/-- Exact equality D_k(G) = L. -/
def IsDavenportK (G : Type) [AbGrp G] (k L : Nat) : Prop :=
  (∀ S : List G, S.length ≥ L → HasKDisjointZeroSums S k) ∧
  (∃ S : List G, S.length + 1 = L ∧ ¬ HasKDisjointZeroSums S k)

/-- Exact equality s_{<= e}(G) = L (in particular eta(G) = L when e = exp(G)). -/
def IsEta (G : Type) [AbGrp G] (e L : Nat) : Prop :=
  (∀ S : List G, S.length ≥ L → HasShortZeroSum S e) ∧
  (∃ S : List G, S.length + 1 = L ∧ ¬ HasShortZeroSum S e)

/-! ### Concrete Finite Abelian Groups ZMod2 and ZMod3 -/

abbrev ZMod2 (a b : Nat) := Fin a × Fin b
abbrev ZMod3 (a b c : Nat) := Fin a × Fin b × Fin c

private def finAdd {n : Nat} (x y : Fin n) : Fin n :=
  ⟨(x.val + y.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

private def finNeg {n : Nat} (x : Fin n) : Fin n :=
  ⟨(n - x.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

private theorem finAdd_assoc {n : Nat} (a b c : Fin n) :
    finAdd (finAdd a b) c = finAdd a (finAdd b c) := by
  apply Fin.ext
  show ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem finAdd_comm {n : Nat} (a b : Fin n) : finAdd a b = finAdd b a := by
  apply Fin.ext
  show (a.val + b.val) % n = (b.val + a.val) % n
  rw [Nat.add_comm]

private theorem finZero_add {n : Nat} (hn : 0 < n) (a : Fin n) :
    finAdd ⟨0, hn⟩ a = a := by
  apply Fin.ext
  show (0 + a.val) % n = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

private theorem finNeg_add_cancel {n : Nat} (hn : 0 < n) (a : Fin n) :
    finAdd (finNeg a) a = ⟨0, hn⟩ := by
  apply Fin.ext
  show ((n - a.val) % n + a.val) % n = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

instance instAbGrpZMod2 (a b : Nat) [NeZero a] [NeZero b] : AbGrp (ZMod2 a b) where
  zero := (⟨0, Nat.pos_of_ne_zero (NeZero.ne a)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne b)⟩)
  add x y := (finAdd x.1 y.1, finAdd x.2 y.2)
  neg x := (finNeg x.1, finNeg x.2)
  add_assoc x y z := by
    cases x; cases y; cases z
    exact Prod.ext (finAdd_assoc _ _ _) (finAdd_assoc _ _ _)
  add_comm x y := by
    cases x; cases y
    exact Prod.ext (finAdd_comm _ _) (finAdd_comm _ _)
  zero_add x := by
    cases x
    exact Prod.ext (finZero_add _ _) (finZero_add _ _)
  neg_add_cancel x := by
    cases x
    exact Prod.ext (finNeg_add_cancel _ _) (finNeg_add_cancel _ _)

instance instAbGrpZMod3 (a b c : Nat) [NeZero a] [NeZero b] [NeZero c] : AbGrp (ZMod3 a b c) where
  zero := (⟨0, Nat.pos_of_ne_zero (NeZero.ne a)⟩,
           ⟨0, Nat.pos_of_ne_zero (NeZero.ne b)⟩,
           ⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩)
  add x y := (finAdd x.1 y.1, finAdd x.2.1 y.2.1, finAdd x.2.2 y.2.2)
  neg x := (finNeg x.1, finNeg x.2.1, finNeg x.2.2)
  add_assoc x y z := by
    rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; rcases z with ⟨z1, z2, z3⟩
    exact Prod.ext (finAdd_assoc _ _ _) (Prod.ext (finAdd_assoc _ _ _) (finAdd_assoc _ _ _))
  add_comm x y := by
    rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
    exact Prod.ext (finAdd_comm _ _) (Prod.ext (finAdd_comm _ _) (finAdd_comm _ _))
  zero_add x := by
    rcases x with ⟨x1, x2, x3⟩
    exact Prod.ext (finZero_add _ _) (Prod.ext (finZero_add _ _) (finZero_add _ _))
  neg_add_cancel x := by
    rcases x with ⟨x1, x2, x3⟩
    exact Prod.ext (finNeg_add_cancel _ _) (Prod.ext (finNeg_add_cancel _ _) (finNeg_add_cancel _ _))

/-! ## Section 2: General Zero-Sum Transfer & Recurrence Lemmas -/

theorem hasKDisjointZeroSums_perm {G : Type} [AbGrp G] {S T : List G} {k : Nat}
    (hperm : S.Perm T) (h : HasKDisjointZeroSums S k) : HasKDisjointZeroSums T k := by
  rcases h with ⟨Us, hlen, hvalid, rem, hP⟩
  exact ⟨Us, hlen, hvalid, rem, hP.trans hperm⟩

theorem hasKDisjointZeroSums_sub {G : Type} [AbGrp G] {S T : List G} {k : Nat}
    (hsub : ∃ extra, (S ++ extra).Perm T) (h : HasKDisjointZeroSums S k) :
    HasKDisjointZeroSums T k := by
  rcases hsub with ⟨extra, hP1⟩
  rcases h with ⟨Us, hlen, hvalid, rem, hP2⟩
  refine ⟨Us, hlen, hvalid, rem ++ extra, ?_⟩
  rw [← List.append_assoc]
  exact (hP2.append_right extra).trans hP1

theorem hasKDisjointZeroSums_zero {G : Type} [AbGrp G] (S : List G) :
    HasKDisjointZeroSums S 0 :=
  ⟨[], rfl, (fun _ h ↦ nomatch h), S, List.Perm.refl S⟩

/-- Helper: if `(U ++ rem).Perm (g :: S)` and `g ∈ U`, removing one copy of `g` gives
    `U'` with `(U' ++ rem).Perm S`. -/
private theorem perm_remove_from_left {α : Type} [DecidableEq α] {U rem S : List α} {g : α}
    (hP : (U ++ rem).Perm (g :: S)) (hg : g ∈ U) :
    ∃ U' : List α, U.Perm (g :: U') ∧ (U' ++ rem).Perm S := by
  have ⟨l1, l2, hU⟩ := List.append_of_mem hg
  refine ⟨l1 ++ l2, ?_, ?_⟩
  · subst hU
    exact List.perm_middle
  · subst hU
    have h1 : (g :: ((l1 ++ l2) ++ rem)).Perm (g :: S) := by
      have hm : (l1 ++ g :: l2 ++ rem).Perm (g :: (l1 ++ l2 ++ rem)) := by
        simp [List.append_assoc]
      exact hm.symm.trans hP
    exact (List.perm_cons g).mp h1

/-- Helper: drop one element from a list of lists `Us` if `g` occurs in `Us.flatten`,
    otherwise drop the head of `Us`, preserving `(Us'.flatten ++ rem').Perm S`. -/
private theorem drop_one_block_for_extra {α : Type} [DecidableEq α]
    {Us : List (List α)} {rem S : List α} {g : α} {k : Nat}
    (hlen : Us.length = k + 1)
    (hP : (Us.flatten ++ rem).Perm (g :: S)) :
    ∃ Us' : List (List α), Us'.length = k ∧ (∀ U ∈ Us', U ∈ Us) ∧
      ∃ rem' : List α, (Us'.flatten ++ rem').Perm S := by
  by_cases hg : g ∈ Us.flatten
  · -- Find the block in Us containing g
    have ⟨U0, hU0_mem, hgU0⟩ := List.mem_flatten.mp hg
    have ⟨pre, post, hUs⟩ := List.append_of_mem hU0_mem
    refine ⟨pre ++ post, ?_, ?_, ?_⟩
    · have : (pre ++ U0 :: post).length = k + 1 := hUs ▸ hlen
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
    · intro U hU
      rw [hUs]
      rcases List.mem_append.mp hU with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · have hflat : Us.flatten.Perm (U0 ++ (pre ++ post).flatten) := by
        rw [hUs, List.flatten_append, List.flatten_cons, List.flatten_append]
        have h1 := List.perm_append_comm (l₁ := pre.flatten) (l₂ := U0)
        rw [← List.append_assoc]
        have h2 := h1.append_right post.flatten
        simpa [List.append_assoc] using h2
      have hP' : (U0 ++ ((pre ++ post).flatten ++ rem)).Perm (g :: S) := by
        rw [← List.append_assoc]
        exact (hflat.symm.append_right rem).trans hP
      have ⟨U0', _, hP''⟩ := perm_remove_from_left hP' hgU0
      refine ⟨U0' ++ rem, ?_⟩
      have hcomm : ((pre ++ post).flatten ++ (U0' ++ rem)).Perm (U0' ++ ((pre ++ post).flatten ++ rem)) := by
        rw [← List.append_assoc]
        have h1 := (List.perm_append_comm (l₁ := (pre ++ post).flatten) (l₂ := U0')).append_right rem
        simpa [List.append_assoc] using h1
      exact hcomm.trans hP''
  · -- g is not in Us.flatten, so g must be in rem.
    have hg_all : g ∈ Us.flatten ++ rem := hP.symm.subset (List.mem_cons_self ..)
    have hg_rem : g ∈ rem := by
      rcases List.mem_append.mp hg_all with h | h
      · exact absurd h hg
      · exact h
    have hP_comm : (rem ++ Us.flatten).Perm (g :: S) := List.perm_append_comm.trans hP
    have ⟨rem', _, hP''⟩ := perm_remove_from_left hP_comm hg_rem
    match Us with
    | [] => simp at hlen
    | U0 :: Us' =>
      refine ⟨Us', by simpa using hlen, fun U hU ↦ List.mem_cons_of_mem _ hU, U0 ++ rem', ?_⟩
      have h1 : (Us'.flatten ++ (U0 ++ rem')).Perm (rem' ++ (U0 ++ Us'.flatten)) := by
        have ha : (Us'.flatten ++ (U0 ++ rem')).Perm ((U0 ++ rem') ++ Us'.flatten) := List.perm_append_comm
        have hb : (U0 ++ rem').Perm (rem' ++ U0) := List.perm_append_comm
        have hc := ha.trans (hb.append_right Us'.flatten)
        simpa [List.append_assoc] using hc
      exact h1.trans hP''

/-- Lemma A (Halter-Koch / Freeze-Schmid characterization):
    If every zero-sum sequence of length >= L + 1 has k + 1 disjoint nonempty zero-sums,
    then every sequence of length >= L has k disjoint nonempty zero-sums. -/
theorem dk_of_zero_sum_char {G : Type} [AbGrp G] [DecidableEq G] {k L : Nat}
    (hchar : ∀ B : List G, B.length ≥ L + 1 → sumList B = AbGrp.zero →
      HasKDisjointZeroSums B (k + 1)) :
    ∀ S : List G, S.length ≥ L → HasKDisjointZeroSums S k := by
  intro S hS
  let g := AbGrp.neg (sumList S)
  have hsum : sumList (g :: S) = AbGrp.zero := by
    simp [sumList, g, AbGrp.neg_add_cancel]
  have hlen : (g :: S).length ≥ L + 1 := by simp; omega
  rcases hchar (g :: S) hlen hsum with ⟨Us, hUs_len, hUs_ok, rem, hP⟩
  rcases drop_one_block_for_extra hUs_len hP with ⟨Us', hUs'_len, hUs'_sub, rem', hP'⟩
  exact ⟨Us', hUs'_len, fun U hU ↦ hUs_ok U (hUs'_sub U hU), rem', hP'⟩

/-- Lifting a permutation of `S.map φ` back to a permutation of `S`. -/
private theorem lift_perm_map {α β : Type} [DecidableEq β] (φ : α → β) :
    ∀ {S : List α} {T : List β}, T.Perm (S.map φ) →
      ∃ S' : List α, S'.Perm S ∧ S'.map φ = T := by
  intro S T hP
  induction T generalizing S with
  | nil =>
    have hlen : (S.map φ).length = 0 := hP.symm.length_eq
    simp at hlen
    subst hlen
    exact ⟨[], List.Perm.refl [], rfl⟩
  | cons b T' ih =>
    have hb : b ∈ S.map φ := hP.subset (List.mem_cons_self ..)
    rcases List.mem_map.mp hb with ⟨a, haS, rfl⟩
    rcases List.append_of_mem haS with ⟨l1, l2, rfl⟩
    have hP1 : (φ a :: T').Perm (φ a :: (l1 ++ l2).map φ) := by
      have hm : ((l1 ++ a :: l2).map φ).Perm (φ a :: (l1 ++ l2).map φ) := by
        simp [List.map_append, List.map_cons]
      exact hP.trans hm
    have hP2 : T'.Perm ((l1 ++ l2).map φ) := (List.perm_cons (φ a)).mp hP1
    rcases ih hP2 with ⟨S'', hS''P, hS''map⟩
    refine ⟨a :: S'', ?_, by simp [hS''map]⟩
    exact (List.Perm.cons a hS''P).trans List.perm_middle.symm

/-- Lift a list of blocks whose flatten is a permutation of `S.map φ` back to blocks in `S`. -/
private theorem lift_blocks_map {α β : Type} [DecidableEq β] (φ : α → β)
    {S : List α} {Ts : List (List β)} {rem : List β}
    (hP : (Ts.flatten ++ rem).Perm (S.map φ)) :
    ∃ Ws : List (List α), Ws.length = Ts.length ∧ Ws.map (List.map φ) = Ts ∧
      ∃ remS : List α, (Ws.flatten ++ remS).Perm S := by
  rcases lift_perm_map φ hP with ⟨S', hS'P, hS'map⟩
  -- Split S' according to the lengths of Ts and rem
  suffices hsplit : ∀ (Ls : List (List β)) (r : List β) (X : List α),
      X.map φ = Ls.flatten ++ r →
      ∃ Ws : List (List α), Ws.length = Ls.length ∧ Ws.map (List.map φ) = Ls ∧
        ∃ rX : List α, Ws.flatten ++ rX = X by
    rcases hsplit Ts rem S' hS'map with ⟨Ws, hlen, hmap, rX, hcat⟩
    exact ⟨Ws, hlen, hmap, rX, hcat.symm ▸ hS'P⟩
  intro Ls r X hX
  induction Ls generalizing X with
  | nil =>
    exact ⟨[], rfl, rfl, X, rfl⟩
  | cons L Ls ih =>
    simp only [List.flatten_cons, List.append_assoc] at hX
    have hXlen : L.length ≤ X.length := by
      have := congrArg List.length hX
      simp only [List.length_map, List.length_append] at this
      omega
    let W := X.take L.length
    let X2 := X.drop L.length
    have hWX2 : W ++ X2 = X := List.take_append_drop L.length X
    have hmap_cat : W.map φ ++ X2.map φ = L ++ (Ls.flatten ++ r) := by
      rw [← List.map_append, hWX2, hX]
    have hWlen : (W.map φ).length = L.length := by
      simp [W, List.length_take, Nat.min_eq_left hXlen]
    have hWmap : W.map φ = L := by
      have := List.append_inj hmap_cat hWlen
      exact this.1
    have hX2map : X2.map φ = Ls.flatten ++ r := by
      have := List.append_inj hmap_cat hWlen
      exact this.2
    rcases ih X2 hX2map with ⟨Ws, hWslen, hWsmap, rX, hcat⟩
    refine ⟨W :: Ws, by simp [hWslen], by simp [hWmap, hWsmap], rX, ?_⟩
    simp only [List.flatten_cons, List.append_assoc, hcat, hWX2]

/-- Lemma B (Delorme-Ordaz-Quiroz 2001 Prop. 2.6 / Freeze-Schmid 2010, arXiv:0905.4248v2 Thm. 3.6):
    Inductive method through a group homomorphism φ : G → H with kernel modeled by K. -/
theorem dk_of_hom {G H K : Type} [AbGrp G] [AbGrp H] [AbGrp K] [DecidableEq H] [DecidableEq K]
    (φ : G → H)
    (hφ_zero : φ AbGrp.zero = AbGrp.zero)
    (hφ_add : ∀ x y, φ (AbGrp.add x y) = AbGrp.add (φ x) (φ y))
    (ψ : K → G)
    (hψ_zero : ψ AbGrp.zero = AbGrp.zero)
    (hψ_add : ∀ x y, ψ (AbGrp.add x y) = AbGrp.add (ψ x) (ψ y))
    (ψ_inv : G → K)
    (hker : ∀ g : G, φ g = AbGrp.zero → ψ (ψ_inv g) = g)
    {k m L : Nat}
    (hH : ∀ T : List H, T.length ≥ L → HasKDisjointZeroSums T m)
    (hK : ∀ U : List K, U.length ≥ m → HasKDisjointZeroSums U k) :
    ∀ S : List G, S.length ≥ L → HasKDisjointZeroSums S k := by
  have sum_map_φ : ∀ xs : List G, sumList (xs.map φ) = φ (sumList xs) := by
    intro xs; induction xs with
    | nil => exact hφ_zero.symm
    | cons x xs ih => simp [sumList, ih, hφ_add]
  have sum_map_ψ : ∀ xs : List K, sumList (xs.map ψ) = ψ (sumList xs) := by
    intro xs; induction xs with
    | nil => exact hψ_zero.symm
    | cons x xs ih => simp [sumList, ih, hψ_add]
  intro S hS
  have hTlen : (S.map φ).length ≥ L := by simpa using hS
  rcases hH (S.map φ) hTlen with ⟨Ts, hTslen, hTsok, remT, hPT⟩
  rcases lift_blocks_map φ hPT with ⟨Ws, hWslen, hWsmap, remS, hPS⟩
  have hWs_prop : ∀ W ∈ Ws, W ≠ [] ∧ ψ (ψ_inv (sumList W)) = sumList W := by
    intro W hW
    have hWφ : W.map φ ∈ Ts := by
      rw [← hWsmap]
      exact List.mem_map_of_mem hW
    have ⟨hne, hsum0⟩ := hTsok (W.map φ) hWφ
    refine ⟨fun hnil ↦ hne (by simp [hnil]), ?_⟩
    apply hker (sumList W)
    rw [← sum_map_φ, hsum0]
  let pickK (W : List G) : K := ψ_inv (sumList W)
  have hpick : ∀ W ∈ Ws, ψ (pickK W) = sumList W := fun W hW ↦ (hWs_prop W hW).2
  let Cs : List K := Ws.map pickK
  have hCslen : Cs.length ≥ m := by simp [Cs, hWslen, hTslen]
  rcases hK Cs hCslen with ⟨Ks, hKslen, hKsok, remK, hPK⟩
  -- Lift Ks (blocks of K-elements) back to blocks of Ws (lists of lists of G).
  rcases lift_blocks_map pickK hPK with ⟨Bss, hBsslen, hBssmap, remWs, hPWs⟩
  -- Flatten each B ∈ Bss to obtain k disjoint nonempty zero-sum blocks in S.
  let Us : List (List G) := Bss.map List.flatten
  refine ⟨Us, by simp [Us, hBsslen, hKslen], ?_, remWs.flatten ++ remS, ?_⟩
  · intro U hU
    rcases List.mem_map.mp hU with ⟨B, hB, rfl⟩
    have hB_map : B.map pickK ∈ Ks := by
      rw [← hBssmap]
      exact List.mem_map_of_mem hB
    have ⟨hBne, hBsum0⟩ := hKsok (B.map pickK) hB_map
    have hBsub : ∀ W ∈ B, W ∈ Ws := by
      intro W hW
      exact hPWs.subset (List.mem_append_left _ (List.mem_flatten.mpr ⟨B, hB, hW⟩))
    refine ⟨?_, ?_⟩
    · match B with
      | [] => exact absurd rfl hBne
      | W :: B' =>
        have hWne := (hWs_prop W (hBsub W (List.mem_cons_self ..))).1
        intro hflatnil
        simp only [List.flatten_cons, List.append_eq_nil_iff] at hflatnil
        exact hWne hflatnil.1
    · rw [sumList_flatten]
      have hmap_eq : B.map sumList = (B.map pickK).map ψ := by
        rw [List.map_map]
        apply List.map_congr_left
        intro W hW
        exact (hpick W (hBsub W hW)).symm
      rw [hmap_eq, sum_map_ψ, hBsum0, hψ_zero]
  · -- Permutation check: (Us.flatten ++ (remWs.flatten ++ remS)).Perm S
    have hflat_Us : Us.flatten = Bss.flatten.flatten := by
      simp only [Us]
      clear hBsslen hBssmap hPWs hKsok hKslen hPK
      induction Bss with
      | nil => rfl
      | cons B Bss ih => simp [List.flatten_cons, List.flatten_append, ih]
    rw [hflat_Us, ← List.append_assoc, ← List.flatten_append]
    have hPflat : (Bss.flatten ++ remWs).flatten.Perm Ws.flatten := by
      have perm_flatten : ∀ {L1 L2 : List (List G)}, L1.Perm L2 → L1.flatten.Perm L2.flatten := by
        intro L1 L2 hP
        induction hP with
        | nil => exact List.Perm.refl []
        | cons x _ ih => exact List.Perm.append_left x ih
        | swap x y l =>
          simp only [List.flatten_cons, ← List.append_assoc]
          exact List.perm_append_comm.append_right l.flatten
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact perm_flatten hPWs
    exact (hPflat.append_right remS).trans hPS

/-- Lemma C (Freeze-Schmid 2010 Prop. 3.1(3)):
    One-step recurrence D_{k+1}(G) <= L + e when D_k(G) <= L, eta_e(G) <= eta, and L + e + 1 >= eta. -/
theorem dk_recurrence {G : Type} [AbGrp G] [DecidableEq G] {k L e eta : Nat}
    (hDk : ∀ S : List G, S.length ≥ L → HasKDisjointZeroSums S k)
    (hEta : ∀ S : List G, S.length ≥ eta → HasShortZeroSum S e)
    (hSat : L + e + 1 ≥ eta) :
    ∀ S : List G, S.length ≥ L + e → HasKDisjointZeroSums S (k + 1) := by
  intro S hS
  let g := AbGrp.neg (sumList S)
  have hBlen : (g :: S).length ≥ eta := by simp; omega
  have hBsum : sumList (g :: S) = AbGrp.zero := by simp [sumList, g, AbGrp.neg_add_cancel]
  rcases hEta (g :: S) hBlen with ⟨A, hAne, hAlen, hAsum, remA, hPA⟩
  by_cases hgA : g ∈ A
  · -- Case 1: g ∈ A. Remove g from A to get A', leaving R = remA with sum R = 0 and |R| >= L + 1.
    rcases perm_remove_from_left hPA hgA with ⟨A', hAA', hPA'⟩
    have hA'len : A'.length + 1 = A.length := by
      have := hAA'.length_eq
      simp at this
      omega
    have hRlen : remA.length ≥ L + 1 := by
      have := hPA'.length_eq
      simp only [List.length_append] at this
      omega
    -- sumList A' = sumList S, so sumList remA = 0
    have hA'sum : sumList A' = sumList S := by
      have h1 : AbGrp.add g (sumList A') = AbGrp.zero := by
        rw [← sumList_cons, ← sumList_perm hAA', hAsum]
      have h2 := congrArg (fun x ↦ AbGrp.add (sumList S) x) h1
      rw [AbGrp.add_zero, ← AbGrp.add_assoc, AbGrp.add_comm (sumList S) g] at h2
      simp only [g, AbGrp.neg_add_cancel, AbGrp.zero_add] at h2
      exact h2
    have hRsum : sumList remA = AbGrp.zero := by
      have h1 : AbGrp.add (sumList A') (sumList remA) = sumList S := by
        rw [← sumList_append, sumList_perm hPA']
      rw [hA'sum] at h1
      have h2 := congrArg (fun x ↦ AbGrp.add (AbGrp.neg (sumList S)) x) h1
      rw [← AbGrp.add_assoc, AbGrp.neg_add_cancel, AbGrp.zero_add] at h2
      exact h2
    -- Remove one element x from remA to leave R' of length >= L
    match hRem : remA with
    | [] => simp at hRlen
    | x :: R' =>
      have hR'len : R'.length ≥ L := by simp at hRlen; omega
      rcases hDk R' hR'len with ⟨Us, hUslen, hUsok, remU, hPU⟩
      -- Complement U_last = x :: remU is nonempty and has sum 0.
      have hUs_flat_sum : sumList Us.flatten = AbGrp.zero := by
        rw [sumList_flatten]
        clear hUslen hPU
        induction Us with
        | nil => rfl
        | cons u us ih =>
          simp only [List.map_cons, sumList_cons]
          rw [(hUsok u (List.mem_cons_self ..)).2, AbGrp.zero_add]
          exact ih (fun v hv ↦ hUsok v (List.mem_cons_of_mem _ hv))
      have hUlast_sum : sumList (x :: remU) = AbGrp.zero := by
        have hPfull : (Us.flatten ++ (x :: remU)).Perm (x :: R') := by
          have h1 : (Us.flatten ++ (x :: remU)).Perm (x :: (Us.flatten ++ remU)) := List.perm_middle
          exact h1.trans (List.Perm.cons x hPU)
        have hsumfull : AbGrp.add (sumList Us.flatten) (sumList (x :: remU)) = AbGrp.zero := by
          rw [← sumList_append, sumList_perm hPfull, hRsum]
        rw [hUs_flat_sum, AbGrp.zero_add] at hsumfull
        exact hsumfull
      refine ⟨(x :: remU) :: Us, by simp [hUslen], ?_, A', ?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl | hU'
        · exact ⟨by simp, hUlast_sum⟩
        · exact hUsok U hU'
      · simp only [List.flatten_cons]
        have h1 : ((x :: remU) ++ Us.flatten).Perm (x :: R') :=
          List.perm_append_comm.trans (List.perm_middle.trans (List.Perm.cons x hPU))
        exact ((h1.append_right A').trans List.perm_append_comm).trans hPA'
  · -- Case 2: g ∉ A, so g ∈ remA; removing g from remA leaves R' of length >= L inside S.
    have hg_all : g ∈ A ++ remA := hPA.symm.subset (List.mem_cons_self ..)
    have hg_rem : g ∈ remA := by
      rcases List.mem_append.mp hg_all with h | h
      · exact absurd h hgA
      · exact h
    have hPA_comm : (remA ++ A).Perm (g :: S) := List.perm_append_comm.trans hPA
    rcases perm_remove_from_left hPA_comm hg_rem with ⟨R', _, hPR'⟩
    have hR'len : R'.length ≥ L := by
      have := hPR'.length_eq
      simp only [List.length_append] at this
      omega
    rcases hDk R' hR'len with ⟨Us, hUslen, hUsok, remU, hPU⟩
    refine ⟨A :: Us, by simp [hUslen], ?_, remU, ?_⟩
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hU'
      · exact ⟨hAne, hAsum⟩
      · exact hUsok U hU'
    · simp only [List.flatten_cons, List.append_assoc]
      exact (List.perm_append_comm.trans (hPU.append_right A)).trans hPR'

/-! ## Section 3: General Lower Bound for C_m x C_{mn} x C_{mn} (all m >= 2, n >= 1, k >= 2) -/

private def w1 {a b c : Nat} : List (ZMod3 a b c) → Nat
  | [] => 0
  | x :: xs => x.1.val + w1 xs

private def w2 {a b c : Nat} : List (ZMod3 a b c) → Nat
  | [] => 0
  | x :: xs => x.2.1.val + w2 xs

private def w3 {a b c : Nat} : List (ZMod3 a b c) → Nat
  | [] => 0
  | x :: xs => x.2.2.val + w3 xs

private theorem w1_append {a b c : Nat} (xs ys : List (ZMod3 a b c)) :
    w1 (xs ++ ys) = w1 xs + w1 ys := by
  induction xs with
  | nil => simp [w1]
  | cons x xs ih => simp [w1, ih, Nat.add_assoc]

private theorem w2_append {a b c : Nat} (xs ys : List (ZMod3 a b c)) :
    w2 (xs ++ ys) = w2 xs + w2 ys := by
  induction xs with
  | nil => simp [w2]
  | cons x xs ih => simp [w2, ih, Nat.add_assoc]

private theorem w3_append {a b c : Nat} (xs ys : List (ZMod3 a b c)) :
    w3 (xs ++ ys) = w3 xs + w3 ys := by
  induction xs with
  | nil => simp [w3]
  | cons x xs ih => simp [w3, ih, Nat.add_assoc]

private theorem w1_perm {a b c : Nat} {xs ys : List (ZMod3 a b c)} (h : xs.Perm ys) :
    w1 xs = w1 ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [w1, ih]
  | swap x y l => simp [w1]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem w2_perm {a b c : Nat} {xs ys : List (ZMod3 a b c)} (h : xs.Perm ys) :
    w2 xs = w2 ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [w2, ih]
  | swap x y l => simp [w2]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem w3_perm {a b c : Nat} {xs ys : List (ZMod3 a b c)} (h : xs.Perm ys) :
    w3 xs = w3 ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [w3, ih]
  | swap x y l => simp [w3]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem w1_replicate {a b c : Nat} (k : Nat) (x : ZMod3 a b c) :
    w1 (List.replicate k x) = k * x.1.val := by
  induction k with
  | zero => simp [w1]
  | succ k ih => simp [List.replicate_succ, w1, ih, Nat.succ_mul, Nat.add_comm]

private theorem w2_replicate {a b c : Nat} (k : Nat) (x : ZMod3 a b c) :
    w2 (List.replicate k x) = k * x.2.1.val := by
  induction k with
  | zero => simp [w2]
  | succ k ih => simp [List.replicate_succ, w2, ih, Nat.succ_mul, Nat.add_comm]

private theorem w3_replicate {a b c : Nat} (k : Nat) (x : ZMod3 a b c) :
    w3 (List.replicate k x) = k * x.2.2.val := by
  induction k with
  | zero => simp [w3]
  | succ k ih => simp [List.replicate_succ, w3, ih, Nat.succ_mul, Nat.add_comm]

private theorem sumList_mod_w1 {a b c : Nat} [NeZero a] [NeZero b] [NeZero c]
    (xs : List (ZMod3 a b c)) : (sumList xs).1.val = w1 xs % a := by
  induction xs with
  | nil =>
    change 0 = 0 % a
    simp
  | cons x xs ih =>
    change (x.1.val + (sumList xs).1.val) % a = (x.1.val + w1 xs) % a
    rw [ih, Nat.add_mod_mod]

private theorem sumList_mod_w2 {a b c : Nat} [NeZero a] [NeZero b] [NeZero c]
    (xs : List (ZMod3 a b c)) : (sumList xs).2.1.val = w2 xs % b := by
  induction xs with
  | nil =>
    change 0 = 0 % b
    simp
  | cons x xs ih =>
    change (x.2.1.val + (sumList xs).2.1.val) % b = (x.2.1.val + w2 xs) % b
    rw [ih, Nat.add_mod_mod]

private theorem sumList_mod_w3 {a b c : Nat} [NeZero a] [NeZero b] [NeZero c]
    (xs : List (ZMod3 a b c)) : (sumList xs).2.2.val = w3 xs % c := by
  induction xs with
  | nil =>
    change 0 = 0 % c
    simp
  | cons x xs ih =>
    change (x.2.2.val + (sumList xs).2.2.val) % c = (x.2.2.val + w3 xs) % c
    rw [ih, Nat.add_mod_mod]

private theorem all_w1_zero {a b c : Nat} {L : List (ZMod3 a b c)} (h : w1 L = 0) :
    ∀ x ∈ L, x.1.val = 0 := by
  induction L with
  | nil => intro _ hx; nomatch hx
  | cons x xs ih =>
    simp only [w1] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (by omega) y hy'

private theorem all_w2_zero {a b c : Nat} {L : List (ZMod3 a b c)} (h : w2 L = 0) :
    ∀ x ∈ L, x.2.1.val = 0 := by
  induction L with
  | nil => intro _ hx; nomatch hx
  | cons x xs ih =>
    simp only [w2] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (by omega) y hy'

private theorem all_w3_zero {a b c : Nat} {L : List (ZMod3 a b c)} (h : w3 L = 0) :
    ∀ x ∈ L, x.2.2.val = 0 := by
  induction L with
  | nil => intro _ hx; nomatch hx
  | cons x xs ih =>
    simp only [w3] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (by omega) y hy'

private theorem w1_eq_len_of_all_one {a b c : Nat} {L : List (ZMod3 a b c)}
    (h : ∀ x ∈ L, x.1.val = 1) : w1 L = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    simp [w1, hx, hxs]; omega

private theorem w2_eq_len_of_all_one {a b c : Nat} {L : List (ZMod3 a b c)}
    (h : ∀ x ∈ L, x.2.1.val = 1) : w2 L = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    simp [w2, hx, hxs]; omega

private theorem w3_eq_len_of_all_one {a b c : Nat} {L : List (ZMod3 a b c)}
    (h : ∀ x ∈ L, x.2.2.val = 1) : w3 L = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    simp [w3, hx, hxs]; omega

private theorem w1_flatten {a b c : Nat} (Us : List (List (ZMod3 a b c))) :
    (Us.map w1).sum = w1 Us.flatten := by
  induction Us with
  | nil => rfl
  | cons u us ih => simp [List.flatten_cons, w1_append, ih]

private theorem w2_flatten {a b c : Nat} (Us : List (List (ZMod3 a b c))) :
    (Us.map w2).sum = w2 Us.flatten := by
  induction Us with
  | nil => rfl
  | cons u us ih => simp [List.flatten_cons, w2_append, ih]

private theorem w3_flatten {a b c : Nat} (Us : List (List (ZMod3 a b c))) :
    (Us.map w3).sum = w3 Us.flatten := by
  induction Us with
  | nil => rfl
  | cons u us ih => simp [List.flatten_cons, w3_append, ih]

private theorem w_eq_zero_of_all_zero {a b c : Nat} (xs : List (ZMod3 a b c))
    (h1 : w1 xs = 0) (h2 : w2 xs = 0) (h3 : w3 xs = 0) :
    ∀ x ∈ xs, x.1.val = 0 ∧ x.2.1.val = 0 ∧ x.2.2.val = 0 := by
  induction xs with
  | nil => intro _ h; nomatch h
  | cons x xs ih =>
    simp only [w1, w2, w3] at h1 h2 h3
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (by omega) (by omega) (by omega) y hy'

private theorem ge_of_mod_zero_ne_zero {x d : Nat} (hx : x ≠ 0) (hmod : x % d = 0) : x ≥ d := by
  have hdm := Nat.div_add_mod x d
  rw [hmod, Nat.add_zero] at hdm
  match hq : x / d with
  | 0 => rw [hq, Nat.mul_zero] at hdm; exact absurd hdm.symm hx
  | q + 1 =>
    rw [hq] at hdm
    have h1 : d * 1 ≤ d * (q + 1) := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le q))
    rw [Nat.mul_one, hdm] at h1
    exact h1

/-- If a list of numbers each divisible by d has sum < len * d, some entry is 0. -/
private theorem exists_zero_of_sum_lt {d : Nat} (_hd : 0 < d) :
    ∀ (L : List Nat), (∀ x ∈ L, x % d = 0) → L.sum < L.length * d → ∃ i : Fin L.length, L[i.val] = 0 := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro hdiv hlt
    by_cases hx : x = 0
    · exact ⟨⟨0, by simp⟩, hx⟩
    · have hxge : x ≥ d := ge_of_mod_zero_ne_zero hx (hdiv x (List.mem_cons_self ..))
      have hlt' : xs.sum < xs.length * d := by
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hlt
        omega
      rcases ih (fun y hy ↦ hdiv y (List.mem_cons_of_mem _ hy)) hlt' with ⟨⟨j, hj⟩, hval⟩
      exact ⟨⟨j + 1, by simp; omega⟩, hval⟩

private theorem elem_le_sum (L : List Nat) (i : Fin L.length) : L[i.val] ≤ L.sum := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have := ih j
      simp only [Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
      omega

private theorem sum_two_distinct_indices {L : List Nat} {i j : Fin L.length} (hij : i ≠ j) :
    L[i.val] + L[j.val] ≤ L.sum := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        have hle := elem_le_sum xs j'
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        omega
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hle := elem_le_sum xs i'
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        omega
      | succ j' =>
        have hij' : i' ≠ j' := fun h ↦ hij (by rw [h])
        have := ih hij'
        simp only [Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
        omega

/-- General Lower Bound Theorem:
    For all m >= 2, n >= 1, k >= 2,
      D_k(C_m x C_{mn} x C_{mn}) >= (k + 1)mn + 3*floor(m/2) + (m mod 2) - 2.
    Notice:
      - m = 2: 2(k+1)n + 1  (Girard-Schmid 2018)
      - m = 4: 4(k+1)n + 4  (equal to the upper bound of Theorem 3 of the paper)
      - m = 5: 5(k+1)n + 5  (equal to the value of Yiu, arXiv:2609.04950, at n = 1) -/
theorem davenport_k_lower_general (m n k : Nat) [NeZero m] [NeZero (m * n)]
    (hm : m ≥ 2) (hn : n ≥ 1) (hk : k ≥ 2) :
    ∃ S : List (ZMod3 m (m * n) (m * n)),
      S.length + 1 = (k + 1) * m * n + 3 * (m / 2) + m % 2 - 2 ∧
      ¬ HasKDisjointZeroSums S k := by
  have hm0 : 0 < m := by omega
  have hmn0 : 0 < m * n := Nat.mul_pos hm0 (by omega)
  have hm1 : 1 < m := by omega
  have hmn1 : 1 < m * n := by
    calc 1 < m := hm1
      _ = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * n := Nat.mul_le_mul_left m hn
  let z0m : Fin m := ⟨0, hm0⟩
  let z1m : Fin m := ⟨1, hm1⟩
  let z0mn : Fin (m * n) := ⟨0, hmn0⟩
  let z1mn : Fin (m * n) := ⟨1, hmn1⟩
  let e1 : ZMod3 m (m * n) (m * n) := (z1m, z0mn, z0mn)
  let e2 : ZMod3 m (m * n) (m * n) := (z0m, z1mn, z0mn)
  let e3 : ZMod3 m (m * n) (m * n) := (z0m, z0mn, z1mn)
  let e12 : ZMod3 m (m * n) (m * n) := (z1m, z1mn, z0mn)
  let e13 : ZMod3 m (m * n) (m * n) := (z1m, z0mn, z1mn)
  let e23 : ZMod3 m (m * n) (m * n) := (z0m, z1mn, z1mn)
  let t := m / 2
  let r := m % 2
  have hmr : 2 * t + r = m := by omega
  have ht1 : t ≥ 1 := by omega
  have hmn_ge_m : m * n ≥ m := by
    calc m * n ≥ m * 1 := Nat.mul_le_mul_left m hn
      _ = m := Nat.mul_one m
  have hkmn_ge : k * (m * n) ≥ m * n + t + r := by
    have h1 : k * (m * n) ≥ 2 * (m * n) := Nat.mul_le_mul_right (m * n) hk
    omega
  let c23 := k * (m * n) - m * n - t - r
  let S : List (ZMod3 m (m * n) (m * n)) :=
    List.replicate (m - 1) e1 ++
    List.replicate (m * n - 1) e2 ++
    List.replicate (m * n - 1) e3 ++
    List.replicate (t + r) e12 ++
    List.replicate t e13 ++
    List.replicate c23 e23
  refine ⟨S, ?_, ?_⟩
  · -- Length computation
    simp only [S, List.length_append, List.length_replicate, c23]
    have hmul : (k + 1) * m * n = k * (m * n) + m * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  · -- Proof that S has no k disjoint nonempty zero-sum subsequences
    intro ⟨Us, hUslen, hUsok, rem, hP⟩
    -- Compute total coordinate weights of S
    have hw1S : w1 S = 2 * m - 1 := by
      simp only [S, w1_append, w1_replicate, e1, e2, e3, e12, e13, e23, z0m, z1m]
      omega
    have hw2S : w2 S = k * (m * n) - 1 := by
      simp only [S, w2_append, w2_replicate, e1, e2, e3, e12, e13, e23, z0mn, z1mn, c23]
      omega
    have hw3S : w3 S = k * (m * n) - 1 - r := by
      simp only [S, w3_append, w3_replicate, e1, e2, e3, e12, e13, e23, z0mn, z1mn, c23]
      omega
    -- Every element of S is one of {e1, e2, e3, e12, e13, e23}
    have hmemS : ∀ x ∈ S, x = e1 ∨ x = e2 ∨ x = e3 ∨ x = e12 ∨ x = e13 ∨ x = e23 := by
      intro x hx
      simp only [S, List.mem_append, List.mem_replicate] at hx
      rcases hx with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
        simp
    -- Helper: count of e1 in any subsequence U of S is <= m - 1, etc.
    have hcount_le : ∀ (U : List (ZMod3 m (m * n) (m * n))) (x : ZMod3 m (m * n) (m * n)),
        U ∈ Us → U.count x ≤ S.count x := by
      intro U x hU
      have hPcnt := hP.count_eq x
      rw [List.count_append] at hPcnt
      have hflat_le : U.count x ≤ Us.flatten.count x := by
        clear hP hPcnt hUslen hUsok
        induction Us with
        | nil => nomatch hU
        | cons v vs ih =>
          simp only [List.flatten_cons, List.count_append]
          rcases List.mem_cons.mp hU with rfl | hU'
          · omega
          · have := ih hU'; omega
      omega
    -- Count of e1, e2, e3 in S
    have hce1 : S.count e1 = m - 1 := by
      have hne : e2 ≠ e1 ∧ e3 ≠ e1 ∧ e12 ≠ e1 ∧ e13 ≠ e1 ∧ e23 ≠ e1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
          have := congrArg (fun p ↦ (p.1.val, p.2.1.val, p.2.2.val)) h <;> simp [e1, e2, e3, e12, e13, e23, z0m, z1m, z0mn, z1mn] at this
      simp [S, List.count_append, List.count_replicate, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    have hce2 : S.count e2 = m * n - 1 := by
      have hne : e1 ≠ e2 ∧ e3 ≠ e2 ∧ e12 ≠ e2 ∧ e13 ≠ e2 ∧ e23 ≠ e2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
          have := congrArg (fun p ↦ (p.1.val, p.2.1.val, p.2.2.val)) h <;> simp [e1, e2, e3, e12, e13, e23, z0m, z1m, z0mn, z1mn] at this
      simp [S, List.count_append, List.count_replicate, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    have hce3 : S.count e3 = m * n - 1 := by
      have hne : e1 ≠ e3 ∧ e2 ≠ e3 ∧ e12 ≠ e3 ∧ e13 ≠ e3 ∧ e23 ≠ e3 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
          have := congrArg (fun p ↦ (p.1.val, p.2.1.val, p.2.2.val)) h <;> simp [e1, e2, e3, e12, e13, e23, z0m, z1m, z0mn, z1mn] at this
      simp [S, List.count_append, List.count_replicate, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    -- Helper: if U ∈ Us has w2 U = 0, then w1 U >= m AND w3 U >= m * n
    have hU_memS : ∀ U ∈ Us, ∀ x ∈ U, x ∈ S := by
      intro U hU x hx
      exact hP.subset (List.mem_append_left _ (List.mem_flatten.mpr ⟨U, hU, hx⟩))
    have hw_all_eq : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α),
        (∀ x ∈ L, x = a) → L.length = L.count a := by
      intro α _ L a h
      induction L with
      | nil => simp
      | cons x xs ih =>
        have hxa := h x (List.mem_cons_self ..)
        subst hxa
        simp [List.count_cons_self, ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]
    have hdiv_U : ∀ U ∈ Us, w1 U % m = 0 ∧ w2 U % (m * n) = 0 ∧ w3 U % (m * n) = 0 := by
      intro U hU
      have hsum := (hUsok U hU).2
      refine ⟨?_, ?_, ?_⟩
      · have := sumList_mod_w1 U; rw [hsum] at this; exact this.symm
      · have := sumList_mod_w2 U; rw [hsum] at this; exact this.symm
      · have := sumList_mod_w3 U; rw [hsum] at this; exact this.symm
    have h_zero_w2 : ∀ U ∈ Us, w2 U = 0 → w1 U ≥ m ∧ w3 U ≥ m * n := by
      intro U hU hw20
      have ⟨hUne, _⟩ := hUsok U hU
      have ⟨h1d, _, h3d⟩ := hdiv_U U hU
      have hall20 : ∀ x ∈ U, x.2.1.val = 0 := all_w2_zero hw20
      -- Every x in U has x ∈ {e1, e3, e13}
      have hU_sub : ∀ x ∈ U, x = e1 ∨ x = e3 ∨ x = e13 := by
        intro x hx
        have h2x := hall20 x hx
        rcases hmemS x (hU_memS U hU x hx) with rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · simp [e2, z1mn] at h2x
        · right; left; rfl
        · simp [e12, z1mn] at h2x
        · right; right; rfl
        · simp [e23, z1mn] at h2x
      have hw1_pos : w1 U ≠ 0 := by
        intro hw10
        have hall10 := all_w1_zero hw10
        have hall_e3 : ∀ x ∈ U, x = e3 := by
          intro x hx
          have h1x := hall10 x hx
          rcases hU_sub x hx with rfl | rfl | rfl
          · simp [e1, z1m] at h1x
          · rfl
          · simp [e13, z1m] at h1x
        have hw3_eq : w3 U = U.length := w3_eq_len_of_all_one (fun x hx ↦ by rw [hall_e3 x hx])
        have hUlen_le : U.length ≤ m * n - 1 := by
          rw [hw_all_eq U e3 hall_e3]
          have := hcount_le U e3 hU
          omega
        have hUlen_pos : 0 < U.length := by
          cases U with
          | nil => exact absurd rfl hUne
          | cons _ _ => simp
        rw [hw3_eq] at h3d
        have : U.length % (m * n) = U.length := Nat.mod_eq_of_lt (by omega)
        omega
      have hw3_pos : w3 U ≠ 0 := by
        intro hw30
        have hall30 := all_w3_zero hw30
        have hall_e1 : ∀ x ∈ U, x = e1 := by
          intro x hx
          have h3x := hall30 x hx
          rcases hU_sub x hx with rfl | rfl | rfl
          · rfl
          · simp [e3, z1mn] at h3x
          · simp [e13, z1mn] at h3x
        have hw1_eq : w1 U = U.length := w1_eq_len_of_all_one (fun x hx ↦ by rw [hall_e1 x hx])
        have hUlen_le : U.length ≤ m - 1 := by
          rw [hw_all_eq U e1 hall_e1]
          have := hcount_le U e1 hU
          omega
        have hUlen_pos : 0 < U.length := by
          cases U with
          | nil => exact absurd rfl hUne
          | cons _ _ => simp
        rw [hw1_eq] at h1d
        have : U.length % m = U.length := Nat.mod_eq_of_lt (by omega)
        omega
      exact ⟨ge_of_mod_zero_ne_zero hw1_pos h1d, ge_of_mod_zero_ne_zero hw3_pos h3d⟩
    have h_zero_w3 : ∀ U ∈ Us, w3 U = 0 → w1 U ≥ m ∧ w2 U ≥ m * n := by
      intro U hU hw30
      have ⟨hUne, _⟩ := hUsok U hU
      have ⟨h1d, h2d, _⟩ := hdiv_U U hU
      have hall30 : ∀ x ∈ U, x.2.2.val = 0 := all_w3_zero hw30
      have hU_sub : ∀ x ∈ U, x = e1 ∨ x = e2 ∨ x = e12 := by
        intro x hx
        have h3x := hall30 x hx
        rcases hmemS x (hU_memS U hU x hx) with rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · simp [e3, z1mn] at h3x
        · right; right; rfl
        · simp [e13, z1mn] at h3x
        · simp [e23, z1mn] at h3x
      have hw1_pos : w1 U ≠ 0 := by
        intro hw10
        have hall10 := all_w1_zero hw10
        have hall_e2 : ∀ x ∈ U, x = e2 := by
          intro x hx
          have h1x := hall10 x hx
          rcases hU_sub x hx with rfl | rfl | rfl
          · simp [e1, z1m] at h1x
          · rfl
          · simp [e12, z1m] at h1x
        have hw2_eq : w2 U = U.length := w2_eq_len_of_all_one (fun x hx ↦ by rw [hall_e2 x hx])
        have hUlen_le : U.length ≤ m * n - 1 := by
          rw [hw_all_eq U e2 hall_e2]
          have := hcount_le U e2 hU
          omega
        have hUlen_pos : 0 < U.length := by
          cases U with
          | nil => exact absurd rfl hUne
          | cons _ _ => simp
        rw [hw2_eq] at h2d
        have : U.length % (m * n) = U.length := Nat.mod_eq_of_lt (by omega)
        omega
      have hw2_pos : w2 U ≠ 0 := by
        intro hw20
        have hall20 := all_w2_zero hw20
        have hall_e1 : ∀ x ∈ U, x = e1 := by
          intro x hx
          have h2x := hall20 x hx
          rcases hU_sub x hx with rfl | rfl | rfl
          · rfl
          · simp [e2, z1mn] at h2x
          · simp [e12, z1mn] at h2x
        have hw1_eq : w1 U = U.length := w1_eq_len_of_all_one (fun x hx ↦ by rw [hall_e1 x hx])
        have hUlen_le : U.length ≤ m - 1 := by
          rw [hw_all_eq U e1 hall_e1]
          have := hcount_le U e1 hU
          omega
        have hUlen_pos : 0 < U.length := by
          cases U with
          | nil => exact absurd rfl hUne
          | cons _ _ => simp
        rw [hw1_eq] at h1d
        have : U.length % m = U.length := Nat.mod_eq_of_lt (by omega)
        omega
      exact ⟨ge_of_mod_zero_ne_zero hw1_pos h1d, ge_of_mod_zero_ne_zero hw2_pos h2d⟩
    -- Sum of w1, w2, w3 over Us is bounded by w1 S, w2 S, w3 S
    have hsum_w1 : (Us.map w1).sum ≤ w1 S := by
      have h1 := w1_flatten Us
      have h2 := w1_perm hP
      rw [w1_append] at h2
      omega
    have hsum_w2 : (Us.map w2).sum ≤ w2 S := by
      have h1 := w2_flatten Us
      have h2 := w2_perm hP
      rw [w2_append] at h2
      omega
    have hsum_w3 : (Us.map w3).sum ≤ w3 S := by
      have h1 := w3_flatten Us
      have h2 := w3_perm hP
      rw [w3_append] at h2
      omega
    -- Find index i with w2 Us[i] = 0 and index j with w3 Us[j] = 0
    have hlt2 : (Us.map w2).sum < (Us.map w2).length * (m * n) := by
      simp only [List.length_map, hUslen]
      have : k * (m * n) > 0 := Nat.mul_pos (by omega) hmn0
      omega
    have hlt3 : (Us.map w3).sum < (Us.map w3).length * (m * n) := by
      simp only [List.length_map, hUslen]
      have : k * (m * n) > 0 := Nat.mul_pos (by omega) hmn0
      omega
    rcases exists_zero_of_sum_lt hmn0 (Us.map w2) (by
        intro x hx; rcases List.mem_map.mp hx with ⟨U, hU, rfl⟩; exact (hdiv_U U hU).2.1) hlt2
      with ⟨i, hi⟩
    rcases exists_zero_of_sum_lt hmn0 (Us.map w3) (by
        intro x hx; rcases List.mem_map.mp hx with ⟨U, hU, rfl⟩; exact (hdiv_U U hU).2.2) hlt3
      with ⟨j, hj⟩
    have hi' : i.val < Us.length := by simpa using i.isLt
    have hj' : j.val < Us.length := by simpa using j.isLt
    have hwi2 : w2 Us[i.val] = 0 := by simpa using hi
    have hwj3 : w3 Us[j.val] = 0 := by simpa using hj
    have hUi_mem : Us[i.val] ∈ Us := List.getElem_mem hi'
    have hUj_mem : Us[j.val] ∈ Us := List.getElem_mem hj'
    have ⟨hwi1, hwi3⟩ := h_zero_w2 Us[i.val] hUi_mem hwi2
    have ⟨hwj1, _⟩ := h_zero_w3 Us[j.val] hUj_mem hwj3
    have hij_val : i.val ≠ j.val := by
      intro heq
      have hUeq : Us[i.val] = Us[j.val] := by simp [heq]
      rw [hUeq] at hwi3
      omega
    let i1 : Fin (Us.map w1).length := ⟨i.val, by simp [hi']⟩
    let j1 : Fin (Us.map w1).length := ⟨j.val, by simp [hj']⟩
    have hij1 : i1 ≠ j1 := fun h ↦ hij_val (congrArg Fin.val h)
    have h2m_le : (Us.map w1)[i1.val] + (Us.map w1)[j1.val] ≤ (Us.map w1).sum :=
      sum_two_distinct_indices hij1
    simp only [List.getElem_map, i1, j1] at h2m_le
    omega

/-! ## Section 4: Elementary 2-Groups (C_2^2, C_{2^a}^2, and C_2^3 Extremal Structure) -/

instance : NeZero 1 := ⟨by decide⟩
instance : NeZero 2 := ⟨by decide⟩
instance : NeZero 4 := ⟨by decide⟩

private theorem neZero_mul_pos {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  Nat.mul_ne_zero ha hb

instance instNeZeroMul (a b : Nat) [NeZero a] [NeZero b] : NeZero (a * b) :=
  ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩

instance instNeZeroPow (a k : Nat) [NeZero a] : NeZero (a ^ k) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne a)))⟩

private theorem add_self_zmod2 (x : ZMod2 2 2) : AbGrp.add x x = AbGrp.zero := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  apply Prod.ext <;> apply Fin.ext <;> (change (_ + _) % 2 = 0; omega)

private theorem add_self_zmod3_2 (x : ZMod3 2 2 2) : AbGrp.add x x = AbGrp.zero := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  apply Prod.ext
  · apply Fin.ext; change (a + a) % 2 = 0; omega
  · apply Prod.ext
    · apply Fin.ext; change (b + b) % 2 = 0; omega
    · apply Fin.ext; change (c + c) % 2 = 0; omega

private theorem perm_replicate_pairs {α : Type} (q : Nat) (x : α) :
    (List.replicate q [x, x]).flatten = List.replicate (2 * q) x := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [List.replicate_succ, List.flatten_cons, ih, h2, List.replicate_succ, List.replicate_succ]
    rfl

private theorem perm_replicate_singletons {α : Type} (q : Nat) (x : α) :
    (List.replicate q [x]).flatten = List.replicate q x := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, ih]

/-- Build explicit zero-sum blocks for any list over ZMod2 2 2 by counting each of the 4 elements. -/
private def c2sq_elems : List (ZMod2 2 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)]

private theorem c2sq_mem_all (x : ZMod2 2 2) :
    x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1) := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  match a, b with
  | 0, 0 => left; rfl
  | 0, 1 => right; left; rfl
  | 1, 0 => right; right; left; rfl
  | 1, 1 => right; right; right; rfl

private theorem c2sq_zero_sum_packing (B : List (ZMod2 2 2)) (hsum : sumList B = AbGrp.zero) :
    ∃ k : Nat, HasKDisjointZeroSums B k ∧ B.length ≤ 2 * k + 1 := by
  let e0 : ZMod2 2 2 := (0, 0)
  let e1 : ZMod2 2 2 := (0, 1)
  let e2 : ZMod2 2 2 := (1, 0)
  let e3 : ZMod2 2 2 := (1, 1)
  let c0 := B.count e0
  let c1 := B.count e1
  let c2 := B.count e2
  let c3 := B.count e3
  let q1 := c1 / 2; let r1 := c1 % 2
  let q2 := c2 / 2; let r2 := c2 % 2
  let q3 := c3 / 2; let r3 := c3 % 2
  let R : List (ZMod2 2 2) :=
    List.replicate r1 e1 ++ List.replicate r2 e2 ++ List.replicate r3 e3
  let Bpairs : List (List (ZMod2 2 2)) :=
    List.replicate c0 [e0] ++
    List.replicate q1 [e1, e1] ++
    List.replicate q2 [e2, e2] ++
    List.replicate q3 [e3, e3]
  have hP : (Bpairs.flatten ++ R).Perm B := by
    rw [List.perm_iff_count]
    intro x
    simp only [Bpairs, R, List.flatten_append, perm_replicate_singletons, perm_replicate_pairs,
      List.count_append, List.count_replicate]
    rcases c2sq_mem_all x with rfl | rfl | rfl | rfl <;>
      simp [e0, e1, e2, e3, c0, c1, c2, c3, q1, q2, q3, r1, r2, r3] <;> omega
  have hBpairs_ok : ∀ U ∈ Bpairs, U ≠ [] ∧ sumList U = AbGrp.zero := by
    intro U hU
    simp only [Bpairs, List.mem_append, List.mem_replicate] at hU
    rcases hU with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      exact ⟨by simp, by decide⟩
  have hBpairs_sum : sumList Bpairs.flatten = AbGrp.zero := by
    rw [sumList_flatten]
    have h0 : ∀ L : List (List (ZMod2 2 2)), (∀ U ∈ L, sumList U = AbGrp.zero) →
        sumList (L.map sumList) = AbGrp.zero := by
      intro L hL; induction L with
      | nil => rfl
      | cons u us ih =>
        simp [sumList, hL u (List.mem_cons_self ..), AbGrp.zero_add,
              ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))]
    exact h0 Bpairs (fun U hU ↦ (hBpairs_ok U hU).2)
  have hRsum : sumList R = AbGrp.zero := by
    have h1 := sumList_perm hP
    rw [sumList_append, hBpairs_sum, AbGrp.zero_add] at h1
    exact h1.trans hsum
  have hBlen : B.length = c0 + 2 * q1 + 2 * q2 + 2 * q3 + (r1 + r2 + r3) := by
    have := hP.length_eq
    simp only [Bpairs, R, List.flatten_append, perm_replicate_singletons, perm_replicate_pairs,
      List.length_append, List.length_replicate] at this
    omega
  have hr_cases : (r1 = 0 ∧ r2 = 0 ∧ r3 = 0) ∨ (r1 = 1 ∧ r2 = 1 ∧ r3 = 1) := by
    have h1 : r1 < 2 := Nat.mod_lt _ (by decide)
    have h2 : r2 < 2 := Nat.mod_lt _ (by decide)
    have h3 : r3 < 2 := Nat.mod_lt _ (by decide)
    match hr1 : r1, hr2 : r2, hr3 : r3 with
    | 0, 0, 0 => left; exact ⟨rfl, rfl, rfl⟩
    | 1, 1, 1 => right; exact ⟨rfl, rfl, rfl⟩
    | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 =>
      simp only [R, hr1, hr2, hr3, e1, e2, e3] at hRsum
      exact absurd hRsum (by decide)
  rcases hr_cases with ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
  · refine ⟨Bpairs.length, ⟨Bpairs, rfl, hBpairs_ok, R, hP⟩, ?_⟩
    simp only [Bpairs, List.length_append, List.length_replicate]
    omega
  · refine ⟨Bpairs.length + 1, ⟨R :: Bpairs, by simp, ?_, [], ?_⟩, ?_⟩
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hU'
      · exact ⟨by simp [R, hr1, hr2, hr3], hRsum⟩
      · exact hBpairs_ok U hU'
    · simp only [List.flatten_cons, List.append_nil]
      exact List.perm_append_comm.trans hP
    · simp only [Bpairs, List.length_append, List.length_replicate]
      omega

theorem c2_sq_dk_upper (k : Nat) :
    ∀ S : List (ZMod2 2 2), S.length ≥ 2 * k + 1 → HasKDisjointZeroSums S k := by
  apply dk_of_zero_sum_char
  intro B hBlen hBsum
  rcases c2sq_zero_sum_packing B hBsum with ⟨m, hBm, hmle⟩
  have hge : m ≥ k + 1 := by omega
  rcases hBm with ⟨Us, hUslen, hUsok, rem, hP⟩
  refine ⟨Us.take (k + 1), by simp [List.length_take, hUslen, Nat.min_eq_left hge],
    fun U hU ↦ hUsok U (List.mem_of_mem_take hU), (Us.drop (k + 1)).flatten ++ rem, ?_⟩
  rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
  exact hP

/-- Inductive upper bound: D_k(C_{2^a}^2) <= (k + 1) * 2^a - 1 for all a >= 0, k >= 1. -/
theorem c2_pow2_sq_dk_upper (a : Nat) :
    ∀ (k : Nat), k ≥ 1 →
      ∀ S : List (ZMod2 (2 ^ a) (2 ^ a)), S.length ≥ (k + 1) * 2 ^ a - 1 →
        HasKDisjointZeroSums S k := by
  induction a with
  | zero =>
    intro k hk S hS
    -- ZMod2 1 1 is the trivial group: every element is zero.
    have hzero : ∀ x : ZMod2 1 1, x = AbGrp.zero := by
      intro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
      have : x1 = 0 := by omega
      have : x2 = 0 := by omega
      subst_vars; rfl
    have hlenk : S.length ≥ k := by simp at hS; omega
    let Us := (S.take k).map (fun x ↦ [x])
    refine ⟨Us, by simp [Us, List.length_take, Nat.min_eq_left hlenk], ?_, S.drop k, ?_⟩
    · intro U hU
      rcases List.mem_map.mp hU with ⟨x, _, rfl⟩
      exact ⟨by simp, by rw [hzero x]; decide⟩
    · have hflat : Us.flatten = S.take k := by
        simp only [Us]
        clear hlenk hS hk
        induction (S.take k) with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [hflat, List.take_append_drop]
  | succ a ih =>
    intro k hk
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    have hNpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    let φ : ZMod2 (2 ^ (a + 1)) (2 ^ (a + 1)) → ZMod2 2 2 := fun x ↦
      (⟨x.1.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨x.2.val % 2, Nat.mod_lt _ (by decide)⟩)
    let ψ : ZMod2 (2 ^ a) (2 ^ a) → ZMod2 (2 ^ (a + 1)) (2 ^ (a + 1)) := fun c ↦
      (⟨2 * c.1.val, by have := c.1.isLt; omega⟩, ⟨2 * c.2.val, by have := c.2.isLt; omega⟩)
    let ψ_inv : ZMod2 (2 ^ (a + 1)) (2 ^ (a + 1)) → ZMod2 (2 ^ a) (2 ^ a) := fun x ↦
      (⟨x.1.val / 2, by have := x.1.isLt; omega⟩, ⟨x.2.val / 2, by have := x.2.isLt; omega⟩)
    have hφ_zero : φ AbGrp.zero = AbGrp.zero := by
      apply Prod.ext <;> apply Fin.ext <;> rfl
    have hφ_add : ∀ x y : ZMod2 (2 ^ (a + 1)) (2 ^ (a + 1)),
        φ (AbGrp.add x y) = AbGrp.add (φ x) (φ y) := by
      intro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
      have hmod2 : ∀ u v : Nat, ((u + v) % (2 ^ (a + 1))) % 2 = (u % 2 + v % 2) % 2 := by
        intro u v
        rw [hpow, Nat.mod_mul_right_mod]
        omega
      exact Prod.ext (Fin.ext (hmod2 x1 y1)) (Fin.ext (hmod2 x2 y2))
    have hψ_zero : ψ AbGrp.zero = AbGrp.zero := by
      apply Prod.ext <;> apply Fin.ext <;> rfl
    have hψ_add : ∀ x y : ZMod2 (2 ^ a) (2 ^ a),
        ψ (AbGrp.add x y) = AbGrp.add (ψ x) (ψ y) := by
      intro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
      have hmul2 : ∀ u v : Nat, 2 * ((u + v) % (2 ^ a)) = (2 * u + 2 * v) % (2 ^ (a + 1)) := by
        intro u v
        rw [hpow, ← Nat.mul_add, Nat.mul_mod_mul_left]
      exact Prod.ext (Fin.ext (hmul2 x1 y1)) (Fin.ext (hmul2 x2 y2))
    have hker : ∀ g : ZMod2 (2 ^ (a + 1)) (2 ^ (a + 1)), φ g = AbGrp.zero → ψ (ψ_inv g) = g := by
      intro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ hg
      have h1 : x1 % 2 = 0 := congrArg (fun p ↦ p.1.val) hg
      have h2 : x2 % 2 = 0 := congrArg (fun p ↦ p.2.val) hg
      exact Prod.ext (Fin.ext (by change 2 * (x1 / 2) = x1; omega))
                     (Fin.ext (by change 2 * (x2 / 2) = x2; omega))
    let m := (k + 1) * 2 ^ a - 1
    have htarget : 2 * m + 1 = (k + 1) * 2 ^ (a + 1) - 1 := by
      have hge1 : (k + 1) * 2 ^ a ≥ 1 := Nat.mul_pos (by omega) hNpos
      have h2 : 2 * ((k + 1) * 2 ^ a) = (k + 1) * 2 ^ (a + 1) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm 2 (k + 1), Nat.mul_assoc]
      omega
    intro S hS
    exact dk_of_hom φ hφ_zero hφ_add ψ hψ_zero hψ_add ψ_inv hker
      (c2_sq_dk_upper m) (ih k hk) S (by omega)

/-! ### C_2^3 Exact Zero-Sum Decomposition and Extremal Characterization -/

private def c2cube_v (i : Fin 8) : ZMod3 2 2 2 :=
  (⟨(i.val / 4) % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨(i.val / 2) % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)

private def c2cube_idx (x : ZMod3 2 2 2) : Fin 8 :=
  ⟨4 * x.1.val + 2 * x.2.1.val + x.2.2.val, by
    have := x.1.isLt; have := x.2.1.isLt; have := x.2.2.isLt; omega⟩

private theorem c2cube_v_idx (x : ZMod3 2 2 2) : c2cube_v (c2cube_idx x) = x := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  apply Prod.ext
  · apply Fin.ext; simp [c2cube_v, c2cube_idx]; omega
  · apply Prod.ext
    · apply Fin.ext; simp [c2cube_v, c2cube_idx]; omega
    · apply Fin.ext; simp [c2cube_v, c2cube_idx]; omega

private theorem c2cube_idx_v (i : Fin 8) : c2cube_idx (c2cube_v i) = i := by
  revert i; decide

private def maskToSeq (m : Fin 128) : List (ZMod3 2 2 2) :=
  (List.finRange 7).filterMap fun j ↦
    if (m.val / (2 ^ j.val)) % 2 = 1 then some (c2cube_v ⟨j.val + 1, by omega⟩) else none

private def maskBlocks (m : Fin 128) : List (List (ZMod3 2 2 2)) :=
  if m.val = 127 then
    [[c2cube_v 1, c2cube_v 2, c2cube_v 3],
     [c2cube_v 4, c2cube_v 5, c2cube_v 6, c2cube_v 7]]
  else if m.val = 0 then []
  else [maskToSeq m]

private def maskCheck (m : Fin 128) : Bool :=
  if sumList (maskToSeq m) == AbGrp.zero then
    let bs := maskBlocks m
    bs.all (fun U ↦ !U.isEmpty && (sumList U == AbGrp.zero)) &&
    (List.finRange 8).all (fun i ↦ bs.flatten.count (c2cube_v i) == (maskToSeq m).count (c2cube_v i)) &&
    decide ((maskToSeq m).length ≤ 2 * bs.length + 3) &&
    decide ((maskToSeq m).length = 2 * bs.length + 3 ↔ m.val = 127)
  else true

private theorem maskCheck_all : ∀ m : Fin 128, maskCheck m = true := by decide

private theorem c2_cube_zero_sum_decomp (B : List (ZMod3 2 2 2)) (hsum : sumList B = AbGrp.zero) :
    ∃ (k : Nat), HasKDisjointZeroSums B k ∧
      B.length ≤ 2 * k + 3 ∧
      (B.length = 2 * k + 3 →
        B.count AbGrp.zero = 0 ∧
        ∀ i : Fin 7, B.count (c2cube_v ⟨i.val + 1, by omega⟩) % 2 = 1) := by
  let c (i : Fin 8) : Nat := B.count (c2cube_v i)
  let c0 := c 0
  let q (j : Fin 7) : Nat := c ⟨j.val + 1, by omega⟩ / 2
  let r (j : Fin 7) : Nat := c ⟨j.val + 1, by omega⟩ % 2
  -- Encode the 7 parities r(0).r(6) as a Fin 128 bitmask m
  let mval : Nat :=
    r 0 * 1 + r 1 * 2 + r 2 * 4 + r 3 * 8 + r 4 * 16 + r 5 * 32 + r 6 * 64
  have hm_lt : mval < 128 := by
    have h0 : r 0 < 2 := Nat.mod_lt _ (by decide)
    have h1 : r 1 < 2 := Nat.mod_lt _ (by decide)
    have h2 : r 2 < 2 := Nat.mod_lt _ (by decide)
    have h3 : r 3 < 2 := Nat.mod_lt _ (by decide)
    have h4 : r 4 < 2 := Nat.mod_lt _ (by decide)
    have h5 : r 5 < 2 := Nat.mod_lt _ (by decide)
    have h6 : r 6 < 2 := Nat.mod_lt _ (by decide)
    omega
  let m : Fin 128 := ⟨mval, hm_lt⟩
  have hm_bit : ∀ j : Fin 7, (m.val / (2 ^ j.val)) % 2 = r j := by
    intro ⟨j, hj⟩
    have h0 : r 0 < 2 := Nat.mod_lt _ (by decide)
    have h1 : r 1 < 2 := Nat.mod_lt _ (by decide)
    have h2 : r 2 < 2 := Nat.mod_lt _ (by decide)
    have h3 : r 3 < 2 := Nat.mod_lt _ (by decide)
    have h4 : r 4 < 2 := Nat.mod_lt _ (by decide)
    have h5 : r 5 < 2 := Nat.mod_lt _ (by decide)
    have h6 : r 6 < 2 := Nat.mod_lt _ (by decide)
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [m, mval]; omega
  let R := maskToSeq m
  let Bpairs : List (List (ZMod3 2 2 2)) :=
    List.replicate c0 [c2cube_v 0] ++
    ((List.finRange 7).map fun j ↦
      List.replicate (q j) [c2cube_v ⟨j.val + 1, by omega⟩, c2cube_v ⟨j.val + 1, by omega⟩]).flatten
  have hcount_R : ∀ i : Fin 8, R.count (c2cube_v i) =
      if h : i.val = 0 then 0 else r ⟨i.val - 1, by omega⟩ := by
    intro i
    have hcount_mask : ∀ (m : Fin 128) (i : Fin 8),
        (maskToSeq m).count (c2cube_v i) =
        if i.val = 0 then 0 else (m.val / (2 ^ (i.val - 1))) % 2 := by
      decide
    rw [hcount_mask m i]
    split
    · rfl
    · rename_i hne
      exact hm_bit ⟨i.val - 1, by omega⟩
  have hcount_pairs : ∀ i : Fin 8, Bpairs.flatten.count (c2cube_v i) =
      if h : i.val = 0 then c0 else 2 * q ⟨i.val - 1, by omega⟩ := by
    intro ⟨iv, hiv⟩
    simp only [Bpairs, List.flatten_append, perm_replicate_singletons, List.count_append,
      List.count_replicate]
    have hfin7 : List.finRange 7 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide
    rw [hfin7]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.flatten_append, perm_replicate_pairs, List.count_append, List.count_replicate,
      List.count_nil, Nat.add_zero]
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [c2cube_v]
  have hP : (Bpairs.flatten ++ R).Perm B := by
    rw [List.perm_iff_count]
    intro x
    rw [← c2cube_v_idx x, List.count_append, hcount_pairs, hcount_R]
    generalize c2cube_idx x = i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte, Nat.add_zero, c0, c]
      have : i = 0 := Fin.ext hi
      rw [this]
    · simp only [hi, ↓reduceDIte, q, r, c]
      have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
      omega
  have hBpairs_ok : ∀ U ∈ Bpairs, U ≠ [] ∧ sumList U = AbGrp.zero := by
    intro U hU
    simp only [Bpairs, List.mem_append, List.mem_replicate, List.mem_flatten, List.mem_map] at hU
    rcases hU with ⟨_, rfl⟩ | ⟨L, ⟨j, _, rfl⟩, hUL⟩
    · exact ⟨by simp, by decide⟩
    · simp only [List.mem_replicate] at hUL
      rcases hUL with ⟨_, rfl⟩
      exact ⟨by simp, by simp [sumList, AbGrp.add_zero, add_self_zmod3_2]⟩
  have hBpairs_sum : sumList Bpairs.flatten = AbGrp.zero := by
    rw [sumList_flatten]
    have h0 : ∀ L : List (List (ZMod3 2 2 2)), (∀ U ∈ L, sumList U = AbGrp.zero) →
        sumList (L.map sumList) = AbGrp.zero := by
      intro L hL; induction L with
      | nil => rfl
      | cons u us ih =>
        simp [sumList, hL u (List.mem_cons_self ..), AbGrp.zero_add,
              ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))]
    exact h0 Bpairs (fun U hU ↦ (hBpairs_ok U hU).2)
  have hRsum : sumList R = AbGrp.zero := by
    have h1 := sumList_perm hP
    rw [sumList_append, hBpairs_sum, AbGrp.zero_add] at h1
    exact h1.trans hsum
  have hchk := maskCheck_all m
  simp only [maskCheck, R, hRsum, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hbs_ok, hbs_cnt⟩, hbs_le⟩, hbs_eq⟩
  let bs := maskBlocks m
  have hbs_valid : ∀ U ∈ bs, U ≠ [] ∧ sumList U = AbGrp.zero := by
    intro U hU
    have h := hbs_ok U hU
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h
    exact h
  have hbs_perm : bs.flatten.Perm R := by
    rw [List.perm_iff_count]
    intro x
    rw [← c2cube_v_idx x]
    have h := hbs_cnt (c2cube_idx x) (List.mem_finRange _)
    simpa [beq_iff_eq] using h
  let Us := Bpairs ++ bs
  have hPfull : (Us.flatten ++ []).Perm B := by
    simp only [Us, List.flatten_append, List.append_nil]
    exact (List.Perm.append_left Bpairs.flatten hbs_perm).trans hP
  have hBpairs_len_eq : Bpairs.flatten.length + c0 = 2 * Bpairs.length := by
    have hfin7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    simp only [Bpairs, hfin7, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
      List.flatten_nil, perm_replicate_singletons, perm_replicate_pairs, List.length_append,
      List.length_replicate, List.length_nil, Nat.add_zero]
    omega
  have hBlen : B.length = Bpairs.flatten.length + R.length := by
    have := hP.length_eq
    rw [List.length_append] at this
    exact this.symm
  have hbs_le' : R.length ≤ 2 * bs.length + 3 := hbs_le
  have hbs_eq' : R.length = 2 * bs.length + 3 ↔ m.val = 127 := hbs_eq
  refine ⟨Us.length, ⟨Us, rfl, ?_, [], hPfull⟩, ?_, ?_⟩
  · intro U hU
    rcases List.mem_append.mp hU with h | h
    · exact hBpairs_ok U h
    · exact hbs_valid U h
  · simp only [Us, List.length_append]
    omega
  · intro hEq
    simp only [Us, List.length_append] at hEq
    have hc0_zero : c0 = 0 := by omega
    have hR_eq : R.length = 2 * bs.length + 3 := by omega
    have hm127 : m.val = 127 := hbs_eq'.mp hR_eq
    refine ⟨hc0_zero, ?_⟩
    intro j
    have hb := hm_bit j
    rw [hm127] at hb
    have h127 : ∀ j : Fin 7, (127 / (2 ^ j.val)) % 2 = 1 := by decide
    have := h127 j
    change r j = 1
    omega

theorem c2_cube_dk_upper (k : Nat) :
    ∀ S : List (ZMod3 2 2 2), S.length ≥ 2 * k + 3 → HasKDisjointZeroSums S k := by
  apply dk_of_zero_sum_char
  intro B hBlen hBsum
  rcases c2_cube_zero_sum_decomp B hBsum with ⟨m, hBm, hmle, _⟩
  have hge : m ≥ k + 1 := by omega
  rcases hBm with ⟨Us, hUslen, hUsok, rem, hP⟩
  refine ⟨Us.take (k + 1), by simp [List.length_take, hUslen, Nat.min_eq_left hge],
    fun U hU ↦ hUsok U (List.mem_of_mem_take hU), (Us.drop (k + 1)).flatten ++ rem, ?_⟩
  rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
  exact hP

/-- Extremal structure lemma for C_2^3 (Lemma 6 of the paper):
    Any zero-sum sequence B over C_2^3 of length 2k + 3 with no k + 1 disjoint nonempty zero-sums
    contains no 0 and contains every nonzero element of C_2^3 with ODD multiplicity. -/
theorem c2_cube_extremal {k : Nat} {B : List (ZMod3 2 2 2)}
    (hlen : B.length = 2 * k + 3) (hsum : sumList B = AbGrp.zero)
    (hno : ¬ HasKDisjointZeroSums B (k + 1)) :
    B.count AbGrp.zero = 0 ∧
    ∀ i : Fin 7, B.count (c2cube_v ⟨i.val + 1, by omega⟩) % 2 = 1 := by
  rcases c2_cube_zero_sum_decomp B hsum with ⟨m, hBm, hmle, hext⟩
  have hmlt : m ≤ k := by
    match Nat.lt_or_ge m (k + 1) with
    | Or.inl h => omega
    | Or.inr h =>
      exfalso; apply hno
      rcases hBm with ⟨Us, hUslen, hUsok, rem, hP⟩
      refine ⟨Us.take (k + 1), by simp [List.length_take, hUslen, Nat.min_eq_left h],
        fun U hU ↦ hUsok U (List.mem_of_mem_take hU), (Us.drop (k + 1)).flatten ++ rem, ?_⟩
      rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
      exact hP
  have hmeq : m = k := by omega
  exact hext (by omega)

/-! ## Section 5: Exact eta(C_4^3) = 22 and Olson's Theorem D_1(C_4^3) = 10 -/

private def mod2_c4 (x : ZMod3 4 4 4) : ZMod3 2 2 2 :=
  (⟨x.1.val % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨x.2.1.val % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨x.2.2.val % 2, Nat.mod_lt _ (by decide)⟩)

private def mul2_c2 (c : ZMod3 2 2 2) : ZMod3 4 4 4 :=
  (⟨2 * c.1.val, by have := c.1.isLt; omega⟩,
   ⟨2 * c.2.1.val, by have := c.2.1.isLt; omega⟩,
   ⟨2 * c.2.2.val, by have := c.2.2.isLt; omega⟩)

private def div2_c4 (x : ZMod3 4 4 4) : ZMod3 2 2 2 :=
  (⟨x.1.val / 2, by have := x.1.isLt; omega⟩,
   ⟨x.2.1.val / 2, by have := x.2.1.isLt; omega⟩,
   ⟨x.2.2.val / 2, by have := x.2.2.isLt; omega⟩)

private theorem mod2_c4_zero : mod2_c4 AbGrp.zero = AbGrp.zero := by decide

private theorem mod2_c4_add (x y : ZMod3 4 4 4) :
    mod2_c4 (AbGrp.add x y) = AbGrp.add (mod2_c4 x) (mod2_c4 y) := by
  rcases x with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
  rcases y with ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩⟩
  apply Prod.ext
  · apply Fin.ext; change ((x1 + y1) % 4) % 2 = (x1 % 2 + y1 % 2) % 2; omega
  · apply Prod.ext
    · apply Fin.ext; change ((x2 + y2) % 4) % 2 = (x2 % 2 + y2 % 2) % 2; omega
    · apply Fin.ext; change ((x3 + y3) % 4) % 2 = (x3 % 2 + y3 % 2) % 2; omega

private theorem mul2_c2_zero : mul2_c2 AbGrp.zero = AbGrp.zero := by decide

private theorem mul2_c2_add (x y : ZMod3 2 2 2) :
    mul2_c2 (AbGrp.add x y) = AbGrp.add (mul2_c2 x) (mul2_c2 y) := by
  rcases x with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
  rcases y with ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩⟩
  apply Prod.ext
  · apply Fin.ext; change 2 * ((x1 + y1) % 2) = (2 * x1 + 2 * y1) % 4; omega
  · apply Prod.ext
    · apply Fin.ext; change 2 * ((x2 + y2) % 2) = (2 * x2 + 2 * y2) % 4; omega
    · apply Fin.ext; change 2 * ((x3 + y3) % 2) = (2 * x3 + 2 * y3) % 4; omega

private theorem mul2_div2_c4 (g : ZMod3 4 4 4) (hg : mod2_c4 g = AbGrp.zero) :
    mul2_c2 (div2_c4 g) = g := by
  rcases g with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
  have h1 : x1 % 2 = 0 := congrArg (fun p ↦ p.1.val) hg
  have h2 : x2 % 2 = 0 := congrArg (fun p ↦ p.2.1.val) hg
  have h3 : x3 % 2 = 0 := congrArg (fun p ↦ p.2.2.val) hg
  apply Prod.ext
  · apply Fin.ext; change 2 * (x1 / 2) = x1; omega
  · apply Prod.ext
    · apply Fin.ext; change 2 * (x2 / 2) = x2; omega
    · apply Fin.ext; change 2 * (x3 / 2) = x3; omega

private theorem div2_mul2_c2 (c : ZMod3 2 2 2) : div2_c4 (mul2_c2 c) = c := by
  rcases c with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
  apply Prod.ext
  · apply Fin.ext; change (2 * x1) / 2 = x1; omega
  · apply Prod.ext
    · apply Fin.ext; change (2 * x2) / 2 = x2; omega
    · apply Fin.ext; change (2 * x3) / 2 = x3; omega

private theorem sumList_map_mod2 (xs : List (ZMod3 4 4 4)) :
    sumList (xs.map mod2_c4) = mod2_c4 (sumList xs) := by
  induction xs with
  | nil => exact mod2_c4_zero.symm
  | cons x xs ih => simp [sumList, ih, mod2_c4_add]

/-- Pigeonhole on ZMod3 2 2 2: any list of >= 8 elements either contains 0 or a repeated element. -/
private theorem pigeonhole_c2_cube (L : List (ZMod3 2 2 2)) (hL : L.length ≥ 8) :
    AbGrp.zero ∈ L ∨ ∃ (x : ZMod3 2 2 2), L.count x ≥ 2 := by
  by_cases hz : AbGrp.zero ∈ L
  · exact Or.inl hz
  · right
    have hc0 : L.count (c2cube_v 0) = 0 := List.count_eq_zero.mpr hz
    have hsum_cnt : L.length = (List.finRange 8).foldl (fun acc i ↦ acc + L.count (c2cube_v i)) 0 := by
      clear hL hz hc0
      have hfin8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      rw [hfin8]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [← c2cube_v_idx x]
        generalize c2cube_idx x = j
        have hstep : ∀ (j : Fin 8),
            (if c2cube_v j == c2cube_v 0 then 1 else 0) +
            (if c2cube_v j == c2cube_v 1 then 1 else 0) +
            (if c2cube_v j == c2cube_v 2 then 1 else 0) +
            (if c2cube_v j == c2cube_v 3 then 1 else 0) +
            (if c2cube_v j == c2cube_v 4 then 1 else 0) +
            (if c2cube_v j == c2cube_v 5 then 1 else 0) +
            (if c2cube_v j == c2cube_v 6 then 1 else 0) +
            (if c2cube_v j == c2cube_v 7 then 1 else 0) = 1 := by decide
        have hj := hstep j
        simp only [List.length_cons, List.count_cons]
        omega
    have hfin8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hfin8] at hsum_cnt
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hc0] at hsum_cnt
    by_cases h1 : L.count (c2cube_v 1) ≥ 2; · exact ⟨c2cube_v 1, h1⟩
    by_cases h2 : L.count (c2cube_v 2) ≥ 2; · exact ⟨c2cube_v 2, h2⟩
    by_cases h3 : L.count (c2cube_v 3) ≥ 2; · exact ⟨c2cube_v 3, h3⟩
    by_cases h4 : L.count (c2cube_v 4) ≥ 2; · exact ⟨c2cube_v 4, h4⟩
    by_cases h5 : L.count (c2cube_v 5) ≥ 2; · exact ⟨c2cube_v 5, h5⟩
    by_cases h6 : L.count (c2cube_v 6) ≥ 2; · exact ⟨c2cube_v 6, h6⟩
    by_cases h7 : L.count (c2cube_v 7) ≥ 2; · exact ⟨c2cube_v 7, h7⟩
    omega

/-- Upper bound: eta(C_4^3) <= 22. -/
theorem eta_c4_cube_upper :
    ∀ S : List (ZMod3 4 4 4), S.length ≥ 22 → HasShortZeroSum S 4 := by
  intro S hS
  let T := S.map mod2_c4
  -- Decompose T into c0 singletons of 0 + q_j pairs of v_j + r_j singletons of v_j
  let c0 := T.count (c2cube_v 0)
  let q (j : Fin 7) : Nat := T.count (c2cube_v ⟨j.val + 1, by omega⟩) / 2
  let r (j : Fin 7) : Nat := T.count (c2cube_v ⟨j.val + 1, by omega⟩) % 2
  let Tblocks : List (List (ZMod3 2 2 2)) :=
    List.replicate c0 [c2cube_v 0] ++
    ((List.finRange 7).map fun j ↦
      List.replicate (q j) [c2cube_v ⟨j.val + 1, by omega⟩, c2cube_v ⟨j.val + 1, by omega⟩]).flatten
  let Trem : List (ZMod3 2 2 2) :=
    ((List.finRange 7).map fun j ↦
      List.replicate (r j) (c2cube_v ⟨j.val + 1, by omega⟩)).flatten
  have hfin7 : List.finRange 7 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide
  have hPT : (Tblocks.flatten ++ Trem).Perm T := by
    rw [List.perm_iff_count]
    intro x
    rw [← c2cube_v_idx x]
    generalize c2cube_idx x = idx
    rcases idx with ⟨iv, hiv⟩
    simp only [Tblocks, Trem, hfin7, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, perm_replicate_singletons, perm_replicate_pairs,
      List.count_append, List.count_replicate, List.count_nil, Nat.add_zero]
    match iv with
    | 0 => simp [c2cube_v, c0]
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [c2cube_v, q, r]
      simp
      omega
  -- Count number of blocks: Tblocks.length >= 8.
  have hTblen : Tblocks.length ≥ 8 := by
    have hTlen : T.length = Tblocks.flatten.length + Trem.length := by
      have := hPT.length_eq; rw [List.length_append] at this; exact this.symm
    have hTlen_ge : T.length ≥ 22 := by simp [T]; exact hS
    have hflat_len : Tblocks.flatten.length + c0 = 2 * Tblocks.length := by
      simp only [Tblocks, hfin7, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, perm_replicate_singletons, perm_replicate_pairs,
        List.length_append, List.length_replicate, List.length_nil, Nat.add_zero]
      omega
    have hremlen : Trem.length =
        r ⟨0, by decide⟩ + r ⟨1, by decide⟩ + r ⟨2, by decide⟩ + r ⟨3, by decide⟩ +
        r ⟨4, by decide⟩ + r ⟨5, by decide⟩ + r ⟨6, by decide⟩ := by
      simp only [Trem, hfin7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.length_append, List.length_replicate, List.length_nil, Nat.add_zero]
      omega
    have hr_le : ∀ j : Fin 7, r j ≤ 1 := fun j ↦ by
      have := Nat.mod_lt (T.count (c2cube_v ⟨j.val + 1, by omega⟩)) (by decide : 0 < 2)
      change T.count (c2cube_v ⟨j.val + 1, by omega⟩) % 2 ≤ 1; omega
    have hr0 := hr_le ⟨0, by decide⟩
    have hr1 := hr_le ⟨1, by decide⟩
    have hr2 := hr_le ⟨2, by decide⟩
    have hr3 := hr_le ⟨3, by decide⟩
    have hr4 := hr_le ⟨4, by decide⟩
    have hr5 := hr_le ⟨5, by decide⟩
    have hr6 := hr_le ⟨6, by decide⟩
    omega
  -- Lift Tblocks to blocks Ws in S.
  rcases lift_blocks_map mod2_c4 hPT with ⟨Ws, hWslen, hWsmap, remS, hPS⟩
  have hWs_ok : ∀ W ∈ Ws, W ≠ [] ∧ W.length ≤ 2 ∧ mod2_c4 (sumList W) = AbGrp.zero := by
    intro W hW
    have hWmem : W.map mod2_c4 ∈ Tblocks := by rw [← hWsmap]; exact List.mem_map_of_mem hW
    simp only [Tblocks, hfin7, List.map_cons, List.map_nil, List.mem_append, List.mem_replicate,
      List.flatten_cons, List.flatten_nil, List.mem_nil_iff, or_false] at hWmem
    have hlen_and_sum : (W.map mod2_c4).length ≥ 1 ∧ (W.map mod2_c4).length ≤ 2 ∧
        sumList (W.map mod2_c4) = AbGrp.zero := by
      rcases hWmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        (rw [h]; exact ⟨by simp, by simp, by simp [sumList, AbGrp.add_zero, add_self_zmod3_2]; try rfl⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro hnil; simp [hnil] at hlen_and_sum
    · simpa using hlen_and_sum.2.1
    · rw [← sumList_map_mod2]; exact hlen_and_sum.2.2
  -- Map each W ∈ Ws to div2_c4 (sumList W) ∈ ZMod3 2 2 2 (at least 8 elements.)
  let sums2 : List (ZMod3 2 2 2) := Ws.map (fun W ↦ div2_c4 (sumList W))
  have hsums2_len : sums2.length ≥ 8 := by simp [sums2, hWslen, hTblen]
  rcases pigeonhole_c2_cube sums2 hsums2_len with h0 | ⟨v, hv⟩
  · -- Case 1: Some W ∈ Ws has div2_c4 (sumList W) = 0, hence sumList W = 0 and |W| <= 2 <= 4.
    rcases List.mem_map.mp h0 with ⟨W, hW, hW0⟩
    have ⟨hWne, hWlen, hWmod2⟩ := hWs_ok W hW
    have hWsum0 : sumList W = AbGrp.zero := by
      rw [← mul2_div2_c4 (sumList W) hWmod2, hW0, mul2_c2_zero]
    rcases List.append_of_mem hW with ⟨pre, post, hWs_eq⟩
    refine ⟨W, hWne, by omega, hWsum0, (pre ++ post).flatten ++ remS, ?_⟩
    have hflat : (W ++ (pre ++ post).flatten).Perm Ws.flatten := by
      simp only [hWs_eq, List.flatten_append, List.flatten_cons]
      rw [← List.append_assoc]
      have h1 := (List.perm_append_comm (l₁ := W) (l₂ := pre.flatten)).append_right post.flatten
      simpa [List.append_assoc] using h1
    rw [← List.append_assoc]
    exact (hflat.append_right remS).trans hPS
  · -- Case 2: Two distinct blocks W1, W2 in Ws have equal div2_c4 (sumList W_i) = v.
    have hex2 : ∀ (L : List (List (ZMod3 4 4 4))) (f : List (ZMod3 4 4 4) → ZMod3 2 2 2),
        (L.map f).count v ≥ 2 →
        ∃ (W1 W2 : List (ZMod3 4 4 4)) (rest : List (List (ZMod3 4 4 4))),
          f W1 = v ∧ f W2 = v ∧ (W1 :: W2 :: rest).Perm L := by
      intro L f hcnt
      induction L with
      | nil => simp at hcnt
      | cons W L' ih =>
        by_cases hW : f W = v
        · have hcnt' : (L'.map f).count v ≥ 1 := by
            rw [List.map_cons, List.count_cons] at hcnt
            simp only [hW, beq_self_eq_true, ↓reduceIte] at hcnt; omega
          have hmem : v ∈ L'.map f := List.count_pos_iff.mp (by omega)
          rcases List.mem_map.mp hmem with ⟨W2, hW2, hfW2⟩
          rcases List.append_of_mem hW2 with ⟨p1, p2, rfl⟩
          refine ⟨W, W2, p1 ++ p2, hW, hfW2, ?_⟩
          exact List.Perm.cons W List.perm_middle.symm
        · have hcnt' : (L'.map f).count v ≥ 2 := by
            rw [List.map_cons, List.count_cons] at hcnt
            have hbf : (f W == v) = false := beq_false_of_ne hW
            simp [hbf] at hcnt; omega
          rcases ih hcnt' with ⟨W1, W2, rest, h1, h2, hPL⟩
          refine ⟨W1, W2, W :: rest, h1, h2, ?_⟩
          have hstep : (W1 :: W2 :: W :: rest).Perm (W :: W1 :: W2 :: rest) := by
            have h1 := List.Perm.swap W W2 rest
            have h2 := List.Perm.cons W1 h1
            have h3 := List.Perm.swap W W1 (W2 :: rest)
            exact h2.trans h3
          exact hstep.trans (List.Perm.cons W hPL)
    rcases hex2 Ws (fun W ↦ div2_c4 (sumList W)) hv with ⟨W1, W2, rest, h1, h2, hPWs⟩
    have hW1mem : W1 ∈ Ws := hPWs.subset (List.mem_cons_self ..)
    have hW2mem : W2 ∈ Ws := hPWs.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ⟨hW1ne, hW1len, hW1mod2⟩ := hWs_ok W1 hW1mem
    have ⟨hW2ne, hW2len, hW2mod2⟩ := hWs_ok W2 hW2mem
    have hsum12 : sumList (W1 ++ W2) = AbGrp.zero := by
      rw [sumList_append, ← mul2_div2_c4 (sumList W1) hW1mod2, ← mul2_div2_c4 (sumList W2) hW2mod2,
          h1, h2, ← mul2_c2_add, add_self_zmod3_2, mul2_c2_zero]
    have hne12 : W1 ++ W2 ≠ [] := fun h ↦ hW1ne (List.append_eq_nil_iff.mp h).1
    refine ⟨W1 ++ W2, hne12, by simp; omega, hsum12, rest.flatten ++ remS, ?_⟩
    have hPflat : ((W1 ++ W2) ++ rest.flatten).Perm Ws.flatten := by
      have perm_flatten : ∀ {L1 L2 : List (List (ZMod3 4 4 4))}, L1.Perm L2 → L1.flatten.Perm L2.flatten := by
        intro L1 L2 hP; induction hP with
        | nil => exact List.Perm.refl []
        | cons x _ ih => exact List.Perm.append_left x ih
        | swap x y l =>
          simp only [List.flatten_cons, ← List.append_assoc]
          exact List.perm_append_comm.append_right l.flatten
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have := perm_flatten hPWs
      simpa [List.flatten_cons, List.append_assoc] using this
    rw [← List.append_assoc]
    exact (hPflat.append_right remS).trans hPS

/-- eta(C_4^3) = 22. Witness for the lower bound: the 7 nonzero elements of {0,1}^3, each 3 times,
    have no nonempty zero-sum subsequence of length at most 4. Every coordinate sum of such a
    subsequence lies in [0, 4] and must be 0 or 4; some coordinate sum is 4, so the subsequence has
    length 4 and all four terms share that coordinate; the other two coordinate sums are then 0 or 4,
    which forces four copies of one element, but each element occurs only 3 times. -/
theorem eta_c4_cube : IsEta (ZMod3 4 4 4) 4 22 := by
  refine ⟨eta_c4_cube_upper, ?_⟩
  let cube7 : List (ZMod3 4 4 4) :=
    [(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]
  let S : List (ZMod3 4 4 4) := cube7 ++ cube7 ++ cube7
  refine ⟨S, by decide, ?_⟩
  intro ⟨U, hUne, hUlen, hUsum, rem, hP⟩
  -- Every element of U lies in S, hence has coords in {0, 1} and is nonzero, and count <= 3.
  have hUmem : ∀ x ∈ U, x ∈ cube7 := by
    intro x hx
    have hxS : x ∈ S := hP.subset (List.mem_append_left _ hx)
    simp only [S, List.mem_append] at hxS
    rcases hxS with (h | h) | h <;> exact h
  have h01 : ∀ x ∈ U, x.1.val ≤ 1 ∧ x.2.1.val ≤ 1 ∧ x.2.2.val ≤ 1 ∧
      x.1.val + x.2.1.val + x.2.2.val ≥ 1 := by
    intro x hx
    have hx7 := hUmem x hx
    simp only [cube7, List.mem_cons, List.not_mem_nil, or_false] at hx7
    rcases hx7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw_le_len : ∀ (L : List (ZMod3 4 4 4)), (∀ x ∈ L, x.1.val ≤ 1 ∧ x.2.1.val ≤ 1 ∧ x.2.2.val ≤ 1) →
      w1 L ≤ L.length ∧ w2 L ≤ L.length ∧ w3 L ≤ L.length := by
    intro L hL; induction L with
    | nil => simp [w1, w2, w3]
    | cons x xs ih =>
      have hx := hL x (List.mem_cons_self ..)
      have hxs := ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
      simp [w1, w2, w3]; omega
  have ⟨hw1le, hw2le, hw3le⟩ := hw_le_len U (fun x hx ↦ let h := h01 x hx; ⟨h.1, h.2.1, h.2.2.1⟩)
  have hw1mod : w1 U % 4 = 0 := by have := sumList_mod_w1 U; rw [hUsum] at this; exact this.symm
  have hw2mod : w2 U % 4 = 0 := by have := sumList_mod_w2 U; rw [hUsum] at this; exact this.symm
  have hw3mod : w3 U % 4 = 0 := by have := sumList_mod_w3 U; rw [hUsum] at this; exact this.symm
  -- Since w1, w2, w3 <= |U| <= 4 and all are 0 mod 4, each is 0 or 4.
  -- And since U ≠ [] and every element has x1 + x2 + x3 >= 1, w1 U + w2 U + w3 U >= 1,
  -- so at least one of w1 U, w2 U, w3 U equals 4, which forces |U| = 4.
  have hw_pos : w1 U + w2 U + w3 U ≥ 1 := by
    match U with
    | [] => exact absurd rfl hUne
    | x :: xs =>
      have hx := (h01 x (List.mem_cons_self ..)).2.2.2
      simp [w1, w2, w3]; omega
  have hUlen4 : U.length = 4 := by omega
  have h04_1 : w1 U = 0 ∨ w1 U = 4 := by omega
  have h04_2 : w2 U = 0 ∨ w2 U = 4 := by omega
  have h04_3 : w3 U = 0 ∨ w3 U = 4 := by omega
  -- If w_k U = 0, every element of U has coord k = 0; if w_k U = 4 = |U|, every element has coord k = 1.
  have all_eq_one_1 : w1 U = U.length → ∀ x ∈ U, x.1.val = 1 := by
    intro h; have hsub : ∀ x ∈ U, x.1.val ≤ 1 := fun x hx ↦ (h01 x hx).1
    clear hw1le hw2le hw3le hw1mod hw2mod hw3mod hw_pos hUlen4 h04_1 h04_2 h04_3 h01 hUmem hP hUsum hUlen hUne
    induction U with
    | nil => intro _ hx; nomatch hx
    | cons x xs ih =>
      have hx := hsub x (List.mem_cons_self ..)
      have hxs : w1 xs ≤ xs.length := by
        clear h ih
        induction xs with
        | nil => simp [w1]
        | cons y ys ihy =>
          have hy := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hys := ihy (fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx
            · exact hsub z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz')))
          simp [w1] at hys ⊢; omega
      simp [w1] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact ih (by omega) (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) y hy'
  have all_eq_one_2 : w2 U = U.length → ∀ x ∈ U, x.2.1.val = 1 := by
    intro h; have hsub : ∀ x ∈ U, x.2.1.val ≤ 1 := fun x hx ↦ (h01 x hx).2.1
    clear hw1le hw2le hw3le hw1mod hw2mod hw3mod hw_pos hUlen4 h04_1 h04_2 h04_3 h01 hUmem hP hUsum hUlen hUne all_eq_one_1
    induction U with
    | nil => intro _ hx; nomatch hx
    | cons x xs ih =>
      have hx := hsub x (List.mem_cons_self ..)
      have hxs : w2 xs ≤ xs.length := by
        clear h ih
        induction xs with
        | nil => simp [w2]
        | cons y ys ihy =>
          have hy := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hys := ihy (fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx
            · exact hsub z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz')))
          simp [w2] at hys ⊢; omega
      simp [w2] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact ih (by omega) (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) y hy'
  have all_eq_one_3 : w3 U = U.length → ∀ x ∈ U, x.2.2.val = 1 := by
    intro h; have hsub : ∀ x ∈ U, x.2.2.val ≤ 1 := fun x hx ↦ (h01 x hx).2.2.1
    clear hw1le hw2le hw3le hw1mod hw2mod hw3mod hw_pos hUlen4 h04_1 h04_2 h04_3 h01 hUmem hP hUsum hUlen hUne all_eq_one_1 all_eq_one_2
    induction U with
    | nil => intro _ hx; nomatch hx
    | cons x xs ih =>
      have hx := hsub x (List.mem_cons_self ..)
      have hxs : w3 xs ≤ xs.length := by
        clear h ih
        induction xs with
        | nil => simp [w3]
        | cons y ys ihy =>
          have hy := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hys := ihy (fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx
            · exact hsub z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz')))
          simp [w3] at hys ⊢; omega
      simp [w3] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact ih (by omega) (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) y hy'
  -- Therefore all 4 elements of U are EQUAL to a single element g.
  let a : Fin 4 := if w1 U = 0 then 0 else 1
  let b : Fin 4 := if w2 U = 0 then 0 else 1
  let c : Fin 4 := if w3 U = 0 then 0 else 1
  let g : ZMod3 4 4 4 := (a, b, c)
  have hall_g : ∀ x ∈ U, x = g := by
    intro x hx
    apply Prod.ext
    · apply Fin.ext
      rcases h04_1 with h | h
      · have : x.1.val = 0 := all_w1_zero h x hx; simp only [g, a, h, ↓reduceIte]; exact this
      · have : x.1.val = 1 := all_eq_one_1 (by omega) x hx; simp only [g, a, h]; exact this
    · apply Prod.ext
      · apply Fin.ext
        rcases h04_2 with h | h
        · have : x.2.1.val = 0 := all_w2_zero h x hx; simp only [g, b, h, ↓reduceIte]; exact this
        · have : x.2.1.val = 1 := all_eq_one_2 (by omega) x hx; simp only [g, b, h]; exact this
      · apply Fin.ext
        rcases h04_3 with h | h
        · have : x.2.2.val = 0 := all_w3_zero h x hx; simp only [g, c, h, ↓reduceIte]; exact this
        · have : x.2.2.val = 1 := all_eq_one_3 (by omega) x hx; simp only [g, c, h]; exact this
  have hcntU : U.count g = 4 := by
    have hcnt_eq : ∀ (L : List (ZMod3 4 4 4)), (∀ x ∈ L, x = g) → L.count g = L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x xs ih =>
        have hxg := hL x (List.mem_cons_self ..)
        subst hxg
        simp [List.count_cons_self, ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))]
    rw [hcnt_eq U hall_g, hUlen4]
  have hcntS : S.count g ≤ 3 := by
    have hall3 : ∀ x1 x2 x3 : Fin 4, S.count (x1, x2, x3) ≤ 3 := by decide
    exact hall3 a b c
  have hle : U.count g ≤ S.count g := by
    have hPcnt := hP.count_eq g
    rw [List.count_append] at hPcnt
    omega
  omega

/-! ### Olson's 1969 Theorem: D_1(C_4^3) = 10 via F_2[u,v,w]/(u^4,v^4,w^4) -/

/-- Polynomials in F_2[u, v, w] / (u^4, v^4, w^4), stored as Bool coefficient tables. -/
private abbrev Poly4 := Fin 4 → Fin 4 → Fin 4 → Bool

private def polyZero : Poly4 := fun _ _ _ ↦ false
private def polyOne : Poly4 := fun a b c ↦ a.val == 0 && b.val == 0 && c.val == 0
private def polyAdd (P Q : Poly4) : Poly4 := fun a b c ↦ xor (P a b c) (Q a b c)

private def xorRange (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => xor (xorRange k f) (f k)

private theorem xorRange_false (n : Nat) (f : Nat → Bool) (hf : ∀ i < n, f i = false) :
    xorRange n f = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [xorRange, ih (fun i hi ↦ hf i (by omega)), hf k (by omega)]

private theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i ↦ xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih]
    cases xorRange k f <;> cases xorRange k g <;> cases f k <;> cases g k <;> rfl

/-- Multiplication in F_2[u, v, w] / (u^4, v^4, w^4). -/
private def polyMul (P Q : Poly4) : Poly4 :=
  fun a b c ↦
    xorRange (a.val + 1) fun a1 ↦
      xorRange (b.val + 1) fun b1 ↦
        xorRange (c.val + 1) fun c1 ↦
          if h : a1 < 4 ∧ b1 < 4 ∧ c1 < 4 then
            P ⟨a1, h.1⟩ ⟨b1, h.2.1⟩ ⟨c1, h.2.2⟩ &&
            Q ⟨a.val - a1, by omega⟩ ⟨b.val - b1, by omega⟩ ⟨c.val - c1, by omega⟩
          else false

private def polyDegGe (P : Poly4) (d : Nat) : Prop :=
  ∀ a b c : Fin 4, a.val + b.val + c.val < d → P a b c = false

private theorem polyDegGe_mul {P Q : Poly4} {d1 d2 : Nat}
    (hP : polyDegGe P d1) (hQ : polyDegGe Q d2) :
    polyDegGe (polyMul P Q) (d1 + d2) := by
  intro a b c habc
  simp only [polyMul]
  apply xorRange_false; intro a1 ha1
  apply xorRange_false; intro b1 hb1
  apply xorRange_false; intro c1 hc1
  split
  · rename_i h
    by_cases h1 : a1 + b1 + c1 < d1
    · rw [hP ⟨a1, h.1⟩ ⟨b1, h.2.1⟩ ⟨c1, h.2.2⟩ h1]; rfl
    · have h2 : (a.val - a1) + (b.val - b1) + (c.val - c1) < d2 := by omega
      rw [hQ ⟨a.val - a1, by omega⟩ ⟨b.val - b1, by omega⟩ ⟨c.val - c1, by omega⟩ h2]
      simp
  · rfl

private theorem polyDegGe_ten (P : Poly4) (h : polyDegGe P 10) : P = polyZero := by
  funext a b c
  exact h a b c (by have := a.isLt; have := b.isLt; have := c.isLt; omega)

private theorem xorRange_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i < n, f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xorRange, ih (fun i hi ↦ h i (by omega)), h k (by omega)]

private theorem xorRange3_xor (na nb nc : Nat) (f g : Nat → Nat → Nat → Bool) :
    (xorRange na fun a ↦ xorRange nb fun b ↦ xorRange nc fun c ↦ xor (f a b c) (g a b c)) =
    xor (xorRange na fun a ↦ xorRange nb fun b ↦ xorRange nc fun c ↦ f a b c)
        (xorRange na fun a ↦ xorRange nb fun b ↦ xorRange nc fun c ↦ g a b c) := by
  have h1 : (fun a ↦ xorRange nb fun b ↦ xorRange nc fun c ↦ xor (f a b c) (g a b c)) =
      (fun a ↦ xor (xorRange nb fun b ↦ xorRange nc fun c ↦ f a b c)
                   (xorRange nb fun b ↦ xorRange nc fun c ↦ g a b c)) := by
    funext a
    have h2 : (fun b ↦ xorRange nc fun c ↦ xor (f a b c) (g a b c)) =
        (fun b ↦ xor (xorRange nc fun c ↦ f a b c) (xorRange nc fun c ↦ g a b c)) := by
      funext b; exact xorRange_xor nc (f a b) (g a b)
    rw [h2, xorRange_xor]
  rw [h1, xorRange_xor]

private theorem polyMul_add_right (P Q R : Poly4) :
    polyMul P (polyAdd Q R) = polyAdd (polyMul P Q) (polyMul P R) := by
  funext a b c
  simp only [polyMul, polyAdd]
  rw [← xorRange3_xor]
  apply xorRange_congr; intro a1 _; apply xorRange_congr; intro b1 _; apply xorRange_congr; intro c1 _
  split
  · cases P _ _ _ <;> cases Q _ _ _ <;> cases R _ _ _ <;> rfl
  · rfl

private theorem polyMul_one_left (P : Poly4) : polyMul polyOne P = P := by
  funext a b c
  simp only [polyMul, polyOne]
  have hzero : ∀ (k : Nat) (f : Nat → Bool), (∀ i, 0 < i → i < k + 1 → f i = false) →
      xorRange (k + 1) f = f 0 := by
    intro k f hf; induction k with
    | zero => simp [xorRange]
    | succ k ih =>
      change xor (xorRange (k + 1) f) (f (k + 1)) = f 0
      rw [ih (fun i h1 h2 ↦ hf i h1 (by omega)), hf (k + 1) (by omega) (by omega), Bool.xor_false]
  rw [hzero a.val _ (fun i hi _ ↦ by
    apply xorRange_false; intro b1 _; apply xorRange_false; intro c1 _
    split
    · have hne : (i == 0) = false := by
        cases i with | zero => omega | succ _ => rfl
      simp [hne]
    · rfl)]
  rw [hzero b.val _ (fun i hi _ ↦ by
    apply xorRange_false; intro c1 _
    split
    · have hne : (i == 0) = false := by
        cases i with | zero => omega | succ _ => rfl
      simp [hne]
    · rfl)]
  rw [hzero c.val _ (fun i hi _ ↦ by
    split
    · have hne : (i == 0) = false := by
        cases i with | zero => omega | succ _ => rfl
      simp [hne]
    · rfl)]
  simp

private def binomMod2 (n k : Nat) : Bool :=
  match n, k with
  | 0, 0 => true
  | 1, 0 => true | 1, 1 => true
  | 2, 0 => true | 2, 2 => true
  | 3, 0 => true | 3, 1 => true | 3, 2 => true | 3, 3 => true
  | _, _ => false

/-- Group-ring embedding C_4^3 → F_2[u,v,w]/(u^4,v^4,w^4):
    (x, y, z) ↦ (1 + u)^x (1 + v)^y (1 + w)^z. -/
private def evalGrp (g : ZMod3 4 4 4) : Poly4 :=
  fun a b c ↦ binomMod2 g.1.val a.val && binomMod2 g.2.1.val b.val && binomMod2 g.2.2.val c.val

private theorem evalGrp_zero : evalGrp AbGrp.zero = polyOne := by
  funext a b c; revert a b c; decide

private theorem evalGrp_add (g k : ZMod3 4 4 4) :
    polyMul (evalGrp g) (evalGrp k) = evalGrp (AbGrp.add g k) := by
  funext a b c
  have h1d : ∀ x y a : Fin 4,
      xorRange (a.val + 1) (fun a1 ↦ binomMod2 x.val a1 && binomMod2 y.val (a.val - a1)) =
      binomMod2 ((x.val + y.val) % 4) a.val := by decide
  have hfactor : ∀ (n : Nat) (flag : Bool) (f : Nat → Bool),
      xorRange n (fun i ↦ flag && f i) = (flag && xorRange n f) := by
    intro n flag f; induction n with
    | zero => cases flag <;> rfl
    | succ m ih =>
      simp only [xorRange, ih]
      cases flag <;> cases xorRange m f <;> cases f m <;> rfl
  simp only [polyMul, evalGrp]
  have hinner : ∀ a1 < a.val + 1,
      (xorRange (b.val + 1) (fun b1 ↦ xorRange (c.val + 1) fun c1 ↦
        if h : a1 < 4 ∧ b1 < 4 ∧ c1 < 4 then
          (binomMod2 g.1.val a1 && binomMod2 g.2.1.val b1 && binomMod2 g.2.2.val c1) &&
          (binomMod2 k.1.val (a.val - a1) && binomMod2 k.2.1.val (b.val - b1) && binomMod2 k.2.2.val (c.val - c1))
        else false)) =
      ((binomMod2 g.1.val a1 && binomMod2 k.1.val (a.val - a1)) &&
       (binomMod2 ((g.2.1.val + k.2.1.val) % 4) b.val && binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val)) := by
    intro a1 ha1
    have ha1_4 : a1 < 4 := by have := a.isLt; omega
    have hstepB : ∀ b1 < b.val + 1,
        (xorRange (c.val + 1) (fun c1 ↦
          if h : a1 < 4 ∧ b1 < 4 ∧ c1 < 4 then
            (binomMod2 g.1.val a1 && binomMod2 g.2.1.val b1 && binomMod2 g.2.2.val c1) &&
            (binomMod2 k.1.val (a.val - a1) && binomMod2 k.2.1.val (b.val - b1) && binomMod2 k.2.2.val (c.val - c1))
          else false)) =
        (((binomMod2 g.1.val a1 && binomMod2 k.1.val (a.val - a1)) &&
          (binomMod2 g.2.1.val b1 && binomMod2 k.2.1.val (b.val - b1))) &&
         binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val) := by
      intro b1 hb1
      have hb1_4 : b1 < 4 := by have := b.isLt; omega
      rw [xorRange_congr (g := fun c1 ↦
          ((binomMod2 g.1.val a1 && binomMod2 k.1.val (a.val - a1)) &&
           (binomMod2 g.2.1.val b1 && binomMod2 k.2.1.val (b.val - b1))) &&
          (binomMod2 g.2.2.val c1 && binomMod2 k.2.2.val (c.val - c1))) (by
        intro c1 hc1
        have hc1_4 : c1 < 4 := by have := c.isLt; omega
        simp only [ha1_4, hb1_4, hc1_4, and_self, ↓reduceDIte]
        cases binomMod2 g.1.val a1 <;> cases binomMod2 g.2.1.val b1 <;> cases binomMod2 g.2.2.val c1 <;>
        cases binomMod2 k.1.val (a.val - a1) <;> cases binomMod2 k.2.1.val (b.val - b1) <;>
        cases binomMod2 k.2.2.val (c.val - c1) <;> rfl)]
      rw [hfactor, h1d g.2.2 k.2.2 c]
    rw [xorRange_congr (g := fun b1 ↦
        ((binomMod2 g.1.val a1 && binomMod2 k.1.val (a.val - a1)) &&
         binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val) &&
        (binomMod2 g.2.1.val b1 && binomMod2 k.2.1.val (b.val - b1))) (by
      intro b1 hb1
      rw [hstepB b1 hb1]
      cases binomMod2 g.1.val a1 <;> cases binomMod2 k.1.val (a.val - a1) <;>
      cases binomMod2 g.2.1.val b1 <;> cases binomMod2 k.2.1.val (b.val - b1) <;>
      cases binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val <;> rfl)]
    rw [hfactor, h1d g.2.1 k.2.1 b]
    cases binomMod2 g.1.val a1 <;> cases binomMod2 k.1.val (a.val - a1) <;>
    cases binomMod2 ((g.2.1.val + k.2.1.val) % 4) b.val <;>
    cases binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val <;> rfl
  rw [xorRange_congr (g := fun a1 ↦
      (binomMod2 ((g.2.1.val + k.2.1.val) % 4) b.val && binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val) &&
      (binomMod2 g.1.val a1 && binomMod2 k.1.val (a.val - a1))) (by
    intro a1 ha1
    rw [hinner a1 ha1]
    exact Bool.and_comm _ _)]
  rw [hfactor, h1d g.1 k.1 a]
  change ((binomMod2 ((g.2.1.val + k.2.1.val) % 4) b.val && binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val) &&
      binomMod2 ((g.1.val + k.1.val) % 4) a.val) =
    ((binomMod2 ((g.1.val + k.1.val) % 4) a.val && binomMod2 ((g.2.1.val + k.2.1.val) % 4) b.val) &&
      binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val)
  cases binomMod2 ((g.1.val + k.1.val) % 4) a.val <;>
  cases binomMod2 ((g.2.1.val + k.2.1.val) % 4) b.val <;>
  cases binomMod2 ((g.2.2.val + k.2.2.val) % 4) c.val <;> rfl

/-- Evaluation at (u, v, w) = (1, 1, 1) in F_2: linear functional with evalAtOne (evalGrp g) = (g == 0). -/
private def evalAtOne (P : Poly4) : Bool :=
  xorRange 4 fun a ↦ xorRange 4 fun b ↦ xorRange 4 fun c ↦
    if h : a < 4 ∧ b < 4 ∧ c < 4 then P ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2⟩ else false

private theorem evalAtOne_zero : evalAtOne polyZero = false := by decide

private theorem evalAtOne_add (P Q : Poly4) :
    evalAtOne (polyAdd P Q) = xor (evalAtOne P) (evalAtOne Q) := by
  simp only [evalAtOne, polyAdd]
  rw [← xorRange3_xor]
  apply xorRange_congr; intro a _; apply xorRange_congr; intro b _; apply xorRange_congr; intro c _
  split <;> rfl

private theorem evalAtOne_evalGrp (g : ZMod3 4 4 4) :
    evalAtOne (evalGrp g) = (g == AbGrp.zero) := by
  rcases g with ⟨g1, g2, g3⟩; revert g1 g2 g3; decide

private def olsonProd : List (ZMod3 4 4 4) → Poly4
  | [] => polyOne
  | g :: gs => polyMul (polyAdd polyOne (evalGrp g)) (olsonProd gs)

private theorem olsonProd_deg (S : List (ZMod3 4 4 4)) : polyDegGe (olsonProd S) S.length := by
  induction S with
  | nil =>
    intro a b c h; simp at h
  | cons g gs ih =>
    have h1 : polyDegGe (polyAdd polyOne (evalGrp g)) 1 := by
      intro a b c habc
      have ha : a.val = 0 := by omega
      have hb : b.val = 0 := by omega
      have hc : c.val = 0 := by omega
      have h0 : ∀ x : Fin 4, binomMod2 x.val 0 = true := by decide
      simp [polyAdd, polyOne, evalGrp, ha, hb, hc, h0]
    simpa [olsonProd, List.length_cons, Nat.add_comm] using polyDegGe_mul h1 ih

/-- Expansion of ∏_{g ∈ S} (1 + evalGrp g) as the sum of evalGrp(sumList U) over all sublists U of S. -/
private def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => allSublists xs ++ (allSublists xs).map (x :: ·)

private def sumPoly : List Poly4 → Poly4
  | [] => polyZero
  | P :: Ps => polyAdd P (sumPoly Ps)

private theorem sumPoly_append (As Bs : List Poly4) :
    sumPoly (As ++ Bs) = polyAdd (sumPoly As) (sumPoly Bs) := by
  induction As with
  | nil => funext a b c; simp [sumPoly, polyAdd, polyZero]
  | cons P Ps ih =>
    funext a b c
    simp only [List.cons_append, sumPoly, ih, polyAdd]
    cases P a b c <;> cases sumPoly Ps a b c <;> cases sumPoly Bs a b c <;> rfl

private theorem polyMul_sumPoly (Q : Poly4) (Ps : List Poly4) :
    polyMul Q (sumPoly Ps) = sumPoly (Ps.map (polyMul Q)) := by
  induction Ps with
  | nil =>
    funext a b c; simp only [sumPoly, List.map_nil, polyMul, polyZero]
    apply xorRange_false; intro _ _; apply xorRange_false; intro _ _; apply xorRange_false; intro _ _
    split <;> simp
  | cons P Ps ih =>
    simp only [sumPoly, List.map_cons, polyMul_add_right, ih]

private theorem olsonProd_eq_sumSublists (S : List (ZMod3 4 4 4)) :
    olsonProd S = sumPoly ((allSublists S).map (fun U ↦ evalGrp (sumList U))) := by
  induction S with
  | nil =>
    funext a b c
    simp only [olsonProd, allSublists, List.map_cons, List.map_nil, sumPoly, sumList_nil,
      evalGrp_zero, polyAdd, polyZero, Bool.xor_false]
  | cons g gs ih =>
    simp only [olsonProd, allSublists, List.map_append, sumPoly_append, ih]
    have hdist : ∀ Q R X : Poly4, polyMul (polyAdd Q R) X = polyAdd (polyMul Q X) (polyMul R X) := by
      intro Q R X; funext a b c; simp only [polyMul, polyAdd]
      rw [← xorRange3_xor]
      apply xorRange_congr; intro a1 _; apply xorRange_congr; intro b1 _; apply xorRange_congr; intro c1 _
      split
      · cases Q _ _ _ <;> cases R _ _ _ <;> cases X _ _ _ <;> rfl
      · rfl
    rw [hdist, polyMul_one_left, polyMul_sumPoly, List.map_map, List.map_map]
    congr 1
    apply congrArg sumPoly
    apply List.map_congr_left
    intro U _
    exact evalGrp_add g (sumList U)

private theorem allSublists_perm_complement :
    ∀ (S : List (ZMod3 4 4 4)) (U : List (ZMod3 4 4 4)),
      U ∈ allSublists S → ∃ rem : List (ZMod3 4 4 4), (U ++ rem).Perm S := by
  intro S
  induction S with
  | nil =>
    intro U hU
    simp only [allSublists, List.mem_singleton] at hU
    subst hU
    exact ⟨[], List.Perm.refl []⟩
  | cons x xs ih =>
    intro U hU
    simp only [allSublists, List.mem_append, List.mem_map] at hU
    rcases hU with hU' | ⟨V, hV, rfl⟩
    · rcases ih U hU' with ⟨rem, hP⟩
      exact ⟨x :: rem, List.perm_middle.trans (List.Perm.cons x hP)⟩
    · rcases ih V hV with ⟨rem, hP⟩
      exact ⟨rem, List.Perm.cons x hP⟩

private theorem allSublists_head_nil (S : List (ZMod3 4 4 4)) :
    ∃ rest : List (List (ZMod3 4 4 4)), allSublists S = [] :: rest ∧ ∀ U ∈ rest, U ≠ [] := by
  induction S with
  | nil => exact ⟨[], rfl, fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    rcases ih with ⟨rest, hEq, hne⟩
    refine ⟨rest ++ (allSublists xs).map (x :: ·), ?_, ?_⟩
    · simp [allSublists, hEq]
    · intro U hU
      rcases List.mem_append.mp hU with h1 | h2
      · exact hne U h1
      · rcases List.mem_map.mp h2 with ⟨V, _, rfl⟩
        simp

private theorem evalAtOne_sumPoly_false_of_all_false (Ps : List Poly4)
    (h : ∀ P ∈ Ps, evalAtOne P = false) : evalAtOne (sumPoly Ps) = false := by
  induction Ps with
  | nil => exact evalAtOne_zero
  | cons P Ps ih =>
    rw [sumPoly, evalAtOne_add, h P (List.mem_cons_self ..),
        ih (fun Q hQ ↦ h Q (List.mem_cons_of_mem _ hQ))]
    rfl

/-- Olson's 1969 Theorem for C_4^3: D_1(C_4^3) <= 10. -/
theorem d1_c4_cube_upper :
    ∀ S : List (ZMod3 4 4 4), S.length ≥ 10 → HasKDisjointZeroSums S 1 := by
  intro S hS
  have hprod0 : olsonProd S = polyZero := by
    apply polyDegGe_ten
    intro a b c habc
    exact olsonProd_deg S a b c (by omega)
  rw [olsonProd_eq_sumSublists] at hprod0
  rcases allSublists_head_nil S with ⟨rest, hhead, hrest_ne⟩
  rw [hhead, List.map_cons, sumPoly] at hprod0
  have hev0 : evalAtOne (polyAdd (evalGrp (sumList [])) (sumPoly (rest.map (fun U ↦ evalGrp (sumList U))))) = false := by
    rw [hprod0, evalAtOne_zero]
  rw [evalAtOne_add, sumList_nil, evalAtOne_evalGrp] at hev0
  simp only [beq_self_eq_true, Bool.true_xor] at hev0
  -- Hence evalAtOne (sumPoly (rest.map ..)) = true.
  have hrest_true : evalAtOne (sumPoly (rest.map (fun U ↦ evalGrp (sumList U)))) = true := by
    cases h : evalAtOne (sumPoly (rest.map (fun U ↦ evalGrp (sumList U)))) <;> simp [h] at hev0 ⊢
  -- Therefore some U ∈ rest has evalAtOne (evalGrp (sumList U)) = true, i.e., sumList U = 0.
  have hex : ∃ U ∈ rest, sumList U = AbGrp.zero := by
    have hcontra : ∀ (L : List (List (ZMod3 4 4 4))),
        evalAtOne (sumPoly (L.map (fun U ↦ evalGrp (sumList U)))) = true →
        ∃ U ∈ L, sumList U = AbGrp.zero := by
      intro L
      induction L with
      | nil => intro h; rw [List.map_nil, sumPoly, evalAtOne_zero] at h; exact absurd h (by decide)
      | cons U Us ih =>
        intro h
        rw [List.map_cons, sumPoly, evalAtOne_add, evalAtOne_evalGrp] at h
        by_cases hU0 : sumList U = AbGrp.zero
        · exact ⟨U, List.mem_cons_self .., hU0⟩
        · have hb : (sumList U == AbGrp.zero) = false := beq_false_of_ne hU0
          rw [hb, Bool.false_xor] at h
          rcases ih h with ⟨V, hV, hV0⟩
          exact ⟨V, List.mem_cons_of_mem _ hV, hV0⟩
    exact hcontra rest hrest_true
  rcases hex with ⟨U, hUrest, hUsum⟩
  have hUmem : U ∈ allSublists S := by rw [hhead]; exact List.mem_cons_of_mem _ hUrest
  rcases allSublists_perm_complement S U hUmem with ⟨rem, hP⟩
  exact ⟨[U], rfl, (fun V hV ↦ by
    simp only [List.mem_singleton] at hV; subst hV; exact ⟨hrest_ne V hUrest, hUsum⟩),
    rem, by simpa using hP⟩

/-- Exact classical Davenport constant: D_1(C_4^3) = 10. -/
theorem davenport_1_c4_cube : IsDavenportK (ZMod3 4 4 4) 1 10 := by
  refine ⟨d1_c4_cube_upper, ?_⟩
  let e1 : ZMod3 4 4 4 := (1, 0, 0)
  let e2 : ZMod3 4 4 4 := (0, 1, 0)
  let e3 : ZMod3 4 4 4 := (0, 0, 1)
  let S : List (ZMod3 4 4 4) := List.replicate 3 e1 ++ List.replicate 3 e2 ++ List.replicate 3 e3
  refine ⟨S, by decide, ?_⟩
  intro ⟨Us, hUslen, hUsok, rem, hP⟩
  match Us with
  | [U] =>
    have ⟨hUne, hUsum⟩ := hUsok U (List.mem_cons_self ..)
    have hw1S : w1 S = 3 := by decide
    have hw2S : w2 S = 3 := by decide
    have hw3S : w3 S = 3 := by decide
    have hP1 := w1_perm hP; rw [List.flatten_singleton, w1_append] at hP1
    have hP2 := w2_perm hP; rw [List.flatten_singleton, w2_append] at hP2
    have hP3 := w3_perm hP; rw [List.flatten_singleton, w3_append] at hP3
    have hm1 : w1 U % 4 = 0 := by have := sumList_mod_w1 U; rw [hUsum] at this; exact this.symm
    have hm2 : w2 U % 4 = 0 := by have := sumList_mod_w2 U; rw [hUsum] at this; exact this.symm
    have hm3 : w3 U % 4 = 0 := by have := sumList_mod_w3 U; rw [hUsum] at this; exact this.symm
    have hz1 : w1 U = 0 := by omega
    have hz2 : w2 U = 0 := by omega
    have hz3 : w3 U = 0 := by omega
    match U with
    | [] => exact absurd rfl hUne
    | x :: xs =>
      have hxS : x ∈ S := hP.subset (List.mem_append_left _ (List.mem_cons_self ..))
      have hxyz := w_eq_zero_of_all_zero (x :: xs) hz1 hz2 hz3 x (List.mem_cons_self ..)
      simp only [S, List.mem_append, List.mem_replicate] at hxS
      rcases hxS with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
        (simp [e1, e2, e3] at hxyz)
  | [] => simp at hUslen
  | _ :: _ :: _ => simp at hUslen

/-! ## Section 6: Fano-Plane Obstruction Proof of D_2(C_4^3) = 16 and D_3(C_4^3) = 20 -/

private def v7 (j : Fin 7) : ZMod3 2 2 2 := c2cube_v ⟨j.val + 1, by omega⟩

private theorem v7_ne_zero (j : Fin 7) : v7 j ≠ AbGrp.zero := by revert j; decide

private theorem v7_inj {i j : Fin 7} (h : v7 i = v7 j) : i = j := by
  have hall : ∀ a b : Fin 7, v7 a = v7 b → a = b := by decide
  exact hall i j h

private def v7_of_nz (x : ZMod3 2 2 2) : Fin 7 :=
  ⟨if (c2cube_idx x).val = 0 then 0 else (c2cube_idx x).val - 1, by
    have := (c2cube_idx x).isLt; split <;> omega⟩

private theorem v7_of_nz_spec {x : ZMod3 2 2 2} (hx : x ≠ AbGrp.zero) :
    v7 (v7_of_nz x) = x := by
  have hall : ∀ i : Fin 8, c2cube_v i ≠ AbGrp.zero → v7 (v7_of_nz (c2cube_v i)) = c2cube_v i := by
    decide
  rw [← c2cube_v_idx x] at hx ⊢
  exact hall (c2cube_idx x) hx

private theorem div2_add_of_mod2_zero {x y : ZMod3 4 4 4}
    (hx : mod2_c4 x = AbGrp.zero) (hy : mod2_c4 y = AbGrp.zero) :
    div2_c4 (AbGrp.add x y) = AbGrp.add (div2_c4 x) (div2_c4 y) := by
  rcases x with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
  rcases y with ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩⟩
  have hx1m : x1 % 2 = 0 := congrArg (fun p ↦ p.1.val) hx
  have hx2m : x2 % 2 = 0 := congrArg (fun p ↦ p.2.1.val) hx
  have hx3m : x3 % 2 = 0 := congrArg (fun p ↦ p.2.2.val) hx
  have hy1m : y1 % 2 = 0 := congrArg (fun p ↦ p.1.val) hy
  have hy2m : y2 % 2 = 0 := congrArg (fun p ↦ p.2.1.val) hy
  have hy3m : y3 % 2 = 0 := congrArg (fun p ↦ p.2.2.val) hy
  apply Prod.ext
  · apply Fin.ext; change ((x1 + y1) % 4) / 2 = (x1 / 2 + y1 / 2) % 2; omega
  · apply Prod.ext
    · apply Fin.ext; change ((x2 + y2) % 4) / 2 = (x2 / 2 + y2 / 2) % 2; omega
    · apply Fin.ext; change ((x3 + y3) % 4) / 2 = (x3 / 2 + y3 / 2) % 2; omega

private theorem div2_double_eq_mod2 (x : ZMod3 4 4 4) :
    div2_c4 (AbGrp.add x x) = mod2_c4 x := by
  rcases x with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
  apply Prod.ext
  · apply Fin.ext; change ((x1 + x1) % 4) / 2 = x1 % 2; omega
  · apply Prod.ext
    · apply Fin.ext; change ((x2 + x2) % 4) / 2 = x2 % 2; omega
    · apply Fin.ext; change ((x3 + x3) % 4) / 2 = x3 % 2; omega

/-- The 7 lines of the Fano plane PG(2, 2) indexed by Fin 7. -/
private def fanoLine (l : Fin 7) : List (Fin 7) :=
  match l.val with
  | 0 => [0, 1, 2]
  | 1 => [0, 3, 4]
  | 2 => [0, 5, 6]
  | 3 => [1, 3, 5]
  | 4 => [1, 4, 6]
  | 5 => [2, 3, 6]
  | _ => [2, 4, 5]

/-- The 4-element complement (affine plane / quad) of each Fano line. -/
private def fanoQuad (l : Fin 7) : List (Fin 7) :=
  match l.val with
  | 0 => [3, 4, 5, 6]
  | 1 => [1, 2, 5, 6]
  | 2 => [1, 2, 3, 4]
  | 3 => [0, 2, 4, 6]
  | 4 => [0, 2, 3, 5]
  | 5 => [0, 1, 4, 5]
  | _ => [0, 1, 3, 6]

/-- The 3 Fano lines through a point p (PG(2, 2) is self-dual). -/
private def linesThrough (p : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  match p.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 3, 4)
  | 2 => (0, 5, 6)
  | 3 => (1, 3, 5)
  | 4 => (1, 4, 6)
  | 5 => (2, 3, 6)
  | _ => (2, 4, 5)

/-- Unique intersection point of two distinct Fano lines. -/
private def lineInter (l1 l2 : Fin 7) : Fin 7 :=
  match (fanoLine l1).find? (fun p ↦ p ∈ fanoLine l2) with
  | some p => p
  | none => 0

private def all7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

private theorem fanoLine_sum_zero : ∀ l : Fin 7, sumList ((fanoLine l).map v7) = AbGrp.zero := by
  decide

private theorem fanoQuad_sum_zero : ∀ l : Fin 7, sumList ((fanoQuad l).map v7) = AbGrp.zero := by
  decide

private theorem fanoLine_quad_perm (l : Fin 7) : (fanoLine l ++ fanoQuad l).Perm all7 := by
  rw [List.perm_iff_count]
  have h : ∀ l p : Fin 7, (fanoLine l ++ fanoQuad l).count p = all7.count p := by decide
  exact h l

private theorem linesThrough_perm (p : Fin 7) :
    let (l1, l2, l3) := linesThrough p
    (fanoLine l1 ++ fanoLine l2 ++ fanoLine l3).Perm (p :: p :: all7) := by
  dsimp only
  rw [List.perm_iff_count]
  have h : ∀ p q : Fin 7,
      let (l1, l2, l3) := linesThrough p
      (fanoLine l1 ++ fanoLine l2 ++ fanoLine l3).count q = (p :: p :: all7).count q := by decide
  exact h p

/-- Fano-plane lemma (Lemma 7 of the paper, as used in Lemma 8): For ANY transversal X : Fin 7 → C_4^3 of the 7 nonzero mod-2 cosets,
    and ANY two elements u, v ∈ C_2^3 with div2(sumAll X) = u + v,
    it is impossible that div2(sumLine X l) ∈ {u, v} for all 7 Fano lines l. -/
private theorem fano_two_value_impossible
    (X : Fin 7 → ZMod3 4 4 4) (hX : ∀ j : Fin 7, mod2_c4 (X j) = v7 j)
    (u v : ZMod3 2 2 2)
    (hsumX : div2_c4 (sumList (all7.map X)) = AbGrp.add u v)
    (hlines : ∀ l : Fin 7,
      div2_c4 (sumList ((fanoLine l).map X)) = u ∨
      div2_c4 (sumList ((fanoLine l).map X)) = v) : False := by
  have hmod2_line : ∀ l : Fin 7, mod2_c4 (sumList ((fanoLine l).map X)) = AbGrp.zero := by
    intro l
    rw [← sumList_map_mod2, List.map_map]
    have hmap : (fanoLine l).map (mod2_c4 ∘ X) = (fanoLine l).map v7 :=
      List.map_congr_left (fun j _ ↦ hX j)
    rw [hmap, fanoLine_sum_zero]
  have hmod2_all : mod2_c4 (sumList (all7.map X)) = AbGrp.zero := by
    rw [← sumList_map_mod2, List.map_map]
    have hmap : all7.map (mod2_c4 ∘ X) = all7.map v7 :=
      List.map_congr_left (fun j _ ↦ hX j)
    rw [hmap]; decide
  have h_in_uv : ∀ p : Fin 7, v7 p = u ∨ v7 p = v := by
    intro p
    have hperm := (linesThrough_perm p).map X
    have hsum_eq := sumList_perm hperm
    simp only [List.map_append, List.map_cons, sumList_append, sumList_cons] at hsum_eq
    -- Note: let (l1, l2, l3) = linesThrough p; sumLine l1 + sumLine l2 + sumLine l3 = X p + X p + sumAll X
    let l1 := (linesThrough p).1
    let l2 := (linesThrough p).2.1
    let l3 := (linesThrough p).2.2
    have hsum_eq' :
        AbGrp.add (AbGrp.add (sumList ((fanoLine l1).map X)) (sumList ((fanoLine l2).map X)))
                  (sumList ((fanoLine l3).map X)) =
        AbGrp.add (AbGrp.add (X p) (X p)) (sumList (all7.map X)) := by
      simpa [l1, l2, l3, linesThrough, AbGrp.add_assoc] using hsum_eq
    have hdiv_lhs :
        div2_c4 (AbGrp.add (AbGrp.add (sumList ((fanoLine l1).map X)) (sumList ((fanoLine l2).map X)))
                           (sumList ((fanoLine l3).map X))) =
        AbGrp.add (AbGrp.add (div2_c4 (sumList ((fanoLine l1).map X)))
                             (div2_c4 (sumList ((fanoLine l2).map X))))
                  (div2_c4 (sumList ((fanoLine l3).map X))) := by
      have hm12 : mod2_c4 (AbGrp.add (sumList ((fanoLine l1).map X)) (sumList ((fanoLine l2).map X))) = AbGrp.zero := by
        rw [mod2_c4_add, hmod2_line l1, hmod2_line l2, AbGrp.zero_add]
      rw [div2_add_of_mod2_zero hm12 (hmod2_line l3),
          div2_add_of_mod2_zero (hmod2_line l1) (hmod2_line l2)]
    have hdiv_rhs :
        div2_c4 (AbGrp.add (AbGrp.add (X p) (X p)) (sumList (all7.map X))) =
        AbGrp.add (v7 p) (AbGrp.add u v) := by
      have hm2p : mod2_c4 (AbGrp.add (X p) (X p)) = AbGrp.zero := by
        rw [mod2_c4_add, add_self_zmod3_2]
      rw [div2_add_of_mod2_zero hm2p hmod2_all, div2_double_eq_mod2, hX p, hsumX]
    have heq2 : AbGrp.add (AbGrp.add (div2_c4 (sumList ((fanoLine l1).map X)))
                                     (div2_c4 (sumList ((fanoLine l2).map X))))
                          (div2_c4 (sumList ((fanoLine l3).map X))) =
                AbGrp.add (v7 p) (AbGrp.add u v) := by
      rw [← hdiv_lhs, hsum_eq', hdiv_rhs]
    -- Any 3-sum of elements from {u, v} in C_2^3 equals u or v.
    have h3sum : ∀ a b c : ZMod3 2 2 2, (a = u ∨ a = v) → (b = u ∨ b = v) → (c = u ∨ c = v) →
        AbGrp.add (AbGrp.add a b) c = u ∨ AbGrp.add (AbGrp.add a b) c = v := by
      intro a b c ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · left; rw [add_self_zmod3_2, AbGrp.zero_add]
      · right; rw [add_self_zmod3_2, AbGrp.zero_add]
      · right; rw [AbGrp.add_comm, ← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add]
      · left; rw [AbGrp.add_assoc, add_self_zmod3_2, AbGrp.add_zero]
      · right; rw [AbGrp.add_assoc, add_self_zmod3_2, AbGrp.add_zero]
      · left; rw [AbGrp.add_comm, ← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add]
      · left; rw [add_self_zmod3_2, AbGrp.zero_add]
      · right; rw [add_self_zmod3_2, AbGrp.zero_add]
    have hres := h3sum _ _ _ (hlines l1) (hlines l2) (hlines l3)
    rw [heq2] at hres
    -- Cancel (u + v) on both sides in C_2^3
    rcases hres with h | h
    · right
      have h' := congrArg (fun z ↦ AbGrp.add z (AbGrp.add u v)) h
      rw [AbGrp.add_assoc (v7 p), add_self_zmod3_2, AbGrp.add_zero,
          ← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add] at h'
      exact h'
    · left
      have h' := congrArg (fun z ↦ AbGrp.add z (AbGrp.add u v)) h
      rw [AbGrp.add_assoc (v7 p), add_self_zmod3_2, AbGrp.add_zero,
          AbGrp.add_comm u v, ← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add] at h'
      exact h'
  -- Three distinct points v7 0, v7 1, v7 2 cannot all lie in {u, v}.
  have h0 := h_in_uv 0
  have h1 := h_in_uv 1
  have h2 := h_in_uv 2
  have hne01 : v7 0 ≠ v7 1 := by decide
  have hne02 : v7 0 ≠ v7 2 := by decide
  have hne12 : v7 1 ≠ v7 2 := by decide
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne01 (h0.trans h1.symm)
  · exact hne01 (h0.trans h1.symm)
  · exact hne02 (h0.trans h2.symm)
  · exact hne12 (h1.trans h2.symm)
  · exact hne12 (h1.trans h2.symm)
  · exact hne02 (h0.trans h2.symm)
  · exact hne01 (h0.trans h1.symm)
  · exact hne01 (h0.trans h1.symm)

/-- Fano-plane lemma (Lemma 9 of the paper):
    For any map f : Fin 7 → Fin 7 satisfying ∑_{l ∋ p} v7(f l) = v7(p) for every point p,
    there exist two distinct lines l1 ≠ l2 with f l1 ≠ f l2, f l1 ≠ lineInter l1 l2,
    and f l2 ≠ lineInter l1 l2. -/
private theorem fano_disjoint_pair_exists (f : Fin 7 → Fin 7)
    (hf : ∀ p : Fin 7,
      let (l1, l2, l3) := linesThrough p
      AbGrp.add (AbGrp.add (v7 (f l1)) (v7 (f l2))) (v7 (f l3)) = v7 p) :
    ∃ l1 l2 : Fin 7, l1 ≠ l2 ∧ f l1 ≠ f l2 ∧
      f l1 ≠ lineInter l1 l2 ∧ f l2 ≠ lineInter l1 l2 := by
  have hInter_mem : ∀ l1 l2 : Fin 7, l1 ≠ l2 →
      lineInter l1 l2 ∈ fanoLine l1 ∧ lineInter l1 l2 ∈ fanoLine l2 := by decide
  have hLine_subgrp : ∀ l : Fin 7, ∀ a b : Fin 7, a ∈ fanoLine l → b ∈ fanoLine l →
      AbGrp.add (v7 a) (v7 b) = AbGrp.zero ∨ ∃ c ∈ fanoLine l, AbGrp.add (v7 a) (v7 b) = v7 c := by
    decide
  -- Case split: is there any tangent line (f l ∈ fanoLine l)?
  by_cases htan : ∃ l : Fin 7, f l ∈ fanoLine l
  · rcases htan with ⟨l, hfl⟩
    let p := f l
    -- Look at the 4 lines M not containing p.
    by_cases hgood : ∃ M : Fin 7, p ∉ fanoLine M ∧
        f l ≠ f M ∧ f l ≠ lineInter l M ∧ f M ≠ lineInter l M
    · rcases hgood with ⟨M, hMp, h1, h2, h3⟩
      have hlM : l ≠ M := fun heq ↦ hMp (heq ▸ hfl)
      exact ⟨l, M, hlM, h1, h2, h3⟩
    · -- Otherwise EVERY line M not through p has f M ∈ fanoLine l.
      have hM_in_l : ∀ M : Fin 7, p ∉ fanoLine M → f M ∈ fanoLine l := by
        intro M hMp
        have hlM : l ≠ M := fun heq ↦ hMp (heq ▸ hfl)
        have hfl_ne_inter : f l ≠ lineInter l M := fun heq ↦ by
          apply hMp; change f l ∈ fanoLine M; rw [heq]; exact (hInter_mem l M hlM).2
        -- Since ¬ (f l ≠ f M ∧ f l ≠ lineInter l M ∧ f M ≠ lineInter l M), either f M = f l or f M = lineInter l M.
        by_cases h1 : f M = f l
        · rw [h1]; exact hfl
        · by_cases h2 : f M = lineInter l M
          · rw [h2]; exact (hInter_mem l M hlM).1
          · exfalso; exact hgood ⟨M, hMp, fun h ↦ h1 h.symm, hfl_ne_inter, h2⟩
      -- Look at the other two lines N0, N1 through p (besides l).
      have hOther2_ex : ∀ (p l : Fin 7), p ∈ fanoLine l →
          ∃ N0 N1 : Fin 7,
            N0 ≠ l ∧ N1 ≠ l ∧ N0 ≠ N1 ∧ p ∈ fanoLine N0 ∧ p ∈ fanoLine N1 ∧
            ∀ z : Fin 7, [(linesThrough p).1, (linesThrough p).2.1, (linesThrough p).2.2].count z =
              [l, N0, N1].count z := by decide
      have hOther2_q : ∀ (p l N q : Fin 7), (fanoLine l).contains p = true →
          (fanoLine N).contains p = true → N ≠ l →
          (fanoLine N).contains q = true → q ≠ p →
          (fanoLine l).contains q = false ∧
          ∃ M1 M2 : Fin 7, (fanoLine M1).contains p = false ∧ (fanoLine M2).contains p = false ∧
            ∀ z : Fin 7, [(linesThrough q).1, (linesThrough q).2.1, (linesThrough q).2.2].count z =
              [N, M1, M2].count z := by decide
      have hOther2_disj : ∀ (p l N0 N1 w : Fin 7),
          (fanoLine l).contains p = true → (fanoLine N0).contains p = true →
          (fanoLine N1).contains p = true → N0 ≠ l → N1 ≠ l → N0 ≠ N1 →
          (fanoLine l).contains w = false →
          ((fanoLine N0).contains w = false ∨ (fanoLine N1).contains w = false) := by decide
      have hOther2_M : ∀ (p l N : Fin 7), (fanoLine l).contains p = true →
          (fanoLine N).contains p = true → N ≠ l →
          ∃ M : Fin 7, (fanoLine M).contains p = false ∧
            (fanoLine l).contains (lineInter N M) = false := by decide
      have hnotmem : ∀ {L : List (Fin 7)} {x : Fin 7}, L.contains x = false → x ∉ L := by
        intro L x hc hm
        have := List.contains_iff_mem.mpr hm
        rw [hc] at this
        exact Bool.false_ne_true this
      have hcontains_false : ∀ {L : List (Fin 7)} {x : Fin 7}, x ∉ L → L.contains x = false := by
        intro L x hnm
        cases hc : L.contains x
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hnm
      rcases hOther2_ex p l hfl with ⟨N0, N1, hN0l, hN1l, hN01, hpN0, hpN1, hPermP⟩
      -- Helper: for N ∈ {N0, N1}, f N ∉ fanoLine l.
      have hfN_notin : ∀ (N : Fin 7),
          (∃ q : Fin 7, q ∉ fanoLine l ∧ ∃ M1 M2 : Fin 7, p ∉ fanoLine M1 ∧ p ∉ fanoLine M2 ∧
            ∀ z : Fin 7, [(linesThrough q).1, (linesThrough q).2.1, (linesThrough q).2.2].count z =
              [N, M1, M2].count z) →
          f N ∉ fanoLine l := by
        intro N ⟨q, hql, M1, M2, hM1p, hM2p, hPq⟩ hfnl
        have hfq := hf q
        generalize ht : linesThrough q = t at hfq hPq
        rcases t with ⟨a, b, c⟩
        have hPq' : [a, b, c].Perm [N, M1, M2] := List.perm_iff_count.mpr hPq
        have hsumP := sumList_perm (hPq'.map (fun x ↦ v7 (f x)))
        simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, AbGrp.add_zero] at hsumP
        have hsum_eq : AbGrp.add (v7 (f N)) (AbGrp.add (v7 (f M1)) (v7 (f M2))) = v7 q := by
          rw [← hsumP, ← AbGrp.add_assoc]; exact hfq
        have hM1l := hM_in_l M1 hM1p
        have hM2l := hM_in_l M2 hM2p
        rcases hLine_subgrp l (f M1) (f M2) hM1l hM2l with h0 | ⟨c0, hc0l, hc0eq⟩
        · rw [h0, AbGrp.add_zero] at hsum_eq
          exact hql (v7_inj hsum_eq ▸ hfnl)
        · rw [hc0eq] at hsum_eq
          rcases hLine_subgrp l (f N) c0 hfnl hc0l with h0' | ⟨c1, hc1l, hc1eq⟩
          · rw [h0'] at hsum_eq
            exact v7_ne_zero q hsum_eq.symm
          · rw [hc1eq] at hsum_eq
            exact hql (v7_inj hsum_eq ▸ hc1l)
      have hExPt : ∀ L p : Fin 7, p ∈ fanoLine L → ∃ q : Fin 7, q ∈ fanoLine L ∧ q ≠ p := by decide
      have hfN0 : f N0 ∉ fanoLine l := by
        rcases hExPt N0 p hpN0 with ⟨q, hq1, hq2⟩
        rcases hOther2_q p l N0 q (List.contains_iff_mem.mpr hfl) (List.contains_iff_mem.mpr hpN0)
          hN0l (List.contains_iff_mem.mpr hq1) hq2 with ⟨hql, M1, M2, h1, h2, h3⟩
        exact hfN_notin N0 ⟨q, hnotmem hql, M1, M2, hnotmem h1, hnotmem h2, h3⟩
      -- From the equation at p: v7(f l) + v7(f N0) + v7(f N1) = v7 p = v7(f l), so f N0 = f N1.
      have hfN0_eq_N1 : f N0 = f N1 := by
        have hfp := hf p
        generalize ht : linesThrough p = t at hfp hPermP
        rcases t with ⟨a, b, c⟩
        have hPermP' : [a, b, c].Perm [l, N0, N1] := List.perm_iff_count.mpr hPermP
        have hsumP := sumList_perm (hPermP'.map (fun x ↦ v7 (f x)))
        simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, AbGrp.add_zero] at hsumP
        have hsum_eq : AbGrp.add (v7 p) (AbGrp.add (v7 (f N0)) (v7 (f N1))) = v7 p := by
          change AbGrp.add (v7 (f l)) (AbGrp.add (v7 (f N0)) (v7 (f N1))) = v7 p
          rw [← hsumP, ← AbGrp.add_assoc]; exact hfp
        have h0 := congrArg (fun z ↦ AbGrp.add (v7 p) z) hsum_eq
        rw [← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add] at h0
        have h1 := congrArg (fun z ↦ AbGrp.add z (v7 (f N1))) h0
        rw [AbGrp.add_assoc, add_self_zmod3_2, AbGrp.add_zero, AbGrp.zero_add] at h1
        exact v7_inj h1
      -- Pick N ∈ {N0, N1} with f N ∉ fanoLine N.
      have ⟨N, hN_choice, hfN_nontan⟩ : ∃ N : Fin 7, (N = N0 ∨ N = N1) ∧ f N ∉ fanoLine N := by
        rcases hOther2_disj p l N0 N1 (f N0) (List.contains_iff_mem.mpr hfl)
          (List.contains_iff_mem.mpr hpN0) (List.contains_iff_mem.mpr hpN1)
          hN0l hN1l hN01 (hcontains_false hfN0) with h0 | h1
        · exact ⟨N0, Or.inl rfl, hnotmem h0⟩
        · exact ⟨N1, Or.inr rfl, hfN0_eq_N1 ▸ hnotmem h1⟩
      have hfN_notin_l : f N ∉ fanoLine l := by
        rcases hN_choice with rfl | rfl
        · exact hfN0
        · exact hfN0_eq_N1 ▸ hfN0
      have hpN : p ∈ fanoLine N := by
        rcases hN_choice with rfl | rfl; exact hpN0; exact hpN1
      have hNl : N ≠ l := by
        rcases hN_choice with rfl | rfl; exact hN0l; exact hN1l
      rcases hOther2_M p l N (List.contains_iff_mem.mpr hfl) (List.contains_iff_mem.mpr hpN) hNl with
        ⟨M, hMp_c, hInter_c⟩
      have hMp : p ∉ fanoLine M := hnotmem hMp_c
      have hInter_notin_l : lineInter N M ∉ fanoLine l := hnotmem hInter_c
      have hNM : N ≠ M := fun heq ↦ hMp (heq ▸ hpN)
      have hfM_in_l : f M ∈ fanoLine l := hM_in_l M hMp
      refine ⟨N, M, hNM, ?_, ?_, ?_⟩
      · intro heq; exact hfN_notin_l (heq ▸ hfM_in_l)
      · intro heq; exact hfN_nontan (heq ▸ (hInter_mem N M hNM).1)
      · intro heq; exact hInter_notin_l (heq ▸ hfM_in_l)
  · -- Case 2: No line is tangent (∀ l, f l ∉ fanoLine l).
    have hnontan : ∀ l : Fin 7, f l ∉ fanoLine l := fun l h ↦ htan ⟨l, h⟩
    by_cases hdiff : ∃ l1 l2 : Fin 7, f l1 ≠ f l2
    · rcases hdiff with ⟨l1, l2, hne⟩
      have hl12 : l1 ≠ l2 := fun h ↦ hne (congrArg f h)
      refine ⟨l1, l2, hl12, hne, ?_, ?_⟩
      · intro heq; exact hnontan l1 (heq ▸ (hInter_mem l1 l2 hl12).1)
      · intro heq; exact hnontan l2 (heq ▸ (hInter_mem l1 l2 hl12).2)
    · -- f is constant: f l = f 0 for all l. Contradicts hf at p = 0 and p = 1.
      have hconst : ∀ l : Fin 7, f l = f 0 := by
        intro l
        by_cases h : f l = f 0
        · exact h
        · exfalso; exact hdiff ⟨l, 0, h⟩
      have h0 := hf 0
      have h1 := hf 1
      simp only [linesThrough, hconst] at h0 h1
      have hne01 : v7 0 ≠ v7 1 := by decide
      exact False.elim (hne01 (h0.symm.trans h1))

/-- Helper: build pairs from an even-length list. -/
private def pairUp {α : Type} : List α → List (List α)
  | [] => []
  | [_] => []
  | a :: b :: rest => [a, b] :: pairUp rest

private theorem pairUp_flatten {α : Type} (L : List α) (heven : L.length % 2 = 0) :
    (pairUp L).flatten = L := by
  match L with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: rest =>
    simp only [pairUp, List.flatten_cons]
    have h1 := pairUp_flatten rest (by simp at heven; omega)
    rw [h1]; rfl

private theorem pairUp_length {α : Type} (L : List α) (heven : L.length % 2 = 0) :
    2 * (pairUp L).length = L.length := by
  match L with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: rest =>
    simp only [pairUp, List.length_cons]
    have h1 := pairUp_length rest (by simp at heven; omega)
    omega

private theorem pairUp_mem_prop {α : Type} {P : α → Prop} {L : List α}
    (hL : ∀ x ∈ L, P x) : ∀ B ∈ pairUp L, B.length = 2 ∧ ∀ x ∈ B, P x := by
  match L with
  | [] => intro _ h; nomatch h
  | [_] => intro _ h; nomatch h
  | a :: b :: rest =>
    intro B hB
    simp only [pairUp, List.mem_cons] at hB
    rcases hB with rfl | hB'
    · refine ⟨rfl, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hL x (List.mem_cons_self ..)
      · exact hL x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact pairUp_mem_prop (fun x hx ↦ hL x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) B hB'

/-- Coupling lemma for C_4^3 (Lemma 8 of the paper):
    Suppose B is a zero-sum sequence over C_4^3 of length 4k + 9 (k >= 2) with NO k + 1 disjoint
    nonempty zero-sums. Then:
    (1) Every element of B has mod2_c4 ≠ 0 and every nonzero coset fiber F_j has odd length.
    (2) For ANY decomposition B ~ Ps.flatten ++ all7.map X into (2k + 1) mod-2-zero blocks Ps
        and a transversal X of the 7 nonzero cosets:
        (a) Every v7 j occurs with ODD count in Ps.map (div2 ∘ sumList);
        (b) sumList (all7.map X) = 0 in C_4^3;
        (c) For every Fano line l, div2(sumList ((fanoLine l).map X)) ≠ 0. -/
private theorem c4_cube_coupling {k : Nat} (_hk : k ≥ 2)
    {B : List (ZMod3 4 4 4)} (hlen : B.length = 4 * k + 9) (hsum : sumList B = AbGrp.zero)
    (hno : ¬ HasKDisjointZeroSums B (k + 1)) :
    ((B.map mod2_c4).count AbGrp.zero = 0 ∧
     ∀ j : Fin 7, (B.map mod2_c4).count (v7 j) % 2 = 1) ∧
    (∀ (Ps : List (List (ZMod3 4 4 4))) (X : Fin 7 → ZMod3 4 4 4),
      Ps.length = 2 * k + 1 →
      (∀ P ∈ Ps, P ≠ [] ∧ mod2_c4 (sumList P) = AbGrp.zero) →
      (∀ j : Fin 7, mod2_c4 (X j) = v7 j) →
      (Ps.flatten ++ all7.map X).Perm B →
      (∀ j : Fin 7, (Ps.map (fun P ↦ div2_c4 (sumList P))).count (v7 j) % 2 = 1) ∧
      sumList (all7.map X) = AbGrp.zero ∧
      (∀ l : Fin 7, div2_c4 (sumList ((fanoLine l).map X)) ≠ AbGrp.zero)) := by
  -- Helper: if B is partitioned into m nonempty mod-2-zero blocks Ws, then Σ = Ws.map (div2 ∘ sumList)
  -- is a zero-sum sequence of length m over C_2^3 with ¬ HasKDisjointZeroSums Σ (k + 1).
  have hlift_no : ∀ (Ws : List (List (ZMod3 4 4 4))),
      (∀ W ∈ Ws, W ≠ [] ∧ mod2_c4 (sumList W) = AbGrp.zero) →
      Ws.flatten.Perm B →
      sumList (Ws.map (fun W ↦ div2_c4 (sumList W))) = AbGrp.zero ∧
      ¬ HasKDisjointZeroSums (Ws.map (fun W ↦ div2_c4 (sumList W))) (k + 1) := by
    intro Ws hWsok hPWs
    have hsum_map_mul2 : ∀ xs : List (ZMod3 2 2 2), sumList (xs.map mul2_c2) = mul2_c2 (sumList xs) := by
      intro xs; induction xs with
      | nil => exact mul2_c2_zero.symm
      | cons x xs ih => simp [sumList, ih, mul2_c2_add]
    have hsumSig : sumList (Ws.map (fun W ↦ div2_c4 (sumList W))) = AbGrp.zero := by
      have h1 : mul2_c2 (sumList (Ws.map (fun W ↦ div2_c4 (sumList W)))) = AbGrp.zero := by
        rw [← hsum_map_mul2, List.map_map]
        have heq : Ws.map (mul2_c2 ∘ fun W ↦ div2_c4 (sumList W)) = Ws.map sumList :=
          List.map_congr_left (fun W hW ↦ mul2_div2_c4 (sumList W) (hWsok W hW).2)
        rw [heq, ← sumList_flatten, sumList_perm hPWs, hsum]
      have h2 := congrArg div2_c4 h1
      rw [div2_mul2_c2] at h2
      exact h2
    refine ⟨hsumSig, ?_⟩
    intro ⟨Ks, hKslen, hKsok, remK, hPK⟩
    apply hno
    rcases lift_blocks_map (fun W ↦ div2_c4 (sumList W)) hPK with ⟨Bss, hBsslen, hBssmap, remWs, hPWs2⟩
    let Us : List (List (ZMod3 4 4 4)) := Bss.map List.flatten
    refine ⟨Us, by simp [Us, hBsslen, hKslen], ?_, remWs.flatten, ?_⟩
    · intro U hU
      rcases List.mem_map.mp hU with ⟨Grp, hGrp, rfl⟩
      have hGrp_map : Grp.map (fun W ↦ div2_c4 (sumList W)) ∈ Ks := by
        rw [← hBssmap]; exact List.mem_map_of_mem hGrp
      have ⟨hGrp_ne, hGrp_sum0⟩ := hKsok _ hGrp_map
      have hGrp_sub : ∀ W ∈ Grp, W ∈ Ws := fun W hW ↦
        hPWs2.subset (List.mem_append_left _ (List.mem_flatten.mpr ⟨Grp, hGrp, hW⟩))
      refine ⟨?_, ?_⟩
      · match Grp with
        | [] => exact absurd rfl hGrp_ne
        | W :: _ =>
          have hWne := (hWsok W (hGrp_sub W (List.mem_cons_self ..))).1
          intro hnil; simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil; exact hWne hnil.1
      · rw [sumList_flatten]
        have hmap_eq : Grp.map sumList = (Grp.map (fun W ↦ div2_c4 (sumList W))).map mul2_c2 := by
          rw [List.map_map]
          apply List.map_congr_left
          intro W hW
          exact (mul2_div2_c4 (sumList W) (hWsok W (hGrp_sub W hW)).2).symm
        rw [hmap_eq, hsum_map_mul2, hGrp_sum0, mul2_c2_zero]
    · have hflat_Us : Us.flatten = Bss.flatten.flatten := by
        simp only [Us]; clear hBsslen hBssmap hPWs2 hKsok hKslen hPK
        induction Bss with
        | nil => rfl
        | cons Grp Bss ih => simp [List.flatten_cons, List.flatten_append, ih]
      rw [hflat_Us, ← List.flatten_append]
      have perm_flatten : ∀ {L1 L2 : List (List (ZMod3 4 4 4))}, L1.Perm L2 → L1.flatten.Perm L2.flatten := by
        intro L1 L2 hP; induction hP with
        | nil => exact List.Perm.refl []
        | cons x _ ih => exact List.Perm.append_left x ih
        | swap x y l => simp only [List.flatten_cons, ← List.append_assoc]; exact List.perm_append_comm.append_right l.flatten
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact (perm_flatten hPWs2).trans hPWs
  -- Part (1): Apply c2_cube_extremal to B.map mod2_c4.
  have hno_bar : ¬ HasKDisjointZeroSums (B.map mod2_c4) (2 * k + 4) := by
    intro ⟨Ts, hTslen, hTsok, remT, hPT⟩
    -- Notice: remT might be nonempty. Append remT to one block. Note: Ts.flatten ++ remT ~ B.map mod2_c4.
    -- Since B.map mod2_c4 has sum 0 and every T ∈ Ts has sum 0, remT ALSO has sum 0.
    -- Even simpler: lift Ts to Ws (2k + 4 blocks), their sums give 2k + 4 elements of C_2^3.
    -- Since 2k + 4 >= 2(k + 1) + 2. Note: D_{k+1}(C_2^3) = 2(k+1) + 3 = 2k + 5, while 2k + 4 is ZERO-SUM only when remT = [].
    -- If remT ≠ [], then remT is a (2k + 5)-th nonempty zero-sum block (giving 2k + 5 >= D_{k+1}(C_2^3) blocks).
    -- If remT = [], then Ws has 2k + 4 blocks whose sum is 0 -> by c2_cube_zero_sum_decomp, >= k + 1 disjoint zero-sums.
    rcases lift_blocks_map mod2_c4 hPT with ⟨Ws, hWslen, hWsmap, remS, hPS⟩
    have hWs_ok : ∀ W ∈ Ws, W ≠ [] ∧ mod2_c4 (sumList W) = AbGrp.zero := by
      intro W hW
      have hWmem : W.map mod2_c4 ∈ Ts := by rw [← hWsmap]; exact List.mem_map_of_mem hW
      have ⟨hne, h0⟩ := hTsok _ hWmem
      exact ⟨fun hnil ↦ hne (by simp [hnil]), by rw [← sumList_map_mod2]; exact h0⟩
    have hWs_sum2 : mod2_c4 (sumList Ws.flatten) = AbGrp.zero := by
      rw [sumList_flatten]
      have h0 : ∀ L : List (List (ZMod3 4 4 4)), (∀ W ∈ L, mod2_c4 (sumList W) = AbGrp.zero) →
          mod2_c4 (sumList (L.map sumList)) = AbGrp.zero := by
        intro L hL; induction L with
        | nil => exact mod2_c4_zero
        | cons u us ih =>
          simp only [List.map_cons, sumList_cons, mod2_c4_add, hL u (List.mem_cons_self ..),
            AbGrp.zero_add]
          exact ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))
      exact h0 Ws (fun W hW ↦ (hWs_ok W hW).2)
    have hremS_mod2 : mod2_c4 (sumList remS) = AbGrp.zero := by
      have h1 := sumList_perm hPS
      rw [sumList_append] at h1
      have h2 := congrArg mod2_c4 h1
      rw [mod2_c4_add, hWs_sum2, AbGrp.zero_add, hsum, mod2_c4_zero] at h2
      exact h2
    -- Form WsFull = if remS = [] then Ws else remS :: Ws, which has WsFull.flatten ~ B and length >= 2k + 4.
    let WsFull := if remS = [] then Ws else remS :: Ws
    have hWsFull_ok : ∀ W ∈ WsFull, W ≠ [] ∧ mod2_c4 (sumList W) = AbGrp.zero := by
      intro W hW
      by_cases hr : remS = []
      · simp only [WsFull, hr, ↓reduceIte] at hW; exact hWs_ok W hW
      · simp only [WsFull, hr, ↓reduceIte, List.mem_cons] at hW
        rcases hW with rfl | hW'
        · exact ⟨hr, hremS_mod2⟩
        · exact hWs_ok W hW'
    have hWsFull_perm : WsFull.flatten.Perm B := by
      by_cases hr : remS = []
      · simp only [WsFull, hr, ↓reduceIte]; simpa [hr] using hPS
      · simp only [WsFull, hr, ↓reduceIte, List.flatten_cons]
        exact List.perm_append_comm.trans hPS
    have hWsFull_len : WsFull.length ≥ 2 * k + 4 := by
      by_cases hr : remS = []
      · simp [WsFull, hr, hWslen, hTslen]
      · simp [WsFull, hr, hWslen, hTslen]
    have ⟨hSigsum, hSigno⟩ := hlift_no WsFull hWsFull_ok hWsFull_perm
    rcases c2_cube_zero_sum_decomp (WsFull.map (fun W ↦ div2_c4 (sumList W))) hSigsum with ⟨m, hSigm, hmle, _⟩
    have hmge : m ≥ k + 1 := by simp only [List.length_map] at hmle; omega
    apply hSigno
    rcases hSigm with ⟨Us, hUslen, hUsok, rem, hP⟩
    refine ⟨Us.take (k + 1), by simp [List.length_take, hUslen, Nat.min_eq_left hmge],
      fun U hU ↦ hUsok U (List.mem_of_mem_take hU), (Us.drop (k + 1)).flatten ++ rem, ?_⟩
    rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
    exact hP
  have hpart1 : (B.map mod2_c4).count AbGrp.zero = 0 ∧
      ∀ j : Fin 7, (B.map mod2_c4).count (v7 j) % 2 = 1 :=
    c2_cube_extremal (k := 2 * k + 3) (by simp [hlen]; omega)
      (by rw [sumList_map_mod2, hsum, mod2_c4_zero]) hno_bar
  refine ⟨hpart1, ?_⟩
  -- Part (2): Given ANY pairing Ps + transversal X, analyze Σ_l for all 7 Fano lines l.
  intro Ps X hPslen hPsok hX hPB
  let Psums : List (ZMod3 2 2 2) := Ps.map (fun P ↦ div2_c4 (sumList P))
  -- For every Fano line l, build Ws_l = Ps ++ [lineSeq X l, quadSeq X l]
  have hSig_ext : ∀ l : Fin 7,
      let uL := div2_c4 (sumList ((fanoLine l).map X))
      let vL := div2_c4 (sumList ((fanoQuad l).map X))
      let SigL := Psums ++ [uL, vL]
      SigL.count AbGrp.zero = 0 ∧ ∀ j : Fin 7, SigL.count (v7 j) % 2 = 1 := by
    intro l
    let lineL := (fanoLine l).map X
    let quadL := (fanoQuad l).map X
    let WsL := Ps ++ [lineL, quadL]
    have hmod_line : mod2_c4 (sumList lineL) = AbGrp.zero := by
      rw [← sumList_map_mod2, List.map_map]
      have : (fanoLine l).map (mod2_c4 ∘ X) = (fanoLine l).map v7 :=
        List.map_congr_left (fun j _ ↦ hX j)
      rw [this, fanoLine_sum_zero]
    have hmod_quad : mod2_c4 (sumList quadL) = AbGrp.zero := by
      rw [← sumList_map_mod2, List.map_map]
      have : (fanoQuad l).map (mod2_c4 ∘ X) = (fanoQuad l).map v7 :=
        List.map_congr_left (fun j _ ↦ hX j)
      rw [this, fanoQuad_sum_zero]
    have hne_line : lineL ≠ [] := by
      have hlen3 : ∀ l : Fin 7, (fanoLine l).length = 3 := by decide
      intro h; have hl0 := congrArg List.length h; simp [lineL, hlen3 l] at hl0
    have hne_quad : quadL ≠ [] := by
      have hlen4 : ∀ l : Fin 7, (fanoQuad l).length = 4 := by decide
      intro h; have hl0 := congrArg List.length h; simp [quadL, hlen4 l] at hl0
    have hWsL_ok : ∀ W ∈ WsL, W ≠ [] ∧ mod2_c4 (sumList W) = AbGrp.zero := by
      intro W hW
      simp only [WsL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with hP | rfl | rfl
      · exact hPsok W hP
      · exact ⟨hne_line, hmod_line⟩
      · exact ⟨hne_quad, hmod_quad⟩
    have hWsL_perm : WsL.flatten.Perm B := by
      simp only [WsL, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hLQ : (lineL ++ quadL).Perm (all7.map X) := by
        simpa [lineL, quadL, List.map_append] using (fanoLine_quad_perm l).map X
      exact (List.Perm.append_left Ps.flatten hLQ).trans hPB
    have ⟨hSigsum, hSigno⟩ := hlift_no WsL hWsL_ok hWsL_perm
    have hSigeq : WsL.map (fun W ↦ div2_c4 (sumList W)) = Psums ++ [div2_c4 (sumList lineL), div2_c4 (sumList quadL)] := by
      simp [WsL, Psums, lineL, quadL]
    rw [hSigeq] at hSigsum hSigno
    exact c2_cube_extremal (k := k) (by simp [Psums, hPslen]) hSigsum hSigno
  -- First note: for every l, uL ≠ 0 and vL ≠ 0.
  have hline_nz : ∀ l : Fin 7, div2_c4 (sumList ((fanoLine l).map X)) ≠ AbGrp.zero := by
    intro l h0
    have hz := (hSig_ext l).1
    simp only [List.count_append, List.count_cons, List.count_nil, h0, beq_self_eq_true, ↓reduceIte] at hz
    omega
  have hquad_nz : ∀ l : Fin 7, div2_c4 (sumList ((fanoQuad l).map X)) ≠ AbGrp.zero := by
    intro l h0
    have hz := (hSig_ext l).1
    simp only [List.count_append, List.count_cons, List.count_nil, h0, beq_self_eq_true, ↓reduceIte] at hz
    omega
  -- Also note: uL + vL = div2_c4 (sumList (all7.map X)) for every l.
  have hsum_uv : ∀ l : Fin 7,
      AbGrp.add (div2_c4 (sumList ((fanoLine l).map X))) (div2_c4 (sumList ((fanoQuad l).map X))) =
      div2_c4 (sumList (all7.map X)) := by
    intro l
    have hmod_line : mod2_c4 (sumList ((fanoLine l).map X)) = AbGrp.zero := by
      rw [← sumList_map_mod2, List.map_map]
      have : (fanoLine l).map (mod2_c4 ∘ X) = (fanoLine l).map v7 := List.map_congr_left (fun j _ ↦ hX j)
      rw [this, fanoLine_sum_zero]
    have hmod_quad : mod2_c4 (sumList ((fanoQuad l).map X)) = AbGrp.zero := by
      rw [← sumList_map_mod2, List.map_map]
      have : (fanoQuad l).map (mod2_c4 ∘ X) = (fanoQuad l).map v7 := List.map_congr_left (fun j _ ↦ hX j)
      rw [this, fanoQuad_sum_zero]
    rw [← div2_add_of_mod2_zero hmod_line hmod_quad, ← sumList_append, ← List.map_append]
    exact congrArg div2_c4 (sumList_perm ((fanoLine_quad_perm l).map X))
  -- Now check if ANY j : Fin 7 has Psums.count (v7 j) % 2 = 0.
  have hall_odd : ∀ j : Fin 7, Psums.count (v7 j) % 2 = 1 := by
    intro j0
    by_cases hodd : Psums.count (v7 j0) % 2 = 1
    · exact hodd
    · exfalso
      have heven0 : Psums.count (v7 j0) % 2 = 0 := by omega
      -- Since Σ_l flips the parity of v7 j0 to 1, for EVERY l, v7 j0 ∈ {uL, vL}.
      -- Note: in particular, uL ≠ vL (if uL = vL, adding [uL, uL] adds 2 or 0 to count, NEVER flips parity).
      have h_hit : ∀ l : Fin 7,
          div2_c4 (sumList ((fanoLine l).map X)) = v7 j0 ∨
          div2_c4 (sumList ((fanoQuad l).map X)) = v7 j0 := by
        intro l
        have hpar := (hSig_ext l).2 j0
        simp only [List.count_append, List.count_cons, List.count_nil] at hpar
        by_cases h1 : div2_c4 (sumList ((fanoLine l).map X)) = v7 j0
        · exact Or.inl h1
        · by_cases h2 : div2_c4 (sumList ((fanoQuad l).map X)) = v7 j0
          · exact Or.inr h2
          · have hb1 : (div2_c4 (sumList ((fanoLine l).map X)) == v7 j0) = false := beq_false_of_ne h1
            have hb2 : (div2_c4 (sumList ((fanoQuad l).map X)) == v7 j0) = false := beq_false_of_ne h2
            simp [hb1, hb2] at hpar
            omega
      -- Let u = v7 j0 and v = u + div2(sumAll X). Then for EVERY l, div2(sumLine l) ∈ {u, v}.
      let u := v7 j0
      let v := AbGrp.add u (div2_c4 (sumList (all7.map X)))
      have huv_sum : div2_c4 (sumList (all7.map X)) = AbGrp.add u v := by
        simp only [v, ← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add]
      apply fano_two_value_impossible X hX u v huv_sum
      intro l
      rcases h_hit l with h1 | h2
      · exact Or.inl h1
      · right
        have hs := hsum_uv l
        rw [h2] at hs
        have hs' := congrArg (fun z ↦ AbGrp.add u z) hs
        rw [AbGrp.add_comm (div2_c4 _) u, ← AbGrp.add_assoc, add_self_zmod3_2, AbGrp.zero_add] at hs'
        exact hs'
  -- Since EVERY j : Fin 7 has Psums.count (v7 j) % 2 = 1, for line 0 we must have u0 = v0,
  -- hence div2(sumAll X) = u0 + v0 = 0, hence sumAll X = 0.
  have hsumX_zero : sumList (all7.map X) = AbGrp.zero := by
    have hpar_all := (hSig_ext 0).2
    let u0 := div2_c4 (sumList ((fanoLine 0).map X))
    let v0 := div2_c4 (sumList ((fanoQuad 0).map X))
    have hu0v0 : u0 = v0 := by
      by_cases heq : u0 = v0
      · exact heq
      · exfalso
        let j0 := v7_of_nz u0
        have hj0 : v7 j0 = u0 := v7_of_nz_spec (hline_nz 0)
        have hpar : (Psums ++ [u0, v0]).count (v7 j0) % 2 = 1 := hpar_all j0
        have hodd := hall_odd j0
        rw [hj0] at hpar hodd
        have hbf : (v0 == u0) = false := beq_false_of_ne (fun h ↦ heq h.symm)
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, hbf,
          ↓reduceIte, Bool.false_eq_true] at hpar
        omega
    have hdiv0 : div2_c4 (sumList (all7.map X)) = AbGrp.zero := by
      rw [← hsum_uv 0]
      change AbGrp.add u0 v0 = AbGrp.zero
      rw [hu0v0, add_self_zmod3_2]
    have hmod_all : mod2_c4 (sumList (all7.map X)) = AbGrp.zero := by
      rw [← sumList_map_mod2, List.map_map]
      have : all7.map (mod2_c4 ∘ X) = all7.map v7 := List.map_congr_left (fun j _ ↦ hX j)
      rw [this]; decide
    rw [← mul2_div2_c4 (sumList (all7.map X)) hmod_all, hdiv0, mul2_c2_zero]
  exact ⟨hall_odd, hsumX_zero, hline_nz⟩

/-- Build a canonical pairing decomposition of B when every element has mod2_c4 ≠ 0 and
    every nonzero coset fiber has odd length. -/
private theorem build_coset_pairing {k : Nat} {B : List (ZMod3 4 4 4)}
    (hlen : B.length = 4 * k + 9)
    (h0 : (B.map mod2_c4).count AbGrp.zero = 0)
    (hodd : ∀ j : Fin 7, (B.map mod2_c4).count (v7 j) % 2 = 1) :
    ∃ (Ps : List (List (ZMod3 4 4 4))) (X : Fin 7 → ZMod3 4 4 4),
      Ps.length = 2 * k + 1 ∧
      (∀ P ∈ Ps, P ≠ [] ∧ mod2_c4 (sumList P) = AbGrp.zero) ∧
      (∀ j : Fin 7, mod2_c4 (X j) = v7 j) ∧
      (Ps.flatten ++ all7.map X).Perm B ∧
      (∀ j : Fin 7, ∀ x ∈ B, mod2_c4 x = v7 j →
        (B.filter (fun g ↦ mod2_c4 g == v7 j)).length ≥ 3 →
        x ≠ X j →
        ∃ (Ps' : List (List (ZMod3 4 4 4))) (X' : Fin 7 → ZMod3 4 4 4),
          Ps'.length = 2 * k + 1 ∧
          (∀ P ∈ Ps', P ≠ [] ∧ mod2_c4 (sumList P) = AbGrp.zero) ∧
          (∀ i : Fin 7, mod2_c4 (X' i) = v7 i) ∧
          (Ps'.flatten ++ all7.map X').Perm B ∧
          X' j = x ∧ ∀ i : Fin 7, i ≠ j → X' i = X i) ∧
      ((∀ j : Fin 7, ∀ x ∈ B, mod2_c4 x = v7 j → x = X j) →
        ∀ j : Fin 7, (Ps.map (fun P ↦ div2_c4 (sumList P))).count (v7 j) =
          (B.map mod2_c4).count (v7 j) / 2) := by
  let fiber (j : Fin 7) : List (ZMod3 4 4 4) := B.filter (fun g ↦ mod2_c4 g == v7 j)
  have hfiber_len : ∀ j : Fin 7, (fiber j).length = (B.map mod2_c4).count (v7 j) := by
    intro j
    clear hlen h0 hodd
    induction B with
    | nil => rfl
    | cons g gs ih =>
      simp only [fiber, List.filter_cons, List.map_cons, List.count_cons]
      cases (mod2_c4 g == v7 j) <;> simp <;> omega
  have hfiber_all : ∀ j : Fin 7, ∀ x ∈ fiber j, mod2_c4 x = v7 j := by
    intro j x hx
    have := (List.mem_filter.mp hx).2
    exact beq_iff_eq.mp this
  have hfiber_perm : ((all7.map fiber).flatten).Perm B := by
    rw [List.perm_iff_count]
    intro x
    have hnot0 : x ∈ B → mod2_c4 x ≠ AbGrp.zero := by
      intro hx hxz
      have hpos : (B.map mod2_c4).count AbGrp.zero > 0 :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨x, hx, hxz⟩)
      omega
    have hcnt_fiber_gen : ∀ (L : List (ZMod3 4 4 4)) (j : Fin 7),
        (L.filter (fun g ↦ mod2_c4 g == v7 j)).count x =
        if mod2_c4 x == v7 j then L.count x else 0 := by
      intro L j; induction L with
      | nil => simp
      | cons g gs ih =>
        simp only [List.filter_cons]
        by_cases hg : mod2_c4 g = v7 j
        · have hgb : (mod2_c4 g == v7 j) = true := beq_iff_eq.mpr hg
          simp only [hgb, ↓reduceIte, List.count_cons, ih]
          by_cases hgx : g = x
          · subst hgx; simp [hgb]
          · simp [beq_false_of_ne hgx]
        · have hgb : (mod2_c4 g == v7 j) = false := beq_false_of_ne hg
          simp only [hgb, Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
          by_cases hgx : g = x
          · subst hgx; simp [hgb]
          · simp [beq_false_of_ne hgx]
    have hcnt_fiber : ∀ j : Fin 7, (fiber j).count x = if mod2_c4 x == v7 j then B.count x else 0 :=
      hcnt_fiber_gen B
    simp only [all7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.count_append, List.count_nil, Nat.add_zero, hcnt_fiber]
    by_cases hxB : x ∈ B
    · have hnz := hnot0 hxB
      have hsum7 : ∀ c : ZMod3 2 2 2, c ≠ AbGrp.zero →
          (if c == v7 0 then 1 else 0) + (if c == v7 1 then 1 else 0) +
          (if c == v7 2 then 1 else 0) + (if c == v7 3 then 1 else 0) +
          (if c == v7 4 then 1 else 0) + (if c == v7 5 then 1 else 0) +
          (if c == v7 6 then 1 else 0) = 1 := by
        intro c hc
        rw [← c2cube_v_idx c] at hc ⊢
        generalize c2cube_idx c = idx at hc ⊢
        revert idx hc; decide
      have hs := hsum7 (mod2_c4 x) hnz
      have hcases : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (n : Nat),
          (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
          (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
          (if b6 then 1 else 0) = 1 →
          (if b0 then n else 0) + (if b1 then n else 0) + (if b2 then n else 0) +
          (if b3 then n else 0) + (if b4 then n else 0) + (if b5 then n else 0) +
          (if b6 then n else 0) = n := by
        intro b0 b1 b2 b3 b4 b5 b6 n h
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
          simp at h ⊢
      have hc := hcases _ _ _ _ _ _ _ (B.count x) hs
      omega
    · have hcx : B.count x = 0 := List.count_eq_zero.mpr hxB
      simp [hcx]
  have hfiber_ne : ∀ j : Fin 7, fiber j ≠ [] := by
    intro j hnil
    have h1 := hfiber_len j
    have h2 := hodd j
    rw [hnil] at h1; simp at h1; omega
  -- Helper: split any nonempty odd-length fiber into head + pairUp tail
  let mkSplit (F : Fin 7 → List (ZMod3 4 4 4)) (hFne : ∀ j, F j ≠ []) :
      List (List (ZMod3 4 4 4)) × (Fin 7 → ZMod3 4 4 4) :=
    ((all7.map (fun j ↦ pairUp (F j).tail)).flatten,
     fun j ↦ (F j).head (hFne j))
  have hmkSplit_ok : ∀ (F : Fin 7 → List (ZMod3 4 4 4)) (hFne : ∀ j, F j ≠ []),
      (∀ j, (F j).Perm (fiber j)) →
      let res := mkSplit F hFne
      res.1.length = 2 * k + 1 ∧
      (∀ P ∈ res.1, P ≠ [] ∧ mod2_c4 (sumList P) = AbGrp.zero) ∧
      (∀ j : Fin 7, mod2_c4 (res.2 j) = v7 j) ∧
      (res.1.flatten ++ all7.map res.2).Perm B := by
    intro F hFne hFP
    have hFlen : ∀ j : Fin 7, (F j).length = (B.map mod2_c4).count (v7 j) := fun j ↦
      (hFP j).length_eq.trans (hfiber_len j)
    have hFtail_even : ∀ j : Fin 7, (F j).tail.length % 2 = 0 := by
      intro j
      have h1 := hFlen j
      have h2 := hodd j
      cases hFj : F j with
      | nil => exact absurd hFj (hFne j)
      | cons _ _ => simp [hFj] at h1; simp; omega
    have hFall : ∀ j : Fin 7, ∀ x ∈ F j, mod2_c4 x = v7 j := fun j x hx ↦
      hfiber_all j x ((hFP j).subset hx)
    -- Step 1: permutation check
    have hP_split : ∀ j : Fin 7, ((pairUp (F j).tail).flatten ++ [(F j).head (hFne j)]).Perm (F j) := by
      intro j
      rw [pairUp_flatten _ (hFtail_even j)]
      have hgen : ∀ (L : List (ZMod3 4 4 4)) (hne : L ≠ []), (L.tail ++ [L.head hne]).Perm L := by
        intro L hne; cases L with
        | nil => exact absurd rfl hne
        | cons a rest => exact List.perm_append_comm
      exact hgen (F j) (hFne j)
    have hP_all : ((mkSplit F hFne).1.flatten ++ all7.map (mkSplit F hFne).2).Perm B := by
      have h1 : ((mkSplit F hFne).1.flatten ++ all7.map (mkSplit F hFne).2).Perm ((all7.map F).flatten) := by
        simp only [mkSplit, all7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.flatten_append, List.append_nil]
        -- Group each j's pairs with its head (F j).head.
        have hstep : ∀ (A0 A1 A2 A3 A4 A5 A6 : List (ZMod3 4 4 4)) (x0 x1 x2 x3 x4 x5 x6 : ZMod3 4 4 4),
            ((A0 ++ (A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ A6)))))) ++ [x0, x1, x2, x3, x4, x5, x6]).Perm
            ((A0 ++ [x0]) ++ ((A1 ++ [x1]) ++ ((A2 ++ [x2]) ++ ((A3 ++ [x3]) ++
             ((A4 ++ [x4]) ++ ((A5 ++ [x5]) ++ (A6 ++ [x6]))))))) := by
          intro A0 A1 A2 A3 A4 A5 A6 x0 x1 x2 x3 x4 x5 x6
          rw [List.perm_iff_count]; intro z
          simp only [List.count_append, List.count_cons, List.count_nil]; omega
        refine (hstep _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
        exact (hP_split 0).append ((hP_split 1).append ((hP_split 2).append
          ((hP_split 3).append ((hP_split 4).append ((hP_split 5).append (hP_split 6))))))
      have h2 : (all7.map F).flatten.Perm (all7.map fiber).flatten := by
        simp only [all7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
        exact (hFP 0).append ((hFP 1).append ((hFP 2).append
          ((hFP 3).append ((hFP 4).append ((hFP 5).append (hFP 6))))))
      exact (h1.trans h2).trans hfiber_perm
    -- Step 2: length check: 2 * Ps.length + 7 = B.length = 4k + 9 => Ps.length = 2k + 1.
    have hPlen : (mkSplit F hFne).1.length = 2 * k + 1 := by
      have hflat_len : (mkSplit F hFne).1.flatten.length = 2 * (mkSplit F hFne).1.length := by
        simp only [mkSplit, all7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.flatten_append, List.length_append, List.length_nil, Nat.add_zero]
        have hf0 := pairUp_flatten _ (hFtail_even 0); have hl0 := pairUp_length _ (hFtail_even 0)
        have hf1 := pairUp_flatten _ (hFtail_even 1); have hl1 := pairUp_length _ (hFtail_even 1)
        have hf2 := pairUp_flatten _ (hFtail_even 2); have hl2 := pairUp_length _ (hFtail_even 2)
        have hf3 := pairUp_flatten _ (hFtail_even 3); have hl3 := pairUp_length _ (hFtail_even 3)
        have hf4 := pairUp_flatten _ (hFtail_even 4); have hl4 := pairUp_length _ (hFtail_even 4)
        have hf5 := pairUp_flatten _ (hFtail_even 5); have hl5 := pairUp_length _ (hFtail_even 5)
        have hf6 := pairUp_flatten _ (hFtail_even 6); have hl6 := pairUp_length _ (hFtail_even 6)
        rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6]
        omega
      have htot := hP_all.length_eq
      simp only [List.length_append, List.length_map, all7, List.length_cons, List.length_nil] at htot
      omega
    -- Step 3: each block in Ps is nonempty and mod-2-zero
    have hPok : ∀ P ∈ (mkSplit F hFne).1, P ≠ [] ∧ mod2_c4 (sumList P) = AbGrp.zero := by
      intro P hP
      simp only [mkSplit, List.mem_flatten, List.mem_map] at hP
      rcases hP with ⟨L, ⟨j, _, rfl⟩, hPL⟩
      have htail_all : ∀ x ∈ (F j).tail, mod2_c4 x = v7 j := by
        intro x hx
        cases hFj : F j with
        | nil => simp [hFj] at hx
        | cons _ _ =>
          simp only [hFj, List.tail_cons] at hx
          exact hFall j x (by rw [hFj]; exact List.mem_cons_of_mem _ hx)
      have ⟨hP2, hPall⟩ := pairUp_mem_prop htail_all P hPL
      match P with
      | [a, b] =>
        have ha := hPall a (List.mem_cons_self ..)
        have hb := hPall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨by simp, by simp [sumList, AbGrp.add_zero, mod2_c4_add, ha, hb, add_self_zmod3_2]⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at hP2
    -- Step 4: transversal check
    have hXok : ∀ j : Fin 7, mod2_c4 ((mkSplit F hFne).2 j) = v7 j := by
      intro j
      exact hFall j _ (List.head_mem (hFne j))
    exact ⟨hPlen, hPok, hXok, hP_all⟩
  -- Build the base split from F = fiber.
  let base := mkSplit fiber hfiber_ne
  have ⟨hPlen, hPok, hXok, hPB⟩ := hmkSplit_ok fiber hfiber_ne (fun j ↦ List.Perm.refl _)
  refine ⟨base.1, base.2, hPlen, hPok, hXok, hPB, ?_, ?_⟩
  · -- Swap property: if x ∈ B has mod2_c4 x = v7 j, |fiber j| >= 3, and x ≠ base.2 j,
    -- put x at the head of fiber j.
    intro j x hxB hxmod _ _
    have hxfib : x ∈ fiber j := List.mem_filter.mpr ⟨hxB, beq_iff_eq.mpr hxmod⟩
    rcases List.append_of_mem hxfib with ⟨p1, p2, hfib_eq⟩
    let F' : Fin 7 → List (ZMod3 4 4 4) := fun i ↦ if i = j then x :: (p1 ++ p2) else fiber i
    have hF'ne : ∀ i : Fin 7, F' i ≠ [] := by
      intro i; by_cases hij : i = j
      · simp [F', hij]
      · simp [F', hij]; exact hfiber_ne i
    have hF'P : ∀ i : Fin 7, (F' i).Perm (fiber i) := by
      intro i; by_cases hij : i = j
      · subst hij; simp only [F', ↓reduceIte, hfib_eq]; exact List.perm_middle.symm
      · simp only [F', hij, ↓reduceIte]; exact List.Perm.refl _
    let alt := mkSplit F' hF'ne
    have ⟨h1, h2, h3, h4⟩ := hmkSplit_ok F' hF'ne hF'P
    refine ⟨alt.1, alt.2, h1, h2, h3, h4, ?_, ?_⟩
    · simp [alt, mkSplit, F']
    · intro i hij; simp [alt, base, mkSplit, F', hij]
  · -- Constant-coset count property: if all elements of fiber j equal X j, then count of v7 j in Psums = q_j.
    intro hconst j
    -- Every pair in pairUp (fiber i).tail has both elements = base.2 i, so div2(sum) = v7 i.
    have hpair_div2 : ∀ (i : Fin 7) (P : List (ZMod3 4 4 4)), P ∈ pairUp (fiber i).tail →
        div2_c4 (sumList P) = v7 i := by
      intro i P hP
      have htail_eq : ∀ x ∈ (fiber i).tail, x = base.2 i := by
        intro x hx
        have hxf : x ∈ fiber i := by
          cases hf : fiber i with
          | nil => simp [hf] at hx
          | cons _ _ => simp only [hf, List.tail_cons] at hx; exact List.mem_cons_of_mem _ hx
        exact hconst i x (List.mem_filter.mp hxf).1 (hfiber_all i x hxf)
      have ⟨hP2, hPall⟩ := pairUp_mem_prop htail_eq P hP
      match P with
      | [a, b] =>
        have ha := hPall a (List.mem_cons_self ..)
        have hb := hPall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [ha, hb]
        simp only [sumList, AbGrp.add_zero, div2_double_eq_mod2]
        exact hXok i
      | [] | [_] | _ :: _ :: _ :: _ => simp at hP2
    have hcnt_pairUp : ∀ (i : Fin 7),
        ((pairUp (fiber i).tail).map (fun P ↦ div2_c4 (sumList P))).count (v7 j) =
        if i = j then (fiber i).tail.length / 2 else 0 := by
      intro i
      have hmap_const : (pairUp (fiber i).tail).map (fun P ↦ div2_c4 (sumList P)) =
          List.replicate (pairUp (fiber i).tail).length (v7 i) := by
        have hgen : ∀ {α β : Type} (L : List α) (f : α → β) (b : β),
            (∀ x ∈ L, f x = b) → L.map f = List.replicate L.length b := by
          intro α β L f b h; induction L with
          | nil => rfl
          | cons a as ih =>
            simp only [List.map_cons, List.length_cons, List.replicate_succ,
              h a (List.mem_cons_self ..), ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]
        exact hgen _ _ (v7 i) (hpair_div2 i)
      rw [hmap_const, List.count_replicate]
      have hte : (fiber i).tail.length % 2 = 0 := by
        have h1 := hfiber_len i; have h2 := hodd i
        cases hf : fiber i with
        | nil => exact absurd hf (hfiber_ne i)
        | cons _ _ => simp [hf] at h1; simp; omega
      have hlen_p := pairUp_length _ hte
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · have hne : (v7 i == v7 j) = false := beq_false_of_ne (fun h ↦ hij (v7_inj h))
        simp [hij, hne]
    simp only [base, mkSplit, all7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.map_append, List.count_append, List.count_nil, Nat.add_zero, hcnt_pairUp]
    have htail_len : ∀ i : Fin 7, (fiber i).tail.length = (B.map mod2_c4).count (v7 i) - 1 := by
      intro i
      have h1 := hfiber_len i
      cases hf : fiber i with
      | nil => exact absurd hf (hfiber_ne i)
      | cons _ _ => simp [hf] at h1; simp; omega
    have hj_cases : ∀ j : Fin 7,
        (if (0 : Fin 7) = j then (fiber 0).tail.length / 2 else 0) +
        ((if (1 : Fin 7) = j then (fiber 1).tail.length / 2 else 0) +
        ((if (2 : Fin 7) = j then (fiber 2).tail.length / 2 else 0) +
        ((if (3 : Fin 7) = j then (fiber 3).tail.length / 2 else 0) +
        ((if (4 : Fin 7) = j then (fiber 4).tail.length / 2 else 0) +
        ((if (5 : Fin 7) = j then (fiber 5).tail.length / 2 else 0) +
         (if (6 : Fin 7) = j then (fiber 6).tail.length / 2 else 0)))))) =
        (fiber j).tail.length / 2 := by
      intro ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp
    rw [hj_cases j, htail_len j]
    have h2 := hodd j
    omega

/-- Helper version of Lemma A requiring only EXACT length L + 1 on zero-sum sequences. -/
private theorem dk_of_zero_sum_exact {G : Type} [AbGrp G] [DecidableEq G] {k L : Nat}
    (hchar : ∀ B : List G, B.length = L + 1 → sumList B = AbGrp.zero →
      HasKDisjointZeroSums B (k + 1)) :
    ∀ S : List G, S.length ≥ L → HasKDisjointZeroSums S k := by
  intro S hS
  let S0 := S.take L
  have hS0len : S0.length = L := by simp [S0, List.length_take, Nat.min_eq_left hS]
  have hS0sub : ∃ extra, (S0 ++ extra).Perm S := ⟨S.drop L, by rw [List.take_append_drop]⟩
  apply hasKDisjointZeroSums_sub hS0sub
  let g := AbGrp.neg (sumList S0)
  have hsum : sumList (g :: S0) = AbGrp.zero := by simp [sumList, g, AbGrp.neg_add_cancel]
  rcases hchar (g :: S0) (by simp [hS0len]) hsum with ⟨Us, hUs_len, hUs_ok, rem, hP⟩
  rcases drop_one_block_for_extra hUs_len hP with ⟨Us', hUs'_len, hUs'_sub, rem', hP'⟩
  exact ⟨Us', hUs'_len, fun U hU ↦ hUs_ok U (hUs'_sub U hU), rem', hP'⟩

/-- Upper bound: D_2(C_4^3) <= 16 (Proposition 10 of the paper, case k = 2). -/
theorem d2_c4_cube_upper :
    ∀ S : List (ZMod3 4 4 4), S.length ≥ 16 → HasKDisjointZeroSums S 2 := by
  apply dk_of_zero_sum_exact
  intro T hTlen hTsum
  by_cases h3 : HasKDisjointZeroSums T 3
  · exact h3
  · exfalso
    have ⟨⟨h0, hodd⟩, hcouple⟩ := c4_cube_coupling (k := 2) (by omega) hTlen hTsum h3
    rcases build_coset_pairing (k := 2) hTlen h0 hodd with
      ⟨Ps, X, hPslen, hPok, hXok, hPT, _, _⟩
    have ⟨hall_odd, _, _⟩ := hcouple Ps X hPslen hPok hXok hPT
    let Psums := Ps.map (fun P ↦ div2_c4 (sumList P))
    have hlen5 : Psums.length = 5 := by simp [Psums, hPslen]
    have hge1 : ∀ j : Fin 7, Psums.count (v7 j) ≥ 1 := fun j ↦ by
      have := hall_odd j; dsimp only [Psums]; omega
    have hsum_le : ∀ L : List (ZMod3 2 2 2),
        L.count (v7 0) + L.count (v7 1) + L.count (v7 2) + L.count (v7 3) +
        L.count (v7 4) + L.count (v7 5) + L.count (v7 6) ≤ L.length := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih =>
        have h1 : ∀ y : ZMod3 2 2 2,
            (if y == v7 0 then 1 else 0) + (if y == v7 1 then 1 else 0) +
            (if y == v7 2 then 1 else 0) + (if y == v7 3 then 1 else 0) +
            (if y == v7 4 then 1 else 0) + (if y == v7 5 then 1 else 0) +
            (if y == v7 6 then 1 else 0) ≤ 1 := by
          intro y; rw [← c2cube_v_idx y]; generalize c2cube_idx y = idx; revert idx; decide
        have hy := h1 x
        simp only [List.count_cons, List.length_cons]
        omega
    have := hsum_le Psums
    have := hge1 0; have := hge1 1; have := hge1 2; have := hge1 3
    have := hge1 4; have := hge1 5; have := hge1 6
    omega

/-- Helper: if all7.map X and all7.map X' agree everywhere except at j, and both sum to 0, then X j = X' j. -/
private theorem sumAll_cancel_single (X X' : Fin 7 → ZMod3 4 4 4) (j : Fin 7)
    (hother : ∀ i : Fin 7, i ≠ j → X' i = X i)
    (hsum1 : sumList (all7.map X) = AbGrp.zero)
    (hsum2 : sumList (all7.map X') = AbGrp.zero) : X' j = X j := by
  have hmem : j ∈ all7 := (by decide : ∀ i : Fin 7, i ∈ all7) j
  rcases List.append_of_mem hmem with ⟨p1, p2, hall_eq⟩
  have hnodup : j ∉ p1 ++ p2 := by
    have hcnt : all7.count j = 1 := (by decide : ∀ i : Fin 7, all7.count i = 1) j
    rw [hall_eq, List.count_append, List.count_cons_self] at hcnt
    intro h
    have hpos : (p1 ++ p2).count j > 0 := List.count_pos_iff.mpr h
    rw [List.count_append] at hpos; omega
  have heq_rest : (p1 ++ p2).map X' = (p1 ++ p2).map X := by
    apply List.map_congr_left
    intro i hi
    exact hother i (fun heq ↦ hnodup (heq ▸ hi))
  have h1 : AbGrp.add (X j) (sumList ((p1 ++ p2).map X)) = AbGrp.zero := by
    have hp : (all7.map X).Perm (X j :: (p1 ++ p2).map X) := by
      rw [hall_eq, List.map_append, List.map_cons, List.map_append]
      exact List.perm_middle
    rw [← sumList_cons, ← sumList_perm hp, hsum1]
  have h2 : AbGrp.add (X' j) (sumList ((p1 ++ p2).map X)) = AbGrp.zero := by
    have hp : (all7.map X').Perm (X' j :: (p1 ++ p2).map X') := by
      rw [hall_eq, List.map_append, List.map_cons, List.map_append]
      exact List.perm_middle
    rw [← heq_rest, ← sumList_cons, ← sumList_perm hp, hsum2]
  have h3 := congrArg (fun z ↦ AbGrp.add z (AbGrp.neg (sumList ((p1 ++ p2).map X)))) (h2.trans h1.symm)
  rw [AbGrp.add_assoc, AbGrp.add_neg_cancel, AbGrp.add_zero,
      AbGrp.add_assoc, AbGrp.add_neg_cancel, AbGrp.add_zero] at h3
  exact h3

/-- Upper bound: D_3(C_4^3) <= 20 (Proposition 10 of the paper, case k = 3; uses D(C_4^3) = 10). -/
theorem d3_c4_cube_upper :
    ∀ S : List (ZMod3 4 4 4), S.length ≥ 20 → HasKDisjointZeroSums S 3 := by
  apply dk_of_zero_sum_exact
  intro B hBlen hBsum
  by_cases h4 : HasKDisjointZeroSums B 4
  · exact h4
  · exfalso
    have ⟨⟨h0, hodd⟩, hcouple⟩ := c4_cube_coupling (k := 3) (by omega) hBlen hBsum h4
    rcases build_coset_pairing (k := 3) hBlen h0 hodd with
      ⟨Ps, X, hPslen, hPok, hXok, hPB, hswap, hconst_cnt⟩
    have ⟨hall_odd, hsumX0, hline_nz⟩ := hcouple Ps X hPslen hPok hXok hPB
    -- Step 1: Prove every element x ∈ B in coset j equals X j.
    have hconst : ∀ j : Fin 7, ∀ x ∈ B, mod2_c4 x = v7 j → x = X j := by
      intro j x hxB hxmod
      by_cases hxe : x = X j
      · exact hxe
      · exfalso
        -- Since x ∈ B and X j ∈ B (as X j ∈ all7.map X ⊆ B) and x ≠ X j, both lie in fiber j,
        -- so fiber j has length >= 2; since its length is odd, it has length >= 3.
        have hXj_mem : X j ∈ B := by
          apply hPB.subset
          apply List.mem_append_right
          exact List.mem_map_of_mem ((by decide : ∀ i : Fin 7, i ∈ all7) j)
        have hfib_ge2 : (B.filter (fun g ↦ mod2_c4 g == v7 j)).length ≥ 2 := by
          have hx_in : x ∈ B.filter (fun g ↦ mod2_c4 g == v7 j) :=
            List.mem_filter.mpr ⟨hxB, beq_iff_eq.mpr hxmod⟩
          have hXj_in : X j ∈ B.filter (fun g ↦ mod2_c4 g == v7 j) :=
            List.mem_filter.mpr ⟨hXj_mem, beq_iff_eq.mpr (hXok j)⟩
          rcases List.append_of_mem hx_in with ⟨p1, p2, hp⟩
          have hXj_in2 : X j ∈ p1 ++ p2 := by
            rw [hp] at hXj_in
            rcases List.mem_append.mp hXj_in with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with heq | h3
              · exact absurd heq.symm hxe
              · exact List.mem_append_right _ h3
          have hpos : (p1 ++ p2).length ≥ 1 := by
            cases hpp : p1 ++ p2 with
            | nil => rw [hpp] at hXj_in2; nomatch hXj_in2
            | cons _ _ => simp
          rw [hp, List.length_append, List.length_cons]
          rw [List.length_append] at hpos
          omega
        have hfib_odd : (B.filter (fun g ↦ mod2_c4 g == v7 j)).length % 2 = 1 := by
          have hlen_eq : ∀ L : List (ZMod3 4 4 4),
              (L.filter (fun g ↦ mod2_c4 g == v7 j)).length = (L.map mod2_c4).count (v7 j) := by
            intro L; induction L with
            | nil => rfl
            | cons g gs ih =>
              simp only [List.filter_cons, List.map_cons, List.count_cons]
              cases (mod2_c4 g == v7 j) <;> simp <;> omega
          rw [hlen_eq B]; exact hodd j
        have hfib_ge3 : (B.filter (fun g ↦ mod2_c4 g == v7 j)).length ≥ 3 := by omega
        rcases hswap j x hxB hxmod hfib_ge3 hxe with
          ⟨Ps', X', hPs'len, hPs'ok, hX'ok, hPB', hX'j, hX'other⟩
        have ⟨_, hsumX'0, _⟩ := hcouple Ps' X' hPs'len hPs'ok hX'ok hPB'
        have heq := sumAll_cancel_single X X' j hX'other hsumX0 hsumX'0
        rw [hX'j] at heq
        exact hxe heq
    -- Step 2: Therefore (B.map mod2_c4).count (v7 j) / 2 is ODD (>= 1) for all 7 j,
    -- and sums to 7, forcing (B.map mod2_c4).count (v7 j) = 3 for all 7 j.
    have hcnt_q := hconst_cnt hconst
    have hq_ge1 : ∀ j : Fin 7, (B.map mod2_c4).count (v7 j) / 2 ≥ 1 := by
      intro j
      have h1 := hall_odd j
      rw [hcnt_q j] at h1
      omega
    have hcnt_sum : (B.map mod2_c4).count (v7 0) + (B.map mod2_c4).count (v7 1) +
        (B.map mod2_c4).count (v7 2) + (B.map mod2_c4).count (v7 3) +
        (B.map mod2_c4).count (v7 4) + (B.map mod2_c4).count (v7 5) +
        (B.map mod2_c4).count (v7 6) = 21 := by
      have htot : ∀ L : List (ZMod3 2 2 2), L.count AbGrp.zero = 0 →
          L.count (v7 0) + L.count (v7 1) + L.count (v7 2) + L.count (v7 3) +
          L.count (v7 4) + L.count (v7 5) + L.count (v7 6) = L.length := by
        intro L hL0; induction L with
        | nil => simp
        | cons y ys ih =>
          have hy0 : y ≠ AbGrp.zero := fun h ↦ by
            rw [h, List.count_cons_self] at hL0; omega
          have hys0 : ys.count AbGrp.zero = 0 := by
            rw [List.count_cons, beq_false_of_ne hy0] at hL0; simp at hL0; exact hL0
          have h1 : ∀ z : ZMod3 2 2 2, z ≠ AbGrp.zero →
              (if z == v7 0 then 1 else 0) + (if z == v7 1 then 1 else 0) +
              (if z == v7 2 then 1 else 0) + (if z == v7 3 then 1 else 0) +
              (if z == v7 4 then 1 else 0) + (if z == v7 5 then 1 else 0) +
              (if z == v7 6 then 1 else 0) = 1 := by
            intro z hz; rw [← c2cube_v_idx z] at hz ⊢
            generalize c2cube_idx z = idx at hz ⊢; revert idx hz; decide
          have hy1 := h1 y hy0
          have hys := ih hys0
          simp only [List.count_cons, List.length_cons]
          omega
      have h21 := htot (B.map mod2_c4) h0
      simp only [List.length_map, hBlen] at h21
      exact h21
    have hcnt3 : ∀ j : Fin 7, (B.map mod2_c4).count (v7 j) = 3 := by
      have hge3 : ∀ j : Fin 7, (B.map mod2_c4).count (v7 j) ≥ 3 := by
        intro j; have := hq_ge1 j; have := hodd j; omega
      have h0 := hge3 0; have h1 := hge3 1; have h2 := hge3 2; have h3 := hge3 3
      have h4 := hge3 4; have h5 := hge3 5; have h6 := hge3 6
      have heq0 : (B.map mod2_c4).count (v7 0) = 3 := by omega
      have heq1 : (B.map mod2_c4).count (v7 1) = 3 := by omega
      have heq2 : (B.map mod2_c4).count (v7 2) = 3 := by omega
      have heq3 : (B.map mod2_c4).count (v7 3) = 3 := by omega
      have heq4 : (B.map mod2_c4).count (v7 4) = 3 := by omega
      have heq5 : (B.map mod2_c4).count (v7 5) = 3 := by omega
      have heq6 : (B.map mod2_c4).count (v7 6) = 3 := by omega
      intro ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ => exact heq0
      | 1, _ => exact heq1
      | 2, _ => exact heq2
      | 3, _ => exact heq3
      | 4, _ => exact heq4
      | 5, _ => exact heq5
      | 6, _ => exact heq6
    -- Step 3: Hence B is a permutation of X^3 = (all7.map X) ++ (all7.map X) ++ (all7.map X).
    let X3 : List (ZMod3 4 4 4) := all7.map X ++ all7.map X ++ all7.map X
    have hX_inj : ∀ i j : Fin 7, X i = X j → i = j := fun i j h ↦ by
      have h1 := congrArg mod2_c4 h; rw [hXok i, hXok j] at h1; exact v7_inj h1
    have hBX3 : B.Perm X3 := by
      rw [List.perm_iff_count]
      intro g
      by_cases hgB : g ∈ B
      · have hgnz : mod2_c4 g ≠ AbGrp.zero := fun hz ↦ by
          have : (B.map mod2_c4).count AbGrp.zero > 0 := List.count_pos_iff.mpr (List.mem_map.mpr ⟨g, hgB, hz⟩)
          omega
        let j := v7_of_nz (mod2_c4 g)
        have hj : mod2_c4 g = v7 j := (v7_of_nz_spec hgnz).symm
        have hg_eq : g = X j := hconst j g hgB hj
        -- B.count (X j) = (B.map mod2_c4).count (v7 j) = 3.
        have hcntB : B.count (X j) = (B.map mod2_c4).count (v7 j) := by
          have hgen : ∀ L : List (ZMod3 4 4 4),
              (∀ x ∈ L, mod2_c4 x = v7 j → x = X j) →
              L.count (X j) = (L.map mod2_c4).count (v7 j) := by
            intro L hL; induction L with
            | nil => rfl
            | cons a as ih =>
              simp only [List.count_cons, List.map_cons]
              have iha := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
              by_cases ha : a = X j
              · subst ha; simp [hXok j, iha]
              · have hne : mod2_c4 a ≠ v7 j := fun hm ↦ ha (hL a (List.mem_cons_self ..) hm)
                simp [beq_false_of_ne ha, beq_false_of_ne hne, iha]
          exact hgen B (hconst j)
        have hcntX3 : X3.count (X j) = 3 := by
          have hcnt1 : (all7.map X).count (X j) = 1 := by
            have hgen : ∀ L : List (Fin 7), (L.map X).count (X j) = L.count j := by
              intro L; induction L with
              | nil => rfl
              | cons a as ih =>
                simp only [List.map_cons, List.count_cons, ih]
                by_cases ha : a = j
                · subst ha; simp
                · have hne : X a ≠ X j := fun h ↦ ha (hX_inj a j h)
                  simp [beq_false_of_ne ha, beq_false_of_ne hne]
            rw [hgen]; exact (by decide : ∀ i : Fin 7, all7.count i = 1) j
          simp [X3, List.count_append, hcnt1]
        rw [hg_eq, hcntB, hcnt3 j, hcntX3]
      · -- g ∉ B => B.count g = 0 AND g ∉ X3 (since every X j is in B.)
        have hcntB : B.count g = 0 := List.count_eq_zero.mpr hgB
        have hg_not_X3 : g ∉ X3 := by
          intro hmem
          have hg_in_all : g ∈ all7.map X := by
            simp only [X3, List.mem_append] at hmem
            rcases hmem with (h | h) | h <;> exact h
          exact hgB (hPB.subset (List.mem_append_right _ hg_in_all))
        rw [hcntB, List.count_eq_zero.mpr hg_not_X3]
    -- Step 4: Define f : Fin 7 → Fin 7 by v7 (f l) = div2_c4 (sumList ((fanoLine l).map X)).
    let f : Fin 7 → Fin 7 := fun l ↦ v7_of_nz (div2_c4 (sumList ((fanoLine l).map X)))
    have hf_spec : ∀ l : Fin 7, v7 (f l) = div2_c4 (sumList ((fanoLine l).map X)) :=
      fun l ↦ v7_of_nz_spec (hline_nz l)
    have hmod_line : ∀ l : Fin 7, mod2_c4 (sumList ((fanoLine l).map X)) = AbGrp.zero := by
      intro l
      rw [← sumList_map_mod2, List.map_map]
      have : (fanoLine l).map (mod2_c4 ∘ X) = (fanoLine l).map v7 := List.map_congr_left (fun j _ ↦ hXok j)
      rw [this, fanoLine_sum_zero]
    -- Verify the Fano incidence equation ∑_{l ∋ p} v7(f l) = v7 p.
    have hf_inc : ∀ p : Fin 7,
        let (l1, l2, l3) := linesThrough p
        AbGrp.add (AbGrp.add (v7 (f l1)) (v7 (f l2))) (v7 (f l3)) = v7 p := by
      intro p
      have hperm := (linesThrough_perm p).map X
      have hsum_eq := sumList_perm hperm
      simp only [List.map_append, List.map_cons, sumList_append, sumList_cons] at hsum_eq
      dsimp only
      let l1 := (linesThrough p).1
      let l2 := (linesThrough p).2.1
      let l3 := (linesThrough p).2.2
      have hsum_eq' :
          AbGrp.add (AbGrp.add (sumList ((fanoLine l1).map X)) (sumList ((fanoLine l2).map X)))
                    (sumList ((fanoLine l3).map X)) =
          AbGrp.add (X p) (X p) := by
        rw [hsumX0, AbGrp.add_zero] at hsum_eq
        simpa [l1, l2, l3, linesThrough, AbGrp.add_assoc] using hsum_eq
      have hm12 : mod2_c4 (AbGrp.add (sumList ((fanoLine l1).map X)) (sumList ((fanoLine l2).map X))) = AbGrp.zero := by
        rw [mod2_c4_add, hmod_line l1, hmod_line l2, AbGrp.zero_add]
      change AbGrp.add (AbGrp.add (v7 (f l1)) (v7 (f l2))) (v7 (f l3)) = v7 p
      rw [hf_spec l1, hf_spec l2, hf_spec l3,
          ← div2_add_of_mod2_zero (hmod_line l1) (hmod_line l2),
          ← div2_add_of_mod2_zero hm12 (hmod_line l3),
          hsum_eq', div2_double_eq_mod2, hXok p]
    -- Step 5: Apply Fano Lemma 2 to obtain two disjoint length-5 zero-sums U1, U2 in X^3.
    rcases fano_disjoint_pair_exists f hf_inc with ⟨l1, l2, hl12, hfl12, hf1_ne, hf2_ne⟩
    let idxU1 : List (Fin 7) := fanoLine l1 ++ [f l1, f l1]
    let idxU2 : List (Fin 7) := fanoLine l2 ++ [f l2, f l2]
    let U1 : List (ZMod3 4 4 4) := idxU1.map X
    let U2 : List (ZMod3 4 4 4) := idxU2.map X
    have hU_ok : ∀ l : Fin 7, ((fanoLine l ++ [f l, f l]).map X).length = 5 ∧
        sumList ((fanoLine l ++ [f l, f l]).map X) = AbGrp.zero := by
      intro l
      have hlen3 : ∀ l : Fin 7, (fanoLine l).length = 3 := by decide
      refine ⟨by simp [hlen3 l], ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, sumList_append, sumList_cons,
        sumList_nil, AbGrp.add_zero]
      have h2f : AbGrp.add (X (f l)) (X (f l)) = mul2_c2 (v7 (f l)) := by
        have hm : mod2_c4 (AbGrp.add (X (f l)) (X (f l))) = AbGrp.zero := by
          rw [mod2_c4_add, add_self_zmod3_2]
        rw [← mul2_div2_c4 _ hm, div2_double_eq_mod2, hXok (f l)]
      rw [h2f, hf_spec l, mul2_div2_c4 _ (hmod_line l), ← mul2_div2_c4 (sumList ((fanoLine l).map X)) (hmod_line l),
          ← mul2_c2_add, add_self_zmod3_2, mul2_c2_zero]
    have hU1len : U1.length = 5 := (hU_ok l1).1
    have hU1sum : sumList U1 = AbGrp.zero := (hU_ok l1).2
    have hU2len : U2.length = 5 := (hU_ok l2).1
    have hU2sum : sumList U2 = AbGrp.zero := (hU_ok l2).2
    -- Check that every index j : Fin 7 appears at most 3 times in idxU1 ++ idxU2.
    have hcnt_le3 : ∀ j : Fin 7, (idxU1 ++ idxU2).count j ≤ 3 := by
      intro j
      have hnodup_line : ∀ l j : Fin 7, (fanoLine l).count j ≤ 1 := by decide
      have hInter_unique : ∀ l1 l2 j : Fin 7, l1 ≠ l2 →
          j ∈ fanoLine l1 → j ∈ fanoLine l2 → j = lineInter l1 l2 := by decide
      have hc1 : (fanoLine l1).count j ≤ 1 := hnodup_line l1 j
      have hc2 : (fanoLine l2).count j ≤ 1 := hnodup_line l2 j
      simp only [idxU1, idxU2, List.count_append, List.count_cons, List.count_nil]
      by_cases hj1 : f l1 = j
      · have hj2 : f l2 ≠ j := fun h ↦ hfl12 (hj1.trans h.symm)
        have hbf2 : (f l2 == j) = false := beq_false_of_ne hj2
        simp only [hj1, beq_self_eq_true, ↓reduceIte, hbf2, Bool.false_eq_true]
        -- Need (fanoLine l1).count j + (fanoLine l2).count j <= 1.
        by_cases hm1 : j ∈ fanoLine l1
        · by_cases hm2 : j ∈ fanoLine l2
          · exfalso
            have := hInter_unique l1 l2 j hl12 hm1 hm2
            exact hf1_ne (hj1.trans this)
          · have h0 := List.count_eq_zero.mpr hm2; omega
        · have h0 := List.count_eq_zero.mpr hm1; omega
      · have hbf1 : (f l1 == j) = false := beq_false_of_ne hj1
        by_cases hj2 : f l2 = j
        · simp only [hbf1, hj2, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
          by_cases hm1 : j ∈ fanoLine l1
          · by_cases hm2 : j ∈ fanoLine l2
            · exfalso
              have := hInter_unique l1 l2 j hl12 hm1 hm2
              exact hf2_ne (hj2.trans this)
            · have h0 := List.count_eq_zero.mpr hm2; omega
          · have h0 := List.count_eq_zero.mpr hm1; omega
        · have hbf2 : (f l2 == j) = false := beq_false_of_ne hj2
          simp only [hbf1, hbf2, Bool.false_eq_true, ↓reduceIte]; omega
    -- Construct complement idxC of idxU1 ++ idxU2 in all7 ++ all7 ++ all7.
    let idxC : List (Fin 7) :=
      (all7.map (fun j ↦ List.replicate (3 - (idxU1 ++ idxU2).count j) j)).flatten
    have hidx_perm : ((idxU1 ++ idxU2) ++ idxC).Perm (all7 ++ all7 ++ all7) := by
      rw [List.perm_iff_count]
      intro j
      have hcnt_all7 : ∀ j : Fin 7, all7.count j = 1 := by decide
      have hcnt_idxC : idxC.count j = 3 - (idxU1 ++ idxU2).count j := by
        simp only [idxC, all7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.count_append, List.count_replicate, List.count_nil, Nat.add_zero]
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
      have hall3 : (all7 ++ all7 ++ all7).count j = 3 := by
        simp [List.count_append, hcnt_all7 j]
      rw [List.count_append, hcnt_idxC, hall3]
      have := hcnt_le3 j
      omega
    let C : List (ZMod3 4 4 4) := idxC.map X
    have hP_U12C : ((U1 ++ U2) ++ C).Perm B := by
      have h1 : ((U1 ++ U2) ++ C).Perm X3 := by
        simpa [U1, U2, C, X3, List.map_append] using hidx_perm.map X
      exact h1.trans hBX3.symm
    -- Step 6: C has length 11 and sum 0. Peel 1 element and apply Olson's Theorem to the remaining 10.
    have hClen : C.length = 11 := by
      have h1 := hP_U12C.length_eq
      simp only [List.length_append, hU1len, hU2len, hBlen] at h1
      omega
    have hCsum : sumList C = AbGrp.zero := by
      have h1 := sumList_perm hP_U12C
      rw [sumList_append, sumList_append, hU1sum, hU2sum, AbGrp.zero_add, AbGrp.zero_add, hBsum] at h1
      exact h1
    match hCeq : C with
    | [] => simp at hClen
    | c0 :: C' =>
      have hC'len : C'.length ≥ 10 := by simp at hClen; omega
      rcases d1_c4_cube_upper C' hC'len with ⟨Us3, hUs3len, hUs3ok, rem3, hP3⟩
      match Us3 with
      | [U3] =>
        have ⟨hU3ne, hU3sum⟩ := hUs3ok U3 (List.mem_cons_self ..)
        let U4 := c0 :: rem3
        have hP3' : (U3 ++ U4).Perm (c0 :: C') := by
          have h1 : (U3 ++ (c0 :: rem3)).Perm (c0 :: (U3 ++ rem3)) := List.perm_middle
          exact h1.trans (List.Perm.cons c0 (by simpa using hP3))
        have hU4sum : sumList U4 = AbGrp.zero := by
          have hs := sumList_perm hP3'
          rw [sumList_append, hU3sum, AbGrp.zero_add, hCsum] at hs
          exact hs
        apply h4
        refine ⟨[U1, U2, U3, U4], rfl, ?_, [], ?_⟩
        · intro U hU
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
          rcases hU with rfl | rfl | rfl | rfl
          · exact ⟨fun h ↦ by simp [h] at hU1len, hU1sum⟩
          · exact ⟨fun h ↦ by simp [h] at hU2len, hU2sum⟩
          · exact ⟨hU3ne, hU3sum⟩
          · exact ⟨by simp [U4], hU4sum⟩
        · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
          have hassoc : U1 ++ (U2 ++ (U3 ++ U4)) = (U1 ++ U2) ++ (U3 ++ U4) := by
            simp [List.append_assoc]
          rw [hassoc]
          exact (List.Perm.append_left (U1 ++ U2) hP3').trans hP_U12C
      | [] => simp at hUs3len
      | _ :: _ :: _ => simp at hUs3len

/-! ## Section 7: Assembly of All Main All-k and All-n Theorems -/

/-- Theorem 1 of the paper: D_k(C_4^3) = 4k + 8 for all k >= 2. -/
theorem davenport_k_c4_cube_upper :
    ∀ k ≥ 2, ∀ S : List (ZMod3 4 4 4), S.length ≥ 4 * k + 8 → HasKDisjointZeroSums S k := by
  intro k hk
  match k with
  | 0 | 1 => omega
  | 2 => exact d2_c4_cube_upper
  | 3 => exact d3_c4_cube_upper
  | n + 4 =>
    have ih := davenport_k_c4_cube_upper (n + 3) (by omega)
    have hstep := dk_recurrence (k := n + 3) (L := 4 * (n + 3) + 8) (e := 4) (eta := 22)
      ih eta_c4_cube_upper (by omega)
    intro S hS
    exact hstep S (by omega)

theorem davenport_k_c4_cube :
    ∀ k ≥ 2, IsDavenportK (ZMod3 4 4 4) k (4 * k + 8) := by
  intro k hk
  refine ⟨davenport_k_c4_cube_upper k hk, ?_⟩
  rcases davenport_k_lower_general 4 1 k (by omega) (by omega) hk with ⟨S, hlen, hno⟩
  refine ⟨S, ?_, hno⟩
  simp at hlen; omega

/-- Theorem 3 of the paper for all n >= 1, k >= 2, with the rank-two upper bound as hypothesis:
    D_k(C_4 x C_{4n} x C_{4n}) = 4(k + 1)n + 4. -/
theorem davenport_k_c4_general_n (n k : Nat) [NeZero n]
    (hn : n ≥ 1) (hk : k ≥ 2)
    (hrank2 : ∀ T : List (ZMod2 n n), T.length ≥ (k + 1) * n - 1 → HasKDisjointZeroSums T k) :
    IsDavenportK (ZMod3 4 (4 * n) (4 * n)) k (4 * (k + 1) * n + 4) := by
  refine ⟨?_, ?_⟩
  · -- Upper bound via φ : C_4 x C_{4n} x C_{4n} → C_4^3 (mod 4) with kernel C_n^2.
    let φ : ZMod3 4 (4 * n) (4 * n) → ZMod3 4 4 4 := fun x ↦
      (x.1, ⟨x.2.1.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨x.2.2.val % 4, Nat.mod_lt _ (by decide)⟩)
    let ψ : ZMod2 n n → ZMod3 4 (4 * n) (4 * n) := fun c ↦
      (0, ⟨4 * c.1.val, by have := c.1.isLt; omega⟩, ⟨4 * c.2.val, by have := c.2.isLt; omega⟩)
    let ψ_inv : ZMod3 4 (4 * n) (4 * n) → ZMod2 n n := fun x ↦
      (⟨x.2.1.val / 4, by have := x.2.1.isLt; omega⟩, ⟨x.2.2.val / 4, by have := x.2.2.isLt; omega⟩)
    have hφ_zero : φ AbGrp.zero = AbGrp.zero :=
      Prod.ext rfl (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    have hφ_add : ∀ x y : ZMod3 4 (4 * n) (4 * n), φ (AbGrp.add x y) = AbGrp.add (φ x) (φ y) := by
      intro ⟨x1, ⟨x2, _⟩, ⟨x3, _⟩⟩ ⟨y1, ⟨y2, _⟩, ⟨y3, _⟩⟩
      have hmod4 : ∀ u v : Nat, ((u + v) % (4 * n)) % 4 = (u % 4 + v % 4) % 4 := by
        intro u v; rw [Nat.mod_mul_right_mod]; omega
      exact Prod.ext rfl (Prod.ext (Fin.ext (hmod4 x2 y2)) (Fin.ext (hmod4 x3 y3)))
    have hψ_zero : ψ AbGrp.zero = AbGrp.zero :=
      Prod.ext rfl (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    have hψ_add : ∀ x y : ZMod2 n n, ψ (AbGrp.add x y) = AbGrp.add (ψ x) (ψ y) := by
      intro ⟨⟨x1, _⟩, ⟨x2, _⟩⟩ ⟨⟨y1, _⟩, ⟨y2, _⟩⟩
      have hmul4 : ∀ u v : Nat, 4 * ((u + v) % n) = (4 * u + 4 * v) % (4 * n) := by
        intro u v; rw [← Nat.mul_add, Nat.mul_mod_mul_left]
      exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext (hmul4 x1 y1)) (Fin.ext (hmul4 x2 y2)))
    have hker : ∀ g : ZMod3 4 (4 * n) (4 * n), φ g = AbGrp.zero → ψ (ψ_inv g) = g := by
      intro ⟨x1, ⟨x2, _⟩, ⟨x3, _⟩⟩ hg
      have h1 : x1 = 0 := congrArg (fun p ↦ p.1) hg
      have h2 : x2 % 4 = 0 := congrArg (fun p ↦ p.2.1.val) hg
      have h3 : x3 % 4 = 0 := congrArg (fun p ↦ p.2.2.val) hg
      exact Prod.ext h1.symm (Prod.ext (Fin.ext (by change 4 * (x2 / 4) = x2; omega))
                                       (Fin.ext (by change 4 * (x3 / 4) = x3; omega)))
    let m := (k + 1) * n - 1
    have hm2 : m ≥ 2 := by
      have : (k + 1) * n ≥ 3 := by
        calc (k + 1) * n ≥ 3 * 1 := Nat.mul_le_mul (by omega) hn
          _ = 3 := by decide
      omega
    have hlen_eq : 4 * m + 8 = 4 * (k + 1) * n + 4 := by
      have : (k + 1) * n ≥ 1 := Nat.mul_pos (by omega) (by omega)
      have hmul : 4 * ((k + 1) * n) = 4 * (k + 1) * n := (Nat.mul_assoc 4 (k + 1) n).symm
      omega
    intro S hS
    exact dk_of_hom φ hφ_zero hφ_add ψ hψ_zero hψ_add ψ_inv hker
      (davenport_k_c4_cube_upper m hm2) hrank2 S (by omega)
  · -- Lower bound directly from davenport_k_lower_general 4 n k.
    rcases davenport_k_lower_general 4 n k (by omega) hn hk with ⟨S, hlen, hno⟩
    refine ⟨S, ?_, hno⟩
    have hmul : (k + 1) * 4 * n = 4 * (k + 1) * n := by
      rw [Nat.mul_comm (k + 1) 4]
    omega

/-- Theorem 3 of the paper for n = 2^a (a >= 0), k >= 2, without hypothesis:
    D_k(C_4 x C_{4 * 2^a} x C_{4 * 2^a}) = 4(k + 1)2^a + 4. -/
theorem davenport_k_c4_pow2 (a k : Nat) (hk : k ≥ 2) :
    IsDavenportK (ZMod3 4 (4 * 2 ^ a) (4 * 2 ^ a)) k (4 * (k + 1) * 2 ^ a + 4) :=
  davenport_k_c4_general_n (2 ^ a) k (Nat.pow_pos (by decide)) hk
    (c2_pow2_sq_dk_upper a k (by omega))

/-- Additional upper bound for C_{4^a}^3 (a >= 1, k >= 2); not a claim of the paper:
    D_k(C_{4^a}^3) <= 4^a * k + 8 * (4^a - 1) / 3. -/
theorem davenport_k_c4_pow_upper (a : Nat) (ha : a ≥ 1) :
    ∀ k ≥ 2, ∀ S : List (ZMod3 (4 ^ a) (4 ^ a) (4 ^ a)),
      S.length ≥ 4 ^ a * k + 8 * (4 ^ a - 1) / 3 → HasKDisjointZeroSums S k := by
  match a with
  | 0 => omega
  | 1 =>
    intro k hk S hS
    exact davenport_k_c4_cube_upper k hk S (by simp at hS ⊢; omega)
  | b + 2 =>
    have ih := davenport_k_c4_pow_upper (b + 1) (by omega)
    intro k hk
    have hpow : 4 ^ (b + 2) = 4 * 4 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    let φ : ZMod3 (4 ^ (b + 2)) (4 ^ (b + 2)) (4 ^ (b + 2)) → ZMod3 4 4 4 := fun x ↦
      (⟨x.1.val % 4, Nat.mod_lt _ (by decide)⟩,
       ⟨x.2.1.val % 4, Nat.mod_lt _ (by decide)⟩,
       ⟨x.2.2.val % 4, Nat.mod_lt _ (by decide)⟩)
    let ψ : ZMod3 (4 ^ (b + 1)) (4 ^ (b + 1)) (4 ^ (b + 1)) →
        ZMod3 (4 ^ (b + 2)) (4 ^ (b + 2)) (4 ^ (b + 2)) := fun c ↦
      (⟨4 * c.1.val, by have := c.1.isLt; omega⟩,
       ⟨4 * c.2.1.val, by have := c.2.1.isLt; omega⟩,
       ⟨4 * c.2.2.val, by have := c.2.2.isLt; omega⟩)
    let ψ_inv : ZMod3 (4 ^ (b + 2)) (4 ^ (b + 2)) (4 ^ (b + 2)) →
        ZMod3 (4 ^ (b + 1)) (4 ^ (b + 1)) (4 ^ (b + 1)) := fun x ↦
      (⟨x.1.val / 4, by have := x.1.isLt; omega⟩,
       ⟨x.2.1.val / 4, by have := x.2.1.isLt; omega⟩,
       ⟨x.2.2.val / 4, by have := x.2.2.isLt; omega⟩)
    have hφ_zero : φ AbGrp.zero = AbGrp.zero :=
      Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    have hφ_add : ∀ x y, φ (AbGrp.add x y) = AbGrp.add (φ x) (φ y) := by
      intro ⟨⟨x1, _⟩, ⟨x2, _⟩, ⟨x3, _⟩⟩ ⟨⟨y1, _⟩, ⟨y2, _⟩, ⟨y3, _⟩⟩
      have hmod4 : ∀ u v : Nat, ((u + v) % 4 ^ (b + 2)) % 4 = (u % 4 + v % 4) % 4 := by
        intro u v; rw [hpow, Nat.mod_mul_right_mod]; omega
      exact Prod.ext (Fin.ext (hmod4 x1 y1)) (Prod.ext (Fin.ext (hmod4 x2 y2)) (Fin.ext (hmod4 x3 y3)))
    have hψ_zero : ψ AbGrp.zero = AbGrp.zero :=
      Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    have hψ_add : ∀ x y, ψ (AbGrp.add x y) = AbGrp.add (ψ x) (ψ y) := by
      intro ⟨⟨x1, _⟩, ⟨x2, _⟩, ⟨x3, _⟩⟩ ⟨⟨y1, _⟩, ⟨y2, _⟩, ⟨y3, _⟩⟩
      have hmul4 : ∀ u v : Nat, 4 * ((u + v) % 4 ^ (b + 1)) = (4 * u + 4 * v) % 4 ^ (b + 2) := by
        intro u v; rw [hpow, ← Nat.mul_add, Nat.mul_mod_mul_left]
      exact Prod.ext (Fin.ext (hmul4 x1 y1)) (Prod.ext (Fin.ext (hmul4 x2 y2)) (Fin.ext (hmul4 x3 y3)))
    have hker : ∀ g, φ g = AbGrp.zero → ψ (ψ_inv g) = g := by
      intro ⟨⟨x1, _⟩, ⟨x2, _⟩, ⟨x3, _⟩⟩ hg
      have h1 : x1 % 4 = 0 := congrArg (fun p ↦ p.1.val) hg
      have h2 : x2 % 4 = 0 := congrArg (fun p ↦ p.2.1.val) hg
      have h3 : x3 % 4 = 0 := congrArg (fun p ↦ p.2.2.val) hg
      exact Prod.ext (Fin.ext (by change 4 * (x1 / 4) = x1; omega))
        (Prod.ext (Fin.ext (by change 4 * (x2 / 4) = x2; omega))
                  (Fin.ext (by change 4 * (x3 / 4) = x3; omega)))
    let m := 4 ^ (b + 1) * k + 8 * (4 ^ (b + 1) - 1) / 3
    have hm2 : m ≥ 2 := by
      have : 4 ^ (b + 1) ≥ 4 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ b + 1)
        simpa using this
      have : 4 ^ (b + 1) * k ≥ 8 := Nat.mul_le_mul this hk
      omega
    have h3div : ∀ r : Nat, (4 ^ r - 1) % 3 = 0 := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        have hp : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 4 ^ r ≥ 1 := Nat.pow_pos (by decide)
        omega
    have hdiv_b1 := h3div (b + 1)
    have hdiv_b2 := h3div (b + 2)
    have hpos_b1 : 4 ^ (b + 1) ≥ 1 := Nat.pow_pos (by decide)
    have hlen_eq : 4 * m + 8 = 4 ^ (b + 2) * k + 8 * (4 ^ (b + 2) - 1) / 3 := by
      have hmul : 4 * (4 ^ (b + 1) * k) = 4 ^ (b + 2) * k := by rw [hpow, Nat.mul_assoc]
      omega
    intro S hS
    exact dk_of_hom φ hφ_zero hφ_add ψ hψ_zero hψ_add ψ_inv hker
      (davenport_k_c4_cube_upper m hm2) (ih k hk) S (by omega)

/-- Additional upper bound for C_{2 * 4^a}^3 (a >= 1, k >= 2); not a claim of the paper:
    D_k(C_{2 * 4^a}^3) <= 2 * 4^a * k + (16 * 4^a - 7) / 3.
    In particular at a = 1: D_k(C_8^3) <= 8k + 19 (within 1 of Freeze-Schmid lower bound 8k + 18.). -/
theorem davenport_k_c2_c4_pow_upper (a k : Nat) (ha : a ≥ 1) (hk : k ≥ 2) :
    ∀ S : List (ZMod3 (2 * 4 ^ a) (2 * 4 ^ a) (2 * 4 ^ a)),
      S.length ≥ 2 * 4 ^ a * k + (16 * 4 ^ a - 7) / 3 → HasKDisjointZeroSums S k := by
  let φ : ZMod3 (2 * 4 ^ a) (2 * 4 ^ a) (2 * 4 ^ a) → ZMod3 2 2 2 := fun x ↦
    (⟨x.1.val % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨x.2.1.val % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨x.2.2.val % 2, Nat.mod_lt _ (by decide)⟩)
  let ψ : ZMod3 (4 ^ a) (4 ^ a) (4 ^ a) → ZMod3 (2 * 4 ^ a) (2 * 4 ^ a) (2 * 4 ^ a) := fun c ↦
    (⟨2 * c.1.val, by have := c.1.isLt; omega⟩,
     ⟨2 * c.2.1.val, by have := c.2.1.isLt; omega⟩,
     ⟨2 * c.2.2.val, by have := c.2.2.isLt; omega⟩)
  let ψ_inv : ZMod3 (2 * 4 ^ a) (2 * 4 ^ a) (2 * 4 ^ a) → ZMod3 (4 ^ a) (4 ^ a) (4 ^ a) := fun x ↦
    (⟨x.1.val / 2, by have := x.1.isLt; omega⟩,
     ⟨x.2.1.val / 2, by have := x.2.1.isLt; omega⟩,
     ⟨x.2.2.val / 2, by have := x.2.2.isLt; omega⟩)
  have hφ_zero : φ AbGrp.zero = AbGrp.zero :=
    Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  have hφ_add : ∀ x y, φ (AbGrp.add x y) = AbGrp.add (φ x) (φ y) := by
    intro ⟨⟨x1, _⟩, ⟨x2, _⟩, ⟨x3, _⟩⟩ ⟨⟨y1, _⟩, ⟨y2, _⟩, ⟨y3, _⟩⟩
    have hmod2 : ∀ u v : Nat, ((u + v) % (2 * 4 ^ a)) % 2 = (u % 2 + v % 2) % 2 := by
      intro u v; rw [Nat.mod_mul_right_mod]; omega
    exact Prod.ext (Fin.ext (hmod2 x1 y1)) (Prod.ext (Fin.ext (hmod2 x2 y2)) (Fin.ext (hmod2 x3 y3)))
  have hψ_zero : ψ AbGrp.zero = AbGrp.zero :=
    Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  have hψ_add : ∀ x y, ψ (AbGrp.add x y) = AbGrp.add (ψ x) (ψ y) := by
    intro ⟨⟨x1, _⟩, ⟨x2, _⟩, ⟨x3, _⟩⟩ ⟨⟨y1, _⟩, ⟨y2, _⟩, ⟨y3, _⟩⟩
    have hmul2 : ∀ u v : Nat, 2 * ((u + v) % 4 ^ a) = (2 * u + 2 * v) % (2 * 4 ^ a) := by
      intro u v; rw [← Nat.mul_add, Nat.mul_mod_mul_left]
    exact Prod.ext (Fin.ext (hmul2 x1 y1)) (Prod.ext (Fin.ext (hmul2 x2 y2)) (Fin.ext (hmul2 x3 y3)))
  have hker : ∀ g, φ g = AbGrp.zero → ψ (ψ_inv g) = g := by
    intro ⟨⟨x1, _⟩, ⟨x2, _⟩, ⟨x3, _⟩⟩ hg
    have h1 : x1 % 2 = 0 := congrArg (fun p ↦ p.1.val) hg
    have h2 : x2 % 2 = 0 := congrArg (fun p ↦ p.2.1.val) hg
    have h3 : x3 % 2 = 0 := congrArg (fun p ↦ p.2.2.val) hg
    exact Prod.ext (Fin.ext (by change 2 * (x1 / 2) = x1; omega))
      (Prod.ext (Fin.ext (by change 2 * (x2 / 2) = x2; omega))
                (Fin.ext (by change 2 * (x3 / 2) = x3; omega)))
  let m := 4 ^ a * k + 8 * (4 ^ a - 1) / 3
  have h3div : (4 ^ a - 1) % 3 = 0 := by
    clear φ ψ ψ_inv hφ_zero hφ_add hψ_zero hψ_add hker m hk ha
    induction a with
    | zero => simp
    | succ r ih =>
      have hp : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 4 ^ r ≥ 1 := Nat.pow_pos (by decide)
      omega
  have hpos : 4 ^ a ≥ 4 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 4) ha
    simpa using this
  have hlen_eq : 2 * m + 3 = 2 * 4 ^ a * k + (16 * 4 ^ a - 7) / 3 := by
    have hmul : 2 * (4 ^ a * k) = 2 * 4 ^ a * k := (Nat.mul_assoc 2 (4 ^ a) k).symm
    omega
  intro S hS
  exact dk_of_hom φ hφ_zero hφ_add ψ hψ_zero hψ_add ψ_inv hker
    (c2_cube_dk_upper m) (davenport_k_c4_pow_upper a ha k hk) S (by omega)

end DavenportC4Cube
