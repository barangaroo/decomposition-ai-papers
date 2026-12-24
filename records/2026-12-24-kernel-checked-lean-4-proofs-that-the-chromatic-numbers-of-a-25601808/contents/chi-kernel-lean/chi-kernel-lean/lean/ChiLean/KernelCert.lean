import ChiLean.Cert
import ChiLean.KernelTypes

/-!
# Soundness of the kernel checks (no `native_decide`) (`ChiLean.KernelTypes` → `ChiLean.fin_coloring_of_cert`)

Bridges the Mathlib-free pure-integer boolean verifier (`ChiLean.KernelTypes`) to the Euclidean
unit-distance coloring theorems of `ChiLean.Coloring` / `ChiLean.Cert`.
-/

namespace ChiLean

/-! ### 1. `BTree` Specification Lemmas -/

lemma btreeGet?_mem {α : Type} : ∀ (t : BTree α) (k : ℕ) {x : α},
    btreeGet? t k = some x → x ∈ btreeVals t
  | .empty, _, _, h => by simp [btreeGet?] at h
  | .node v l r, 0, x, h => by
      simp only [btreeGet?] at h
      subst h
      simp [btreeVals]
  | .node v l r, k + 1, x, h => by
      simp only [btreeGet?] at h
      split_ifs at h with hk
      · have hm := btreeGet?_mem l (k / 2) h
        cases v <;> simp [btreeVals, hm]
      · have hm := btreeGet?_mem r (k / 2) h
        cases v <;> simp [btreeVals, hm]

lemma btreeAll_spec {α : Type} (p : α → Bool) : ∀ (t : BTree α),
    btreeAll p t = true → ∀ x ∈ btreeVals t, p x = true
  | .empty, _, x, hx => by simp [btreeVals] at hx
  | .node none l r, h, x, hx => by
      simp only [btreeAll, Bool.and_eq_true] at h
      simp only [btreeVals, List.mem_append] at hx
      rcases hx with hl | hr
      · exact btreeAll_spec p l h.1 x hl
      · exact btreeAll_spec p r h.2 x hr
  | .node (some v) l r, h, x, hx => by
      simp only [btreeAll, Bool.and_eq_true] at h
      simp only [btreeVals, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hl | hr
      · exact h.1.1
      · exact btreeAll_spec p l h.1.2 x hl
      · exact btreeAll_spec p r h.2 x hr

lemma btreeNonEmpty_spec {α : Type} : ∀ (t : BTree α),
    btreeNonEmpty t = true → btreeVals t ≠ []
  | .empty, h => by simp [btreeNonEmpty] at h
  | .node (some _) _ _, _ => by simp [btreeVals]
  | .node none l r, h => by
      simp only [btreeNonEmpty, Bool.or_eq_true] at h
      simp only [btreeVals, ne_eq, List.append_eq_nil_iff, not_and_or]
      rcases h with hl | hr
      · exact Or.inl (btreeNonEmpty_spec l hl)
      · exact Or.inr (btreeNonEmpty_spec r hr)

/-! ### 2. `List ℤ` ↔ `Fin n → ℚ` Bridge Lemmas -/

def vecZ : (n : ℕ) → List ℤ → (Fin n → ℤ)
  | 0, _ => Fin.elim0
  | n + 1, xs => Fin.cons (headZ xs) (vecZ n (tailZ xs))

def vecNat : (n : ℕ) → List ℕ → (Fin n → ℕ)
  | 0, _ => Fin.elim0
  | n + 1, xs => Fin.cons (headNat xs) (vecNat n (tailNat xs))

def vecQ (n : ℕ) (xs : List ℤ) (den : ℕ) : Fin n → ℚ :=
  fun i => (vecZ n xs i : ℚ) / (den : ℚ)

def matZ : (m n : ℕ) → List (List ℤ) → (Fin m → Fin n → ℤ)
  | 0, _, _ => Fin.elim0
  | m + 1, n, rs => Fin.cons (vecZ n (headRow rs)) (matZ m n (tailRows rs))

def matQ (m n : ℕ) (rs : List (List ℤ)) (den : ℕ) : Fin m → Fin n → ℚ :=
  fun i j => (matZ m n rs i j : ℚ) / (den : ℚ)

lemma vecZ_eq_getZ : ∀ (n : ℕ) (xs : List ℤ) (i : Fin n), vecZ n xs i = getZ i.val xs
  | 0, _, i => i.elim0
  | n + 1, xs, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; exact vecZ_eq_getZ n (tailZ xs) j

lemma vecNat_eq_getNat : ∀ (n : ℕ) (xs : List ℕ) (i : Fin n), vecNat n xs i = getNat i.val xs
  | 0, _, i => i.elim0
  | n + 1, xs, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; exact vecNat_eq_getNat n (tailNat xs) j

lemma matZ_eq_getRow : ∀ (m n : ℕ) (rs : List (List ℤ)) (i : Fin m) (j : Fin n),
    matZ m n rs i j = getZ j.val (getRow i.val rs)
  | 0, _, _, i, _ => i.elim0
  | m + 1, n, rs, i, j => by
      refine Fin.cases ?_ ?_ i
      · exact vecZ_eq_getZ n (headRow rs) j
      · intro i'; exact matZ_eq_getRow m n (tailRows rs) i' j

lemma vecZ_colZ : ∀ (m : ℕ) (j : ℕ) (rs : List (List ℤ)) (i : Fin m),
    vecZ m (colZ m j rs) i = getZ j (getRow i.val rs)
  | 0, _, _, i => i.elim0
  | m + 1, j, rs, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro i'; exact vecZ_colZ m j (tailRows rs) i'

lemma sum_vecZ_mul : ∀ (n : ℕ) (xs ys : List ℤ),
    (∑ i : Fin n, vecZ n xs i * vecZ n ys i) = dotZ n xs ys
  | 0, _, _ => by simp [dotZ]
  | n + 1, xs, ys => by
      rw [Fin.sum_univ_succ]
      simp [vecZ, dotZ, sum_vecZ_mul n (tailZ xs) (tailZ ys)]

lemma dotQ_vecQ (n : ℕ) (xs ys : List ℤ) (dx dy : ℕ) :
    dotQ (vecQ n xs dx) (vecQ n ys dy) = (dotZ n xs ys : ℚ) / ((dx : ℚ) * (dy : ℚ)) := by
  unfold dotQ vecQ
  have h : (∑ i : Fin n, ((vecZ n xs i : ℚ) / (dx : ℚ)) * ((vecZ n ys i : ℚ) / (dy : ℚ)))
      = (∑ i : Fin n, (vecZ n xs i : ℚ) * (vecZ n ys i : ℚ)) / ((dx : ℚ) * (dy : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h]
  have hz := congrArg (fun z : ℤ => (z : ℚ)) (sum_vecZ_mul n xs ys)
  push_cast at hz
  rw [← hz]

lemma vecZ_matVecZ : ∀ (m n : ℕ) (rs : List (List ℤ)) (z : List ℤ) (i : Fin m),
    vecZ m (matVecZ m n rs z) i = ∑ j : Fin n, matZ m n rs i j * vecZ n z j
  | 0, _, _, _, i => i.elim0
  | m + 1, n, rs, z, i => by
      refine Fin.cases ?_ ?_ i
      · simp [matVecZ, vecZ, headZ, matZ, sum_vecZ_mul]
      · intro i'
        simpa [matVecZ, vecZ, tailZ, matZ] using vecZ_matVecZ m n (tailRows rs) z i'

lemma latQ_matQ (n : ℕ) (L : List (List ℤ)) (dl : ℕ) (z : List ℤ) :
    latQ (matQ n n L dl) (vecZ n z) = vecQ n (matVecZ n n L z) dl := by
  funext i
  unfold latQ matQ vecQ
  rw [vecZ_matVecZ, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma beqListZ_iff : ∀ (n : ℕ) (xs ys : List ℤ),
    beqListZ n xs ys = true ↔ vecZ n xs = vecZ n ys
  | 0, _, _ => by
      simp only [beqListZ, true_iff]
      funext i; exact i.elim0
  | n + 1, xs, ys => by
      simp only [beqListZ, Bool.and_eq_true, beq_iff_eq, beqListZ_iff n]
      constructor
      · rintro ⟨h0, ht⟩
        funext i; refine Fin.cases ?_ ?_ i
        · simpa [vecZ] using h0
        · intro j; simpa [vecZ] using congrFun ht j
      · intro h
        refine ⟨by simpa [vecZ] using congrFun h 0, ?_⟩
        funext j; simpa [vecZ] using congrFun h j.succ

lemma allZeroN_iff : ∀ (n : ℕ) (xs : List ℤ),
    allZeroN n xs = true ↔ vecZ n xs = 0
  | 0, _ => by
      simp only [allZeroN, true_iff]
      funext i; exact i.elim0
  | n + 1, xs => by
      simp only [allZeroN, Bool.and_eq_true, beq_iff_eq, allZeroN_iff n]
      constructor
      · rintro ⟨h0, ht⟩
        funext i; refine Fin.cases ?_ ?_ i
        · simpa [vecZ] using h0
        · intro j; simpa [vecZ] using congrFun ht j
      · intro h
        refine ⟨by simpa [vecZ] using congrFun h 0, ?_⟩
        funext j; simpa [vecZ] using congrFun h j.succ

lemma forallRange_spec : ∀ (n : ℕ) (p : ℕ → Bool),
    forallRange n p = true → ∀ i : Fin n, p i.val = true
  | 0, _, _, i => i.elim0
  | n + 1, p, h, i => by
      simp only [forallRange, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | heq
      · exact forallRange_spec n p h.1 ⟨i.val, hlt⟩
      · rw [heq]; exact h.2

lemma prod_vecNat : ∀ (r : ℕ) (ms : List ℕ),
    (∏ i : Fin r, vecNat r ms i) = prodNat r ms
  | 0, _ => by simp [prodNat]
  | r + 1, ms => by
      rw [Fin.prod_univ_succ]
      simp [vecNat, prodNat, prod_vecNat r (tailNat ms)]

lemma vecZ_ofFn : ∀ {n : ℕ} (d : Fin n → ℤ), vecZ n (List.ofFn d) = d
  | 0, d => by funext i; exact i.elim0
  | n + 1, d => by
      rw [List.ofFn_succ]
      funext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simpa [vecZ, tailZ] using congrFun (vecZ_ofFn (fun k => d k.succ)) j

lemma getRow_buildVRows : ∀ (m : ℕ) (ss : List StepZ) (fTree : BTree FacetZ) (j : Fin m),
    getRow j.val (buildVRows m ss fTree) =
      match btreeGet? fTree (getStep j.val ss).fIdx with
      | some fc => fc.Lf
      | none => []
  | 0, _, _, j => j.elim0
  | m + 1, ss, fTree, j => by
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j'; exact getRow_buildVRows m (tailSteps ss) fTree j'

/-! ### 3. Soundness Proofs Connecting `checkKernelCert` to `fin_coloring_of_cert` -/

lemma dotZ_zero_of_allZeroList : ∀ (m : ℕ) (rem z : List ℤ),
    allZeroList rem = true → dotZ m rem z = 0
  | 0, _, _, _ => rfl
  | m + 1, [], z, _ => by
      simpa [dotZ, headZ, tailZ] using dotZ_zero_of_allZeroList m [] (tailZ z) rfl
  | m + 1, r :: rs, z, h => by
      simp only [allZeroList, Bool.and_eq_true, beq_iff_eq] at h
      rw [dotZ]
      simp only [headZ, tailZ, h.1, zero_mul, zero_add]
      exact dotZ_zero_of_allZeroList m rs (tailZ z) h.2

def evalRowState (m : ℕ) (st : RowState) (z : List ℤ) : Prop :=
  ∀ e ∈ st, (e.1 + dotZ m e.2.1 z) % (e.2.2 : ℤ) = 0

lemma rowsFeasible_of_eval : ∀ (m : ℕ) (st : RowState) (z : List ℤ),
    evalRowState m st z → rowsFeasible st = true
  | _, [], _, _ => rfl
  | m, (acc, rem, mod) :: rest, z, h => by
      have h0 := h (acc, rem, mod) (by simp)
      have hrest : evalRowState m rest z := fun e he => h e (by simp [he])
      simp only [rowsFeasible, Bool.and_eq_true]
      refine ⟨?_, rowsFeasible_of_eval m rest z hrest⟩
      split_ifs with hz
      · rw [dotZ_zero_of_allZeroList m rem z hz, add_zero] at h0
        exact beq_iff_eq.mpr h0
      · rfl

lemma evalRowState_step (m : ℕ) (st : RowState) (x : ℤ) (z : List ℤ)
    (h : evalRowState (m + 1) st (x :: z)) : evalRowState m (stepRows st x) z := by
  intro e he
  simp only [stepRows, List.mem_map] at he
  rcases he with ⟨⟨acc, rem, mod⟩, hmem, rfl⟩
  have h1 := h (acc, rem, mod) hmem
  simpa [dotZ, headZ, tailZ, add_assoc] using h1

lemma evalRowState_init : ∀ (r n : ℕ) (rows : List (List ℤ)) (mods : List ℕ) (z : List ℤ),
    colorZ (matZ r n rows) (vecNat r mods) (vecZ n z) = 0 →
    evalRowState n (initRowState r rows mods) z
  | 0, _, _, _, _, _ => by intro e he; simp [initRowState] at he
  | r + 1, n, rows, mods, z, hc => by
      intro e he
      simp only [initRowState, List.mem_cons] at he
      rcases he with rfl | htail
      · have h0 := congrFun hc 0
        simp only [colorZ, matZ, vecNat, Fin.cons_zero, Pi.zero_apply] at h0
        simpa [sum_vecZ_mul] using h0
      · refine evalRowState_init r n (tailRows rows) (tailNat mods) z ?_ e htail
        funext i
        have hi := congrFun hc i.succ
        simpa [colorZ, matZ, vecNat] using hi

lemma mem_rangeInt (lo x : ℤ) : ∀ (cnt : ℕ),
    lo ≤ x → x < lo + cnt → x ∈ rangeInt lo cnt
  | 0, hlo, hhi => by omega
  | cnt + 1, hlo, hhi => by
      simp only [rangeInt, List.mem_cons]
      by_cases hx : x = lo
      · exact Or.inl hx
      · right
        exact mem_rangeInt (lo + 1) x cnt (by omega) (by push_cast at hhi ⊢; omega)

lemma forallList_spec {α : Type} (p : α → Bool) : ∀ (xs : List α),
    forallList p xs = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => by simp at hx
  | a :: as, h, x, hx => by
      simp only [forallList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact forallList_spec p as h.2 x hmem

lemma forallBoxKer_spec : ∀ (m : ℕ) (bs : List ℕ) (st : RowState)
    (P : List ℤ → Bool) (revAcc : List ℤ) (d : Fin m → ℤ),
    forallBoxKer m bs st P revAcc = true →
    d ∈ boxB (vecNat m bs) →
    evalRowState m st (List.ofFn d) →
    P (revAcc.reverse ++ List.ofFn d) = true
  | 0, bs, st, P, revAcc, d, hker, _, hev => by
      have hf := rowsFeasible_of_eval 0 st (List.ofFn d) hev
      simp only [forallBoxKer, hf, ↓reduceIte] at hker
      simpa using hker
  | m + 1, bs, st, P, revAcc, d, hker, hd, hev => by
      simp only [forallBoxKer] at hker
      simp only [boxB, Fintype.mem_piFinset, Finset.mem_Icc] at hd
      have hd0 : -(headNat bs : ℤ) ≤ d 0 ∧ d 0 ≤ (headNat bs : ℤ) := by
        simpa [vecNat] using hd 0
      have hmem : d 0 ∈ rangeInt (-(headNat bs : ℤ)) (2 * headNat bs + 1) :=
        mem_rangeInt _ _ _ hd0.1 (by push_cast; omega)
      have hx := forallList_spec _ _ hker (d 0) hmem
      rw [List.ofFn_succ] at hev ⊢
      have hev' := evalRowState_step m st (d 0) (List.ofFn fun i => d i.succ) hev
      have hf' := rowsFeasible_of_eval m (stepRows st (d 0)) _ hev'
      simp only [hf', ↓reduceIte] at hx
      have htail : (fun i => d i.succ) ∈ boxB (vecNat m (tailNat bs)) := by
        simp only [boxB, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j; simpa [vecNat] using hd j.succ
      have hrec := forallBoxKer_spec m (tailNat bs) (stepRows st (d 0)) P (d 0 :: revAcc)
        (fun i => d i.succ) hx htail hev'
      simpa [List.reverse_cons, List.append_assoc] using hrec

lemma checkInv_sound {n dl dM : ℕ} (hdl : 0 < dl) (hdM : 0 < dM)
    {Minv L : List (List ℤ)} (h : checkInv n dl dM Minv L = true) :
    ∀ i j : Fin n, ∑ k, matQ n n Minv dM i k * matQ n n L dl k j = if i = j then 1 else 0 := by
  intro i j
  have hij := forallRange_spec n _ (forallRange_spec n _ h i) j
  rw [beq_iff_eq] at hij
  have hsum : ∑ k : Fin n, matQ n n Minv dM i k * matQ n n L dl k j =
      (dotZ n (getRow i.val Minv) (colZ n j.val L) : ℚ) / ((dM : ℚ) * (dl : ℚ)) := by
    have heq : (fun k : Fin n => matQ n n Minv dM i k * matQ n n L dl k j) =
        (fun k : Fin n => vecQ n (getRow i.val Minv) dM k * vecQ n (colZ n j.val L) dl k) := by
      funext k
      simp only [matQ, vecQ]
      rw [vecZ_colZ, matZ_eq_getRow, matZ_eq_getRow, vecZ_eq_getZ]
    rw [heq]
    exact dotQ_vecQ n (getRow i.val Minv) (colZ n j.val L) dM dl
  rw [hsum, hij]
  have hdlQ : (dl : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdl.ne'
  have hdMQ : (dM : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdM.ne'
  by_cases he : i = j
  · subst he; simp [hdlQ, hdMQ]
  · have hval : (i.val == j.val) = false := beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne he)
    simp [he, hval]

lemma checkBoxBound_sound {n dM : ℕ} (hdM : 0 < dM) {Minv : List (List ℤ)} {B : List ℕ}
    (h : checkBoxBound n dM Minv B = true) :
    ∀ j : Fin n, 4 * ∑ k, (matQ n n Minv dM j k) ^ 2 ≤ (vecNat n B j : ℚ) ^ 2 := by
  intro j
  have hj := of_decide_eq_true (forallRange_spec n _ h j)
  have hjQ : (4 : ℚ) * (dotZ n (getRow j.val Minv) (getRow j.val Minv) : ℚ) ≤
      (((getNat j.val B : ℤ) * (dM : ℤ)) ^ 2 : ℤ) := by exact_mod_cast hj
  have hsum : ∑ k : Fin n, (matQ n n Minv dM j k) ^ 2 =
      (dotZ n (getRow j.val Minv) (getRow j.val Minv) : ℚ) / ((dM : ℚ) * (dM : ℚ)) := by
    have heq : (fun k : Fin n => (matQ n n Minv dM j k) ^ 2) =
        (fun k : Fin n => vecQ n (getRow j.val Minv) dM k * vecQ n (getRow j.val Minv) dM k) := by
      funext k; simp [matQ, vecQ, matZ_eq_getRow, vecZ_eq_getZ, sq]
    rw [heq]
    exact dotQ_vecQ n (getRow j.val Minv) (getRow j.val Minv) dM dM
  rw [hsum, vecNat_eq_getNat]
  have hdM2 : (0 : ℚ) < (dM : ℚ) * (dM : ℚ) := by positivity
  rw [ ← mul_div_assoc, div_le_iff₀ hdM2]
  push_cast at hjQ ⊢
  linarith

def toVData (n : ℕ) (fTree : BTree FacetZ) (ve : VEntryZ) : VData n where
  T := fun j =>
    match btreeGet? fTree (getStep j.val ve.steps).fIdx with
    | some fc => vecZ n fc.f
    | none => 0
  e := fun j k => (getZ k.val (colZ n j.val ve.eT) : ℚ) / (ve.dE : ℚ)
  t := fun j => ((getStep j.val ve.steps).tNum : ℚ) / ((getStep j.val ve.steps).tDen : ℚ)

lemma checkVertex_sound {n dl dv : ℕ} (hdl : 0 < dl) (hdv : 0 < dv)
    {L : List (List ℤ)} {fTree : BTree FacetZ} {vTree : BTree VEntryZ}
    (hfAll : btreeAll (checkFacet n L) fTree = true)
    {ve : VEntryZ} (hve : checkVertex n dl dv fTree vTree ve = true) :
    let W := (btreeVals vTree).map (fun x => vecQ n x.w dv)
    (4 * dotQ (vecQ n ve.w dv) (vecQ n ve.w dv) < 1) ∧
    VOK (matQ n n L dl) W (vecQ n ve.w dv) (toVData n fTree ve) := by
  intro W
  simp only [checkVertex, Bool.and_eq_true] at hve
  obtain ⟨⟨⟨hdiam, hdE⟩, hsteps⟩, hdual⟩ := hve
  have hdiam' : 4 * dotZ n ve.w ve.w < (dv : ℤ) * (dv : ℤ) := of_decide_eq_true hdiam
  have hdE' : 0 < ve.dE := of_decide_eq_true hdE
  have hdlQ : (0 : ℚ) < (dl : ℚ) := by exact_mod_cast hdl
  have hdvQ : (0 : ℚ) < (dv : ℚ) := by exact_mod_cast hdv
  have hdEQ : (0 : ℚ) < (ve.dE : ℚ) := by exact_mod_cast hdE'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dotQ_vecQ, ← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast hdiam'
  · intro j
    have hj := forallRange_spec n _ hsteps j
    cases hfc : btreeGet? fTree (getStep j.val ve.steps).fIdx with
    | none => simp [hfc] at hj
    | some fc =>
      simp only [hfc, Bool.and_eq_true] at hj
      have hfcOk := btreeAll_spec _ fTree hfAll fc (btreeGet?_mem fTree _ hfc)
      simp only [checkFacet, Bool.and_eq_true, beq_iff_eq] at hfcOk
      have hLf_eq : vecZ n fc.Lf = vecZ n (matVecZ n n L fc.f) := (beqListZ_iff n _ _).mp hfcOk.1
      have hlat : latQ (matQ n n L dl) ((toVData n fTree ve).T j) = vecQ n fc.Lf dl := by
        simp only [toVData, hfc, latQ_matQ]
        funext i; simp [vecQ, hLf_eq]
      rw [hlat, dotQ_vecQ, dotQ_vecQ]
      have htightZ : 2 * (dl : ℤ) * dotZ n fc.Lf ve.w = (dv : ℤ) * fc.normSq :=
        beq_iff_eq.mp hj.1.1.1
      rw [← hfcOk.2]
      have htightQ : (2 : ℚ) * (dl : ℚ) * (dotZ n fc.Lf ve.w : ℚ) = (dv : ℚ) * (fc.normSq : ℚ) := by
        exact_mod_cast htightZ
      field_simp [hdlQ.ne', hdvQ.ne']
      linarith
  · intro k l
    have hkl := forallRange_spec n _ (forallRange_spec n _ hdual k) l
    rw [beq_iff_eq] at hkl
    have hsum : ∑ j : Fin n, (toVData n fTree ve).e j k * latQ (matQ n n L dl) ((toVData n fTree ve).T j) l =
        (dotZ n (getRow k.val ve.eT) (colZ n l.val (buildVRows n ve.steps fTree)) : ℚ) /
          ((ve.dE : ℚ) * (dl : ℚ)) := by
      have heq : (fun j : Fin n => (toVData n fTree ve).e j k * latQ (matQ n n L dl) ((toVData n fTree ve).T j) l) =
          (fun j : Fin n => vecQ n (getRow k.val ve.eT) ve.dE j *
            vecQ n (colZ n l.val (buildVRows n ve.steps fTree)) dl j) := by
        funext j
        have hj := forallRange_spec n _ hsteps j
        cases hfc : btreeGet? fTree (getStep j.val ve.steps).fIdx with
        | none => simp [hfc] at hj
        | some fc =>
          have hfcOk := btreeAll_spec _ fTree hfAll fc (btreeGet?_mem fTree _ hfc)
          simp only [checkFacet, Bool.and_eq_true] at hfcOk
          have hLf_eq : vecZ n fc.Lf = vecZ n (matVecZ n n L fc.f) := (beqListZ_iff n _ _).mp hfcOk.1
          have hlat : latQ (matQ n n L dl) ((toVData n fTree ve).T j) l = vecQ n fc.Lf dl l := by
            simp [toVData, hfc, latQ_matQ, vecQ, hLf_eq]
          have hvrow : vecQ n (colZ n l.val (buildVRows n ve.steps fTree)) dl j = vecQ n fc.Lf dl l := by
            simp only [vecQ]
            rw [vecZ_colZ, getRow_buildVRows, hfc, vecZ_eq_getZ]
          have he_eq : (toVData n fTree ve).e j k = vecQ n (getRow k.val ve.eT) ve.dE j := by
            simp [toVData, vecQ, vecZ_eq_getZ]
            have hc1 := vecZ_colZ n j.val ve.eT k
            rw [vecZ_eq_getZ] at hc1
            rw [hc1]
          rw [he_eq, hlat, hvrow]
      rw [heq]
      exact dotQ_vecQ n _ _ ve.dE dl
    rw [hsum, hkl]
    by_cases hkeql : k = l
    · subst hkeql; simp [hdEQ.ne', hdlQ.ne']
    · have hval : (k.val == l.val) = false := beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hkeql)
      simp [hkeql, hval]
  · intro j
    have hj := forallRange_spec n _ hsteps j
    cases hfc : btreeGet? fTree (getStep j.val ve.steps).fIdx with
    | none => simp [hfc] at hj
    | some fc =>
      simp only [hfc, Bool.and_eq_true] at hj
      have htNum : 0 < (getStep j.val ve.steps).tNum := of_decide_eq_true hj.1.1.2
      have htDen : 0 < (getStep j.val ve.steps).tDen := of_decide_eq_true hj.1.2
      have htDenQ : (0 : ℚ) < ((getStep j.val ve.steps).tDen : ℚ) := by exact_mod_cast htDen
      refine ⟨div_pos (by exact_mod_cast htNum) htDenQ, ?_⟩
      cases hnb : btreeGet? vTree (getStep j.val ve.steps).nb with
      | none => simp [hnb] at hj
      | some nbVe =>
        simp only [hnb] at hj
        have hmem : vecQ n nbVe.w dv ∈ W :=
          List.mem_map.mpr ⟨nbVe, btreeGet?_mem vTree _ hnb, rfl⟩
        suffices heqW : vecQ n ve.w dv + (toVData n fTree ve).t j • (toVData n fTree ve).e j =
            vecQ n nbVe.w dv by
          rwa [heqW]
        funext k
        have hk := beq_iff_eq.mp (forallRange_spec n _ hj.2 k)
        have hkQ : (getZ k.val ve.w : ℚ) * ((ve.dE : ℚ) * ((getStep j.val ve.steps).tDen : ℚ)) +
            ((dv : ℚ) * ((getStep j.val ve.steps).tNum : ℚ)) * (getZ k.val (colZ n j.val ve.eT) : ℚ) =
            (getZ k.val nbVe.w : ℚ) * ((ve.dE : ℚ) * ((getStep j.val ve.steps).tDen : ℚ)) := by
          exact_mod_cast hk
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecQ, vecZ_eq_getZ, toVData]
        field_simp [hdvQ.ne', hdEQ.ne', htDenQ.ne']
        linarith

lemma sepOK_upgrade {n : ℕ} {W : List (Fin n → ℚ)} (hne : W.toFinset.Nonempty)
    {s g : Fin n → ℚ} {M1 M2 : ℚ} (h : SepOK W s g M1 M2) :
    let Mstar : (Fin n → ℚ) → ℚ := fun u => W.toFinset.sup' hne (fun w => dotQ u w)
    SepFor W s Mstar (some g) := by
  intro Mstar
  obtain ⟨h1, h2, hgap, hgap2⟩ := h
  have hle1 : Mstar g ≤ M1 := Finset.sup'_le hne _ fun w hw => h1 w (List.mem_toFinset.mp hw)
  have hle2 : Mstar (-g) ≤ M2 := Finset.sup'_le hne _ fun w hw => by
    rw [dotQ_neg_left]; exact h2 w (List.mem_toFinset.mp hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw; exact Finset.le_sup' (fun x => dotQ g x) (List.mem_toFinset.mpr hw)
  · intro w hw
    have := Finset.le_sup' (fun x => dotQ (-g) x) (List.mem_toFinset.mpr hw)
    rwa [dotQ_neg_left] at this
  · linarith
  · have hle_gap : dotQ s g - M1 - M2 ≤ dotQ s g - Mstar g - Mstar (-g) := by linarith
    have hsq : (dotQ s g - M1 - M2) ^ 2 ≤ (dotQ s g - Mstar g - Mstar (-g)) ^ 2 :=
      pow_le_pow_left₀ hgap.le hle_gap 2
    linarith

lemma checkPoint_sound {n dl dv : ℕ} (hdl : 0 < dl) (hdv : 0 < dv)
    {L : List (List ℤ)} {vTree : BTree VEntryZ} {hTree : BTree HalfspaceZ}
    {seps : List SepEntryZ} (hne : ((btreeVals vTree).map (fun x => vecQ n x.w dv)).toFinset.Nonempty)
    (hhAll : btreeAll (checkHalfspace n vTree) hTree = true)
    {d : Fin n → ℤ} (hd0 : d ≠ 0)
    (hp : checkPoint n dl dv L hTree seps (List.ofFn d) = true) :
    let W := (btreeVals vTree).map (fun x => vecQ n x.w dv)
    let Mstar : (Fin n → ℚ) → ℚ := fun u => W.toFinset.sup' hne (fun w => dotQ u w)
    4 ≤ dotQ (latQ (matQ n n L dl) d) (latQ (matQ n n L dl) d) ∨
      ∃ g, SepFor W (latQ (matQ n n L dl) d) Mstar (some g) := by
  intro W Mstar
  have hd_eq : vecZ n (List.ofFn d) = d := vecZ_ofFn d
  have hnz : allZeroN n (List.ofFn d) = false := by
    by_contra hcon
    simp only [Bool.not_eq_false] at hcon
    have hz := (allZeroN_iff n _).mp hcon
    rw [hd_eq] at hz
    exact hd0 hz
  simp only [checkPoint, hnz, Bool.false_eq_true, ↓reduceIte] at hp
  have hlat : latQ (matQ n n L dl) d = vecQ n (matVecZ n n L (List.ofFn d)) dl := by
    calc latQ (matQ n n L dl) d
        = latQ (matQ n n L dl) (vecZ n (List.ofFn d)) := by rw [hd_eq]
      _ = vecQ n (matVecZ n n L (List.ofFn d)) dl := latQ_matQ n L dl (List.ofFn d)
  have hdlQ : (0 : ℚ) < (dl : ℚ) := by exact_mod_cast hdl
  have hdvQ : (0 : ℚ) < (dv : ℚ) := by exact_mod_cast hdv
  split_ifs at hp with hfar
  · left
    have hfarZ : 4 * (dl : ℤ) * (dl : ℤ) ≤
        dotZ n (matVecZ n n L (List.ofFn d)) (matVecZ n n L (List.ofFn d)) :=
      of_decide_eq_true hfar
    rw [hlat, dotQ_vecQ, le_div_iff₀ (by positivity)]
    have hfarQ : (4 : ℚ) * (dl : ℚ) * (dl : ℚ) ≤
        (dotZ n (matVecZ n n L (List.ofFn d)) (matVecZ n n L (List.ofFn d)) : ℚ) := by
      exact_mod_cast hfarZ
    linarith
  · right
    cases hsep : findSep n (List.ofFn d) seps with
    | none => simp [hsep] at hp
    | some pair =>
      rcases pair with ⟨u1, u2⟩
      simp only [hsep] at hp
      cases hh1 : btreeGet? hTree u1 with
      | none => simp [hh1] at hp
      | some h1 =>
        cases hh2 : btreeGet? hTree u2 with
        | none => simp [hh1, hh2] at hp
        | some h2 =>
          simp only [hh1, hh2, Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨⟨hdg_eq, hneg_g⟩, hgap_pos, hgap_sq⟩ := hp
          have hh1Ok := btreeAll_spec _ hTree hhAll h1 (btreeGet?_mem hTree _ hh1)
          have hh2Ok := btreeAll_spec _ hTree hhAll h2 (btreeGet?_mem hTree _ hh2)
          simp only [checkHalfspace, Bool.and_eq_true] at hh1Ok hh2Ok
          have hdg : 0 < h1.dg := of_decide_eq_true hh1Ok.1
          have hdgQ : (0 : ℚ) < (h1.dg : ℚ) := by exact_mod_cast hdg
          let g := vecQ n h1.g h1.dg
          let M1 : ℚ := (h1.M : ℚ) / ((h1.dg : ℚ) * (dv : ℚ))
          let M2 : ℚ := (h2.M : ℚ) / ((h1.dg : ℚ) * (dv : ℚ))
          refine ⟨g, sepOK_upgrade hne (M1 := M1) (M2 := M2) ⟨?_, ?_, ?_, ?_⟩⟩
          · intro w hw
            rcases List.mem_map.mp hw with ⟨ve, hveMem, rfl⟩
            have hw1 := of_decide_eq_true (btreeAll_spec _ vTree hh1Ok.2 ve hveMem)
            rw [dotQ_vecQ, div_le_div_iff_of_pos_right (by positivity)]
            exact_mod_cast hw1
          · intro w hw
            rcases List.mem_map.mp hw with ⟨ve, hveMem, rfl⟩
            have hw2 := of_decide_eq_true (btreeAll_spec _ vTree hh2Ok.2 ve hveMem)
            have hnegQ : vecQ n h2.g h2.dg = -g := by
              funext i
              have hi := beq_iff_eq.mp (forallRange_spec n _ hneg_g i)
              simp only [Pi.neg_apply, g, vecQ, vecZ_eq_getZ, ← hdg_eq, hi]
              push_cast
              ring
            have hd2 : -dotQ g (vecQ n ve.w dv) = dotQ (vecQ n h2.g h2.dg) (vecQ n ve.w dv) := by
              rw [hnegQ, dotQ_neg_left]
            rw [hd2, dotQ_vecQ, ← hdg_eq, div_le_div_iff_of_pos_right (by positivity)]
            exact_mod_cast hw2
          · have hgapZ : (0 : ℤ) < (dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                (dl : ℤ) * (h1.M + h2.M) := of_decide_eq_true hgap_pos
            have hgapEq : dotQ (latQ (matQ n n L dl) d) g - M1 - M2 =
                (((dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                  (dl : ℤ) * (h1.M + h2.M) : ℤ) : ℚ) /
                  ((dl : ℚ) * (h1.dg : ℚ) * (dv : ℚ)) := by
              rw [hlat, dotQ_vecQ]
              simp only [M1, M2]
              field_simp [hdlQ.ne', hdgQ.ne', hdvQ.ne']
              push_cast
              ring
            rw [hgapEq]
            exact div_pos (by exact_mod_cast hgapZ) (by positivity)
          · have hsqZ : ((dl : ℤ) * (dv : ℤ)) ^ 2 * dotZ n h1.g h1.g <
                ((dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                  (dl : ℤ) * (h1.M + h2.M)) *
                ((dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                  (dl : ℤ) * (h1.M + h2.M)) := of_decide_eq_true hgap_sq
            have hgapEq : dotQ (latQ (matQ n n L dl) d) g - M1 - M2 =
                (((dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                  (dl : ℤ) * (h1.M + h2.M) : ℤ) : ℚ) /
                  ((dl : ℚ) * (h1.dg : ℚ) * (dv : ℚ)) := by
              rw [hlat, dotQ_vecQ]
              simp only [M1, M2]
              field_simp [hdlQ.ne', hdgQ.ne', hdvQ.ne']
              push_cast
              ring
            rw [hgapEq, show g = vecQ n h1.g h1.dg from rfl, dotQ_vecQ]
            have hsqQ : ((((dl : ℤ) * (dv : ℤ)) ^ 2 * dotZ n h1.g h1.g : ℤ) : ℚ) <
                ((((dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                  (dl : ℤ) * (h1.M + h2.M)) *
                 ((dv : ℤ) * dotZ n (matVecZ n n L (List.ofFn d)) h1.g -
                  (dl : ℤ) * (h1.M + h2.M)) : ℤ) : ℚ) := by
              exact_mod_cast hsqZ
            push_cast at hsqQ
            rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
            push_cast
            nlinarith [sq_pos_of_pos hdgQ]

theorem fin_coloring_of_kernel_parts (c : KernelCert) (k : ℕ)
    (hHead : checkHeader c k = true)
    (hVerts : checkVertices c = true)
    (hHalf : checkHalfspaces c = true)
    (hSub : checkSublattice c = true) :
    ∃ f : E c.n → Fin k, ∀ p q, dist p q = 1 → f p ≠ f q := by
  classical
  simp only [checkHeader, Bool.and_eq_true] at hHead
  obtain ⟨⟨⟨⟨⟨⟨⟨hdlB, hdMB⟩, hdvB⟩, hneB⟩, hInv⟩, hMods⟩, hBox⟩, hfAll⟩ := hHead
  have hdl : 0 < c.dl := of_decide_eq_true hdlB
  have hdM : 0 < c.dM := of_decide_eq_true hdMB
  have hdv : 0 < c.dv := of_decide_eq_true hdvB
  let L := matQ c.n c.n c.L c.dl
  let Minv := matQ c.n c.n c.Minv c.dM
  let W : List (Fin c.n → ℚ) := (btreeVals c.vTree).map (fun x => vecQ c.n x.w c.dv)
  have hW : W ≠ [] := by
    have hvne := btreeNonEmpty_spec c.vTree hneB
    intro hnil
    exact hvne (List.map_eq_nil_iff.mp hnil)
  have hne : W.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil W hW with ⟨w, hw⟩
    exact ⟨w, List.mem_toFinset.mpr hw⟩
  have hM := checkInv_sound hdl hdM hInv
  have hB := checkBoxBound_sound hdM hBox
  simp only [checkMods, Bool.and_eq_true, beq_iff_eq] at hMods
  have hm : ∀ i : Fin c.r, 0 < vecNat c.r c.mods i := fun i => by
    rw [vecNat_eq_getNat]
    exact of_decide_eq_true (forallRange_spec c.r _ hMods.1 i)
  have hk : (∏ i : Fin c.r, vecNat c.r c.mods i) = k := by
    rw [prod_vecNat]; exact hMods.2
  have hvAll : ∀ w ∈ W, (4 * dotQ w w < 1) ∧ ∃ d : VData c.n, VOK L W w d := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨ve, hveMem, rfl⟩
    have hve := btreeAll_spec _ c.vTree hVerts ve hveMem
    obtain ⟨hR_ve, hvok_ve⟩ := checkVertex_sound hdl hdv hfAll hve
    exact ⟨hR_ve, ⟨toVData c.n c.fTree ve, hvok_ve⟩⟩
  let vd : (Fin c.n → ℚ) → VData c.n := fun w =>
    if hw : w ∈ W then (hvAll w hw).2.choose else ⟨0, 0, 0⟩
  have hok : ∀ w ∈ W, VOK L W w (vd w) := fun w hw => by
    simp only [vd, hw, ↓reduceDIte]
    exact (hvAll w hw).2.choose_spec
  have hR : ∀ w ∈ W, 4 * dotQ w w < 1 := fun w hw => (hvAll w hw).1
  let Mstar : (Fin c.n → ℚ) → ℚ := fun u => W.toFinset.sup' hne (fun w => dotQ u w)
  have hwin_ex : ∀ d ∈ boxB (vecNat c.n c.B), d ≠ 0 →
      colorZ (matZ c.r c.n c.rows) (vecNat c.r c.mods) d = 0 →
      4 ≤ dotQ (latQ L d) (latQ L d) ∨ ∃ g, SepFor W (latQ L d) Mstar (some g) := by
    intro d hd hd0 hcol
    have hev0 : evalRowState c.n (initRowState c.r c.rows c.mods) (List.ofFn d) := by
      apply evalRowState_init
      rwa [vecZ_ofFn]
    have hf0 := rowsFeasible_of_eval c.n _ _ hev0
    simp only [checkSublattice, hf0, ↓reduceIte] at hSub
    have hp := forallBoxKer_spec c.n c.B _ _ [] d hSub hd hev0
    simp only [List.reverse_nil, List.nil_append] at hp
    exact checkPoint_sound hdl hdv hne hHalf hd0 hp
  let sep : (Fin c.n → ℤ) → Option (Fin c.n → ℚ) := fun d =>
    if h : ∃ g, SepFor W (latQ L d) Mstar (some g) then some h.choose else none
  have hwin : ∀ d ∈ boxB (vecNat c.n c.B), d ≠ 0 →
      colorZ (matZ c.r c.n c.rows) (vecNat c.r c.mods) d = 0 →
      4 ≤ dotQ (latQ L d) (latQ L d) ∨ SepFor W (latQ L d) Mstar (sep d) := by
    intro d hd hd0 hcol
    rcases hwin_ex d hd hd0 hcol with h4 | hex
    · exact Or.inl h4
    · right
      simp only [sep, hex, ↓reduceDIte]
      exact hex.choose_spec
  exact fin_coloring_of_cert L Minv hM W hW vd hok hR
    (matZ c.r c.n c.rows) (vecNat c.r c.mods) hm hk
    (vecNat c.n c.B) hB sep Mstar hwin

theorem fin_coloring_of_kernel_cert (c : KernelCert) (k : ℕ)
    (h : checkKernelCert c k = true) :
    ∃ f : E c.n → Fin k, ∀ p q, dist p q = 1 → f p ≠ f q := by
  simp only [checkKernelCert, Bool.and_eq_true] at h
  exact fin_coloring_of_kernel_parts c k h.1.1.1 h.1.1.2 h.1.2 h.2

end ChiLean
