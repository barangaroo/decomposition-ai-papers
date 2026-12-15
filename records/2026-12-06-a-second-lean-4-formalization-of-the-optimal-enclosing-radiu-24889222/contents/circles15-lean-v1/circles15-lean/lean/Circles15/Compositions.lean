import Circles15.TreeChecker

/-!
# Canonical Composition & Symmetry Reduction for `IsStrictPacking15`

We prove `extract_canonical_config`: every strict 15-circle packing `IsStrictPacking15 p`
produces a `ConfigInBox` for ONE of:
- `(5, 10)` with `canonDihedral c`, `is22222 = (canonDihedral c == [2,2,2,2,2])`, `lo = 12288`, `hi = 156332`
- `(6, 9)` with `canonDihedral c`, `is22222 = false`, `lo = 12288`, `hi = 156332`
- `(7, 8)` with `canonRootedRev c`, `is22222 = false`, `lo = [16384, 65536, ...]`, `hi = [65536, 156332, ...]`
-/

namespace Circles15

open EuclideanGeometry

/-! ### List helpers for `buildNodes`, `listRot`, `canonDihedral`, and `canonRootedRev` -/

private lemma listGetNode_append_left (xs ys : List (Bool × Nat)) (i : Nat) (hi : i < xs.length) :
    listGetNode (xs ++ ys) i = listGetNode xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n (by simp at hi; omega)

private lemma listGetNode_append_right (xs ys : List (Bool × Nat)) (i : Nat) (hi : xs.length ≤ i) :
    listGetNode (xs ++ ys) i = listGetNode ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero => simp at hi
    | succ n =>
      simp only [List.cons_append, listGetNode, List.length_cons]
      have : n + 1 - (rest.length + 1) = n - rest.length := by omega
      rw [this]
      exact ih n (by simp at hi; omega)

private lemma listGetNode_range_map (c outIdx s : Nat) (hs : s < c) :
    listGetNode ((List.range c).map fun t => (true, outIdx + t)) s = (true, outIdx + s) := by
  have hlen : ((List.range c).map fun t => (true, outIdx + t)).length = c := by simp
  suffices ∀ (xs : List (Bool × Nat)) (k : Nat) (hk : k < xs.length),
      listGetNode xs k = xs[k] by
    rw [this _ s (by omega)]
    simp
  intro xs
  induction xs with
  | nil => intro k hk; simp at hk
  | cons x rest ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ n => exact ih n (by simp at hk; omega)

private lemma buildNodesAux_length (comp : List Nat) (inIdx outIdx : Nat) :
    (buildNodesAux comp inIdx outIdx).length = comp.length + listSum comp := by
  induction comp generalizing inIdx outIdx with
  | nil => rfl
  | cons c rest ih =>
    simp only [buildNodesAux, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_range, ih, listSum]
    omega

/-- Exact characterization of `buildNodesAux comp inIdx outIdx`:
    The `k`-th inner node sits at offset `k + ∑_{j < k} comp[j]`,
    and the `c = comp[k]` outer nodes immediately following it have indices
    `outIdx + ∑_{j < k} comp[j] + s` (`0 ≤ s < c`). -/
private lemma buildNodesAux_spec (comp : List Nat) (inIdx outIdx : Nat) :
    (∀ (k : Nat) (_hk : k < comp.length),
      listGetNode (buildNodesAux comp inIdx outIdx) (k + listSum (comp.take k)) = (false, inIdx + k)) ∧
    (∀ (k s : Nat) (hk : k < comp.length), s < comp[k] →
      listGetNode (buildNodesAux comp inIdx outIdx) (k + listSum (comp.take k) + 1 + s) =
        (true, outIdx + listSum (comp.take k) + s)) := by
  induction comp generalizing inIdx outIdx with
  | nil =>
    exact ⟨fun k hk => by simp at hk, fun k s hk _ => by simp at hk⟩
  | cons c rest ih =>
    constructor
    · intro k hk
      cases k with
      | zero => simp [buildNodesAux, listSum, listGetNode]
      | succ m =>
        simp only [buildNodesAux, List.cons_append, List.take_succ_cons, listSum]
        have hlen_pre : ((List.range c).map fun t => (true, outIdx + t)).length = c := by simp
        have hpos : m + 1 + (c + listSum (rest.take m)) =
            (1 + c) + (m + listSum (rest.take m)) := by omega
        rw [hpos]
        change listGetNode (((false, inIdx) :: (List.range c).map fun t => (true, outIdx + t)) ++
          buildNodesAux rest (inIdx + 1) (outIdx + c)) ((1 + c) + (m + listSum (rest.take m))) = _
        rw [listGetNode_append_right _ _ _ (by simp; omega)]
        have hsub : 1 + c + (m + listSum (rest.take m)) -
            ((false, inIdx) :: (List.range c).map fun t => (true, outIdx + t)).length =
            m + listSum (rest.take m) := by simp; omega
        rw [hsub]
        have hrec := (ih (inIdx + 1) (outIdx + c)).1 m (by simp at hk; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hrec
    · intro k s hk hs
      cases k with
      | zero =>
        simp only [List.take_zero, listSum, Nat.add_zero, buildNodesAux, List.cons_append]
        have hpos0 : 0 + 1 + s = s + 1 := by omega
        rw [hpos0]
        change listGetNode (((List.range c).map fun t => (true, outIdx + t)) ++
          buildNodesAux rest (inIdx + 1) (outIdx + c)) s = (true, outIdx + s)
        have hsc : s < c := by simpa using hs
        rw [listGetNode_append_left _ _ s (by simp; omega)]
        exact listGetNode_range_map c outIdx s hsc
      | succ m =>
        simp only [buildNodesAux, List.cons_append, List.take_succ_cons, listSum]
        have hpos : m + 1 + (c + listSum (rest.take m)) + 1 + s =
            (1 + c) + (m + listSum (rest.take m) + 1 + s) := by omega
        rw [hpos]
        change listGetNode (((false, inIdx) :: (List.range c).map fun t => (true, outIdx + t)) ++
          buildNodesAux rest (inIdx + 1) (outIdx + c)) ((1 + c) + (m + listSum (rest.take m) + 1 + s)) = _
        rw [listGetNode_append_right _ _ _ (by simp; omega)]
        have hsub : 1 + c + (m + listSum (rest.take m) + 1 + s) -
            ((false, inIdx) :: (List.range c).map fun t => (true, outIdx + t)).length =
            m + listSum (rest.take m) + 1 + s := by simp; omega
        rw [hsub]
        have hrec := (ih (inIdx + 1) (outIdx + c)).2 m s (by simp at hk; omega) (by simpa using hs)
        simpa [Nat.add_assoc] using hrec

private lemma listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih => simp [listSum, ih, Nat.add_assoc]

private lemma listSum_reverse (xs : List Nat) : listSum xs.reverse = listSum xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listSum_append, listSum, ih, Nat.add_comm]

private lemma listRot_length (c : List Nat) (r : Nat) : (listRot c r).length = c.length := by
  unfold listRot; simp; omega

private lemma listSum_listRot (c : List Nat) (r : Nat) : listSum (listRot c r) = listSum c := by
  unfold listRot
  rw [listSum_append, Nat.add_comm, ← listSum_append, List.take_append_drop]

private lemma canonDihedral_exists (c : List Nat) (hc : 0 < c.length) :
    ∃ r < c.length, ∃ doRev : Bool,
      canonDihedral c = if doRev then (listRot c r).reverse else listRot c r := by
  unfold canonDihedral
  suffices ∀ (k : Nat) (best : List Nat), k ≤ c.length →
      (∃ r < c.length, ∃ b : Bool, best = if b then (listRot c r).reverse else listRot c r) →
      ∃ r < c.length, ∃ b : Bool,
        canonDihedralAux c best k = if b then (listRot c r).reverse else listRot c r by
    exact this c.length c le_rfl ⟨0, hc, false, by simp [listRot]⟩
  intro k
  induction k with
  | zero => intro best _ hb; exact hb
  | succ m ih =>
    intro best hm hb
    simp only [canonDihedralAux]
    apply ih _ (by omega)
    split_ifs
    · exact ⟨m, by omega, true, rfl⟩
    · exact ⟨m, by omega, false, rfl⟩
    · exact ⟨m, by omega, true, rfl⟩
    · exact hb

private lemma canonRootedRev_cases (c : List Nat) :
    canonRootedRev c = c ∨ canonRootedRev c = c.reverse := by
  unfold canonRootedRev
  dsimp only
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma listGetNat_const5 (v k : Nat) (hk : k < 5) :
    listGetNat [v, v, v, v, v] k = v := by
  interval_cases k <;> rfl

private lemma listGetNat_const6 (v k : Nat) (hk : k < 6) :
    listGetNat [v, v, v, v, v, v] k = v := by
  interval_cases k <;> rfl

private lemma listGetNat_tail7 (v0 v k : Nat) (hk : k < 7) (hne : k ≠ 0) :
    listGetNat [v0, v, v, v, v, v, v] k = v := by
  interval_cases k <;> simp_all [listGetNat]

/-! ### Building a `ConfigInBox` from any sorted cyclic arrangement starting at an inner point -/

/-- Build a `ConfigInBox` from `p : Fin 15 → ℝ²` and monotone `α : Fin 15 → ℝ` (`0 ≤ α u ≤ 2π`)
    when `p 0` is inner (`‖p 0‖ < D15`), given the `n_in` inner positions `pos` with `pos 0 = 0`! -/
private def buildConfigFromStart
    (p : Fin 15 → ℝ²) (hp : IsStrictPacking15 p)
    (α : Fin 15 → ℝ) (hα_mono : Monotone α)
    (hα_mem : ∀ u : Fin 15, 0 ≤ α u ∧ α u ≤ 2 * Real.pi)
    (hα_cos : ∀ u v : Fin 15, p u ≠ 0 → p v ≠ 0 →
      Real.cos (α v - α u) = Real.cos (ang (p v) - ang (p u)))
    (n_in n_out : Nat) (hsum15 : n_in + n_out = 15) (hn_pos : 0 < n_in)
    (pos : Fin n_in → Fin 15) (hpos_strict : StrictMono pos) (hpos0 : pos ⟨0, hn_pos⟩ = 0)
    (hpos_iff : ∀ u : Fin 15, ‖p u‖ < D15 ↔ ∃ k : Fin n_in, pos k = u)
    (lo hi : List Nat)
    (hbounds : ∀ k : Fin n_in,
      0 < ‖p (pos k)‖ ∧
      (listGetNat lo k.val : ℝ) / QR ≤ ‖p (pos k)‖ ∧
      ‖p (pos k)‖ ≤ (listGetNat hi k.val : ℝ) / QR)
    (is22222 : Bool)
    (hsym_extra : is22222 = true →
      (List.ofFn (fun k : Fin n_in =>
        (if h : k.val + 1 < n_in then (pos ⟨k.val + 1, h⟩).val else 15) - (pos k).val - 1)) = [2, 2, 2, 2, 2] ∧
      (∀ k : Fin n_in, ‖p (pos k)‖ ≤ ‖p (pos ⟨0, hn_pos⟩)‖) ∧
      (∀ (h1 : 1 < n_in) (h4 : 4 < n_in), ‖p (pos ⟨1, h1⟩)‖ ≤ ‖p (pos ⟨4, h4⟩)‖)) :
    let gapFn : Fin n_in → Nat := fun k =>
      (if h : k.val + 1 < n_in then (pos ⟨k.val + 1, h⟩).val else 15) - (pos k).val - 1
    ConfigInBox (List.ofFn gapFn) n_in n_out is22222 lo hi := by
  intro gapFn
  set comp := List.ofFn gapFn
  have hcomp_len : comp.length = n_in := List.length_ofFn
  -- Key prefix sum identity: k + listSum (comp.take k) = (pos k).val for all k < n_in!
  have hprefix : ∀ (k : Nat) (hk : k < n_in),
      k + listSum (comp.take k) = (pos ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro hk; simp [hpos0, listSum]
    | succ m ih =>
      intro hk
      have htake : comp.take (m + 1) = comp.take m ++ [gapFn ⟨m, by omega⟩] := by
        have hget : comp[m]'(by omega) = gapFn ⟨m, by omega⟩ := by simp [comp]
        rw [List.take_succ_eq_append_getElem (by omega), hget]
      rw [htake, listSum_append]
      simp only [listSum, Nat.add_zero]
      have ihm := ih (by omega)
      have hlt_m : m + 1 < n_in := hk
      have hpos_lt : (pos ⟨m, by omega⟩).val < (pos ⟨m + 1, hk⟩).val :=
        hpos_strict (show (⟨m, by omega⟩ : Fin n_in) < ⟨m + 1, hk⟩ from Nat.lt_succ_self m)
      have hgap_m : gapFn ⟨m, by omega⟩ = (pos ⟨m + 1, hk⟩).val - (pos ⟨m, by omega⟩).val - 1 := by
        simp [gapFn, hlt_m]
      omega
  have hcomp_sum : listSum comp = n_out := by
    have hlast : n_in - 1 < n_in := by omega
    have htake : comp.take ((n_in - 1) + 1) = comp := List.take_of_length_le (by omega)
    have htake2 : comp = comp.take (n_in - 1) ++ [gapFn ⟨n_in - 1, hlast⟩] := by
      have h1 := List.take_succ_eq_append_getElem (l := comp) (i := n_in - 1) (by omega)
      rw [htake] at h1
      simpa [comp] using h1
    rw [htake2, listSum_append]
    simp only [listSum, Nat.add_zero]
    have hp := hprefix (n_in - 1) hlast
    have hnot : ¬ (n_in - 1 + 1 < n_in) := by omega
    have hgap_last : gapFn ⟨n_in - 1, hlast⟩ = 15 - (pos ⟨n_in - 1, hlast⟩).val - 1 := by
      simp [gapFn, hnot]
    have hlt15 := (pos ⟨n_in - 1, hlast⟩).isLt
    omega
  have hspec := buildNodesAux_spec comp 0 0
  -- Exact node classification for EVERY u : Fin 15!
  have hlocate : ∀ u : Fin 15,
      (∃ k : Fin n_in, pos k = u ∧ listGetNode (buildNodes comp) u.val = (false, k.val)) ∨
      (∃ (k : Fin n_in) (s : Nat), s < gapFn k ∧ u.val = (pos k).val + 1 + s ∧
        listGetNode (buildNodes comp) u.val = (true, (pos k).val - k.val + s) ∧
        (pos k).val - k.val + s < n_out ∧ D15 ≤ ‖p u‖) := by
    intro u
    -- Find largest k : Fin n_in such that (pos k).val ≤ u.val!
    have hex_k : ∃ k : Fin n_in, (pos k).val ≤ u.val ∧
        (∀ h : k.val + 1 < n_in, u.val < (pos ⟨k.val + 1, h⟩).val) := by
      suffices ∀ m : Nat, (hm : m < n_in) → (pos ⟨m, hm⟩).val ≤ u.val →
          ∃ k : Fin n_in, (pos k).val ≤ u.val ∧
            (∀ h : k.val + 1 < n_in, u.val < (pos ⟨k.val + 1, h⟩).val) by
        exact this 0 hn_pos (by simp [hpos0])
      -- Reverse induction on (n_in - 1 - m):
      intro m hm hle
      generalize hrem : n_in - 1 - m = rem
      induction rem generalizing m with
      | zero =>
        exact ⟨⟨m, hm⟩, hle, fun h => by dsimp at h; omega⟩
      | succ r ih =>
        have hm1 : m + 1 < n_in := by omega
        by_cases hnext : (pos ⟨m + 1, hm1⟩).val ≤ u.val
        · exact ih (m + 1) hm1 hnext (by omega)
        · exact ⟨⟨m, hm⟩, hle, fun h => by dsimp; omega⟩
    obtain ⟨k, hku, hnext⟩ := hex_k
    by_cases heq : (pos k).val = u.val
    · left
      refine ⟨k, Fin.ext heq, ?_⟩
      have h1 := hspec.1 k.val (by omega)
      rw [hprefix k.val k.isLt, Fin.eta, heq] at h1
      simpa [buildNodes] using h1
    · right
      set s := u.val - (pos k).val - 1
      have hs_eq : u.val = (pos k).val + 1 + s := by omega
      have hs_lt : s < gapFn k := by
        dsimp [gapFn]
        split_ifs with hlt
        · have := hnext hlt; omega
        · have := u.isLt; omega
      have hpre_k : k.val + listSum (comp.take k.val) = (pos k).val := by
        simpa [Fin.eta] using hprefix k.val k.isLt
      have hnode : listGetNode (buildNodes comp) u.val = (true, (pos k).val - k.val + s) := by
        have h2 := hspec.2 k.val s (by omega) (by simpa [comp] using hs_lt)
        have hsum_k : listSum (comp.take k.val) = (pos k).val - k.val := by omega
        rw [hpre_k, ← hs_eq, hsum_k] at h2
        simpa [buildNodes] using h2
      have hoi_lt : (pos k).val - k.val + s < n_out := by
        have hmono_k : k.val ≤ (pos k).val := by omega
        have htail_u : u.val + (n_in - 1 - k.val) < 15 := by
          by_cases hk1 : k.val + 1 < n_in
          · have hu_lt : u.val < (pos ⟨k.val + 1, hk1⟩).val := hnext hk1
            have hlast_ge : (pos ⟨n_in - 1, by omega⟩).val ≥ (pos ⟨k.val + 1, hk1⟩).val + (n_in - 1 - (k.val + 1)) := by
              suffices ∀ d : Nat, (hd : k.val + 1 + d < n_in) →
                  (pos ⟨k.val + 1 + d, hd⟩).val ≥ (pos ⟨k.val + 1, hk1⟩).val + d by
                have h := this (n_in - 1 - (k.val + 1)) (by omega)
                have heq_i : (⟨k.val + 1 + (n_in - 1 - (k.val + 1)), by omega⟩ : Fin n_in) = ⟨n_in - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [heq_i] at h; exact h
              intro d; induction d with
              | zero => intro _; simp
              | succ d' ihd =>
                intro hd
                have h1 := ihd (by omega)
                have h2 : (pos ⟨k.val + 1 + d', by omega⟩).val < (pos ⟨k.val + 1 + d' + 1, hd⟩).val :=
                  hpos_strict (show (⟨k.val + 1 + d', by omega⟩ : Fin n_in) < ⟨k.val + 1 + d' + 1, hd⟩ from Nat.lt_succ_self _)
                have heq_d : (⟨k.val + 1 + (d' + 1), hd⟩ : Fin n_in) = ⟨k.val + 1 + d' + 1, hd⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [heq_d]; omega
            have h15 := (pos ⟨n_in - 1, by omega⟩).isLt
            omega
          · have := u.isLt; omega
        omega
      have hout : D15 ≤ ‖p u‖ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨j, hj⟩ := (hpos_iff u).mp hlt
        have hj_gt : k < j := hpos_strict.lt_iff_lt.mp (by rw [hj]; exact show (pos k).val < u.val by omega)
        have hkv : k.val + 1 < n_in := by have := j.isLt; have := Fin.lt_def.mp hj_gt; omega
        have hj_ge : (pos ⟨k.val + 1, hkv⟩).val ≤ (pos j).val :=
          hpos_strict.monotone (show (⟨k.val + 1, hkv⟩ : Fin n_in) ≤ j from by
            have := Fin.lt_def.mp hj_gt; exact Nat.succ_le_of_lt this)
        have := hnext hkv
        rw [hj] at hj_ge; omega
      exact ⟨k, s, hs_lt, hs_eq, hnode, hoi_lt, hout⟩
  exact
    { p := p
      hp := hp
      α := α
      hα_mono := hα_mono
      hα_mem := hα_mem
      hα_cos := hα_cos
      h_inner := fun u k hu => by
        rcases hlocate u with ⟨k', hk', hn'⟩ | ⟨_, _, _, _, hn', _, _⟩
        · rw [hn'] at hu
          have hk'v : k'.val = k := (Prod.mk.inj hu).2
          subst hk'
          have hb := hbounds k'
          have hltD := (hpos_iff (pos k')).mpr ⟨k', rfl⟩
          rw [← hk'v]
          exact ⟨k'.isLt, hb.1, hltD, hb.2.1, hb.2.2⟩
        · rw [hn'] at hu; simp at hu
      h_outer := fun u oi hu => by
        rcases hlocate u with ⟨_, _, hn'⟩ | ⟨k, s, _, _, hn', hoi_lt, hout⟩
        · rw [hn'] at hu; simp at hu
        · rw [hn'] at hu
          have heq : oi = (pos k).val - k.val + s := (Prod.mk.inj hu).2.symm
          rw [heq]; exact ⟨hoi_lt, hout⟩
      h_in_inj := fun u v k hu hv => by
        rcases hlocate u with ⟨ku, hku, hnu⟩ | ⟨_, _, _, _, hnu, _, _⟩
        · rcases hlocate v with ⟨kv, hkv, hnv⟩ | ⟨_, _, _, _, hnv, _, _⟩
          · rw [hnu] at hu; rw [hnv] at hv
            have heq : ku = kv := Fin.ext ((Prod.mk.inj hu).2.trans (Prod.mk.inj hv).2.symm)
            rw [← hku, ← hkv, heq]
          · rw [hnv] at hv; simp at hv
        · rw [hnu] at hu; simp at hu
      h_out_pos := fun oi hoi => by
        have hex_ks : ∃ (k : Fin n_in) (s : Nat), s < gapFn k ∧ listSum (comp.take k.val) + s = oi := by
          suffices ∀ m : Nat, (hm : m ≤ n_in) → oi < listSum (comp.take m) →
              ∃ (k : Fin n_in) (s : Nat), s < gapFn k ∧ listSum (comp.take k.val) + s = oi by
            exact this n_in le_rfl (by rwa [List.take_of_length_le (by omega), hcomp_sum])
          intro m
          induction m with
          | zero => intro _ h0; simp [listSum] at h0
          | succ m' ih =>
            intro hm hoi'
            by_cases hprev : oi < listSum (comp.take m')
            · exact ih (by omega) hprev
            · have htake : comp.take (m' + 1) = comp.take m' ++ [gapFn ⟨m', by omega⟩] := by
                have hget : comp[m']'(by omega) = gapFn ⟨m', by omega⟩ := by simp [comp]
                rw [List.take_succ_eq_append_getElem (by omega), hget]
              rw [htake, listSum_append] at hoi'
              simp only [listSum, Nat.add_zero] at hoi'
              exact ⟨⟨m', by omega⟩, oi - listSum (comp.take m'), by omega,
                by change listSum (comp.take m') + (oi - listSum (comp.take m')) = oi; omega⟩
        obtain ⟨k, s, hs_lt, hs_sum⟩ := hex_ks
        have hu_lt : (pos k).val + 1 + s < 15 := by
          dsimp [gapFn] at hs_lt
          split_ifs at hs_lt with hlt
          · have := (pos ⟨k.val + 1, hlt⟩).isLt; omega
          · omega
        refine ⟨⟨(pos k).val + 1 + s, hu_lt⟩, ?_⟩
        have h2 := hspec.2 k.val s (by omega) (by simpa [comp] using hs_lt)
        have hpre_k : k.val + listSum (comp.take k.val) = (pos k).val := by
          simpa [Fin.eta] using hprefix k.val k.isLt
        rw [hpre_k, Nat.zero_add, hs_sum] at h2
        simpa [buildNodes] using h2
      h_out_mono := fun u v oi oj hu hv => by
        rcases hlocate u with ⟨_, _, hnu⟩ | ⟨ku, su, hsu_lt, hsu_eq, hnu, _, _⟩
        · rw [hnu] at hu; simp at hu
        rcases hlocate v with ⟨_, _, hnv⟩ | ⟨kv, sv, hsv_lt, hsv_eq, hnv, _, _⟩
        · rw [hnv] at hv; simp at hv
        rw [hnu] at hu; rw [hnv] at hv
        have hoi_eq : oi = (pos ku).val - ku.val + su := (Prod.mk.inj hu).2.symm
        have hoj_eq : oj = (pos kv).val - kv.val + sv := (Prod.mk.inj hv).2.symm
        have hmono_k : ∀ a b : Fin n_in, a ≤ b → (pos a).val - a.val ≤ (pos b).val - b.val := by
          intro a b hab
          have hpa : a.val ≤ (pos a).val := by
            have := hprefix a.val a.isLt; simp only [Fin.eta] at this; omega
          have hpb : b.val ≤ (pos b).val := by
            have := hprefix b.val b.isLt; simp only [Fin.eta] at this; omega
          suffices ∀ d : Nat, (hd : a.val + d < n_in) → (pos a).val + d ≤ (pos ⟨a.val + d, hd⟩).val by
            have h := this (b.val - a.val) (by omega)
            have heq_b : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n_in) = b := Fin.ext (by dsimp; omega)
            rw [heq_b] at h; omega
          intro d; induction d with
          | zero => intro _; simp
          | succ d' ihd =>
            intro hd
            have h1 := ihd (by omega)
            have h2 : (pos ⟨a.val + d', by omega⟩).val < (pos ⟨a.val + d' + 1, hd⟩).val :=
              hpos_strict (show (⟨a.val + d', by omega⟩ : Fin n_in) < ⟨a.val + d' + 1, hd⟩ from Nat.lt_succ_self _)
            have heq_d : (⟨a.val + (d' + 1), hd⟩ : Fin n_in) = ⟨a.val + d' + 1, hd⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq_d]; omega
        have hstep_gap : ∀ (a b : Fin n_in), a < b → (pos a).val + 1 + gapFn a ≤ (pos b).val := by
          intro a b hab
          have ha1 : a.val + 1 < n_in := by have := b.isLt; have := Fin.lt_def.mp hab; omega
          have hgap_a : gapFn a = (pos ⟨a.val + 1, ha1⟩).val - (pos a).val - 1 := by simp [gapFn, ha1]
          have hlt_p : (pos a).val < (pos ⟨a.val + 1, ha1⟩).val :=
            hpos_strict (show a < ⟨a.val + 1, ha1⟩ from Nat.lt_succ_self _)
          have hle_b : (pos ⟨a.val + 1, ha1⟩).val ≤ (pos b).val :=
            hpos_strict.monotone (show (⟨a.val + 1, ha1⟩ : Fin n_in) ≤ b from Nat.succ_le_of_lt hab)
          omega
        have hku_le : ku.val ≤ (pos ku).val := by
          have := hprefix ku.val ku.isLt; simp only [Fin.eta] at this; omega
        have hkv_le : kv.val ≤ (pos kv).val := by
          have := hprefix kv.val kv.isLt; simp only [Fin.eta] at this; omega
        have hsub_u : (pos ku).val + 1 + su < (if h : ku.val + 1 < n_in then (pos ⟨ku.val + 1, h⟩).val else 15) := by
          dsimp [gapFn] at hsu_lt; split_ifs at hsu_lt ⊢ with h <;> omega
        have hsub_v : (pos kv).val + 1 + sv < (if h : kv.val + 1 < n_in then (pos ⟨kv.val + 1, h⟩).val else 15) := by
          dsimp [gapFn] at hsv_lt; split_ifs at hsv_lt ⊢ with h <;> omega
        have hlt_of_ku_lt : ku < kv → oi < oj ∧ u < v := by
          intro hlt
          have hgap := hstep_gap ku kv hlt
          have hku1 : ku.val + 1 < n_in := by have := kv.isLt; have := Fin.lt_def.mp hlt; omega
          have hnext_le : (pos ⟨ku.val + 1, hku1⟩).val - (ku.val + 1) ≤ (pos kv).val - kv.val :=
            hmono_k ⟨ku.val + 1, hku1⟩ kv (Nat.succ_le_of_lt hlt)
          have hpos_lt : (pos ku).val < (pos ⟨ku.val + 1, hku1⟩).val :=
            hpos_strict (show ku < ⟨ku.val + 1, hku1⟩ from Nat.lt_succ_self _)
          have hku1_le : ku.val + 1 ≤ (pos ⟨ku.val + 1, hku1⟩).val := by
            have := hprefix (ku.val + 1) hku1; omega
          simp only [hku1, ↓reduceDIte] at hsub_u
          exact ⟨by omega, show u.val < v.val by omega⟩
        have hlt_of_kv_lt : kv < ku → oj < oi ∧ v < u := by
          intro hlt
          have hgap := hstep_gap kv ku hlt
          have hkv1 : kv.val + 1 < n_in := by have := ku.isLt; have := Fin.lt_def.mp hlt; omega
          have hnext_le : (pos ⟨kv.val + 1, hkv1⟩).val - (kv.val + 1) ≤ (pos ku).val - ku.val :=
            hmono_k ⟨kv.val + 1, hkv1⟩ ku (Nat.succ_le_of_lt hlt)
          have hpos_lt : (pos kv).val < (pos ⟨kv.val + 1, hkv1⟩).val :=
            hpos_strict (show kv < ⟨kv.val + 1, hkv1⟩ from Nat.lt_succ_self _)
          have hkv1_le : kv.val + 1 ≤ (pos ⟨kv.val + 1, hkv1⟩).val := by
            have := hprefix (kv.val + 1) hkv1; omega
          simp only [hkv1, ↓reduceDIte] at hsub_v
          exact ⟨by omega, show v.val < u.val by omega⟩
        rcases lt_trichotomy ku kv with h1 | h2 | h3
        · have ⟨ha, hb⟩ := hlt_of_ku_lt h1; exact ⟨fun _ => hb, fun _ => ha⟩
        · subst h2
          constructor
          · intro hlt; exact show u.val < v.val by omega
          · intro hlt; have : u.val < v.val := hlt; omega
        · have ⟨ha, hb⟩ := hlt_of_kv_lt h3
          exact ⟨fun h => absurd h (by omega), fun h => absurd h (not_lt.mpr hb.le)⟩
      h_in_exists := fun k hk => by
        refine ⟨pos ⟨k, hk⟩, ?_⟩
        have h1 := hspec.1 k (by omega)
        rw [hprefix k hk] at h1
        simpa [buildNodes] using h1
      h_sym := fun his => by
        have ⟨hcomp2, hmax0, h1le4⟩ := hsym_extra his
        refine ⟨hcomp2, ?_, ?_⟩
        · intro u0 ui i hu0 hui
          rcases hlocate u0 with ⟨k0, hk0, hn0⟩ | ⟨_, _, _, _, hn0, _, _⟩
          · rcases hlocate ui with ⟨ki, hki, hni⟩ | ⟨_, _, _, _, hni, _, _⟩
            · rw [hn0] at hu0; rw [hni] at hui
              have hk0_eq : k0 = ⟨0, hn_pos⟩ := Fin.ext (Prod.mk.inj hu0).2
              rw [← hk0, ← hki, hk0_eq]; exact hmax0 ki
            · rw [hni] at hui; simp at hui
          · rw [hn0] at hu0; simp at hu0
        · intro u1 u4 hu1 hu4
          rcases hlocate u1 with ⟨k1, hk1, hn1⟩ | ⟨_, _, _, _, hn1, _, _⟩
          · rcases hlocate u4 with ⟨k4, hk4, hn4⟩ | ⟨_, _, _, _, hn4, _, _⟩
            · rw [hn1] at hu1; rw [hn4] at hu4
              have hk1v : k1.val = 1 := (Prod.mk.inj hu1).2
              have hk4v : k4.val = 4 := (Prod.mk.inj hu4).2
              have h1lt : 1 < n_in := by omega
              have h4lt : 4 < n_in := by omega
              have hk1_eq : k1 = ⟨1, h1lt⟩ := Fin.ext hk1v
              have hk4_eq : k4 = ⟨4, h4lt⟩ := Fin.ext hk4v
              rw [← hk1, ← hk4, hk1_eq, hk4_eq]; exact h1le4 h1lt h4lt
            · rw [hn4] at hu4; simp at hu4
          · rw [hn1] at hu1; simp at hu1 }

/-! ### Rotating and reflecting a strict packing on `Fin 15` -/

/-- Given a strict packing `p` with `n_in` nonzero inner points (`‖p i‖ < D15`) and all points
    nonzero, extract a starting composition `baseComp` (length `n_in`, sum `15 - n_in`) such that
    for ANY rotation `r < n_in` and reflection flag `doRev : Bool`, we get a `ConfigInBox` for
    `if doRev then (listRot baseComp r).reverse else listRot baseComp r`! -/
private lemma exists_base_and_sym_config
    {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p)
    (hpnz : ∀ i : Fin 15, 0 < ‖p i‖)
    (n_in n_out : Nat) (hsum15 : n_in + n_out = 15) (hn_ge2 : 2 ≤ n_in)
    (hcardI : (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)).card = n_in) :
    ∃ (baseComp : List Nat),
      baseComp.length = n_in ∧ listSum baseComp = n_out ∧
      (∀ (r : Nat) (_hr : r < n_in) (doRev : Bool) (lo hi : List Nat) (is22222 : Bool),
        (∀ i : Fin 15, ‖p i‖ < D15 →
          ∀ k : Nat, k < n_in → (listGetNat lo k : ℝ) / QR ≤ ‖p i‖ ∧ ‖p i‖ ≤ (listGetNat hi k : ℝ) / QR) →
        is22222 = false →
        Nonempty (ConfigInBox (if doRev then (listRot baseComp r).reverse else listRot baseComp r)
          n_in n_out false lo hi)) := by
  have hn_pos : 0 < n_in := by omega
  -- Sort all 15 points by `ang`
  obtain ⟨f, _, hf_mono⟩ := sort_finset_by_ang p Finset.univ
  have hf_card : (Finset.univ : Finset (Fin 15)).card = 15 := by simp
  let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective (fun u => f ⟨u.val, by omega⟩) (by
    rw [← Finite.injective_iff_bijective]
    intro a b hab; exact Fin.ext (by have := congrArg Fin.val (f.injective hab); simpa using this))
  have he_mono : Monotone (fun u : Fin 15 => ang (p (e15 u))) := fun a b hab => hf_mono hab
  set Iidx : Finset (Fin 15) := Finset.univ.filter (fun u => ‖p (e15 u)‖ < D15)
  have hIidx_card : Iidx.card = n_in := by
    rw [← hcardI]
    refine Finset.card_bij (fun u _ => e15 u) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u1 _ u2 _ h; exact e15.injective h
    · intro i hi
      refine ⟨e15.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e15.apply_symm_apply i⟩
      simpa using (Finset.mem_filter.mp hi).2
  let posIso := Iidx.orderIsoOfFin hIidx_card
  let pos0 : Fin n_in → Fin 15 := fun k => (posIso k).val
  have hpos0_strict : StrictMono pos0 := fun k1 k2 h => posIso.strictMono h
  have hpos0_iff : ∀ u : Fin 15, ‖p (e15 u)‖ < D15 ↔ ∃ k : Fin n_in, pos0 k = u := by
    intro u
    constructor
    · intro hu
      have hmem : u ∈ Iidx := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      obtain ⟨k, hk⟩ := posIso.surjective ⟨u, hmem⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact (Finset.mem_filter.mp (posIso k).property).2
  -- Helper: build shifted packing starting at pos0 r
  let shiftAt (r : Fin n_in) (u : Fin 15) : Fin 15 := ⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩
  let pRot (r : Fin n_in) : Fin 15 → ℝ² := fun u => p (e15 (shiftAt r u))
  let αRot (r : Fin n_in) : Fin 15 → ℝ := fun u =>
    ang (pRot r u) - ang (pRot r 0) + if u.val + (pos0 r).val < 15 then 0 else 2 * Real.pi
  let posRot (r : Fin n_in) : Fin n_in → Fin 15 := fun k =>
    let src : Fin n_in := ⟨(r.val + k.val) % n_in, Nat.mod_lt _ hn_pos⟩
    ⟨((pos0 src).val + 15 - (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩
  -- Define baseComp from r = 0!
  let baseGap : Fin n_in → Nat := fun k =>
    let k' : Fin n_in := ⟨(k.val + 1) % n_in, Nat.mod_lt _ hn_pos⟩
    ((pos0 k').val + 15 - (pos0 k).val) % 15 - 1
  set baseComp := List.ofFn baseGap
  -- Verify helper facts for ANY r : Fin n_in:
  have hpRot_strict : ∀ r : Fin n_in, IsStrictPacking15 (pRot r) := fun r => by
    refine ⟨fun u => hp.1 _, fun u v huv => hp.2 _ _ ?_⟩
    intro heq
    have hs := e15.injective heq
    have hv : (u.val + (pos0 r).val) % 15 = (v.val + (pos0 r).val) % 15 := congrArg Fin.val hs
    have hu := u.isLt; have hv' := v.isLt; have hr := (pos0 r).isLt
    exact huv (Fin.ext (by omega))
  have hαRot_mono : ∀ r : Fin n_in, Monotone (αRot r) := fun r u v huv => by
    dsimp [αRot, pRot, shiftAt]
    have hu := u.isLt; have hv := v.isLt; have hr := (pos0 r).isLt
    have huv_val : u.val ≤ v.val := huv
    have h0_eq : (⟨(0 + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = pos0 r :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hr])
    by_cases h1 : v.val + (pos0 r).val < 15
    · have h0 : u.val + (pos0 r).val < 15 := by omega
      simp only [h0, h1, ↓reduceIte]
      have hle : (⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤
          ⟨(v.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ := by
        show (u.val + (pos0 r).val) % 15 ≤ (v.val + (pos0 r).val) % 15
        rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]; omega
      linarith [he_mono hle]
    · by_cases h0 : u.val + (pos0 r).val < 15
      · simp only [h0, h1, ↓reduceIte]
        have hm1 := ang_mem (p (e15 ⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩))
        have hm2 := ang_mem (p (e15 ⟨(v.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩))
        linarith
      · simp only [h0, h1, ↓reduceIte]
        have hmu : (u.val + (pos0 r).val) % 15 = u.val + (pos0 r).val - 15 := by omega
        have hmv : (v.val + (pos0 r).val) % 15 = v.val + (pos0 r).val - 15 := by omega
        have hle : (⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤
            ⟨(v.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ := by
          show (u.val + (pos0 r).val) % 15 ≤ (v.val + (pos0 r).val) % 15; omega
        linarith [he_mono hle]
  have hαRot_mem : ∀ (r : Fin n_in) (u : Fin 15), 0 ≤ αRot r u ∧ αRot r u ≤ 2 * Real.pi := fun r u => by
    dsimp [αRot, pRot, shiftAt]
    have hu := u.isLt; have hr := (pos0 r).isLt
    have h0_eq : (⟨(0 + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = pos0 r :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hr])
    rw [h0_eq]
    have hmu := ang_mem (p (e15 ⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩))
    have hmr := ang_mem (p (e15 (pos0 r)))
    by_cases h1 : u.val + (pos0 r).val < 15
    · simp only [h1, ↓reduceIte]
      have hge : pos0 r ≤ ⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ := by
        show (pos0 r).val ≤ (u.val + (pos0 r).val) % 15
        rw [Nat.mod_eq_of_lt h1]; omega
      exact ⟨by linarith [he_mono hge], by linarith⟩
    · simp only [h1, ↓reduceIte]
      have hle : (⟨(u.val + (pos0 r).val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤ pos0 r := by
        show (u.val + (pos0 r).val) % 15 ≤ (pos0 r).val; omega
      exact ⟨by linarith, by linarith [he_mono hle]⟩
  have hαRot_zero : ∀ r : Fin n_in, αRot r 0 = 0 := fun r => by
    dsimp [αRot]; have hr := (pos0 r).isLt; simp [hr]
  have hαRot_cos : ∀ (r : Fin n_in) (u v : Fin 15),
      Real.cos (αRot r v - αRot r u) = Real.cos (ang (pRot r v) - ang (pRot r u)) := fun r u v => by
    dsimp [αRot]
    split_ifs
    · congr 1; ring
    · have : ang (pRot r v) - ang (pRot r 0) + 0 - (ang (pRot r u) - ang (pRot r 0) + 2 * Real.pi) =
          (ang (pRot r v) - ang (pRot r u)) - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
    · have : ang (pRot r v) - ang (pRot r 0) + 2 * Real.pi - (ang (pRot r u) - ang (pRot r 0) + 0) =
          (ang (pRot r v) - ang (pRot r u)) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    · congr 1; ring
  have hposRot_strict : ∀ r : Fin n_in, StrictMono (posRot r) := fun r k1 k2 hlt => by
    dsimp [posRot]
    show ((pos0 ⟨(r.val + k1.val) % n_in, _⟩).val + 15 - (pos0 r).val) % 15 <
         ((pos0 ⟨(r.val + k2.val) % n_in, _⟩).val + 15 - (pos0 r).val) % 15
    have hlt_v : k1.val < k2.val := hlt
    have hk1 := k1.isLt; have hk2 := k2.isLt; have hr := r.isLt
    by_cases h1 : r.val + k2.val < n_in
    · have h0 : r.val + k1.val < n_in := by omega
      have hs1 : (⟨(r.val + k1.val) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = ⟨r.val + k1.val, h0⟩ := Fin.ext (Nat.mod_eq_of_lt h0)
      have hs2 : (⟨(r.val + k2.val) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = ⟨r.val + k2.val, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
      rw [hs1, hs2]
      have hge1 : (pos0 r).val ≤ (pos0 ⟨r.val + k1.val, h0⟩).val :=
        hpos0_strict.monotone (show r ≤ ⟨r.val + k1.val, h0⟩ by show r.val ≤ r.val + k1.val; omega)
      have hlt12 : (pos0 ⟨r.val + k1.val, h0⟩).val < (pos0 ⟨r.val + k2.val, h1⟩).val :=
        hpos0_strict (show (⟨r.val + k1.val, h0⟩ : Fin n_in) < ⟨r.val + k2.val, h1⟩ by show r.val + k1.val < r.val + k2.val; omega)
      have hp2 := (pos0 ⟨r.val + k2.val, h1⟩).isLt
      omega
    · by_cases h0 : r.val + k1.val < n_in
      · have hs1 : (⟨(r.val + k1.val) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = ⟨r.val + k1.val, h0⟩ := Fin.ext (Nat.mod_eq_of_lt h0)
        have hmod2 : (r.val + k2.val) % n_in = r.val + k2.val - n_in :=
          calc (r.val + k2.val) % n_in = ((r.val + k2.val - n_in) + n_in) % n_in := by congr 1; omega
            _ = (r.val + k2.val - n_in) % n_in := Nat.add_mod_right _ _
            _ = r.val + k2.val - n_in := Nat.mod_eq_of_lt (by omega)
        have hs2 : (⟨(r.val + k2.val) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = ⟨r.val + k2.val - n_in, by omega⟩ := Fin.ext hmod2
        rw [hs1, hs2]
        have hge1 : (pos0 r).val ≤ (pos0 ⟨r.val + k1.val, h0⟩).val :=
          hpos0_strict.monotone (show r ≤ ⟨r.val + k1.val, h0⟩ by show r.val ≤ r.val + k1.val; omega)
        have hlt2 : (pos0 ⟨r.val + k2.val - n_in, by omega⟩).val < (pos0 r).val :=
          hpos0_strict (show (⟨r.val + k2.val - n_in, by omega⟩ : Fin n_in) < r by show r.val + k2.val - n_in < r.val; omega)
        have hp1 := (pos0 ⟨r.val + k1.val, h0⟩).isLt; have hpr := (pos0 r).isLt
        omega
      · have hmod1 : (r.val + k1.val) % n_in = r.val + k1.val - n_in :=
          calc (r.val + k1.val) % n_in = ((r.val + k1.val - n_in) + n_in) % n_in := by congr 1; omega
            _ = (r.val + k1.val - n_in) % n_in := Nat.add_mod_right _ _
            _ = r.val + k1.val - n_in := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (r.val + k2.val) % n_in = r.val + k2.val - n_in :=
          calc (r.val + k2.val) % n_in = ((r.val + k2.val - n_in) + n_in) % n_in := by congr 1; omega
            _ = (r.val + k2.val - n_in) % n_in := Nat.add_mod_right _ _
            _ = r.val + k2.val - n_in := Nat.mod_eq_of_lt (by omega)
        have hs1 : (⟨(r.val + k1.val) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = ⟨r.val + k1.val - n_in, by omega⟩ := Fin.ext hmod1
        have hs2 : (⟨(r.val + k2.val) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = ⟨r.val + k2.val - n_in, by omega⟩ := Fin.ext hmod2
        rw [hs1, hs2]
        have hlt12 : (pos0 ⟨r.val + k1.val - n_in, by omega⟩).val < (pos0 ⟨r.val + k2.val - n_in, by omega⟩).val :=
          hpos0_strict (show (⟨r.val + k1.val - n_in, by omega⟩ : Fin n_in) < ⟨r.val + k2.val - n_in, by omega⟩ by
            show r.val + k1.val - n_in < r.val + k2.val - n_in; omega)
        have hlt2r : (pos0 ⟨r.val + k2.val - n_in, by omega⟩).val < (pos0 r).val :=
          hpos0_strict (show (⟨r.val + k2.val - n_in, by omega⟩ : Fin n_in) < r by show r.val + k2.val - n_in < r.val; omega)
        have hpr := (pos0 r).isLt
        omega
  have hposRot_0 : ∀ r : Fin n_in, posRot r ⟨0, hn_pos⟩ = 0 := fun r => Fin.ext (by
    dsimp [posRot]; have hr := r.isLt; have hpr := (pos0 r).isLt
    have hs : (⟨r.val % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = r := Fin.ext (Nat.mod_eq_of_lt hr)
    rw [hs]; omega)
  have hposRot_iff : ∀ (r : Fin n_in) (u : Fin 15), ‖pRot r u‖ < D15 ↔ ∃ k : Fin n_in, posRot r k = u := by
    intro r u
    dsimp [pRot, shiftAt]
    rw [hpos0_iff]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨⟨(j.val + n_in - r.val) % n_in, Nat.mod_lt _ hn_pos⟩, Fin.ext ?_⟩
      dsimp [posRot]
      have hjv := j.isLt; have hrv := r.isLt
      have hsrc : (⟨(r.val + (j.val + n_in - r.val) % n_in) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = j :=
        Fin.ext (by
          dsimp
          by_cases hle : r.val ≤ j.val
          · have h1 : (j.val + n_in - r.val) % n_in = j.val - r.val :=
              calc (j.val + n_in - r.val) % n_in = ((j.val - r.val) + n_in) % n_in := by congr 1; omega
                _ = (j.val - r.val) % n_in := Nat.add_mod_right _ _
                _ = j.val - r.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show r.val + (j.val - r.val) = j.val by omega, Nat.mod_eq_of_lt hjv]
          · have h1 : (j.val + n_in - r.val) % n_in = j.val + n_in - r.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show r.val + (j.val + n_in - r.val) = j.val + n_in by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hjv])
      rw [hsrc]
      have hjval : (pos0 j).val = (u.val + (pos0 r).val) % 15 := congrArg Fin.val hj
      have hu := u.isLt; have hpr := (pos0 r).isLt
      omega
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(r.val + k.val) % n_in, Nat.mod_lt _ hn_pos⟩, Fin.ext ?_⟩
      dsimp [posRot]
      have hp1 := (pos0 ⟨(r.val + k.val) % n_in, Nat.mod_lt _ hn_pos⟩).isLt
      have hpr := (pos0 r).isLt
      omega
  -- Check that the gapFn of `posRot r` equals `listRot baseComp r.val`!
  have hgapRot_eq : ∀ r : Fin n_in,
      List.ofFn (fun k : Fin n_in =>
        (if h : k.val + 1 < n_in then (posRot r ⟨k.val + 1, h⟩).val else 15) - (posRot r k).val - 1) =
      listRot baseComp r.val := by
    intro r
    apply List.ext_getElem (by simp [listRot_length, baseComp])
    intro i hi1 hi2
    have hi : i < n_in := by simp at hi1; exact hi1
    simp only [List.getElem_ofFn]
    have hrot_get : (listRot baseComp r.val)[i]'hi2 = baseGap ⟨(r.val + i) % n_in, Nat.mod_lt _ hn_pos⟩ := by
      have hr := r.isLt
      have hlen_drop : (baseComp.drop r.val).length = n_in - r.val := by simp [baseComp]
      change (baseComp.drop r.val ++ baseComp.take r.val)[i]'(by simpa [listRot] using hi2) = _
      by_cases h1 : i < n_in - r.val
      · rw [List.getElem_append_left (by omega)]
        simp [baseComp, Nat.mod_eq_of_lt (show r.val + i < n_in by omega)]
      · rw [List.getElem_append_right (by omega)]
        have hmod : (r.val + i) % n_in = r.val + i - n_in :=
          calc (r.val + i) % n_in = ((r.val + i - n_in) + n_in) % n_in := by congr 1; omega
            _ = (r.val + i - n_in) % n_in := Nat.add_mod_right _ _
            _ = r.val + i - n_in := Nat.mod_eq_of_lt (by omega)
        simp [baseComp, hmod]
        congr 1; apply Fin.ext; dsimp; omega
    rw [hrot_get]
    dsimp [baseGap, posRot]
    have hnext_mod : ((r.val + i) % n_in + 1) % n_in = (r.val + (i + 1)) % n_in := by
      rw [Nat.add_mod ((r.val + i) % n_in) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hp_cur := (pos0 ⟨(r.val + i) % n_in, Nat.mod_lt _ hn_pos⟩).isLt
    have hpr := (pos0 r).isLt
    by_cases hlt_i : i + 1 < n_in
    · simp only [hlt_i, ↓reduceDIte]
      have heq_next : (⟨((r.val + i) % n_in + 1) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) =
          ⟨(r.val + (i + 1)) % n_in, Nat.mod_lt _ hn_pos⟩ := Fin.ext hnext_mod
      rw [heq_next]
      have hstrict_step : (posRot r ⟨i, hi⟩).val < (posRot r ⟨i + 1, hlt_i⟩).val :=
        hposRot_strict r (show (⟨i, hi⟩ : Fin n_in) < ⟨i + 1, hlt_i⟩ from Nat.lt_succ_self i)
      dsimp [posRot] at hstrict_step
      have hp_nxt := (pos0 ⟨(r.val + (i + 1)) % n_in, Nat.mod_lt _ hn_pos⟩).isLt
      omega
    · simp only [hlt_i, ↓reduceDIte]
      have hi_last : i + 1 = n_in := by omega
      have heq_next : (⟨((r.val + i) % n_in + 1) % n_in, Nat.mod_lt _ hn_pos⟩ : Fin n_in) = r :=
        Fin.ext (by dsimp; rw [hnext_mod, hi_last, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])
      rw [heq_next]
      have hpos_gt0 : 0 < (posRot r ⟨i, hi⟩).val := by
        have hlt := hposRot_strict r (show (⟨0, hn_pos⟩ : Fin n_in) < ⟨i, hi⟩ by show 0 < i; omega)
        rw [hposRot_0 r] at hlt; exact hlt
      dsimp [posRot] at hpos_gt0
      omega
  -- Check that `listSum baseComp = n_out` (using r = 0):
  have hbase_sum : listSum baseComp = n_out := by
    have hrot0 := hgapRot_eq ⟨0, hn_pos⟩
    have hrot0_eq : listRot baseComp 0 = baseComp := by simp [listRot]
    rw [hrot0_eq] at hrot0
    have hsum_fn : ∀ m : Nat, (hm : m < n_in) →
        m + listSum ((List.ofFn (fun k : Fin n_in =>
          (if h : k.val + 1 < n_in then (posRot ⟨0, hn_pos⟩ ⟨k.val + 1, h⟩).val else 15) -
            (posRot ⟨0, hn_pos⟩ k).val - 1)).take m) = (posRot ⟨0, hn_pos⟩ ⟨m, hm⟩).val := by
      intro m; induction m with
      | zero => intro hm; simp [hposRot_0, listSum]
      | succ m' ih =>
        intro hm
        set L := List.ofFn (fun k : Fin n_in =>
          (if h : k.val + 1 < n_in then (posRot ⟨0, hn_pos⟩ ⟨k.val + 1, h⟩).val else 15) -
            (posRot ⟨0, hn_pos⟩ k).val - 1)
        rw [List.take_succ_eq_append_getElem (by simp [L]; omega), listSum_append]
        simp only [listSum, Nat.add_zero]
        have hget : L[m']'(by simp [L]; omega) =
            (posRot ⟨0, hn_pos⟩ ⟨m' + 1, hm⟩).val - (posRot ⟨0, hn_pos⟩ ⟨m', by omega⟩).val - 1 := by
          simp [L, hm]
        have hlt := hposRot_strict ⟨0, hn_pos⟩ (show (⟨m', by omega⟩ : Fin n_in) < ⟨m' + 1, hm⟩ from Nat.lt_succ_self m')
        have ihm := ih (by omega)
        omega
    rw [← hrot0]
    set L := List.ofFn (fun k : Fin n_in =>
      (if h : k.val + 1 < n_in then (posRot ⟨0, hn_pos⟩ ⟨k.val + 1, h⟩).val else 15) -
        (posRot ⟨0, hn_pos⟩ k).val - 1)
    have hlast : n_in - 1 < n_in := by omega
    have htake : L.take ((n_in - 1) + 1) = L := List.take_of_length_le (by simp [L]; omega)
    have htake2 : L = L.take (n_in - 1) ++ [L[n_in - 1]'(by simp [L]; omega)] := by
      have h1 := List.take_succ_eq_append_getElem (l := L) (i := n_in - 1) (by simp [L]; omega)
      rwa [htake] at h1
    rw [htake2, listSum_append]
    simp only [listSum, Nat.add_zero]
    have hpre := hsum_fn (n_in - 1) hlast
    have hget : L[n_in - 1]'(by simp [L]; omega) = 15 - (posRot ⟨0, hn_pos⟩ ⟨n_in - 1, hlast⟩).val - 1 := by
      simp [L, show ¬ (n_in - 1 + 1 < n_in) by omega]
    have h15 := (posRot ⟨0, hn_pos⟩ ⟨n_in - 1, hlast⟩).isLt
    omega
  refine ⟨baseComp, List.length_ofFn, hbase_sum, ?_⟩
  intro r hr doRev lo hi is22222 hbox hisF
  subst hisF
  let rf : Fin n_in := ⟨r, hr⟩
  cases doRev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hgapRot_eq rf]
    exact ⟨buildConfigFromStart (pRot rf) (hpRot_strict rf) (αRot rf) (hαRot_mono rf)
      (hαRot_mem rf) (fun u v _ _ => hαRot_cos rf u v) n_in n_out hsum15 hn_pos
      (posRot rf) (hposRot_strict rf) (hposRot_0 rf) (hposRot_iff rf) lo hi
      (fun k => ⟨hpnz _, hbox _ ((hposRot_iff rf (posRot rf k)).mpr ⟨k, rfl⟩) k.val k.isLt⟩)
      false (fun h => by simp at h)⟩
  | true =>
    simp only [↓reduceIte]
    -- Reflect `pRot rf` via u ↦ (15 - u.val) % 15!
    let pRev : Fin 15 → ℝ² := fun u => pRot rf ⟨(15 - u.val) % 15, Nat.mod_lt _ (by omega)⟩
    let αRev : Fin 15 → ℝ := fun u =>
      if h : u.val = 0 then 0 else 2 * Real.pi - αRot rf ⟨15 - u.val, by omega⟩
    let posRev : Fin n_in → Fin 15 := fun k =>
      if h : k.val = 0 then 0
      else ⟨15 - (posRot rf ⟨n_in - k.val, by omega⟩).val, by
        have h0 := hposRot_0 rf
        have hgt : 0 < (posRot rf ⟨n_in - k.val, by omega⟩).val := by
          have := hposRot_strict rf (show (⟨0, hn_pos⟩ : Fin n_in) < ⟨n_in - k.val, by omega⟩ by
            show 0 < n_in - k.val; omega)
          rw [h0] at this; exact this
        omega⟩
    have hpRev_strict : IsStrictPacking15 pRev := by
      refine ⟨fun u => (hpRot_strict rf).1 _, fun u v huv => (hpRot_strict rf).2 _ _ ?_⟩
      intro heq
      have hv : (15 - u.val) % 15 = (15 - v.val) % 15 := congrArg Fin.val heq
      have hu := u.isLt; have hv' := v.isLt
      exact huv (Fin.ext (by omega))
    have hαRev_mono : Monotone αRev := fun u v huv => by
      dsimp [αRev]
      have hu := u.isLt; have hv := v.isLt; have huv_v : u.val ≤ v.val := huv
      split_ifs with h1 h2 h2
      · exact le_rfl
      · linarith [(hαRot_mem rf ⟨15 - v.val, by omega⟩).2]
      · omega
      · have hle : (⟨15 - v.val, by omega⟩ : Fin 15) ≤ ⟨15 - u.val, by omega⟩ := by
          show 15 - v.val ≤ 15 - u.val; omega
        linarith [hαRot_mono rf hle]
    have hαRev_mem : ∀ u : Fin 15, 0 ≤ αRev u ∧ αRev u ≤ 2 * Real.pi := fun u => by
      dsimp [αRev]
      split_ifs with h0
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · have hm := hαRot_mem rf ⟨15 - u.val, by omega⟩
        exact ⟨by linarith, by linarith⟩
    have hαRev_cos : ∀ u v : Fin 15, pRev u ≠ 0 → pRev v ≠ 0 →
        Real.cos (αRev v - αRev u) = Real.cos (ang (pRev v) - ang (pRev u)) := fun u v _ _ => by
      have hu := u.isLt; have hv := v.isLt
      have h0u : ∀ x : Fin 15, x.val = 0 → (⟨(15 - x.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = 0 :=
        fun x hx => Fin.ext (by simp [hx])
      have hnu : ∀ (x : Fin 15) (_hx : x.val ≠ 0), (⟨(15 - x.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = ⟨15 - x.val, by have := x.isLt; omega⟩ :=
        fun x hx => Fin.ext (Nat.mod_eq_of_lt (by have := x.isLt; omega))
      dsimp [αRev, pRev]
      split_ifs with hv0 hu0 hu0
      · rw [h0u v hv0, h0u u hu0]; simp
      · rw [h0u v hv0, hnu u hu0]
        have h1 : 0 - (2 * Real.pi - αRot rf ⟨15 - u.val, by omega⟩) =
            (αRot rf ⟨15 - u.val, by omega⟩ - αRot rf 0) - 2 * Real.pi := by rw [hαRot_zero]; ring
        rw [h1, Real.cos_sub_two_pi, hαRot_cos rf 0 ⟨15 - u.val, by omega⟩, ← Real.cos_neg]
        congr 1; ring
      · rw [hnu v hv0, h0u u hu0]
        have h1 : 2 * Real.pi - αRot rf ⟨15 - v.val, by omega⟩ - 0 =
            2 * Real.pi - (αRot rf ⟨15 - v.val, by omega⟩ - αRot rf 0) := by rw [hαRot_zero]; ring
        rw [h1, Real.cos_two_pi_sub, hαRot_cos rf 0 ⟨15 - v.val, by omega⟩]
      · rw [hnu v hv0, hnu u hu0]
        have h1 : 2 * Real.pi - αRot rf ⟨15 - v.val, by omega⟩ - (2 * Real.pi - αRot rf ⟨15 - u.val, by omega⟩) =
            -(αRot rf ⟨15 - v.val, by omega⟩ - αRot rf ⟨15 - u.val, by omega⟩) := by ring
        rw [h1, Real.cos_neg, hαRot_cos rf ⟨15 - u.val, by omega⟩ ⟨15 - v.val, by omega⟩]
    have hposRev_strict : StrictMono posRev := fun k1 k2 hlt => by
      dsimp [posRev]
      have hk1 := k1.isLt; have hk2 := k2.isLt; have hltv : k1.val < k2.val := hlt
      split_ifs with h1 h2 h2
      · omega
      · show 0 < 15 - (posRot rf ⟨n_in - k2.val, by omega⟩).val
        have := (posRot rf ⟨n_in - k2.val, by omega⟩).isLt; omega
      · omega
      · show 15 - (posRot rf ⟨n_in - k1.val, by omega⟩).val < 15 - (posRot rf ⟨n_in - k2.val, by omega⟩).val
        have hstrict := hposRot_strict rf (show (⟨n_in - k2.val, by omega⟩ : Fin n_in) < ⟨n_in - k1.val, by omega⟩ by
          show n_in - k2.val < n_in - k1.val; omega)
        have hlt15 := (posRot rf ⟨n_in - k1.val, by omega⟩).isLt
        omega
    have hposRev_0 : posRev ⟨0, hn_pos⟩ = 0 := by simp [posRev]
    have hposRev_iff : ∀ u : Fin 15, ‖pRev u‖ < D15 ↔ ∃ k : Fin n_in, posRev k = u := by
      intro u; dsimp [pRev]; rw [hposRot_iff rf]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hj0 : j.val = 0
        · refine ⟨⟨0, hn_pos⟩, ?_⟩
          have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj0
          rw [hj_eq, hposRot_0] at hj
          have hu0 : u.val = 0 := by
            have h1 := congrArg Fin.val hj; dsimp at h1; have := u.isLt; omega
          exact Fin.ext (by simp [posRev, hu0])
        · refine ⟨⟨n_in - j.val, by omega⟩, Fin.ext ?_⟩
          have hne : n_in - j.val ≠ 0 := by have := j.isLt; omega
          simp only [posRev, hne, ↓reduceDIte]
          have hidx : (⟨n_in - (n_in - j.val), by omega⟩ : Fin n_in) = j := Fin.ext (by dsimp; have := j.isLt; omega)
          rw [hidx]
          have hjv := congrArg Fin.val hj; dsimp at hjv
          have hu_ne : u.val ≠ 0 := by
            intro hu0; rw [hu0] at hjv
            have hgt : 0 < (posRot rf j).val := by
              have := hposRot_strict rf (show (⟨0, hn_pos⟩ : Fin n_in) < j by show 0 < j.val; omega)
              rw [hposRot_0] at this; exact this
            omega
          have hu := u.isLt; omega
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k.val = 0
        · refine ⟨⟨0, hn_pos⟩, Fin.ext ?_⟩
          simp [posRev, hk0, hposRot_0]
        · refine ⟨⟨n_in - k.val, by omega⟩, Fin.ext ?_⟩
          simp only [posRev, hk0, ↓reduceDIte]
          have hgt : 0 < (posRot rf ⟨n_in - k.val, by omega⟩).val := by
            have := hposRot_strict rf (show (⟨0, hn_pos⟩ : Fin n_in) < ⟨n_in - k.val, by omega⟩ by
              show 0 < n_in - k.val; omega)
            rw [hposRot_0] at this; exact this
          have h15 := (posRot rf ⟨n_in - k.val, by omega⟩).isLt
          omega
    -- Check that gapFn of `posRev` equals `(listRot baseComp r).reverse`!
    have hgapRev_eq :
        List.ofFn (fun k : Fin n_in =>
          (if h : k.val + 1 < n_in then (posRev ⟨k.val + 1, h⟩).val else 15) - (posRev k).val - 1) =
        (listRot baseComp r).reverse := by
      rw [← hgapRot_eq rf]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi : i < n_in := by simp at hi1; exact hi1
      simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
      have hmirror : n_in - 1 - i < n_in := by omega
      dsimp [posRev]
      by_cases hi0 : i = 0
      · subst hi0
        have hnot_last : ¬ (n_in - 1 + 1 < n_in) := by omega
        have hn1 : 1 < n_in := by omega
        simp [hn1, hnot_last]
      · have hlt_m : n_in - 1 - i + 1 < n_in := by omega
        have heq_m1 : (⟨n_in - 1 - i + 1, hlt_m⟩ : Fin n_in) = ⟨n_in - i, by omega⟩ := Fin.ext (by dsimp; omega)
        by_cases hi_last : i + 1 < n_in
        · have heq_m0 : (⟨n_in - (i + 1), by omega⟩ : Fin n_in) = ⟨n_in - 1 - i, hmirror⟩ := Fin.ext (by dsimp; omega)
          simp only [hi0, hi_last, hlt_m, ↓reduceDIte]
          rw [heq_m1, heq_m0]
          have hlt_p := hposRot_strict rf (show (⟨n_in - 1 - i, hmirror⟩ : Fin n_in) < ⟨n_in - i, by omega⟩ by
            show n_in - 1 - i < n_in - i; omega)
          have h15 := (posRot rf ⟨n_in - i, by omega⟩).isLt
          omega
        · have hi_eq : n_in - 1 - i = 0 := by omega
          have heq_0 : (⟨n_in - 1 - i, hmirror⟩ : Fin n_in) = ⟨0, hn_pos⟩ := Fin.ext hi_eq
          simp only [hi0, hi_last, hlt_m, ↓reduceDIte]
          rw [heq_m1, heq_0, hposRot_0]
          have h15 := (posRot rf ⟨n_in - i, by omega⟩).isLt
          omega
    rw [← hgapRev_eq]
    exact ⟨buildConfigFromStart pRev hpRev_strict αRev hαRev_mono hαRev_mem hαRev_cos
      n_in n_out hsum15 hn_pos posRev hposRev_strict hposRev_0 hposRev_iff lo hi
      (fun k => ⟨hpnz _, hbox _ ((hposRev_iff (posRev k)).mpr ⟨k, rfl⟩) k.val k.isLt⟩)
      false (fun h => by simp at h)⟩

/-! ### Special symmetry upgrades: `(2,2,2,2,2)` `D_5` symmetry and `(7,8)` rooted symmetry -/

private lemma upgrade_22222_sym
    (cfg : ConfigInBox [2, 2, 2, 2, 2] 5 10 false
      [12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332]) :
    Nonempty (ConfigInBox [2, 2, 2, 2, 2] 5 10 true
      [12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332]) := by
  -- Inner nodes of [2,2,2,2,2] are at Fin 15 indices 3*k (k = 0..4)!
  let inPos : Fin 5 → Fin 15 := fun k => ⟨3 * k.val, by omega⟩
  have hnode_in : ∀ k : Fin 5, listGetNode (buildNodes [2, 2, 2, 2, 2]) (inPos k).val = (false, k.val) := by
    intro k; fin_cases k <;> rfl
  have hnode_out : ∀ (u : Fin 15), u.val % 3 ≠ 0 →
      ∃ oi < 10, listGetNode (buildNodes [2, 2, 2, 2, 2]) u.val = (true, oi) := by
    decide
  -- Step 1: Pick kmax : Fin 5 maximizing ‖cfg.p (inPos k)‖!
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin 5 => ‖cfg.p (inPos k)‖)
    ⟨0, Finset.mem_univ 0⟩
  -- Shift cyclically by 3 * kmax.val!
  set s := 3 * kmax.val
  have hs_lt : s < 15 := by have := kmax.isLt; omega
  let p1 : Fin 15 → ℝ² := fun u => cfg.p ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩
  let α1 : Fin 15 → ℝ := fun u =>
    cfg.α ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩ - cfg.α ⟨s, by omega⟩ +
    if u.val + s < 15 then 0 else 2 * Real.pi
  -- Check that if ‖p1 (inPos 1)‖ ≤ ‖p1 (inPos 4)‖ we keep (p1, α1); else reflect u ↦ (15 - u) % 15!
  have hp1_strict : IsStrictPacking15 p1 := by
    refine ⟨fun u => cfg.hp.1 _, fun u v huv => cfg.hp.2 _ _ ?_⟩
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have hu := u.isLt; have hv' := v.isLt
    exact huv (Fin.ext (by omega))
  have hα1_mono : Monotone α1 := fun u v huv => by
    dsimp [α1]; have hu := u.isLt; have hv := v.isLt; have huv_v : u.val ≤ v.val := huv
    by_cases h1 : v.val + s < 15
    · have h0 : u.val + s < 15 := by omega
      simp only [h0, h1, ↓reduceIte]
      have hle : (⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤
          ⟨(v.val + s) % 15, Nat.mod_lt _ (by omega)⟩ := by
        show (u.val + s) % 15 ≤ (v.val + s) % 15; rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]; omega
      linarith [cfg.hα_mono hle]
    · by_cases h0 : u.val + s < 15
      · simp only [h0, h1, ↓reduceIte]
        linarith [(cfg.hα_mem ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩).2,
                  (cfg.hα_mem ⟨(v.val + s) % 15, Nat.mod_lt _ (by omega)⟩).1]
      · simp only [h0, h1, ↓reduceIte]
        have hle : (⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤
            ⟨(v.val + s) % 15, Nat.mod_lt _ (by omega)⟩ := by
          show (u.val + s) % 15 ≤ (v.val + s) % 15; omega
        linarith [cfg.hα_mono hle]
  have hα1_mem : ∀ u : Fin 15, 0 ≤ α1 u ∧ α1 u ≤ 2 * Real.pi := fun u => by
    dsimp [α1]; have hu := u.isLt
    by_cases h1 : u.val + s < 15
    · simp only [h1, ↓reduceIte]
      have hge : (⟨s, by omega⟩ : Fin 15) ≤ ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩ := by
        show s ≤ (u.val + s) % 15; rw [Nat.mod_eq_of_lt h1]; omega
      exact ⟨by linarith [cfg.hα_mono hge],
             by linarith [(cfg.hα_mem ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩).2,
                          (cfg.hα_mem ⟨s, by omega⟩).1]⟩
    · simp only [h1, ↓reduceIte]
      have hle : (⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤ ⟨s, by omega⟩ := by
        show (u.val + s) % 15 ≤ s; omega
      exact ⟨by linarith [(cfg.hα_mem ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩).1,
                          (cfg.hα_mem ⟨s, by omega⟩).2],
             by linarith [cfg.hα_mono hle]⟩
  have hα1_0 : α1 0 = 0 := by
    dsimp [α1]
    simp [hs_lt, Nat.mod_eq_of_lt hs_lt]
  have hα1_cos : ∀ u v : Fin 15, p1 u ≠ 0 → p1 v ≠ 0 →
      Real.cos (α1 v - α1 u) = Real.cos (ang (p1 v) - ang (p1 u)) := fun u v hu hv => by
    dsimp [α1, p1] at hu hv ⊢
    rw [← cfg.hα_cos _ _ hu hv]
    set v' : Fin 15 := ⟨(v.val + s) % 15, Nat.mod_lt _ (by omega)⟩
    set u' : Fin 15 := ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩
    set s' : Fin 15 := ⟨s, hs_lt⟩
    split_ifs
    · congr 1; ring
    · have : cfg.α v' - cfg.α s' + 0 - (cfg.α u' - cfg.α s' + 2 * Real.pi) =
          (cfg.α v' - cfg.α u') - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
    · have : cfg.α v' - cfg.α s' + 2 * Real.pi - (cfg.α u' - cfg.α s' + 0) =
          (cfg.α v' - cfg.α u') + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    · congr 1; ring
  have hp1_inPos : ∀ k : Fin 5, p1 (inPos k) = cfg.p (inPos ⟨(k.val + kmax.val) % 5, Nat.mod_lt _ (by omega)⟩) := fun k => by
    dsimp [p1, inPos]; congr 1; apply Fin.ext; dsimp; omega
  have hp1_iff : ∀ u : Fin 15, ‖p1 u‖ < D15 ↔ ∃ k : Fin 5, inPos k = u := by
    intro u; constructor
    · intro hlt
      by_cases hmod : u.val % 3 = 0
      · exact ⟨⟨u.val / 3, by omega⟩, Fin.ext (by dsimp [inPos]; omega)⟩
      · exfalso
        have hmod2 : ((u.val + s) % 15) % 3 ≠ 0 := by omega
        obtain ⟨oi, _, hno⟩ := hnode_out ⟨(u.val + s) % 15, Nat.mod_lt _ (by omega)⟩ hmod2
        linarith [(cfg.h_outer _ oi hno).2]
    · rintro ⟨k, rfl⟩
      rw [hp1_inPos k]
      exact (cfg.h_inner _ _ (hnode_in ⟨(k.val + kmax.val) % 5, Nat.mod_lt _ (by omega)⟩)).2.2.1
  have hp1_bounds : ∀ k : Fin 5,
      0 < ‖p1 (inPos k)‖ ∧
      (listGetNat [12288, 12288, 12288, 12288, 12288] k.val : ℝ) / QR ≤ ‖p1 (inPos k)‖ ∧
      ‖p1 (inPos k)‖ ≤ (listGetNat [156332, 156332, 156332, 156332, 156332] k.val : ℝ) / QR := fun k => by
    rw [hp1_inPos k]
    set k' : Fin 5 := ⟨(k.val + kmax.val) % 5, Nat.mod_lt _ (by omega)⟩
    have h0 := cfg.h_inner (inPos k') k'.val (hnode_in k')
    have hlo : listGetNat [12288, 12288, 12288, 12288, 12288] k.val =
        listGetNat [12288, 12288, 12288, 12288, 12288] k'.val := by
      rw [listGetNat_const5 12288 k.val k.isLt, listGetNat_const5 12288 k'.val k'.isLt]
    have hhi : listGetNat [156332, 156332, 156332, 156332, 156332] k.val =
        listGetNat [156332, 156332, 156332, 156332, 156332] k'.val := by
      rw [listGetNat_const5 156332 k.val k.isLt, listGetNat_const5 156332 k'.val k'.isLt]
    rw [hlo, hhi]
    exact ⟨h0.2.1, h0.2.2.2.1, h0.2.2.2.2⟩
  have hp1_max : ∀ k : Fin 5, ‖p1 (inPos k)‖ ≤ ‖p1 (inPos 0)‖ := fun k => by
    rw [hp1_inPos k, hp1_inPos 0]
    have h0 : (⟨((0 : Fin 5).val + kmax.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = kmax :=
      Fin.ext (by simp [Nat.mod_eq_of_lt kmax.isLt])
    rw [h0]
    exact hkmax _ (Finset.mem_univ _)
  have hcomp_eq : (List.ofFn (fun k : Fin 5 =>
      (if h : k.val + 1 < 5 then (inPos ⟨k.val + 1, h⟩).val else 15) - (inPos k).val - 1)) = [2, 2, 2, 2, 2] := by
    decide
  by_cases h14 : ‖p1 (inPos 1)‖ ≤ ‖p1 (inPos 4)‖
  · have hcfg := buildConfigFromStart p1 hp1_strict α1 hα1_mono hα1_mem hα1_cos
      5 10 rfl (by omega) inPos (fun a b h => by show 3 * a.val < 3 * b.val; have : a.val < b.val := h; omega)
      rfl hp1_iff [12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332]
      hp1_bounds true (fun _ => ⟨hcomp_eq, hp1_max, fun _ _ => h14⟩)
    dsimp only at hcfg
    rw [hcomp_eq] at hcfg
    exact ⟨hcfg⟩
  · -- Reflect p1 via u ↦ (15 - u) % 15: keeps inPos 0, swaps inPos 1 ↔ inPos 4!
    push Not at h14
    let p2 : Fin 15 → ℝ² := fun u => p1 ⟨(15 - u.val) % 15, Nat.mod_lt _ (by omega)⟩
    let α2 : Fin 15 → ℝ := fun u =>
      if h : u.val = 0 then 0 else 2 * Real.pi - α1 ⟨15 - u.val, by omega⟩
    have hp2_strict : IsStrictPacking15 p2 := by
      refine ⟨fun u => hp1_strict.1 _, fun u v huv => hp1_strict.2 _ _ ?_⟩
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have hu := u.isLt; have hv' := v.isLt
      exact huv (Fin.ext (by omega))
    have hα2_mono : Monotone α2 := fun u v huv => by
      dsimp [α2]; have hu := u.isLt; have hv := v.isLt; have huv_v : u.val ≤ v.val := huv
      split_ifs with h1 h2 h2
      · exact le_rfl
      · linarith [(hα1_mem ⟨15 - v.val, by omega⟩).2]
      · omega
      · exact by linarith [hα1_mono (show (⟨15 - v.val, by omega⟩ : Fin 15) ≤ ⟨15 - u.val, by omega⟩ by
          show 15 - v.val ≤ 15 - u.val; omega)]
    have hα2_mem : ∀ u : Fin 15, 0 ≤ α2 u ∧ α2 u ≤ 2 * Real.pi := fun u => by
      dsimp [α2]; split_ifs
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · have hm := hα1_mem ⟨15 - u.val, by omega⟩; exact ⟨by linarith, by linarith⟩
    have hα2_cos : ∀ u v : Fin 15, p2 u ≠ 0 → p2 v ≠ 0 →
        Real.cos (α2 v - α2 u) = Real.cos (ang (p2 v) - ang (p2 u)) := fun u v hu hv => by
      have hu' := u.isLt; have hv' := v.isLt
      have h0u : ∀ x : Fin 15, x.val = 0 → (⟨(15 - x.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = 0 :=
        fun x hx => Fin.ext (by simp [hx])
      have hnu : ∀ (x : Fin 15) (_hx : x.val ≠ 0), (⟨(15 - x.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = ⟨15 - x.val, by have := x.isLt; omega⟩ :=
        fun x hx => Fin.ext (Nat.mod_eq_of_lt (by have := x.isLt; omega))
      dsimp [α2, p2] at hu hv ⊢
      split_ifs with hv0 hu0 hu0
      · rw [h0u v hv0, h0u u hu0]; simp
      · rw [h0u v hv0] at hv ⊢; rw [hnu u hu0] at hu ⊢
        have h1 : 0 - (2 * Real.pi - α1 ⟨15 - u.val, by omega⟩) =
            (α1 ⟨15 - u.val, by omega⟩ - α1 0) - 2 * Real.pi := by rw [hα1_0]; ring
        rw [h1, Real.cos_sub_two_pi, hα1_cos 0 ⟨15 - u.val, by omega⟩ hv hu, ← Real.cos_neg]
        congr 1; ring
      · rw [hnu v hv0] at hv ⊢; rw [h0u u hu0] at hu ⊢
        have h1 : 2 * Real.pi - α1 ⟨15 - v.val, by omega⟩ - 0 =
            2 * Real.pi - (α1 ⟨15 - v.val, by omega⟩ - α1 0) := by rw [hα1_0]; ring
        rw [h1, Real.cos_two_pi_sub, hα1_cos 0 ⟨15 - v.val, by omega⟩ hu hv]
      · rw [hnu v hv0] at hv ⊢; rw [hnu u hu0] at hu ⊢
        have h1 : 2 * Real.pi - α1 ⟨15 - v.val, by omega⟩ - (2 * Real.pi - α1 ⟨15 - u.val, by omega⟩) =
            -(α1 ⟨15 - v.val, by omega⟩ - α1 ⟨15 - u.val, by omega⟩) := by ring
        rw [h1, Real.cos_neg, hα1_cos ⟨15 - u.val, by omega⟩ ⟨15 - v.val, by omega⟩ hu hv]
    have hp2_inPos : ∀ k : Fin 5, p2 (inPos k) = p1 (inPos ⟨(5 - k.val) % 5, Nat.mod_lt _ (by omega)⟩) := fun k => by
      dsimp [p2, inPos]; congr 1; apply Fin.ext; dsimp; fin_cases k <;> omega
    have hp2_iff : ∀ u : Fin 15, ‖p2 u‖ < D15 ↔ ∃ k : Fin 5, inPos k = u := by
      intro u; dsimp [p2]; rw [hp1_iff]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨⟨(5 - k.val) % 5, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        have h1 := congrArg Fin.val hk; dsimp [inPos] at h1 ⊢; have := u.isLt; fin_cases k <;> omega
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(5 - k.val) % 5, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        dsimp [inPos]; fin_cases k <;> omega
    have hp2_bounds : ∀ k : Fin 5,
        0 < ‖p2 (inPos k)‖ ∧
        (listGetNat [12288, 12288, 12288, 12288, 12288] k.val : ℝ) / QR ≤ ‖p2 (inPos k)‖ ∧
        ‖p2 (inPos k)‖ ≤ (listGetNat [156332, 156332, 156332, 156332, 156332] k.val : ℝ) / QR := fun k => by
      rw [hp2_inPos k]
      set k' : Fin 5 := ⟨(5 - k.val) % 5, Nat.mod_lt _ (by omega)⟩
      have h0 := hp1_bounds k'
      have hlo : listGetNat [12288, 12288, 12288, 12288, 12288] k.val =
          listGetNat [12288, 12288, 12288, 12288, 12288] k'.val := by
        rw [listGetNat_const5 12288 k.val k.isLt, listGetNat_const5 12288 k'.val k'.isLt]
      have hhi : listGetNat [156332, 156332, 156332, 156332, 156332] k.val =
          listGetNat [156332, 156332, 156332, 156332, 156332] k'.val := by
        rw [listGetNat_const5 156332 k.val k.isLt, listGetNat_const5 156332 k'.val k'.isLt]
      rw [hlo, hhi]; exact h0
    have hp2_max : ∀ k : Fin 5, ‖p2 (inPos k)‖ ≤ ‖p2 (inPos 0)‖ := fun k => by
      rw [hp2_inPos k, hp2_inPos 0]; exact hp1_max _
    have hp2_14 : ‖p2 (inPos 1)‖ ≤ ‖p2 (inPos 4)‖ := by
      rw [hp2_inPos 1, hp2_inPos 4]
      exact h14.le
    have hcfg := buildConfigFromStart p2 hp2_strict α2 hα2_mono hα2_mem hα2_cos
      5 10 rfl (by omega) inPos (fun a b h => by show 3 * a.val < 3 * b.val; have : a.val < b.val := h; omega)
      rfl hp2_iff [12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332]
      hp2_bounds true (fun _ => ⟨hcomp_eq, hp2_max, fun _ _ => hp2_14⟩)
    dsimp only at hcfg
    rw [hcomp_eq] at hcfg
    exact ⟨hcfg⟩

private lemma exists_rooted_7_8_config
    {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p)
    (hcardI : (Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)).card = 7)
    (i0 : Fin 15) (hi0_in : ‖p i0‖ < D15)
    (hi0_lo : (1 : ℝ) / 4 < ‖p i0‖) (hi0_hi : ‖p i0‖ ≤ 1)
    (hrest : ∀ j : Fin 15, ‖p j‖ < D15 → j ≠ i0 → 1 < ‖p j‖) :
    ∃ (c : List Nat), c.length = 7 ∧ listSum c = 8 ∧
      Nonempty (ConfigInBox (canonRootedRev c) 7 8 false
        [16384, 65536, 65536, 65536, 65536, 65536, 65536]
        [65536, 156332, 156332, 156332, 156332, 156332, 156332]) := by
  have hpnz : ∀ i : Fin 15, 0 < ‖p i‖ := fun i => by
    by_cases hD : ‖p i‖ < D15
    · by_cases heq : i = i0
      · subst heq; linarith
      · linarith [hrest i hD heq]
    · push Not at hD; exact lt_of_lt_of_le D15_pos hD
  obtain ⟨f, _, hf_mono⟩ := sort_finset_by_ang p Finset.univ
  have hf_card : (Finset.univ : Finset (Fin 15)).card = 15 := by simp
  let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective (fun u => f ⟨u.val, by omega⟩) (by
    rw [← Finite.injective_iff_bijective]
    intro a b hab; exact Fin.ext (by have := congrArg Fin.val (f.injective hab); simpa using this))
  have he_mono : Monotone (fun u : Fin 15 => ang (p (e15 u))) := fun a b hab => hf_mono hab
  -- Shift cyclically so e15.symm i0 sits at index 0!
  set u0 : Fin 15 := e15.symm i0
  let p1 : Fin 15 → ℝ² := fun u => p (e15 ⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩)
  let α1 : Fin 15 → ℝ := fun u =>
    ang (p1 u) - ang (p1 0) + if u.val + u0.val < 15 then 0 else 2 * Real.pi
  have hp1_0 : p1 0 = p i0 := by
    dsimp [p1]; have hu0 := u0.isLt
    have heq : (⟨(0 + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = u0 := Fin.ext (by simp [Nat.mod_eq_of_lt hu0])
    rw [heq]; simp [u0]
  have hp1_strict : IsStrictPacking15 p1 := by
    refine ⟨fun u => hp.1 _, fun u v huv => hp.2 _ _ ?_⟩
    intro heq; have hs := e15.injective heq; have hv := congrArg Fin.val hs; dsimp at hv
    have hu := u.isLt; have hv' := v.isLt; have hu0 := u0.isLt
    exact huv (Fin.ext (by omega))
  have hα1_mono : Monotone α1 := fun u v huv => by
    dsimp [α1, p1]; have hu := u.isLt; have hv := v.isLt; have hu0 := u0.isLt; have huv_v : u.val ≤ v.val := huv
    by_cases h1 : v.val + u0.val < 15
    · have h0 : u.val + u0.val < 15 := by omega
      simp only [h0, h1, ↓reduceIte]
      have hle : (⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤
          ⟨(v.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ := by
        show (u.val + u0.val) % 15 ≤ (v.val + u0.val) % 15; rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]; omega
      linarith [he_mono hle]
    · by_cases h0 : u.val + u0.val < 15
      · simp only [h0, h1, ↓reduceIte]
        linarith [(ang_mem (p (e15 ⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩))).2,
                  (ang_mem (p (e15 ⟨(v.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩))).1]
      · simp only [h0, h1, ↓reduceIte]
        have hle : (⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤
            ⟨(v.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ := by
          show (u.val + u0.val) % 15 ≤ (v.val + u0.val) % 15; omega
        linarith [he_mono hle]
  have hα1_mem : ∀ u : Fin 15, 0 ≤ α1 u ∧ α1 u ≤ 2 * Real.pi := fun u => by
    dsimp [α1, p1]; have hu := u.isLt; have hu0 := u0.isLt
    have h0_eq : (⟨(0 + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = u0 := Fin.ext (by simp [Nat.mod_eq_of_lt hu0])
    rw [h0_eq]
    by_cases h1 : u.val + u0.val < 15
    · simp only [h1, ↓reduceIte]
      have hge : u0 ≤ ⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ := by
        show u0.val ≤ (u.val + u0.val) % 15; rw [Nat.mod_eq_of_lt h1]; omega
      exact ⟨by linarith [he_mono hge],
             by linarith [(ang_mem (p (e15 ⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩))).2,
                          (ang_mem (p (e15 u0))).1]⟩
    · simp only [h1, ↓reduceIte]
      have hle : (⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) ≤ u0 := by
        show (u.val + u0.val) % 15 ≤ u0.val; omega
      exact ⟨by linarith [(ang_mem (p (e15 ⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩))).1,
                          (ang_mem (p (e15 u0))).2],
             by linarith [he_mono hle]⟩
  have hα1_0 : α1 0 = 0 := by dsimp [α1]; simp [u0.isLt]
  have hα1_cos : ∀ u v : Fin 15, p1 u ≠ 0 → p1 v ≠ 0 →
      Real.cos (α1 v - α1 u) = Real.cos (ang (p1 v) - ang (p1 u)) := fun u v _ _ => by
    dsimp [α1]; split_ifs
    · congr 1; ring
    · have : ang (p1 v) - ang (p1 0) + 0 - (ang (p1 u) - ang (p1 0) + 2 * Real.pi) =
          (ang (p1 v) - ang (p1 u)) - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
    · have : ang (p1 v) - ang (p1 0) + 2 * Real.pi - (ang (p1 u) - ang (p1 0) + 0) =
          (ang (p1 v) - ang (p1 u)) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    · congr 1; ring
  set I1 : Finset (Fin 15) := Finset.univ.filter (fun u => ‖p1 u‖ < D15)
  have hI1_card : I1.card = 7 := by
    rw [← hcardI]
    refine Finset.card_bij (fun u _ => e15 ⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u1 _ u2 _ h
      have hs := congrArg Fin.val (e15.injective h); dsimp at hs; have h1 := u1.isLt; have h2 := u2.isLt; have hu0 := u0.isLt
      exact Fin.ext (by omega)
    · intro i hi
      let w := e15.symm i
      let u : Fin 15 := ⟨(w.val + 15 - u0.val) % 15, Nat.mod_lt _ (by omega)⟩
      have hu_eq : (⟨(u.val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = w := Fin.ext (by
        dsimp [u]; have hw := w.isLt; have hu0 := u0.isLt; omega)
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩, ?_⟩
      · dsimp [p1]; rw [hu_eq]; simpa [w] using (Finset.mem_filter.mp hi).2
      · rw [hu_eq]; exact e15.apply_symm_apply i
  let posIso := I1.orderIsoOfFin hI1_card
  let pos1 : Fin 7 → Fin 15 := fun k => (posIso k).val
  have hpos1_strict : StrictMono pos1 := fun a b h => posIso.strictMono h
  have hpos1_iff : ∀ u : Fin 15, ‖p1 u‖ < D15 ↔ ∃ k : Fin 7, pos1 k = u := by
    intro u; constructor
    · intro hu; obtain ⟨k, hk⟩ := posIso.surjective ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩; exact (Finset.mem_filter.mp (posIso k).property).2
  have hpos1_0 : pos1 0 = 0 := by
    have h0_mem : (0 : Fin 15) ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hp1_0]; exact hi0_in⟩
    obtain ⟨k, hk⟩ := posIso.surjective ⟨0, h0_mem⟩
    have hkeq : pos1 k = 0 := congrArg Subtype.val hk
    have hle : pos1 0 ≤ pos1 k := hpos1_strict.monotone (Nat.zero_le _)
    rw [hkeq] at hle; exact le_antisymm hle (Nat.zero_le _)
  let gapFn : Fin 7 → Nat := fun k =>
    (if h : k.val + 1 < 7 then (pos1 ⟨k.val + 1, h⟩).val else 15) - (pos1 k).val - 1
  set c := List.ofFn gapFn
  have hc_len : c.length = 7 := List.length_ofFn
  have hc_sum : listSum c = 8 := by
    -- Same telescoping check on pos1:
    have hpre : ∀ (m : Nat) (hm : m < 7), m + listSum (c.take m) = (pos1 ⟨m, hm⟩).val := by
      intro m; induction m with
      | zero => intro _; simp [hpos1_0, listSum]
      | succ m' ih =>
        intro hm
        rw [List.take_succ_eq_append_getElem (by simp [c]; omega), listSum_append]
        simp only [listSum, Nat.add_zero]
        have hget : c[m']'(by simp [c]; omega) = (pos1 ⟨m' + 1, hm⟩).val - (pos1 ⟨m', by omega⟩).val - 1 := by
          simp only [c, List.getElem_ofFn, gapFn, hm, ↓reduceDIte]
        have hlt := hpos1_strict (show (⟨m', by omega⟩ : Fin 7) < ⟨m' + 1, hm⟩ from Nat.lt_succ_self m')
        have ihm := ih (by omega); omega
    have htake : c = c.take 6 ++ [c[6]'(by simp [c])] := by
      have h1 := List.take_succ_eq_append_getElem (l := c) (i := 6) (by simp [c])
      have h2 : c.take (6 + 1) = c := List.take_of_length_le (by simp [c])
      rw [h2] at h1
      exact h1
    rw [htake, listSum_append]; simp only [listSum, Nat.add_zero]
    have h6 := hpre 6 (by omega)
    have hget6 : c[6]'(by simp [c]) = 15 - (pos1 ⟨6, by omega⟩).val - 1 := by simp [c, gapFn]
    have h15 := (pos1 ⟨6, by omega⟩).isLt
    omega
  have hp1_bounds : ∀ k : Fin 7,
      0 < ‖p1 (pos1 k)‖ ∧
      (listGetNat [16384, 65536, 65536, 65536, 65536, 65536, 65536] k.val : ℝ) / QR ≤ ‖p1 (pos1 k)‖ ∧
      ‖p1 (pos1 k)‖ ≤ (listGetNat [65536, 156332, 156332, 156332, 156332, 156332, 156332] k.val : ℝ) / QR := by
    intro k
    have h14 : (16384 : ℝ) / QR = 1 / 4 := by unfold QR; norm_num
    have h1 : (65536 : ℝ) / QR = 1 := by unfold QR; norm_num
    have hD : (156332 : ℝ) / QR = (156332 : ℝ) / 65536 := by unfold QR; norm_num
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      rw [hk_eq, hpos1_0, hp1_0]
      simp only [listGetNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hne0 : pos1 k ≠ 0 := by
        intro h; have := hpos1_strict.injective (h.trans hpos1_0.symm); exact hk0 (congrArg Fin.val this)
      have hne_i0 : e15 ⟨((pos1 k).val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ ≠ i0 := by
        intro h
        have hw : (⟨((pos1 k).val + u0.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = u0 := by
          apply e15.injective; simpa [u0] using h
        have hv := congrArg Fin.val hw; dsimp at hv; have hp := (pos1 k).isLt; have hu0 := u0.isLt
        exact hne0 (Fin.ext (by omega))
      have hin_k : ‖p1 (pos1 k)‖ < D15 := (hpos1_iff (pos1 k)).mpr ⟨k, rfl⟩
      have hgt1 : 1 < ‖p1 (pos1 k)‖ := hrest _ hin_k hne_i0
      have hlo_eq : listGetNat [16384, 65536, 65536, 65536, 65536, 65536, 65536] k.val = 65536 :=
        listGetNat_tail7 16384 65536 k.val k.isLt hk0
      have hhi_eq : listGetNat [65536, 156332, 156332, 156332, 156332, 156332, 156332] k.val = 156332 :=
        listGetNat_tail7 65536 156332 k.val k.isLt hk0
      rw [hlo_eq, hhi_eq]
      exact ⟨by linarith, by linarith, by linarith [D15_lt_grid]⟩
  refine ⟨c, hc_len, hc_sum, ?_⟩
  rcases canonRootedRev_cases c with hself | hrev
  · rw [hself]
    exact ⟨buildConfigFromStart p1 hp1_strict α1 hα1_mono hα1_mem hα1_cos 7 8 rfl (by omega)
      pos1 hpos1_strict hpos1_0 hpos1_iff
      [16384, 65536, 65536, 65536, 65536, 65536, 65536]
      [65536, 156332, 156332, 156332, 156332, 156332, 156332]
      hp1_bounds false (fun h => by simp at h)⟩
  · rw [hrev]
    -- Reflect p1 via u ↦ (15 - u) % 15: keeps pos1 0 = 0 (which is i0!), reverses c!
    let p2 : Fin 15 → ℝ² := fun u => p1 ⟨(15 - u.val) % 15, Nat.mod_lt _ (by omega)⟩
    let α2 : Fin 15 → ℝ := fun u =>
      if h : u.val = 0 then 0 else 2 * Real.pi - α1 ⟨15 - u.val, by omega⟩
    let pos2 : Fin 7 → Fin 15 := fun k =>
      if h : k.val = 0 then 0
      else ⟨15 - (pos1 ⟨7 - k.val, by omega⟩).val, by
        have hgt : 0 < (pos1 ⟨7 - k.val, by omega⟩).val := by
          have := hpos1_strict (show (0 : Fin 7) < ⟨7 - k.val, by omega⟩ by show 0 < 7 - k.val; omega)
          rw [hpos1_0] at this; exact this
        omega⟩
    have hp2_strict : IsStrictPacking15 p2 := by
      refine ⟨fun u => hp1_strict.1 _, fun u v huv => hp1_strict.2 _ _ ?_⟩
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have hu := u.isLt; have hv' := v.isLt
      exact huv (Fin.ext (by omega))
    have hα2_mono : Monotone α2 := fun u v huv => by
      dsimp [α2]; have hu := u.isLt; have hv := v.isLt; have huv_v : u.val ≤ v.val := huv
      split_ifs with h1 h2 h2
      · exact le_rfl
      · linarith [(hα1_mem ⟨15 - v.val, by omega⟩).2]
      · omega
      · exact by linarith [hα1_mono (show (⟨15 - v.val, by omega⟩ : Fin 15) ≤ ⟨15 - u.val, by omega⟩ by
          show 15 - v.val ≤ 15 - u.val; omega)]
    have hα2_mem : ∀ u : Fin 15, 0 ≤ α2 u ∧ α2 u ≤ 2 * Real.pi := fun u => by
      dsimp [α2]; split_ifs
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · have hm := hα1_mem ⟨15 - u.val, by omega⟩; exact ⟨by linarith, by linarith⟩
    have hα2_cos : ∀ u v : Fin 15, p2 u ≠ 0 → p2 v ≠ 0 →
        Real.cos (α2 v - α2 u) = Real.cos (ang (p2 v) - ang (p2 u)) := fun u v hu hv => by
      have hu' := u.isLt; have hv' := v.isLt
      have h0u : ∀ x : Fin 15, x.val = 0 → (⟨(15 - x.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = 0 :=
        fun x hx => Fin.ext (by simp [hx])
      have hnu : ∀ (x : Fin 15) (_hx : x.val ≠ 0), (⟨(15 - x.val) % 15, Nat.mod_lt _ (by omega)⟩ : Fin 15) = ⟨15 - x.val, by have := x.isLt; omega⟩ :=
        fun x hx => Fin.ext (Nat.mod_eq_of_lt (by have := x.isLt; omega))
      dsimp [α2, p2] at hu hv ⊢
      split_ifs with hv0 hu0 hu0
      · rw [h0u v hv0, h0u u hu0]; simp
      · rw [h0u v hv0] at hv ⊢; rw [hnu u hu0] at hu ⊢
        have h1 : 0 - (2 * Real.pi - α1 ⟨15 - u.val, by omega⟩) =
            (α1 ⟨15 - u.val, by omega⟩ - α1 0) - 2 * Real.pi := by rw [hα1_0]; ring
        rw [h1, Real.cos_sub_two_pi, hα1_cos 0 ⟨15 - u.val, by omega⟩ hv hu, ← Real.cos_neg]
        congr 1; ring
      · rw [hnu v hv0] at hv ⊢; rw [h0u u hu0] at hu ⊢
        have h1 : 2 * Real.pi - α1 ⟨15 - v.val, by omega⟩ - 0 =
            2 * Real.pi - (α1 ⟨15 - v.val, by omega⟩ - α1 0) := by rw [hα1_0]; ring
        rw [h1, Real.cos_two_pi_sub, hα1_cos 0 ⟨15 - v.val, by omega⟩ hu hv]
      · rw [hnu v hv0] at hv ⊢; rw [hnu u hu0] at hu ⊢
        have h1 : 2 * Real.pi - α1 ⟨15 - v.val, by omega⟩ - (2 * Real.pi - α1 ⟨15 - u.val, by omega⟩) =
            -(α1 ⟨15 - v.val, by omega⟩ - α1 ⟨15 - u.val, by omega⟩) := by ring
        rw [h1, Real.cos_neg, hα1_cos ⟨15 - u.val, by omega⟩ ⟨15 - v.val, by omega⟩ hu hv]
    have hpos2_strict : StrictMono pos2 := fun k1 k2 hlt => by
      dsimp [pos2]; have hk1 := k1.isLt; have hk2 := k2.isLt; have hltv : k1.val < k2.val := hlt
      split_ifs with h1 h2 h2
      · omega
      · show 0 < 15 - (pos1 ⟨7 - k2.val, by omega⟩).val
        have := (pos1 ⟨7 - k2.val, by omega⟩).isLt; omega
      · omega
      · show 15 - (pos1 ⟨7 - k1.val, by omega⟩).val < 15 - (pos1 ⟨7 - k2.val, by omega⟩).val
        have hst := hpos1_strict (show (⟨7 - k2.val, by omega⟩ : Fin 7) < ⟨7 - k1.val, by omega⟩ by
          show 7 - k2.val < 7 - k1.val; omega)
        have h15 := (pos1 ⟨7 - k1.val, by omega⟩).isLt; omega
    have hpos2_0 : pos2 0 = 0 := by simp [pos2]
    have hpos2_iff : ∀ u : Fin 15, ‖p2 u‖ < D15 ↔ ∃ k : Fin 7, pos2 k = u := by
      intro u; dsimp [p2]; rw [hpos1_iff]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hj0 : j.val = 0
        · refine ⟨0, Fin.ext ?_⟩
          have hj_eq : j = 0 := Fin.ext hj0
          rw [hj_eq, hpos1_0] at hj
          have hu0 : u.val = 0 := by have h1 := congrArg Fin.val hj; dsimp at h1; have := u.isLt; omega
          simp [pos2, hu0]
        · refine ⟨⟨7 - j.val, by omega⟩, Fin.ext ?_⟩
          have hne : 7 - j.val ≠ 0 := by have := j.isLt; omega
          simp only [pos2, hne, ↓reduceDIte]
          have hidx : (⟨7 - (7 - j.val), by omega⟩ : Fin 7) = j := Fin.ext (by dsimp; have := j.isLt; omega)
          rw [hidx]
          have hjv := congrArg Fin.val hj; dsimp at hjv
          have hu_ne : u.val ≠ 0 := by
            intro hu0; rw [hu0] at hjv
            have hgt : 0 < (pos1 j).val := by
              have := hpos1_strict (show (0 : Fin 7) < j by show 0 < j.val; omega)
              rw [hpos1_0] at this; exact this
            omega
          have hu := u.isLt; omega
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k.val = 0
        · refine ⟨0, Fin.ext ?_⟩
          simp only [pos2, hk0, ↓reduceDIte, hpos1_0]; rfl
        · refine ⟨⟨7 - k.val, by omega⟩, Fin.ext ?_⟩
          simp only [pos2, hk0, ↓reduceDIte]
          have hgt : 0 < (pos1 ⟨7 - k.val, by omega⟩).val := by
            have := hpos1_strict (show (0 : Fin 7) < ⟨7 - k.val, by omega⟩ by show 0 < 7 - k.val; omega)
            rw [hpos1_0] at this; exact this
          have h15 := (pos1 ⟨7 - k.val, by omega⟩).isLt; omega
    have hgap2_eq : List.ofFn (fun k : Fin 7 =>
        (if h : k.val + 1 < 7 then (pos2 ⟨k.val + 1, h⟩).val else 15) - (pos2 k).val - 1) = c.reverse := by
      apply List.ext_getElem (by simp [c])
      intro i hi1 hi2
      have hi : i < 7 := by simp at hi1; exact hi1
      simp only [c, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, gapFn]
      dsimp [pos2]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hlt_m : 6 - i + 1 < 7 := by omega
        have heq_m1 : (⟨6 - i + 1, hlt_m⟩ : Fin 7) = ⟨7 - i, by omega⟩ := Fin.ext (by dsimp; omega)
        by_cases hi_last : i + 1 < 7
        · have heq_m0 : (⟨7 - (i + 1), by omega⟩ : Fin 7) = ⟨6 - i, by omega⟩ := Fin.ext (by dsimp; omega)
          have h71_lt : 6 - i + 1 < 7 := by omega
          have heq_m1' : (⟨6 - i + 1, h71_lt⟩ : Fin 7) = ⟨7 - i, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hi0, hi_last, h71_lt, ↓reduceDIte]
          rw [heq_m1', heq_m0]
          have hlt_p := hpos1_strict (show (⟨6 - i, by omega⟩ : Fin 7) < ⟨7 - i, by omega⟩ by
            show 6 - i < 7 - i; omega)
          have h15 := (pos1 ⟨7 - i, by omega⟩).isLt; omega
        · have hi_eq : 6 - i = 0 := by omega
          have h71_lt : 6 - i + 1 < 7 := by omega
          have heq_m1' : (⟨6 - i + 1, h71_lt⟩ : Fin 7) = ⟨7 - i, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq_0 : (⟨6 - i, by omega⟩ : Fin 7) = 0 := Fin.ext hi_eq
          simp only [hi0, hi_last, h71_lt, ↓reduceDIte]
          rw [heq_m1', heq_0, hpos1_0]
          have h15 := (pos1 ⟨7 - i, by omega⟩).isLt; omega
    have hp2_bounds : ∀ k : Fin 7,
        0 < ‖p2 (pos2 k)‖ ∧
        (listGetNat [16384, 65536, 65536, 65536, 65536, 65536, 65536] k.val : ℝ) / QR ≤ ‖p2 (pos2 k)‖ ∧
        ‖p2 (pos2 k)‖ ≤ (listGetNat [65536, 156332, 156332, 156332, 156332, 156332, 156332] k.val : ℝ) / QR := by
      intro k
      by_cases hk0 : k.val = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        have hp20 : p2 (pos2 0) = p1 (pos1 0) := by simp [p2, pos2, hpos1_0]
        rw [hk_eq, hp20]; exact hp1_bounds 0
      · set k' : Fin 7 := ⟨7 - k.val, by omega⟩
        have hp2k : p2 (pos2 k) = p1 (pos1 k') := by
          dsimp [p2, pos2]; simp only [hk0, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp [k']
          have hgt : 0 < (pos1 k').val := by
            have := hpos1_strict (show (0 : Fin 7) < k' by show 0 < 7 - k.val; omega)
            rw [hpos1_0] at this; exact this
          have h15 := (pos1 k').isLt; omega
        rw [hp2k]
        have hk'ne : k'.val ≠ 0 := by dsimp [k']; have := k.isLt; omega
        have hlo_eq : listGetNat [16384, 65536, 65536, 65536, 65536, 65536, 65536] k.val =
            listGetNat [16384, 65536, 65536, 65536, 65536, 65536, 65536] k'.val := by
          rw [listGetNat_tail7 16384 65536 k.val k.isLt hk0, listGetNat_tail7 16384 65536 k'.val k'.isLt hk'ne]
        have hhi_eq : listGetNat [65536, 156332, 156332, 156332, 156332, 156332, 156332] k.val =
            listGetNat [65536, 156332, 156332, 156332, 156332, 156332, 156332] k'.val := by
          rw [listGetNat_tail7 65536 156332 k.val k.isLt hk0, listGetNat_tail7 65536 156332 k'.val k'.isLt hk'ne]
        rw [hlo_eq, hhi_eq]; exact hp1_bounds k'
    rw [← hgap2_eq]
    exact ⟨buildConfigFromStart p2 hp2_strict α2 hα2_mono hα2_mem hα2_cos 7 8 rfl (by omega)
      pos2 hpos2_strict hpos2_0 hpos2_iff
      [16384, 65536, 65536, 65536, 65536, 65536, 65536]
      [65536, 156332, 156332, 156332, 156332, 156332, 156332]
      hp2_bounds false (fun h => by simp at h)⟩

/-! ### Master Case Split Theorem -/

/-- Every strict 15-circle packing reduces to a canonical `ConfigInBox` in `(5, 10)`, `(6, 9)`,
    or `(7, 8)`. -/
theorem extract_canonical_config {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p) :
    (∃ c : List Nat, c.length = 5 ∧ listSum c = 10 ∧
      Nonempty (ConfigInBox (canonDihedral c) 5 10 (canonDihedral c == [2, 2, 2, 2, 2])
        [12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332])) ∨
    (∃ c : List Nat, c.length = 6 ∧ listSum c = 9 ∧
      Nonempty (ConfigInBox (canonDihedral c) 6 9 false
        [12288, 12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332, 156332])) ∨
    (∃ c : List Nat, c.length = 7 ∧ listSum c = 8 ∧
      Nonempty (ConfigInBox (canonRootedRev c) 7 8 false
        [16384, 65536, 65536, 65536, 65536, 65536, 65536]
        [65536, 156332, 156332, 156332, 156332, 156332, 156332])) := by
  set I := Finset.univ.filter (fun i : Fin 15 => ‖p i‖ < D15)
  set O := Finset.univ.filter (fun i : Fin 15 => D15 ≤ ‖p i‖)
  have hIO : I.card + O.card = 15 := by
    have hdisj : Disjoint I O := by
      rw [Finset.disjoint_left]; intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : I ∪ O = Finset.univ := by
      ext i; simp only [I, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge ‖p i‖ D15
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hO_le : O.card ≤ 10 := lemma1_outer_le_ten hp
  have hI_le : I.card ≤ 8 := lemma2_inner_le_eight hp
  have hI_ge : 5 ≤ I.card := by omega
  -- Eliminate |I| = 8 by Lemma 4a:
  have hI_ne8 : I.card ≠ 8 := by
    intro h8
    set I0 := I.filter (fun i => ‖p i‖ ≤ 1)
    set I1 := I.filter (fun i => 1 < ‖p i‖)
    have hI0_le : I0.card ≤ 1 := by
      have hsub : I0 ⊆ Finset.univ.filter (fun i : Fin 15 => ‖p i‖ ≤ 1) := by
        intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact (Finset.card_le_card hsub).trans (card_norm_le_one_le_one hp)
    have hI1_ge : 7 ≤ I1.card := by
      have hsub : I ⊆ I0 ∪ I1 := by
        intro i hi
        simp only [I0, I1, Finset.mem_union, Finset.mem_filter]
        by_cases h : ‖p i‖ ≤ 1
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, lt_of_not_ge h⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le I0 I1)
      omega
    obtain ⟨A7, hA7_sub, hA7_card⟩ := Finset.exists_subset_card_eq hI1_ge
    exact lemma4a_impossible hp A7 O
      (fun i hi => by
        have h1 := Finset.mem_filter.mp (hA7_sub hi)
        exact ⟨h1.2.le, (Finset.mem_filter.mp h1.1).2⟩)
      (fun i hi => (Finset.mem_filter.mp hi).2) hA7_card (by omega)
  have hcases : I.card = 5 ∨ I.card = 6 ∨ I.card = 7 := by omega
  rcases hcases with h5 | h6 | h7
  · -- Case (5, 10)
    left
    have hgt : ∀ i : Fin 15, ‖p i‖ < D15 → (3 : ℝ) / 16 < ‖p i‖ :=
      lemma3_no_small_inner hp (Or.inl h5)
    have hpnz : ∀ i : Fin 15, 0 < ‖p i‖ := fun i => by
      by_cases hD : ‖p i‖ < D15
      · linarith [hgt i hD]
      · push Not at hD; exact lt_of_lt_of_le D15_pos hD
    obtain ⟨baseComp, hlen, hsum, hmk⟩ := exists_base_and_sym_config hp hpnz 5 10 rfl (by omega) h5
    obtain ⟨r, hr, doRev, hcan⟩ := canonDihedral_exists baseComp (by omega)
    have hbox : ∀ i : Fin 15, ‖p i‖ < D15 → ∀ k < 5,
        (listGetNat [12288, 12288, 12288, 12288, 12288] k : ℝ) / QR ≤ ‖p i‖ ∧
        ‖p i‖ ≤ (listGetNat [156332, 156332, 156332, 156332, 156332] k : ℝ) / QR := fun i hi k hk => by
      have hlo : listGetNat [12288, 12288, 12288, 12288, 12288] k = 12288 := by
        interval_cases k <;> rfl
      have hhi : listGetNat [156332, 156332, 156332, 156332, 156332] k = 156332 := by
        interval_cases k <;> rfl
      rw [hlo, hhi]
      have h316 : (12288 : ℝ) / QR = 3 / 16 := by unfold QR; norm_num
      have hD : (156332 : ℝ) / QR = (156332 : ℝ) / 65536 := by unfold QR; norm_num
      exact ⟨by linarith [hgt i hi], by linarith [D15_lt_grid]⟩
    have ⟨cfg0⟩ := hmk r (by omega) doRev [12288, 12288, 12288, 12288, 12288]
      [156332, 156332, 156332, 156332, 156332] false hbox rfl
    rw [← hcan] at cfg0
    refine ⟨baseComp, hlen, hsum, ?_⟩
    by_cases h222 : canonDihedral baseComp = [2, 2, 2, 2, 2]
    · simp only [h222, beq_self_eq_true]
      rw [h222] at cfg0
      exact upgrade_22222_sym cfg0
    · have hb : (canonDihedral baseComp == [2, 2, 2, 2, 2]) = false := beq_false_of_ne h222
      rw [hb]; exact ⟨cfg0⟩
  · -- Case (6, 9)
    right; left
    have hgt : ∀ i : Fin 15, ‖p i‖ < D15 → (3 : ℝ) / 16 < ‖p i‖ :=
      lemma3_no_small_inner hp (Or.inr h6)
    have hpnz : ∀ i : Fin 15, 0 < ‖p i‖ := fun i => by
      by_cases hD : ‖p i‖ < D15
      · linarith [hgt i hD]
      · push Not at hD; exact lt_of_lt_of_le D15_pos hD
    obtain ⟨baseComp, hlen, hsum, hmk⟩ := exists_base_and_sym_config hp hpnz 6 9 rfl (by omega) h6
    obtain ⟨r, hr, doRev, hcan⟩ := canonDihedral_exists baseComp (by omega)
    have hbox : ∀ i : Fin 15, ‖p i‖ < D15 → ∀ k < 6,
        (listGetNat [12288, 12288, 12288, 12288, 12288, 12288] k : ℝ) / QR ≤ ‖p i‖ ∧
        ‖p i‖ ≤ (listGetNat [156332, 156332, 156332, 156332, 156332, 156332] k : ℝ) / QR := fun i hi k hk => by
      have hlo : listGetNat [12288, 12288, 12288, 12288, 12288, 12288] k = 12288 := by
        interval_cases k <;> rfl
      have hhi : listGetNat [156332, 156332, 156332, 156332, 156332, 156332] k = 156332 := by
        interval_cases k <;> rfl
      rw [hlo, hhi]
      have h316 : (12288 : ℝ) / QR = 3 / 16 := by unfold QR; norm_num
      have hD : (156332 : ℝ) / QR = (156332 : ℝ) / 65536 := by unfold QR; norm_num
      exact ⟨by linarith [hgt i hi], by linarith [D15_lt_grid]⟩
    have ⟨cfg0⟩ := hmk r (by omega) doRev
      [12288, 12288, 12288, 12288, 12288, 12288]
      [156332, 156332, 156332, 156332, 156332, 156332] false hbox rfl
    rw [← hcan] at cfg0
    exact ⟨baseComp, hlen, hsum, ⟨cfg0⟩⟩
  · -- Case (7, 8)
    right; right
    -- By Lemma 4a, there MUST exist an inner point i0 with ‖p i0‖ < 1 (hence ≤ 1)!
    have hex0 : ∃ i0 ∈ I, ‖p i0‖ ≤ 1 := by
      by_contra hnone
      push Not at hnone
      exact lemma4a_impossible hp I O
        (fun i hi => ⟨(hnone i hi).le, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi => (Finset.mem_filter.mp hi).2) h7 (by omega)
    obtain ⟨i0, hi0_mem, hi0_le1⟩ := hex0
    have hi0_in : ‖p i0‖ < D15 := (Finset.mem_filter.mp hi0_mem).2
    have hi0_gt14 : (1 : ℝ) / 4 < ‖p i0‖ := lemma4b_no_tiny_center hp h7 i0 hi0_in
    have hrest : ∀ j : Fin 15, ‖p j‖ < D15 → j ≠ i0 → 1 < ‖p j‖ := by
      intro j _ hne
      by_contra hle
      push Not at hle
      have h1 := card_norm_le_one_le_one hp
      rw [Finset.card_le_one] at h1
      exact hne (h1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
                    i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_le1⟩))
    exact exists_rooted_7_8_config hp h7 i0 hi0_in hi0_gt14 hi0_le1 hrest

end Circles15
