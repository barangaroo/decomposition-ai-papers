import ChiLean.Coloring

/-!
# Certificates: data, parser, witness computation, and the checked predicate `Valid`

Nothing in this file is trusted. The parser and the witness computations (`gaussInv`,
`vdata`, `maxDot`) only produce candidate data; `Valid` states the conditions on that data
that `fin_coloring_of_cert` needs, and those are what gets decided.
-/

namespace ChiLean

variable {n : ℕ}

structure Cert (n : ℕ) where
  L : Fin n → Fin n → ℚ
  Minv : Fin n → Fin n → ℚ
  r : ℕ
  rows : Fin r → Fin n → ℤ
  mods : Fin r → ℕ
  B : Fin n → ℕ
  vertArr : Array (Fin n → ℚ)
  facets : List (Fin n → ℤ)
  seps : List ((Fin n → ℤ) × (Fin n → ℚ))
  /-- untrusted precomputed facet data `(f, L f, |L f|²/2)` -/
  fdata : List ((Fin n → ℤ) × (Fin n → ℚ) × ℚ)
  /-- untrusted index: vertex key ↦ position in `vertArr` -/
  vindex : Std.HashMap String ℕ

/-- The vertex list. -/
def Cert.verts {n : ℕ} (c : Cert n) : List (Fin n → ℚ) := c.vertArr.toList

/-- Array-backed vectors. `noinline` keeps the compiler from moving the array
construction inside the closure (which would rebuild it on every access). -/
@[noinline] def vecOfArr {α : Type} [Inhabited α] (a : Array α) : Fin n → α :=
  fun i => a.getD i.val default

@[noinline] def matOfArr {α : Type} [Inhabited α] (a : Array (Array α)) : Fin n → Fin n → α :=
  fun i j => (a.getD i.val #[]).getD j.val default


def vkey (x : Fin n → ℚ) : String := toString (List.ofFn x)

/-! ### Parser (whitespace-separated tokens; rationals as `a/b`) -/

abbrev Parser := StateM (List String)

def tok : Parser String := do
  match (← get) with
  | [] => pure ""
  | t :: ts => set ts; pure t

def pInt : Parser ℤ := do return (← tok).toInt?.getD 0
def pNat : Parser ℕ := do return (← tok).toNat?.getD 0
def pRat : Parser ℚ := do
  let t ← tok
  match t.splitOn "/" with
  | [a] => return (a.toInt?.getD 0 : ℚ)
  | [a, b] => return (a.toInt?.getD 0 : ℚ) / (b.toNat?.getD 1 : ℚ)
  | _ => return 0

def pArr {α : Type} (k : ℕ) (p : Parser α) : Parser (Array α) := do
  let mut a := #[]
  for _ in [0:k] do
    a := a.push (← p)
  return a

def pVec {α : Type} [Inhabited α] (n : ℕ) (p : Parser α) : Parser (Fin n → α) := do
  let a ← pArr n p
  return fun i => a.getD i.val default

def pMat {α : Type} [Inhabited α] (r n : ℕ) (p : Parser α) : Parser (Fin r → Fin n → α) := do
  let a ← pArr r (pArr n p)
  return fun i j => (a.getD i.val #[]).getD j.val default

def parseCert (n : ℕ) (s : String) : Cert n :=
  let toks := (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ "")
  (do
    let L ← pMat n n pRat
    let Minv ← pMat n n pRat
    let r ← pNat
    let rows ← pMat r n pInt
    let mods ← pVec r pNat
    let B ← pVec n pNat
    let nv ← pNat
    let verts ← pArr nv (pVec n pRat)
    let nf ← pNat
    let facets ← pArr nf (pVec n pInt)
    let ns ← pNat
    let seps ← pArr ns (do let z ← pVec n pInt; let g ← pVec n pRat; return (z, g))
    let fdata := facets.toList.map fun f =>
      let a := Array.ofFn (latQ L f)
      let v : Fin n → ℚ := vecOfArr a
      (f, v, dotQ v v / 2)
    let vindex : Std.HashMap String ℕ :=
      verts.zipIdx.foldl (fun (m : Std.HashMap String ℕ) (p : (Fin n → ℚ) × ℕ) => m.insert (vkey p.1) p.2) ∅
    return (⟨L, Minv, r, rows, mods, B, verts, facets.toList, seps.toList, fdata, vindex⟩ : Cert n)
  ).run' toks

/-! ### Witness computation (untrusted) -/

/-- Gauss–Jordan inverse over `ℚ` as rows (garbage if singular; the result is checked anyway).
Returns an array, not a function: a function result would be eta-expanded by the compiler
and recomputed on every entry access. -/
def gaussInv (n : ℕ) (A : Fin n → Fin n → ℚ) : Array (Array ℚ) := Id.run do
  let mut M : Array (Array ℚ) := Array.ofFn fun i : Fin n =>
    (Array.ofFn fun j : Fin n => A i j) ++ (Array.ofFn fun j : Fin n => if i = j then (1 : ℚ) else 0)
  for c in [0:n] do
    let mut piv : Option ℕ := none
    for q in [c:n] do
      if piv.isNone && (M[q]!)[c]! != 0 then
        piv := some q
    match piv with
    | none => pure ()
    | some q =>
      let rq := M[q]!
      M := M.set! q M[c]!
      let pv := rq[c]!
      let rc := rq.map (· / pv)
      M := M.set! c rc
      for r in [0:n] do
        if r != c then
          let f := (M[r]!)[c]!
          if f != 0 then
            M := M.set! r (Array.zipWith (fun a b => a - f * b) M[r]! rc)
  return M.map fun row => row.extract n (2 * n)

def vdata (fvs : List ((Fin n → ℤ) × (Fin n → ℚ) × ℚ)) (idx : Std.HashMap String ℕ)
    (w : Fin n → ℚ) : VData n × (Fin n → ℕ) :=
  let tight := (fvs.filter fun x => dotQ x.2.1 w == x.2.2).toArray
  let T : Fin n → Fin n → ℤ := vecOfArr (n := n) (tight.map (·.1))
  let V : Fin n → Fin n → ℚ := vecOfArr (n := n) (tight.map (·.2.1))
  let Vi := gaussInv n V
  let Earr : Array (Array ℚ) := Array.ofFn fun j : Fin n => Array.ofFn fun k : Fin n =>
    -((Vi.getD k.val #[]).getD j.val 0)
  let e : Fin n → Fin n → ℚ := matOfArr Earr
  let step (j : Fin n) : ℚ :=
    let r := fvs.foldl (fun (acc : Option ℚ) x =>
      let a := dotQ x.2.1 (e j)
      if 0 < a then
        let st := (x.2.2 - dotQ x.2.1 w) / a
        match acc with
        | none => some st
        | some b => some (min b st)
      else acc) none
    r.getD 0
  let tArr := Array.ofFn step
  let t : Fin n → ℚ := vecOfArr tArr
  let nbArr := Array.ofFn fun j => idx.getD (vkey (w + t j • e j)) 0
  let nb : Fin n → ℕ := vecOfArr nbArr
  (⟨T, e, t⟩, nb)

/-- `VOK` with membership replaced by an index lookup. -/
def VOKfast (L : Fin n → Fin n → ℚ) (Wa : Array (Fin n → ℚ)) (w : Fin n → ℚ)
    (dn : VData n × (Fin n → ℕ)) : Prop :=
  (∀ j, dotQ (latQ L (dn.1.T j)) w = dotQ (latQ L (dn.1.T j)) (latQ L (dn.1.T j)) / 2) ∧
  (∀ k l, ∑ j, dn.1.e j k * latQ L (dn.1.T j) l = if k = l then -1 else 0) ∧
  (∀ j, 0 < dn.1.t j ∧ Wa[dn.2 j]? = some (w + dn.1.t j • dn.1.e j))

instance (L : Fin n → Fin n → ℚ) (Wa : Array (Fin n → ℚ)) (w : Fin n → ℚ)
    (dn : VData n × (Fin n → ℕ)) : Decidable (VOKfast L Wa w dn) := by
  unfold VOKfast; infer_instance

lemma VOK_of_fast (L : Fin n → Fin n → ℚ) (Wa : Array (Fin n → ℚ)) (w : Fin n → ℚ)
    (dn : VData n × (Fin n → ℕ)) (h : VOKfast L Wa w dn) : VOK L Wa.toList w dn.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun j => ⟨(h3 j).1, ?_⟩⟩
  rw [Array.mem_toList_iff]
  obtain ⟨hi, hv⟩ := Array.getElem?_eq_some_iff.mp (h3 j).2
  rw [← hv]; exact Array.getElem_mem hi

/-! ### Enumerating the integer box without materialising it -/

def forallBox : (n : ℕ) → (Fin n → ℕ) → ((Fin n → ℤ) → Bool) → Bool
  | 0, _, P => P Fin.elim0
  | n + 1, B, P => (List.range (2 * B 0 + 1)).all fun i =>
      forallBox n (Fin.tail B) (fun t => P (Fin.cons ((i : ℤ) - B 0) t))

theorem forallBox_spec : ∀ (n : ℕ) (B : Fin n → ℕ) (P : (Fin n → ℤ) → Bool),
    forallBox n B P = true → ∀ d ∈ boxB B, P d = true
  | 0, B, P, h, d, _ => by
      have : d = Fin.elim0 := funext fun i => i.elim0
      subst this; exact h
  | n + 1, B, P, h, d, hd => by
      simp only [forallBox, List.all_eq_true, List.mem_range] at h
      simp only [boxB, Fintype.mem_piFinset, Finset.mem_Icc] at hd
      have h0 := hd 0
      have hi : (d 0 + B 0).toNat < 2 * B 0 + 1 := by omega
      have htail : Fin.tail d ∈ boxB (Fin.tail B) := by
        simp only [boxB, Fintype.mem_piFinset, Finset.mem_Icc, Fin.tail]
        intro j; exact hd j.succ
      have hrec := forallBox_spec n (Fin.tail B) _ (h _ hi) (Fin.tail d) htail
      have e : (((d 0 + B 0).toNat : ℕ) : ℤ) - B 0 = d 0 := by omega
      rw [e, Fin.cons_self_tail] at hrec
      exact hrec

def maxDot (W : List (Fin n → ℚ)) (g : Fin n → ℚ) : ℚ :=
  W.foldl (fun m w => max m (dotQ g w)) (dotQ g (W.headD 0))

/-! ### The checked predicate -/

def Valid (c : Cert n) (k : ℕ) : Prop :=
  (∀ i j, ∑ l, c.Minv i l * c.L l j = if i = j then 1 else 0) ∧
  c.verts ≠ [] ∧
  (∀ w ∈ c.verts, VOKfast c.L c.vertArr w (vdata c.fdata c.vindex w)) ∧
  (∀ w ∈ c.verts, 4 * dotQ w w < 1) ∧
  (∀ i, 0 < c.mods i) ∧
  (∏ i, c.mods i = k) ∧
  (∀ j, 4 * ∑ l, c.Minv j l ^ 2 ≤ (c.B j : ℚ) ^ 2) ∧
  forallBox n c.B (fun d => decide (d ≠ 0 → colorZ c.rows c.mods d = 0 →
    4 ≤ dotQ (latQ c.L d) (latQ c.L d) ∨
      SepFor c.verts (latQ c.L d) (maxDot c.verts) (c.seps.lookup d))) = true

instance (c : Cert n) (k : ℕ) : Decidable (Valid c k) := by
  unfold Valid; infer_instance

theorem fin_coloring_of_valid (c : Cert n) (k : ℕ) (h : Valid c k) :
    ∃ f : E n → Fin k, ∀ p q, dist p q = 1 → f p ≠ f q := by
  obtain ⟨hM, hW, hok, hR, hm, hk, hB, hwin⟩ := h
  have hok' : ∀ w ∈ c.verts, VOK c.L c.verts w (vdata c.fdata c.vindex w).1 :=
    fun w hw => VOK_of_fast _ _ _ _ (hok w hw)
  have hwin' := fun d hd => of_decide_eq_true (forallBox_spec n c.B _ hwin d hd)
  exact fin_coloring_of_cert c.L c.Minv hM c.verts hW _ hok' hR c.rows c.mods hm hk c.B hB _ _
    hwin'

/-! ### The unit-distance graph -/

/-- The unit-distance graph on `ℝⁿ`. -/
def unitDistGraph (n : ℕ) : SimpleGraph (E n) where
  Adj p q := dist p q = 1
  symm := ⟨fun p q (h : dist p q = 1) => by rw [dist_comm]; exact h⟩
  loopless := ⟨fun p (h : dist p p = 1) => by simp at h⟩

theorem colorable_of_fin_coloring {k : ℕ} (f : E n → Fin k)
    (hf : ∀ p q, dist p q = 1 → f p ≠ f q) : (unitDistGraph n).Colorable k :=
  ⟨SimpleGraph.Coloring.mk f fun {p q} (h : dist p q = 1) => hf p q h⟩

end ChiLean
