import Circles15.CertShard00
import Circles15.CertShard01
import Circles15.CertShard02
import Circles15.CertShard03
import Circles15.CertShard04
import Circles15.CertShard05
import Circles15.CertShard06
import Circles15.CertShard07
import Circles15.CertShard08
import Circles15.CertShard09
import Circles15.CertShard10
import Circles15.CertShard11
import Circles15.CertShard12
import Circles15.CertShard13
import Circles15.CertShard14
import Circles15.CertShard15

/-!
# Exhaustive Coverage of All Canonical Compositions via Pure-Kernel `by decide`

Combines all 16 verified certificate shards (`CertShard00..CertShard15`, 1,815 canonical
compositions, 23,200 leaves) and proves that EVERY composition of:
- `(5, 10)` (1,001 raw -> 111 dihedral canonical),
- `(6, 9)` (2,002 raw -> 185 dihedral canonical),
- `(7, 8)` (3,003 raw -> 1,519 rooted-reversal canonical)
maps to a verified shard entry!
-/

namespace Circles15

/-! ### Exhaustive raw composition enumerator -/

def allCompsOf : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, total =>
    (List.range (total + 1)).flatMap fun x =>
      (allCompsOf k (total - x)).map fun rest => x :: rest

lemma mem_allCompsOf : ∀ (c : List Nat), c ∈ allCompsOf c.length (listSum c)
  | [] => by simp [allCompsOf, listSum]
  | x :: xs => by
    simp only [List.length_cons, listSum, allCompsOf, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨x, by omega, xs, ?_, rfl⟩
    have hsub : x + listSum xs - x = listSum xs := by omega
    rw [hsub]
    exact mem_allCompsOf xs

/-! ### Verified trie for fast `O(k)` composition lookup inside `by decide` -/

inductive CompTrie where
  | node (flag : Bool) (kids : List (Nat × CompTrie))

def trieEmpty : CompTrie := .node false []

def trieInsertKid (x : Nat) (f : CompTrie → CompTrie) : List (Nat × CompTrie) → List (Nat × CompTrie)
  | [] => [(x, f trieEmpty)]
  | (y, sub) :: rest =>
    if x == y then (y, f sub) :: rest
    else (y, sub) :: trieInsertKid x f rest

def trieInsert : List Nat → CompTrie → CompTrie
  | [], .node _ kids => .node true kids
  | x :: xs, .node flag kids => .node flag (trieInsertKid x (trieInsert xs) kids)

def trieLookupKid (x : Nat) : List (Nat × CompTrie) → Option CompTrie
  | [] => none
  | (y, sub) :: rest => if x == y then some sub else trieLookupKid x rest

def trieMem : List Nat → CompTrie → Bool
  | [], .node flag _ => flag
  | x :: xs, .node _ kids =>
    match trieLookupKid x kids with
    | none => false
    | some sub => trieMem xs sub

def trieOfList (xs : List (List Nat)) : CompTrie :=
  xs.foldl (fun t c => trieInsert c t) trieEmpty

private lemma trieMem_empty (c : List Nat) : trieMem c trieEmpty = false := by
  cases c <;> rfl

private lemma trieLookupKid_insertKid (x z : Nat) (f : CompTrie → CompTrie)
    (kids : List (Nat × CompTrie)) :
    trieLookupKid z (trieInsertKid x f kids) =
    if z == x then
      some (f (match trieLookupKid x kids with | none => trieEmpty | some s => s))
    else trieLookupKid z kids := by
  induction kids with
  | nil =>
    simp only [trieInsertKid, trieLookupKid]
  | cons hd rest ih =>
    rcases hd with ⟨y, sub⟩
    simp only [trieInsertKid]
    by_cases hxy : x == y
    · simp only [hxy, ↓reduceIte, trieLookupKid]
      have hxy_eq : x = y := by simpa using hxy
      subst hxy_eq
      by_cases hzx : z == x
      · simp [hzx]
      · simp [hzx]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte, trieLookupKid]
      by_cases hzy : z == y
      · have hzx : (z == x) = false := by
          simp at hxy hzy ⊢; omega
        simp [hzy, hzx]
      · simp only [hzy, Bool.false_eq_true, ↓reduceIte]
        rw [ih]

private lemma trieMem_insert (a c : List Nat) (t : CompTrie) :
    trieMem c (trieInsert a t) = true → c = a ∨ trieMem c t = true := by
  induction a generalizing c t with
  | nil =>
    cases t with
    | node flag kids =>
      cases c with
      | nil => intro _; exact Or.inl rfl
      | cons z zs => intro h; dsimp [trieInsert, trieMem] at h ⊢; exact Or.inr h
  | cons x xs ih =>
    cases t with
    | node flag kids =>
      cases c with
      | nil => intro h; dsimp [trieInsert, trieMem] at h ⊢; exact Or.inr h
      | cons z zs =>
        simp only [trieInsert, trieMem, trieLookupKid_insertKid]
        by_cases hzx : z == x
        · simp only [hzx, ↓reduceIte]
          have hzx_eq : z = x := by simpa using hzx
          subst hzx_eq
          intro h
          cases hlook : trieLookupKid z kids with
          | none =>
            rw [hlook] at h
            rcases ih zs trieEmpty h with heq | hemp
            · exact Or.inl (congrArg (z :: ·) heq)
            · simp [trieMem_empty] at hemp
          | some sub =>
            rw [hlook] at h
            rcases ih zs sub h with heq | hsub
            · exact Or.inl (congrArg (z :: ·) heq)
            · exact Or.inr hsub
        · simp only [hzx, Bool.false_eq_true, ↓reduceIte]
          intro h; exact Or.inr h

private lemma trieMem_foldl (c : List Nat) (xs : List (List Nat)) (t : CompTrie) :
    trieMem c (xs.foldl (fun acc a => trieInsert a acc) t) = true →
    c ∈ xs ∨ trieMem c t = true := by
  induction xs generalizing t with
  | nil => intro h; exact Or.inr h
  | cons a rest ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (trieInsert a t) h with hmem | hins
    · exact Or.inl (List.mem_cons_of_mem a hmem)
    · rcases trieMem_insert a c t hins with rfl | ht
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr ht

lemma trieMem_ofList {c : List Nat} {xs : List (List Nat)}
    (h : trieMem c (trieOfList xs) = true) : c ∈ xs := by
  rcases trieMem_foldl c xs trieEmpty h with hm | hemp
  · exact hm
  · simp [trieMem_empty] at hemp

/-! ### Combine all 16 verified shards and check exhaustive coverage via `by decide` -/

def allKeys5 : List (List Nat) :=
  shard00Keys ++ shard01Keys ++ shard02Keys ++ shard03Keys

def allKeys6 : List (List Nat) :=
  shard04Keys ++ shard05Keys ++ shard06Keys ++ shard07Keys ++
  shard08Keys ++ shard09Keys ++ shard10Keys

def allKeys7 : List (List Nat) :=
  shard11Keys ++ shard12Keys ++ shard13Keys ++ shard14Keys ++ shard15Keys

def trie5 : CompTrie := trieOfList allKeys5
def trie6 : CompTrie := trieOfList allKeys6
def trie7 : CompTrie := trieOfList allKeys7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem all5_covered :
    (allCompsOf 5 10).all (fun c => trieMem (canonDihedral c) trie5) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem all6_covered :
    (allCompsOf 6 9).all (fun c => trieMem (canonDihedral c) trie6) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem all7_covered :
    (allCompsOf 7 8).all (fun c => trieMem (canonRootedRev c) trie7) = true := by decide

/-! ### Master impossibility theorems for all `(5, 10)`, `(6, 9)`, and `(7, 8)` compositions -/

theorem all_5_10_impossible (c : List Nat) (hlen : c.length = 5) (hsum : listSum c = 10) :
    IsEmpty (ConfigInBox (canonDihedral c) 5 10 (canonDihedral c == [2, 2, 2, 2, 2])
      [12288, 12288, 12288, 12288, 12288] [156332, 156332, 156332, 156332, 156332]) := by
  have hmem_raw : c ∈ allCompsOf 5 10 := by
    have h := mem_allCompsOf c; rwa [hlen, hsum] at h
  have htrie : trieMem (canonDihedral c) trie5 = true :=
    List.all_eq_true.mp all5_covered c hmem_raw
  have hmem : canonDihedral c ∈ allKeys5 := trieMem_ofList htrie
  unfold allKeys5 at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((h | h) | h) | h
  · exact shard00_sound _ h
  · exact shard01_sound _ h
  · exact shard02_sound _ h
  · exact shard03_sound _ h

theorem all_6_9_impossible (c : List Nat) (hlen : c.length = 6) (hsum : listSum c = 9) :
    IsEmpty (ConfigInBox (canonDihedral c) 6 9 false
      [12288, 12288, 12288, 12288, 12288, 12288]
      [156332, 156332, 156332, 156332, 156332, 156332]) := by
  have hmem_raw : c ∈ allCompsOf 6 9 := by
    have h := mem_allCompsOf c; rwa [hlen, hsum] at h
  have htrie : trieMem (canonDihedral c) trie6 = true :=
    List.all_eq_true.mp all6_covered c hmem_raw
  have hmem : canonDihedral c ∈ allKeys6 := trieMem_ofList htrie
  unfold allKeys6 at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((((h | h) | h) | h) | h) | h) | h
  · exact shard04_sound _ h
  · exact shard05_sound _ h
  · exact shard06_sound _ h
  · exact shard07_sound _ h
  · exact shard08_sound _ h
  · exact shard09_sound _ h
  · exact shard10_sound _ h

theorem all_7_8_impossible (c : List Nat) (hlen : c.length = 7) (hsum : listSum c = 8) :
    IsEmpty (ConfigInBox (canonRootedRev c) 7 8 false
      [16384, 65536, 65536, 65536, 65536, 65536, 65536]
      [65536, 156332, 156332, 156332, 156332, 156332, 156332]) := by
  have hmem_raw : c ∈ allCompsOf 7 8 := by
    have h := mem_allCompsOf c; rwa [hlen, hsum] at h
  have htrie : trieMem (canonRootedRev c) trie7 = true :=
    List.all_eq_true.mp all7_covered c hmem_raw
  have hmem : canonRootedRev c ∈ allKeys7 := trieMem_ofList htrie
  unfold allKeys7 at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((h | h) | h) | h) | h
  · exact shard11_sound _ h
  · exact shard12_sound _ h
  · exact shard13_sound _ h
  · exact shard14_sound _ h
  · exact shard15_sound _ h

end Circles15
