import Waring

/-! # The two problems in coordinates with independent factors or literal cubes -/
noncomputable section
namespace DisjointCube

def Approximable {I X Y : Type} (t : Three I X Y) (n : ℕ) : Prop :=
  t ∈ closure {v | ∃ (a : Fin n → I → ℂ) (x : Fin n → X → ℂ) (y : Fin n → Y → ℂ),
    ∀ i j k, v i (j,k) = ∑ l, a l i * (x l j * y l k)}

theorem direct_iff {I X Y : Type} (t : Three I X Y) (n : ℕ) :
    Approximable t n ↔ le3 t n := by
  have he : {v : Three I X Y | ∃ (a : Fin n → I → ℂ) (x : Fin n → X → ℂ) (y : Fin n → Y → ℂ),
      ∀ i j k, v i (j,k) = ∑ l, a l i * (x l j * y l k)} = sums3 (Fin n) := by
    ext v
    constructor
    · rintro ⟨a,x,y,h⟩
      exact ⟨fun i l => a l i,x,y,fun i p => h i p.1 p.2⟩
    · rintro ⟨a,x,y,h⟩
      exact ⟨fun l i => a i l,x,y,fun i j k => h i (j,k)⟩
  unfold Approximable le3
  rw [he]

def ByCubes {X : Type} (t : Three X X X) (n : ℕ) : Prop :=
  t ∈ closure {v | ∃ x : Fin n → X → ℂ,
    ∀ i j k, v i (j,k) = ∑ l, x l i * (x l j * x l k)}

theorem direct_cubes {X : Type} (t : Three X X X) (n : ℕ) :
    ByCubes t n ↔ SymLE t n := by
  have he : {v : Three X X X | ∃ x : Fin n → X → ℂ,
      ∀ i j k, v i (j,k) = ∑ l, x l i * (x l j * x l k)} = Cubes (Fin n) := by
    ext v
    constructor
    · rintro ⟨x,h⟩
      exact ⟨x,fun i p => h i p.1 p.2⟩
    · rintro ⟨x,h⟩
      exact ⟨x,fun i j k => h i (j,k)⟩
  unfold ByCubes SymLE
  rw [he]

theorem literal_rank :
    (ByCubes T 29 ∧ ∀ n, Approximable T n → 29 ≤ n) ∧
    (ByCubes (withScalar T) 29 ∧ ∀ n, Approximable (withScalar T) n → 29 ≤ n) := by
  simp only [direct_iff,direct_cubes]
  exact ⟨⟨powers_small.1,smaller_exact.2⟩,⟨powers_big.1,extended_exact.2⟩⟩

theorem rank_one_question :
    ∃ A : Three Side Side Side, IsSym A ∧ br A = 29 ∧ br (withScalar A) = br A ∧
      SymEq A 29 ∧ SymEq (withScalar A) 29 :=
  ⟨T,full_symmetry,br_single.1,br_single.2.trans br_single.1.symm,powers_small,powers_big⟩

end DisjointCube
