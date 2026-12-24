import Equations
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Coordinate tests on the glued grids

Use ordered entries of third-order tensors. All seventeen columns are scaled by four,
which does not change the space of corrections in the stated characteristic.
-/

namespace TwoGrids

/-- The shared directions, two private ones and four lateral directions. -/
inductive Idx where
  | w | d | a | b | g | h | p | q
  deriving DecidableEq

/-- Grid labels, with the shared corner listed just once. -/
inductive Label where
  | a11 | a12 | a13 | a21 | a22 | a23 | a31 | a32 | corner
  | b11 | b12 | b13 | b21 | b22 | b23 | b31 | b32

/-- Coordinates of a vector in the base space. -/
abbrev Vec (K : Type*) := Idx → K

/-- Entries of a tensor in the base space. -/
abbrev Tensor (K : Type*) := Idx → Idx → Idx → K

variable {K : Type*} [Field K]

/-- Vector with the given coordinates in order w,d,a,b,g,h,p,q. -/
def vec (W D A B G H P Q : K) : Vec K
  | .w => W
  | .d => D
  | .a => A
  | .b => B
  | .g => G
  | .h => H
  | .p => P
  | .q => Q

/-- The two grids in the stated coordinates. -/
def grid : Label → Vec K
  | .a11 => vec 4 2 0 0 2 2 0 0
  | .a12 => vec 4 2 0 0 2 (-2) 0 0
  | .a13 => vec 4 1 1 0 2 0 0 0
  | .a21 => vec 4 2 0 0 (-2) 2 0 0
  | .a22 => vec 4 2 0 0 (-2) (-2) 0 0
  | .a23 => vec 4 1 1 0 (-2) 0 0 0
  | .a31 => vec 4 1 (-1) 0 0 2 0 0
  | .a32 => vec 4 1 (-1) 0 0 (-2) 0 0
  | .corner => vec 4 0 0 0 0 0 0 0
  | .b11 => vec 4 2 0 0 0 0 2 2
  | .b12 => vec 4 2 0 0 0 0 2 (-2)
  | .b13 => vec 4 1 0 1 0 0 2 0
  | .b21 => vec 4 2 0 0 0 0 (-2) 2
  | .b22 => vec 4 2 0 0 0 0 (-2) (-2)
  | .b23 => vec 4 1 0 1 0 0 (-2) 0
  | .b31 => vec 4 1 0 (-1) 0 0 0 2
  | .b32 => vec 4 1 0 (-1) 0 0 0 (-2)

/-- A pure symmetric product. -/
def cube (x : Vec K) : Tensor K := fun i j k ↦ x i * x j * x k

/-- The three placements of a vector next to a square. -/
def adjoin (z x : Vec K) : Tensor K := fun i j k ↦
  z i * x j * x k + x i * z j * x k + x i * x j * z k

/-- The pure part of the family. -/
def purePart (c₀ c₁ c₂ : K) : Tensor K :=
  c₀ • cube (vec 0 1 0 0 0 0 0 0) + c₁ • cube (vec 0 0 1 0 0 0 0 0) +
    c₂ • cube (vec 0 0 0 1 0 0 0 0)

/-- An arbitrary finite sum of adjoins and scalar multiples of grid cubes.
The latter are included separately so the formula also works in characteristic three. -/
def correction (l : List (Label × Vec K × K)) : Tensor K :=
  (l.map (fun t ↦ adjoin t.2.1 (grid t.1) + t.2.2 • cube (grid t.1))).sum

/-- Three pure and ten mixed test indices. -/
inductive Test where
  | central | left | right | mixD | mixW | mixG | mixH | mixP | mixQ | gp | gq | hp | hq

/-- Ordered-coordinate functionals, applied only to symmetric tensors in the proof. -/
def probe (t : Tensor K) : Test → K
  | .central =>
      -2 * t .w .d .d - 2 * t .w .a .a - 2 * t .w .b .b + t .w .g .g + t .w .h .h + t .w .p .p +
        t .w .q .q + 4 * t .d .d .d + 12 * t .d .a .a + 12 * t .d .b .b - 2 * t .d .g .g -
        2 * t .d .h .h - 2 * t .d .p .p - 2 * t .d .q .q - 2 * t .a .g .g + 2 * t .a .h .h -
        2 * t .b .p .p + 2 * t .b .q .q
  | .left =>
      -4 * t .w .d .a + t .w .g .g - t .w .h .h + 12 * t .d .d .a - 2 * t .d .g .g +
        2 * t .d .h .h + 4 * t .a .a .a + 12 * t .a .b .b - 2 * t .a .g .g - 2 * t .a .h .h -
        2 * t .a .p .p - 2 * t .a .q .q
  | .right =>
      -4 * t .w .d .b + t .w .p .p - t .w .q .q + 12 * t .d .d .b - 2 * t .d .p .p +
        2 * t .d .q .q + 12 * t .a .a .b + 4 * t .b .b .b - 2 * t .b .g .g - 2 * t .b .h .h -
        2 * t .b .p .p - 2 * t .b .q .q
  | .mixD =>
      4 * t .d .a .b - t .a .p .p + t .a .q .q - t .b .g .g + t .b .h .h
  | .mixW =>
      t .w .a .b - t .a .p .p + t .a .q .q - t .b .g .g + t .b .h .h
  | .mixG =>
      2 * t .w .b .g - 4 * t .d .b .g - 4 * t .a .b .g - t .g .p .p + t .g .q .q
  | .mixH =>
      2 * t .w .b .h - 4 * t .d .b .h + 4 * t .a .b .h - t .h .p .p + t .h .q .q
  | .mixP =>
      2 * t .w .a .p - 4 * t .d .a .p - 4 * t .a .b .p - t .g .g .p + t .h .h .p
  | .mixQ =>
      2 * t .w .a .q - 4 * t .d .a .q + 4 * t .a .b .q - t .g .g .q + t .h .h .q
  | .gp =>
      t .w .g .p - 2 * t .d .g .p - 2 * t .a .g .p - 2 * t .b .g .p
  | .gq =>
      t .w .g .q - 2 * t .d .g .q - 2 * t .a .g .q + 2 * t .b .g .q
  | .hp =>
      t .w .h .p - 2 * t .d .h .p + 2 * t .a .h .p - 2 * t .b .h .p
  | .hq =>
      t .w .h .q - 2 * t .d .h .q + 2 * t .a .h .q + 2 * t .b .h .q

private lemma probe_add (t u : Tensor K) (i : Test) :
    probe (t + u) i = probe t i + probe u i := by
  cases i <;> simp only [probe, Pi.add_apply] <;> ring

private lemma probe_zero (i : Test) : probe (0 : Tensor K) i = 0 := by
  cases i <;> simp [probe]

private lemma kill_central (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .central = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_left (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .left = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_right (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .right = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_mixD (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .mixD = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_mixW (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .mixW = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_mixG (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .mixG = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_mixH (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .mixH = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_mixP (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .mixP = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_mixQ (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .mixQ = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_gp (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .gp = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_gq (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .gq = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_hp (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .hp = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

private lemma kill_hq (z : Vec K) (j : Label) :
    probe (adjoin z (grid j)) .hq = 0 := by
  cases j <;> simp [probe, adjoin, grid, vec] <;> ring

/-- Each test kills each allowed contribution to a correction. -/
theorem probe_adjoin (z : Vec K) (j : Label) (i : Test) :
    probe (adjoin z (grid j)) i = 0 := by
  cases i
  · exact kill_central z j
  · exact kill_left z j
  · exact kill_right z j
  · exact kill_mixD z j
  · exact kill_mixW z j
  · exact kill_mixG z j
  · exact kill_mixH z j
  · exact kill_mixP z j
  · exact kill_mixQ z j
  · exact kill_gp z j
  · exact kill_gq z j
  · exact kill_hp z j
  · exact kill_hq z j

private lemma kill_cube_central (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .central = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_left (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .left = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_right (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .right = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_mixD (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .mixD = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_mixW (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .mixW = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_mixG (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .mixG = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_mixH (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .mixH = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_mixP (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .mixP = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_mixQ (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .mixQ = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_gp (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .gp = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_gq (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .gq = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_hp (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .hp = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma kill_cube_hq (c : K) (j : Label) :
    probe (c • cube (grid j : Vec K)) .hq = 0 := by
  cases j <;> simp only [probe, cube, grid, vec, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Each test kills the grid cubes, including in characteristic three. -/
theorem probe_grid_cube (c : K) (j : Label) (i : Test) :
    probe (c • cube (grid j : Vec K)) i = 0 := by
  cases i
  · exact kill_cube_central c j
  · exact kill_cube_left c j
  · exact kill_cube_right c j
  · exact kill_cube_mixD c j
  · exact kill_cube_mixW c j
  · exact kill_cube_mixG c j
  · exact kill_cube_mixH c j
  · exact kill_cube_mixP c j
  · exact kill_cube_mixQ c j
  · exact kill_cube_gp c j
  · exact kill_cube_gq c j
  · exact kill_cube_hp c j
  · exact kill_cube_hq c j

/-- The tests annihilate the whole subspace of corrections. -/
theorem probe_correction (l : List (Label × Vec K × K)) (i : Test) :
    probe (correction l) i = 0 := by
  induction l with
  | nil => exact probe_zero i
  | cons t l ih =>
    change probe (adjoin t.2.1 (grid t.1) + t.2.2 • cube (grid t.1) + correction l) i = 0
    rw [probe_add, probe_add, probe_adjoin, probe_grid_cube, ih, add_zero, add_zero]

/-- The values of the thirteen tests at a pure part. -/
def values (c₀ c₁ c₂ : K) : Test → K
  | .central => 4 * c₀
  | .left => 4 * c₁
  | .right => 4 * c₂
  | _ => 0

lemma probe_pure (c₀ c₁ c₂ : K) (i : Test) :
    probe (purePart c₀ c₁ c₂) i = values c₀ c₁ c₂ i := by
  cases i <;> simp [probe, purePart, cube, vec, values]

theorem probe_class {t : Tensor K} {c₀ c₁ c₂ : K} {l : List (Label × Vec K × K)}
    (e : t = purePart c₀ c₁ c₂ + correction l) (i : Test) :
    probe t i = values c₀ c₁ c₂ i := by
  rw [e, probe_add, probe_pure, probe_correction, add_zero]

#print axioms probe_correction

end TwoGrids
