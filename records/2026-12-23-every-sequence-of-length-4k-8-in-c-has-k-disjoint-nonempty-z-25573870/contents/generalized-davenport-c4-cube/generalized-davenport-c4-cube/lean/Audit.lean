/-
  Audit.lean
  Independent kernel type-check and axiom audit of DavenportC4CubeSolution.
-/
import DavenportC4CubeSolution

open DavenportC4Cube

-- 1. Verify exact theorem signatures against expected specifications:

example : IsDavenportK (ZMod3 4 4 4) 1 10 :=
  davenport_1_c4_cube

example : IsEta (ZMod3 4 4 4) 4 22 :=
  eta_c4_cube

example : ∀ k ≥ 2, IsDavenportK (ZMod3 4 4 4) k (4 * k + 8) :=
  davenport_k_c4_cube

example (m n k : Nat) [NeZero m] [NeZero (m * n)]
    (hm : m ≥ 2) (hn : n ≥ 1) (hk : k ≥ 2) :
    ∃ S : List (ZMod3 m (m * n) (m * n)),
      S.length + 1 = (k + 1) * m * n + 3 * (m / 2) + m % 2 - 2 ∧
      ¬ HasKDisjointZeroSums S k :=
  davenport_k_lower_general m n k hm hn hk

example (n k : Nat) [NeZero n]
    (hn : n ≥ 1) (hk : k ≥ 2)
    (hrank2 : ∀ T : List (ZMod2 n n), T.length ≥ (k + 1) * n - 1 → HasKDisjointZeroSums T k) :
    IsDavenportK (ZMod3 4 (4 * n) (4 * n)) k (4 * (k + 1) * n + 4) :=
  davenport_k_c4_general_n n k hn hk hrank2

example (a k : Nat) (hk : k ≥ 2) :
    IsDavenportK (ZMod3 4 (4 * 2 ^ a) (4 * 2 ^ a)) k (4 * (k + 1) * 2 ^ a + 4) :=
  davenport_k_c4_pow2 a k hk

example (a : Nat) (ha : a ≥ 1) :
    ∀ k ≥ 2, ∀ S : List (ZMod3 (4 ^ a) (4 ^ a) (4 ^ a)),
      S.length ≥ 4 ^ a * k + 8 * (4 ^ a - 1) / 3 → HasKDisjointZeroSums S k :=
  davenport_k_c4_pow_upper a ha

example (a k : Nat) (ha : a ≥ 1) (hk : k ≥ 2) :
    ∀ S : List (ZMod3 (2 * 4 ^ a) (2 * 4 ^ a) (2 * 4 ^ a)),
      S.length ≥ 2 * 4 ^ a * k + (16 * 4 ^ a - 7) / 3 → HasKDisjointZeroSums S k :=
  davenport_k_c2_c4_pow_upper a k ha hk

-- 2. Print exact axiom footprint for every main theorem:
#print axioms davenport_1_c4_cube
#print axioms eta_c4_cube
#print axioms davenport_k_c4_cube
#print axioms davenport_k_lower_general
#print axioms davenport_k_c4_general_n
#print axioms davenport_k_c4_pow2
#print axioms davenport_k_c4_pow_upper
#print axioms davenport_k_c2_c4_pow_upper
