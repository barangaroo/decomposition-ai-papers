module

public import HxHints

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace OAI.NumberTheory.Beal.Edwards.Simple.Sift

/-- Find the first divisor above 1. Reuse the product tree of Ed9Sift. -/
def thin (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun a => n % a^2 != 0) fun d f a =>
    bif n.gcd (block d a) == 1 then f (a+2^d) else f a

def simpleSmall (n : ℕ) : Bool :=
  n.gcd (block 10 2) != 1 && thin n 10 2

set_option exponentiation.threshold 500 in
def cut (z n : ℕ) : Bool :=
  !(Nat.ble (z^5) (2^420)) || !(Nat.ble (n^3) (2^420)) ||
    simpleSmall n || witness n (Table.guess n hints)

end OAI.NumberTheory.Beal.Edwards.Simple.Sift
