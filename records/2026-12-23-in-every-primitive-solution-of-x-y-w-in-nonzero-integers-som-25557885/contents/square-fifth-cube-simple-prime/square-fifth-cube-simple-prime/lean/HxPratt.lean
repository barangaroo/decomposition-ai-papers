module

public import OAI.NumberTheory.Beal.IntegerDifference

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace OAI.NumberTheory.Beal.Edwards.Simple.Sift

/-- Factorial block, adapted from Ed9Sift. -/
def block : ℕ → ℕ → ℕ :=
  Nat.rec id fun d f a => f a * f (a+2^d)

/-- Prime test by covering possible prime factors up to the square root. -/
def trial (n d : ℕ) : Bool :=
  (n.ble ((1+2^d)^2)) && n.gcd (block d 2) == 1

def tiny (n : ℕ) : Bool :=
  n == 2 || n == 3 || n == 5 || n == 7 ||
    (2 ≤ n && (trial n 3 || trial n 6 || trial n 12))

/-- At most 140 bits, five bits per step. -/
def window (p a : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) fun _ f e => ((f (e/32))^32 * a^(e%32)) % p

def powTest (p a e : ℕ) := window p a 28 e

inductive Cert where
  | small : ℕ → Cert
  | big : ℕ → ℕ → Cert → Cert
  | pair : Cert → Cert → Cert

namespace Cert

def val : Cert → ℕ
  | small p => p
  | big p _ _ => p
  | pair l r => l.val*r.val

def check (p a : ℕ) : Cert → Bool
  | small q => powTest p a ((p-1)/q) != 1
  | big q _ _ => powTest p a ((p-1)/q) != 1
  | pair l r => check p a l && check p a r

def valid : Cert → Bool
  | small p => tiny p
  | big p a f =>
    2 ≤ p && p.ble (2^140) && f.val == p-1 &&
    powTest p a (p-1) == 1 && check p a f && valid f
  | pair l r => valid l && valid r

def prime : Cert → Bool
  | small p => tiny p
  | big p a f => valid (big p a f)
  | pair _ _ => false

end Cert

/-- The table need not have any structural properties for soundness.
A wrong entry can only make a test fail. -/
inductive Table where
  | tip : Cert → Table
  | fork : ℕ → Table → Table → Table

def Table.guess (n : ℕ) : Table → Cert
  | .tip t => t
  | .fork k l r => bif n.ble k then guess n l else guess n r

def witness (n : ℕ) (t : Cert) : Bool :=
  n % t.val == 0 && n % t.val^2 != 0 && t.prime

end OAI.NumberTheory.Beal.Edwards.Simple.Sift
