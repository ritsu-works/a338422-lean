/- Derived from the arithmetic verification of A338423 in
   lefttosolve2/open-math-agents (Apache-2.0), original proof by @cdev9.
   Reworked for the vertex count A338422. -/
import Counts

namespace Square
open OMA.S_oeis_a338423 OMA.Aux338423

/-- Twice the conjectural vertex count, indexed by the angular subdivision n. -/
def rhs (n : ℕ) : ℤ :=
  let z : ℤ := n
  let q := 3 * z * z
  if n % 4 = 2 then q - 6 * z + 18
  else if n % 8 = 1 then q + 6 * z + 7
  else if n % 8 = 3 then q + 6 * z + 3
  else if n % 8 = 4 then q - 10 * z + 34
  else if n % 8 = 5 then q + 6 * z + 23
  else if n % 8 = 7 then q + 6 * z + 3
  else if n % 48 = 0 then q - 39 * z - 110
  else if n % 48 = 8 ∨ n % 48 = 40 then q - 39 * z + 194
  else if n % 48 = 16 ∨ n % 48 = 32 then q - 39 * z + 226
  else q - 39 * z + 114

def p (n k : ℕ) : ℕ :=
  c1F n k + c2F n k + c1F n (ngF n k) - xeF n k - xspF n k - ueF n k - uspF n k

def tr (n k : ℕ) : ℕ :=
  if 8 * k = 3 * n then c1F n (ngF n k)
  else if 8 * k = 5 * n then c1F n k
  else xeF n k + xspF n k

def pos (n k : ℕ) : ℕ := 4 * ubF n k + 3 * p n k + tr n k

def neg (n k : ℕ) : ℕ :=
  2 * (if 8 * k = 3 * n then p n k else c1F n k) +
    (if 8 * k = 4 * n then p n k else c2F n k)

def checkN (n : ℕ) : Bool :=
  decide (2 * ((4 + sumB (pos n) n 0 : ℕ) : ℤ) =
    rhs n + 2 * ((sumB (neg n) n 0 : ℕ) : ℤ))

end Square
