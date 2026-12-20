import Vertices
import Assembly
import Tables

/-!
# OEIS A338422, Lars Blomberg's vertex-count formula

The geometric and arithmetic sides are defined independently.
See Rays.lean and Vertices.lean for the drawing, Numbers.lean for the
piecewise quadratic. No OEIS b-file is read by this proof.
-/
namespace Square

/-- A counting algorithm valid without the upper cutoff. -/
theorem algorithm (n : ℕ) (hn : 0 < n) :
    2 * (vertexCount n : ℤ) + 2 * (OMA.Aux338423.sumB (neg n) n 0 : ℕ) =
      2 * ((4 + OMA.Aux338423.sumB (pos n) n 0 : ℕ) : ℤ) :=
  assemble hn (vertex_identity hn)

/-- The proposed formula over the full interval specified in the entry. -/
theorem A338422 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 642) :
    2 * (vertexCount n : ℤ) = rhs n := by
  exact add_right_cancel ((algorithm n (by omega)).trans (all_tables n lo hi))

/-- Equivalent division form. -/
theorem formula (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 642) :
    (vertexCount n : ℤ) = rhs n / 2 := by
  have h := A338422 n lo hi
  omega

#print axioms Square.algorithm
#print axioms Square.A338422
#print axioms Square.formula
#check Square.A338422
end Square
