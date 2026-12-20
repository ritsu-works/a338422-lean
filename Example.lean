import A338422
open Square

/-- Proposed replacement for the reflexive target in issue 164580. -/
example : ∀ n : ℕ, 3 ≤ n → n ≤ 642 → 2 * (vertexCount n : ℤ) = rhs n :=
  Square.A338422

/-- First index missing from the original eight-value lookup table. -/
example : (vertexCount 9 : ℤ) = 152 := by
  rw [Square.formula 9 (by decide) (by decide)]
  decide +kernel
