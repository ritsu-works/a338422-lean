import Hits
open OMA.S_oeis_a338423 OMA.Aux338423
namespace Square
open Classical
noncomputable section
def V (n : ℕ) (j : Fin 4) : Set ℂ :=
  {z | ∃ (k : Fin n) (t : ℝ), t ∈ PT j k ∧ z = zf j k t}
def Hit (n k : ℕ) (d : Fin 4) : Finset ℝ :=
  ((Finset.range n).filter (hh n d k)).image (tau n d k)
def Arc (n k : ℕ) (d : Fin 4) : Finset ℝ :=
  if 8 * k = (2 + d.val) * n then PP n k else Hit n k d
end
end Square
