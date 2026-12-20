import Union
import Arc
import Counts

/-!
# OEIS A338422. Counting vertices directly in the complex plane

A clipping vertex is indexed by the unbounded ray that reaches it. We
count each original source and each distinct interior intersection once.
-/
open OMA.S_oeis_a338423 OMA.Aux338423
namespace Square
open Classical
noncomputable section

/-- The rays that do not terminate at a second source. -/
def exits (n : ℕ) : Finset (Fin 4 × Fin n) :=
  Finset.univ.filter (fun r => Unb r.1 r.2)

/-- The vertices of the drawing plus one outer vertex per unbounded ray. -/
def vertexCount (n : ℕ) : ℕ := (vertices n).ncard + (exits n).card

theorem vertices_finite {n : ℕ} (hn : 0 < n) : (vertices n).Finite := by
  have fin : ∀ j, (V n j).Finite := by
    intro j
    have h := rotate hn 0 j
    rw [zero_add] at h
    rw [← h]
    exact (one_card hn).1.image _
  rw [cover hn]
  exact (Set.finite_range _).union (((fin 0).union (fin 1)).union (fin 3))

theorem exits_card {n : ℕ} (hn : 0 < n) :
    (exits n).card = ∑ k : Fin n, 4 * ub n k.val := by
  rw [exits, Finset.card_filter, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Unb_iff hn, ub, Fin.sum_univ_four]
  split <;> simp_all <;> omega

theorem pair_card {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) :
    (V n 0 ∩ V n d).ncard = ∑ k : Fin n, (Arc n k.val d).card :=
  (rays_card hn (V n d) (fun k => Arc n k.val d) (arc_iff hn d hd)).2

theorem triple_card {n : ℕ} (hn : 0 < n) :
    (V n 0 ∩ (V n 1 ∩ V n 3)).ncard =
      ∑ k : Fin n, (Arc n k.val 1 ∩ Arc n k.val 3).card := by
  refine (rays_card hn (V n 1 ∩ V n 3) (fun k => Arc n k.val 1 ∩ Arc n k.val 3) ?_).2
  intro k t
  rw [Finset.mem_inter, arc_iff hn 1 (by decide), arc_iff hn 3 (by decide), Set.mem_inter_iff]
  tauto

theorem vertex_identity {n : ℕ} (hn : 0 < n) :
    vertexCount n + (∑ k : Fin n, (2 * (Arc n k.val 1).card + (Arc n k.val 2).card)) =
        4 + ∑ k : Fin n, (4 * ub n k.val + 3 * (PP n k.val).card +
          (Arc n k.val 1 ∩ Arc n k.val 3).card) := by
  have h := ie hn
  rw [pair_card hn 1 (by decide), pair_card hn 2 (by decide), (one_card hn).2, triple_card hn] at h
  rw [vertexCount, exits_card hn]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega
end
end Square
