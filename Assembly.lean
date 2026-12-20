/- The computation of p_eq uses the cardinality lemmas from Counts.lean,
   adapted from @cdev9's A338423 proof in lefttosolve2/open-math-agents
   (Apache-2.0). See NOTICE. -/
import Numbers
import Fibres

open OMA.S_oeis_a338423 OMA.Aux338423
namespace Square
open Classical

/-- The table counts distinct parameters after all double hits are removed. -/
private theorem p_eq {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    p n k = (PP n k).card := by
  have e := PP_card hn k hk
  rw [c1_card hn hk, c2_card hn hk, c3_card hn hk, X13_card hn hk, U2_card hn hk] at e
  unfold xf uf at e
  unfold p
  rw [c1F_eq, c1F_eq, c2F_eq, ngF_eq, xeF_eq, xspF_eq hn, ueF_eq, uspF_eq]
  omega

/-- The positive part includes the overlaps of the two adjacent-source arcs. -/
private theorem pos_eq {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    pos n k = 4 * ub n k + 3 * (PP n k).card + (Arc n k 1 ∩ Arc n k 3).card := by
  rw [pos, ubF_eq, p_eq hn hk, tr_card hn k hk, c3_card hn hk, c1_card hn hk,
    X13_card hn hk]
  simp only [tr, ngF_eq, c1F_eq, xf, xeF_eq, xspF_eq hn]

/-- A ray through another source contributes the entire fibre for that source. -/
private theorem neg_eq {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    neg n k = 2 * (Arc n k 1).card + (Arc n k 2).card := by
  have h₁ : (Hit n k 1).card = c1f n k := by
    rw [hit_card hn 1 (by decide) k hk, ← c1_card hn hk]
    congr 1
    apply Finset.filter_congr
    intro l _
    simp [hh]
  have h₂ : (Hit n k 2).card = c2f n k := by
    rw [hit_card hn 2 (by decide) k hk, ← c2_card hn hk]
    congr 1
    apply Finset.filter_congr
    intro l _
    simp [hh]
  unfold neg Arc
  rw [show 2 + (1 : Fin 4).val = 3 from rfl, show 2 + (2 : Fin 4).val = 4 from rfl]
  simp only [p_eq hn hk, c1F_eq, c2F_eq, apply_ite Finset.card, h₁, h₂]

/-- Convert the geometric counting identity to the two integer table totals. -/
theorem assemble {n v : ℕ} (hn : 0 < n)
    (hv : v + (∑ k : Fin n, (2 * (Arc n k.val 1).card + (Arc n k.val 2).card)) =
        4 + ∑ k : Fin n, (4 * ub n k.val + 3 * (PP n k.val).card +
          (Arc n k.val 1 ∩ Arc n k.val 3).card)) :
    2 * (v : ℤ) + 2 * (sumB (neg n) n 0 : ℕ) =
      2 * ((4 + sumB (pos n) n 0 : ℕ) : ℤ) := by
  have e : v + sumB (neg n) n 0 = 4 + sumB (pos n) n 0 := by
    rw [sumB_eq, sumB_eq, Nat.zero_add, Nat.zero_add,
      ← Fin.sum_univ_eq_sum_range (neg n), ← Fin.sum_univ_eq_sum_range (pos n)]
    simpa only [fun k : Fin n => neg_eq hn k.isLt, fun k : Fin n => pos_eq hn k.isLt] using hv
  omega

end Square
