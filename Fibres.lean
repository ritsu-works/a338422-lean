/- Uses the A338423 intersection lemmas by @cdev9 in Hits.lean
   (lefttosolve2/open-math-agents, Apache-2.0). See NOTICE. -/
import Core

open OMA.S_oeis_a338423 OMA.Aux338423
namespace Square
open Classical

/-- A transversal intersection on the fixed ray determines the ray from source d. -/
theorem hit_card {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k : ℕ) (hk : k < n) :
    (Hit n k d).card = ((Finset.range n).filter (hh n d k)).card := by
  have _ := hd  -- Also implied by membership in the filter via hh_ne.
  unfold Hit
  apply Finset.card_image_of_injOn
  intro l hl p hp e
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl hp
  exact tau_inj hn d ⟨k, hk⟩ l p hl.1 hp.1 hl.2 hp.2 e

private theorem hit_sub {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) (d : Fin 4) :
    Hit n k d ⊆ PP n k := by
  intro t ht
  change t ∈ (PP n (⟨k, hk⟩ : Fin n).val : Set ℝ)
  rw [PP_PT hn, PT0 hn]
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
  simp only [Finset.mem_filter, Finset.mem_range] at hl
  exact ⟨d, l, hl.1, hl.2, rfl⟩

/-- The concurrent pairs in X13 correspond bijectively to common parameters.
    Injectivity follows by recovering each ray separately. -/
private theorem cross_card {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (Hit n k 1 ∩ Hit n k 3).card = (X13 n k).card := by
  have pair (l p : ℕ) : (l, p) ∈ X13 n k ↔
      (l < n ∧ hh n 1 k l) ∧ (p < n ∧ hh n 3 k p) ∧ tau n 1 k l = tau n 3 k p := by
    have e1 : hh n 1 k l ↔ h1 n k l := by simp [hh]
    have e3 : hh n 3 k p ↔ h3 n k p := by simp [hh]
    simp only [X13, Finset.mem_filter, Finset.mem_product, Finset.mem_range, ← e1, ← e3]
    constructor
    · rintro ⟨⟨hl, hp⟩, h⟩
      exact ⟨hl, hp, (T13 hn k l p (hh_s1 hn hk hl.1 hl.2) (hh_s1 hn hk hp.1 hp.2)).mpr h⟩
    · rintro ⟨hl, hp, e⟩
      exact ⟨⟨hl, hp⟩, (T13 hn k l p (hh_s1 hn hk hl.1 hl.2) (hh_s1 hn hk hp.1 hp.2)).mp e⟩
  symm
  refine Finset.card_bij (fun x _ => tau n 1 k x.1) ?_ ?_ ?_
  · rintro ⟨l, p⟩ hx
    obtain ⟨hl, hp, e⟩ := (pair l p).mp hx
    simp only [Hit, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨l, hl, rfl⟩, ⟨p, hp, e.symm⟩⟩
  · rintro ⟨l, p⟩ hx ⟨l', p'⟩ hy eq
    obtain ⟨hl, hp, e⟩ := (pair l p).mp hx
    obtain ⟨hl', hp', e'⟩ := (pair l' p').mp hy
    exact Prod.ext (tau_inj hn 1 ⟨k, hk⟩ l l' hl.1 hl'.1 hl.2 hl'.2 eq)
      (tau_inj hn 3 ⟨k, hk⟩ p p' hp.1 hp'.1 hp.2 hp'.2 (e.symm.trans (eq.trans e')))
  · intro t ht
    simp only [Hit, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨⟨l, hl, el⟩, ⟨p, hp, ep⟩⟩ := ht
    exact ⟨(l, p), (pair l p).mpr ⟨hl, hp, el.trans ep.symm⟩, el⟩

/-- On either source line one arc already contains all transversal hits.
    Everywhere else the pair count gives the size of the intersection. -/
theorem tr_card {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (Arc n k 1 ∩ Arc n k 3).card =
      if 8 * k = 3 * n then ((Finset.range n).filter (h3 n k)).card
      else if 8 * k = 5 * n then ((Finset.range n).filter (h1 n k)).card
      else (X13 n k).card := by
  unfold Arc
  rw [show 2 + (1 : Fin 4).val = 3 from rfl, show 2 + (3 : Fin 4).val = 5 from rfl]
  by_cases a : 8 * k = 3 * n
  · have b : 8 * k ≠ 5 * n := by omega
    rw [if_pos a, if_neg b, if_pos a, Finset.inter_eq_right.mpr (hit_sub hn k hk 3),
      hit_card hn 3 (by decide) k hk]
    congr 1
    apply Finset.filter_congr
    intro l _
    simp [hh]
  rw [if_neg a, if_neg a]
  by_cases b : 8 * k = 5 * n
  · rw [if_pos b, if_pos b, Finset.inter_eq_left.mpr (hit_sub hn k hk 1),
      hit_card hn 1 (by decide) k hk]
    congr 1
    apply Finset.filter_congr
    intro l _
    simp [hh]
  rw [if_neg b, if_neg b]
  exact cross_card hn k hk

end Square
