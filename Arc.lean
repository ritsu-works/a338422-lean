/- Derived in part from lefttosolve2/open-math-agents (Apache-2.0).
   The two geometric lemmas adapt hover_thm and hpart_thm by @cdev9.
   The characterization of Arc for A338422 uses both directions of a chord. -/
import Core

open OMA.S_oeis_a338423 OMA.Aux338423
namespace Square

set_option maxHeartbeats 1000000

/-- If two different sources have parallel traces meeting in their interiors,
the first ray runs along the chord to the second source. -/
private theorem parallel_chord {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (hj : j ≠ j')
    (k k' : Fin n) (t t' : ℝ) (hi : IntT j k t) (hi' : IntT j' k' t')
    (e : zf j k t = zf j' k' t') (hc : cr (direction j k) (direction j' k') = 0) :
    8 * k.val = (2 + (j' - j).val) * n := by
  have hpm : direction j' k' = direction j k ∨ direction j' k' = - direction j k := by
    rw [dir_E hn, dir_E hn] at hc ⊢
    rw [cr_E, sn_zero_iff hn] at hc
    obtain ⟨m, hm⟩ := hc
    rw [E_eq_iff hn, E_neg_iff hn, hm]
    rcases Int.even_or_odd' m with ⟨c, rfl | rfl⟩
    · left; exact ⟨c, by grind⟩
    · right; exact ⟨c, by grind⟩
  simp only [zf] at e
  rcases hpm with h | h
  · exfalso
    rw [h] at e
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · refine hi'.2 j (t' - t) hj (by grind) (by have := hi.1; grind) ?_
      rw [zf, h]; push_cast; linear_combination -e
    · rw [h1] at e; exact hj (source_inj (add_right_cancel e))
    · refine hi.2 j' (t - t') (Ne.symm hj) (by grind) (by have := hi'.1; grind) ?_
      rw [zf]; push_cast; linear_combination e
  · rw [h] at e
    have hp := add_pos hi.1 hi'.1
    have e1 : zf j k (t + t') = source (j + (j' - j)) := by
      rw [zf, ← fin4_sub]; push_cast; linear_combination e
    exact ((zf_hit hn j (j' - j) (sub_ne_zero.2 (Ne.symm hj)) k _ hp).1 e1).1

/-- Parameterize the same interior point starting at the opposite endpoint
of the chord. -/
private theorem reverse_chord {n : ℕ} (hn : 0 < n) (j d : Fin 4) (hd : d ≠ 0)
    (k k' : Fin n) (t : ℝ) (hi : IntT j k t)
    (h1 : 8 * k.val = (2 + d.val) * n) (h2 : 8 * k'.val = (2 + (-d).val) * n) :
    IntT (j + d) k' (rr d - t) ∧ zf j k t = zf (j + d) k' (rr d - t) := by
  have e1 := (zf_hit hn j d hd k _ (rr_pos d)).2 ⟨h1, rfl⟩
  have hr : rr (-d) = rr d := by
    have he : ∀ a : Fin 4, (-a = 2) ↔ a = 2 := by decide
    simp only [rr, he]
  have e2 := (zf_hit hn (j + d) (-d) (neg_ne_zero.2 hd) k' _ (rr_pos _)).2 ⟨h2, rfl⟩
  rw [hr, add_neg_cancel_right] at e2
  have ht := ((IntT_iff hn _ _ _).1 hi).2 d hd h1
  simp only [zf] at e1 e2
  have hdd : (rr d : ℂ) * (direction j k + direction (j + d) k') = 0 := by
    linear_combination e1 + e2
  have hdd' : direction (j + d) k' = - direction j k := by
    rcases mul_eq_zero.1 hdd with h | h
    · exact absurd (by exact_mod_cast h) (rr_pos d).ne'
    · linear_combination h
  refine ⟨(IntT_iff hn _ _ _).2 ⟨sub_pos.mpr ht, fun d' hd' h' => ?_⟩, ?_⟩
  · have : d' = -d := by
      rw [h2] at h'
      have := Nat.eq_of_mul_eq_mul_right hn h'
      exact Fin.ext (by lia)
    rw [this, hr]
    exact sub_lt_self _ hi.1
  · simp only [zf, hdd']; push_cast; linear_combination e1

/-- The parameter values of vertices on the k-th ray of source zero
that are also vertices on a ray from source d. -/
theorem arc_iff {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k : Fin n) (t : ℝ) :
    t ∈ Arc n k.val d ↔ t ∈ PT 0 k ∧ zf 0 k t ∈ V n d := by
  classical
  by_cases h : 8 * k.val = (2 + d.val) * n
  · rw [Arc, if_pos h]
    have hP : t ∈ PP n k.val ↔ t ∈ PT 0 k := by rw [← PP_PT hn k]; rfl
    rw [hP]
    refine ⟨fun hp => ⟨hp, ?_⟩, And.left⟩
    have hk : 0 < k.val := by
      have : 0 < (2 + d.val) * n := Nat.mul_pos (by omega) hn
      omega
    let l : Fin n := ⟨n - k.val, by omega⟩
    have hl : 8 * l.val = (2 + (-d).val) * n := by
      have he := fin4_add d (-d) hd (add_neg_cancel d)
      have sum : 8 * k.val + (2 + (-d).val) * n = 8 * n := by
        rw [h, ← Nat.add_mul, show (2 + d.val) + (2 + (-d).val) = 8 by omega]
      change 8 * (n - k.val) = _
      omega
    obtain ⟨hi, e⟩ := reverse_chord hn 0 d hd k l t hp.1 h hl
    rw [zero_add] at hi e
    refine ⟨l, rr d - t, vert_PT hi ?_, e⟩
    rw [← e]
    exact PT_vert hp
  · rw [Arc, if_neg h]
    simp only [Hit, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨l, ⟨hl, hh'⟩, he⟩
      have hv := (hit_iff' hn d hd k ⟨l, hl⟩ t).2 ⟨hh', he.symm⟩
      have hp : t ∈ PT 0 k := ⟨hv.1, d, ⟨l, hl⟩, hv.2⟩
      obtain ⟨u, hu, e⟩ := trace_int hv.2.1 hv.1.ne
      refine ⟨hp, ⟨l, hl⟩, u, vert_PT hu ?_, e⟩
      rw [← e]
      exact PT_vert hp
    · rintro ⟨hp, l, u, hu, e⟩
      have hc : cr (direction 0 k) (direction d l) ≠ 0 := by
        intro hpar
        apply h
        simpa only [sub_zero] using parallel_chord hn 0 d hd.symm k l t u hp.1 hu.1 e hpar
      have htr : zf 0 k t ∈ trace d l := by rw [e]; exact hu.1.trace
      obtain ⟨hh', ht⟩ := (hit_iff' hn d hd k l t).1 ⟨hp.1, htr, hc⟩
      exact ⟨l.val, ⟨l.2, hh'⟩, ht.symm⟩

end Square
